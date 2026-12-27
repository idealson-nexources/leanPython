/- The bytecode side of code objects. Bytecode is worked out when it is asked for, from the source the code
comes from; what runs is the tree made by `Compile`. A code object built from bytecode runs the tree of a known code
object with the same bytecode, else its bytecode (`Run.lean`). -/
import LeanPython.VM.Builtins
import LeanPython.VM.Bytecode.Codegen
import LeanPython.VM.Bytecode.Run
set_option autoImplicit false

namespace LeanPython.VM.Bytecode
open Std (HashMap)

-- ============================================================
-- Generation
-- ============================================================

/-- The code of the scopes of a module, and the tuples and frozensets among its constants: equal ones are one object. -/
structure Module where
  codes : Array (Option Code)
  pool : Cell (HashMap K Value)

/-- Results for the last modules: source, file, way of compiling. -/
initialize lastModules : Cell (List (Origin × String × Module)) ← mkCell []

def moduleCodes (o : Origin) (file : String) : M Module := do
  let same (q : Origin) := q.mode == o.mode && q.optimize == o.optimize && q.topAwait == o.topAwait && q.annotations == o.annotations &&
    q.barry == o.barry && q.old == o.old && q.source.same o.source
  if o.tree.isNone then
    if let some (q, _, cs) := (← lastModules.get).find? fun (q, f, _) => f == file && same q then
      -- tools that look at every function go from module to module: those that serve stay
      lastModules.modify fun l => match l with
        | (_, _, _) :: _ => (q, file, cs) :: l.eraseP fun (q, f, _) => f == file && same q
        | [] => []
      return cs
  let mode := match o.mode with | 1 => SrcMode.eval | 2 => .single | _ => .exec
  let (tree, given) ← match o.tree with
    | some t => match ← (← unpackTree.get) (← t) mode with | some t => pure t | none => valueError "bad syntax tree"
    | none =>
      let text := o.src
      let known := match ← lastTree.get with
        | some (src, barry, ss) => if mode == .exec && barry == o.barry && src == text then some ss else none
        | none => none
      match known with
      | some ss => lastTree.set none; pure (.inl ss, #[])
      | none => pure (← parseSrc text file mode (barry := o.barry), #[])
  match ← (Gen.program tree { optimize := o.optimize, interactive := o.mode == 2, topAwait := o.topAwait, annotations := o.annotations }).toBaseIO with
  | .error e => raise "SystemError" e
  | .ok cs =>
    let m : Module := { codes := cs, pool := ← mkCell (given.foldr (fun (c, v) m => m.insert (Gen.konst c) v) {}) }
    if o.tree.isNone then lastModules.modify fun l => (o, file, m) :: l.take 63
    return m

/-- Code objects would refer to the module that keeps them, and a NaN is equal to no other. -/
partial def pooled : K → Bool
  | .code _ => false
  | .tuple xs | .fset xs => xs.all pooled
  | k => !Gen.hasNaN k

/-- Constants by `shapeHash`. -/
abbrev Shapes := HashMap UInt64 (List Value)

/-- The value of a constant: the object that the code which runs has (`known`), or the one that the module has already. -/
partial def constant (pool : Cell (HashMap K Value)) (kids : Array Value) (k : K) (known : Shapes := {}) : M Value := do
  let share := !(k matches .none_ | .ellipsis | .bool _ | .code _) && pooled k
  if share then if let some v := (← pool.get)[k]? then return v
  let v ← make
  let v := ((known.getD (Compile.shapeHash v) []).find? (Compile.sameShape v)).getD v
  if share then pool.modify (·.insert k v)
  return v
where make : M Value := do
  match k with
  | .none_ => return .none
  | .ellipsis => return .ellipsis
  | .bool b => return .bool b
  | .int n => return .int n
  | .float b => return .float (ofRawBits b)
  | .complex a b => return .complex (ofRawBits a) (ofRawBits b)
  | .str s => return mkText (if nameChars s then interned s else s)
  | .bytes b => return .bytes b
  | .tuple ks => return .tuple (← ks.mapM (constant pool kids · known)).toArray
  | .fset ks => return .fset (← mkU (← constSet (← ks.mapM (constant pool kids · known)).toArray))
  | .code i =>
    for v in kids do
      if let .obj _ _ (.opq u) := v then
        if isCode v then if (← (u.ref VM.Code).get).info.ste == i then return v
    raise "NotImplementedError" "a code object of this constant has no counterpart"

/-- Code objects whose bytecode was asked for, by that bytecode: weak references. -/
initialize knownCodes : Cell (HashMap UInt64 (List U)) ← mkCell {}
/-- The number of them at which the dead ones are taken out. -/
initialize knownMax : Cell Nat ← mkCell 256
/-- Those that still live. -/
def liveCodes (l : List U) : BaseIO (List (U × Value)) :=
  l.filterMapM fun w => do return (← weakGet (← (w.ref WeakData).get)).map (w, ·)

def cached (v : Value) : BaseIO (Option Raw) := do
  let .obj _ a _ := v | return none
  let some (.opq u) := (← rdDict a).getStr? "$raw" | return none
  return some (← (u.ref Raw).get)
/-- Told of the bytecode made for a code object (`Capi/Frame.lean`). -/
initialize rawKnown : Cell (Value → Raw → BaseIO Unit) ← mkCell fun _ _ => pure ()
def cache (v : Value) (r : Raw) : BaseIO Unit := do
  let .obj _ a _ := v | return
  modDict a (·.setStr "$raw" (.opq (← mkU r)))
  (← rawKnown.get) v r

/-- `-X no_debug_ranges`, `PYTHONNODEBUGRANGES` -/
def noRanges : BaseIO Bool := do
  if let some (.dict x) := (← rdDict sysD).getStr? "_xoptions" then if ((← rdDict x).getStr? "no_debug_ranges").isSome then return true
  if let some f := (← rdDict sysD).getStr? "flags" then
    if (← (tryAttr f "ignore_environment").toBaseIO) matches .ok (some (.int 1)) then return false
  return !((← IO.getEnv "PYTHONNODEBUGRANGES").getD "").isEmpty

/-- Location table without columns. -/
def bareLines (t : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut line : Int := 0
  for r in runs t 0 do
    if r.loc.l < 0 then out := out.push (0x80 ||| (15 <<< 3) ||| (r.units - 1)).toUInt8
    else
      out := Asm.svarint (out.push (0x80 ||| (13 <<< 3) ||| (r.units - 1)).toUInt8) (r.line - line)
      line := r.line
  return out

partial def fill (m : Module) (v : Value) : M Raw := do
  if let some r ← cached v then return r
  let c ← codeOf v
  let some (some b) := m.codes[c.info.ste]? | raise "NotImplementedError" s!"no bytecode for {c.info.qual}"
  let known : Shapes := c.info.consts.foldl (init := {}) fun m v => let h := Compile.shapeHash v; m.insert h (v :: m.getD h [])
  -- the tuple itself is one for all functions that have the same constants
  let consts := match ← constant m.pool c.info.consts (.tuple b.consts.toList) known with | .tuple a => a | _ => #[]
  let r : Raw := { code := b.code, lines := if ← noRanges then bareLines b.lines else b.lines, excs := b.excs, consts, names := b.names, stack := b.stack, locals := b.locals }
  cache v r
  let h := hash r.code
  let l ← liveCodes ((← knownCodes.get).getD h [])
  if l.length < 16 then
    let w ← ownWeak v
    if (← knownCodes.get).size ≥ (← knownMax.get) then
      let mut live := {}
      for (h, l) in ← knownCodes.get do
        let l ← liveCodes l
        if !l.isEmpty then live := live.insert h (l.map (·.1))
      knownCodes.set live
      knownMax.set (max 256 (2 * live.size))
    knownCodes.modify (·.insert h (w :: l.map (·.1)))
  -- a tree would have to be read again for each function
  if c.info.origin.any (·.tree.isSome) then for k in r.consts do if isCode k then discard <| fill m k
  return r

def rawOf (v : Value) : M Raw := do
  if let some r ← cached v then return r
  let i := (← codeOf v).info
  if let some r := i.raw then return r
  let some o := i.origin | raise "NotImplementedError" "bytecode of code without a source"
  fill (← moduleCodes o i.file) v

def runsOf (v : Value) : M (Array Run) := return runs (← rawOf v).lines (← codeOf v).info.line

/-- Instructions that run no code of the program: a frame is not seen there, but when it waits. -/
def quietOps : List Nat := [Op.CACHE, Op.POP_TOP, Op.PUSH_NULL, Op.END_FOR, Op.END_SEND, Op.NOP, Op.RETURN_VALUE, Op.RETURN_CONST, Op.PUSH_EXC_INFO, Op.POP_EXCEPT,
  Op.LOAD_CONST, Op.COPY, Op.SWAP, Op.BUILD_TUPLE, Op.BUILD_LIST, Op.LOAD_FAST, Op.STORE_FAST, Op.DELETE_FAST, Op.LOAD_FAST_CHECK, Op.LOAD_FAST_AND_CLEAR,
  Op.LOAD_DEREF, Op.STORE_DEREF, Op.LOAD_CLOSURE, Op.MAKE_CELL, Op.COPY_FREE_VARS, Op.MAKE_FUNCTION, Op.BUILD_SLICE, Op.BUILD_STRING, Op.KW_NAMES, Op.EXTENDED_ARG,
  Op.RESUME, Op.JUMP_FORWARD, Op.JUMP_BACKWARD, Op.JUMP_BACKWARD_NO_INTERRUPT, Op.IS_OP, Op.POP_JUMP_IF_NONE, Op.POP_JUMP_IF_NOT_NONE, Op.RETURN_GENERATOR,
  Op.LOAD_BUILD_CLASS, Op.LOAD_ASSERTION_ERROR, Op.LOAD_LOCALS]

/-- Code unit for a position of the running tree: the instruction with that location that may run other code, else any with it, else one of that line.
With `first`, whatever comes first there.
Where several may, the first, but the last one for `lastOf`, and the call itself for arguments given by `*` or `**`. -/
def unitAt (v : Value) (p : Nat) (first : Bool) : M Nat := do
  let rs ← runsOf v
  let code := (← rawOf v).code
  let (l, el, c, ec) := unpackPos p
  let want : Loc := { l, el, c, ec }
  let mut at_ := 0
  let mut line : Option Nat := none
  let mut onLine : Option Nat := none
  let mut any : Option Nat := none
  let mut found : Option Nat := none
  let quiet (op : Nat) (arg : UInt8) : Bool := quietOps.contains op || (op == Op.BUILD_MAP || op == Op.BUILD_SET) && arg == 0
  for r in rs do
    if r.loc == want then
      if first then return at_
      if any.isNone then any := some at_
      for i in [at_:at_ + r.units] do
        let op := code[2 * i]!.toNat
        -- the start of the code, which is what a trace function sees: the names that a class body stores first have its place
        if op == Op.RESUME && code[2 * i + 1]! == 0 then return i
        if quiet op code[2 * i + 1]! then continue
        if op == Op.CALL_FUNCTION_EX then return i
        if found.isNone || isLast p then found := some i
    -- of a line, the first that may run code; the position is not known more closely, as for the test of `1 if x else 2`
    if r.loc.l == l && at_ > 0 then
      if line.isNone then line := some at_
      if onLine.isNone && !first then onLine := (List.range' at_ r.units).find? fun i => !quiet code[2 * i]!.toNat code[2 * i + 1]!
    at_ := at_ + r.units
  return (found <|> any <|> onLine <|> line).getD 0

/-- The unit that suspends a generator at this position, or that made it (`none`). -/
def yieldAt (v : Value) (p : Option Nat) : M (Option Nat) := do
  let code := (← rawOf v).code
  let some p := p | return (List.range (code.size / 2)).find? fun i => code[2 * i]!.toNat == Op.RETURN_GENERATOR
  let (l, el, c, ec) := unpackPos p
  let mut at_ := 0
  for r in ← runsOf v do
    if r.loc == { l, el, c, ec } then for i in [at_:at_ + r.units] do if code[2 * i]!.toNat == Op.YIELD_VALUE then return some i
    at_ := at_ + r.units
  return none

def lnotab (rs : Array Run) (first : Int) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut at_ := 0
  let mut start := 0
  let mut line := first
  let byte (n : Int) : UInt8 := (n % 256).toNat.toUInt8
  for r in rs do
    if r.line != line then
      let mut b := at_ - start
      let mut l := r.line - line
      while b > 255 do
        out := (out.push 255).push 0
        b := b - 255
      while l > 127 do
        out := (out.push b.toUInt8).push 127
        b := 0
        l := l - 127
      while l < -128 do
        out := (out.push b.toUInt8).push 128
        b := 0
        l := l + 128
      out := (out.push b.toUInt8).push (byte l)
      start := at_
      line := r.line
    at_ := at_ + 2 * r.units
  return out

-- ============================================================
-- Code objects made from bytecode
-- ============================================================

partial def sameConst (a b : Value) : M Bool := do
  if (← a.is b) then return true
  if isCode a || !isCls (typeOf a) (typeOf b) then return false
  match a, b with
  | .tuple xs, .tuple ys =>
    if xs.size != ys.size then return false
    for x in xs, y in ys do if !(← sameConst x y) then return false
    return true
  | .float x, .float y => return x.toBits == y.toBits
  | _, _ => eqv a b

/-- Same bytecode, tables and constants. `strict`: would the same tree do? The code objects in the constants must be the same ones. -/
def sameRaw (a b : Raw) (strict : Bool := true) : M Bool := do
  if a.code != b.code || a.lines != b.lines || a.excs != b.excs || a.names != b.names || a.locals != b.locals || a.consts.size != b.consts.size then return false
  for x in a.consts, y in b.consts do
    if !(← if !strict && isCode x && isCode y then eqv x y else sameConst x y) then return false
  return true

/-- What to know about code that runs the bytecode `r`. -/
def codedInfo (i : CodeInfo) (r : Raw) : CodeInfo :=
  let frees := r.locals.filter (·.2 &&& 128 != 0)
  let n := r.locals.size - frees.size
  { i with
    slotNames := (r.locals.map (·.1))++ #[slotMark ++ "!sent", slotMark ++ "!last"], consts := #[], names := r.names, origin := none, raw := some r
    cells := #[], caps := (Array.range frees.size).map fun k => (k, n + k), hasClass := false, useNs := false, coded := true
    -- the tree of a scope that sees a class has no `__classdict__`
    simple := i.simple && frees.isEmpty }

/-- The code object described by `i` and `r`, running what `like`, or another code object with that bytecode, runs. -/
def build (i : CodeInfo) (r : Raw) (like : Option Value) : M Value := do
  if r.names.contains "_co_code_adaptive" || r.consts.any (fun | .tuple ks => ks.any (· matches .str "adaptive") | _ => false) then
    if !(← Compile.ofLibrary i.file) then Compile.observing.modify (max 2)
  let r := if ← noRanges then { r with lines := bareLines r.lines } else r
  let nargs := i.npos + i.nkw + (if i.hasVar then 1 else 0) + (if i.hasKw then 1 else 0)
  let vars := r.locals.filter (·.2 &&& 32 != 0)
  if i.nposonly > i.npos then raise "SystemError" "bad argument to internal function"
  if r.code.size % 2 != 0 then valueError "code: co_code is malformed"
  if nargs > vars.size then valueError "code: co_varnames is too small"
  let kindOf (f : Nat) : CodeKind := if f &&& 0x200 != 0 then .agen else if f &&& 0x80 != 0 then .coro else if f &&& 0x20 != 0 then .gen else .plain
  let mut found : Option VM.Code := none
  if let some v := like then
    let c ← codeOf v
    if c.info.line == i.line then if ← sameRaw r (← rawOf v) then found := some c
  if found.isNone then
    for (_, v) in ← liveCodes ((← knownCodes.get).getD (hash r.code) []) do
      let c ← codeOf v
      if found.isNone && c.info.kind == kindOf i.flags then if c.info.line == i.line then if ← sameRaw r (← rawOf v) then found := some c
  let params := (vars.extract 0 nargs).map (·.1)
  match found with
  | some c => if c.info.kind == kindOf i.flags && nargs ≤ c.info.slotNames.size then
      let params := if nargs == c.info.params.size then c.info.params else c.info.slotNames.extract 0 nargs
      return (← Compile.mkCode { c.info with
        name := i.name, qual := i.qual, file := i.file, line := i.line, npos := i.npos, nposonly := i.nposonly, nkw := i.nkw, hasVar := i.hasVar
        hasKw := i.hasKw, flags := i.flags, params, raw := some r, remade := i.remade } c.body).self
  | none => pure ()
  let doc : Option String := match r.consts[0]?.getD .none with | .str s | .wide s => some s | _ => none
  let info := codedInfo { i with params, kind := kindOf i.flags, doc } r
  return (← Compile.mkCode info (← bodyOf r i.line)).self

/-- Is the code object `b`, made from a source, what the bytecode of `a` came from? -/
partial def sameCode (a b : Value) : M Bool := do
  let x := (← codeOf a).info
  let y := (← codeOf b).info
  if x.name != y.name || x.qual != y.qual || x.line != y.line || x.flags != y.flags || x.npos != y.npos || x.nposonly != y.nposonly || x.nkw != y.nkw then return false
  let p ← rawOf a
  let q ← rawOf b
  if p.consts.size != q.consts.size then return false
  let mut cs := #[]
  for u in p.consts, v in q.consts do
    if isCode u && isCode v then
      if !(← sameCode u v) then return false
      cs := cs.push u
    else cs := cs.push v
  sameRaw p { q with consts := cs }

/-- Files read again for `asTree`, with their code objects. -/
initialize sources : Cell (List (String × Array VM.Code)) ← mkCell []

def sourceCodes (file : String) : M (Array VM.Code) := do
  if let some (_, cs) := (← sources.get).find? (·.1 == file) then return cs
  let found ← try
      let b ← match ← (IO.FS.readBinFile file).toBaseIO with | .ok b => pure b | .error _ => raise "OSError" file
      let src ← (← decodeHook.get) b file false
      let opt ← match (← rdDict sysD).getStr? "flags" with
        | some f => match ← tryAttr f "optimize" with | some (.int n) => pure n.toNat | _ => pure 0
        | none => pure 0
      let box ← mkCell #[]
      let o : Compile.Options := { file, optimize := opt }
      let tree ← parseSrc src file .exec
      match ← (Compile.program tree { o with origin := some (← originOf src .exec o), codes := some box }).toBaseIO with
      | .ok _ => box.get
      | .error _ => pure #[]
    catch _ => pure #[]
  sources.modify fun l => (file, found) :: l.take 31
  return found

/-- The tree of a code object that has run a lot, if its source is still there and gives the same bytecode. -/
def asTree (c : VM.Code) : M (Option VM.Code) := do
  if ← Compile.observes c.info then return none
  -- another function with this code may have got the tree
  if !(← codeOf c.self).info.coded then return some (← codeOf c.self)
  let .mk #[.run u] _ _ := c.body | return none
  let p ← (u.ref Prog).get
  let n ← p.heat.get
  if n < 2000 then
    p.heat.set (n + 10)
    return none
  -- once only
  if n ≥ 1000000000 then return none
  p.heat.set 1000000000
  let i := c.info
  for d in ← sourceCodes i.file do
    let j := d.info
    if j.line != i.line || j.name != i.name || j.qual != i.qual || j.useNs || j.hasClass then continue
    if !(← sameCode c.self d.self) then continue
    if j.caps.map (fun (_, s) => j.slotNames[s]!) != i.caps.map (fun (_, s) => i.slotNames[s]!) || j.params != i.params then continue
    let .mk e body _ := d
    let e := { e with raw := i.raw }
    if let .obj _ _ (.opq w) := c.self then (w.ref VM.Code).set (.mk e body .none)
    return some (.mk e body c.self)
  return none

/-- What `codedHook` made of a code object; kept with it, without the object itself. -/
def codedOf (v : Value) : BaseIO (Option VM.Code) := do
  let .obj _ a _ := v | return none
  let some (.opq u) := (← rdDict a).getStr? "$coded" | return none
  let c ← (u.ref VM.Code).get
  return some (.mk c.info c.body_ v)
def coded (c : VM.Code) : BaseIO VM.Code := do
  if c.info.coded then return c
  if let some d ← codedOf c.self then return d
  let x : M VM.Code := do
    let r ← rawOf c.self
    let i := codedInfo c.info r
    return .mk i (← bodyOf r i.line) c.self
  let pos ← curPos.get
  let warn ← warnAtHook.get
  warnAtHook.set fun _ _ _ _ => pure ()
  let was ← tracing.get
  tracing.set false
  let r ← x.toBaseIO
  tracing.set was
  if was then attention.set true
  warnAtHook.set warn
  curPos.set pos
  let d := match r with | .ok d => d | .error _ => c
  if let .obj _ a _ := c.self then modDict a (·.setStr "$coded" (.opq (← mkU (VM.Code.mk d.info d.body_ .none))))
  return d
initialize codedClosureHook.set coded
initialize codedHook.set fun c => do
  let d ← coded c
  -- the function was made with these cells, in this order
  if c.info.caps.map (fun (_, s) => c.info.slotNames[s]!) != d.info.caps.map (fun (_, s) => d.info.slotNames[s]!) then return c
  return d

/-- The program that a code object runs while it is watched. -/
def progOf (v : Value) : BaseIO (Option Prog) := do
  let .obj _ _ (.opq u) := v | return none
  let k ← (u.ref VM.Code).get
  let .mk #[.run r] _ _ := (← (← codedHook.get) (.mk k.info k.body_ v)).body | return none
  return some (← (r.ref Prog).get)
initialize Mon.placesHook.set fun v => return (← progOf v).map places
-- what has a place for no event of these kinds is told at the position of the tree
initialize Mon.unitHook.set fun v ev pos to line again => do
  if Mon.countable >>> ev &&& 1 == 0 then return none
  return (← progOf v).map (unitOf · ev pos to line again)

initialize treeHook.set fun c => do
  let pos ← curPos.get
  let warn ← warnAtHook.get
  warnAtHook.set fun _ _ _ _ => pure ()
  let r ← (asTree c).toBaseIO
  warnAtHook.set warn
  curPos.set pos
  return match r with | .ok r => r | .error _ => none

def strsOf (v : Value) (n : String) : M (Array String) := do
  let .tuple xs := v.prim | typeError s!"{n} must be tuple, not {← typeName v}"
  xs.mapM fun x => do match x.prim with | .str s | .wide s => return s | _ => typeError s!"name tuples must contain only strings, not '{← typeName x}'"

/-- Variables of the frame with their kinds, from the names of the arguments and locals, cells and free variables. -/
def plus (vars cells frees : Array String) : Array (String × Nat) :=
  vars.map (fun n => (n, if cells.contains n then 96 else 32)) ++ (cells.filter (!vars.contains ·)).map (·, 64) ++ frees.map (·, 128)

def namesOf (r : Raw) (k : Nat) : Array String := (r.locals.filter (·.2 &&& k != 0)).map (·.1)

initialize do
  codeUnit.set unitAt
  yieldUnit.set yieldAt
  let bytesArg (v : Value) (n : String) : M ByteArray := do match v.prim with | .bytes b => return b | _ => typeError s!"{n} must be bytes, not {← typeName v}"
  let tup (v : Value) (n : String) : M (Array Value) := do match v.prim with | .tuple b => return b | _ => typeError s!"{n} must be tuple, not {← typeName v}"
  let strs (a : Array String) : Value := .tuple (a.map mkText)
  let get (n : String) (f : Raw → Value) := regGet codeT n (fun v => return f (← rawOf v)) none true
  get "co_code" (.bytes ·.code)
  -- with the forms and caches that the instructions took, if it was observed while it ran
  regGet codeT "_co_code_adaptive" (fun v => do
    let r ← rawOf v
    let c ← codeOf v
    let c ← if c.info.coded then pure c else pure ((← codedOf v).getD c)
    if c.info.coded then if let .mk #[.run u] _ _ := c.body then
      if let some s := (← (u.ref Prog).get).sites then return .bytes (Spec.shown r.code (← s.get))
    return .bytes (Spec.quicken r.code)) none true
  get "co_linetable" (.bytes ·.lines)
  get "co_exceptiontable" (.bytes ·.excs)
  get "co_consts" (.tuple ·.consts)
  get "co_names" (strs ·.names)
  get "co_stacksize" (.int ·.stack)
  -- the running tree knows the variables, except those of comprehensions
  let shown (v : Value) (k : Nat) : M (Array String) := do
    let i := (← codeOf v).info
    -- with two variables or more, the order is that in which the generator meets them
    let own := (Array.range i.slotNames.size).filter fun s => s ≥ i.params.size && !i.cells.contains s && !i.caps.any (·.2 == s)
    if i.raw.isSome || i.inlines || (k == 32 && i.flags &&& 2 != 0 && own.size > 1) then return namesOf (← rawOf v) k
    let cells := i.cells.filterMap fun s => i.slotNames[s]?.filter fun n => !n.startsWith slotMark
    if k == 64 then
      -- arguments keep their place among the variables
      let args := (i.cells.filter (· < i.params.size)).qsort (· < ·) |>.filterMap (i.slotNames[·]?)
      return args ++ cells.filter (!args.contains ·)
    if k == 128 then return i.caps.map fun (_, s) => i.slotNames[s]?.getD ""
    if i.flags &&& 2 == 0 then return #[]
    return (Array.range i.slotNames.size).filterMap fun k =>
      let n := i.slotNames[k]!
      if n.startsWith slotMark || i.caps.any (·.2 == k) || (i.cells.contains k && k ≥ i.params.size) then none else some n
  regGet codeT "co_varnames" fun v => return strs (← shown v 32)
  regGet codeT "co_nlocals" fun v => return .int (← shown v 32).size
  regGet codeT "co_cellvars" fun v => return strs (← shown v 64)
  regGet codeT "co_freevars" fun v => return strs (← shown v 128)
  -- the instructions follow the object of the code; the variables and the stack, that of the frame
  regS codeT "__sizeof__" "" fun v _ => return .int (192 + (← rawOf v).code.size : Nat)
  regS frameT "__sizeof__" "" fun v _ => do
    let r ← rawOf (← frameOf v).code.self
    return .int (120 + 8 * (r.locals.size + r.stack))
  for t in [genT, coroT, agenT] do
    regS t "__sizeof__" "" fun v _ => do
      let .gen _ g := v.prim | typeError "expected a generator"
      let r ← rawOf (← (g.ref GenState).get).frame.code.self
      return .int (144 + 8 * (r.locals.size + r.stack))
  regGet codeT "co_lnotab" fun v => do
    issue "DeprecationWarning" "co_lnotab is deprecated, use co_lines instead."
    return .bytes (lnotab (← runsOf v) (← codeOf v).info.line)
  let opt (n : Int) : Value := if n == -1 then .none else .int n
  regO codeT "co_positions" 0 fun a => do
    let mut out := #[]
    for r in ← runsOf a[0]! do
      let v := Value.tuple #[opt r.loc.l, opt r.loc.el, opt r.loc.c, opt r.loc.ec]
      for _ in [0:r.units] do out := out.push v
    mkIter "positions_iterator" (.arr out 0)
  regO codeT "co_lines" 0 fun a => do
    let mut out : Array (Nat × Nat × Int) := #[]
    let mut at_ := 0
    for r in ← runsOf a[0]! do
      let stop := at_ + 2 * r.units
      match out.back? with
      | some (s, _, l) => if l == r.loc.l then out := out.pop.push (s, stop, l) else out := out.push (at_, stop, r.loc.l)
      | none => out := out.push (at_, stop, r.loc.l)
      at_ := stop
    mkIter "line_iterator" (.arr (out.map fun (s, e, l) => .tuple #[.int s, .int e, opt l]) 0)
  regS codeT "_varname_from_oparg" "oparg" fun v a => do
    let n ← index a[0]!
    let r ← rawOf v
    match if n < 0 then none else r.locals[n.toNat]? with
    | some (s, _) => return mkText s
    | none => raise "IndexError" "tuple index out of range"
  reg codeT "replace" fun a kw => do
    namedOnce kw "replace()"
    if a.size > 1 then typeError "replace() takes no positional arguments"
    let c ← codeOf a[0]!
    let mut i := { c.info with remade := true }
    let num (v : Value) (n : String) : M Nat := do
      let n' ← index v
      if n' > 0x7fffffff || n' < -0x80000000 then raise "OverflowError" s!"Python int too large to convert to C int"
      if n' < 0 then valueError s!"{n} must be a positive integer"
      return n'.toNat
    let s (v : Value) (n : String) : M String := do match v.prim with | .str s | .wide s => return s | _ => typeError s!"replace() argument '{n}' must be str, not {← typeName v}"
    let mut deep := false
    for (k, _) in kw do
      if ["co_code", "co_linetable", "co_exceptiontable", "co_consts", "co_names", "co_stacksize", "co_nlocals", "co_varnames", "co_cellvars", "co_freevars",
          "co_argcount", "co_kwonlyargcount", "co_flags"].contains k then deep := true
    let mut r : Raw := {}
    if deep then r ← rawOf a[0]!
    let mut vars := namesOf r 32
    let mut cells := namesOf r 64
    let mut frees := namesOf r 128
    let mut nlocals : Option Nat := none
    let mut names := false
    for (k, v) in kw do
      match k with
      | "co_name" => i := { i with name := ← s v k }
      | "co_qualname" => i := { i with qual := ← s v k }
      | "co_filename" => i := { i with file := ← s v k }
      | "co_argcount" => i := { i with npos := ← num v k }
      | "co_posonlyargcount" => i := { i with nposonly := ← num v k }
      | "co_kwonlyargcount" => i := { i with nkw := ← num v k }
      | "co_firstlineno" =>
        i := { i with line := ← num v k }
        -- the lines of `co_linetable` are counted from there: what runs takes them from it again
        if i.line != c.info.line && !deep then
          deep := true
          r ← rawOf a[0]!
      | "co_flags" =>
        let f ← num v k
        i := { i with flags := f, hasVar := f &&& 4 != 0, hasKw := f &&& 8 != 0 }
      | "co_nlocals" => nlocals := some (← num v k)
      | "co_stacksize" => r := { r with stack := ← num v k }
      | "co_code" => r := { r with code := ← bytesArg v "replace() argument 'co_code'" }
      | "co_linetable" => r := { r with lines := ← bytesArg v "replace() argument 'co_linetable'" }
      | "co_exceptiontable" => r := { r with excs := ← bytesArg v "replace() argument 'co_exceptiontable'" }
      | "co_consts" => r := { r with consts := ← tup v "replace() argument 'co_consts'" }
      | "co_names" => r := { r with names := ← strsOf v "replace() argument 'co_names'" }
      | "co_varnames" => vars := ← strsOf v "replace() argument 'co_varnames'"; names := true
      | "co_cellvars" => cells := ← strsOf v "replace() argument 'co_cellvars'"; names := true
      | "co_freevars" => frees := ← strsOf v "replace() argument 'co_freevars'"; names := true
      | _ => typeError s!"replace() got an unexpected keyword argument '{k}'"
    if deep then
      if let some n := nlocals then if n != vars.size then valueError "code: co_nlocals != len(co_varnames)"
      if names then r := { r with locals := plus vars cells frees }
      return ← build i r (some a[0]!)
    if i.nposonly > i.npos then raise "SystemError" "bad argument to internal function"
    return (← Compile.mkCode i c.body).self
  let free (i : CodeInfo) : Array String := i.caps.map fun (_, s) => i.slotNames[s]?.getD ""
  let cellN (i : CodeInfo) : Array String := i.cells.filterMap fun s => i.slotNames[s]?.filter fun n => !n.startsWith slotMark
  let key (c : VM.Code) : Value := let i := c.info; .tuple #[mkText i.name, .int i.npos, .int i.nposonly, .int i.nkw, .int i.flags, .int i.line]
  let names (c : VM.Code) : Value := let i := c.info; .tuple #[strs (i.names.filter (· != Compile.callsTracer)), strs (free i), strs (cellN i), strs i.slotNames]
  let eq (a b : Value) : M Bool := do
    if (← a.is b) then return true
    let x ← codeOf a
    let y ← codeOf b
    if !(← eqv (key x) (key y)) then return false
    let known := (x.info.raw.isSome || x.info.origin.isSome) && (y.info.raw.isSome || y.info.origin.isSome)
    if known then
      let p ← rawOf a
      let q ← rawOf b
      return ← sameRaw p q false
    if !(← eqv (names x) (names y)) then return false
    -- constants of different types differ, as do the statements they belong to
    if x.info.consts.size != y.info.consts.size || blockPos x.body != blockPos y.body then return false
    for u in x.info.consts, v in y.info.consts do
      if !isCls (typeOf u) (typeOf v) then return false
      if !(← eqv u v) then return false
    return true
  reg codeT "__eq__" fun a _ => do if isCls (typeOf a[1]!) codeT then return .bool (← eq a[0]! a[1]!) else return .notImpl
  reg codeT "__hash__" fun a _ => do
    let i := (← codeOf a[0]!).info
    let code ← if i.raw.isSome || i.origin.isSome then pure (← rawOf a[0]!).code else pure .empty
    return .int (← hashV (.tuple #[key (← codeOf a[0]!), .bytes code])).toInt64.toInt
  regStatic codeT "__new__" fun a kw => do
    if !kw.isEmpty then typeError "code() takes no keyword arguments"
    let a := a.extract 1 a.size
    if a.size < 16 then typeError s!"code expected at least 16 arguments, got {a.size}"
    if a.size > 18 then typeError s!"code expected at most 18 arguments, got {a.size}"
    let num (k : Nat) (n : String) : M Nat := do
      let v ← index a[k]!
      if v > 0x7fffffff || v < -0x80000000 then raise "OverflowError" "Python int too large to convert to C int"
      if v < 0 then valueError s!"code: {n} must not be negative"
      return v.toNat
    let str (k : Nat) : M String := do match a[k]!.prim with | .str s | .wide s => return s | _ => typeError s!"code() argument {k + 1} must be str, not {← typeName a[k]!}"
    let arg (k : Nat) := s!"code() argument {k + 1}"
    let npos ← num 0 "argcount"
    let nposonly ← num 1 "posonlyargcount"
    let nkw ← num 2 "kwonlyargcount"
    let nlocals ← num 3 "nlocals"
    let flags ← num 5 "flags"
    let vars ← strsOf a[9]! (arg 9)
    let frees ← if h : a.size > 16 then strsOf a[16] (arg 16) else pure #[]
    let cells ← if h : a.size > 17 then strsOf a[17] (arg 17) else pure #[]
    if nlocals != vars.size then valueError "code: co_nlocals != len(co_varnames)"
    let r : Raw := { code := ← bytesArg a[6]! (arg 6), lines := ← bytesArg a[14]! (arg 14), excs := ← bytesArg a[15]! (arg 15), consts := ← tup a[7]! (arg 7)
                     names := ← strsOf a[8]! (arg 8), stack := ← num 4 "stacksize", locals := plus vars cells frees }
    build { name := ← str 11, qual := ← str 12, file := ← str 10, line := ← num 13 "firstlineno", npos, nposonly, nkw, flags, hasVar := flags &&& 4 != 0, hasKw := flags &&& 8 != 0 } r none

end LeanPython.VM.Bytecode
