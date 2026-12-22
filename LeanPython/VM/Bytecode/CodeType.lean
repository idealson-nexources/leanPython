/- The bytecode side of code objects. Bytecode is worked out when it is asked for, from the source the code
comes from; what runs is the tree made by `Compile`. A code object built from bytecode runs when that bytecode is the
one of a code object already known, and raises otherwise. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Bytecode.Codegen
set_option autoImplicit false

namespace LeanPython.VM.Bytecode
open Std (HashMap)

-- ============================================================
-- Location table
-- ============================================================

/-- Run of code units with the same location. -/
structure Run where
  units : Nat
  /-- Last line given, also for code without a location. -/
  line : Int
  loc : Loc

def runs (t : ByteArray) (first : Int) : Array Run := Id.run do
  let mut out := #[]
  let mut line := first
  let mut i := 0
  let varint (i : Nat) : Nat × Nat := Id.run do
    let mut i := i
    let mut n := 0
    let mut sh := 0
    while i < t.size do
      let b := t.get! i
      n := n + ((b &&& 63).toNat <<< sh)
      sh := sh + 6
      i := i + 1
      if b &&& 64 == 0 then break
    return (n, i)
  let signed (n : Nat) : Int := if n % 2 == 1 then -(n / 2 : Nat) else (n / 2 : Nat)
  while i < t.size do
    let b := (t.get! i).toNat
    let code := (b >>> 3) &&& 15
    let units := (b &&& 7) + 1
    i := i + 1
    if code == 15 then out := out.push { units, line, loc := noLoc }
    else if code == 14 then
      let (d, j) := varint i
      let (e, j) := varint j
      let (c, j) := varint j
      let (ec, j) := varint j
      line := line + signed d
      i := j
      out := out.push { units, line, loc := { l := line, el := line + e, c := (c : Int) - 1, ec := (ec : Int) - 1 } }
    else if code == 13 then
      let (d, j) := varint i
      line := line + signed d
      i := j
      out := out.push { units, line, loc := { l := line, el := line, c := -1, ec := -1 } }
    else if code ≥ 10 then
      line := line + (code - 10 : Nat)
      if i + 1 < t.size then out := out.push { units, line, loc := { l := line, el := line, c := (t.get! i).toNat, ec := (t.get! (i + 1)).toNat } }
      i := i + 2
    else
      let s := if i < t.size then (t.get! i).toNat else 0
      let c := code * 8 + s / 16
      out := out.push { units, line, loc := { l := line, el := line, c, ec := c + s % 16 } }
      i := i + 1
  return out

-- ============================================================
-- Generation
-- ============================================================

/-- Results for the last modules: source, file, way of compiling. -/
initialize lastModules : Cell (List (Origin × String × Array (Option Code))) ← mkCell []

def moduleCodes (o : Origin) (file : String) : M (Array (Option Code)) := do
  let same (q : Origin) := q.mode == o.mode && q.optimize == o.optimize && q.topAwait == o.topAwait && q.annotations == o.annotations &&
    q.barry == o.barry && q.src == o.src
  if o.tree.isNone then
    if let some (_, _, cs) := (← lastModules.get).find? fun (q, f, _) => f == file && same q then return cs
  let mode := match o.mode with | 1 => SrcMode.eval | 2 => .single | _ => .exec
  let tree ← match o.tree with
    | some t => match ← (← unpackTree.get) (← t) mode with | some t => pure t | none => valueError "bad syntax tree"
    | none => parseSrc o.src file mode (barry := o.barry)
  match ← (Gen.program tree { optimize := o.optimize, interactive := o.mode == 2, topAwait := o.topAwait, annotations := o.annotations }).toBaseIO with
  | .error e => raise "SystemError" e
  | .ok cs =>
    if o.tree.isNone then lastModules.modify fun l => (o, file, cs) :: l.take 7
    return cs

partial def constant (kids : Array Value) (k : K) : M Value := do
  match k with
  | .none_ => return .none
  | .ellipsis => return .ellipsis
  | .bool b => return .bool b
  | .int n => return .int n
  | .float b => return .float (Float.ofBits b)
  | .complex a b => return .complex (Float.ofBits a) (Float.ofBits b)
  | .str s => return .str s
  | .bytes b => return .bytes b
  | .tuple ks => return .tuple (← ks.mapM (constant kids)).toArray
  | .fset ks =>
    let mut s := PSet.empty
    for k in ks do s ← setAdd s (← constant kids k)
    return .fset (← mkU s)
  | .code i =>
    for v in kids do
      if let .obj _ _ (.opq u) := v then
        if isCode v then if (← (u.ref VM.Code).get).info.ste == i then return v
    raise "NotImplementedError" "a code object of this constant has no counterpart"

/-- Code objects whose bytecode was asked for, by that bytecode. -/
initialize knownCodes : Cell (HashMap UInt64 (List (Raw × VM.Code))) ← mkCell {}

def cached (v : Value) : BaseIO (Option Raw) := do
  let .obj _ a _ := v | return none
  let some (.opq u) := (← rdDict a).getStr? "$raw" | return none
  return some (← (u.ref Raw).get)
def cache (v : Value) (r : Raw) : BaseIO Unit := do
  let .obj _ a _ := v | return
  modDict a (·.setStr "$raw" (.opq (← mkU r)))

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

partial def fill (cs : Array (Option Code)) (v : Value) : M Raw := do
  if let some r ← cached v then return r
  let c ← codeOf v
  let some (some b) := cs[c.info.ste]? | raise "NotImplementedError" s!"no bytecode for {c.info.qual}"
  let r : Raw := { code := b.code, lines := if ← noRanges then bareLines b.lines else b.lines, excs := b.excs, consts := ← b.consts.mapM (constant c.info.consts), names := b.names, stack := b.stack, locals := b.locals }
  cache v r
  knownCodes.modify fun m =>
    let h := hash r.code
    let l := m.getD h []
    if l.length ≥ 16 then m else m.insert h ((r, c) :: l)
  -- a tree would have to be read again for each function
  if c.info.origin.any (·.tree.isSome) then for k in r.consts do if isCode k then discard <| fill cs k
  return r

def rawOf (v : Value) : M Raw := do
  if let some r ← cached v then return r
  let i := (← codeOf v).info
  if let some r := i.raw then return r
  let some o := i.origin | raise "NotImplementedError" "bytecode of code without a source"
  fill (← moduleCodes o i.file) v

def runsOf (v : Value) : M (Array Run) := return runs (← rawOf v).lines (← codeOf v).info.line

/-- Code unit for a position of the running tree: an instruction with that location, else one of that line. -/
def unitAt (v : Value) (p : Nat) : M Nat := do
  let rs ← runsOf v
  let (l, el, c, ec) := unpackPos p
  let want : Loc := { l, el, c, ec }
  let mut at_ := 0
  let mut line : Option Nat := none
  for r in rs do
    if r.loc == want then return at_
    if line.isNone && r.loc.l == l && at_ > 0 then line := some at_
    at_ := at_ + r.units
  return line.getD 0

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
  if a.is b then return true
  if !isCls (typeOf a) (typeOf b) then return false
  match a, b with
  | .tuple xs, .tuple ys =>
    if xs.size != ys.size then return false
    for x in xs, y in ys do if !(← sameConst x y) then return false
    return true
  | .float x, .float y => return x.toBits == y.toBits
  | _, _ => eqv a b

def sameRaw (a b : Raw) : M Bool := do
  if a.code != b.code || a.excs != b.excs || a.names != b.names || a.locals != b.locals || a.consts.size != b.consts.size then return false
  for x in a.consts, y in b.consts do if !(← sameConst x y) then return false
  return true

/-- The code object described by `i` and `r`, running what `like`, or another code object with that bytecode, runs. -/
def build (i : CodeInfo) (r : Raw) (like : Option Value) : M Value := do
  let nargs := i.npos + i.nkw + (if i.hasVar then 1 else 0) + (if i.hasKw then 1 else 0)
  let vars := r.locals.filter (·.2 &&& 32 != 0)
  if i.nposonly > i.npos then raise "SystemError" "bad argument to internal function"
  if r.code.size % 2 != 0 then valueError "code: co_code is malformed"
  if nargs > vars.size then valueError "code: co_varnames is too small"
  let kindOf (f : Nat) : CodeKind := if f &&& 0x200 != 0 then .agen else if f &&& 0x80 != 0 then .coro else if f &&& 0x20 != 0 then .gen else .plain
  let mut found : Option VM.Code := none
  if let some v := like then if ← sameRaw r (← rawOf v) then found := some (← codeOf v)
  if found.isNone then
    for (q, c) in (← knownCodes.get).getD (hash r.code) [] do
      if found.isNone && c.info.kind == kindOf i.flags then if ← sameRaw r q then found := some c
  let params := (vars.extract 0 nargs).map (·.1)
  match found with
  | some c => if c.info.kind == kindOf i.flags && nargs ≤ c.info.slotNames.size then
      let params := if nargs == c.info.params.size then c.info.params else c.info.slotNames.extract 0 nargs
      return (← Compile.mkCode { c.info with
        name := i.name, qual := i.qual, file := i.file, line := i.line, npos := i.npos, nposonly := i.nposonly, nkw := i.nkw, hasVar := i.hasVar
        hasKw := i.hasKw, flags := i.flags, params, raw := some r } c.body).self
  | none => pure ()
  let frees := r.locals.filter (·.2 &&& 128 != 0)
  let n := r.locals.size - frees.size
  let info : CodeInfo := { i with
    params, slotNames := r.locals.map (·.1), consts := #[], names := r.names, kind := kindOf i.flags, origin := none, raw := some r
    cells := #[], caps := (Array.range frees.size).map fun k => (k, n + k), hasClass := false, useNs := false, doc := none }
  let first := (r.code.toList[0]?.getD 0).toNat
  let (cls, msg) := if first ≥ 177 && first ≤ 236 then ("SystemError", s!"{i.file}:{i.line}: unknown opcode {first}")
    else ("NotImplementedError", "running code built from CPython bytecode")
  let what : E := .const (← mkExcF (excT cls) #[.str msg] Dict.empty |> toM)
  return (← Compile.mkCode info (.mk #[.raise (some what) none] #[packPos i.line i.line 0 0] false)).self
where
  toM {α : Type} (x : M α) : M α := x

def strsOf (v : Value) (n : String) : M (Array String) := do
  let .tuple xs := v.prim | typeError s!"{n} must be tuple, not {← typeName v}"
  xs.mapM fun x => do match x.prim with | .str s => return s | _ => typeError s!"name tuples must contain only strings, not '{← typeName x}'"

/-- Variables of the frame with their kinds, from the names of the arguments and locals, cells and free variables. -/
def plus (vars cells frees : Array String) : Array (String × Nat) :=
  vars.map (fun n => (n, if cells.contains n then 96 else 32)) ++ (cells.filter (!vars.contains ·)).map (·, 64) ++ frees.map (·, 128)

def namesOf (r : Raw) (k : Nat) : Array String := (r.locals.filter (·.2 &&& k != 0)).map (·.1)

initialize do
  codeUnit.set unitAt
  let bytesArg (v : Value) (n : String) : M ByteArray := do match v.prim with | .bytes b => return b | _ => typeError s!"{n} must be bytes, not {← typeName v}"
  let tup (v : Value) (n : String) : M (Array Value) := do match v.prim with | .tuple b => return b | _ => typeError s!"{n} must be tuple, not {← typeName v}"
  let strs (a : Array String) : Value := .tuple (a.map .str)
  let get (n : String) (f : Raw → Value) := regGet codeT n (fun v => return f (← rawOf v)) none true
  get "co_code" (.bytes ·.code)
  get "_co_code_adaptive" (.bytes ·.code)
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
    let cells := i.cells.filterMap fun s => i.slotNames[s]?.filter fun n => !n.startsWith "$"
    if k == 64 then
      -- arguments keep their place among the variables
      let args := (i.cells.filter (· < i.params.size)).qsort (· < ·) |>.filterMap (i.slotNames[·]?)
      return args ++ cells.filter (!args.contains ·)
    if k == 128 then return i.caps.map fun (_, s) => i.slotNames[s]?.getD ""
    if i.flags &&& 2 == 0 then return #[]
    return (Array.range i.slotNames.size).filterMap fun k =>
      let n := i.slotNames[k]!
      if n.startsWith "$" || i.caps.any (·.2 == k) || (i.cells.contains k && k ≥ i.params.size) then none else some n
  regGet codeT "co_varnames" fun v => return strs (← shown v 32)
  regGet codeT "co_nlocals" fun v => return .int (← shown v 32).size
  regGet codeT "co_cellvars" fun v => return strs (← shown v 64)
  regGet codeT "co_freevars" fun v => return strs (← shown v 128)
  regGet codeT "co_lnotab" fun v => do
    issue "DeprecationWarning" "co_lnotab is deprecated, use co_lines instead."
    return .bytes (lnotab (← runsOf v) (← codeOf v).info.line)
  let opt (n : Int) : Value := if n == -1 then .none else .int n
  reg codeT "co_positions" fun a _ => do
    let mut out := #[]
    for r in ← runsOf a[0]! do
      let v := Value.tuple #[opt r.loc.l, opt r.loc.el, opt r.loc.c, opt r.loc.ec]
      for _ in [0:r.units] do out := out.push v
    mkIter "positions_iterator" (.arr out 0)
  reg codeT "co_lines" fun a _ => do
    let mut out : Array (Nat × Nat × Int) := #[]
    let mut at_ := 0
    for r in ← runsOf a[0]! do
      let stop := at_ + 2 * r.units
      match out.back? with
      | some (s, _, l) => if l == r.loc.l then out := out.pop.push (s, stop, l) else out := out.push (at_, stop, r.loc.l)
      | none => out := out.push (at_, stop, r.loc.l)
      at_ := stop
    mkIter "line_iterator" (.arr (out.map fun (s, e, l) => .tuple #[.int s, .int e, opt l]) 0)
  reg codeT "_varname_from_oparg" fun a _ => do
    let n ← index a[1]!
    let r ← rawOf a[0]!
    match if n < 0 then none else r.locals[n.toNat]? with
    | some (s, _) => return .str s
    | none => raise "IndexError" "tuple index out of range"
  reg codeT "replace" fun a kw => do
    if a.size > 1 then typeError s!"replace() takes 0 positional arguments but {a.size - 1} were given"
    let c ← codeOf a[0]!
    let mut i := c.info
    let num (v : Value) (n : String) : M Nat := do
      let n' ← index v
      if n' > 0x7fffffff || n' < -0x80000000 then raise "OverflowError" s!"Python int too large to convert to C int"
      if n' < 0 then valueError s!"{n} must be a positive integer"
      return n'.toNat
    let s (v : Value) (n : String) : M String := do match v.prim with | .str s => return s | _ => typeError s!"replace() argument '{n}' must be str, not {← typeName v}"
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
      | "co_firstlineno" => i := { i with line := ← num v k }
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
  let cellN (i : CodeInfo) : Array String := i.cells.filterMap fun s => i.slotNames[s]?.filter fun n => !n.startsWith "$"
  let key (c : VM.Code) : Value := let i := c.info; .tuple #[.str i.name, .int i.npos, .int i.nposonly, .int i.nkw, .int i.flags, .int i.line, strs i.names, strs (free i), strs (cellN i), strs i.slotNames]
  let eq (a b : Value) : M Bool := do
    if a.is b then return true
    let x ← codeOf a
    let y ← codeOf b
    if !(← eqv (key x) (key y)) then return false
    let known := (x.info.raw.isSome || x.info.origin.isSome) && (y.info.raw.isSome || y.info.origin.isSome)
    if known then
      let p ← rawOf a
      let q ← rawOf b
      return p.lines == q.lines && (← sameRaw p q)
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
    let str (k : Nat) : M String := do match a[k]!.prim with | .str s => return s | _ => typeError s!"code() argument {k + 1} must be str, not {← typeName a[k]!}"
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
