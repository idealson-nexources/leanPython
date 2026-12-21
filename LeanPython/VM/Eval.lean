/- The interpreter proper: expressions, statements, function calls, generators, imports. -/
import LeanPython.VM.Ops
import LeanPython.VM.Compile
import LeanPython.Parser.Core
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

instance : Nonempty Frame := ⟨⟨Classical.choice inferInstance, Classical.choice inferInstance, none, "", #[], "", none, 0, .unbound⟩⟩
/-- Frame of the running Python function, for `globals()`, `locals()` and tracebacks. -/
initialize curFrame : Cell (Option Frame) ← mkCell none
/-- Sources of the standard library modules written in Python. -/
initialize embedded : Cell (Std.HashMap String String) ← mkCell {}
/-- Native modules, completed by their embedded Python part if there is one. -/
initialize natives : Cell (Std.HashMap String (BaseIO Dict)) ← mkCell {}

unsafe def soleOwnerImpl (v : @& Value) : Bool := match v with
  | .gen _ r => isExclusiveUnsafe v && isExclusiveUnsafe r
  | _ => false
/-- Is this the only reference to a generator? -/
@[implemented_by soleOwnerImpl] opaque soleOwner (v : @& Value) : Bool

def lookupGlobal (globals : U) (n : String) : M Value := do
  let h := hashStr n
  let d ← rdDict globals
  match d.findStr h n with
  | some i => return d.entries[i]!.v
  | none =>
    let b ← rdDict builtinsD
    match b.findStr h n with
    | some i => return b.entries[i]!.v
    | none =>
      if n == "ExceptionGroup" || n == "BaseExceptionGroup" then
        -- defined in Python; loaded on first use
        discard <| (← importHook.get) "_excgroup"
        return ((← rdDict builtinsD).getStr? n).getD .none
      raise "NameError" s!"name '{n}' is not defined"

@[inline] def setLoc (fr : Frame) (i : Nat) (v : Value) : M Unit := do
  match (← fr.locals.get)[i]! with
  | .cell r => (r.ref Value).set v
  | _ => fr.locals.modify (·.set! i v)

@[inline] def rawLoc (fr : Frame) (i : Nat) : M Value := do
  match (← fr.locals.get)[i]! with
  | .cell r => (r.ref Value).get
  | v => return v

def getLoc (fr : Frame) (i : Nat) (n : String) : M Value := do
  match ← rawLoc fr i with
  | .unbound => raise "UnboundLocalError" s!"cannot access local variable '{n}' where it is not associated with a value"
  | v => return v

/-- Frame slots with fresh cells for captured variables, then the captured cells. -/
def mkLocals (i : CodeInfo) (args : Array Value) (caps : Array Value) : M (Array Value) := do
  let mut a := args ++ Array.replicate (i.slotNames.size - args.size) .unbound
  for c in i.cells do a := a.set! c (.cell (← mkU a[c]!))
  for h : k in [0:i.caps.size] do a := a.set! i.caps[k].2 caps[k]!
  return a

def plural (n : Nat) (s : String) : String := if n == 1 then s else s ++ "s"
def joinNames (l : List String) : String :=
  let q := l.map fun n => s!"'{n}'"
  match q.reverse with
  | [a, b] => s!"{b} and {a}"
  | a :: r@(_ :: _ :: _) => ", ".intercalate r.reverse ++ ", and " ++ a
  | _ => ", ".intercalate q

/-- Match arguments to parameters. -/
def bindArgs (fd : FuncData) (args : Array Value) (kw : Kw) : M (Array Value) := do
  let i := fd.code.info
  if kw.isEmpty && args.size == i.npos && i.nkw == 0 && !i.hasVar && !i.hasKw then return args
  let name := i.qual
  let mut a := args.extract 0 i.npos ++ Array.replicate (i.npos - args.size + i.nkw) .unbound
  if args.size > i.npos && !i.hasVar then
    let lo := i.npos - fd.defaults.size
    let given := s!"{args.size} {if args.size == 1 then "was" else "were"} given"
    typeError s!"{name}() takes {if fd.defaults.isEmpty then toString i.npos else s!"from {lo} to {i.npos}"} positional {plural i.npos "argument"} but {given}"
  let mut extra := Dict.empty
  let mut posAsKw := []
  for (k, v) in kw do
    match i.params.findIdx? (· == k) with
    | some j =>
      if j ≥ i.npos + i.nkw || j < i.nposonly then
        if i.hasKw then extra := extra.setStr k v
        else if j < i.nposonly then posAsKw := posAsKw ++ [k]
        else typeError s!"{name}() got an unexpected keyword argument '{k}'"
      else if !(a[j]! matches .unbound) then typeError s!"{name}() got multiple values for argument '{k}'"
      else a := a.set! j v
    | none =>
      if i.hasKw then extra := extra.setStr k v
      else typeError s!"{name}() got an unexpected keyword argument '{k}'"
  if !posAsKw.isEmpty then
    typeError s!"{name}() got some positional-only arguments passed as keyword arguments: '{", ".intercalate posAsKw}'"
  let mut missing := []
  for j in [0:i.npos] do
    if a[j]! matches .unbound then
      let first := i.npos - fd.defaults.size
      if j ≥ first then a := a.set! j fd.defaults[j - first]! else missing := missing ++ [i.params[j]!]
  if !missing.isEmpty then
    typeError s!"{name}() missing {missing.length} required positional {plural missing.length "argument"}: {joinNames missing}"
  for j in [0:i.nkw] do
    if a[i.npos + j]! matches .unbound then
      match fd.kwDefaults[j]?.getD none with
      | some v => a := a.set! (i.npos + j) v
      | none => missing := missing ++ [i.params[i.npos + j]!]
  if !missing.isEmpty then
    typeError s!"{name}() missing {missing.length} required keyword-only {plural missing.length "argument"}: {joinNames missing}"
  if i.hasVar then a := a.push (.tuple (args.extract i.npos args.size))
  if i.hasKw then a := a.push (← mkDict extra)
  return a

/-- Instantiate a raised class; reject non-exceptions. -/
def toExc (v : Value) : M Value := do
  match v with
  | .cls _ =>
    if !(← isSubclassRaw v baseExcT) then typeError "exceptions must derive from BaseException"
    let e ← call v #[]
    return e
  | .obj c _ _ => if ← isSubclassRaw c baseExcT then return v else typeError "exceptions must derive from BaseException"
  | _ => typeError "exceptions must derive from BaseException"

def setExcAttr (e : Value) (n : String) (v : Value) : BaseIO Unit := do
  if let .obj _ d _ := e then modDict d (·.setStr n v)

/-- Record `ctx` as the exception being handled when `e` was raised. -/
def setContext (e ctx : Value) : BaseIO Unit := do
  if ctx matches .none then return
  if e.is ctx then return
  if let .obj _ d _ := e then
    if ((← rdDict d).getStr? "__context__").isNone then modDict d (·.setStr "__context__" ctx)

/-- Does the last frame of `a` name the same function as the first of `b`? -/
def sameFrame (a b : Array Value) : Bool :=
  match a.back?.getD .none, b.getD 0 .none with
  | .tuple #[.str f, _, .str n], .tuple #[.str f', _, .str n'] => f == f' && n == n'
  | _, _ => false

/-- Remember where `e` was caught, for `traceback`. -/
def caught (e : Value) : BaseIO Unit := do
  let tb ← traceback.modifyGet fun t => (t, #[])
  let line ← curLine.get
  let here := match ← curFrame.get with
    | some f => #[(f.file, line, f.name)]
    | none => #[]
  let new : Array Value := (here ++ tb.reverse).map fun (f, l, n) => Value.tuple #[.str f, .int l, .str n]
  if let .obj _ d _ := e then
    let dict ← rdDict d
    -- an exception raised again keeps its inner frames; the frame that re-raised is already there
    let old : Array Value ← match dict.getStr? "__traceback__" with
      | some (.obj _ r _) => match (← rdDict r).getStr? "frames" with
        | some (.tuple fs) => pure fs
        | _ => pure #[]
      | _ => pure #[]
    let same := sameFrame new old
    if !(tb.isEmpty && same) then
      let items := (if same then new.pop else new) ++ old
      let r ← mkU (Dict.ofStrs [("frames", .tuple items), ("tb_lineno", .int (← curLine.get)), ("tb_next", .none)])
      modDict d (·.setStr "__traceback__" (.obj objectT r .unbound))

/-- Does exception `e` match the evaluated `except` clause? -/
partial def excMatches (e t : Value) : M Bool := do
  match t with
  | .tuple ts => ts.anyM (excMatches e ·)
  | .cls _ =>
    if !(← isSubclassRaw t baseExcT) then
      typeError "catching classes that do not inherit from BaseException is not allowed"
    isSubclassRaw (typeOf e) t
  | _ => typeError "catching classes that do not inherit from BaseException is not allowed"

def enterCtx (m : Value) : M (Value × Value) := do
  let some en ← special m "__enter__" | typeError s!"'{← typeName m}' object does not support the context manager protocol"
  let some ex ← special m "__exit__" | typeError s!"'{← typeName m}' object does not support the context manager protocol (missed __exit__ method)"
  return (← call en #[m], ex)

/-- Run `__exit__` for exception `e`; true if it is swallowed. -/
def exitCtx (m ex e : Value) : M Bool := do
  caught e
  let saved ← curExc.get
  curExc.set e
  let tb := (← getattr? e "__traceback__").getD .none
  try
    let r ← call ex #[m, typeOf e, e, tb]
    curExc.set saved
    truthy r
  catch e2 =>
    curExc.set saved
    setContext e2 e
    throw e2

inductive Step where
  | yield (v : Value) (stack : List K) (target : Option T) (sub : Option Value)
  | done (r : Except Value Value)
instance : Inhabited Step := ⟨.done (.ok .none)⟩

/-- Iterator driving an awaited object. -/
def awaitIter (v : Value) : M Value := do
  match v with
  | .gen 1 _ | .iter .. => return v
  | _ => match ← special v "__await__" with
    | some f => call f #[v]
    | none => match v with
      | .gen 0 _ => return v
      | _ => typeError s!"object {← typeName v} can't be used in 'await' expression"

/-- Resume a delegate of `yield from`/`await`. -/
partial def stepSub (it : Value) (inp : Except Value Value) : M (Value ⊕ Value) := do
  match it with
  | .gen _ r =>
    match ← (← genHook.get) r inp with
    | some y => return .inl y
    | none => return .inr (← (r.ref GenState).get).ret
  | .iter _ r =>
    match ← (r.ref Iter).get with
    | .agen (.gen k g) mode v =>
      let first ← match mode, inp with
        | 0, .ok _ => pure (Except.ok v)
        | 1, .ok _ => pure (.error v)
        | 2, .ok _ | 4, .ok _ => do
          if mode == 2 then pure (.error (← mkExc (excT "GeneratorExit") #[])) else pure (.ok .none)
        | _, i => pure i
      let closing := mode == 2 || mode == 4
      (r.ref Iter).set (.agen (.gen k g) (if closing then 4 else 3) .none)
      try
        match ← (← genHook.get) g first with
        | some y =>
          -- values coming from an awaited delegate are passed on, `yield` ends the step
          if (← (g.ref GenState).get).sub.isSome then return .inl y
          if closing then raise "RuntimeError" "async generator ignored GeneratorExit"
          return .inr y
        | none => if closing then return .inr .none else throw (← mkExc (excT "StopAsyncIteration") #[])
      catch e =>
        if closing && ((← isExc e "GeneratorExit") || (← isExc e "StopAsyncIteration")) then return .inr .none
        throw e
    | _ => match inp with
      | .ok _ => match ← next? it with
        | some y => return .inl y
        | none => return .inr .none
      | .error e => throw e
  | _ =>
    try
      match inp with
      | .ok .none => match ← special it "__next__" with
        | some f => return .inl (← call f #[it])
        | none => typeError s!"'{← typeName it}' object is not an iterator"
      | .ok v => return .inl (← callMeth it "send" #[v])
      | .error e =>
        if ← isExc e "GeneratorExit" then
          if let some c ← tryAttr it "close" then discard <| call c #[]
          throw e
        match ← tryAttr it "throw" with
        | some t => return .inl (← call t #[e])
        | none => throw e
    catch e =>
      if ← isExc e "StopIteration" then
        if let .error x := inp then if e.is x then throw e
        return .inr ((← excArgs e)[0]?.getD .none)
      throw e

def setStatus (r : U) (f : GenState → GenState) : BaseIO Unit := (r.ref GenState).modify f

def deadFrame : BaseIO Frame := return { locals := ← mkCell #[], globals := builtinsD, ns := none, file := "" }

mutual

partial def eval (fr : Frame) (e : E) : M Value := do
  match e with
  | .const v => return v
  | .loc i n => getLoc fr i n
  | .glob n => lookupGlobal fr.globals n
  | .name n slot => do
    if let some ns := fr.ns then
      if let some v := (← rdDict ns).getStr? n then return v
    if let some i := slot then
      match ← rawLoc fr i with
      | .unbound => pure ()
      | v => return v
    lookupGlobal fr.globals n
  | .bin op a b => do
    let x ← eval fr a
    let y ← eval fr b
    match op, x, y with
    | .add, .int m, .int n => return .int (m + n)
    | .sub, .int m, .int n => return .int (m - n)
    | .mult, .int m, .int n => return .int (m * n)
    | _, _, _ => binop op x y
  | .cmp a rest =>
    if h : rest.size = 1 then
      let (op, b) := rest[0]
      let x ← eval fr a
      compareOp op x (← eval fr b)
    else
      let mut x ← eval fr a
      let mut r := Value.bool true
      for (op, b) in rest do
        let y ← eval fr b
        r ← compareOp op x y
        if !(← truthy r) then return r
        x := y
      return r
  | .call f args => do
    let f ← eval fr f
    let mut a := Array.mkEmpty args.size
    for x in args do a := a.push (← eval fr x)
    callKw f a #[]
  | .meth o n args => do
    let o ← eval fr o
    let mut a := Array.mkEmpty args.size
    for x in args do a := a.push (← eval fr x)
    callMeth o n a
  | .attr o n => getattr (← eval fr o) n
  | .sub o i => do
    let o ← eval fr o
    getitem o (← eval fr i)
  | .and_ a b => do
    let x ← eval fr a
    if ← truthy x then eval fr b else return x
  | .or_ a b => do
    let x ← eval fr a
    if ← truthy x then return x else eval fr b
  | .un op a => do unop op (← eval fr a)
  | .ite c a b => do if ← truthy (← eval fr c) then eval fr a else eval fr b
  | .tuple es => return .tuple (← evalStar fr es)
  | .list es => mkList (← evalStar fr es)
  | .set es => do
    return .set (← mkU (← setOf (← evalStar fr es)))
  | .dict ps => do
    let mut d := Dict.empty
    for (k, v) in ps do
      match k with
      | some k =>
        let k ← eval fr k
        d ← dictSet d k (← eval fr v)
      | none => for (k, v) in ← mapItems (← eval fr v) do d ← dictSet d k v
    mkDict d
  | .callX f args kw => do
    let f ← eval fr f
    let a ← evalStar fr args
    callKw f a (← evalKw fr kw)
  | .slice a b c => return .slice (← eval fr a) (← eval fr b) (← eval fr c)
  | .star _ => typeError "can't use starred expression here"
  | .fstr ps => do
    let mut s := ""
    for p in ps do
      match ← eval fr p with
      | .str t => s := s ++ t
      | _ => pure ()
    return .str s
  | .fmt e conv spec => do
    let v ← eval fr e
    let v ← match conv with
      | some 'r' => return ← fin (.str (← reprV v)) spec
      | some 's' => pure (Value.str (← strV v))
      | some 'a' => pure (Value.str (escAscii (← reprV v)))
      | _ => pure v
    fin v spec
  | .walrus t e => do
    let v ← eval fr e
    assign fr t v
    return v
  | .super0 c s => do
    let cv ← getLoc fr c "__class__"
    return .super cv (← getLoc fr s "self")
  | .fn code dflts kwd ann => do
    let i := code.info
    let raw ← fr.locals.get
    let caps := i.caps.map fun (p, _) => raw[p]!
    let ds ← dflts.mapM (eval fr ·)
    let ks ← kwd.mapM fun k => k.mapM (eval fr ·)
    -- annotations capture through their own code; share this frame's slots
    let fd : FuncData := { code, defaults := ds, kwDefaults := ks, caps := if ann.isSome then caps.push (.tuple raw) else caps
                           globals := fr.globals, attrs := ← mkU Dict.empty, ann, ns := fr.ns }
    return .func (← mkU fd)
  | .comp kind fresh gens elt val => do
    for s in fresh do
      match (← fr.locals.get)[s]! with
      | .cell _ => do
        let c ← mkU Value.unbound
        fr.locals.modify (·.set! s (.cell c))
      | _ => fr.locals.modify (·.set! s .unbound)
    match kind with
    | 0 => do
      let acc ← mkCell (#[] : Array Value)
      runComp fr gens 0 do
        let v ← eval fr elt
        acc.modify (·.push v)
      mkList (← acc.get)
    | 1 => do
      let acc ← mkCell PSet.empty
      runComp fr gens 0 do
        let v ← eval fr elt
        acc.set (← setAdd (← acc.get) v)
      return .set (← mkU (← acc.get))
    | _ => do
      let r ← mkU Dict.empty
      runComp fr gens 0 do
        let k ← eval fr elt
        dictSetR r k (← eval fr val)
      return .dict r
  | .cls code bases kw cell => evalClass fr code bases kw cell
  | .annDict items => do
    let mut d := Dict.empty
    for (n, e, txt) in items do
      let v ← try eval fr e
        catch ex =>
          if (← isExc ex "NameError") || (← isExc ex "AttributeError") || (← isExc ex "TypeError") then pure (.str txt) else throw ex
      d := d.setStr n v
    mkDict d
where
  fin (v : Value) (spec : Option E) : M Value := do
    match spec with
    | none => match v with
      | .str _ => return v
      | _ => return .str (← formatV v "")
    | some s => match ← eval fr s with
      | .str sp => return .str (← formatV v sp)
      | _ => return v
  escAscii (s : String) : String :=
    s.foldl (fun acc c => if c.toNat < 127 then acc.push c else
      acc ++ (if c.toNat < 256 then "\\x" ++ hexPad c.toNat 2 else if c.toNat < 65536 then "\\u" ++ hexPad c.toNat 4 else "\\U" ++ hexPad c.toNat 8)) ""

partial def mapItems (v : Value) : M (Array (Value × Value)) := do
  match v.prim with
  | .dict r => return (← rdDict r).items
  | _ => match ← tryAttr v "keys" with
    | some k => (← toArr (← call k #[])).mapM fun k => return (k, ← getitem v k)
    | none => typeError s!"'{← typeName v}' object is not a mapping"

partial def evalStar (fr : Frame) (es : Array E) : M (Array Value) := do
  let mut a := Array.mkEmpty es.size
  for e in es do
    match e with
    | .star x => a := a ++ (← toArr (← eval fr x))
    | _ => a := a.push (← eval fr e)
  return a

partial def evalKw (fr : Frame) (kw : Array (Option String × E)) : M Kw := do
  let mut out : Kw := #[]
  for (n, e) in kw do
    let v ← eval fr e
    match n with
    | some n => out := out.push (n, v)
    | none =>
      for (k, x) in ← mapItems v do
        match k.prim with
        | .str s =>
          if out.any (·.1 == s) then typeError s!"got multiple values for keyword argument '{s}'"
          out := out.push (s, x)
        | _ => typeError "keywords must be strings"
  return out

partial def runComp (fr : Frame) (gens : Array G) (i : Nat) (leaf : M Unit) : M Unit := do
  if h : i < gens.size then
    let .mk t it ifs := gens[i]
    forEach (← eval fr it) fun v => do
      assign fr t v
      for c in ifs do
        if !(← truthy (← eval fr c)) then return true
      runComp fr gens (i + 1) leaf
      return true
  else leaf

partial def evalClass (fr : Frame) (code : Code) (bases : Array E) (kw : Array (Option String × E)) (cell : Nat) : M Value := do
  let i := code.info
  let orig ← evalStar fr bases
  let kwv ← evalKw fr kw
  let mut bs := #[]
  for b in orig do
    match b with
    | .cls _ => bs := bs.push b
    | _ => match ← tryAttr b "__mro_entries__" with
      | some f => bs := bs ++ (← toArr (← call f #[.tuple orig]))
      | none => typeError s!"bases must be types"
  let mut mt := (kwv.find "metaclass").getD typeT
  let kwv := kwv.filter (·.1 != "metaclass")
  for b in bs do
    let m ← typeOfM b
    if ← isSubclassRaw m mt then mt := m
    else if !(← isSubclassRaw mt m) then
      typeError "metaclass conflict: the metaclass of a derived class must be a (non-strict) subclass of the metaclasses of all its bases"
  let nsv ← match ← (if isCls mt typeT then pure none else clsAttrOf mt "__prepare__") with
    | some p => callKw p #[.str i.name, .tuple bs] kwv
    | none => pure (.dict (← mkU Dict.empty))
  let .dict ns := nsv.prim | typeError s!"{← strV (← getattr mt "__name__")}.__prepare__() must return a mapping, not {← typeName nsv}"
  modDict ns (·.setStr "__module__" (((← rdDict fr.globals).getStr? "__name__").getD (.str "__main__")))
  modDict ns (·.setStr "__qualname__" (.str i.qual))
  if orig.any (fun b => !(b matches .cls _)) then modDict ns (·.setStr "__orig_bases__" (.tuple orig))
  let raw ← fr.locals.get
  let locals ← mkLocals i #[] (i.caps.map fun (p, _) => raw[p]!)
  let fr' : Frame := { locals := ← mkCell locals, globals := fr.globals, ns := some ns, file := i.file, name := i.name, back := ← curFrame.get, callLine := ← curLine.get,
                       nsObj := if nsv matches .dict _ then .unbound else nsv }
  discard <| execBlock fr' code.body
  let c ← if isCls mt typeT then newClass mt i.name bs ns kwv
    else callKw mt #[.str i.name, .tuple bs, nsv] kwv
  setLoc fr' cell c
  return c
where
  clsAttrOf (c : Value) (n : String) : M (Option Value) := do
    match c with
    | .cls r => match ← lookupMro c n with
      | some _ => clsAttr r n
      | none => return none
    | _ => return none

partial def assign (fr : Frame) (t : T) (v : Value) : M Unit := do
  match t with
  | .loc i => setLoc fr i v
  | .glob n => modDict fr.globals (·.setStr n v)
  | .name n => match fr.nsObj with
    | .unbound => modDict (fr.ns.getD fr.globals) (·.setStr n v)
    | o => setitem o (.str n) v
  | .attr o n => setattr (← eval fr o) n v
  | .sub o i => do
    let o ← eval fr o
    setitem o (← eval fr i) v
  | .seq ts star => do
    let xs ← match v with
      | .tuple a => pure a
      | .list r => rdList r
      | _ => match ← iterOpt v with
        | some it => toArr it
        | none => typeError s!"cannot unpack non-iterable {← typeName v} object"
    match star with
    | none =>
      if xs.size < ts.size then valueError s!"not enough values to unpack (expected {ts.size}, got {xs.size})"
      if xs.size > ts.size then valueError s!"too many values to unpack (expected {ts.size})"
      for h : i in [0:ts.size] do assign fr ts[i] xs[i]!
    | some k =>
      if xs.size + 1 < ts.size then valueError s!"not enough values to unpack (expected at least {ts.size - 1}, got {xs.size})"
      let after := ts.size - k - 1
      for i in [0:k] do assign fr ts[i]! xs[i]!
      assign fr ts[k]! (← mkList (xs.extract k (xs.size - after)))
      for i in [0:after] do assign fr ts[k + 1 + i]! xs[xs.size - after + i]!

partial def delTarget (fr : Frame) (t : T) : M Unit := do
  match t with
  | .loc i => do
    if (← rawLoc fr i) matches .unbound then discard <| getLoc fr i (fr.names[i]?.getD "?")
    setLoc fr i .unbound
  | .glob n | .name n => do
    let d := match t with | .name _ => fr.ns.getD fr.globals | _ => fr.globals
    if ((← rdDict d).getStr? n).isNone then raise "NameError" s!"name '{n}' is not defined"
    modDict d (·.eraseStr n)
  | .attr o n => delattr (← eval fr o) n
  | .sub o i => do
    let o ← eval fr o
    delitem o (← eval fr i)
  | .seq ts _ => ts.forM (delTarget fr ·)

/-- Unbind the name of an `except … as` clause. -/
partial def unbind (fr : Frame) (t : Option T) : M Unit := do
  match t with
  | none => pure ()
  | some (.loc i) => setLoc fr i .unbound
  | some (.name n) => modDict (fr.ns.getD fr.globals) (·.eraseStr n)
  | some (.glob n) => modDict fr.globals (·.eraseStr n)
  | _ => pure ()

partial def augment (op : BinOp) (a b : Value) : M Value := do
  match op, a with
  | .add, .int m => if let .int n := b then return .int (m + n)
  | .add, .list r => do
    let xs ← toArr b
    (r.ref (Array Value)).modify (· ++ xs)
    return a
  | .add, .bytearray r => if let some x ← bytesOf? b then
      (r.ref ByteArray).modify (· ++ x)
      return a
  | .mult, .list r => if let some n ← index? b then
      (r.ref (Array Value)).modify (repArr · n)
      return a
  | .bitOr, .dict r => do
    for (k, v) in ← mapItems b do dictSetR r k v
    return a
  | _, .set r =>
    if let some v ← (← binHook.get) op a b then
      if let .set s := v then
        (r.ref PSet).set (← rdSet s)
        return a
  | _, .obj .. =>
    if let some f ← special a (opNames op).2.2.1 then
      match ← call f #[a, b] with
      | .notImpl => pure ()
      | r => return r
  | _, _ => pure ()
  binop op a b true

partial def execBlock (fr : Frame) (b : Block) : M Flow := do
  let .mk ss lines _ := b
  let n := ss.size
  let rec go (i : Nat) : M Flow := do
    if h : i < ss.size then
      curLine.set lines[i]!
      match ← exec fr ss[i] with
      | .next => go (i + 1)
      | f => return f
    else return .next
  if n == 0 then return .next else go 0

/-- A generator nobody else can reach is closed when its loop is left early, as CPython does
when the last reference goes away. -/
partial def closeDropped (it : @& Value) : M Unit := do
  if soleOwner it then discard <| callMeth it "close" #[]

partial def forLoop (fr : Frame) (t : T) (body : Block) (next : M (Option Value)) : M Flow := do
  match ← next with
  | none => return .next
  | some v =>
    assign fr t v
    match ← execBlock fr body with
    | .next | .cont => forLoop fr t body next
    | f => return f

partial def rangeLoop (fr : Frame) (t : T) (body : Block) (x step : Int) (n : Nat) : M Flow := do
  match n with
  | 0 => return .next
  | n + 1 =>
    assign fr t (.int x)
    match ← execBlock fr body with
    | .next | .cont => rangeLoop fr t body (x + step) step n
    | f => return f

partial def exec (fr : Frame) (s : S) : M Flow := do
  match s with
  | .expr e => do discard <| eval fr e; return .next
  | .assign ts e => do
    let v ← eval fr e
    for t in ts do assign fr t v
    return .next
  | .ret e => return .ret (← eval fr e)
  | .ite c a b => do if ← truthy (← eval fr c) then execBlock fr a else execBlock fr b
  | .aug t op e => do
    match t with
    | .loc i => do
      let x ← getLoc fr i (fr.names[i]?.getD "?")
      let y ← eval fr e
      match op, x, y with
      | .add, .str a, .str b =>
        -- drop the slot's reference first, so appending can happen in place
        setLoc fr i .none
        setLoc fr i (.str (a ++ b))
      | _, _, _ => setLoc fr i (← augment op x y)
    | .glob n => do assign fr t (← augment op (← lookupGlobal fr.globals n) (← eval fr e))
    | .name n => do assign fr t (← augment op (← eval fr (.name n none)) (← eval fr e))
    | .attr o n => do
      let o ← eval fr o
      let x ← getattr o n
      setattr o n (← augment op x (← eval fr e))
    | .sub o i => do
      let o ← eval fr o
      let i ← eval fr i
      let x ← getitem o i
      setitem o i (← augment op x (← eval fr e))
    | .seq .. => typeError "illegal target for augmented assignment"
    return .next
  | .loop c body orelse => do
    let rec go : M Flow := do
      if ← truthy (← eval fr c) then
        match ← execBlock fr body with
        | .next | .cont => go
        | .brk => return .next
        | f => return f
      else execBlock fr orelse
    go
  | .for_ t it body orelse => do
    let v ← eval fr it
    let r ← match v with
      | .range a b s => rangeLoop fr t body a s (rangeLen a b s)
      | _ => do
        let it ← getIter v
        let r ← forLoop fr t body (next? it)
        unless r matches .next do closeDropped it
        pure r
    match r with
    | .next => execBlock fr orelse
    | .brk => return .next
    | f => return f
  | .pass => return .next
  | .brk => return .brk
  | .cont => return .cont
  | .with_ ctx t body => do
    let m ← eval fr ctx
    let (v, ex) ← enterCtx m
    let r ← try
        if let some t := t then assign fr t v
        Except.ok <$> execBlock fr body
      catch e => pure (.error e)
    match r with
    | .ok f => discard <| call ex #[m, .none, .none, .none]; return f
    | .error e => if ← exitCtx m ex e then return .next else throw e
  | .try_ body hs orelse fin star => do
    if fin.size == 0 then execTry fr body hs orelse star
    else
      let r ← try Except.ok <$> execTry fr body hs orelse star catch e => pure (.error e)
      let tb ← traceback.get
      let line ← curLine.get
      match ← execBlock fin (fr := fr) with
      | .next => match r with
        | .ok f => return f
        | .error e => traceback.set tb; curLine.set line; throw e
      | f => return f
  | .raise e cause => do
    match e with
    | none => match ← curExc.get with
      | .none => raise "RuntimeError" "No active exception to reraise"
      | e => throw e
    | some e =>
      let x ← toExc (← eval fr e)
      if let some c := cause then
        let c ← match ← eval fr c with
          | .none => pure .none
          | c => toExc c
        setExcAttr x "__cause__" c
        setExcAttr x "__suppress_context__" (.bool true)
      setContext x (← curExc.get)
      throw x
  | .assert e m => do
    if !(← truthy (← eval fr e)) then
      throw (← mkExc (excT "AssertionError") (← m.toArray.mapM (eval fr ·)))
    return .next
  | .del ts => do ts.forM (delTarget fr ·); return .next
  | .import_ n full t => do
    let m ← (← importHook.get) n
    let m ← if full then pure m else do (← importHook.get) (n.splitOn ".").head!
    assign fr t m
    return .next
  | .importFrom m level names => do
    let full ← absName fr m level
    let md ← (← importHook.get) full
    for (n, t) in names do
      let v ← match ← tryAttr md n with
        | some v => pure v
        | none =>
          try (← importHook.get) (full ++ "." ++ n)
          catch e =>
            if (← isExc e "ModuleNotFoundError") && (← moduleOf e) == full ++ "." ++ n then
              raise "ImportError" s!"cannot import name '{n}' from '{full}' ({← fileOf md})"
            else throw e
      assign fr t v
    return .next
  | .importStar m level => do
    let md ← (← importHook.get) (← absName fr m level)
    let .module d := md | return .next
    let d ← rdDict d
    let names ← match d.getStr? "__all__" with
      | some a => strsOf a
      | none => pure (d.keys.filterMap fun k => match k with
        | .str s => if s.startsWith "_" then none else some s
        | _ => none)
    for n in names do modDict (fr.ns.getD fr.globals) (·.setStr n (← getattr md n))
    return .next
  | .match_ e cs => do
    match ← findCase fr (← eval fr e) cs with
    | some b => execBlock fr b
    | none => return .next
  | .yield_ .. | .yieldFrom .. => raise "SystemError" "yield outside a generator"
where
  moduleOf (e : Value) : M String := do
    match ← getattr? e "name" with | some (.str s) => return s | _ => return ""
  fileOf (m : Value) : M String := do
    match ← getattr? m "__file__" with | some (.str s) => return s | _ => return "unknown location"

partial def absName (fr : Frame) (m : String) (level : Nat) : M String := do
  if level == 0 then return m
  let some (.str pkg) := (← rdDict fr.globals).getStr? "__package__" | raise "ImportError" "attempted relative import with no known parent package"
  if pkg.isEmpty then raise "ImportError" "attempted relative import with no known parent package"
  let parts := pkg.splitOn "."
  if level > parts.length then raise "ImportError" "attempted relative import beyond top-level package"
  let base := ".".intercalate (parts.take (parts.length + 1 - level))
  return if m.isEmpty then base else base ++ "." ++ m

partial def findHandler (fr : Frame) (hs : Array H) (e : Value) : M (Option (Option T × Block)) := do
  for h in hs do
    let .mk ty name body := h
    let ok ← match ty with
      | none => pure true
      | some t => excMatches e (← eval fr t)
    if ok then return some (name, body)
  return none

partial def execTry (fr : Frame) (body : Block) (hs : Array H) (orelse : Block) (star : Bool) : M Flow := do
  let r ← try Except.ok <$> execBlock fr body catch e => pure (.error e)
  match r with
  | .ok .next => execBlock fr orelse
  | .ok f => return f
  | .error e =>
    if hs.isEmpty then throw e
    if star then return ← execStar fr hs e
    let d ← depth.get
    match ← findHandler fr hs e with
    | none => throw e
    | some (name, b) =>
      depth.set d
      caught e
      let saved ← curExc.get
      curExc.set e
      if let some t := name then assign fr t e
      try
        let f ← execBlock fr b
        curExc.set saved
        unbind fr name
        return f
      catch e2 =>
        curExc.set saved
        setContext e2 e
        unbind fr name
        throw e2

/-- `except*`: each clause handles its part of the group. -/
partial def execStar (fr : Frame) (hs : Array H) (e : Value) : M Flow := do
  caught e
  let grp ← isSubclassRaw (typeOf e) (excT "BaseExceptionGroup")
  let mut rest := e
  if !grp then
    let n := if ← isExc e "Exception" then "ExceptionGroup" else "BaseExceptionGroup"
    rest ← call (← lookupGlobal builtinsD n) #[.str "", ← mkList #[e]]
  let mut raised := #[]
  for h in hs do
    let .mk ty name body := h
    if rest matches .none then break
    let t ← match ty with | some t => eval fr t | none => pure (excT "BaseException")
    let .tuple sp ← callMeth rest "split" #[t] | break
    if sp[0]! matches .none then continue
    rest := sp[1]!
    let saved ← curExc.get
    curExc.set sp[0]!
    if let some n := name then assign fr n sp[0]!
    try discard <| execBlock fr body
    catch x => raised := raised.push x
    curExc.set saved
    unbind fr name
  if raised.isEmpty then
    if rest matches .none then return .next
    throw (if grp then rest else e)
  if raised.size == 1 && rest matches .none then throw raised[0]!
  throw (← call (← lookupGlobal builtinsD "ExceptionGroup") #[.str "", ← mkList (if rest matches .none then raised else raised.push rest)])

partial def findCase (fr : Frame) (v : Value) (cs : Array C) : M (Option Block) := do
  for c in cs do
    let .mk p g b := c
    if ← matchP fr p v then
      if ← (match g with | some g => do truthy (← eval fr g) | none => pure true) then return some b
  return none

partial def matchP (fr : Frame) (p : P) (v : Value) : M Bool := do
  match p with
  | .wild => return true
  | .val e => match ← eval fr e with
    | x@.none | x@(.bool _) => return v.is x
    | x => eqv v x
  | .cap t q => do
    if let some q := q then if !(← matchP fr q v) then return false
    assign fr t v
    return true
  | .star _ => return false
  | .or ps => ps.anyM (matchP fr · v)
  | .seq ps => do
    let xs ← match v.prim with
      | .tuple a => pure a
      | .list r => rdList r
      | .range .. => toArr v
      | _ => if (← isAbc v "Sequence") then toArr v else return false
    match ps.findIdx? fun p => match p with | .star _ => true | _ => false with
    | none =>
      if xs.size != ps.size then return false
      for h : i in [0:ps.size] do if !(← matchP fr ps[i] xs[i]!) then return false
      return true
    | some k =>
      if xs.size + 1 < ps.size then return false
      let after := ps.size - k - 1
      for i in [0:k] do if !(← matchP fr ps[i]! xs[i]!) then return false
      for i in [0:after] do if !(← matchP fr ps[k + 1 + i]! xs[xs.size - after + i]!) then return false
      if let .star (some t) := ps[k]! then assign fr t (← mkList (xs.extract k (xs.size - after)))
      return true
  | .map ks ps rest => do
    let isD ← match v.prim with
      | .dict _ => pure true
      | _ => isAbc v "Mapping"
    if !isD then return false
    let mut keys := #[]
    for h : i in [0:ks.size] do
      let k ← eval fr ks[i]
      keys := keys.push k
      if !(← contains v k) then return false
      if !(← matchP fr ps[i]! (← getitem v k)) then return false
    if let some t := rest then
      let mut d := Dict.empty
      for (k, x) in ← mapItems v do
        if !(← keys.anyM (eqv k ·)) then d ← dictSet d k x
      assign fr t (← mkDict d)
    return true
  | .cls c pos names pats => do
    let c ← eval fr c
    if !(← isInstance v c) then return false
    if !pos.isEmpty then
      if [intT, boolT, floatT, strT, bytesT, bytearrayT, listT, tupleT, dictT, setT, fsetT].any (isCls c ·) then
        if pos.size > 1 then typeError "too many positional sub-patterns"
        if !(← matchP fr pos[0]! v) then return false
      else
        let ma ← match ← getattr? c "__match_args__" with
          | some a => strsOf a
          | none => pure #[]
        if pos.size > ma.size then
          typeError s!"{← clsName c}() accepts {ma.size} positional sub-patterns ({pos.size} given)"
        for h : i in [0:pos.size] do
          match ← tryAttr v ma[i]! with
          | some x => if !(← matchP fr pos[i] x) then return false
          | none => return false
    for h : i in [0:names.size] do
      match ← tryAttr v names[i] with
      | some x => if !(← matchP fr pats[i]! x) then return false
      | none => return false
    return true
where
  isAbc (v : Value) (n : String) : M Bool := do
    match v with
    | .obj .. => isInstance v (← getattr (← (← importHook.get) "collections.abc") n)
    | _ => return false

-- ------------------------------------------------------------
-- Functions
-- ------------------------------------------------------------

partial def runBody (fr : Frame) (code : Code) : M Value := do
  let d ← depth.get
  if d ≥ (← recLimit.get) then raise "RecursionError" "maximum recursion depth exceeded"
  depth.set (d + 1)
  let line ← curLine.get
  let caller ← curFrame.get
  curFrame.set (some fr)
  try
    let f ← execBlock fr code.body
    depth.set d
    curLine.set line
    curFrame.set caller
    match f with
    | .ret v => return v
    | _ => return .none
  catch e =>
    traceback.modify (·.push (code.info.file, ← curLine.get, code.info.name))
    depth.set d
    curLine.set line
    curFrame.set caller
    throw e

partial def callFunc (r : U) (args : Array Value) (kw : Kw) : M Value := do
  let fd ← (r.ref FuncData).get
  let i := fd.code.info
  let a ← bindArgs fd args kw
  let locals ← mkLocals i a fd.caps
  let fr : Frame := { locals := ← mkCell locals, globals := fd.globals, ns := if i.useNs then fd.ns else none, file := i.file, names := i.slotNames, name := i.name,
                      back := ← curFrame.get, callLine := ← curLine.get }
  match i.kind with
  | .plain => runBody fr fd.code
  | k => return .gen (match k with | .gen => 0 | .coro => 1 | _ => 2) (← mkU
      ({ frame := { fr with back := none }, stack := [.block fd.code.body 0], status := .created, name := i.qual } : GenState))

-- ------------------------------------------------------------
-- Generators
-- ------------------------------------------------------------

partial def genResume (r : U) (inp : Except Value Value) : M (Option Value) := do
  let st ← (r.ref GenState).get
  match st.status with
  | .running => valueError "generator already executing"
  | .done => match inp with
    | .ok _ => setStatus r ({ · with ret := .none }); return none
    | .error e => throw e
  | .created =>
    match inp with
    | .ok .none => pure ()
    | .ok _ => typeError "can't send non-None value to a just-started generator"
    | .error e =>
      setStatus r fun s => { s with status := .done, stack := [] }
      throw e
  | .suspended => pure ()
  -- take the stack out of the shared state while running
  setStatus r fun s => { s with status := .running, stack := [], target := none, sub := none }
  let d ← depth.get
  let line ← curLine.get
  let caller ← curFrame.get
  let fr := { st.frame with back := caller, callLine := line }
  let outerExc ← curExc.get
  if d ≥ (← recLimit.get) then
    setStatus r fun s => { s with status := .done }
    raise "RecursionError" "maximum recursion depth exceeded"
  depth.set (d + 1)
  curFrame.set (some fr)
  if !(st.exc matches .none) then curExc.set st.exc
  let step ← try
      match st.sub with
      | some sub => delegate fr st.stack st.target sub inp
      | none => match inp with
        | .ok v =>
          if let some t := st.target then assign fr t v
          genRun fr st.stack (.ok .next)
        | .error e => genRun fr st.stack (.error e)
    catch e => pure (.done (.error e))
  let inner ← curExc.get
  curExc.set outerExc
  depth.set d
  curFrame.set caller
  let gline ← curLine.get
  curLine.set line
  match step with
  | .yield v stack target sub =>
    setStatus r fun s => { s with status := .suspended, stack, target, sub, exc := if inner.is outerExc then .none else inner }
    return some v
  | .done res =>
    let dead ← deadFrame
    setStatus r fun s => { s with status := .done, stack := [], frame := dead, exc := .none }
    match res with
    | .ok v => setStatus r ({ · with ret := v }); return none
    | .error e =>
      traceback.modify (·.push (fr.file, gline, (st.name.splitOn ".").getLastD st.name))
      if ← isExc e "StopIteration" then
        let x ← mkExc (excT "RuntimeError") #[.str "generator raised StopIteration"]
        setExcAttr x "__cause__" e
        setContext x e
        throw x
      throw e

/-- Resume the delegate; on completion continue the generator body. -/
partial def delegate (fr : Frame) (stack : List K) (t : Option T) (sub : Value) (inp : Except Value Value) : M Step := do
  let r ← try Except.ok <$> stepSub sub inp catch e => pure (.error e)
  match r with
  | .ok (.inl y) => return .yield y stack t (some sub)
  | .ok (.inr v) =>
    if let some t := t then assign fr t v
    genRun fr stack (.ok .next)
  | .error e => genRun fr stack (.error e)

partial def genRun (fr : Frame) (stack : List K) (flow : Except Value Flow) : M Step := do
  match stack with
  | [] => match flow with
    | .ok (.ret v) => return .done (.ok v)
    | .ok _ => return .done (.ok .none)
    | .error e => return .done (.error e)
  | k :: ks =>
    /- errors while advancing a construct unwind from `under` -/
    let guarded (under : List K) (x : M (List K × Except Value Flow)) : M Step := do
      let r ← try x catch e => pure (under, .error e)
      genRun fr r.1 r.2
    match k with
    | .block b i => match flow with
      | .ok .next =>
        let .mk ss lines _ := b
        if h : i < ss.size then
          curLine.set lines[i]!
          let rest := K.block b (i + 1) :: ks
          match ss[i] with
          | .yield_ t e =>
            match ← (try Except.ok <$> eval fr e catch e => pure (.error e)) with
            | .ok v => return .yield v rest (some t) none
            | .error e => genRun fr rest (.error e)
          | .yieldFrom t e aw =>
            match ← (try do
                let v ← eval fr e
                Except.ok <$> (if aw then awaitIter v else getIter v) catch e => pure (.error e)) with
            | .ok it => delegate fr rest (some t) it (.ok .none)
            | .error e => genRun fr rest (.error e)
          | .ite c a b' =>
            if a.susp || b'.susp then
              guarded rest do return (.block (if ← truthy (← eval fr c) then a else b') 0 :: rest, .ok .next)
            else plain rest ss[i]
          | .loop c body e => if body.susp || e.susp then genRun fr (.loop c body e :: rest) (.ok .next) else plain rest ss[i]
          | .for_ t it body e =>
            if body.susp || e.susp then guarded rest do return (.for_ t (← getIter (← eval fr it)) body e :: rest, .ok .next)
            else plain rest ss[i]
          | .with_ ctx t body =>
            if body.susp then
              let r ← try
                  let m ← eval fr ctx
                  Except.ok <$> (return (m, ← enterCtx m))
                catch e => pure (.error e)
              match r with
              | .error e => genRun fr rest (.error e)
              | .ok (m, v, ex) =>
                let under := .with_ m ex :: rest
                guarded under do
                  if let some t := t then assign fr t v
                  return (.block body 0 :: under, .ok .next)
            else plain rest ss[i]
          | .try_ body hs e f star =>
            if body.susp || e.susp || f.susp || hs.any (fun (.mk _ _ b) => b.susp) then
              genRun fr (.block body 0 :: .try_ hs e f star :: rest) (.ok .next)
            else plain rest ss[i]
          | .match_ e cs =>
            if cs.any (fun (.mk _ _ b) => b.susp) then
              guarded rest do
                match ← findCase fr (← eval fr e) cs with
                | some b => return (.block b 0 :: rest, .ok .next)
                | none => return (rest, .ok .next)
            else plain rest ss[i]
          | s => plain rest s
        else genRun fr ks flow
      | _ => genRun fr ks flow
    | .loop c body e => match flow with
      | .ok .next | .ok .cont =>
        guarded ks do
          if ← truthy (← eval fr c) then return (.block body 0 :: k :: ks, .ok .next)
          else return (.block e 0 :: ks, .ok .next)
      | .ok .brk => genRun fr ks (.ok .next)
      | _ => genRun fr ks flow
    | .for_ t it body e => match flow with
      | .ok .next | .ok .cont =>
        guarded ks do
          match ← next? it with
          | some v =>
            assign fr t v
            return (.block body 0 :: k :: ks, .ok .next)
          | none => return (.block e 0 :: ks, .ok .next)
      | .ok .brk => guarded ks do closeDropped it; return (ks, .ok .next)
      | _ => genRun fr ks flow
    | .with_ m ex => match flow with
      | .error e => guarded ks do
          if ← exitCtx m ex e then return (ks, .ok .next) else return (ks, .error e)
      | f => guarded ks do
          discard <| call ex #[m, .none, .none, .none]
          return (ks, f)
    | .try_ hs e f star =>
      let ks' := if f.size == 0 then ks else .fin f :: ks
      match flow with
      | .ok .next => genRun fr (.block e 0 :: ks') flow
      | .ok _ => genRun fr ks' flow
      | .error x =>
        if hs.isEmpty then genRun fr ks' flow
        else guarded ks' do
          if star then return (ks', .ok (← execStar fr hs x))
          match ← findHandler fr hs x with
          | none => return (ks', flow)
          | some (name, b) =>
            caught x
            let saved ← curExc.get
            curExc.set x
            if let some t := name then assign fr t x
            return (.block b 0 :: .handler saved name :: ks', .ok .next)
    | .handler saved name =>
      if let .error e := flow then setContext e (← curExc.get)
      curExc.set saved
      unbind fr name
      genRun fr ks flow
    | .fin f => genRun fr (.block f 0 :: .after flow :: ks) (.ok .next)
    | .after f => match flow with
      | .ok .next => genRun fr ks f
      | _ => genRun fr ks flow
where
  plain (rest : List K) (s : S) : M Step := do
    let r ← try Except.ok <$> exec fr s catch e => pure (.error e)
    genRun fr rest r

end

/-- Evaluate annotation code: `caps` ends with the slots of the defining frame. -/
def runAnn (code : Code) (globals : U) (ns : Option U) (caps : Array Value) : M Value := do
  let i := code.info
  let raw := match caps.back? with | some (.tuple a) => a | _ => #[]
  let locals ← mkLocals i #[] (i.caps.map fun (p, _) => raw[p]?.getD .unbound)
  runBody { locals := ← mkCell locals, globals, ns, file := i.file } code

/-- Call a class: `__new__` then `__init__`. -/
def instantiate (c : Value) (args : Array Value) (kw : Kw) : M Value := do
  let nw ← match ← lookupMro c "__new__" with
    | some (.staticm f) | some f => pure f
    | none => typeError "cannot create instance"
  let o ← match nw with
    | .bi "object.__new__" _ _ => do
      let .cls r := c | typeError "not a class"
      let cd ← rdCls r
      if cd.name == "object" && cd.builtin then
        if !args.isEmpty then typeError "object() takes no arguments"
      -- only classes with a metaclass can be abstract; `object.__new__` checks
      if !(cd.mcls matches .unbound) then return ← initObj (← callKw nw (#[c] ++ args) kw)
      return ← initObj (.obj c (← mkU Dict.empty) .unbound)
    | _ => callKw nw (#[c] ++ args) kw
  if ← isSubclassRaw (typeOf o) c then initObj o else return o
where
  initObj (o : Value) : M Value := do
    match ← lookupMro (typeOf o) "__init__" with
    | some (.bi "object.__init__" _ _) | none =>
      if !args.isEmpty || !kw.isEmpty then
        if let some (.bi "object.__new__" _ _) := (← lookupMro c "__new__").map (fun | .staticm f => f | f => f) then
          typeError s!"{← clsName c}() takes no arguments"
      return o
    | some f =>
      let r ← callKw (← match f with | .func _ | .bi .. => pure f | _ => do
        let b ← bind f o c
        fnV "__init__" fun a kw => callKw b (a.extract 1 a.size) kw) (#[o] ++ args) kw
      if !(r matches .none) then typeError s!"__init__() should return None, not '{← typeName r}'"
      return o

def callAny (f : Value) (args : Array Value) (kw : Kw) : M Value := do
  match f with
  | .cls r =>
    match (← rdCls r).mcls with
    | .unbound =>
      if isCls f typeT && args.size == 1 && kw.isEmpty then typeOfM args[0]! else instantiate f args kw
    | m => match ← lookupMro m "__call__" with
      | some (.bi "type.__call__" _ _) | none => instantiate f args kw
      | some c => callKw c (#[f] ++ args) kw
  | .meth s g => callKw g (#[s] ++ args) kw
  | .staticm g => callKw g args kw
  | _ => match ← special f "__call__" with
    | some g => callKw g (#[f] ++ args) kw
    | none => typeError s!"'{← typeName f}' object is not callable"

-- ============================================================
-- Modules
-- ============================================================

def syntaxError {α : Type} (msg : String) (line col : Nat) (src file : String) : M α := do
  let (cls, msg) := if msg.startsWith "IndentationError: " then ("IndentationError", (msg.drop 18).toString)
    else ("SyntaxError", if msg.startsWith "SyntaxError: " then (msg.drop 13).toString else msg)
  let n : Value := .int line
  let text : Value := match (src.splitOn "\n")[line - 1]? with | some t => .str (t ++ "\n") | none => .none
  let e ← mkExc (excT cls) (if line == 0 then #[.str msg] else #[.str msg, .tuple #[.str file, n, .int (col + 1), text, n, .int (col + 1)]])
  for (k, v) in [("filename", Value.str file), ("lineno", n), ("offset", .int (col + 1)), ("text", text)] do setExcAttr e k v
  throw e

/-- Raise the error of `Compile`, which is `message NUL line`. -/
def compileError {α : Type} (m src file : String) : M α :=
  match m.splitOn "\x00" with
  | [m, l] => syntaxError m (l.toNat?.getD 0) 0 src file
  | _ => syntaxError m 0 0 src file

def parseAst (src file : String) : M (List AST.Stmt) := do
  match LeanPython.Parser.parseAt src with
  | .ok (.module ss) => return ss
  | .error (m, l, c) => syntaxError m l c src file

def parseCode (src file : String) (ns : Bool := false) : M Code := do
  match Compile.module (← parseAst src file) file ns with
  | .ok c => return c
  | .error m => compileError m src file

/-- Run module-level code in `globals`. -/
def runModule (code : Code) (globals : U) (ns : Option U := none) : M Unit := do
  let locals ← mkLocals code.info #[] #[]
  discard <| runBody { locals := ← mkCell locals, globals, ns, file := code.info.file } code

def newModule (name : String) (file : Option String) (pkg : Bool) : BaseIO U := do
  let parent := ".".intercalate ((name.splitOn ".").dropLast)
  mkU (Dict.ofStrs ([("__name__", .str name), ("__doc__", .none), ("__package__", .str (if pkg then name else parent)),
    ("__spec__", .none), ("__builtins__", .module builtinsD)] ++ (file.map fun f => ("__file__", Value.str f)).toList))

def isFile (p : System.FilePath) : BaseIO Bool := do
  match ← p.metadata.toBaseIO with
  | .ok m => return m.type == .file
  | .error _ => return false

def fileIn (dir name : String) (namespaces : Bool) : BaseIO (Option (String × Bool)) := do
  let base := (if dir.isEmpty then "." else dir) ++ "/" ++ "/".intercalate (name.splitOn ".")
  if ← isFile (base ++ "/__init__.py") then return some (base ++ "/__init__.py", true)
  if ← isFile (base ++ ".py") then return some (base ++ ".py", false)
  if namespaces && (← (System.FilePath.mk base).isDir) then return some ("", true)
  return none

def findFile (name : String) : M (Option (String × Bool)) := do
  for d in ← rdList searchPath do
    if let .str dir := d then
      if let some r ← fileIn dir name true then return some r
  return none

partial def importModule (name : String) : M Value := do
  if let some m := (← rdDict sysModules).getStr? name then
    if m matches .none then raise "ModuleNotFoundError" s!"import of {name} halted; None in sys.modules"
    return m
  let parts := name.splitOn "."
  let parent := ".".intercalate parts.dropLast
  if !parent.isEmpty then
    discard <| importModule parent
    if let some m := (← rdDict sysModules).getStr? name then return m
  let native := (← natives.get)[name]?
  -- as with CPython, files next to the program hide library modules
  let first := (← rdList searchPath).toList.filterMap fun | .str d => some d | _ => none
  let hidden : Option (String × Bool) ← match first with
    | dir :: _ => if parent.isEmpty && native.isNone then fileIn dir name false else pure none
    | [] => pure none
  let lib : Std.HashMap String String ← embedded.get
  let src := if hidden.isSome then none else lib[name]?
  let m ← if native.isSome || src.isSome then
      let d ← newModule name none (src.isSome && (← embedded.get).toList.any fun (k, _) => k.startsWith (name ++ "."))
      if let some n := native then
        for (k, v) in (← n).items do if let .str k := k then modDict d (·.setStr k v)
      load d src s!"<frozen {name}>"
    else match ← findFile name with
      | none => do
        let e ← mkExc (excT "ModuleNotFoundError") #[.str s!"No module named '{name}'"]
        setExcAttr e "name" (.str name)
        throw e
      | some (path, pkg) => do
        let d ← newModule name (if path.isEmpty then none else some path) pkg
        if pkg && !path.isEmpty then
          modDict d (·.setStr "__path__" (← mkList #[.str (((System.FilePath.mk path).parent.map (·.toString)).getD ".")]))
        let src ← if path.isEmpty then pure none else some <$> io (IO.FS.readFile path)
        load d src path
  if !parent.isEmpty then
    if let some (.module p) := (← rdDict sysModules).getStr? parent then modDict p (·.setStr parts.getLast! m)
  return m
where
  load (d : U) (src : Option String) (file : String) : M Value := do
    modDict sysModules (·.setStr name (.module d))
    if let some s := src then
      let saved ← curExc.get
      curExc.set .none
      try runModule (← parseCode s file) d
      catch e =>
        modDict sysModules (·.eraseStr name)
        curExc.set saved
        throw e
      curExc.set saved
    -- a module may replace itself
    return ((← rdDict sysModules).getStr? name).getD (.module d)

initialize
  funcHook.set callFunc
  genHook.set genResume
  agenHook.set stepSub
  annHook.set runAnn
  callHook.set callAny
  importHook.set importModule

end LeanPython.VM
