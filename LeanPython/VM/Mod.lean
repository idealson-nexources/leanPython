/- Helpers for writing library modules natively. -/
import LeanPython.VM.Builtins
set_option autoImplicit false

namespace LeanPython.VM

/-- Parameters of a native function: names, whether each is required, how many are positional-only and positional. -/
structure Sig where
  names : Array String := #[]
  req : Array Bool := #[]
  posonly : Nat := 0
  npos : Nat := 0
  /-- Number of arguments up to the last required one. -/
  least : Nat := 0
  /-- Which are C `int`s, converted before the next argument is looked for (`PyArg_ParseTupleAndKeywords`). -/
  ints : Array Bool := #[]
deriving Inhabited

/-- The parts of `l` between the characters `c`. On lists of characters, as all that `parseSig` does: the kernel calculates it (`Signed`, `KernelMethod.lean`), and not `String.splitOn`. -/
def Sig.cutAt (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: l => if x == c then [] :: cutAt c l else match cutAt c l with | p :: r => (x :: p) :: r | [] => [[x]]
/-- `r` with the part `p` of a signature; and was there a `*`? -/
def Sig.add : Sig × Bool → List Char → Sig × Bool := fun (r, star) p =>
  let gap (c : Char) := c == ' ' || c == '\t' || c == '\n' || c == '\r'
  match ((p.dropWhile gap).reverse.dropWhile gap).reverse with
  | [] => (r, star)
  | ['/'] => ({ r with posonly := r.names.size }, star)
  | ['*'] => ({ r with npos := r.names.size }, true)
  | p =>
    let name := p.takeWhile (· != '=')
    let int := name.reverse.take 2 == ['i', ':']
    let req := !p.contains '='
    let r := { r with names := r.names.push (String.ofList (if int then name.takeWhile (· != ':') else name)), req := r.req.push req, ints := r.ints.push int }
    (if req then { r with least := r.names.size } else r, star)

/-- `"a, b=, /, c=, *, d="`: `=` marks optional parameters; a default after it is only for the reader. A name that ends with `:i` is that of a C `int`
in a function that reads one argument after the other: the type of the first is then told before the absence of the second. -/
def parseSig (s : String) : Sig :=
  let (r, star) := (Sig.cutAt ',' s.toList).foldl Sig.add ({}, false)
  if star then r else { r with npos := r.names.size }

def cInt (v : Value) : M Int := do
  let n ← index v
  if n > 0x7FFFFFFF then raise "OverflowError" "signed integer is greater than maximum"
  if n < -0x80000000 then raise "OverflowError" "signed integer is less than minimum"
  return n

def pl (n : Nat) : String := if n == 1 then "" else "s"

/-- Arguments in the order of the parameters, `unbound` when not given. `qual` names the function in the errors raised for
functions without keywords. -/
def bindSigS (fn qual : String) (g : Sig) (a : Array Value) (kw : Kw) : M (Array Value) := do
  let n := g.names.size
  let d := if fn == "function" then fn else fn ++ "()"
  let minPos := (g.req.extract 0 g.npos).foldl (fun k b => if b then k + 1 else k) 0
  let mut key := false
  if g.posonly == n then
    formArgs qual fn minPos n a.size kw.size
    key := argForms[qual]? == some .key
  if g.posonly == n && !key then
    if fn.startsWith "__" && (!kw.isEmpty || a.size < minPos || a.size > n) then
      slotArgs (".".intercalate (qual.splitOn ".").dropLast) fn a.size !kw.isEmpty
    if !kw.isEmpty then typeError s!"{qual}() takes no keyword arguments"
    if a.size < minPos || a.size > n then
      if n == 0 then typeError s!"{qual}() takes no arguments ({a.size} given)"
      if n == 1 && minPos == 1 then typeError s!"{qual}() takes exactly one argument ({a.size} given)"
      let k := if a.size < minPos then minPos else n
      if fn == "function" then typeError s!"function takes {if minPos == n then "exactly" else if a.size < minPos then "at least" else "at most"} {k} argument{pl k} ({a.size} given)"
      -- those of texts and bytes, and `deque.index`, use `PyArg_ParseTuple`
      if n == 3 && ["find", "rfind", "index", "rindex", "count", "startswith", "endswith"].contains fn && !qual.startsWith "list." && !qual.startsWith "tuple." then
        typeError s!"{fn}() takes at {if a.size < minPos then "least" else "most"} {k} argument{pl k} ({a.size} given)"
      typeError s!"{fn} expected {if minPos == n then "" else if a.size < minPos then "at least " else "at most "}{k} argument{pl k}, got {a.size}"
    return a ++ Array.replicate (n - a.size) .unbound
  if a.size + kw.size > n then
    typeError s!"{d} takes at most {n} {if a.isEmpty then "keyword " else ""}argument{pl n} ({a.size + kw.size} given)"
  if a.size > g.npos then
    if g.npos == 0 then typeError s!"{d} takes no positional arguments"
    typeError s!"{d} takes {if minPos < g.npos then "at most" else "exactly"} {g.npos} positional argument{pl g.npos} ({a.size} given)"
  let minOnly := (g.req.extract 0 g.posonly).foldl (fun k b => if b then k + 1 else k) 0
  if a.size < minOnly then
    typeError s!"{d} takes {if minOnly < g.npos then "at least" else "exactly"} {minOnly} positional argument{pl minOnly} ({a.size} given)"
  let mut r := a ++ Array.replicate (n - a.size) .unbound
  -- first what is missing, then what is given twice, then what has no such name
  let mut twice : Option (String × Nat) := none
  let mut unknown : Option String := none
  for (k, v) in kw do
    match (g.names.extract g.posonly n).idxOf? k with
    | some i =>
      let i := i + g.posonly
      if i < a.size then twice := twice <|> some (k, i)
      -- see `namedOnce`
      else if r[i]! matches .unbound then r := r.set! i v else typeError s!"invalid keyword argument for {if fn == "function" then "this function" else d}"
    | none => unknown := unknown <|> some k
  if g.ints.contains true && (twice.isSome || unknown.isSome || (Array.range n).any fun i => g.req[i]! && (r[i]! matches .unbound)) then
    -- not in a call that is right, where the function converts them
    for i in [0:n] do
      if r[i]! matches .unbound then
        if g.req[i]! then break
      else if g.ints[i]! then discard <| cInt r[i]!
  for i in [0:n] do
    if g.req[i]! && (r[i]! matches .unbound) then typeError s!"{d} missing required argument '{g.names[i]!}' (pos {i + 1})"
  if let some (k, i) := twice then typeError s!"argument for {d} given by name ('{k}') and position ({i + 1})"
  if let some k := unknown then typeError s!"'{k}' is an invalid keyword argument for {if fn == "function" then "this function" else d}"
  return r

@[inline] def bindSig (fn qual : String) (g : Sig) (a : Array Value) (kw : Kw) : M (Array Value) :=
  if kw.isEmpty && g.least ≤ a.size && a.size ≤ g.npos then pure (padArr a g.names.size) else bindSigS fn qual g a kw

/-- Function of a module, described by a signature (see `parseSig`). -/
def fnS (module name sig : String) (f : Array Value → M Value) : BaseIO (String × Value) := do
  let g := Thunk.mk fun _ => parseSig sig
  let q := if module == "builtins" then name else module ++ "." ++ name
  return (name, .bi name 0 (← mkU ({ fn := fun a kw => do f (← bindSig name q g.get a kw), owner := mkText module } : NFn)))

/-- Method; the arguments follow `self`. -/
def regS (c : Value) (name sig : String) (f : Value → Array Value → M Value) (called : String := "") : BaseIO Unit := do
  let g := Thunk.mk fun _ => parseSig sig
  let q := s!"{← clsName c}.{name}"
  -- a constructor is named after its class; `called` is for the few that C names otherwise in its messages
  let shown := if !called.isEmpty then called else if name == "__init__" then ((q.splitOn ".").reverse[1]?).getD name else name
  regRaw c name fun a kw => do
    let self := a[0]!
    let b ← bindSig shown q g.get (restArr a) kw
    holding self (f self b)
def regSClass (c : Value) (name sig : String) (f : Value → Array Value → M Value) : BaseIO Unit := do
  let g := Thunk.mk fun _ => parseSig sig
  let q := s!"{← clsName c}.{name}"
  regClass c name fun a kw => do
    let self := a[0]!
    let b ← bindSig name q g.get (restArr a) kw
    holding self (f self b)
def regSStatic (c : Value) (name sig : String) (f : Array Value → M Value) : BaseIO Unit := do
  let g := Thunk.mk fun _ => parseSig sig
  let q := s!"{← clsName c}.{name}"
  regStatic c name fun a kw => do f (← bindSig name q g.get a kw)
/-- Does the subclass `s` of `c` have another `__init__` (`tp_init`)? `_PyArg_NoKeywords` and `_PyArg_NoPositional` leave the arguments to it. -/
def otherInit (s c : Value) : BaseIO Bool := do
  if isCls s c then return false
  match ← lookupMro s "__init__", ← lookupMro c "__init__" with
  | some x, some y => return !((← x.is y))
  | _, _ => return false
/-- What `regNew` puts under `__new__`: `f cls args`, once the class is known to be a subclass of `c` and the arguments are bound. It has a name, so that a theorem can follow a call (`KernelTextEnum.lean`). -/
def newFn (c : Value) (g : Thunk Sig) (cn : String) (f : Value → Array Value → M Value) : Fn := fun a kw => do
  let bind (gs : Sig) (a : Array Value) (kw : Kw) : M (Array Value) := do
    if gs.posonly == 1 && gs.least == 1 && gs.names.size == 1 && a.size != 1 && kw.isEmpty then typeError s!"{cn} expected 1 argument, got {a.size}"
    bindSig cn cn gs a kw
  if a.isEmpty then typeError s!"{← tpName c}.__new__(): not enough arguments"
  let s := a[0]!
  if isCls s c then return ← f c (← bind g.get (restArr a) kw)
  let .cls r := s | typeError s!"{← tpName c}.__new__(X): X is not a type object ({← typeName s})"
  if !(← isSubclassRaw s c) then typeError s!"{← tpName c}.__new__({← tpName s}): {← tpName s} is not a subtype of {← tpName c}"
  let sd ← rdCls r
  if sd.noNew then notSafe c s
  let l ← coreOf s
  if !isCls c l then if let .cls lr := l then
    if (← rdCls lr).builtin then
      match ← lookupMro l "__new__", ← lookupMro c "__new__" with
      | some x, some y => if !((← x.is y)) then if !(← wasFromC) then checkNew c s
      | _, _ => pure ()
  let args := restArr a
  let gs := g.get
  -- where no parameter has a name, keywords are left to another `__init__`, and all arguments where there is no parameter
  let n := gs.names.size
  if (!kw.isEmpty || (n == 0 && !args.isEmpty)) && gs.posonly == n then if ← otherInit s c then
    return ← f s (← bind gs (if n == 0 then #[] else args) #[])
  f s (← bind gs args kw)
/-- Constructor: `f cls args`. `shown`: the name in messages, "function" where the source in C gives none. -/
def regNew (c : Value) (sig : String) (f : Value → Array Value → M Value) (shown : String := "") : BaseIO Unit := do
  let g := Thunk.mk fun _ => parseSig sig
  let cn ← if shown.isEmpty then clsName c else pure shown
  regNewRaw c (newFn c g cn f)

/-- Class of a library module. -/
def mkCls (module name : String) (base : Value := objectT) (dict weak final : Bool := false) : BaseIO Value := do
  let t ← mkType name (some base) module
  if let .cls r := t then modCls r fun d => { d with hasDict := d.hasDict || dict, hasWeak := d.hasWeak || weak, final }
  return t
/-- Give `c` the method or descriptor `k` of its base as one of its own. -/
def giveOwn (c : Value) (k : String) : BaseIO Unit := do
  match ← lookupMro c k with
  | some (.bi _ kind f) => regV c k (.bi k kind (← mkU { ← (f.ref NFn).get with owner := c }))
  | some (.desc member d) => regV c k (.desc member (← mkU { ← (d.ref DescData).get with owner := c }))
  | _ => pure ()
/-- Attributes of this class can be set. -/
def openCls (c : Value) : BaseIO Unit := do if let .cls r := c then modCls r ({ · with openT := true })
/-- Exception class of a library module. -/
def mkExcClass (name module : String) (base : Value) : BaseIO Value := do
  let c ← mkCls module name base (dict := true) (weak := true)
  openCls c
  return c
def setFlags (t : Value) (dict weak final : Bool := false) : BaseIO Unit := do
  if let .cls r := t then modCls r fun d => { d with hasDict := d.hasDict || dict, hasWeak := d.hasWeak || weak, final := d.final || final }

/-- Native state of an instance. -/
def payload (α : Type) [Nonempty α] (v : Value) : M (Cell α) := do
  match v.prim with | .opq u => return u.ref α | _ => typeError s!"uninitialized '{← typeName v}' object"
def mkInst {α : Type} (c : Value) (a : α) : M Value := do newObj c (.opq (← mkU a))
/-- The same for a built-in class itself, which has no finalizer and no C code, not for one that may derive from it. -/
def mkInst0 {α : Type} (c : Value) (a : α) : BaseIO Value := do mkObj c (.opq (← mkU a))

def dUnb (v d : Value) : Value := if v matches .unbound then d else v
def optInt (v : Value) (d : Int) : M Int := do match v with | .unbound | .none => return d | v => index v
/-- Boolean option. -/
def optBool (v : Value) (d : Bool) : M Bool := do if v matches .unbound then return d else truthy v

/-- Put a frame of C code on the traceback of an exception: function, file, line (`_PyTraceback_Add`; set by `Capi/Frame.lean`). -/
initialize addTrace : Cell (Value → String → String → Nat → M Unit) ← mkCell fun _ _ _ _ => pure ()

/-- An argument that is a C `Py_ssize_t`. -/
def ssize (v : Value) : M Int := do
  let n ← index v
  if n > 0x7FFFFFFFFFFFFFFF || n < -0x8000000000000000 then raise "OverflowError" "Python int too large to convert to C ssize_t"
  return n
/-- `PyNumber_AsSsize_t` -/
def asSsize (v : Value) : M Int := do
  let n ← index v
  if n > 0x7FFFFFFFFFFFFFFF || n < -0x8000000000000000 then raise "OverflowError" s!"cannot fit '{← typeName v}' into an index-sized integer"
  return n

/-- `__reduce__` and `__reduce_ex__` that refuse. -/
def cannotPickle (t : Value) : BaseIO Unit := do
  for n in ["__reduce__", "__reduce_ex__"] do
    regRaw t n fun a kw => do
      if !kw.isEmpty then typeError s!"{← clsName t}.{n}() takes no keyword arguments"
      typeError s!"cannot pickle '{← clsName (typeOf a[0]!)}' instances"

/-- A capsule that no C code made: its name, and bytes that live as long as it does. It holds no pointer for `PyCapsule_GetPointer`. -/
structure Cap where
  name : String
  bytes : ByteArray := .empty
  deriving Inhabited
initialize capsuleT : Value ← mkCls "builtins" "PyCapsule" (final := true)
def capsule (name : String) (bytes : ByteArray := .empty) : BaseIO Value := mkInst0 capsuleT ({ name, bytes } : Cap)
def capsuleRepr (v : Value) : M Value := do return mkText s!"<capsule object \"{(← (← payload Cap v).get).name}\" at {← addrText v}>"
initialize regNoNew [capsuleT]
initialize regS capsuleT "__repr__" "" fun v _ => capsuleRepr v
/-- Capsules that modules hold for C code, by module; `Capi.offer` puts those that C can use in their place when the C API starts. -/
initialize capsules : Cell (List (String × String × Value)) ← do
  mkCell [("_socket", "CAPI", ← capsule "_socket.CAPI"), ("_curses", "_C_API", ← capsule "_curses._C_API"), ("_datetime", "datetime_CAPI", ← capsule "datetime.datetime_CAPI")]
/-- Modules implemented in Lean: `defMod "name" contents`. -/
def defMod (name : String) (init : M (List (String × Value))) : BaseIO Unit := do
  natives.modify (·.insert name do
    let items ← init
    -- functions tell the module they come from
    for (_, v) in items do
      if let .bi _ 0 u := v then
        let r := u.ref NFn
        if (← r.get).owner matches .none | .unbound then r.modify ({ · with owner := mkText name })
    let items := if items.any (·.1 == "__doc__") then items else ("__doc__", docOf name) :: items
    return Dict.ofStrs (items ++ (← capsules.get).filterMap fun (m, n, v) => if m == name then some (n, v) else none))

-- ============================================================
-- Struct sequences (`os.stat_result`, `time.struct_time`…)
-- ============================================================

/-- Class of tuples with named items; the first `visible` ones are the items of the tuple. -/
def mkStructSeq (module name : String) (fields : List String) (visible : Nat) (unnamed : Nat := 0) (noNew : Bool := false) : BaseIO Value := do
  let t ← mkType name (some tupleT) module
  if let .cls r := t then modCls r fun d => { d with final := true }
  if module != "sys" then openCls t
  let n := fields.length
  regV t "n_fields" (.int n)
  regV t "n_sequence_fields" (.int visible)
  regV t "n_unnamed_fields" (.int unnamed)
  let named := fields.filter (!·.startsWith "$")
  regV t "__match_args__" (.tuple (((fields.take visible).filter (!·.startsWith "$")).toArray.map mkText))
  let get (v : Value) (i : Nat) : M Value := do
    match v with
    | .obj _ d (.tuple a) => if i < visible then return a[i]?.getD .none else return (← rdDict d).slots[i - visible]?.getD .none
    | _ => return .none
  for (f, i) in fields.zipIdx do
    if !f.startsWith "$" then regGet t f (fun v => get v i) none true
  if noNew then regNoNew [t] else regStatic t "__new__" fun a kw => do
    let q := if module == "builtins" then name else s!"{module}.{name}"
    let given := a.size - 1 + kw.size
    if given > 2 then typeError s!"structseq() takes at most 2 {if a.size == 1 then "keyword " else ""}arguments ({given} given)"
    let s := argOr a kw 1 "sequence" .unbound
    if s matches .unbound then typeError "structseq() missing required argument 'sequence' (pos 1)"
    onlyNamed kw "structseq()" ["sequence", "dict"]
    let xs ← fastOr s (return "constructor requires a sequence")
    let extra := argOr a kw 2 "dict" .unbound
    if !(extra matches .unbound) && !(extra.prim matches .dict _) then typeError s!"{q}() takes a dict as second arg, if any"
    if n == visible then
      if xs.size != n then typeError s!"{q}() takes a {n}-sequence ({xs.size}-sequence given)"
    else if xs.size < visible then typeError s!"{q}() takes an at least {visible}-sequence ({xs.size}-sequence given)"
    else if xs.size > n then typeError s!"{q}() takes an at most {n}-sequence ({xs.size}-sequence given)"
    let mut hidden := xs.extract visible xs.size
    for f in (fields.drop (visible + hidden.size)) do
      hidden := hidden.push (← match extra.prim with
        | .dict r => do pure (((← rdDict r).getStr? f).getD .none)
        | _ => pure .none)
    if unnamed > 0 then
      -- `statresult_new`: the times in floating point are the whole seconds when they are not given
      for i in [0:unnamed] do if hidden[i]! matches .none then hidden := hidden.set! i xs[visible - unnamed + i]!
    return .obj t (← mkU { Dict.empty with slots := hidden }) (.tuple (xs.extract 0 visible))
  reg t "__repr__" fun a _ => recurse " while getting the repr of an object" do
    let mut out := #[]
    for (f, i) in (fields.take visible).zipIdx do
      -- CPython takes the names one after the other, those without a name left aside: `st_atime` for the seventh item of `os.stat_result`
      out := out.push s!"{if f.startsWith "$" then (named[i]?.getD "?") else f}={← reprV (← get a[0]! i)}"
    return mkText s!"{if module == "builtins" then "" else module ++ "."}{name}({", ".intercalate out.toList})"
  reg t "__reduce__" fun a _ => do
    let mut d := Dict.empty
    for (f, i) in fields.zipIdx do if i ≥ visible then d := d.setStr f (← get a[0]! i)
    return .tuple #[t, .tuple #[a[0]!.prim, ← mkDict d]]
  return t
/-- Instance of a struct sequence class with `visible` items. -/
def structSeq (t : Value) (visible : Nat) (xs : Array Value) : BaseIO Value := do
  return .obj t (← mkU { Dict.empty with slots := xs.extract visible xs.size }) (.tuple (xs.extract 0 visible))

def nat (name : String) (lo hi : Nat) (f : Array Value → M Value) : BaseIO (String × Value) := do
  return (name, ← fnV name fun a kw => do
    if !kw.isEmpty then typeError s!"{name}() takes no keyword arguments"
    if a.size < lo || a.size > hi then
      if lo == hi then typeError s!"{name}() takes exactly {if lo == 1 then "one argument" else s!"{lo} arguments"} ({a.size} given)"
      arity name a lo hi
    f a)

def bytesArg (v : Value) : M ByteArray := do
  match ← bytesOf? v with
  | some b => return b
  | none => typeError s!"a bytes-like object is required, not '{← typeName v}'"

end LeanPython.VM
