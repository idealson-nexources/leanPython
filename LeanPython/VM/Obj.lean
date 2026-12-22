/- Interpreter-wide state, built-in classes, exceptions, attribute access and calls. -/
import LeanPython.VM.Code
import LeanPython.VM.NumFmt
import Std.Data.HashMap
set_option autoImplicit false

namespace LeanPython.VM

-- ============================================================
-- Global state
-- ============================================================

/-- Current line, and the traceback of the exception being propagated (innermost first). -/
initialize curLine : Cell Nat ← mkCell 0
initialize traceback : Cell (Array (String × Nat × String)) ← mkCell #[]

/-- Drop the traceback of an exception the interpreter itself swallows. -/
def forgetTb : BaseIO Unit := traceback.set #[]
/-- Exception being handled (`sys.exc_info`, bare `raise`). -/
initialize curExc : Cell Value ← mkCell .none
initialize depth : Cell Nat ← mkCell 0
initialize recLimit : Cell Nat ← mkCell 1000
/-- `sys.modules` (`Dict`). -/
initialize sysModules : U ← mkU Dict.empty
initialize builtinsD : U ← mkU Dict.empty
initialize searchPath : U ← mkU (#[] : Array Value)
initialize reprStack : Cell (Array USize) ← mkCell #[]
/-- When set, standard output is recorded here as well as printed. -/
initialize capture : Cell (Option (Array String)) ← mkCell none

abbrev CallFn := Value → Array Value → Kw → M Value
/-- Tie the knots between modules: calling Python functions, resuming generators, importing. -/
initialize funcHook : Cell (U → Array Value → Kw → M Value) ← mkCell fun _ _ _ => pure .none
/-- Resume a generator with a value or an exception; `none` when it returns (see `GenState.ret`). -/
initialize genHook : Cell (U → Except Value Value → M (Option Value)) ← mkCell fun _ _ => pure none
initialize annHook : Cell (Code → U → Option U → Array Value → M Value) ← mkCell fun _ _ _ _ => pure .none
initialize importHook : Cell (String → M Value) ← mkCell fun _ => pure .none

-- ============================================================
-- Classes
-- ============================================================

@[inline] def rdDict (r : U) : BaseIO Dict := (r.ref Dict).get
@[inline] def modDict (r : U) (f : Dict → Dict) : BaseIO Unit := (r.ref Dict).modify f
@[inline] def rdList (r : U) : BaseIO (Array Value) := (r.ref (Array Value)).get
@[inline] def rdSet (r : U) : BaseIO PSet := (r.ref PSet).get
@[inline] def rdCls (r : U) : BaseIO ClassData := (r.ref ClassData).get

def mkList (a : Array Value) : BaseIO Value := return .list (← mkU a)
def mkDict (d : Dict) : BaseIO Value := return .dict (← mkU d)

/-- Create a built-in class with single inheritance. -/
def mkType (name : String) (base : Option Value) : BaseIO Value := do
  let ns ← mkU Dict.empty
  let r ← mkU ({ name, bases := base.toArray, mro := #[], ns, mcls := .unbound, builtin := true } : ClassData)
  let bm ← match base with
    | some (.cls b) => return .cls (← fill r (← rdCls b).mro)
    | _ => pure #[]
  return .cls (← fill r bm)
where
  fill (r : U) (bm : Array Value) : BaseIO U := do
    (r.ref ClassData).modify fun c => { c with mro := #[.cls r] ++ bm }
    return r

initialize objectT : Value ← mkType "object" none
initialize typeT : Value ← mkType "type" (some objectT)
initialize noneT : Value ← mkType "NoneType" (some objectT)
initialize intT : Value ← mkType "int" (some objectT)
initialize boolT : Value ← mkType "bool" (some intT)
initialize floatT : Value ← mkType "float" (some objectT)
initialize complexT : Value ← mkType "complex" (some objectT)
initialize strT : Value ← mkType "str" (some objectT)
initialize bytesT : Value ← mkType "bytes" (some objectT)
initialize bytearrayT : Value ← mkType "bytearray" (some objectT)
initialize mviewT : Value ← mkType "memoryview" (some objectT)
initialize ellipsisT : Value ← mkType "ellipsis" (some objectT)
initialize notImplT : Value ← mkType "NotImplementedType" (some objectT)
initialize tupleT : Value ← mkType "tuple" (some objectT)
initialize listT : Value ← mkType "list" (some objectT)
initialize dictT : Value ← mkType "dict" (some objectT)
initialize setT : Value ← mkType "set" (some objectT)
initialize fsetT : Value ← mkType "frozenset" (some objectT)
initialize sliceT : Value ← mkType "slice" (some objectT)
initialize rangeT : Value ← mkType "range" (some objectT)
initialize funcT : Value ← mkType "function" (some objectT)
initialize biT : Value ← mkType "builtin_function_or_method" (some objectT)
initialize methT : Value ← mkType "method" (some objectT)
initialize moduleT : Value ← mkType "module" (some objectT)
initialize propT : Value ← mkType "property" (some objectT)
initialize staticT : Value ← mkType "staticmethod" (some objectT)
initialize classmT : Value ← mkType "classmethod" (some objectT)
initialize superT : Value ← mkType "super" (some objectT)
initialize genT : Value ← mkType "generator" (some objectT)
initialize coroT : Value ← mkType "coroutine" (some objectT)
initialize agenT : Value ← mkType "async_generator" (some objectT)
initialize keysT : Value ← mkType "dict_keys" (some objectT)
initialize valuesT : Value ← mkType "dict_values" (some objectT)
initialize itemsT : Value ← mkType "dict_items" (some objectT)
initialize iteratorT : Value ← mkType "iterator" (some objectT)
initialize mapT : Value ← mkType "map" (some iteratorT)
initialize filterT : Value ← mkType "filter" (some iteratorT)
initialize zipT : Value ← mkType "zip" (some iteratorT)
initialize enumT : Value ← mkType "enumerate" (some iteratorT)
initialize reversedT : Value ← mkType "reversed" (some iteratorT)
initialize listIterT : Value ← mkType "list_iterator" (some iteratorT)

/-- Exception class name, base name. -/
def excTree : List (String × String) :=
  [("Exception", "BaseException"), ("GeneratorExit", "BaseException"), ("KeyboardInterrupt", "BaseException"),
   ("SystemExit", "BaseException"), ("BaseExceptionGroup", "BaseException"),
   ("ArithmeticError", "Exception"), ("FloatingPointError", "ArithmeticError"),
   ("OverflowError", "ArithmeticError"), ("ZeroDivisionError", "ArithmeticError"), ("AssertionError", "Exception"),
   ("AttributeError", "Exception"), ("BufferError", "Exception"), ("EOFError", "Exception"),
   ("ImportError", "Exception"), ("ModuleNotFoundError", "ImportError"), ("LookupError", "Exception"),
   ("IndexError", "LookupError"), ("KeyError", "LookupError"), ("MemoryError", "Exception"),
   ("NameError", "Exception"), ("UnboundLocalError", "NameError"), ("OSError", "Exception"),
   ("BlockingIOError", "OSError"), ("ChildProcessError", "OSError"), ("ConnectionError", "OSError"),
   ("BrokenPipeError", "ConnectionError"), ("ConnectionAbortedError", "ConnectionError"),
   ("ConnectionRefusedError", "ConnectionError"), ("ConnectionResetError", "ConnectionError"),
   ("FileExistsError", "OSError"), ("FileNotFoundError", "OSError"), ("InterruptedError", "OSError"),
   ("IsADirectoryError", "OSError"), ("NotADirectoryError", "OSError"), ("PermissionError", "OSError"),
   ("ProcessLookupError", "OSError"), ("TimeoutError", "OSError"), ("ReferenceError", "Exception"),
   ("RuntimeError", "Exception"), ("NotImplementedError", "RuntimeError"), ("RecursionError", "RuntimeError"),
   ("StopAsyncIteration", "Exception"), ("StopIteration", "Exception"), ("SyntaxError", "Exception"),
   ("IndentationError", "SyntaxError"), ("SystemError", "Exception"), ("TypeError", "Exception"),
   ("ValueError", "Exception"), ("UnicodeError", "ValueError"), ("UnicodeDecodeError", "UnicodeError"),
   ("UnicodeEncodeError", "UnicodeError"), ("Warning", "Exception"), ("DeprecationWarning", "Warning"),
   ("RuntimeWarning", "Warning"), ("UserWarning", "Warning"), ("FutureWarning", "Warning"),
   ("ResourceWarning", "Warning"), ("PendingDeprecationWarning", "Warning"), ("SyntaxWarning", "Warning"),
   ("ImportWarning", "Warning"), ("UnicodeWarning", "Warning"), ("BytesWarning", "Warning")]

initialize tracebackT : Value ← mkType "traceback" (some objectT)
initialize frameT : Value ← mkType "frame" (some objectT)
initialize codeT : Value ← mkType "code" (some objectT)
initialize baseExcT : Value ← mkType "BaseException" (some objectT)
initialize excTypes : Std.HashMap String Value ← do
  let mut m : Std.HashMap String Value := {}
  m := m.insert "BaseException" baseExcT
  for (n, b) in excTree do m := m.insert n (← mkType n m[b]?)
  return m

def excT (name : String) : Value := excTypes[name]?.getD baseExcT

def mkExc (cls : Value) (args : Array Value) : BaseIO Value := return .obj cls (← mkU Dict.empty) (.tuple args)

def raise {α : Type} (cls msg : String) : M α := do throw (← mkExc (excT cls) #[.str msg])
def typeError {α : Type} (m : String) : M α := raise "TypeError" m
def valueError {α : Type} (m : String) : M α := raise "ValueError" m
def indexError {α : Type} (m : String) : M α := raise "IndexError" m
def attrError {α : Type} (m : String) : M α := raise "AttributeError" m
def keyError {α : Type} (k : Value) : M α := do throw (← mkExc (excT "KeyError") #[k])

/-- Run host I/O, turning failures into `OSError`. -/
def io {α : Type} (x : IO α) : M α := fun s => match x.toBaseIO s with
  | .mk r s => match r with
    | .ok a => .ok a s
    | .error e => (raise "OSError" (toString e) : M α) s

def typeOf : Value → Value
  | .obj c _ _ => c
  | .int _ => intT | .str _ => strT | .bool _ => boolT | .float _ => floatT | .none => noneT
  | .list _ => listT | .tuple _ => tupleT | .dict _ => dictT | .set _ => setT | .fset _ => fsetT
  | .bytes _ => bytesT | .bytearray _ => bytearrayT | .mview _ => mviewT | .complex .. => complexT
  | .ellipsis => ellipsisT | .notImpl => notImplT | .slice .. => sliceT | .range .. => rangeT
  | .func _ => funcT | .bi .. => biT | .meth .. => methT | .module _ => moduleT
  | .prop .. => propT | .staticm _ => staticT | .classm _ => classmT | .super .. => superT
  | .gen k _ => if k == 0 then genT else if k == 1 then coroT else agenT
  | .dview k _ => if k == 0 then keysT else if k == 1 then valuesT else itemsT
  | .iter k _ => match k with
    | "map" => mapT | "filter" => filterT | "zip" => zipT | "enumerate" => enumT
    | "reversed" => reversedT | "list_iterator" => listIterT | _ => iteratorT
  | .cls _ => typeT
  | .unbound | .dummy | .cell _ => objectT

/-- `type(v)`, taking metaclasses into account. -/
def typeOfM (v : Value) : BaseIO Value := do
  match v with
  | .cls r => match (← rdCls r).mcls with
    | .unbound => return typeT
    | m => return m
  | v => return typeOf v

def clsName (c : Value) : BaseIO String := do
  match c with
  | .cls r => return (← rdCls r).name
  | _ => return "?"
def typeName (v : Value) : BaseIO String := do clsName (← typeOfM v)

/-- Find `name` along a class's MRO. -/
def lookupMro (c : Value) (name : String) : BaseIO (Option Value) := do
  match c with
  | .cls r =>
    let mro := (← rdCls r).mro
    go mro (hashStr name) 0
  | _ => return none
where
  go (mro : Array Value) (h : UInt64) (i : Nat) : BaseIO (Option Value) := do
    if g : i < mro.size then
      match mro[i] with
      | .cls kr =>
        let d ← rdDict (← rdCls kr).ns
        match d.findStr h name with
        | some i => return some d.entries[i]!.v
        | none => go mro h (i + 1)
      | _ => go mro h (i + 1)
    else return none

def isSubclassRaw (a b : Value) : BaseIO Bool := do
  match a, b with
  | .cls x, .cls y =>
    if x.addr == y.addr then return true
    return (← rdCls x).mro.any fun c => match c with | .cls z => z.addr == y.addr | _ => false
  | _, _ => return false

def isExc (v : Value) (name : String) : BaseIO Bool := isSubclassRaw (typeOf v) (excT name)
def isCls (a b : Value) : Bool := match a, b with | .cls x, .cls y => x.addr == y.addr | _, _ => false

/-- Arguments of an exception instance. -/
def excArgs (v : Value) : BaseIO (Array Value) := do
  match v with
  | .obj _ d p =>
    match (← rdDict d).getStr? "args", p with
    | some (.tuple a), _ => return a
    | _, .tuple a => return a
    | _, _ => return #[]
  | _ => return #[]

def fnV (name : String) (f : Fn) (binds : Bool := false) : BaseIO Value := return .bi name binds (← mkU f)

/-- Register a method on a built-in class. -/
def reg (c : Value) (name : String) (f : Fn) : BaseIO Unit := do
  if let .cls r := c then modDict (← rdCls r).ns (·.setStr name (.bi name true (← mkU f)))
def regV (c : Value) (name : String) (v : Value) : BaseIO Unit := do
  if let .cls r := c then modDict (← rdCls r).ns (·.setStr name v)
/-- Read-only property on a built-in class. -/
def regGet (c : Value) (name : String) (f : Value → M Value) : BaseIO Unit := do
  regV c name (.prop (← fnV name fun a _ => f a[0]!) .none .none)
def regStatic (c : Value) (name : String) (f : Fn) : BaseIO Unit := do regV c name (.staticm (← fnV name f))
def regClass (c : Value) (name : String) (f : Fn) : BaseIO Unit := do regV c name (.classm (← fnV name f))
def builtin (name : String) (f : Fn) : BaseIO Unit := do modDict builtinsD (·.setStr name (← fnV name f))

/-- Call-site helpers for native functions. -/
def arity (name : String) (a : Array Value) (lo hi : Nat) : M Unit := do
  if a.size < lo || a.size > hi then
    typeError s!"{name} expected {if lo == hi then "" else if a.size < lo then "at least " else "at most "}{if a.size < lo then lo else hi} argument{if (if a.size < lo then lo else hi) == 1 then "" else "s"}, got {a.size}"
def Kw.find (kw : Kw) (n : String) : Option Value := (kw.find? (·.1 == n)).map (·.2)
/-- Positional-or-keyword argument. -/
def argOr (a : Array Value) (kw : Kw) (i : Nat) (n : String) (d : Value) : Value := (a[i]?.orElse fun _ => kw.find n).getD d

-- ============================================================
-- Calls
-- ============================================================

initialize callHook : Cell CallFn ← mkCell fun _ _ _ => pure .none

def callKw (f : Value) (args : Array Value) (kw : Kw) : M Value := do
  match f with
  | .func r => (← funcHook.get) r args kw
  | .bi _ _ r => (← (r.ref Fn).get) args kw
  | .meth s (.func r) => (← funcHook.get) r (#[s] ++ args) kw
  | .meth s (.bi _ _ r) => (← (r.ref Fn).get) (#[s] ++ args) kw
  | _ => (← callHook.get) f args kw
@[inline] def call (f : Value) (args : Array Value) : M Value := callKw f args #[]

-- ============================================================
-- Attribute access
-- ============================================================

def noAttr {α : Type} (v : Value) (name : String) : M α := do
  match v with
  | .cls r => attrError s!"type object '{(← rdCls r).name}' has no attribute '{name}'"
  | .module r => match (← rdDict r).getStr? "__name__" with
    | some (.str n) => attrError s!"module '{n}' has no attribute '{name}'"
    | _ => attrError s!"module has no attribute '{name}'"
  | _ => attrError s!"'{← typeName v}' object has no attribute '{name}'"

/-- Bind a class attribute found through instance `v` of class `c`. -/
def bind (attr v c : Value) : M Value := do
  match attr with
  | .func _ | .bi _ true _ => return .meth v attr
  | .staticm f => return f
  | .classm f => return .meth c f
  | .prop g _ _ => if g matches .none then attrError "property has no getter" else call g #[v]
  | .obj ac _ _ => match ← lookupMro ac "__get__" with
    | some g => call g #[attr, v, c]
    | none => return attr
  | _ => return attr

/-- Data descriptors take precedence over instance attributes. -/
def isDataDescr (attr : Value) : BaseIO Bool := do
  match attr with
  | .prop .. => return true
  | .obj c _ _ => return (← lookupMro c "__set__").isSome
  | _ => return false

def funcAttr (r : U) (name : String) : M (Option Value) := do
  let fd ← (r.ref FuncData).get
  if let some v := (← rdDict fd.attrs).getStr? name then return some v
  let i := fd.code.info
  match name with
  | "__name__" => return some (.str i.name)
  | "__qualname__" => return some (.str i.qual)
  | "__doc__" => return some ((i.doc.map .str).getD .none)
  | "__module__" => return (← rdDict fd.globals).getStr? "__name__"
  | "__dict__" => return some (.dict fd.attrs)
  | "__globals__" => return some (.dict fd.globals)
  | "__defaults__" => return some (if fd.defaults.isEmpty then .none else .tuple fd.defaults)
  | "__kwdefaults__" => do
    let names := i.params.extract i.npos (i.npos + i.nkw)
    let d := (names.zip fd.kwDefaults).foldl (fun d (n, v) => match v with | some v => d.setStr n v | none => d) Dict.empty
    if d.live == 0 then return some .none
    return some (← mkDict d)
  | "__closure__" => return some .none
  | "__annotations__" => match fd.ann with
    | none => return some (← mkDict .empty)
    | some c => return some (← (← annHook.get) c fd.globals fd.ns fd.caps)
  | "__code__" => do
    let o := Dict.ofStrs [("co_name", .str i.name), ("co_varnames", .tuple (i.slotNames.map .str)),
      ("co_argcount", .int i.npos), ("co_kwonlyargcount", .int i.nkw), ("co_posonlyargcount", .int i.nposonly),
      ("co_filename", .str i.file), ("co_firstlineno", .int i.line),
      ("co_flags", .int ((if i.hasVar then 4 else 0) + (if i.hasKw then 8 else 0) + (match i.kind with
        | .plain => 0 | .gen => 32 | .coro => 128 | .agen => 512)))]
    return some (.obj objectT (← mkU o) .unbound)
  | _ => return none

/-- Attributes every object has, looked up last. -/
def commonAttr (v : Value) (name : String) : M (Option Value) := do
  match name with
  | "__class__" => return some (← typeOfM v)
  | "__doc__" => return some .none
  | "__dict__" => match v with
    | .obj _ d _ | .module d => return some (.dict d)
    | _ => return none
  | "args" => if ← isSubclassRaw (typeOf v) baseExcT then return some (.tuple (← excArgs v)) else return none
  | "__cause__" | "__context__" | "__traceback__" =>
    if ← isSubclassRaw (typeOf v) baseExcT then return some .none else return none
  | "__suppress_context__" => return some (.bool false)
  | _ => return none

/-- `commonAttr`, then the attributes of the type. -/
def typeAttr (v : Value) (name : String) : M (Option Value) := do
  if let some x ← commonAttr v name then return some x
  match ← lookupMro (typeOf v) name with
  | some a => return some (← bind a v (typeOf v))
  | none => return none

partial def clsAttr (r : U) (name : String) : M (Option Value) := do
  let cd ← rdCls r
  let self := Value.cls r
  let mt ← typeOfM self
  let ma ← lookupMro mt name
  if let some m := ma then
    if ← isDataDescr m then return some (← bind m self mt)
  if name == "__name__" then return some (.str cd.name)
  if let some a ← lookupMro self name then
    match a with
    | .staticm f => return some f
    | .classm f => match f with
      | .prop .. => return some (← bind f self self)
      | _ => return some (.meth self f)
    | .obj ac _ _ => match ← lookupMro ac "__get__" with
      | some g => if name != "__annotate__" then return some (← call g #[a, .none, self])
      | none => return some a
    | _ => if !(name == "__doc__" || name == "__module__" || name == "__qualname__") then return some a
  match name with
  | "__qualname__" => return some (((← rdDict cd.ns).getStr? name).getD (.str cd.name))
  | "__module__" => return some (((← rdDict cd.ns).getStr? name).getD (.str "builtins"))
  | "__doc__" => return some (((← rdDict cd.ns).getStr? name).getD .none)
  | "__mro__" => return some (.tuple cd.mro)
  | "__bases__" => return some (.tuple cd.bases)
  | "__base__" => return some (cd.bases[0]?.getD .none)
  | "__dict__" => return some (.dict cd.ns)
  | "__class__" => return some mt
  | "__annotations__" => match (← rdDict cd.ns).getStr? "__annotate__" with
    | some f => return some (← call f #[])
    | none => return some (← mkDict .empty)
  | "__type_params__" => return some (.tuple #[])
  | _ =>
    if let some m := ma then return some (← bind m self mt)
    if let some g ← lookupMro mt "__getattr__" then return some (← call g #[self, .str name])
    return none

/-- Default instance lookup, without `__getattr__`. -/
def objAttr (v : Value) (name : String) : M (Option Value) := do
  match v with
  | .obj c d _ =>
    let ca ← lookupMro c name
    if let some a := ca then
      if ← isDataDescr a then return some (← bind a v c)
    if let some x := (← rdDict d).getStr? name then return some x
    if let some a := ca then return some (← bind a v c)
    commonAttr v name
  | _ => return none

partial def superAttr (c self : Value) (name : String) : M (Option Value) := do
  let isC := match self with | .cls _ => true | _ => false
  -- inside a metaclass, `self` is a class used as an instance
  let asInst ← if isC then isSubclassRaw (← typeOfM self) c else pure false
  let start ← if isC && !asInst then pure self else typeOfM self
  let .cls r := start | return none
  let mro := (← rdCls r).mro
  let rest := mro.toList.dropWhile (fun k => !isCls k c) |>.drop 1
  for k in rest do
    if let .cls kr := k then
      if let some a := (← rdDict (← rdCls kr).ns).getStr? name then
        if isC && !asInst then
          return ← match a with
            | .staticm f => return some f
            | .classm f => return some (.meth self f)
            | a => return some a
        else return some (← bind a self start)
  if name == "__class__" then return some superT
  return none

def getattr? (v : Value) (name : String) : M (Option Value) := do
  match v with
  | .obj c _ _ =>
    let .cls cr := c | return none
    if (← rdCls cr).hasGetattribute then
      if let some g ← lookupMro c "__getattribute__" then
        try return some (← call g #[v, .str name])
        catch e =>
          if !(← isExc e "AttributeError") then throw e
          match ← lookupMro c "__getattr__" with
          | some g => forgetTb; return some (← call g #[v, .str name])
          | none => throw e
    let r ← try objAttr v name
      catch e =>
        -- a property raising AttributeError falls back to `__getattr__`
        if (← isExc e "AttributeError") && (← lookupMro c "__getattr__").isSome then forgetTb; pure none else throw e
    match r with
    | some x => return some x
    | none => match ← lookupMro c "__getattr__" with
      | some g => return some (← call g #[v, .str name])
      | none => return none
  | .cls r => clsAttr r name
  | .module r =>
    let d ← rdDict r
    if let some x := d.getStr? name then return some x
    if let some g := d.getStr? "__getattr__" then return some (← call g #[.str name])
    commonAttr v name
  | .func r =>
    if let some x ← funcAttr r name then return some x
    typeAttr v name
  | .super c s => superAttr c s name
  | .meth s f => match name with
    | "__self__" => return some s
    | "__func__" => return some f
    | _ => match f with
      | .func r => do
        if let some x ← funcAttr r name then return some x
        typeAttr v name
      | .bi n _ _ => if name == "__name__" || name == "__qualname__" then return some (.str n) else typeAttr v name
      | _ => typeAttr v name
  | .bi n _ _ => match name with
    | "__name__" | "__qualname__" => return some (.str n)
    | "__module__" => return some (.str "builtins")
    | "__self__" => return none
    | _ => typeAttr v name
  | .prop g s d => match name with
    | "fget" => return some g
    | "fset" => return some s
    | "fdel" => return some d
    | "__doc__" => match g with | .func r => funcAttr r name | _ => return some .none
    | "getter" => return some (.meth v (← fnV name fun a _ => return .prop a[1]! s d))
    | "setter" => return some (.meth v (← fnV name fun a _ => return .prop g a[1]! d))
    | "deleter" => return some (.meth v (← fnV name fun a _ => return .prop g s a[1]!))
    | "__isabstractmethod__" => match g with | .func r => funcAttr r name | _ => return none
    | _ => typeAttr v name
  | .staticm f | .classm f => match name with
    | "__func__" | "__wrapped__" => return some f
    | "__isabstractmethod__" | "__name__" | "__doc__" => match f with | .func r => funcAttr r name | _ => return none
    | _ => typeAttr v name
  | _ =>
    let c := typeOf v
    match ← lookupMro c name with
    | some a => return some (← bind a v c)
    | none => commonAttr v name

def getattr (v : Value) (name : String) : M Value := do
  match ← getattr? v name with
  | some x => return x
  | none => noAttr v name

/-- Attribute or `none`, also swallowing AttributeError raised on the way. -/
def tryAttr (v : Value) (name : String) : M (Option Value) := do
  try getattr? v name
  catch e => if ← isExc e "AttributeError" then forgetTb; return none else throw e

/-- Look up a special method on the type; result still needs `self` as first argument. -/
def special (v : Value) (name : String) : M (Option Value) := do
  match ← lookupMro (← typeOfM v) name with
  | some (.staticm f) => return some (← fnV name fun a kw => callKw f (a.extract 1 a.size) kw)
  | some (.classm f) => do
    let c ← typeOfM v
    return some (← fnV name fun a kw => callKw f (#[c] ++ a.extract 1 a.size) kw)
  | some .none => return none
  | some o@(.obj ..) => do
    let b ← bind o v (typeOf v)
    return some (← fnV name fun a kw => callKw b (a.extract 1 a.size) kw)
  | r => return r

/-- Call `v.name(args)`, avoiding the bound-method object when possible. -/
def callMeth (v : Value) (name : String) (args : Array Value) (kw : Kw := #[]) : M Value := do
  match v with
  | .obj c d _ =>
    let .cls cr := c | typeError "bad object"
    if !(← rdCls cr).hasGetattribute then
      if let some a ← lookupMro c name then
        match a with
        | .func _ | .bi _ true _ =>
          if (← rdDict d).live == 0 || ((← rdDict d).getStr? name).isNone then
            return ← callKw a (#[v] ++ args) kw
        | _ => pure ()
    callKw (← getattr v name) args kw
  | .cls _ | .module _ | .func _ | .super .. | .meth .. | .prop .. | .staticm _ | .classm _ | .bi .. =>
    callKw (← getattr v name) args kw
  | _ => match ← lookupMro (typeOf v) name with
    | some a@(.bi _ true _) => callKw a (#[v] ++ args) kw
    | _ => callKw (← getattr v name) args kw

def objSetattr (v : Value) (name : String) (x : Value) : M Unit := do
  match v with
  | .obj c d _ =>
    match ← lookupMro c name with
    | some (.prop _ s _) =>
      if s matches .none then attrError s!"property '{name}' of '{← clsName c}' object has no setter"
      discard <| call s #[v, x]
      return
    | some a@(.obj ac _ _) =>
      if let some s ← lookupMro ac "__set__" then
        discard <| call s #[a, v, x]
        return
    | _ => pure ()
    if let .cls cr := c then
      if let some ss := (← rdCls cr).slots then
        if !ss.contains name && !ss.contains "__dict__" then
          attrError s!"'{← clsName c}' object has no attribute '{name}'"
    modDict d (·.setStr name x)
  | _ => attrError s!"'{← typeName v}' object has no attribute '{name}'"

def setattr (v : Value) (name : String) (x : Value) : M Unit := do
  match v with
  | .obj c _ _ =>
    if let .cls cr := c then
      if (← rdCls cr).hasSetattr then
        if let some s ← lookupMro c "__setattr__" then
          discard <| call s #[v, .str name, x]
          return
    objSetattr v name x
  | .cls r =>
    let cd ← rdCls r
    if cd.builtin then typeError s!"cannot set '{name}' attribute of immutable type '{cd.name}'"
    if let some m ← lookupMro (← typeOfM v) "__setattr__" then
      if m matches .func _ then
        discard <| call m #[v, .str name, x]
        return
    match ← lookupMro (← typeOfM v) name with
    | some (.prop _ s@(.func _) _) => discard <| call s #[v, x]
    | _ =>
    modDict cd.ns (·.setStr name x)
    match name with
    | "__setattr__" => (r.ref ClassData).modify ({ · with hasSetattr := true })
    | "__getattribute__" => (r.ref ClassData).modify ({ · with hasGetattribute := true })
    | "__name__" => if let .str s := x then (r.ref ClassData).modify ({ · with name := s })
    | _ => pure ()
  | .module d => modDict d (·.setStr name x)
  | .func r => match name, x with
    | "__defaults__", .tuple a => (r.ref FuncData).modify ({ · with defaults := a })
    | _, _ => modDict (← (r.ref FuncData).get).attrs (·.setStr name x)
  | .staticm f | .classm f => match f with
    | .func r => modDict (← (r.ref FuncData).get).attrs (·.setStr name x)
    | _ => pure ()
  | _ => attrError s!"'{← typeName v}' object has no attribute '{name}'"

def objDelattr (v : Value) (name : String) : M Unit := do
  match v with
  | .obj c d _ =>
    match ← lookupMro c name with
    | some (.prop _ _ s) =>
      if s matches .none then attrError s!"property '{name}' of '{← clsName c}' object has no deleter"
      discard <| call s #[v]
      return
    | some a@(.obj ac _ _) =>
      if let some s ← lookupMro ac "__delete__" then
        discard <| call s #[a, v]
        return
    | _ => pure ()
    if ((← rdDict d).getStr? name).isNone then noAttr v name
    modDict d (·.eraseStr name)
  | _ => noAttr v name

def delattr (v : Value) (name : String) : M Unit := do
  match v with
  | .obj c _ _ => match ← lookupMro c "__delattr__" with
    | some f@(.func _) => discard <| call f #[v, .str name]
    | _ => objDelattr v name
  | .cls r =>
    let ns := (← rdCls r).ns
    if ((← rdDict ns).getStr? name).isNone then noAttr v name
    modDict ns (·.eraseStr name)
  | .module d => modDict d (·.eraseStr name)
  | .func r => modDict (← (r.ref FuncData).get).attrs (·.eraseStr name)
  | _ => noAttr v name

-- ============================================================
-- Class creation
-- ============================================================

/-- C3 merge. -/
partial def c3 (ls : List (List Value)) : M (List Value) := do
  let ls := ls.filter (!·.isEmpty)
  if ls.isEmpty then return []
  let ok (h : Value) := ls.all fun l => !(l.tail!.any (isCls h ·))
  match ls.findSome? fun l => if ok l.head! then some l.head! else none with
  | none => typeError "Cannot create a consistent method resolution order (MRO) for bases"
  | some h => return h :: (← c3 (ls.map fun l => if isCls l.head! h then l.tail! else l))

def strsOf (v : Value) : BaseIO (Array String) := do
  let a ← match v with
    | .str s => return #[s]
    | .tuple a => pure a
    | .list r => rdList r
    | .dict r => return (← rdDict r).keys.filterMap fun k => match k with | .str s => some s | _ => none
    | _ => pure #[]
  return a.filterMap fun k => match k with | .str s => some s | _ => none

/-- Every class created by programs, for `__subclasses__`. -/
initialize allClasses : Cell (Array Value) ← mkCell #[]

/-- `type.__new__(meta, name, bases, ns, **kw)`; `ns` is taken over by the class. -/
def newClass (mcls : Value) (name : String) (bases : Array Value) (ns : U) (kw : Kw) : M Value := do
  let bases := if bases.isEmpty then #[objectT] else bases
  let mut mros := []
  let mut flagG := false
  let mut flagS := false
  let mut slotted := true
  let mut slotNames := #[]
  for b in bases do
    let .cls br := b | typeError "bases must be types"
    let bd ← rdCls br
    if [boolT, noneT, funcT, rangeT, sliceT, genT].any (isCls b ·) then
      typeError s!"type '{bd.name}' is not an acceptable base type"
    mros := mros ++ [bd.mro.toList]
    flagG := flagG || bd.hasGetattribute
    flagS := flagS || bd.hasSetattr
    match bd.slots with
    | some s => slotNames := slotNames ++ s
    | none => if !isCls b objectT then slotted := false
  let mro ← c3 (mros ++ [bases.toList])
  let d ← rdDict ns
  let slots ← match d.getStr? "__slots__" with
    | some s => do
      let own ← (← strsOf s).mapM fun n =>
        return if n.startsWith "__" && !n.endsWith "__" then "_" ++ (name.dropWhile (· == '_')).toString ++ n else n
      pure (if slotted then some (slotNames ++ own) else none)
    | none => pure none
  if (d.getStr? "__eq__").isSome && (d.getStr? "__hash__").isNone then modDict ns (·.setStr "__hash__" .none)
  -- these are implicitly static / class methods
  if let some f@(.func _) := d.getStr? "__new__" then modDict ns (·.setStr "__new__" (.staticm f))
  for n in ["__init_subclass__", "__class_getitem__"] do
    if let some f@(.func _) := d.getStr? n then modDict ns (·.setStr n (.classm f))
  let r ← mkU ({ name, bases, mro := #[], ns, mcls := if isCls mcls typeT then .unbound else mcls, slots
                 hasGetattribute := flagG || (d.getStr? "__getattribute__").isSome
                 hasSetattr := flagS || (d.getStr? "__setattr__").isSome } : ClassData)
  let c := Value.cls r
  (r.ref ClassData).modify fun cd => { cd with mro := #[c] ++ mro.toArray }
  for (k, v) in d.items do
    if let .obj vc _ _ := v then
      if let some f ← lookupMro vc "__set_name__" then discard <| call f #[v, c, k]
  allClasses.modify (·.push c)
  if let some f ← superAttr c c "__init_subclass__" then discard <| callKw f #[] kw
  return c

end LeanPython.VM
