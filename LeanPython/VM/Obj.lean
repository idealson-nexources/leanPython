/- Interpreter-wide state, built-in classes, exceptions, attribute access and calls. -/
import LeanPython.VM.Code
import LeanPython.VM.Release
import LeanPython.VM.Gc
import LeanPython.VM.NumFmt
import LeanPython.VM.Recur
import Std.Data.HashMap
import Std.Data.HashSet
set_option autoImplicit false

namespace LeanPython.VM

-- ============================================================
-- Global state
-- ============================================================

/-- Packed position of the running statement or call (see `packPos`). -/
initialize curPos : Cell Nat ← mkCell 0
-- writes: a number
@[extern c inline "({ lean_ref_object* r_ = (lean_ref_object*)#1; lean_object* o_ = r_->m_value; lean_object* p_ = (lean_object*)#2; if (o_ != p_) { lean_inc(p_); r_->m_value = p_; lean_dec(o_); } lean_box(0); })"]
private opaque setPosPrimW (c : @& U) (p : @& Nat) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Unit // Lists (· = c) w o.state } := ⟨⟨(), w⟩, .refl _ w⟩
@[inline] def setPosPrim (c : @& U) (p : @& Nat) : BaseIO Unit := fun w => (setPosPrimW c p w).1
theorem setPosPrim_lists (c : U) (p : Nat) (w : ST.Internal.Void IO.RealWorld) : Lists (· = c) w (setPosPrim c p w).state := (setPosPrimW c p w).2
/-- `curPos.set p`, in the evaluator. -/
@[inline] def setPos (p : Nat) : BaseIO Unit := setPosPrim curPos.ref p
/-- The exception being propagated already has a traceback entry for the running frame. -/
initialize tbDone : Cell Bool ← mkCell false
/-- Exception being handled (`sys.exc_info`, bare `raise`). -/
initialize curExc : Cell Value ← mkCell .none
/-- Calls of Python functions in progress, which `sys.setrecursionlimit` limits (`py_recursion_remaining` in CPython). -/
initialize depth : Cell Nat ← mkCell 0
/-- What CPython counts apart: the calls of C by C that can go on without end (`c_recursion_remaining`, `Py_EnterRecursiveCall`). It allows `cLimit` of
them, whatever the program sets. Two for the evaluation loop. -/
initialize cDepth : Cell Nat ← mkCell 2
/-- `C_RECURSION_LIMIT` -/
@[inline] def cLimit : Nat := 10000
initialize recLimit : Cell Nat ← mkCell 1000
/-- Frame of the running Python function, for `globals()`, `locals()` and tracebacks. -/
initialize curFrame : Cell (Option Frame) ← mkCell none
/-- Frames other threads stopped in, with their positions. -/
initialize otherFrames : Cell (BaseIO (Array (Frame × Nat))) ← mkCell (pure #[])
/-- `sys.modules` (`Dict`). -/
initialize sysModules : U ← mkU Dict.empty
initialize builtinsD : U ← mkU Dict.empty
/-- What the names of `builtins` are at the start of an interpreter. -/
initialize builtinsNew : Cell Dict ← mkCell Dict.empty
/-- The interpreter that runs: its number (0 for the main one), what it allows (`Py_RTFLAGS_...`), whether it asked for a lock
of its own (the lock is common all the same), and `_imp._override_multi_interp_extensions_check`. -/
structure InterpInfo where
  id : Nat := 0
  flags : Nat := 0x18C20
  ownGil : Bool := true
  override : Int := 0
instance : Nonempty InterpInfo := ⟨{}⟩
initialize curInterp : Cell InterpInfo ← mkCell {}
/-- A part of an interpreter that stands in a global cell: reading it gives what puts its present value back; the second makes it new. -/
structure InterpPart where
  keep : BaseIO (BaseIO Unit)
  renew : BaseIO Unit
instance : Nonempty InterpPart := ⟨⟨pure (pure ()), pure ()⟩⟩
/-- All of them (`Lib/Interps.lean`). -/
initialize interpParts : Cell (Array InterpPart) ← mkCell #[]
/-- Each interpreter has a value of its own in this cell, `fresh` at first. -/
def perInterp {α : Type} [Nonempty α] (c : Cell α) (fresh : α) : BaseIO Unit :=
  interpParts.modify (·.push { keep := do let v ← c.get; return c.set v, renew := c.set fresh })
/-- The same, `fresh` being made for each interpreter: a list or a dict must not be common to several. -/
def madePerInterp {α : Type} [Nonempty α] (c : Cell α) (fresh : BaseIO α) : BaseIO Unit :=
  interpParts.modify (·.push { keep := do let v ← c.get; return c.set v, renew := do c.set (← fresh) })
/-- Namespace of `sys`. -/
initialize sysD : U ← mkU Dict.empty
/-- Where the collector begins (`Gc.anchor`): the names of the interpreter that runs, what the running frames hold (`Gc.inFrames`), then a cell for each interpreter that does
not run, with what its names were when it stopped (`enterInterp`). What it knows of the objects of an interpreter so remains true when another one runs. See `theWorlds`. -/
initialize worlds : U ← mkU (#[] : Array U)
/-- `worlds`, filled when it is first asked for: an array made while the program starts is a constant, and the collector does not go through those. -/
def theWorlds : BaseIO (Cell (Array U)) := do
  let c := worlds.ref (Array U)
  if (← c.get).isEmpty then c.modify fun a => (((a.push sysModules).push sysD).push builtinsD).push Gc.inFrames
  return c
/-- `importlib._bootstrap` once it is in charge of imports. -/
initialize warmMod : Cell Value ← mkCell .none
/-- Puts `importlib` in charge of imports. -/
initialize warmHook : Cell (M Unit) ← mkCell (pure ())
initialize reprStack : Cell (Array USize) ← mkCell #[]

abbrev CallFn := Value → Array Value → Kw → M Value
/-- Tie the knots between modules: calling Python functions, resuming generators, importing. -/
initialize funcHook : Cell (U → Array Value → Kw → M Value) ← mkCell fun _ _ _ => pure .none
/-- Resume a generator with a value or an exception; `none` when it returns (see `GenState.ret`). -/
initialize genHook : Cell (U → Except Value Value → M (Option Value)) ← mkCell fun _ _ => pure none
/-- Next value of a generator, or `unbound` at the end. -/
initialize genNextHook : Cell (U → M Value) ← mkCell fun _ => pure .unbound
/-- The class of the functions made by `functools.lru_cache`, and a call of one, given its state. -/
initialize lruClass : Cell USize ← mkCell 0
initialize lruHook : Cell (U → Array Value → M Value) ← mkCell fun _ _ => pure .none
initialize importHook : Cell (String → M Value) ← mkCell fun _ => pure .none
/-- Told of the dict that a new function has as globals. -/
initialize globalsHook : Cell (Value → BaseIO Unit) ← mkCell fun _ => pure ()

-- ============================================================
-- Classes
-- ============================================================

@[inline] def rdDict (r : U) : BaseIO Dict := (r.ref Dict).get
@[inline] def modDict (r : U) (f : Dict → Dict) : BaseIO Unit := (r.ref Dict).modify f
@[inline] def rdList (r : U) : BaseIO (Array Value) := (r.ref (Array Value)).read
@[inline] def rdSet (r : U) : BaseIO PSet := (r.ref PSet).get
@[inline] def rdCls (r : U) : BaseIO ClassData := (r.ref ClassData).get
@[inline] def modCls (r : U) (f : ClassData → ClassData) : BaseIO Unit := (r.ref ClassData).modify f
@[inline] def rdFn (r : U) : BaseIO NFn := (r.ref NFn).get
@[inline] def rdFunc (r : U) : BaseIO FuncData := (r.ref FuncData).get
@[inline] def rdExc (r : U) : BaseIO ExcData := (r.ref ExcData).get
@[inline] def modExc (r : U) (f : ExcData → ExcData) : BaseIO Unit := (r.ref ExcData).modify f

def mkList (a : Array Value) : BaseIO Value := do
  Gc.tick 0
  return .list (← listNew a)
def mkDict (d : Dict) : BaseIO Value := do
  Gc.tick 0
  return .dict (← mkU d.copy)
/-- The same for contents that nothing else has. -/
def newDict (d : Dict) : BaseIO Value := do
  Gc.tick 0
  return .dict (← mkU d)
def newSet (s : PSet) : BaseIO Value := do
  Gc.tick 0
  return .set (← mkU s)
def newAttrs : BaseIO U := do
  Gc.tick 0
  mkU Dict.empty
/-- For an instance of the class `c`. -/
def newAttrsOf (c : U) : BaseIO U := do
  Gc.tick 0
  let t := (← rdCls c).keys
  mkU (if t.ks.isEmpty then t else t.like t.ks.size)
/-- `newAttrsOf` with the room of the `__slots__`, `n` of them, none of which has a value yet: `slotPut` takes it from there. -/
@[noinline] def newSlotsOf (c : U) (n : Nat) : BaseIO U := do
  Gc.tick 0
  let t := (← rdCls c).keys
  mkU { (if t.ks.isEmpty then t else t.like t.ks.size) with slots := padArr (Array.mkEmpty n) n }
/-- An instance of the class `c` got its attributes: the next ones begin with their names. -/
def knownAttrs (c d : U) : BaseIO Unit := do discard <| learn c d
/-- Instance of a built-in class around a payload. -/
def mkObj (c prim : Value) : BaseIO Value := do
  if let .cls r := c then return .obj c (← newAttrsOf r) prim
  return .obj c (← newAttrs) prim

/-- The dicts of the classes made here, by their addresses. -/
initialize builtinNs : Cell (Std.HashSet USize) ← mkCell {}
def mkTypeU (name : String) (bases : Array Value) (module : String := "builtins") : BaseIO U := do
  -- as in CPython, built-in classes have no `__module__` in their dictionary
  let empty := { Dict.empty with fwd := some Dict.ofClass }
  let ns ← mkU (if module == "builtins" then empty else empty.setStr "__module__" (mkText module))
  builtinNs.modify (·.insert ns.addr)
  let mut inherit : ClassData := { name, bases, mro := #[], ns, mcls := .unbound, builtin := true, module, hasDict := false, hasWeak := false }
  let mut mro := #[]
  for b in bases do
    if let .cls br := b then
      let bd ← rdCls br
      -- linearisation of the few multiple-inheritance cases, whose tails are shared
      mro := (mro.filter fun c => !bd.mro.any fun d => match c, d with | .cls x, .cls y => x.addr == y.addr | _, _ => false) ++ bd.mro
      inherit := { inherit with hasDict := inherit.hasDict || bd.hasDict, hasWeak := inherit.hasWeak || bd.hasWeak, hasDel := inherit.hasDel || bd.hasDel, tpNew := bd.tpNew, ends := bd.ends }
      inherit := { inherit with hasSetattr := inherit.hasSetattr || bd.hasSetattr, hasGetattribute := inherit.hasGetattribute || bd.hasGetattribute }
  let r ← mkU inherit
  modCls r fun c => { c with mro := #[.cls r] ++ mro, layout := .cls r }
  clsGrew
  for b in bases do
    if let .cls br := b then modCls br fun c => { c with subs := c.subs.push (r.raw, 0) }
  return r
def mkType0 (name : String) (bases : Array Value) (module : String := "builtins") : BaseIO Value := return .cls (← mkTypeU name bases module)
/-- `__doc__` of the built-in classes, looked up in a table when asked for (see `Objects.lean`). -/
initialize lazyDocT : Value ← mkType0 "doc" #[]
initialize lazyDoc : Value ← mkObj lazyDocT .unbound
/-- Create a built-in class. -/
def mkTypeB (name : String) (bases : Array Value) (module : String := "builtins") : BaseIO Value := do
  let c ← mkType0 name bases module
  if let .cls r := c then modDict (← rdCls r).ns (·.setStr "__doc__" lazyDoc)
  return c
def mkType (name : String) (base : Option Value) (module : String := "builtins") : BaseIO Value := mkTypeB name base.toArray module

/-- A class, known to be one: the kernel does not see into what `initialize` gives, but its type says this much. -/
abbrev ClassValue := { v : Value // ∃ r, v = .cls r }
instance : Nonempty ClassValue := ⟨⟨.cls (Classical.choice inferInstance), _, rfl⟩⟩
def mkClass (name : String) (bases : Array Value) : BaseIO ClassValue := do
  let r ← mkTypeU name bases
  modDict (← rdCls r).ns (·.setStr "__doc__" lazyDoc)
  return ⟨.cls r, r, rfl⟩
initialize objectC : ClassValue ← mkClass "object" #[]
def objectT : Value := objectC.1
def newT (name : String) (module : String := "builtins") : BaseIO Value := mkType name (some objectT) module
initialize typeC : ClassValue ← mkClass "type" #[objectT]
def typeT : Value := typeC.1
initialize noneT : Value ← newT "NoneType"
initialize intT : Value ← newT "int"
initialize boolT : Value ← mkType "bool" (some intT)
initialize floatT : Value ← newT "float"
initialize complexT : Value ← newT "complex"
initialize strC : ClassValue ← mkClass "str" #[objectT]
def strT : Value := strC.1
initialize bytesT : Value ← newT "bytes"
initialize bytearrayT : Value ← newT "bytearray"
initialize mviewT : Value ← newT "memoryview"
initialize ellipsisT : Value ← newT "ellipsis"
initialize notImplT : Value ← newT "NotImplementedType"
initialize tupleT : Value ← newT "tuple"
initialize listC : ClassValue ← mkClass "list" #[objectT]
def listT : Value := listC.1
initialize dictT : Value ← newT "dict"
initialize setT : Value ← newT "set"
initialize fsetT : Value ← newT "frozenset"
initialize sliceT : Value ← newT "slice"
initialize rangeC : ClassValue ← mkClass "range" #[objectT]
def rangeT : Value := rangeC.1
initialize funcT : Value ← newT "function"
initialize biT : Value ← newT "builtin_function_or_method"
initialize mdescT : Value ← newT "method_descriptor"
initialize wdescT : Value ← newT "wrapper_descriptor"
initialize cdescT : Value ← newT "classmethod_descriptor"
initialize mwrapT : Value ← newT "method-wrapper"
initialize getsetT : Value ← newT "getset_descriptor"
initialize memberT : Value ← newT "member_descriptor"
initialize mproxyT : Value ← newT "mappingproxy"
initialize cellT : Value ← newT "cell"
initialize methT : Value ← newT "method"
initialize moduleT : Value ← newT "module"
initialize propT : Value ← newT "property"
initialize staticT : Value ← newT "staticmethod"
initialize classmT : Value ← newT "classmethod"
initialize superT : Value ← newT "super"
initialize genT : Value ← newT "generator"
initialize coroT : Value ← newT "coroutine"
initialize agenT : Value ← newT "async_generator"
initialize keysT : Value ← newT "dict_keys"
initialize valuesT : Value ← newT "dict_values"
initialize itemsT : Value ← newT "dict_items"
initialize weakT : Value ← newT "ReferenceType" "weakref"
initialize tracebackT : Value ← newT "traceback"
initialize frameT : Value ← newT "frame"
initialize
  if let .cls c := tracebackT then tracebackClass.set c.raw
  if let .cls c := frameT then frameClass.set c.raw
initialize codeT : Value ← do
  let c ← newT "code"
  if let .cls r := c then modCls r ({ · with hasWeak := true })
  return c

/-- Types of native iterators, by name. -/
initialize iterTypes : Std.HashMap String Value ← do
  let mut m : Std.HashMap String Value := {}
  for n in ["map", "filter", "zip", "enumerate", "reversed", "list_iterator", "list_reverseiterator", "tuple_iterator", "str_iterator",
      "str_ascii_iterator", "range_iterator", "longrange_iterator", "dict_keyiterator", "dict_valueiterator", "dict_itemiterator",
      "dict_reversekeyiterator", "dict_reversevalueiterator", "dict_reverseitemiterator", "set_iterator", "bytes_iterator", "bytearray_iterator",
      "memory_iterator", "callable_iterator", "iterator", "coroutine_wrapper", "async_generator_asend", "async_generator_athrow", "anext_awaitable",
      "positions_iterator", "line_iterator"] do
    m := m.insert n (← newT n)
  for n in ["accumulate", "batched", "chain", "combinations", "combinations_with_replacement", "compress", "count", "cycle", "dropwhile", "filterfalse",
      "groupby", "_grouper", "islice", "pairwise", "permutations", "product", "repeat", "starmap", "takewhile", "_tee", "zip_longest"] do
    m := m.insert n (← newT n "itertools")
  for (n, md) in [("_deque_iterator", "collections"), ("_deque_reverse_iterator", "collections"), ("arrayiterator", "array"),
      ("callable_iterator_", "builtins"), ("odict_iterator", "builtins"), ("_element_iterator", "_elementtree")] do m := m.insert n (← newT n md)
  return m
def iterT (k : String) : Value := iterTypes[k]?.getD objectT
initialize mapT : Value ← pure (iterT "map")
initialize filterT : Value ← pure (iterT "filter")
initialize zipT : Value ← pure (iterT "zip")
initialize enumT : Value ← pure (iterT "enumerate")
initialize reversedT : Value ← pure (iterT "reversed")
initialize listIterT : Value ← pure (iterT "list_iterator")

/-- Exception class name, base names. -/
def excTree : List (String × List String) :=
  let sub (b : String) (l : List String) := l.map fun n => (n, [b])
  sub "BaseException" ["Exception", "GeneratorExit", "KeyboardInterrupt", "SystemExit", "BaseExceptionGroup"]
  ++ [("ExceptionGroup", ["BaseExceptionGroup", "Exception"])]
  ++ sub "Exception" ["ArithmeticError", "AssertionError", "AttributeError", "BufferError", "EOFError", "ImportError", "LookupError", "MemoryError",
    "NameError", "OSError", "ReferenceError", "RuntimeError", "StopAsyncIteration", "StopIteration", "SyntaxError", "SystemError", "TypeError",
    "ValueError", "Warning"]
  ++ sub "ArithmeticError" ["FloatingPointError", "OverflowError", "ZeroDivisionError"]
  ++ sub "ImportError" ["ModuleNotFoundError"] ++ sub "LookupError" ["IndexError", "KeyError"] ++ sub "NameError" ["UnboundLocalError"]
  ++ sub "OSError" ["BlockingIOError", "ChildProcessError", "ConnectionError", "FileExistsError", "FileNotFoundError", "InterruptedError",
    "IsADirectoryError", "NotADirectoryError", "PermissionError", "ProcessLookupError", "TimeoutError"]
  ++ sub "ConnectionError" ["BrokenPipeError", "ConnectionAbortedError", "ConnectionRefusedError", "ConnectionResetError"]
  ++ sub "RuntimeError" ["NotImplementedError", "RecursionError"] ++ sub "SyntaxError" ["IndentationError"] ++ sub "IndentationError" ["TabError"]
  ++ sub "ValueError" ["UnicodeError"] ++ sub "UnicodeError" ["UnicodeDecodeError", "UnicodeEncodeError", "UnicodeTranslateError"]
  ++ sub "Warning" ["BytesWarning", "DeprecationWarning", "EncodingWarning", "FutureWarning", "ImportWarning", "PendingDeprecationWarning",
    "ResourceWarning", "RuntimeWarning", "SyntaxWarning", "UnicodeWarning", "UserWarning"]

initialize baseExcC : ClassValue ← mkClass "BaseException" #[objectT]
def baseExcT : Value := baseExcC.1
initialize excTypes : Std.HashMap String ClassValue ← do
  if let .cls r := baseExcT then modCls r ({ · with hasDict := true })
  let mut m : Std.HashMap String ClassValue := {}
  m := m.insert "BaseException" baseExcC
  for (n, bs) in excTree do m := m.insert n (← mkClass n (bs.toArray.filterMap fun b => m[b]?.map (·.1)))
  -- most exceptions add nothing to the instances of their base
  let own := ["OSError", "SyntaxError", "SystemExit", "ImportError", "UnicodeDecodeError", "UnicodeEncodeError", "UnicodeTranslateError", "StopIteration",
    "NameError", "AttributeError", "BaseExceptionGroup"]
  for (n, bs) in excTree do
    if !own.contains n then
      if let (some ⟨.cls r, _⟩, some ⟨.cls b, _⟩) := (m[n]?, bs.head?.bind (m[·]?)) then
        let l := (← rdCls b).layout
        modCls r ({ · with layout := l })
  return m

def excC (name : String) : ClassValue := excTypes[name]?.getD baseExcC
@[inline] def excT (name : String) : Value := (excC name).1
/-- **The name of an exception gives a class**, any name: the type of the table says it. Which class it is, no type says. -/
theorem excT_class (name : String) : ∃ c, excT name = .cls c := (excC name).2

/-- Instance attributes held in `ExcData.fields`, with their value when unset. -/
def excFields : List (String × List String) :=
  [("StopIteration", ["value"]), ("SystemExit", ["code"]), ("ImportError", ["msg", "name", "path", "name_from"]), ("NameError", ["name"]), ("AttributeError", ["name", "obj"]),
   ("OSError", ["errno", "strerror", "filename", "filename2"]),
   ("SyntaxError", ["msg", "filename", "lineno", "offset", "text", "end_lineno", "end_offset", "print_file_and_line"]),
   ("UnicodeDecodeError", ["encoding", "object", "start", "end", "reason"]), ("UnicodeEncodeError", ["encoding", "object", "start", "end", "reason"]),
   ("UnicodeTranslateError", ["encoding", "object", "start", "end", "reason"]), ("BaseExceptionGroup", ["message", "exceptions"])]

/-- An error by its number of Linux, for who compares it; programs see the number of their system. -/
def linuxErr (n : Int) : Int :=
  if !System.Platform.isOSX then n else match n with
  | 35 => 11 | 37 => 114 | 36 => 115 | 58 => 108 | 53 => 103 | 61 => 111 | 54 => 104 | 60 => 110 | 38 => 88 | 56 => 106 | 11 => 35
  -- ENOTCAPABLE, which Linux does not have; the numbers of others stand for something else there
  | 107 => 13 | n => if n > 34 then 1000 + n else n
def errnoClass (n : Int) : String :=
  match linuxErr n with
  | 11 | 114 | 115 => "BlockingIOError" | 10 => "ChildProcessError" | 32 | 108 => "BrokenPipeError" | 103 => "ConnectionAbortedError"
  | 111 => "ConnectionRefusedError" | 104 => "ConnectionResetError" | 17 => "FileExistsError" | 2 => "FileNotFoundError" | 4 => "InterruptedError"
  | 21 => "IsADirectoryError" | 20 => "NotADirectoryError" | 1 | 13 => "PermissionError" | 3 => "ProcessLookupError" | 110 => "TimeoutError"
  | _ => "OSError"

/-- Fields derived from the constructor's arguments. -/
def excInitFields (kind : String) (a : Array Value) : Dict :=
  let g (i : Nat) := a[i]?.getD .none
  match kind with
  | "StopIteration" => Dict.ofStrs [("value", g 0)]
  | "UnicodeEncodeError" | "UnicodeDecodeError" => if a.size == 5 then Dict.ofStrs [("encoding", g 0), ("object", g 1), ("start", g 2), ("end", g 3), ("reason", g 4)] else Dict.empty
  | "UnicodeTranslateError" => if a.size == 4 then Dict.ofStrs [("object", g 0), ("start", g 1), ("end", g 2), ("reason", g 3)] else Dict.empty
  | "SystemExit" => Dict.ofStrs [("code", if a.size > 1 then .tuple a else g 0)]
  | "ImportError" => Dict.ofStrs (if a.size == 1 then [("msg", g 0)] else [])
  | "OSError" => if 2 ≤ a.size && a.size ≤ 5 then
      Dict.ofStrs ([("errno", g 0), ("strerror", g 1)] ++ (if a.size > 2 then [("filename", g 2)] else []) ++ (if a.size > 4 then [("filename2", g 4)] else []))
    else .empty
  | _ => .empty

/-- Exception instance with explicit native attributes. -/
def mkExcF (cls : Value) (args : Array Value) (fields : Dict) : BaseIO Value := do
  return .obj cls (← newAttrs) (.exc (← mkU ({ args, fields } : ExcData)))
/-- Instance of a built-in exception class. -/
def mkExc (cls : Value) (args : Array Value) : BaseIO Value := do
  let n ← match cls with | .cls r => return ← mkExcF cls args (excInitFields (← rdCls r).name args) | _ => pure ""
  mkExcF cls args (excInitFields n args)

def raise {α : Type} (cls msg : String) : M α := do throw (← mkExc (excT cls) #[mkText msg])
/-- `PyErr_NoMemory`. -/
@[noinline] def outOfMemory {α : Type} : M α := do throw (← mkExc (excT "MemoryError") #[])
def typeError {α : Type} (m : String) : M α := raise "TypeError" m
def valueError {α : Type} (m : String) : M α := raise "ValueError" m
def indexError {α : Type} (m : String) : M α := raise "IndexError" m
def attrError {α : Type} (m : String) : M α := raise "AttributeError" m
def keyError {α : Type} (k : Value) : M α := do throw (← mkExc (excT "KeyError") #[k])

@[extern c inline "({ extern char* strerror(int); lean_mk_string(strerror((int)#1)); })"] private opaque strerrorPrim (n : UInt32) : BaseIO String
@[noinline] def strerror (n : Nat) : BaseIO String := strerrorPrim n.toUInt32
def osError {α : Type} (n : Nat) (file file2 : Value := .none) : M α := do
  let args := #[Value.int n, mkText (← strerror n)] ++ (if file matches .none then #[] else if file2 matches .none then #[file] else #[file, .none, file2])
  let e ← mkExcF (excT (errnoClass n)) (args.extract 0 2) (excInitFields "OSError" args)
  throw e

/-- Run host I/O, turning failures into `OSError`. -/
def io {α : Type} (x : IO α) : M α := do
  match ← (x.toBaseIO : BaseIO _) with
  | .ok a => return a
  | .error e => err e
where
  err (e : IO.Error) : M α := do
    let some f := (match e with
      | .alreadyExists f c _ | .noFileOrDirectory f c _ | .invalidArgument f c _ | .permissionDenied f c _
      | .resourceExhausted f c _ | .inappropriateType f c _ | .noSuchThing f c _ => some (c, (f : Option String))
      | .interrupted f c _ => some (c, some f)
      | .otherError c _ | .resourceBusy c _ | .resourceVanished c _ | .unsupportedOperation c _ | .hardwareFault c _ | .unsatisfiedConstraints c _
      | .illegalOperation c _ | .protocolError c _ | .timeExpired c _ => some (c, none)
      | _ => none) | raise "OSError" (toString e)
    if f.1 == 0 then raise "OSError" (toString e)
    osError f.1.toNat ((f.2.map mkText).getD .none)

/-- `types.MethodType(f, x)` for a function `f` written in C is a method, not a function in C bound to `x`: its kind says so, with 8 added. -/
def methodOf (s f : Value) : Value := .meth s (match f with | .bi n k r => if k < 8 then .bi n (k + 8) r else f | _ => f)
/-- The function of a bound method, as the program gave it. -/
def boundFn (f : Value) : Value := match f with | .bi n k r => if k < 8 then f else .bi n (k - 8) r | _ => f

def typeOf : Value → Value
  | .obj c _ _ => c
  | .int _ => intT | .str _ | .wide _ => strT | .bool _ => boolT | .float _ => floatT | .none => noneT
  | .list _ => listT | .tuple _ => tupleT | .dict _ => dictT | .set _ => setT | .fset _ => fsetT
  | .bytes _ => bytesT | .bytearray _ => bytearrayT | .mview _ => mviewT | .complex .. => complexT
  | .ellipsis => ellipsisT | .notImpl => notImplT | .slice .. => sliceT | .range .. => rangeT
  | .func _ => funcT
  | .bi _ k _ => if k == 0 then biT else if k == 1 then mdescT else if k == 2 then wdescT else cdescT
  | .meth _ (.bi _ k _) _ => if k == 2 then mwrapT else if k < 8 then biT else methT
  | .meth .. => methT | .module _ => moduleT
  | .prop .. => propT | .staticm _ => staticT | .classm _ => classmT | .super .. => superT
  | .gen k _ => if k == 0 then genT else if k == 1 then coroT else agenT
  | .dview k _ => if k % 4 == 0 then keysT else if k % 4 == 1 then valuesT else itemsT
  | .iter k _ => iterT k
  | .cls _ => typeT
  | .desc m _ => if m then memberT else getsetT
  | .mproxy _ => mproxyT
  | .cell _ => cellT
  | .weak _ => weakT
  | .unbound | .dummy | .exc _ | .opq _ | .owned .. => objectT

/-- `type(v)`, taking metaclasses into account. -/
def typeOfM (v : @& Value) : BaseIO Value := do
  match v with
  | .cls r => match (← rdCls r).mcls with
    | .unbound => return typeT
    | m => return m
  | v => return typeOf v

def clsName (c : Value) : BaseIO String := do
  match c with
  | .cls r => return (← rdCls r).name
  | _ => return "?"
/-- `tp_name`: classes of C modules have their module in it, except those made by `PyErr_NewException`. -/
def tpName (c : Value) : BaseIO String := do
  match c with
  | .cls r =>
    let d ← rdCls r
    -- `ast.AST` and `typing.Generic` have a full name, their subclasses do not
    return if (d.builtin || d.native) && (!d.openT || d.name == "AST" || d.name == "Generic") && d.module != "builtins" then d.module ++ "." ++ d.name else d.name
  | _ => return "?"
def typeName (v : @& Value) : BaseIO String := do tpName (← typeOfM v)
/-- Name of the class without its module, as in most reprs. -/
def shortName (v : @& Value) : BaseIO String := do clsName (← typeOfM v)

/-- Find `name` along a class's MRO. -/
@[inline] def lookupMro (c : Value) (name : Nm) : BaseIO (Option Value) := do
  match c with
  | .cls r => match ← mroStr r name.h name.s with
    | .unbound => return none
    | v => return some v
  | _ => return none

def isCls (a b : Value) : Bool := match a, b with | .cls x, .cls y => x.addr == y.addr | _, _ => false
/-- A class is itself. That two of them are not one is said nowhere: the kernel knows nothing of addresses. -/
theorem isCls_self (c : ClassValue) : isCls c.1 c.1 = true := by obtain ⟨_, r, rfl⟩ := c; simp [isCls]
def isSubclassRaw (a b : Value) : BaseIO Bool := do
  match a, b with
  | .cls x, .cls y =>
    if x.addr == y.addr then return true
    inMro x y
  | _, _ => return false
/-- A class is a subclass of itself, in every world. -/
theorem isSubclassRaw_self (c : ClassValue) (w : ST.Internal.Void IO.RealWorld) : (isSubclassRaw c.1 c.1 w).val = true := by obtain ⟨_, r, rfl⟩ := c; simp only [isSubclassRaw, beq_self_eq_true, ↓reduceIte]; rfl

theorem isSubclassRaw_state (a b : Value) (w : ST.Internal.Void IO.RealWorld) : (isSubclassRaw a b w).state = w := by
  unfold isSubclassRaw; split
  · split
    · rfl
    · exact inMro_state ..
  · rfl
/-- The initializer of `BaseException`. -/
initialize excInit : Cell Fn ← mkCell default

def isExc (v : Value) (name : String) : BaseIO Bool := isSubclassRaw (typeOf v) (excT name)

def excData? (v : Value) : BaseIO (Option ExcData) := do
  match v.prim with | .exc r => some <$> rdExc r | _ => return none
/-- Arguments of an exception instance. -/
def excArgs (v : Value) : BaseIO (Array Value) := return ((← excData? v).map (·.args)).getD #[]
/-- Native attribute of an exception. -/
def excField (v : Value) (n : String) : BaseIO Value := return ((← excData? v).bind (·.fields.getStr? n)).getD .none
def setExcField (e : Value) (n : String) (v : Value) : BaseIO Unit := do
  if let .exc r := e.prim then modExc r fun d => { d with fields := d.fields.setStr n v }

def fnV (name : String) (f : Fn) (kind : Nat := 0) (owner : Value := .none) : BaseIO Value := return .bi name kind (← mkU ({ fn := f, owner } : NFn))

/-- Least and greatest number of arguments of the special methods that CPython makes from the slots of a type. -/
def slotCounts : Std.HashMap String (Nat × Nat) := Std.HashMap.ofList (
  (["__repr__", "__str__", "__hash__", "__iter__", "__next__", "__len__", "__neg__", "__pos__", "__abs__", "__invert__", "__bool__", "__int__",
    "__float__", "__index__", "__await__", "__aiter__", "__anext__", "__del__"].map (·, 0, 0))
  ++ (["__setattr__", "__setitem__", "__set__"].map (·, 2, 2))
  ++ (["__pow__", "__rpow__", "__get__"].map (·, 1, 2))
  ++ (["__lt__", "__le__", "__eq__", "__ne__", "__gt__", "__ge__", "__getattribute__", "__delattr__", "__getitem__", "__delitem__", "__contains__",
    "__delete__", "__divmod__", "__rdivmod__", "__ipow__", "__buffer__", "__release_buffer__"].map (·, 1, 1))
  ++ (["add", "sub", "mul", "matmul", "mod", "truediv", "floordiv", "lshift", "rshift", "and", "xor", "or"].flatMap fun o =>
    ["__" ++ o ++ "__", "__r" ++ o ++ "__", "__i" ++ o ++ "__"].map (·, 1, 1)))
/-- Number of arguments of the other special methods, which CPython lists as `METH_NOARGS` or `METH_O` wherever it has them. -/
def plainCounts : Std.HashMap String Nat := Std.HashMap.ofList (
  (["__reduce__", "__sizeof__", "__copy__", "__reversed__", "__length_hint__", "__trunc__", "__floor__", "__ceil__", "__complex__", "__bytes__",
    "__getnewargs__", "__fspath__", "__dir__", "__getstate__", "__subclasses__"].map (·, 0))
  ++ (["__reduce_ex__", "__setstate__", "__deepcopy__", "__class_getitem__", "__instancecheck__", "__subclasscheck__", "__format__", "__mro_entries__"].map (·, 1)))
def slotArity (name : String) : Option (Nat × Nat) := slotCounts[name]?
/-- Methods that CPython defines beside the slot (`METH_COEXIST`): their errors are those of any method. -/
def beside (cls name : String) : Bool :=
  (name == "__contains__" && (cls == "dict" || cls == "set" || cls == "frozenset")) || (name == "__getitem__" && (cls == "dict" || cls == "list"))
/-- The error of a special method called with the wrong arguments, when CPython makes it from a slot (`wrap_binaryfunc`…). -/
def slotArgs (cls name : String) (count : Nat) (kw : Bool) : M Unit := do
  if beside cls name then return
  match slotArity name with
  | none => return
  | some (lo, hi) =>
  if kw then typeError s!"wrapper {name}() takes no keyword arguments"
  if count < lo || count > hi then
    let k := if count < lo then lo else hi
    -- repeated by a number (`wrap_indexargfunc`): counted by `PyArg_UnpackTuple`, as what has an optional argument
    let byIndex := ["__mul__", "__rmul__", "__imul__"].contains name && ["str", "bytes", "bytearray", "list", "tuple", "deque", "array"].contains cls
      || name == "__buffer__" || name == "__release_buffer__"
    typeError s!"{if hi == 2 || byIndex then " " else ""}expected {if lo == hi then "" else if count < lo then "at least " else "at most "}{k} argument{if k == 1 then "" else "s"}, got {count}"

/-- How CPython reads the arguments of a function, where its errors are not those of the usual ways (`argForms`). -/
inductive ArgForm where
  /-- As if keywords could be given: Argument Clinic, for a method that asks for its class (`METH_METHOD`). -/
  | key
  /-- `PyArg_ParseTuple`. -/
  | parse
  /-- The same, in a function called without a vector (`METH_VARARGS`): it does not tell its module or class when it refuses keywords. -/
  | parse0
  /-- `PyArg_UnpackTuple` in such a function. -/
  | unpack0
deriving BEq
/-- Functions as `module.name` or `class.name`, those of `builtins` without a module. The lists come from calls of every function and method of the
modules in C, by CPython 3.12.16. -/
def argForms : Std.HashMap String ArgForm := Std.HashMap.ofList (
  let l (f : ArgForm) (s : String) := (pieces s 32).map (·, f)
  l .key "Compress.__copy__ Compress.__deepcopy__ Compress.compress Compress.copy Compress.flush Decompress.__copy__ Decompress.__deepcopy__ Decompress.copy Decompress.flush \
Element.__copy__ Element.__setstate__ Element.append Element.extend Element.itertext Element.makeelement BufferedRandom.truncate BufferedReader.truncate BufferedWriter.truncate \
BytesIO.getbuffer FileIO.close FileIO.read FileIO.readinto FileIO.truncate FileIO.write _BufferedIOBase.detach _BufferedIOBase.read _BufferedIOBase.read1 _BufferedIOBase.write \
_IOBase.fileno _IOBase.seek _IOBase.truncate _TextIOBase.detach _TextIOBase.read _TextIOBase.readline _TextIOBase.write Connection.create_collation \
Connection.create_window_function Connection.blobopen Connection.create_function Future.exception Future.get_loop Future.remove_done_callback Future.set_exception Future.set_result \
Pickler.dump Unpickler.find_class Unpickler.load SHA256Type.copy SHA512Type.copy md5.copy sha1.copy SimpleQueue.get_nowait ZoneInfo._unpickle ZoneInfo.dst ZoneInfo.tzname \
ZoneInfo.utcoffset array.__reduce_ex__ array.extend array.fromfile array.tofile arrayiterator.__reduce__ xmlparser.ExternalEntityParserCreate xmlparser.Parse xmlparser.ParseFile \
xmlparser.SetAllocTrackerActivationThreshold xmlparser.SetAllocTrackerMaximumAmplification xmlparser.SetBillionLaughsAttackProtectionActivationThreshold \
xmlparser.SetBillionLaughsAttackProtectionMaximumAmplification xmlparser.UseForeignDTD _csv.field_size_limit SRE_Scanner.match SRE_Scanner.search DirEntry.is_junction DirEntry.is_symlink"
  ++ l .parse "RLock._acquire_restore SemLock._rebuild _curses.tparm date.__format__ time.__format__ datetime.__reduce_ex__ time.__reduce_ex__ deque.insert posix.kill posix.killpg \
posix.sched_setaffinity posix.sched_setparam posix.sched_setscheduler posix.setpgid posix.tcsetpgrp posix.waitid posix.waitpid socket.getsockopt socket.listen socket.recv \
socket.recvfrom socket.recvmsg socket.recvmsg_into socket.send socket.sendall socket.sendmsg"
  ++ l .parse0 "_ctypes.PyObj_FromPtr _json.scanstring _socket.CMSG_LEN _socket.CMSG_SPACE _socket.gethostbyaddr _socket.gethostbyname _socket.gethostbyname_ex _socket.getnameinfo \
_socket.getprotobyname _socket.getservbyname _socket.getservbyport _socket.htons _socket.inet_aton _socket.inet_ntoa _socket.inet_ntop _socket.inet_pton _socket.ntohs \
_socket.socketpair _socket.sethostname _socket.if_nametoindex _thread.stack_size date.fromordinal datetime.strptime datetime.utcfromtimestamp faulthandler.unregister ossaudiodev.open time.clock_getres time.clock_gettime \
time.clock_gettime_ns time.clock_settime time.clock_settime_ns time.ctime time.get_clock_info time.gmtime time.localtime time.pthread_getcpuclockid time.strftime"
  ++ l .unpack0 "_functools.reduce time.asctime")
/-- The error of the function `qual`, whose last name is `name`, that takes `lo` to `hi` arguments and was called with `n` and `kw` keywords, when it
is one of `argForms`. -/
def formArgs (qual name : String) (lo hi n kw : Nat) : M Unit := do
  let some f := argForms[qual]? | return
  let s (n : Nat) : String := if n == 1 then "" else "s"
  let few := n < lo
  let k := if few then lo else hi
  match f with
  | .key =>
    if hi == 0 then typeError s!"{name}() takes no arguments"
    if n + kw > hi then typeError s!"{name}() takes at most {hi} {if n == 0 then "keyword " else ""}argument{s hi} ({n + kw} given)"
    if few then typeError s!"{name}() takes {if lo < hi then "at least" else "exactly"} {lo} positional argument{s lo} ({n} given)"
  | .parse | .parse0 =>
    if kw > 0 then typeError s!"{if f == .parse then qual else name}() takes no keyword arguments"
    if few || n > hi then typeError s!"{name}() takes {if lo == hi then "exactly" else if few then "at least" else "at most"} {k} argument{s k} ({n} given)"
  | .unpack0 =>
    if kw > 0 then typeError s!"{name}() takes no keyword arguments"
    if few || n > hi then typeError s!"{name} expected {if lo == hi then "" else if few then "at least " else "at most "}{k} argument{s k}, got {n}"

/-- Is `f` the method `name` of `object`? -/
def isObjectFn (f : Value) (name : String) : BaseIO Bool := do
  match f with
  | .bi n _ r => return n == name && (isCls (← rdFn r).owner objectT)
  | _ => return false

/-- Does creating an instance of `c` go through a `__new__` written in Python? A built-in one found in the namespace
of a class leaves the slot inherited from its base. -/
partial def pyNew (c : Value) : BaseIO Bool := do
  let .cls r := c | return false
  let cd ← rdCls r
  if cd.builtin then return false
  for k in cd.mro do
    let .cls kr := k | continue
    if (← rdCls kr).hadNew then return true
    match (← rdDict (← rdCls kr).ns).getStr? "__new__" with
    | none => continue
    | some (.bi ..) => if (← rdCls kr).builtin then return false else if kr.addr == r.addr then break else return ← pyNew k
    | some _ => return true
  for b in cd.bases do if ← pyNew b then return true
  return false

/-- Names of methods that fill type slots. -/
def slotNames : Std.HashSet String := Std.HashSet.ofList (["__repr__", "__str__", "__hash__", "__call__", "__getattribute__", "__setattr__", "__delattr__", "__lt__", "__le__",
  "__eq__", "__ne__", "__gt__", "__ge__", "__iter__", "__next__", "__get__", "__set__", "__delete__", "__init__", "__del__", "__len__", "__getitem__",
  "__setitem__", "__delitem__", "__contains__", "__bool__", "__neg__", "__pos__", "__abs__", "__invert__", "__int__", "__float__", "__index__",
  "__await__", "__aiter__", "__anext__", "__buffer__", "__release_buffer__"]
  ++ ["add", "sub", "mul", "matmul", "truediv", "mod", "pow", "lshift", "rshift", "or", "xor", "and", "floordiv", "divmod"].flatMap fun n =>
    [s!"__{n}__", s!"__r{n}__", s!"__i{n}__"])

def regV (c : Value) (name : String) (v : Value) : BaseIO Unit := do
  if let .cls r := c then
    modDict (← rdCls r).ns (·.setStr name v)
    if name == "__del__" then modCls r ({ · with hasDel := true })
/-- Is it a method that CPython makes from a slot (`wrapper_descriptor`)? -/
def fromSlot (c : Value) (name : String) : BaseIO Bool := do
  if !slotNames.contains name then return false
  return !beside (← match c with | .cls r => (·.name) <$> rdCls r | _ => pure "") name
/-- Register a method that counts its arguments itself. -/
def regRaw (c : Value) (name : String) (f : Fn) : BaseIO Unit := do
  regV c name (.bi name (if ← fromSlot c name then 2 else 1) (← mkU ({ fn := f, owner := c } : NFn)))
/-- A method of `c` that takes `hi` arguments at most was called with `n`, which are too few or too many, or with keywords. -/
@[noinline] def badCount (c : Value) (name : String) (lo hi n kw : Nat) : M Value := do
  let cls ← match c with | .cls r => (·.name) <$> rdCls r | _ => pure ""
  formArgs s!"{cls}.{name}" name lo hi n kw
  slotArgs cls name n (kw > 0)
  if kw > 0 then typeError s!"{cls}.{name}() takes no keyword arguments"
  typeError (if hi == 0 then s!"{cls}.{name}() takes no arguments ({n} given)" else s!"{cls}.{name}() takes exactly one argument ({n} given)")
/-- `taking` for the usual numbers: these closures hold little, and little is counted at each call. -/
private def taking0 (bad : Nat → Nat → M Value) (f : Fn) : Fn := fun a kw => if a.size == 1 && kw.isEmpty then f a kw else bad (a.size - 1) kw.size
private def taking1 (bad : Nat → Nat → M Value) (f : Fn) : Fn := fun a kw => if a.size == 2 && kw.isEmpty then f a kw else bad (a.size - 1) kw.size
/-- `f`, which may then read its arguments without counting them: `self` and `lo` to `hi` others. -/
@[noinline] def taking (c : Value) (name : String) (lo hi : Nat) (f : Fn) : BaseIO Fn := do
  let bad := badCount c name lo hi
  if hi == 0 then return taking0 bad f
  if lo == 1 && hi == 1 then return taking1 bad f
  return fun a kw => if lo < a.size && a.size ≤ hi + 1 && kw.isEmpty then f a kw else bad (a.size - 1) kw.size
/-- The special method `name` with a check of its arguments, where the name says how many it takes. An action: a function would look for the name
at each call of the method. -/
def countedAs (c : Value) (name : String) (f : Fn) : BaseIO Fn := do
  match slotCounts[name]? with
  | some (lo, hi) => taking c name lo hi f
  | none => match plainCounts[name]? with
    | some n => taking c name n n f
    | none => return f
/-- Register a method on a built-in class. -/
def reg (c : Value) (name : String) (f : Fn) : BaseIO Unit := do regRaw c name (← countedAs c name f)
/-- Register a method that takes `n` arguments besides `self`: none (`METH_NOARGS`) or one (`METH_O`). -/
def regO (c : Value) (name : String) (n : Nat) (f : Array Value → M Value) : BaseIO Unit := do
  regRaw c name (← taking c name n n fun a _ => f a)
/-- Computed attribute of a built-in class. -/
def regGet (c : Value) (name : String) (get : Value → M Value) (set : Option (Value → Value → M Unit) := none) (member : Bool := false) : BaseIO Unit := do
  regV c name (.desc member (← mkU ({ name, owner := c, get, set } : DescData)))
/-- Change a built-in class and those below. -/
partial def changeAll (r : U) (f : ClassData → ClassData) : BaseIO Unit := do
  modCls r f
  for (a, k) in (← rdCls r).subs do if k == 0 then changeAll (← revive a) f
/-- `__new__` that looks at its arguments itself. -/
def regNewRaw (c : Value) (f : Fn) : BaseIO Unit := do
  if let .cls r := c then changeAll r fun d => { d with tpNew := .unbound }
  -- it is found as a plain function
  regV c "__new__" (.bi "__new__" 0 (← mkU ({ fn := f, owner := c } : NFn)))
/-- Thread that has the turn, 0 when it was given. -/
initialize Ffi.holder : Cell Nat ← mkCell 0
/-- What a cell common to all holds for each thread, by the thread: what is put there and taken out again around something that may give the turn
(code of Python, a file, SQL) would be found, or taken out, by another thread. For the thread that has the turn. -/
abbrev ByThread (α : Type) := Array (Nat × α)
def mine {α : Type} (c : Cell (ByThread α)) : BaseIO (Option α) := do
  let a ← c.get
  if a.isEmpty then return none
  let me ← Ffi.holder.get
  return (a.find? (·.1 == me)).map (·.2)
def setMine {α : Type} (c : Cell (ByThread α)) (v : Option α) : BaseIO Unit := do
  let me ← Ffi.holder.get
  c.modify fun a =>
    let a := if a.isEmpty then a else a.filter (·.1 != me)
    match v with | some v => a.push (me, v) | none => a

/-- C code calls the `tp_new` of a built-in type for one of its own: `__new__` does not ask then whether this is safe. -/
initialize newFromC : Cell (ByThread Unit) ← mkCell #[]
def wasFromC : BaseIO Bool := do
  if (← mine newFromC).isNone then return false
  setMine newFromC none
  return true
/-- `tp_new_wrapper` of `c`, asked for an instance of `s`, which has no `tp_new`. C code that calls the `tp_new` of `c` does not come through this wrapper. -/
def notSafe (c s : Value) : M Unit := do
  if (← mine newFromC).isNone then typeError s!"{← tpName c}.__new__({← tpName s}) is not safe, use {← tpName s}.__new__()"
/-- `tp_new_wrapper`: `f`, once its first argument is known to be a subclass of `c`. -/
def checkedNew (c : Value) (f : Fn) : Fn := fun a kw => do
  if let some s := a[0]? then
    if ← isSubclassRaw s c then
      if let .cls r := s then if (← rdCls r).noNew then notSafe c s
      return ← f a kw
    if !(s matches .cls _) then typeError s!"{← tpName c}.__new__(X): X is not a type object ({← typeName s})"
    typeError s!"{← tpName c}.__new__({← tpName s}): {← tpName s} is not a subtype of {← tpName c}"
  typeError s!"{← tpName c}.__new__(): not enough arguments"
/-- Register a static method, or `__new__`, whose first argument is then a subclass of `c` (`tp_new_wrapper`). -/
def regStatic (c : Value) (name : String) (f : Fn) : BaseIO Unit := do
  if name != "__new__" then return ← regV c name (← mkObj staticT (.staticm (← mkU (Value.bi name 0 (← mkU ({ fn := f, owner := c } : NFn))))))
  regNewRaw c (checkedNew c f)
/-- What makes the instances of `c`, in CPython only a part of `tp_new` or `tp_alloc`: `__new__` is that of the base, which comes here for them. -/
def regMaker (c : Value) (f : Value → Array Value → Kw → M Value) : BaseIO Unit := do
  let v := Value.bi "__new__" 0 (← mkU ({ fn := fun a kw => f a[0]! (a.extract 1 a.size) kw, owner := c } : NFn))
  if let .cls r := c then changeAll r fun d => { d with tpNew := v }
/-- Nobody makes instances of these classes but the interpreter. -/
def regNoNew (cs : List Value) : BaseIO Unit := do
  for c in cs do if let .cls r := c then modCls r ({ · with noNew := true })
/-- What frees the resource of an instance of `c`, as `tp_dealloc` does: a program does not see it, and it runs after its `__del__`. -/
def regEnd (c : Value) (f : Value → M Value) : BaseIO Unit := do
  let v := Value.bi "__del__" 0 (← mkU ({ fn := fun a _ => f a[0]!, owner := c } : NFn))
  if let .cls r := c then changeAll r fun d => { d with hasDel := true, ends := #[v] ++ d.ends }
/-- Register a class method that counts its arguments itself. -/
def regClassRaw (c : Value) (name : String) (f : Fn) : BaseIO Unit := do
  regV c name (.bi name 3 (← mkU ({ fn := f, owner := c } : NFn)))
def regClass (c : Value) (name : String) (f : Fn) : BaseIO Unit := do regClassRaw c name (← countedAs c name f)
def builtin (name : String) (f : Fn) : BaseIO Unit := do
  modDict builtinsD (·.setStr name (.bi name 0 (← mkU ({ fn := f, owner := .lit "builtins" } : NFn))))

/-- Call-site helpers for native functions. -/
def arity (name : String) (a : Array Value) (lo hi : Nat) : M Unit := do
  if a.size < lo || a.size > hi then
    if ["find", "rfind", "index", "rindex", "count", "startswith", "endswith"].contains name && hi == 3 then
      typeError s!"{name}() takes at {if a.size < lo then "least" else "most"} {if a.size < lo then lo else hi} argument{if a.size < lo then "" else "s"} ({a.size} given)"
    typeError s!"{name} expected {if lo == hi then "" else if a.size < lo then "at least " else "at most "}{if a.size < lo then lo else hi} argument{if (if a.size < lo then lo else hi) == 1 then "" else "s"}, got {a.size}"
def Kw.find (kw : Kw) (n : String) : Option Value := (kw.find? (·.1 == n)).map (·.2)
/-- Names of arguments that were keys of a class derived from `str`. `Kw` holds texts: each of these keys has here a text made for it alone, by
whose address it is found again where the arguments become a dictionary. An entry goes when nothing else has its text. -/
initialize ownNames : Cell (Array (String × Value)) ← mkCell #[]
/-- Is there one? -/
initialize anyOwn : Cell Bool ← mkCell false
@[extern c inline "lean_mk_string_unchecked(lean_string_cstr(#1), lean_string_size(#1) - 1, lean_string_len(#1))"] private opaque newTextPrim (s : @& String) : BaseIO String
/-- Another text, equal to this one. -/
@[noinline] def newText (s : @& String) : BaseIO String := newTextPrim s
/-- Is the text of the `i`th pair held by the pair alone? -/
@[extern c inline "({ int r_ = lean_ctor_get(lean_array_get_core(#1, #2), 0)->m_rc; (uint8_t)(r_ == 1 || r_ == -1); })"] private opaque lastTextPrim (a : @& Array (String × Value)) (i : USize) : BaseIO Bool
def forgetNames : BaseIO Unit := do
  if !(← anyOwn.get) then return
  let t ← ownNames.get
  let mut kept := #[]
  for h : i in [0:t.size] do if !(← lastTextPrim t i.toUSize) then kept := kept.push t[i]
  if kept.size == t.size then return
  anyOwn.set !kept.isEmpty
  ownNames.set kept
/-- The text that stands for a key among the names of arguments. -/
def argName (k : Value) : M String := do
  match k with
  | .str s | .wide s => return s
  | _ =>
    let some s := k.prim.text? | typeError "keywords must be strings"
    forgetNames
    let s ← newTextPrim s
    ownNames.modify (·.push (s, k))
    anyOwn.set true
    return s
/-- The key that the name of an argument was made from. -/
def argKey (n : String) : BaseIO Value := do
  if ← anyOwn.get then for (s, k) in ← ownNames.get do if (← sameStr s n).1 then return k
  return mkText n
/-- A call with names that `argName` made: they are forgotten when it is over. -/
@[inline] def withNames {α : Type} (x : M α) : M α := do
  if ← anyOwn.get then
    match ← x.result with
    | .ok v => forgetNames; return v
    | .error e => forgetNames; throw e
  else x
/-- For a built-in function that looks for the names it knows: when a key of another class has the text of another name, only one of the two
arguments would be seen. -/
def namedOnce (kw : Kw) (fn : String) : M Unit := do
  if kw.size > 1 then if ← anyOwn.get then
    for i in [1:kw.size] do if kw.any (·.1 == kw[i]!.1) (stop := i) then typeError s!"invalid keyword argument for {fn}"
/-- For a built-in function that has only the names `names`. -/
def onlyNamed (kw : Kw) (fn : String) (names : List String) : M Unit := do
  for (k, _) in kw do if !names.contains k then typeError s!"'{k}' is an invalid keyword argument for {fn}"
  namedOnce kw fn
/-- Positional-or-keyword argument. -/
def argOr (a : Array Value) (kw : Kw) (i : Nat) (n : String) (d : Value) : Value := (a[i]?.orElse fun _ => kw.find n).getD d

-- ============================================================
-- Calls
-- ============================================================

initialize callHook : Cell CallFn ← mkCell fun _ _ _ => pure .none

/-- This thread's stack, of which 256 MB are used at most. The first thread's is that of the process, whose size is a limit (`stackLimit`). It is short
when 4 MB are left, or half of a stack of up to 8 MB. 0: is it short? 1: is half of what is kept then used up too? 2: number of bytes up to there. -/
@[extern c inline "({\n%:ifdef __APPLE__\nstatic __thread char *lim_; static __thread size_t m_; char* at_ = (char*)__builtin_frame_address(0); if (!lim_) { extern unsigned long pthread_self(void); extern void* pthread_get_stackaddr_np(unsigned long); extern size_t pthread_get_stacksize_np(unsigned long); \
  const size_t most_ = 0x10000000; size_t n_ = pthread_get_stacksize_np(pthread_self()); char* p_ = (char*)pthread_get_stackaddr_np(pthread_self()) - n_; \
  m_ = n_ > 0x800000 ? 0x400000 : n_ / 2; lim_ = p_ + (n_ > most_ ? n_ - most_ : 0) + m_; } \
  size_t r_ = #1 == 0 ? at_ < lim_ : #1 == 1 ? at_ < lim_ - m_ / 2 : at_ < lim_ - m_ / 2 ? 0 : (size_t)(at_ - lim_) + m_ / 2; r_;\n%:else\n static __thread char *lim_; static __thread size_t m_; char* at_ = (char*)__builtin_frame_address(0); if (!lim_) { \
  extern int pthread_getattr_np(unsigned long, void*); extern unsigned long pthread_self(void); extern int pthread_attr_getstack(const void*, void**, size_t*); extern int pthread_attr_destroy(void*); \
  extern int getrlimit(int, void*); extern int getpid(void); extern long syscall(long, ...); extern unsigned long getauxval(unsigned long); \
  size_t a_[8], l_[2] = {0, 0}, n_ = 0; void* p_ = 0; char* e_ = (char*)((getauxval(31) | 0xFFF) + 1); const size_t most_ = 0x10000000; getrlimit(3, l_); \
  if (at_ < e_ && (size_t)(e_ - at_) < l_[0] && (size_t)(e_ - at_) < most_ && getpid() == (int)syscall(186)) { n_ = l_[0] < most_ ? l_[0] : most_; p_ = e_ - n_; } \
  else if (pthread_getattr_np(pthread_self(), a_) == 0) { pthread_attr_getstack(a_, &p_, &n_); pthread_attr_destroy(a_); } \
  m_ = n_ > 0x800000 ? 0x400000 : n_ / 2; lim_ = p_ ? (char*)p_ + (n_ > most_ ? n_ - most_ : 0) + m_ : (char*)1; } \
  size_t r_ = #1 == 0 ? at_ < lim_ : #1 == 1 ? at_ < lim_ - m_ / 2 : lim_ == (char*)1 ? 0x10000000 : at_ < lim_ - m_ / 2 ? 0 : (size_t)(at_ - lim_) + m_ / 2; r_; \n%:endif\n})"]
private opaque stackPrimW (what : USize) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld USize // Still w o.state } := ⟨⟨0, w⟩, .refl w⟩
@[inline] private def stackPrim (what : USize) : BaseIO USize := fun w => (stackPrimW what w).1
@[noinline] def stackLowOp (u : Unit) : BaseIO UInt8 := do let _ := u; return (← stackPrim 0).toUInt8
/-- Is little left of this thread's stack? -/
@[inline] def stackLow : BaseIO Bool := do return (← stackLowOp ()) != 0
/-- It looks at the stack, and writes in no cell. -/
theorem stackLow_still (w : ST.Internal.Void IO.RealWorld) : Still w (stackLow w).state := (stackPrimW 0 w).2
/-- Is there so little left that what cannot raise must stop too? -/
@[noinline] def stackOut (u : Unit) : BaseIO Bool := do let _ := u; return (← stackPrim 1) != 0
/-- How many calls of `each` bytes the stack still takes. For recursions that cannot ask on their way. -/
@[noinline] def stackRoom (each : USize) : BaseIO Nat := return ((← stackPrim 2) / each).toNat

/-- For a recursion written in Lean, which nothing else counts: the end is an exception, on a stack of any size. -/
@[inline] def askRoom : M Unit := do if ← stackLow then raise "RecursionError" "maximum recursion depth exceeded"

/-- Closure cells seen from Python: an object around the cell (a bare `.cell` in a local slot is the slot's own). -/
def cellV (v : Value) : Value := match v with | .cell u => .obj cellT u (.opq u) | v => v
def cell? (v : Value) : Option U := match v with | .obj c _ (.opq u) => if isCls c cellT then some u else none | _ => none

/-- The class and the object of a `super`, and the class by which it looks, also of an instance of a subclass, whose `__init__` puts them into a cell; none before. -/
def superOf (v : Value) : BaseIO (Option (Value × Value × Value)) := do
  match v.prim with
  | .super (.cell r) _ _ => return match ← (r.ref Value).get with | .tuple #[c, s, t] => some (c, s, t) | _ => none
  | .super c s t => return some (c, s, t)
  | _ => return none

/-- The class that a class method written in C is bound to (`classmethod_get`). -/
def cmethodCls (name : String) (owner c : Value) : M Unit := do
  if !(c matches .cls _) then typeError s!"descriptor '{name}' for type '{← tpName owner}' needs a type, not a '{← typeName c}' as arg 2"
  if !(← isSubclassRaw c owner) then typeError s!"descriptor '{name}' requires a subtype of '{← tpName owner}' but received '{← tpName c}'"

/-- Keeps `v` until here, as the stack of CPython does while a method runs: `sys.getrefcount` counts it. -/
@[extern c inline "lean_box(0)"] private opaque heldW (v : @& Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Unit // Still w o.state } := ⟨⟨(), w⟩, .refl w⟩
@[inline] def held (v : @& Value) : BaseIO Unit := fun w => (heldW v w).1
/-- One more reference to `v`, where CPython has one; `held` ends it. -/
@[extern c inline "(lean_inc(#1), #1)"] private opaque oneMoreW (v : @& Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Value // Still w o.state } := ⟨⟨v, w⟩, .refl w⟩
@[inline] def oneMore (v : @& Value) : BaseIO Value := fun w => (oneMoreW v w).1
/-- Cell of the object of C whose bound method is being called: the array of arguments then has one more reference to it than CPython's stack. -/
initialize boundSelf : Cell USize ← mkCell 0
@[extern c inline "((uint8_t)(!lean_is_scalar(#1) && !lean_is_exclusive(#1)))"] private opaque heldPrim (f : @& Value) : BaseIO Bool
/-- `f` is a bound method, about to be called. One that ends with the call gives its reference to the array. -/
@[noinline] def noteBound (f : @& Value) : BaseIO Unit := do
  if let .meth (.obj _ d (.owned ..)) _ _ := f then if ← heldPrim f then boundSelf.set d.raw

def callKw (f : Value) (args : Array Value) (kw : Kw) : M Value := do
  if ← stackLow then raise "RecursionError" "maximum recursion depth exceeded"
  match f with
  | .func r => (← funcHook.get) r args kw
  | .bi _ 0 r => (← rdFn r).fn args kw
  | .bi _ 1 r | .bi _ 2 r =>
    let nf ← rdFn r
    let name := match f with | .bi n _ _ => n | _ => ""
    if h : 0 < args.size then
      if !isCls (typeOf args[0]) nf.owner && !(← isSubclassRaw (typeOf args[0]) nf.owner) && !(← isSubclassRaw (← typeOfM args[0]) nf.owner) then
        if isCls (typeOf f) wdescT then typeError s!"descriptor '{name}' requires a '{← tpName nf.owner}' object but received a '{← typeName args[0]}'"
        typeError s!"descriptor '{name}' for '{← tpName nf.owner}' objects doesn't apply to a '{← typeName args[0]}' object"
      nf.fn args kw
    else if isCls (typeOf f) wdescT then typeError s!"descriptor '{name}' of '{← tpName nf.owner}' object needs an argument"
    else typeError s!"unbound method {← clsName nf.owner}.{name}() needs an argument"
  | .bi name 3 r =>
    let nf ← rdFn r
    let some c := args[0]? | typeError s!"descriptor '{name}' of '{← tpName nf.owner}' object needs an argument"
    cmethodCls name nf.owner c
    nf.fn args kw
  | .meth s (.func r) _ => (← funcHook.get) r (consArr s args) kw
  | .meth s (.bi _ _ r) _ => noteBound f; (← rdFn r).fn (consArr s args) kw
  | _ => (← callHook.get) f args kw
@[inline] def call (f : Value) (args : Array Value) : M Value := callKw f args #[]
/-- A call whose keywords come from `argName`. -/
def callNamed (f : Value) (args : Array Value) (kw : Kw) : M Value := if kw.isEmpty then callKw f args kw else withNames (callKw f args kw)

-- ============================================================
-- Attribute access
-- ============================================================

/-- Modules whose code is running (names), before `importlib` takes over. -/
initialize importing : Cell (List String) ← mkCell []
/-- Is the module with this namespace still being loaded? -/
def isInitializing (d : U) : BaseIO Bool := do
  let d ← rdDict d
  match d.getStr? "__spec__" with
  | some (.obj _ x _) => return (((← rdDict x).getStr? "_initializing") matches some (.bool true))
  | _ => match d.getStr? "__name__" with
    | some (.str n) | some (.wide n) => return (← importing.get).contains n
    | _ => return false

/-- What CPython says of a name that the module with the namespace `r` does not have. -/
def notInModule (r : U) (name : String) : BaseIO String := do
  let d ← rdDict r
  match d.getStr? "__name__" with
  | some (.str n) | some (.wide n) =>
    let below ← match d.getStr? "__spec__" with
      | some (.obj _ x _) => match (← rdDict x).getStr? "_uninitialized_submodules" with
        | some (.list l) => pure ((← rdList l).any fun | .str s | .wide s => s == name | _ => false)
        | _ => pure false
      | _ => pure false
    if ← isInitializing r then return s!"partially initialized module '{n}' has no attribute '{name}' (most likely due to a circular import)"
    else if below then return s!"cannot access submodule '{name}' of module '{n}' (most likely due to a circular import)"
    else return s!"module '{n}' has no attribute '{name}'"
  | _ => return s!"module has no attribute '{name}'"

/-- The error for an attribute that is not found; `plain`: that of the lookup of `object`, which knows no classes and no modules. -/
def noAttr {α : Type} (v : Value) (name : String) (plain : Bool := false) : M α := do
  let m ← match if plain then .none else v with
    | .cls r => pure s!"type object '{← tpName v}' has no attribute '{name}'"
    | .module r => notInModule r name
    | _ => pure s!"'{← typeName v}' object has no attribute '{name}'"
  throw (← mkExcF (excT "AttributeError") #[mkText m] (Dict.ofStrs [("name", mkText name), ("obj", v)]))

/-- Are `property`, `staticmethod`… behaving as built in for this class? -/
def exactly (c t : Value) : Bool := isCls c t

/-- What the `__get__` of `staticmethod` and `classmethod` gives for the class `c`, in the usual cases; `unbound` for all others. -/
def wrapped (attr c : Value) : BaseIO Value := do
  match attr with
  | .obj ac _ (.staticm r) => if exactly ac staticT then (r.ref Value).get else return .unbound
  | .obj ac _ (.classm r) =>
    if !exactly ac classmT then return .unbound
    match ← (r.ref Value).get with
    | .obj .. | .unbound | .bi _ 1 _ | .bi _ 2 _ | .bi _ 3 _ => return .unbound
    | f => return methodOf c f
  | _ => return .unbound

/-- Bind a class attribute found through instance `v` of class `c`. -/
def bind (attr v c : Value) : M Value := do
  match attr with
  | .func _ | .bi _ 1 _ | .bi _ 2 _ => return .meth v attr
  | .bi _ 3 _ => return .meth c attr
  | .desc _ r => (← (r.ref DescData).get).get v
  | .super c .none _ => if v matches .none then return attr else call superT #[c, v]
  | .obj ac _ p =>
    if exactly ac propT then
      if let .prop r := p then
        -- in C, `None` stands for no object: `None.x` gives the property itself
        if v matches .none then return attr
        let pd ← (r.ref PropData).get
        if !(pd.get matches .none) then return ← call pd.get #[v]
    match ← wrapped attr c with
    | .unbound => match ← lookupMro ac "__get__" with
      | some g =>
        let r ← call g #[attr, v, c]
        held attr
        return r
      | none => return attr
    | x => return x
  | _ => return attr

/-- Call the special method `f`, found in the class `c` of `self`. -/
def callFound (f self c : Value) (args : Array Value) : M Value := do
  match f with
  | .func _ | .bi _ 1 _ | .bi _ 2 _ => call f (#[self] ++ args)
  | f => call (← bind f self c) args

/-- Data descriptors take precedence over instance attributes. -/
def isDataDescr (attr : Value) : BaseIO Bool := do
  match attr with
  | .desc .. => return true
  | .obj c _ _ => return exactly c propT || (← lookupMro c "__set__").isSome || (← lookupMro c "__delete__").isSome
  | _ => return false

/-- What the `Dict` of built-in names in a frame or a function stands for, if it is no dict of names (`standFor` in Eval.lean): those names as the program gave
them, and the globals, an object that it keeps alive, or `unbound` for a plain dict. -/
def standsFor (d : U) : BaseIO (Option (Value × Value)) := do
  let some w := (← rdDict d).fwd | return none
  if w.addr == Dict.ofClass.addr then return none
  match (← rdDict w).slots with
  | #[.dummy, .bool true, b, g] => return some (b, g)
  | _ => return none
/-- The globals and the built-in names of a frame or a function as the program gave them. -/
def globalsOf (globals builtins : U) : BaseIO Value := do
  match ← standsFor builtins with
  | none | some (_, .unbound) => return .dict globals
  | some (_, g) => return g
def builtinsOf (builtins : U) : BaseIO Value := return match ← standsFor builtins with | some (b, _) => b | none => .dict builtins

/-- Where a function keeps its attributes: the dict of `FuncData.attrs`, unless that one only refers to an instance of a subclass of `dict`. -/
def funcDict (r : U) : BaseIO U := do
  let d := (← rdFunc r).attrs
  let x ← rdDict d
  return if x.slots[0]? matches some Value.dummy then x.fwd.getD d else d
-- An instance and its `__dict__` are one cell, until a program asks for the `__dict__` of an instance that has weak references: these must end with
-- the instance, also when the dict goes on. The attributes then get a cell of their own (`instDict`), to which `fwd` leads, and come back as soon as
-- nothing else holds it: with `fwd`, no attribute is found the quick way. The cell of the instance is
-- then marked, by one item (`live`) that is not there: no program holds it. Without the mark it may be a dict that the instance had before
-- `o.__dict__ = d`, and that a program still has.
/-- Is this cell marked, and is its `fwd` a cell that nothing else holds, C and the watchers of dicts included? -/
@[extern c inline "({ lean_object* d_ = ((lean_ref_object*)#1)->m_value; lean_object* f_ = lean_is_scalar(d_) ? lean_box(0) : lean_ctor_get(d_, 4); uint8_t r_ = 0; \
  if (!lean_is_scalar(f_) && lean_is_exclusive(d_) && lean_is_exclusive(f_) && lean_ctor_get(d_, 2) == lean_box(1) && !lean_array_size(lean_ctor_get(d_, 0))) { lean_object* c_ = lean_ctor_get(f_, 0); r_ = lean_is_exclusive(c_) && !(c_->m_other & 129); } r_; })"]
private opaque aloneFwdPrimW (d : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Bool // Lists (fun _ => False) w o.state } := ⟨⟨false, w⟩, .refl _ w⟩
@[inline] private def aloneFwdPrim (d : @& U) : BaseIO Bool := fun w => (aloneFwdPrimW d w).1
@[noinline] private def takeBack (d : @& U) : BaseIO Unit := do
  let some f := (← rdDict d).fwd | return
  let x ← rdDict f
  modDict d fun old => { x with slots := old.slots, guard := old.guard, fwd := none }
/-- The dict of attributes of an object, if it has one. -/
def dictOf? (v : Value) : BaseIO (Option U) := do
  match v with
  | .obj (.cls r) d _ =>
    if !(← rdCls r).hasDict then return none
    if ← aloneFwdPrim d then takeBack d
    return some ((← rdDict d).fwd.getD d)
  | .func r => return some (← funcDict r)
  | .module d => return some d
  | .obj _ d _ => return some d
  | _ => return none

def clsAttr (r : U) (name : Nm) : M (Option Value) := do
  let self := Value.cls r
  let mt ← typeOfM self
  let ma ← lookupMro mt name
  if let some m := ma then
    if ← isDataDescr m then
      let hidden ← match m with | .obj ac _ _ => pure (exactly ac propT || (← lookupMro ac "__get__").isSome) | _ => pure true
      if hidden then return some (← bind m self mt)
  if let some a ← lookupMro self name then
    match a with
    | .bi _ 3 _ => return some (.meth self a)
    | .obj ac _ _ => match ← wrapped a self with
      | .unbound => match ← lookupMro ac "__get__" with
        | some g => return some (← call g #[a, .none, self])
        | none => return some a
      | x => return some x
    | _ => return some a
  if let some m := ma then return some (← bind m self mt)
  return none

/-- Default lookup on any object, without `__getattr__`. -/
def objAttr (v : @& Value) (name : Nm) : M (Option Value) := do
  match v with
  | .cls r => clsAttr r name
  | _ =>
    let c := typeOf v
    let ca ← lookupMro c name
    if let some a := ca then
      if ← isDataDescr a then
        -- a descriptor that can only be written does not hide the attribute
        let hidden ← match a with | .obj ac _ _ => pure (exactly ac propT || (← lookupMro ac "__get__").isSome) | _ => pure true
        if hidden then return some (← bind a v c)
    if let some d ← dictOf? v then
      match ← askStr d name with
      | .unbound => pure ()
      | x => return some x
    match ca with
    | some a => return some (← bind a v c)
    | none => return none

/-- Has this class its dict elsewhere in CPython, where the lookup of `object` does not see it? So it is for the built-in classes that are static. -/
def dictAside (r : U) : M Bool := do match ← clsAttr r "__flags__" with | some (.int f) => return f.toNat &&& 2 != 0 | _ => return false

/-- The lookup of `object`: a class is then an object like others, with a dict that gives what it holds as it is. -/
def plainAttr (v : @& Value) (name : Nm) : M (Option Value) := do
  let .cls r := v | objAttr v name
  let mt ← typeOfM v
  let ma ← lookupMro mt name
  let bound (m : Value) : M (Option Value) := return some (← bind m v mt)
  if let some m := ma then if ← isDataDescr m then return ← bound m
  if !(← dictAside r) then
    match ← askStr (← rdCls r).ns name with
    | .unbound => pure ()
    | x => return some x
  match ma with | some m => bound m | none => return none

/-- An `AttributeError` raised by the program learns what was looked up. -/
def tellAttr (v : Value) (name : String) (e : Value) : M Unit := do
  if ← isExc e "AttributeError" then
    if (← excField e "name") matches .none then if (← excField e "obj") matches .none then
      setExcField e "name" (mkText name)
      setExcField e "obj" v

/-- An attribute of the function written in C that a method has. -/
@[noinline] def ofNative (f : @& Value) (name : Nm) : M (Option Value) := objAttr (boundFn f) name

/-- The class by which `super(c, self)` looks where it need not be asked for (`supercheck`): a class that is below `c` itself, else the class of the object; `unbound` where `__class__` has to be asked, and for an object that is no plain instance (`super(int, 3)`): `super.__init__` looks further. -/
@[noinline] def superFits (c : @& U) (self : @& Value) : BaseIO Value := do
  match self with
  | .obj k@(.cls r) _ _ => if ← inMro r c then return k else return .unbound
  | .cls r => if ← inMro r c then return self else match (← rdCls r).mcls with | k@(.cls m) => if ← inMro m c then return k else return .unbound | _ => return .unbound
  | _ => return .unbound

/-- The attribute of `super(c, self)`, where it looks by the class `type`: what follows `c` in its order. -/
def superAttr (c self type : Value) (name : Nm) : M (Option Value) := do
  let .cls r := type | return none
  let .cls cr := c | return none
  match ← (do match ← mroStrAfter r cr name.h name.s with | .dummy => mroAsk r cr.raw name | a => return a : M Value) with
  | .unbound => return none
  | a =>
    -- a class that is looked at by itself is no instance: inside a metaclass, it is one of its metaclass
    if !isCls self type then return some (← bind a self type)
    match a with
    | .bi _ 3 _ => return some (.meth self a)
    | .obj ac _ _ => match ← wrapped a self with
      | .unbound => match ← lookupMro ac "__get__" with
        | some g => return some (← call g #[a, .none, self])
        | none => return some a
      | x => return some x
    | a => return some a

def getattr? (v : @& Value) (name : Nm) : M (Option Value) := do
  match v with
  | .super c s k =>
    if !(s matches .none) then
      if name == "__class__" then return some (typeOf v)
      if let some x ← superAttr c s k name then return some x
    objAttr v name
  | .module r =>
    let mut d ← rdDict r
    if let some x ← d.ask name then
      if x matches .none then
        -- filled in when `importlib` takes over
        if (name == "__spec__" || name == "__loader__") && (← warmMod.get) matches .none then
          if !((d.getStr? "__name__") matches some (.str "__main__")) then
            (← warmHook.get)
            d ← rdDict r
            return ← d.ask name
        return some .none
      if name != "__dict__" && name != "__class__" then return some x
    else if r.addr == sysD.addr && (name == "meta_path" || name == "path_hooks" || name == "path_importer_cache") && (← warmMod.get) matches .none then
      (← warmHook.get)
      d ← rdDict r
      if let some x ← d.ask name then return some x
    if let some x ← objAttr v name then return some x
    if let some g ← d.ask "__getattr__" then return some (← call g #[mkText name])
    return none
  | .meth _ f _ =>
    if let some x ← objAttr v name then return some x
    match f with
    | .func _ => objAttr f name
    | .bi .. => ofNative f name
    | f => getattr? f name
  | _ =>
    let c ← typeOfM v
    let .cls cr := c | return none
    let cd ← rdCls cr
    if cd.builtin && !cd.hasGetattribute then objAttr v name else
    -- chosen before anything runs, which may give the class another one (`slot_tp_getattr_hook`)
    let last ← if cd.hasGetattr then lookupMro c "__getattr__" else pure none
    if !cd.hasGetattribute then if last.isNone then
      return ← (objAttr v name).cases (err := fun e => do tellAttr v name e; throw e) pure
    let getter : M (Option Value) := do
      if cd.hasGetattribute then
        if let some g ← lookupMro c "__getattribute__" then return some (← call (← bind g v c) #[mkText name])
      objAttr v name
    let fallback (g : Value) : M (Option Value) := do
      try return some (← call (← bind g v c) #[mkText name])
      catch e => tellAttr v name e; throw e
    let r ← try getter
      catch e =>
        if (← isExc e "AttributeError") then
          match last with
          | some g => return ← fallback g
          | none => tellAttr v name e; throw e
        else throw e
    match r with
    | some x => return some x
    | none => match last with
      | some g => fallback g
      | none => return none
partial_fixpoint

def getattr (v : @& Value) (name : Nm) : M Value := do
  match ← getattr? v name with
  | some x => return x
  | none => if v matches .meth .. then ofFn v name else noAttr v name
where
  @[noinline] ofFn (v : @& Value) (name : String) : M Value := noAttr (asked v) name
  /-- A method asks its function, whose error it is. -/
  @[noinline] asked (v : Value) : Value := go 100 v
  go : Nat → Value → Value
    | n + 1, v@(.meth _ f _) => if isCls (typeOf v) methT then go n (boundFn f) else v
    | _, v => v

/-- The error made for a function of an attribute, in C, that gave neither a value nor an exception: where CPython asks if there is an attribute
(`getattr` with a default, `hasattr`), it takes that for a no (protobuf's `_concrete_class`). -/
initialize nothingGot : Cell Value ← mkCell .none

/-- Attribute or `none`, also swallowing AttributeError raised on the way. -/
def tryAttr (v : @& Value) (name : Nm) : M (Option Value) := do
  try getattr? v name
  catch e => if ← isExc e "AttributeError" then return none else if (← e.is (← nothingGot.get)) then nothingGot.set .none; return none else throw e

def ClassData.qualname (c : ClassData) : String := if c.qual.isEmpty then c.name else c.qual
/-- The full name of a class, as `type.__repr__` shows it: `tp_name` where the module is no text or `builtins`. A static type of C (`native` and `builtin`) is
known by that name alone, whatever its dict holds. -/
def qualName (c : Value) : BaseIO String := do
  let .cls r := c | return "?"
  let cd ← rdCls r
  let m := match (← rdDict cd.ns).getStr? "__module__" with
    | some (.str m) | some (.wide m) => if cd.native && cd.builtin then cd.module else m
    | _ => if cd.native || cd.builtin then cd.module else "builtins"
  return if m == "builtins" then cd.name else m ++ "." ++ cd.qualname

/-- Look up a special method on the type; result still needs `self` as first argument. -/
def special (v : @& Value) (name : Nm) : M (Option Value) := do
  let c ← typeOfM v
  match ← lookupMro c name with
  | some .none =>
    if name.s matches "__iter__" | "__contains__" | "__hash__" | "__reversed__" then return none
    return some (← fnV name fun _ _ => typeError "'NoneType' object is not callable")
  | some o@(.obj ..) | some o@(.desc ..) | some o@(.bi _ 3 _) => do
    let b ← bind o v c
    return some (← fnV name fun a kw => callKw b (a.extract 1 a.size) kw)
  | some f@(.func _) | some f@(.bi _ 1 _) | some f@(.bi _ 2 _) => return some f
  | some f => return some (← fnV name fun a kw => callKw f (a.extract 1 a.size) kw)
  | none => return none

/-- `special`, for the slots that take a failing descriptor for a missing method. -/
def specialQ (v : @& Value) (name : Nm) : M (Option Value) := do
  try special v name catch _ => return none

/-- Is a special method explicitly disabled with `None`? -/
def isNoneSlot (v : @& Value) (name : Nm) : BaseIO Bool := do
  return (← lookupMro (← typeOfM v) name) matches some .none

/-- Call `v.name(args)`, avoiding the bound-method object when possible. -/
def callMeth (v : Value) (name : Nm) (args : Array Value) (kw : Kw := #[]) : M Value := do
  match v with
  | .obj c d _ =>
    let .cls cr := c | typeError "bad object"
    let cd ← rdCls cr
    if !cd.hasGetattribute then
      if let some a ← lookupMro c name then
        match a with
        | .func _ | .bi _ 1 _ | .bi _ 2 _ =>
          let x ← rdDict d
          if !cd.hasDict || x.fwd.isNone && (x.live == 0 || x.findStrU name.h name.s == Dict.nowhere) then
            return ← callKw a (#[v] ++ args) kw
        | _ => pure ()
    callKw (← getattr v name) args kw
  | .cls _ | .module _ | .func _ | .super .. =>
    callKw (← getattr v name) args kw
  | _ => match ← lookupMro (typeOf v) name with
    | some (.bi _ 1 r) => (← rdFn r).fn (#[v] ++ args) kw
    | _ => callKw (← getattr v name) args kw

def objSetattr (v : @& Value) (name : Nm) (x : Value) : M Unit := do
  let c ← typeOfM v
  let ca ← lookupMro c name
  match ca with
  | some a@(.desc ..) => setD a c x
  | some a@(.obj ac _ p) =>
    if exactly ac propT then
      if let .prop r := p then
        let pd ← (r.ref PropData).get
        if !(pd.set matches .none) then discard <| call pd.set #[v, x]; return
    match ← lookupMro ac "__set__" with
    | some s => discard <| callFound s a ac #[v, x]; held a; held x
    | none => if (← lookupMro ac "__delete__").isSome then attrError "__set__" else plain c ca
  | _ => plain c ca
where
  setD (a _ x : Value) : M Unit := do
    let .desc m r := a | return
    let dd ← (r.ref DescData).get
    match dd.set with
    | some s => s v x
    | none => if m then attrError "readonly attribute" else attrError s!"attribute '{name}' of '{← tpName dd.owner}' objects is not writable"
  plain (c : Value) (ca : Option Value) : M Unit := do
    match ← dictOf? v with
    | some d => if let .cls r := c then putAttr r d name x else putStr d name x
    | none =>
      let cn ← tpName c
      let m := if ca.isSome then s!"'{cn}' object attribute '{name}' is read-only" else s!"'{cn}' object has no attribute '{name}'"
      attrError m

/-- What deleting an attribute that is not there raises: unlike reading it, without `name` nor `obj`. -/
@[noinline] def notThere {α : Type} (v : Value) (name : String) : M α := do
  let who ← match v with
    | .cls _ => pure s!"type object '{← tpName v}'"
    | _ => pure s!"'{← typeName v}' object"
  attrError s!"{who} has no attribute '{name}'"

def objDelattr (v : @& Value) (name : Nm) : M Unit := do
  let c ← typeOfM v
  match ← lookupMro c name with
  | some (.desc m r) =>
    let dd ← (r.ref DescData).get
    match dd.set with
    | some s => s v .unbound
    | none => if m then attrError "readonly attribute" else attrError s!"attribute '{name}' of '{← tpName dd.owner}' objects is not writable"
  | some a@(.obj ac _ _) => match ← lookupMro ac "__delete__" with
    | some s => discard <| callFound s a ac #[v]; held a
    | none => if (← lookupMro ac "__set__").isSome then attrError "__delete__" else plain
  | _ => plain
where
  plain : M Unit := do
    let some d ← dictOf? v | do
      if (← lookupMro (← typeOfM v) name).isNone then notThere v name
      attrError s!"'{← clsName (← typeOfM v)}' object attribute '{name}' is read-only"
    if !(← dropStr d name) then notThere v name

/-- The list of subclasses without those that ended. It is gone through when its size is a power of two, not for every class that is made. -/
def tidySubs (l : Array (USize × USize)) : BaseIO (Array (USize × USize)) := do
  if l.size &&& (l.size - 1) != 0 && l.size > 64 then return l
  let tab ← weakTab.get
  return l.filter fun (_, k) => k == 0 || tab.contains k
/-- The direct subclasses that still exist, or those of the interpreter that runs. A class is known to `weakTab` from its creation to its death. -/
def subsOf (r : U) (mine := false) : BaseIO (Array U) := do
  let tab ← weakTab.get
  let l := (← rdCls r).subs
  let mut out := #[]
  let mut gone := 0
  for (a, k) in l do
    -- 0: a class that stays for ever
    if k == 0 then out := out.push (← revive a)
    else if !tab.contains k then gone := gone + 1
    -- the built-in classes have subclasses of all interpreters
    else if ← if mine then not <$> madeHere k else pure false then continue
    else if ← hasEnded k then gone := gone + 1
    else out := out.push (← revive a)
  -- many ended since the last one was made
  if l.size > 64 && gone * 2 > l.size then modCls r fun c => { c with subs := c.subs.filter fun (_, k) => k == 0 || tab.contains k }
  return out

/-- Told of every class that changes, while C code watches some. -/
initialize classTouched : Cell (Option (U → BaseIO Unit)) ← mkCell none
/-- Told of the special methods that change in a class, once C code may have a type for it. -/
initialize classChanged : Cell (Option (Value → String → BaseIO Unit)) ← mkCell none
/-- Makes the instances of the classes with C code in their bases, given the class and its payload. -/
initialize nativeNew : Cell (Value → Value → M (Option Value)) ← mkCell fun _ _ => pure none
/-- Text and signature of a definition in C, whose text may change: name, address of the pointer to the text. -/
initialize cdefDoc : Cell (String → USize → BaseIO (Value × Value)) ← mkCell fun _ _ => pure (.none, .none)
/-- What the type in C memory of a class says of `__flags__`, `__basicsize__`…, for classes with C code in their bases. -/
initialize nativeAttr : Cell (String → Value → M (Option Value)) ← mkCell fun _ _ => pure none

/-- A slot of an instance that is a block of C, where C code may read and write it: the class that adds the slot and its place among those that this class adds,
the instance, and a value to store (`unbound`: none any more) or nothing, to read it. None: it is not such a block. -/
initialize nativeSlot : Cell (Value → Nat → Value → Option Value → M (Option Value)) ← mkCell fun _ _ _ _ => pure none
/-- `tp_setattro` of an instance that is a block of C, when it is a function of C: name, and value (`unbound`: delete). C code may have given it to the type
once it was made, and then no `__setattr__` of the class shows it. -/
initialize nativeSet : Cell (Value → Nm → Value → M Bool) ← mkCell fun _ _ _ => pure false
/-- Call of an object of C, by its `vectorcall` or by the `tp_call` of its type; `none` when a method in Python answers. -/
initialize nativeCall : Cell (Value → Array Value → Kw → M (Option Value)) ← mkCell fun _ _ _ => pure none
/-- Item of a sequence of C by its position (`sq_item`), which iteration uses, whatever `__getitem__` does. -/
initialize nativeItem : Cell (Value → Nat → M (Option Value)) ← mkCell fun _ _ => pure none
/-- What the slot `sq_contains` of an object of C answers for an item; `none` if its class has none, or the function of Python there. -/
initialize nativeHas : Cell (Value → Value → M (Option Bool)) ← mkCell fun _ _ => pure none
/-- Is an object of C true, by the slots of its type? `none` when a method in Python answers. -/
initialize nativeTruth : Cell (Value → M (Option Bool)) ← mkCell fun _ => pure none
/-- What the slots `tp_iter` and `tp_iternext` of an object of C give; `none` if its class has the functions of Python there. The next item is
`unbound` at the end; with `true`, a `StopIteration` that C set is raised, for its value. -/
initialize nativeIter : Cell (Value → M (Option Value)) ← mkCell fun _ => pure none
initialize nativeNext : Cell (Value → Bool → M (Option Value)) ← mkCell fun _ _ => pure none

/-- Bring the cached flags of a class and its subclasses up to date after a change to `name`. -/
partial def refreshCls (r : U) (name : String) (isSet : Bool) : BaseIO Unit := do
  if let some f ← classTouched.get then f r
  if name.startsWith "__" then if let some f ← classChanged.get then f (.cls r) name
  if isSet then
    let f : Option (ClassData → ClassData) := match name with
      | "__setattr__" | "__delattr__" => some ({ · with hasSetattr := true })
      | "__getattribute__" => some ({ · with hasGetattribute := true })
      | "__getattr__" => some ({ · with hasGetattr := true })
      | "__del__" => some ({ · with hasDel := true })
      | "__eq__" => some ({ · with ownEq := true })
      | _ => none
    if let some f := f then go f r
where
  go (f : ClassData → ClassData) (r : U) : BaseIO Unit := do
    modCls r f
    for u in ← subsOf r do go f u

/-- `hadNew`, for a class and those made from it. -/
partial def keepNew (r : U) : BaseIO Unit := do
  modCls r ({ · with hadNew := true })
  for u in ← subsOf r do keepNew u

/-- `tp_name`, which a type made by C code gives with its module. -/
def ClassData.fullName (d : ClassData) : String := if d.native && d.module != "builtins" then d.module ++ "." ++ d.name else d.name
def immutable {α : Type} (cd : ClassData) (name : String) : M α := do
  let d ← rdDict cd.ns
  let q := if cd.native then "" else match d.getStr? "__module__" with | some (.str m) | some (.wide m) => if m == "builtins" then "" else m ++ "." | _ => if cd.module == "builtins" then "" else cd.module ++ "."
  typeError s!"cannot set '{name}' attribute of immutable type '{q}{if q.isEmpty then cd.fullName else cd.name}'"

/-- Attributes that programs changed in classes that modules written in C make for each interpreter, and which are here the same for all: the class,
the name, and what the other interpreters see in that place. One list for each interpreter. -/
initialize patched : Cell (Array (U × Nm × Value)) ← mkCell #[]
/-- Dicts of built-in classes that the program got (`handOut`), with their contents for the other interpreters. One list for each interpreter. -/
initialize handedOut : Cell (Array (U × Dict)) ← mkCell #[]
/-- May `list.append` have been replaced? Else `x.append(y)` does not look for it. -/
initialize listOpen : Cell Bool ← mkCell false
/-- The dict of a class goes to the program itself, not a view of it (`id()` of the view and `ctypes`, `gc.get_referents`): it may change even a
built-in class, whose attributes are looked for in this dict each time. -/
def handOut (ns : U) : BaseIO Unit := do
  if !(← builtinNs.get).contains ns.addr || (← handedOut.get).any (·.1.addr == ns.addr) then return
  if let .cls l := listT then if (← rdCls l).ns.addr == ns.addr then listOpen.set true
  handedOut.modify (·.push (ns, ← rdDict ns))
/-- Exchange what is in the classes and what `patched` and `handedOut` hold: before another interpreter takes its turn, and after. No code runs here,
not even that of those who watch classes. -/
def swapPatched : BaseIO Unit := do
  if !(← handedOut.get).isEmpty then
    handedOut.set (← (← handedOut.modifyGet fun a => (a, #[])).mapM fun (ns, others) => do
      let now ← rdDict ns
      modDict ns fun _ => others
      return (ns, now))
    -- other names may come first along an MRO
    clsGrew
  if (← patched.get).isEmpty then return
  patched.set (← (← patched.modifyGet fun a => (a, #[])).mapM fun (r, name, x) => do
    let ns := (← rdCls r).ns
    let now := ((← rdDict ns).getStr? name).getD .unbound
    modDict ns fun d => if x matches .unbound then d.eraseStr name else d.setStr name x
    return (r, name, now))
/-- `type.__setattr__`; `unbound` deletes. -/
def clsSetattr (r : U) (name : Nm) (x : Value) : M Unit := do
  let v := Value.cls r
  let cd ← rdCls r
  if cd.builtin && !cd.openT then immutable cd name
  let mt ← typeOfM v
  match ← lookupMro mt name with
  | some a@(.desc _ dr) =>
    match (← (dr.ref DescData).get).set with
    | some s => s v x
    | none => attrError s!"attribute '{name}' of 'type' objects is not writable"
    let _ := a
    return
  | some a@(.obj ac _ _) =>
    match ← lookupMro ac (if x matches .unbound then "__delete__" else "__set__") with
    | some s => discard <| callFound s a ac (if x matches .unbound then #[v] else #[v, x]); held a; held x; return
    | none =>
      -- a class with one of the two has the slot for both
      let (one, other) := if x matches .unbound then ("__delete__", "__set__") else ("__set__", "__delete__")
      if (← lookupMro ac other).isSome then attrError one
  | _ => pure ()
  let was := match ← askStr cd.ns name with | .unbound => none | v => some v
  if cd.builtin && !cd.native then
    if !(← patched.get).any fun (c, n, _) => c.addr == r.addr && n.s == name.s then patched.modify (·.push (r, name, was.getD .unbound))
  if name.s == "__new__" && !cd.builtin && (x matches .unbound | .bi ..) && !((was.getD .unbound) matches .unbound | .bi ..) then keepNew r
  if x matches .unbound then
    if was.isNone then notThere v name
    discard <| dropStr cd.ns name
  else putStr cd.ns name x
  refreshCls r name !(x matches .unbound)

/-- Default attribute assignment, or deletion when `x` is `unbound`. -/
def genericSet (v : @& Value) (name : Nm) (x : Value) : M Unit := do
  match v with
  | .cls r => clsSetattr r name x
  | _ => if x matches .unbound then objDelattr v name else objSetattr v name x

def setattr (v : @& Value) (name : Nm) (x : Value) : M Unit := do
  let c ← typeOfM v
  if let .cls cr := c then
    if (← rdCls cr).hasSetattr then
      if v matches .obj _ _ (.owned ..) then if ← (← nativeSet.get) v name x then return
      let m := if x matches .unbound then "__delattr__" else "__setattr__"
      let s ← lookupMro c m
      let stock ← match s with
        | none => pure true
        | some (.bi _ _ r) => do let o := (← rdFn r).owner; pure ((isCls o objectT) || (isCls o typeT))
        | _ => pure false
      if !stock then if let some s := s then
        discard <| call (← bind s v c) (if x matches .unbound then #[mkText name] else #[mkText name, x])
        held x
        return
  genericSet v name x
@[inline] def delattr (v : @& Value) (name : Nm) : M Unit := setattr v name .unbound

/-- The same for what a dict holds. -/
def dictPerInterp (u : U) : BaseIO Unit :=
  interpParts.modify (·.push { keep := do let d ← rdDict u; return modDict u fun _ => d, renew := modDict u fun _ => Dict.empty })

-- ============================================================
-- Weak references and finalization
-- ============================================================

initialize nextKey : Cell USize ← mkCell 2
/-- A new key, even, with the running interpreter in it. -/
def newKey : BaseIO USize := do
  let k ← nextKey.modifyGet fun k => (k, k + 2)
  return k ||| (← place.get)

-- writes: a guard leads to no cell
@[extern c inline "({ lean_object* g_ = #2; ((lean_ctor_object*)#1)->m_objs[2] = g_; lean_box(0); })"]
private opaque guardMethodPrim (m : @& Value) (g : Option Guard) : BaseIO Unit
/-- Fill the empty third field of a bound method, in place: only `guardKey` reads this field, so nobody can have an earlier state of it,
and a guard leads to no cell, so nothing changes for the collector. -/
@[noinline] private def guardMethod (m : @& Value) (g : Guard) : BaseIO Unit := guardMethodPrim m (some g)

/-- Does anything but the object `v` hold the dict that it began with? What calls `__del__` holds it too, for the object. Ask before taking `v`
apart, which counts as one more. -/
@[noinline] def dictShared (v : @& Value) : BaseIO Bool := do
  let .obj _ d p := v | return true
  let c := (← elemRefs #[d] 0).toUInt32.toInt32.toInt
  return c ≤ 0 || c > (if p matches .owned .. then 3 else 2)
/-- Key of a memory view, whose state is defined later. -/
initialize viewKeyHook : Cell (Value → BaseIO Guard → M USize) ← mkCell fun _ _ => pure 0


/-- Guard of an object, created on first use; `any` is for objects that Python code cannot refer to weakly. -/
def guardKey (v : Value) (any := false) : M USize := do
  let shared ← dictShared v
  let fresh : BaseIO Guard := do mkGuard (← newKey)
  let use (old : Option Guard) (put : Guard → BaseIO Unit) : BaseIO USize := do
    match old with
    | some g => g.key
    | none => let g ← fresh; put g; g.key
  match v with
  | .obj (.cls c) d _ =>
    if any || (← rdCls c).hasWeak then
      let x ← rdDict d
      if let some g := x.guard then return ← g.key
      -- odd if a program may have its dict already. Later ones are apart (`instDict`), and counting would not tell: a weak reference that is asked
      -- gives a value of its own for the same object
      let k ← newKey
      let k := if shared then k ||| 1 else k
      let g ← mkGuard k
      modDict d ({ · with guard := some g })
      return k
    else bad
  | .module d => use (← rdDict d).guard fun g => modDict d ({ · with guard := some g })
  | .cls r => use (← rdCls r).guard fun g => modCls r ({ · with guard := some g })
  | .func r => use (← rdFunc r).guard fun g => (r.ref FuncData).modify ({ · with guard := some g })
  | .set r | .fset r => use (← rdSet r).guard fun g => (r.ref PSet).modify ({ · with guard := some g })
  | .gen _ r => use (← (r.ref GenState).get).guard fun g => (r.ref GenState).modify ({ · with guard := some g })
  | .mview _ => return ← (← viewKeyHook.get) v fresh
  | .bi _ k r => if k != 0 && !any then bad else use (← rdFn r).guard fun g => (r.ref NFn).modify ({ · with guard := some g })
  | .meth _ (.bi _ 2 _) _ => bad
  | .meth _ _ old => use old fun g => guardMethod v g
  | _ => bad
where bad {α : Type} : M α := do typeError s!"cannot create weak reference to '{← typeName v}' object"

/-- Address of an object of C, whose attributes are kept from then on; 0 for the others. The way back. -/
initialize weakNative : Cell (Value → BaseIO USize) ← mkCell fun _ => return 0
initialize weakTarget : Cell (USize → BaseIO (Option Value)) ← mkCell fun _ => return none

/-- Describe `v` without keeping it alive. -/
def weakOf (v : Value) (any := false) : M WeakData := do
  let key ← guardKey v any
  let mk (k : Nat) (u : U) : WeakData := { kind := k, addr := u.raw, alive := true, key }
  if let .obj c d (.owned ..) := v then
    let n ← (← weakNative.get) v
    if n != 0 then return { mk 0 d with cls := c, native := n }
  match v with
  | .obj c d (.owned g (.opq p)) => return { mk 0 d with cls := c, own := g.addr, state := p.raw }
  -- a weak reference is not held either: it counts as gone when the table alone has it
  | .obj c d (.owned g (.weak p)) =>
    (p.ref WeakData).modify ({ · with watched := true })
    return { mk 8 d with cls := c, own := g.addr, state := p.raw }
  | .obj c d (.weak p) =>
    (p.ref WeakData).modify ({ · with watched := true })
    return { mk 8 d with cls := c, state := p.raw }
  | .obj c d (.owned g p) => return { mk 0 d with cls := c, prim := p, own := g.addr }
  | .obj c d (.opq p) =>
    -- without `__dict__`, the attributes and the state go together
    if let .cls r := c then if !(← rdCls r).hasDict then return { mk 0 d with cls := c, state := p.raw }
    return { mk 0 d with cls := c, prim := .opq p }
  | .obj c d p => return { mk 0 d with cls := c, prim := p }
  | .module r => return mk 1 r
  | .cls r => return mk 2 r
  | .func r => return mk 3 r
  | .set r => return mk 4 r
  | .mview r => return mk 6 r
  | .fset r => return mk 5 r
  | .gen k r => return mk (10 + k) r
  | .bi n k r => return { mk (20 + k) r with cls := mkText n }
  | .meth .. => return { kind := 7, addr := ← v.raw, alive := true, key }
  | _ => return { alive := false, key }

/-- The referenced object, or `none` if it is gone. -/
def weakGet (w : WeakData) : BaseIO (Option Value) := do
  if !w.alive then return none
  if ← hasEnded w.key then return none
  if w.native != 0 then return ← (← weakTarget.get) w.native
  -- being finalized
  let dead ← waitingObjs w.key
  if dead.size > 0 then
    for d in dead do
      let v ← (d.ref Value).get
      if let .obj _ a _ := (match v with | .tuple #[v] => v | v => v) then if a.raw == w.addr then return none
  let u ← revive w.addr
  match w.kind with
  | 0 =>
    if w.own == 0 then
      let p ← if w.state != 0 then pure (Value.opq (← revive w.state)) else pure w.prim
      return some (.obj w.cls u p)
    if w.state != 0 then return some (.obj w.cls u (.owned (← reviveGuard w.own) (.opq (← revive w.state))))
    return some (.obj w.cls u (.owned (← reviveGuard w.own) w.prim))
  | 1 => return some (.module u)
  | 2 => return some (.cls u)
  | 3 => return some (.func u)
  | 4 => return some (.set u)
  | 5 => return some (.fset u)
  | 6 => return some (.mview u)
  | 7 => return some (← Gc.valueAt w.addr)
  | 8 =>
    let p := Value.weak (← revive w.state)
    if w.own == 0 then return some (.obj w.cls u p)
    return some (.obj w.cls u (.owned (← reviveGuard w.own) p))
  | k =>
    if k < 20 then return some (.gen (k - 10) u)
    return some (.bi (match w.cls with | .str n | .wide n => n | _ => "") (k - 20) u)

/-- The reference object itself, `d` being what `r` holds. -/
def weakSelf (d : WeakData) (r : U) : BaseIO Value := do
  if d.selfNative != 0 then if let some v ← (← weakTarget.get) d.selfNative then return v
  return .obj d.selfCls (← revive d.self) (.weak r)

/-- The callback of a reference object that still lives, or `none`. -/
def weakCallback (d : WeakData) : BaseIO Value := do
  if !d.called then return d.callback
  let x ← rdDict (← revive d.self)
  let f : Value := x.slots[0]?.getD .none
  return if f matches .unbound then .none else f
/-- It has had its callback, or will not have it. -/
def dropCallback (d : WeakData) : BaseIO Unit := do
  if d.called then modDict (← revive d.self) fun x => { x with slots := x.slots.set! 0 .unbound }

/-- `sys.set_asyncgen_hooks`: first iteration and finalizer. -/
initialize agenHooks : Cell (Value × Value) ← mkCell (.none, .none)
/-- Report an exception that cannot be propagated (`sys.unraisablehook`). -/
initialize unraisableHook : Cell (Value → String → Value → BaseIO Unit) ← mkCell fun _ _ _ => pure ()
/-- Issue a warning: category, message, stack level. -/
initialize warnHook : Cell (String → String → Nat → M Unit) ← mkCell fun _ _ _ => pure ()
/-- Issue a warning about a source line: category, message, file, line. -/
initialize warnAtHook : Cell (String → String → String → Nat → M Unit) ← mkCell fun _ _ _ _ => pure ()
def issue (cat msg : String) (level : Nat := 1) : M Unit := do (← warnHook.get) cat msg level
/-- `-b`: say when bytes are compared with text or a number, or made into text. -/
initialize bytesWarn : Cell Bool ← mkCell false
@[noinline] def warnBytes (msg : String) : M Unit := do if ← bytesWarn.get then issue "BytesWarning" msg
/-- Close a dropped generator, given the owner contents. -/
initialize closeHook : Cell (Value → M Unit) ← mkCell fun _ => pure ()

/-- Something wants to know what the running frame does, and is not running itself: a trace function, or tools (see `startTracing` in `Eval.lean`). -/
initialize tracing : Cell Bool ← mkCell false
/-- Calls of `PyThreadState_EnterTracing` that were not undone yet. -/
initialize untraced : Cell Nat ← mkCell 0
/-- C code put an allocator in the place of that of objects or of `PyMem_Malloc` (`PyMem_SetAllocator`); `attention` is set meanwhile. -/
initialize otherAlloc : Cell Bool ← mkCell false
/-- Asks it for the block of an object, and for one more if it has attributes, and gives them back: `MemoryError` if there is none. -/
initialize allocHook : Cell (Bool → M Unit) ← mkCell fun _ => pure ()
/-- `tracemalloc` is on, and what it does with the values that the evaluator gets; `attention` is set meanwhile. -/
initialize memOn : Cell Bool ← mkCell false
initialize memSeen : Cell (Value → BaseIO Unit) ← mkCell fun _ => pure ()
@[inline] def memSee (v : Value) : BaseIO Unit := do if ← memOn.get then (← memSeen.get) v
/-- What a trace function is being told, `""` outside of one. -/
initialize traceEvent : Cell String ← mkCell ""
/-- The frame a trace function is being told of. -/
initialize tracedFrame : Cell (Option Frame) ← mkCell none
/-- Line chosen by a trace function for the running frame. -/
initialize jumpTo : Cell (Option Nat) ← mkCell none
/-- Jump asked in the middle of a statement: the exception that leaves the statement, and the line to go to. -/
initialize midJump : Cell (Option (Value × Nat)) ← mkCell none

/-- Several threads are running. -/
initialize threaded : Cell Bool ← mkCell false

/-- The weak references of a key that someone still holds, in CPython's order: the shared
reference, the shared proxy, then the others, latest first. The interpreter's own references
(`basic` 3) are listed only when asked for. -/
def weakList (key : USize) (own := false) : BaseIO (Array U) := do
  let ws := (← weakTab.get)[key]?.getD #[]
  -- references that only this table still knows are gone
  let known ← (Array.range ws.size).mapM fun i => return decide ((← elemRefs ws i.toUSize) > 1)
  let mut out := #[]
  let mut first := #[]
  for r in ws, k in known do
    if k then
      match (← (r.ref WeakData).get).basic with
      | 0 => out := out.push r
      | 1 => first := #[r] ++ first
      | 3 => if own then first := first.push r
      | _ => first := first.push r
  return first ++ out.reverse

/-- Whether cycles are looked for without being asked. -/
initialize gcEnabled : Cell Bool ← mkCell true
/-- Collections made, objects freed by them, objects left to `gc.garbage`. -/
initialize gcStats : Cell (Nat × Nat × Nat) ← mkCell (0, 0, 0)
/-- Told of the start and of the stop of a collection, with its generation, what it freed and what it left (`gc.callbacks`). -/
initialize gcTell : Cell (Bool → Nat → Nat → Nat → BaseIO Unit) ← mkCell fun _ _ _ _ => pure ()
/-- Classes that C code gave a `tp_del`, the finalizer from before PEP 442: cycles with an instance of theirs are not freed, and `gc.garbage`
shows the instances. `legacyKeep` is given all the garbage: it puts them there, and tells how many objects this keeps. -/
initialize legacyClasses : Cell (Array USize) ← mkCell #[]
initialize legacyKeep : Cell (Array Value → BaseIO Nat) ← mkCell fun _ => return 0
def isLegacy (v : Value) : BaseIO Bool := do
  let old ← legacyClasses.get
  if old.isEmpty then return false
  match v with
  | .obj (.cls c) _ _ => return (← rdCls c).mro.any fun b => match b with | .cls b => old.contains b.raw | _ => false
  | _ => return false
/-- Calls the `tp_del` of an object that ends. -/
initialize legacyEnd : Cell (Value → BaseIO Unit) ← mkCell fun _ => pure ()
/-- Cells and arrays that lived through a collection of the youngest objects alone, as far as `gc.get_objects` can tell. -/
initialize middleAged : Cell (Std.HashSet USize) ← mkCell {}
/-- At the end of the program: says what is left in `gc.garbage`. -/
initialize gcEnd : Cell (M Unit) ← mkCell (pure ())
/-- Is somebody listening? -/
initialize gcHeard : Cell (BaseIO Bool) ← mkCell (return false)
/-- Objects created between two collections, when the program chose it; `gcNever` if it wants none. -/
initialize gcEvery : Cell (Option Nat) ← mkCell none
/-- Objects created between the last two collections. -/
initialize gcStep : Cell Nat ← mkCell 200000
def gcNever : Nat := 1 <<< 62
/-- How many objects are to be created before the next collection, when `made` were before this one, which freed `freed`. Counts alone decide, no
clock, so that a program is collected at the same points each time that it runs. Every collection is a full one: there are four objects created for
one gone through, up to twenty as long as few of them turn out to be garbage; or one, when the program asked for collections often. What was
gone through is rounded up to a power of two, for it changes a little with what was found in caches.
What was garbage itself does not count: a loop that makes cycles would put off the next collection further each time, without an end. After a time in which there was
next to none, 1,600,000 objects may come before the next one. This says nothing of the room that garbage takes, which may be several times that of a big heap: `bulky`
bounds it. -/
def pace (made freed : Nat) : BaseIO Nat := do
  let work ← Gc.work.modifyGet fun w => (w, 0)
  let w := if work ≤ 1 then 1 else 1 <<< (Nat.log2 (work - 1) + 1)
  if let some n := ← gcEvery.get then if n < gcNever then return max n (if n < 700 then w else 4 * w)
  let last ← gcStep.get
  let more := if 2 * made < last then last else if 8 * freed < made then 2 * last else 0
  return max 200000 (min 100000000 (max (4 * w) (min more (max 1600000 (20 * w)))))
/-- What the process had after the last collection, or when it started, in KB (0: not known), and how many times it was asked since. -/
initialize leastRoom : Cell (Nat × Nat) ← do mkCell (← Gc.memory false, 1)
/-- What a collection spends to see that a GB of what it knows has not changed, in microseconds of processor time, and the time of the process when the last one
ended. What is new costs about 20 times more for its size, but once, whenever it is looked at: only the first is lost when a collection comes early. -/
initialize lookCost : Cell (Nat × Nat) ← mkCell (0, 0)
/-- The limits of `Gc.limit` that were seen last. -/
initialize limits : Cell (Nat × Nat) ← mkCell (0, 0)
/-- What a search needs besides its lists: the graph of the objects of C and the table of the weak references. -/
def searchExtra : BaseIO USize := return (← match ← Gc.cWorld.get with | some w => w.size | none => pure 0) + Gc.weakSize * (← weakTab.get).size.toUSize
/-- When there was room for the desk as the limit was set: how many KB of addresses were left then, or after the last collection, besides the desk and what is kept aside. `bulky` looks
before a quarter of them is used up. 0 otherwise: nothing is known, and an early look would only take addresses that the program needs. -/
initialize leeway : Cell Nat ← mkCell 0
def leewayNow : BaseIO Unit := do
  let most ← Gc.limit true
  if most != 0 then leeway.set (max 1 (most - (← Gc.addresses)))
/-- Under a limit of addresses: up to how many KB the process may grow before the room is asked for again, 0 if there was no collection since the limit was set. An eighth of what the
limit still left at the end of the last collection, between 512 KB and 8 MB, above what the process had then: what that one freed is still counted, and is used again before
the process asks for more. -/
initialize lastAfter : Cell Nat ← mkCell 0
/-- A limit was set or taken away. The desk comes first, while there is room: asked for later, when the program has used up what the limit leaves, it was refused for good, no collection
came any more, and the program went from one `MemoryError` to the next until nothing was left. But not when less than half of what is kept aside would find room besides, or when less than 4 MB would be left
to the program: with a margin of 1 to 3 MB, the desk took the addresses that the next failure needed, and the program was stopped (4 times in 6,080). -/
def limitSet : BaseIO Unit := do
  if (← Gc.limit true) != 0 then discard <| Gc.deskFor (← searchExtra) else Gc.noDesk
  discard <| keepAside 0
  lastAfter.set 0
  leewayNow
  if (← Gc.limit true) == 0 then leeway.set 0 else if (← keepAside 6) != 0 || (← leeway.get) < 4096 then
    Gc.noDesk
    discard <| keepAside 0
    leeway.set 0

/-- Has the memory of the process grown so much since the last collection that it is time for another, whatever the number of objects? A cycle may hold a big buffer:
200,000 exceptions, each with the variables of a function that read a file; and in a big heap, garbage of several times its size comes before there are four objects made
for one gone through. Asked every 1024 objects (`Gc.due`). It is time:
- when the process has twice what it had, and 256 MB;
- when it has more than 256 MB, a quarter more than it had, and 64 MB, if what is lost by coming early (`lookCost`) is under 2 % of the time since the last one:
  the cycles that a server makes for each request do not pile up;
- when there is a limit and hardly the room that the search takes (`Gc.room`), of which the greater part is one piece: at the limit, it would be too late. The limit is read each time, for C code
  may set it. Whether there is room is tried, not reckoned: the allocator never gives addresses back, but uses them again. After a collection that gave next to nothing,
  the next one waits for a part of what remains, and may take 10 % of the time, or more if the process has a quarter more than after the last one.
What ends without a collection is given back a little later: the least that was seen since counts. Every collection starts from what the
process has then, freed or not: memory that C code keeps, or a mapped file, calls for one at most each time that it doubles.
This alone makes the moment of a collection depend on the machine, and only for programs that take more than 256 MB, or that come near a limit. -/
def bulky : BaseIO Bool := do
  if (← gcEvery.get).any (· ≥ gcNever) then return false
  let (least, n) ← leastRoom.get
  if least == 0 then return false
  let (was, group) ← limits.get
  let addresses ← Gc.limit true
  if addresses != was || n == 1 then
    limits.set (addresses, ← if n == 1 then Gc.limit false else pure group)
    if addresses != was then
      limitSet
  let (_, group) ← limits.get
  let bound := 2 * least + 262144
  let soon := max 262144 (least + least / 4 + 65536)
  let limit := if addresses == 0 then group else if group == 0 then addresses else min addresses group
  let known ← leeway.get
  let left := if addresses == 0 || known == 0 then limit else known / 4
  let near := if limit == 0 then soon else min soon (least + max 8192 (min (least / 16 + 16384) (min ((limit - least) / 4) left)))
  leastRoom.set (least, n + 1)
  if n &&& (n - 1) != 0 then
    let most ← Gc.memory true
    if most ≤ near || (n &&& 7 != 0 && most ≤ bound) then return false
  let now ← Gc.memory false
  leastRoom.set (min least now, n + 1)
  if now > bound then return true
  if now ≤ near then return false
  let (cost, since) ← lookCost.get
  let cpu ← Gc.cpu
  -- the time of the process begins again in the child of a fork
  if cpu < since then lookCost.set (cost, 0)
  let time := if cpu < since then cpu else cpu - since
  let lost := cost * least >>> 20
  if now > soon && time ≥ 50 * lost then return true
  if limit == 0 || (time < 10 * lost && 4 * now ≤ 5 * least) then return false
  if group != 0 && now + now / 3 + 65536 > group then return true
  if addresses == 0 then return false
  -- the answer about the room stays the same as long as the process does not grow, and would bring a collection every 1024 objects
  let after ← lastAfter.get
  if now ≤ after then return false
  return !(← Gc.room (← searchExtra))
/-- After how many objects a program that calls the collector may see it come by itself: soon, for it may wait for what the next collection does (10,000 lists at most
in CPython's tests). But not before there was an object made for each cell that this one goes through, less 50,000, which take some milliseconds: with a big heap, each call of
`gc.collect` or `gc.enable` would bring a second collection. The share of the usual pace has a bound of its own: a program with little garbage has a pace of millions. -/
def gcNear : BaseIO Nat := return max 2000 (max (min 8000 ((← gcStep.get) / 100)) ((← Gc.nextCost.get) - 50000))
/-- The next collection comes soon: after `gc.collect`. The count begins again: never call this but after a collection. -/
def gcSoon : BaseIO Unit := do
  let n := (← gcEvery.get).getD 0
  if n < gcNever then Gc.tick (← gcNear).toUSize
/-- Did the program ask for this collection to come sooner (1), or the one before (2)? -/
initialize gcHurry : Cell Nat ← mkCell 0
/-- The next collection comes after `n` objects at most: `gc.enable` and `gc.set_threshold`, for a program may wait for it from there on. One whose time came
before, while the program wanted none, waits for these `n` too: made at once, it would be over when the program begins to wait. The count goes on.
This is done for one collection of two: each goes through as much as it takes, and a program that calls these again and again would do little else, or put off
the collection each time; for the other one, a time that came is not put off. -/
def gcHasten (n : Nat) : BaseIO Unit := do
  if (← gcHurry.get) == 0 then
    gcHurry.set 1
    Gc.within n.toUSize
  else if ← Gc.overdue then Gc.remind
/-- `PyGC_Enable`, `gc.enable` and `gc.disable`. Objects are counted all the time, as in CPython, and neither changes the count: greenlet turns the collector off and on at each
change of stack, so that a count that began again there never came to its end, and no cycle was ever freed. If the time to collect came meanwhile, the collection
is made at the next safe point, not here: this may be in the middle of such a change. -/
def gcSwitch (on : Bool) : BaseIO Unit := do
  gcEnabled.set on
  if on then if ← Gc.overdue then Gc.remind
initialize collecting : Cell Bool ← mkCell false
/-- The interpreter is called by a program in Lean (`Interpreter.interpret`) and not alone in the heap: a search goes through all of it, and changes the
headers of what it meets for a while. Objects of another thread of that program, which are counted meanwhile, would be broken: no collection then. -/
initialize hosted : Cell Bool ← mkCell false
/-- Built-in classes finalized after the other objects freed at the same time. -/
initialize lateClasses : Cell (Array Value) ← mkCell #[]
/-- The bases of files: of text, of buffers, of the system. -/
initialize fileClasses : Cell (Array Value) ← mkCell #[]

/-- Does something marked by another thread, or by a signal, wait? (`Ffi.sigState`) -/
@[extern c inline "((uint8_t)({ extern uint32_t leanpython_sig_state(uint32_t, size_t); leanpython_sig_state(13, 0); }))"]
private opaque signalled : BaseIO Bool
/-- Would the system give `n` bytes more, and 64 for the head of what is made of them? The allocator may have them still, from what the program freed: 8 MB less 16 bytes
were found where 8 MB and 8 bytes, the array of a list, were not. -/
@[extern c inline "({ extern void* mmap(void*, size_t, int, int, int, long); extern int munmap(void*, size_t); size_t n_ = #1 + 64, z_ = n_ + n_ / 8 + 0x2000000; \
  uint8_t r_ = 0;\n%:ifdef __APPLE__\n /* the system promises more than it has, and a file of its disk takes the rest */ extern int sysctlbyname(const char*, void*, size_t*, void*, size_t); static size_t ram_; if (!ram_) { size_t l_ = 8; if (sysctlbyname(\"hw.memsize\", &ram_, &l_, 0, 0) != 0) ram_ = (size_t)-1; } if (n_ > ram_) n_ = 0x100000000000;\n%:endif\n if (n_ < 0x100000000000) { void* p_ = mmap(0, z_, 3, \n%:ifdef __APPLE__\n0x1002\n%:else\n0x22\n%:endif\n, -1, 0); if (p_ != (void*)-1) { munmap(p_, z_); r_ = 1; } else { p_ = mi_malloc(n_); if (p_) { mi_free(p_); r_ = 1; } } } r_; })"]
private opaque hasRoomPrim (n : USize) : BaseIO Bool
@[noinline] def hasRoom (n : USize) : BaseIO Bool := do
  -- the answer no is not the end of the memory
  discard <| keepAside 4
  let r ← hasRoomPrim n
  discard <| keepAside 5
  return r
/-- Raise `MemoryError` if there is no room for `n` things of `each` bytes. It is tried from 2 MB on, the least size of a part of what is kept aside (`keepAside`): under
a small limit, nothing larger is sure to come out of that. -/
@[inline] def sizeOk (n : Nat) (each : Nat := 1) : M Unit := do
  if n * each > 0x200000 then if !(← tryRoom (n * each)) then outOfMemory
where
  @[noinline] tryRoom (n : Nat) : BaseIO Bool := do
    if n > 0x1000000000 || (← keepAside 2) != 0 then return false
    hasRoom n.toUSize

/-- Are all the calls of this thread those of the module `threading`, from the last to the first? It has not come to the code of the program then, or has left it.
No `MemoryError` is raised there: before `_started.set()` the one who called `Thread.start` would wait for ever, and `Thread._delete` would not find the thread. What is due
stays so (`keepAside` 2 is not asked), for the next statement of a program. -/
partial def onlyThreading : BaseIO Bool := do
  let some (.module d) := (← rdDict sysModules).getStr? "threading" | return false
  let some f ← curFrame.get | return false
  go d f
where
  go (d : U) : Frame → BaseIO Bool
    | f => do
      if f.globals.addr != d.addr then return false
      match f.back with
      | some b => go d b
      | none => return true

/-- Within a loop of a built-in function that may go on for long: raise `MemoryError` once the allocator has found nothing more. -/
@[inline] def memoryLeft : M Unit := do if ← attending then ended
where @[noinline] ended : M Unit := do
  if (← keepAside 10) == 0 then return
  -- the function may be the target of the thread, called by `Thread.run`, and never end: so only while half of what is kept aside is there (6), once given
  if (← keepAside 6) == 0 then if ← onlyThreading then return
  if (← keepAside 2) != 0 then outOfMemory

-- What the runtime asks for at once, in bytes, when something that is full gets a larger place. Small places come out of what is kept aside.
@[extern c inline "lean_usize_to_nat(({ lean_object* s_ = (lean_object*)#1; size_t z_ = lean_string_size(s_) + #2; !lean_is_exclusive(s_) ? 2 * z_ : z_ < lean_string_capacity(s_) ? (size_t)0 : lean_string_capacity(s_) + z_; }))"]
opaque textGrowth (s : @& String) (n : USize) : BaseIO Nat
@[extern c inline "lean_usize_to_nat(({ lean_object* s_ = (lean_object*)#1; size_t z_ = lean_sarray_size(s_) + #2; lean_is_exclusive(s_) && z_ <= lean_sarray_capacity(s_) ? (size_t)0 : 2 * z_; }))"]
opaque bytesGrowth (s : @& ByteArray) (n : USize) : BaseIO Nat
-- For a dict the three pieces that `Dict.push` may make: values, keys, and the table, which is made again (`tablePrim`) or gets room for more hashes (`addHashPrim`).
@[extern c inline "lean_usize_to_nat(({ lean_object* d_ = (lean_object*)#1; lean_object* e_ = lean_ctor_get(d_, 0); size_t n_ = lean_array_size(e_), z_ = 0; \
  if (n_ >= 0x10000) { lean_object* k_ = lean_ctor_get(d_, 6); lean_object* t_ = lean_ctor_get(d_, 1); size_t N_ = *(size_t*)lean_sarray_cptr(t_), s_ = lean_sarray_size(t_), l_ = lean_unbox(lean_ctor_get(d_, 2)); \
    if (!lean_is_exclusive(e_) || n_ == lean_array_capacity(e_)) z_ += 16 * (n_ + 1); if (!lean_is_exclusive(k_) || lean_array_size(k_) == lean_array_capacity(k_)) z_ += 16 * (n_ + 1); \
    if ((n_ + 1) * 2 > N_) { size_t M_ = 32; while (M_ < 3 * (l_ + 1)) M_ *= 2; z_ += 4 * M_ + 12 * l_ + 24; } \
    else if (!lean_is_exclusive(t_) || s_ + 8 > lean_sarray_capacity(t_)) z_ += s_ + (s_ - 8 - 4 * N_) / 2 + 16; } z_; }))"]
private opaque dictGrowth (d : @& Dict) : BaseIO Nat
@[extern c inline "lean_usize_to_nat(({ lean_object* a_ = (lean_object*)#1; size_t n_ = lean_array_size(a_); n_ < 0x10000 || n_ < lean_array_capacity(a_) ? (size_t)0 : 16 * (n_ + 1); }))"]
private opaque arrayGrowth (a : @& Array Value) : BaseIO Nat
/-- Raise `MemoryError` if there is no room to put `n` bytes after `s`. -/
@[inline] def textRoom (s : @& String) (n : Nat) : M Unit := do sizeOk (← textGrowth s n.toUSize)
/-- The same to make `n` times as many bytes as `s` has: said by who goes through a copy of a text, or makes one by putting pieces in it, where a block that is full is
followed by one of twice the size. -/
@[inline] def textOk (s : @& String) (n : Nat) : M Unit := do if s.utf8ByteSize > 0x40000 then sizeOk s.utf8ByteSize n
@[inline] def bytesRoom (s : @& ByteArray) (n : Nat) : M Unit := do sizeOk (← bytesGrowth s n.toUSize)
/-- The same for the bytes of a cell, which are taken out to be looked at: a reference more would make them look shared, and the answer would be a copy. -/
def cellRoom (r : U) (n : Nat) : M Unit := do
  if (← (r.ref ByteArray).get).size + n ≤ 0x40000 then return
  if n > 0x1000000000 then outOfMemory
  let b ← (r.ref ByteArray).take
  let more ← bytesGrowth b n.toUSize
  (r.ref ByteArray).set b
  sizeOk more
/-- The same for one more entry, one more item, one more element. -/
@[inline] def dictRoom (r : U) : M Unit := do sizeOk (← dictGrowth (← rdDict r))
@[inline] def arrayRoom (a : @& Array Value) : M Unit := do sizeOk (← arrayGrowth a)
@[inline] def setRoom (s : @& PSet) : M Unit := do if s.tab.usize ≥ 0x10000 then sizeOk s.growth

/-- Does one more element need another array? -/
@[extern c inline "((uint8_t)(!lean_is_exclusive(#1) || lean_array_size(#1) == lean_array_capacity(#1)))"] private opaque isFull (a : @& Array Value) : BaseIO Bool
-- writes: an array that nothing else has, which `listPush` puts back
/-- The same array with room for 1/8 more, where Lean's own doubles it. -/
@[extern c inline "({ lean_object* a_ = #1; size_t n_ = lean_array_size(a_); lean_object* w_ = lean_alloc_array(n_, n_ + n_ / 8 + 8); lean_object** p_ = lean_array_cptr(a_); lean_object** q_ = lean_array_cptr(w_); \
  uint8_t x_ = lean_is_exclusive(a_); for (size_t i_ = 0; i_ < n_; i_++) { q_[i_] = p_[i_]; if (!x_) lean_inc(p_[i_]); } if (x_) lean_to_array(a_)->m_size = 0; lean_dec_ref(a_); w_; })"]
private opaque widen (a : Array Value) : Array Value
/-- Put `v` at the end of a list. -/
@[inline] def listPush (r : U) (v : Value) : M Unit := do
  let c := r.ref (Array Value)
  let a ← c.take
  -- the next array is twice as large: from 2 MB on it is tried (`sizeOk`)
  if a.usize < 0x20000 then listSet c.ref (a.push v) else long c a v
where
  @[noinline] long (c : Cell (Array Value)) (a : Array Value) (v : Value) : M Unit := do
    if !(← isFull a) then listSet c.ref (a.push v)
    else if ← hasRoom (a.usize * 16) then listSet c.ref (a.push v)
    else if ← hasRoom (a.usize * 9 + 64) then listSet c.ref ((widen a).push v)
    else
      listSet c.ref a
      outOfMemory

/-- What values look like in memory: heads (`Gc.headOf`) of the value for each kind of object that CPython's collector follows, and of what some of
their cells hold. -/
structure Heads where
  list : USize
  dict : USize
  set : USize
  fset : USize
  obj : USize
  cls : USize
  tuple : USize
  func : USize
  module : USize
  /-- Closure cells, generators, iterators. -/
  others : Array USize
  /-- What an instance whose class has a finalizer holds in the place of its builtin value (`Value.owned`). -/
  owned : USize
  dictIn : USize
  setIn : USize
  clsIn : USize
  /-- 0 if no function was at hand. -/
  funcIn : USize
instance : Inhabited Heads := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, #[], 0, 0, 0, 0, 0⟩⟩
initialize someFunc : Cell Value ← mkCell .none
/-- `someFunc`, looked for in the modules the first time. -/
def aFunc : BaseIO Value := do
  if (← someFunc.get) matches .none then
    for (_, m) in (← rdDict sysModules).items do
      if let .module d := m then
        if let some (_, v) := (← rdDict d).items.find? fun (_, v) => v matches .func _ then someFunc.set v; break
  someFunc.get
def Heads.make : BaseIO Heads := do
  let u ← mkU Dict.empty
  let s ← mkU PSet.empty
  let like (v : Value) : BaseIO USize := Gc.headLike v
  let inside (r : U) : BaseIO USize := do Gc.headOf (← Gc.contentOf r.raw)
  return {
    list := ← like (.list u), dict := ← like (.dict u), set := ← like (.set s), fset := ← like (.fset u), obj := ← like (.obj .none u .none)
    cls := ← like (.cls u), tuple := ← like (.tuple #[]), func := ← like (.func u), module := ← like (.module u)
    others := #[← like (.cell u), ← like (.gen 0 u), ← like (.iter "" u)]
    owned := ← do let g ← mkOwner u; let h ← like (.owned g .none); disarm g; pure h
    dictIn := ← inside u, setIn := ← inside s
    clsIn := ← if let .cls r := typeT then inside r else pure 0
    funcIn := ← if let .func r := ← aFunc then inside r else pure 0 }
def Heads.all (h : Heads) : Array USize := #[h.list, h.dict, h.set, h.fset, h.obj, h.cls, h.tuple, h.func, h.module] ++ h.others

/-- Is there, at `a`, a value that the collector of CPython would follow, for all that can be told without its type? Other objects may look like
values: what they hold tells. 0 no, 1 yes, 2 something of `others`, which was not looked into. -/
partial def Heads.kind (hs : Heads) (a : USize) : BaseIO Nat := do
  let h ← Gc.headOf a
  if h == hs.tuple then
    let c ← Gc.fieldAt a 0
    if c &&& 1 != 0 then return 0
    if (← Gc.headOf c) >>> 24 != 246 then return 0
    for i in [0:(← Gc.fieldAt c 0).toNat] do
      let e ← Gc.fieldAt c (2 + i.toUSize)
      if e &&& 1 == 0 then if (← hs.kind e) != 0 then return 1
    return 0
  -- an item of a tuple may be anything, whose first word need not be an address
  if !(h == hs.obj || h == hs.list || h == hs.dict || h == hs.set || h == hs.fset || h == hs.func || h == hs.cls || h == hs.module || hs.others.contains h) then return 0
  let x ← if h == hs.obj then Gc.fieldAt a 1 else if h == hs.others[2]! then Gc.fieldAt a 1 else if h == hs.others[1]! then Gc.fieldAt a 1 else Gc.fieldAt a 0
  let c ← Gc.contentOf x
  if c == 0 then return 0
  if hs.others.contains h then return 2
  let k ← Gc.headOf c
  let ok ← if h == hs.list then pure (k >>> 24 == 246)
    else if h == hs.dict || h == hs.module then pure (k == hs.dictIn)
    else if h == hs.set || h == hs.fset then pure (k == hs.setIn)
    else if h == hs.func then pure (k == hs.funcIn)
    else if h == hs.cls then pure (k == hs.clsIn)
    else if h == hs.obj && k == hs.dictIn then do
      let t ← Gc.fieldAt a 0
      if t &&& 1 != 0 then pure false else
      if (← Gc.headOf t) != hs.cls then pure false else
      let d ← Gc.contentOf (← Gc.fieldAt t 0)
      if d == 0 then pure false else pure ((← Gc.headOf d) == hs.clsIn)
    else pure false
  return if ok then 1 else 0

/-- The values among what was found to be garbage, when they were asked for (`Gc.shown`), and how many other objects of Python there are. -/
def saved (f : Gc.Found) : BaseIO (Array Value × Nat) := do
  if f.boxes.isEmpty then return (#[], 0)
  let hs ← Heads.make
  let mut out := #[]
  let mut more := 0
  let seen ← Gc.Keys.new f.boxes.size.toUSize
  -- the owner of an instance has a value for the same instance that does not hold the owner: the other one comes first
  let whole (a : USize) : BaseIO Bool := do
    if (← Gc.headOf a) != hs.obj then return false
    let p ← Gc.fieldAt a 2
    if p &&& 1 != 0 then return false
    return (← Gc.headOf p) == hs.owned
  for first in [true, false] do
    for a in f.boxes do
      if (← whole a) != first then continue
      let k ← hs.kind a
      if k == 0 then continue
      match ← seen.add (← Gc.homeAt a) with
      | some true => pure ()
      | some false => continue
      -- the number would not be right: `gc.collect` raises `MemoryError`
      | none => Gc.lacking.set true
      if k == 1 then out := out.push (← Gc.valueAt a) else more := more + 1
  seen.free
  return (out, more)
/-- Do the objects of this class take part in the collection, by the flags of its type in C, if it has one? -/
initialize gcClass : Cell (U → BaseIO (Option Bool)) ← mkCell fun _ => pure none
/-- Would the collector of CPython follow this object? Set by the module `gc`. -/
initialize followHook : Cell (Value → BaseIO Bool) ← mkCell fun _ => return true
/-- Is something kept because of `legacyClasses`? By itself, so that no value is held when it returns. -/
@[noinline] def legacyLeft (f : Gc.Found) : BaseIO Nat := do
  if (← legacyClasses.get).isEmpty then return 0
  (← legacyKeep.get) (← saved f).1
/-- What `gc.set_debug` asked for, and what is done with the garbage then; true: it is kept. -/
initialize showGarbage : Cell (Option (Array Value → BaseIO Bool)) ← mkCell none
/-- The objects among these values: without the contents of the instances of `dict`, `list`, `set`… and of their subclasses, which are objects only here, and with the
dicts of such instances, which are objects in CPython: those of other instances are in the instance until something asks for them. -/
@[noinline] def asObjects (vs : Array Value) : BaseIO (Array Value) := do
  let homes ← vs.mapM Gc.homeOf
  let mut inner : Std.HashSet USize := {}
  let mut dicts := #[]
  for v in vs do if let .obj c attrs p := v then
    if p matches .dict _ | .list _ | .set _ | .fset _ | .tuple _ then inner := inner.insert (← Gc.homeOf p)
    if let .cls r := c then if let .cls l := (← rdCls r).layout then
      if !isCls (.cls l) objectT && !(← (attrs.ref Dict).get).items.isEmpty then dicts := dicts.push (Value.dict attrs)
  let mut out := #[]
  for v in vs, h in homes do if h == 0 || !inner.contains h then out := out.push v
  -- those that the program got are among the values already
  let mut known : Std.HashSet USize := {}
  for v in vs, h in homes do if v matches .dict _ then known := known.insert h
  for d in dicts do if !known.contains (← Gc.homeOf d) then out := out.push d
  return out

/-- Objects that CPython would count among the garbage, objects of C aside, and whether they are kept. -/
@[noinline] def counted (f : Gc.Found) : BaseIO (Nat × Bool) := do
  let (vs, more) ← saved f
  let vs ← asObjects vs
  let follow ← followHook.get
  let mut n := more
  for v in vs do if ← follow v then
    n := n + 1
    match v with
    -- the tuple of its cells
    | .func r => if !(← (r.ref FuncData).get).caps.isEmpty then n := n + 1
    -- its dict, its tuples of bases and of classes to look into, its descriptors
    | .cls r =>
      let d ← rdCls r
      if !d.builtin then
        n := n + 3
        for (_, x) in (← rdDict d.ns).items do if (isCls (typeOf x) getsetT) || (isCls (typeOf x) memberT) then n := n + 1
    | _ => pure ()
  return (n, ← match ← showGarbage.get with | some show_ => show_ vs | none => pure false)

/-- What the running frames hold, for `Gc.inFrames`: for each, the slots; then what these reach by a closure, which no write marks either, and the namespaces. From the outermost
frame to the innermost, the running thread last. The values that wait on the stack of an expression, and the variables of a generator that is suspended, are not there. -/
private def framesHold : BaseIO Value := do
  let mut out := #[]
  let mut last : USize := 0
  for top in ((← (← otherFrames.get)).map (some ·.1)).push (← curFrame.get) do
    let mut frames := #[]
    let mut at_ := top
    repeat
      let some f := at_ | break
      frames := frames.push f
      at_ := f.back
    for f in frames.reverse do
      let slots ← f.locals.get
      out := out.push (.tuple slots)
      let mut more := #[]
      if !f.code.info.cells.isEmpty || !f.code.info.caps.isEmpty then
        for v in slots do if let .cell c := v then more := more.push (← (c.ref Value).get)
      if let some d := f.ns then more := more.push (.dict d)
      if !(f.nsObj matches .unbound) then more := more.push f.nsObj
      -- most often that of a module, and the same for many frames
      if f.globals.raw != last then
        last := f.globals.raw
        more := more.push (.dict f.globals)
      if !more.isEmpty then out := out.push (.tuple more)
  return .tuple out
/-- One search, or `Gc.anchor`, with the running frames. Only for that time: something that another thread or a finalizer lets go meanwhile must end at once. -/
private def withFrames {α : Type} (act : BaseIO α) : BaseIO α := do
  let c := Gc.inFrames.ref Value
  c.set (← framesHold)
  let r ← act
  c.set .none
  return r

/-- Are the instances of this class unknown to the collector of CPython, so that nothing remembers that one was finalized? C code has to take
`Py_TPFLAGS_HAVE_GC` away for that: the classes written in Python have it, even with empty `__slots__`. -/
@[noinline] def unmarked (c : Value) : BaseIO Bool := do
  let .cls r := c | return false
  return (← (← gcClass.get) r) == some false
/-- How many references there are to an instance that has an owner, by itself, by its content or by its guard: only to be compared. -/
@[extern c inline "({ lean_object* v_ = #1; lean_object* p_ = lean_ctor_get(v_, 2); (size_t)(v_->m_rc + p_->m_rc + lean_ctor_get(p_, 0)->m_rc); })"]
private opaque ownedRefs (v : @& Value) : BaseIO USize
/-- Run finalizers on the instance `v`. If one brings it back, this is false, and `after` waits for its next end: CPython finalizes again what its collector does not
know, and calls `tp_del` each time. -/
@[noinline] def finalizeAgain (v after : Value) (run : Value → BaseIO Unit) : BaseIO Bool := do
  let .obj c d p := v | return true
  let g ← mkOwner (← mkU after)
  let v := Value.obj c d (.owned g p)
  let was ← ownedRefs v
  run v
  if (← ownedRefs v) == was then disarm g; return true
  return false

/-- Is that all that is left to do for an object, what `tp_dealloc` does (`ClassData.ends`)? Its `__del__` ran already, or it has none. -/
def onlyEnds (u : U) : BaseIO Bool := do match ← (u.ref Value).get with | .tuple #[_, _] => return true | _ => return false
/-- An object of a cycle that is about to be finalized: `tp_dealloc` waits until it is known which ones the finalizers brought back. All its references have the guard
`g`, that of `self` in `__del__` too. -/
def endsLater (g : Guard) (u : U) : BaseIO U := do
  let v : Value ← (u.ref Value).get
  let .obj c@(.cls r) d p := v | return u
  if (← rdCls r).ends.isEmpty || (← isLegacy v) then return u
  arm g (← mkU (Value.tuple #[v, .none]))
  mkU (Value.obj c d (.owned g p))

/-- Give back the references to objects of C that wait: the end of one may be that of others. -/
@[noinline] def freeRefs : BaseIO Unit := do
  repeat
    if (← deadRefs.get) == 0 then break
    (← releaseRefs.get)

/-- What `tp_dealloc` does for `v`: `ClassData.ends`. -/
def free (v : Value) (ends : Array Value) : BaseIO Unit := do
  for f in ends do
    match ← (call f #[v]).toBaseIO with
    | .ok _ => pure ()
    | .error e => (← unraisableHook.get) e "Exception ignored in: " f

mutual
/-- Deliver the consequences of objects released since the last call. -/
partial def runPending : BaseIO Unit := do
  if ← Gc.due.get then
    Gc.due.set false
    if ← gcEnabled.get then
      let now ← Gc.overdue
      -- one that is going on sets the count when it ends, except while `gc.callbacks` are told of it
      if ← collecting.get then if now then Gc.tick (← gcStep.get).toUSize
      -- a program that wants none is counted too
      else if (← gcEvery.get).any (· ≥ gcNever) then pure ()
      else if ← pure now <||> bulky then discard <| collect 2 false
  freeRefs
  let objs ← deadObjs.modifyGet fun a => (a, #[])
  let keys ← deadKeys.modifyGet fun a => (a, #[])
  attention.set ((← tracing.get) || (← memOn.get) || (← owed.get) || (← otherAlloc.get))
  if ← signalled then attention.set true
  if objs.isEmpty && keys.isEmpty then return
  let inOrder ← orderly
  -- they stay until the last callback for what ended with them
  let refs ← heldRefs.modifyGet fun a => (a, #[])
  let savedPos ← curPos.get
  let savedDone ← tbDone.get
  let protect (x : M Unit) (msg : String) (what : Value) : BaseIO Unit := do
    match ← x.toBaseIO with
    | .ok _ => pure ()
    | .error e => (← unraisableHook.get) e msg what
  -- every dead object is known as such before any code runs, which could meet a weak reference to it
  let loosen (k : USize) (cbs : Array (Value × Value)) : BaseIO (Array (Value × Value)) := do
    if !(← weakTab.get).contains k then return cbs
    unwatch k
    let mut cbs := cbs
    let ws ← weakList k true
    weakTab.modify (·.erase k)
    for w in ws do
      let wd ← (w.ref WeakData).get
      let f ← weakCallback wd
      (w.ref WeakData).set { wd with alive := false, cls := .none, prim := .unbound, callback := .none, called := false }
      if !(f matches .none) then
        cbs := cbs.push (f, ← weakSelf wd w)
        dropCallback wd
    return cbs
  let tell (cbs : Array (Value × Value)) : BaseIO Unit := do
    for (f, r) in cbs do protect (do discard <| call f #[r]) "Exception ignored in: " f
  -- a `tp_del` runs once the weak references are gone, and may bring the object back without them
  let legacyDel (v : Value) : BaseIO Unit := do
    if let .obj _ d _ := v then if let some g := (← rdDict d).guard then
      let k ← g.key
      intact.modify (·.insert k)
      tell (← loosen k #[])
    discard <| finalizeAgain v (.tuple #[v]) (← legacyEnd.get)
  -- what a key brings is for its place among the objects, if all have one (`guardDead`)
  let mut marks := 0
  if inOrder then if !keys.isEmpty then for o in objs do if (← (o.ref.ref Value).get) matches .unbound then marks := marks + 1
  let placed := inOrder && marks == keys.size
  let mut told : Array (Array (Value × Value)) := #[]
  let mut cbs := #[]
  for k in keys do
    let c ← loosen k #[]
    if placed then told := told.push c else cbs := cbs ++ c
  -- an object that is gone may have held those that are to be finalized, not the contrary: its callbacks come first
  tell cbs
  -- a class of `lateClasses` frees what the other finalizers may still use
  let mut objs := objs
  if objs.size > 1 then
    let late (o : _) : BaseIO Bool := do
      match ← (o.ref.ref Value).get with
      | .obj c .. => return (← lateClasses.get).any (isCls c ·)
      | _ => return false
    let ls ← objs.filterM late
    if !ls.isEmpty then objs := (← objs.filterM fun o => return !(← late o)) ++ ls
  let finalize (o : Cell Unit) : BaseIO Unit := do
    match ← (o.ref.ref Value).get with
    | v@(.obj c d p) => do
      if let some g := (← rdDict d).guard then
        for w in (← weakTab.get)[← g.key]?.getD #[] do (w.ref WeakData).modify ({ · with own := 0 })
      let legacy ← isLegacy v
      let ends ← match c with | .cls r => (·.ends) <$> rdCls r | _ => pure #[]
      if let some f := ← lookupMro c "__del__" then
        let run (v : Value) : BaseIO Unit := protect (do discard <| call (← bind f v c) #[]) "Exception ignored in: " f
        if legacy || p matches .owned .. then run v
        else if ← unmarked c then discard <| finalizeAgain v v run
        else if ends.isEmpty then run v
        else if ← finalizeAgain v (.tuple #[v, .none]) run then free v ends
      else if !(p matches .owned ..) then free v ends
      if legacy then legacyDel v
    -- brought back by its `tp_del`: `__del__` ran already
    | .tuple #[v] => legacyDel v
    -- brought back by its `__del__`: what `tp_dealloc` does is left
    | .tuple #[v@(.obj (.cls r) ..), _] => free v (← rdCls r).ends
    | v => protect ((← closeHook.get) v) "Exception ignored in: " v
  let many := objs.size
  let mut next := 0
  for o in objs, i in [0:many] do
    if (← (o.ref.ref Value).get) matches .unbound then
      tell (told[next]?.getD #[])
      next := next + 1
    else finalize o
    -- what this one held ends before the next one is finalized; a collection has them all in hand
    if inOrder then if !(← collecting.get) then
      letEnd (← (o.ref.ref Value).take)
      if i + 1 < many then if ← anyEnded then if !(← stackLow) then runPending
  curPos.set savedPos
  tbDone.set savedDone
  if refs.isEmpty then runPending else
    runPending
    dropRefs refs

/-- Free the objects that only refer to each other. Returns how many there were, with those that `gc.garbage` got: the number that CPython would give if it
is `asked` for, or told to `gc.callbacks`; the number of cells otherwise, which costs nothing. `Gc.lacking`: there was no memory for it, or not to the end. -/
partial def collect (gen : Nat) (asked := true) : BaseIO Nat := do
  if (← collecting.get) || (← hosted.get) then return 0
  collecting.set true
  -- what the collection itself lacks is not for the program to hear: its next statement would raise `MemoryError`, often the first one of the `except` that
  -- handles another
  let short := (← keepAside 10) != 0
  -- what is allocated on the way, small things, may not fail
  Gc.lacking.set ((← keepAside 6) != 0)
  (← gcTell.get) true gen 0 0
  let exact ← if asked then pure true else if (← showGarbage.get).isSome then pure true else (← gcHeard.get)
  if exact || !(← legacyClasses.get).isEmpty then Gc.shown.set (← Heads.make).all
  if gen < 2 then Gc.grownUp.set (some #[])
  let made := (← Gc.made).toNat
  let start ← Gc.cpu
  let old := (← leastRoom.get).1
  let new := (← Gc.memory false) - old
  let own ← Gc.ownerClass
  let done (n : Nat) (left : Nat := 0) : BaseIO Nat := do
    Gc.shown.set #[]
    let new := (← Gc.grownUp.get).getD #[]
    Gc.grownUp.set none
    if gen == 0 then middleAged.modify (·.insertMany new) else middleAged.set {}
    gcStats.modify fun (k, m, u) => (k + 1, m + n, u + left)
    discard <| theWorlds
    let roomy : BaseIO Bool := do
      let most ← Gc.limit true
      if most == 0 then return true
      let now ← Gc.memory true
      return now + now / 4 + 65536 ≤ most
    if ← Gc.manySeen roomy then withFrames (Gc.anchor own worlds weakTab)
    -- without memory for the search, another one is tried soon
    let step ← if ← Gc.lacking.get then do
      discard <| keepAside 3
      pure (max 2000 ((← gcStep.get) / 8)) else do
      discard <| keepAside 7
      let step ← pace made n
      gcStep.set step
      pure step
    gcHurry.modify fun h => if !asked && h == 1 then 2 else 0
    Gc.tick step.toUSize
    if gen ≥ 2 then if let some w ← Gc.cWorld.get then w.tidy
    let now ← Gc.memory false
    -- what was freed is not to be taken for what the program needs: the bound would double each time. To give it back, to know, costs the system some
    -- time: only when the process seems to have grown by more than a quarter, and has more than 256 MB, or a limit.
    let (was, _) ← leastRoom.get
    let ended ← Gc.cpu
    let limited := (← limits.get).1 != 0
    if (← leeway.get) != 0 then leewayNow
    let most ← Gc.limit true
    let free := most - (← Gc.addresses)
    lastAfter.set (if limited && most != 0 then now + max 512 (min 8192 (free / 8)) else 0)
    leastRoom.set (← if n == 0 || now ≤ 262144 && !limited then pure now else if 4 * now ≤ 5 * was then pure (min was now) else do Gc.giveBack; Gc.memory false, 1)
    lookCost.modify fun (cost, _) => (cost, ended)
    (← gcTell.get) false gen n left
    if !short then discard <| keepAside 2
    collecting.set false
    return n + left
  if ← Gc.lacking.get then return ← done 0
  -- the objects of other interpreters that have weak references are held meanwhile: their callbacks are for those to call
  let others ← if (← (← theWorlds).get).size ≤ 4 then pure #[] else do  -- no other one has run yet
    let here ← place.get
    let ended ← endedKeys
    (← weakTab.get).foldM (init := #[]) fun others k ws => do
      if k &&& placeBits == here then return others
      let some w := ws[0]? | return others
      let d ← (w.ref WeakData).get
      if !d.alive || ended.contains k then return others
      return others.push (← revive d.addr)
  if Gc.gcCheck then
    -- one after the other: under a limit there is room for one search (`Gc.room`). They do not count for the pace: the program is collected as without them
    let work ← Gc.work.get
    let found (all : Bool) : BaseIO (Option (Nat × Nat × Nat)) := do
      -- the whole one without the frames: they must not be what keeps something
      let some f ← (if all then Gc.search own true weakTab else withFrames (Gc.search own false weakTab)) | return none
      let r := (f.garbage, f.owners.size, f.natives.size)
      f.release
      return some r
    let whole ← found true
    let part ← found false
    if !(← Gc.lacking.get) then if let (some a, some b) := (whole, part) then if a != b then
      discard <| (IO.eprintln s!"gc: {a.1} {a.2.1} {a.2.2} found by a whole search, {b.1} {b.2.1} {b.2.2} without the anchored cells").toBaseIO
      discard <| (IO.Process.forceExit 99 : IO Unit).toBaseIO
    Gc.lacking.set false
    Gc.work.set work
  let start ← if Gc.gcCheck then Gc.cpu else pure start
  let first ← withFrames (Gc.search own false weakTab)
  lookCost.set ((((← Gc.cpu) - start) <<< 20) / (20 * new + old + 1), 0)
  let some f := first | Gc.hold others; done 0
  -- references that only the table still knows are not worth mentioning
  let stale (f : Gc.Found) : BaseIO (Array (USize × U)) := do
    if f.weak.isEmpty then return #[]
    return (← weakTab.get).fold (init := #[]) fun gone k ws => ws.foldl (init := gone) fun gone w => if f.isDead w.raw then gone.push (k, w) else gone
  let left ← legacyLeft f
  let f ← if left == 0 then pure f else do
    -- `gc.garbage` holds them now
    f.release
    let some f ← withFrames (Gc.search own false weakTab) | Gc.hold others; return ← done 0 left
    pure f
  let n := f.garbage - (← stale f).size + f.natives.size
  if n == 0 then f.release; Gc.hold others; return ← done 0 left
  let file (u : U) : BaseIO Nat := do
    match ← (u.ref Value).get with
    | .obj c .. => return (← (← fileClasses.get).findIdxM? (isSubclassRaw c ·)).elim 0 (· + 1)
    | _ => return 0
  -- a program that makes more than CPython's threshold is collected there on the way
  let f ← f.inOrder file (if ← gcEnabled.get then made < 700 else true)
  let owned ← f.owned onlyEnds endsLater
  -- owners that are armed still: `tp_dealloc` is left for these
  let later ← f.owners.anyM fun o => return !(← Gc.disarmed o)
  let natives := f.natives
  let eachC (ps : Array USize) (act : Gc.CWorld → USize → BaseIO Unit) : BaseIO Unit := do
    if let some w ← Gc.cWorld.get then for p in ps do act w p
  eachC natives (·.hold)
  -- finalizers run while the objects are intact, and may bring some back
  let f ← if owned.isEmpty && natives.isEmpty && !later then pure (some f) else do
    -- the weak references go first, those of objects that come back included
    let keys ← if f.weak.isEmpty then pure #[] else do
      -- something else may stand by now where an object that ended was
      let ended ← endedKeys
      (← weakTab.get).foldM (init := #[]) fun keys k ws => do
        if ended.contains k then return keys
        return if ← ws.anyM fun w => return f.isDead (← (w.ref WeakData).get).addr then keys.push k else keys
    -- the callbacks of references that are garbage too are not called
    for k in keys do for w in (← weakTab.get)[k]?.getD #[] do if f.isDead w.raw then (w.ref WeakData).modify ({ · with callback := .none, called := false })
    f.release
    intact.modify (·.insertMany keys)
    deadKeys.modify (· ++ keys)
    runPending
    deadObjs.modify (· ++ owned)
    runPending
    eachC natives (·.finalize)
    -- what only the finalizers made unreachable has not been finalized: it is left to the next collection
    let again ← if !later then pure none else do
      let some f ← withFrames (Gc.search own false weakTab (held := natives)) | pure none
      if ← (← f.owns).allM onlyEnds then pure (some f) else f.release; pure none
    match again with
    | some f => pure (some f)
    | none => withFrames (Gc.search own false weakTab (keep := true) (held := natives))
  let mut n := n
  if let some f := f then
    let gone ← stale f
    n := f.garbage - gone.size + f.natives.size
    for (k, w) in gone do weakTab.modify fun t => t.modify k (·.filter (·.raw != w.raw))
    -- objects of C that the finalizers made unreachable
    let more := if f.natives.isEmpty then #[] else
      let known : Std.HashSet USize := natives.foldl (·.insert ·) {}
      f.natives.filter (!known.contains ·)
    eachC more (·.hold)
    eachC f.mirrors (·.hold)
    let (k, kept) ← if exact then counted f else pure (n, false)
    if exact then n := k + f.natives.size
    if !kept then
      let last ← if later then f.owned else pure #[]
      f.clear do
        for o in last do
          match ← (o.ref.ref Value).get with
          | .tuple #[v@(.obj (.cls r) ..), _] => free v (← rdCls r).ends
          | _ => pure ()
        eachC f.natives (·.clear)
    eachC f.mirrors (·.unlink)
    eachC f.mirrors (·.release)
    eachC natives (·.release)
    eachC more (·.release)
    Gc.hold gone
    f.release
    Gc.hold others
  else
    eachC natives (·.release)
    Gc.hold others
  runPending
  done n left
end
@[inline] def pending : BaseIO Unit := do
  if ← attending then runPending

/-- The weak references of a key in `weakTab`, without those that nothing else holds any more. A reference that another one refers to stays: `weakGet`
reads its address. -/
def weakHeld (key : USize) : BaseIO (Array U) := do
  let ws := (← weakTab.get)[key]?.getD #[]
  let known ← (Array.range ws.size).mapM fun i => return decide ((← elemRefs ws i.toUSize) > 1)
  let mut out := #[]
  for r in ws, k in known do
    if k then out := out.push r
    else if (← (r.ref WeakData).get).watched then out := out.push r
  return out
/-- Put a weak reference in `weakTab`. What is gone leaves the table then: a loop that makes references to one object (`d[x]` of a `WeakKeyDictionary`)
would go through all those of the turns before, until a collection takes them away. They are looked for when their number is a power of two, as an object
may have many that are held. -/
def addWeak (key : USize) (r : U) : BaseIO Unit := do
  let n := ((← weakTab.get)[key]?.map (·.size)).getD 0
  if n &&& (n - 1) == 0 then
    let ws ← weakHeld key
    weakTab.modify (·.insert key (ws.push r))
  else weakTab.modify (·.alter key fun ws => some ((ws.getD #[]).push r))

/-- `weakref.ref(v, callback)` as an instance of `cls`; `basic` as in `WeakData`. -/
def mkWeak (cls v callback : Value) (basic : Nat := 0) (any := false) : M Value := do
  let w ← weakOf v any
  -- those of the interpreter (3) are made each time: some have no object of their own (`ownWeak`)
  if (basic == 1 || basic == 2) && w.alive then
    if let some r ← held (((← weakTab.get)[w.key]?).getD #[]) 0 then return ← weakSelf (← (r.ref WeakData).get) r
  let attrs ← newAttrs
  let r ← mkU { w with self := attrs.raw, selfCls := cls, basic }
  if w.alive then addWeak w.key r
  let callback := if w.alive then callback else .none
  -- an instance of a class of C stands in a block
  if !isCls cls weakT then
    (r.ref WeakData).modify ({ · with callback })
    if let some v ← (← nativeNew.get) cls (.weak r) then return v
    (r.ref WeakData).modify ({ · with callback := .none })
  if !(callback matches .none) then
    -- a class goes with its cycles only, never at its place in what held it
    if !(v matches .cls _) then watch w.key
    modDict attrs ({ · with slots := #[callback] })
    (r.ref WeakData).modify ({ · with called := true })
  return .obj cls attrs (.weak r)
where
  /-- The shared reference, or the shared proxy, that something else than the table still holds: there is one at most, as it is given again. -/
  held (ws : Array U) (i : Nat) : BaseIO (Option U) := do
    if h : i < ws.size then
      if (← elemRefs ws i.toUSize) > 1 then if (← (ws[i].ref WeakData).get).basic == basic then return some ws[i]
      held ws (i + 1)
    else return none

/-- A reference for the interpreter's own use, that Python code does not see; read it with `weakGet`. -/
def ownWeak (v : Value) : M U := do
  let w ← weakOf v true
  let r ← mkU { w with basic := 3 }
  if w.alive then addWeak w.key r
  return r

-- ============================================================
-- Class creation
-- ============================================================

/-- `hash` (set in Ops.lean). -/
initialize clsHash : Cell (Value → M UInt64) ← mkCell fun _ => pure 0
/-- C3 merge. -/
partial def c3 (ls : List (List Value)) : M (List Value) := do
  let ls := ls.filter (!·.isEmpty)
  if ls.isEmpty then return []
  let ok (h : Value) := ls.all fun l => !(l.tail!.any (isCls h ·))
  match ls.findSome? fun l => if ok l.head! then some l.head! else none with
  | none =>
    let heads := ls.foldl (fun a l => if a.any (isCls l.head! ·) then a else a ++ [l.head!]) []
    -- they are the keys of a dict in CPython, and a metaclass may refuse that
    for h in heads do discard <| (← clsHash.get) h
    typeError s!"Cannot create a consistent method resolution\norder (MRO) for bases {", ".intercalate (← heads.mapM fun h => clsName h)}"
  | some h => return h :: (← c3 (ls.map fun l => if isCls l.head! h then l.tail! else l))

def strsOf (v : Value) : BaseIO (Array String) := do
  let a ← match v.prim with
    | .str s | .wide s => return #[s]
    | .tuple a => pure a
    | .list r => rdList r
    | .dict r => return (← rdDict r).keys.filterMap fun k => match k with | .str s | .wide s => some s | _ => none
    | _ => pure #[]
  return a.filterMap fun k => match k with | .str s | .wide s => some s | _ => none

def mangleName (cls n : String) : String :=
  let c := (cls.dropWhile (· == '_')).toString
  if n.startsWith "__" && !n.endsWith "__" && !hasChar n '.' && !c.isEmpty then "_" ++ c ++ n else n

/-- Live direct subclasses. -/
def subclassesOf (r : U) : BaseIO (Array Value) := do
  return (← subsOf r true).map .cls

/-- `a && (← b)` runs `b` first, whatever `a` is. This runs it only if `a` holds, for what calls code in Python (`tests/reads.py`). -/
@[inline] def onlyIf (a : Bool) (b : M Bool) : M Bool := if a then b else pure false

/-- Class whose payload or slots an instance of `c` needs. -/
def layoutOf (c : Value) : BaseIO Value := do
  match c with | .cls r => return (← rdCls r).layout | _ => return .unbound

/-- `tp_base`: the base that gives the layout. -/
def baseOf (c : Value) : BaseIO Value := do
  let .cls r := c | return .none
  let cd ← rdCls r
  for b in cd.bases do if isCls (← layoutOf b) cd.layout then return b
  let mut best := cd.bases[0]?.getD .none
  for b in cd.bases do if ← isSubclassRaw (← layoutOf b) (← layoutOf best) then if !isCls (← layoutOf b) (← layoutOf best) then best := b
  return best
/-- The class written in C that gives the layout, past the slots that classes in Python add. -/
partial def coreOf (c : Value) : BaseIO Value := do
  let l ← layoutOf c
  let .cls r := l | return l
  let d ← rdCls r
  if d.builtin || d.native then return l
  match ← baseOf l with
  | b@(.cls _) => coreOf b
  | _ => return l
/-- The `__new__` that stands for `tp_new`; none for a class where it is written in Python. A class takes the function of its `tp_base`, even if a
type written in C that comes before along the MRO has another one, which would leave the instance without what its base puts in it. -/
partial def newOf (c : Value) : BaseIO (Option Value) := do
  let .cls r := c | return none
  let cd ← rdCls r
  let inC := cd.builtin || cd.native
  let own := (← rdDict cd.ns).getStr? "__new__"
  match ← if inC then pure own else lookupMro c "__new__" with
  | some f@(.bi "__new__" 0 _) => if inC then return some f else newOf (← baseOf c)
  | some _ => return none
  | none => newOf (← baseOf c)
/-- `tp_new_wrapper`: may the `__new__` of `c`, a type written in C, make an instance of `s`? -/
def checkNew (c s : Value) : M Unit := do
  let mut b := s
  let mut f ← newOf b
  while f.isNone && b matches .cls _ do
    b ← baseOf b
    f ← newOf b
  if let (some x, some y) := (f, ← newOf c) then
    if !(← x.is y) then typeError s!"{← tpName c}.__new__({← tpName s}) is not safe, use {← tpName b}.__new__()"

/-- Descriptor of a slot, the `j`-th of those that `owner` adds and the `i`-th slot value of an instance; there are `n` with those of the bases, and the
first one that is set makes room for all. In an instance that is a block of C, the value stands there. -/
def mkMember (owner : Value) (name : String) (i n j : Nat) : BaseIO Value := do
  let slot (v : Value) : M U := do
    match v with
    | .obj c d _ => if ← isSubclassRaw c owner then return d
    | _ => pure ()
    typeError s!"descriptor '{name}' for '{← tpName owner}' objects doesn't apply to a '{← typeName v}' object"
  let read (v : Value) (d : U) : M Value := do
    if v matches .obj _ _ (.owned ..) then if let some x ← (← nativeSlot.get) owner j v none then return x
    return (← rdDict d).slots[i]?.getD .unbound
  let get (v : Value) : M Value := do
    match ← read v (← slot v) with
    | .unbound => noAttr v name
    | x => return x
  let set (v x : Value) : M Unit := do
    let d ← slot v
    if x matches .unbound then if (← read v d) matches .unbound then attrError name
    if v matches .obj _ _ (.owned ..) then if (← (← nativeSlot.get) owner j v (some x)).isSome then return
    modDict d fun d => { d with slots := (if d.slots.size ≤ i then padArr d.slots n else d.slots).set! i x }
  return .desc true (← mkU ({ name, owner, get, set := some set, slot := i + 1 } : DescData))

/-- `mro_implementation`: `c` and the linearisation of its bases. -/
def ownMro (c : Value) (bases : Array Value) : M (Array Value) := do
  if bases.size == 1 then if let .cls b := bases[0]! then return #[c] ++ (← rdCls b).mro
  let mut ls := []
  for h : i in [0:bases.size] do
    if let .cls br := bases[i] then
      let bd ← rdCls br
      if bases.any (isCls bases[i] ·) (i + 1) then typeError s!"duplicate base class {bd.name}"
      ls := ls ++ [bd.mro.toList]
  return #[c] ++ (← c3 (ls ++ [bases.toList])).toArray

/-- Linearisation computed by an `mro` method of the metaclass of `c`. -/
def customMro (c mcls : Value) : M (Option (Array Value)) := do
  if isCls mcls typeT then return none
  let f ← match ← lookupMro mcls "mro" with
    | some (.bi ..) | none => return none
    | some f => pure f
  let l ← match ← call (← bind f c mcls) #[] with
    | .list l => rdList l
    | .tuple l => pure l
    | v => match ← call tupleT #[v] with | .tuple l => pure l | _ => typeError "mro() returned a non-iterable"
  if l.isEmpty then typeError "type MRO must not be empty"
  -- a class that is being made is not among its own bases yet
  let lay ← if isCls (← layoutOf c) c then do layoutOf (← baseOf c) else layoutOf c
  for k in l do
    let .cls _ := k | typeError s!"mro() returned a non-class ('{← typeName k}')"
    if !(← isSubclassRaw lay (← layoutOf k)) && !isCls k c then typeError s!"mro() returned base with unsuitable layout ('{← clsName k}')"
  return some l

/-- `__dict__` descriptor of classes whose instances have attributes. -/
initialize dictDescr : Cell (Value → BaseIO Value × BaseIO Value) ← mkCell fun _ => (pure .none, pure .none)

/-- `repr` of a class. -/
def clsText (c : Value) : BaseIO String := return s!"<class '{← qualName c}'>"
/-- The names that `type.__new__` looks for in the namespace of a class, most of which are seldom there. -/
@[reducible] def clsNames : Array String := #["__slots__", "__new__", "__init_subclass__", "__class_getitem__", "__eq__", "__hash__", "__classcell__", "__classdictcell__",
  "__qualname__", "__module__", "__getattribute__", "__setattr__", "__delattr__", "__del__", "__dict__", "__doc__"]
def clsHashes : ByteArray × UInt64 := nameHashes clsNames
/-- `askStr` for the name `i` of `clsNames`, `seen` being what `whichNames` said of them. -/
@[inline] def askNamed (seen : UInt32) (ns : U) (i : Nat) (n : String) (_ : clsNames[i]? = some n := by rfl) : M Value :=
  if seen &&& (1 <<< i.toUInt32) == 0 then return .unbound else askStr ns n
@[inline] def hasNamed (seen : UInt32) (ns : U) (i : Nat) (n : String) (h : clsNames[i]? = some n := by rfl) : M Bool := do
  return !((← askNamed seen ns i n h) matches .unbound)
/-- Have the instances of this class nothing but attributes: no value of a built-in class, no block of C? -/
def plainCls (c : Value) : BaseIO Bool := do
  let .cls r := c | return false
  (← rdCls r).mro.allM fun k => do
    let .cls k := k | return false
    let d ← rdCls k
    return !d.native && (!d.builtin || (isCls d.layout objectT) || (isCls (Value.cls k) objectT))
/-- `type.__new__(meta, name, bases, ns, **kw)`; `ns` is taken over by the class. -/
def newClass (mcls : Value) (name : String) (bases : Array Value) (ns : U) (kw : Kw) : M Value := do
  let bases := if bases.isEmpty then #[objectT] else bases
  modDict ns ({ · with fwd := some Dict.ofClass })
  let mut cd : ClassData := { name, bases, mro := #[], ns, mixed := bases.size > 1, mcls := if isCls mcls typeT then .unbound else mcls, hasDict := false, hasWeak := false }
  let mut layout := Value.unbound
  -- the base that gives the shape (`best_base`), the first of those that give the same
  let mut best := bases[0]!
  for h : i in [0:bases.size] do
    let b := bases[i]
    let .cls br := b | typeError "bases must be types"
    let bd ← rdCls br
    if bd.mro.isEmpty then typeError s!"Cannot extend an incomplete type '{bd.name}'"
    if bd.final then typeError s!"type '{← if bd.native then pure bd.fullName else qname bd}' is not an acceptable base type"
    cd := { cd with mixed := cd.mixed || bd.mixed, hadNew := cd.hadNew || bd.hadNew, ownEq := cd.ownEq || bd.ownEq, hasGetattribute := cd.hasGetattribute || bd.hasGetattribute, hasGetattr := cd.hasGetattr || bd.hasGetattr, hasSetattr := cd.hasSetattr || bd.hasSetattr
                    seqMap := (if cd.seqMap == 0 then bd.seqMap else cd.seqMap), hasDel := cd.hasDel || bd.hasDel, hasDict := cd.hasDict || bd.hasDict, hasWeak := cd.hasWeak || bd.hasWeak }
    if layout matches .unbound then
      layout := bd.layout
      cd := { cd with nslots := bd.nslots }
    else if ← isSubclassRaw layout bd.layout then pure ()
    else if ← isSubclassRaw bd.layout layout then
      layout := bd.layout
      best := b
      cd := { cd with nslots := bd.nslots }
    else typeError "multiple bases have instance lay-out conflict"
  let .cls bestR := best | typeError "bases must be types"
  let bd ← rdCls bestR
  cd := { cd with tpNew := bd.tpNew, ends := bd.ends }
  let (baseDict, baseWeak) := (bd.hasDict, bd.hasWeak || isVar layout)
  -- `__dict__` and `__weakref__` among the slots; the other bases give them too
  let mut (ownDict, ownWeak) := (false, false)
  -- of an object whose size varies, only the class that gives its shape can have a place for weak references
  if isVar layout then cd := { cd with hasWeak := bd.hasWeak }
  -- C code reads and writes in the instances of the classes that its metaclass makes
  let ofMeta ← if ← plainCls best then
      match mcls with
      | .cls m => (← rdCls m).mro.anyM fun k => do if let .cls k := k then return (← rdCls k).native else return false
      | _ => pure false
    else pure false
  cd := { cd with inC := bd.native || bd.inC || ofMeta, hasDel := cd.hasDel || ofMeta, hasSetattr := cd.hasSetattr || ofMeta }
  let mut members := #[]
  let seen ← whichNames ns clsHashes.1 clsHashes.2
  match ← askNamed seen ns 0 "__slots__" with
  | .unbound =>
    (ownDict, ownWeak) := (!baseDict, !baseWeak)
    cd := { cd with hasDict := true, hasWeak := cd.hasWeak || !(isVar layout) }
  | s =>
    let raw ← match s.prim with
      | .str x | .wide x => pure #[mkText x]
      | .tuple a => pure a
      | .list r => rdList r
      | .dict r => pure (← rdDict r).keys
      | _ => match ← call tupleT #[s] with | .tuple a => pure a | _ => pure #[]
    -- all names are looked at before the first is compared with what the class has
    let mut names := #[]
    for n in raw do
      if isVar layout then typeError s!"nonempty __slots__ not supported for subtype of '{← clsName best}'"
      let some n := n.prim.text? | typeError s!"__slots__ items must be strings, not '{← typeName n}'"
      if n == "__dict__" then
        if baseDict || ownDict then typeError "__dict__ slot disallowed: we already got one"
        ownDict := true
        cd := { cd with hasDict := true }
      else if n == "__weakref__" then
        if baseWeak || ownWeak then typeError "__weakref__ slot disallowed: we already got one"
        ownWeak := true
        cd := { cd with hasWeak := true }
      else
        if !isIdent n then typeError "__slots__ must be identifiers"
        names := names.push n
    for n in names do
        let n := mangleName name n
        if n != "__qualname__" && n != "__classcell__" && n != "__classdictcell__" then if ← hasStr ns n then valueError s!"'{n}' in __slots__ conflicts with class variable"
        if !members.contains n then members := members.push n
  members := members.qsort (· < ·)
  -- these are implicitly static / class methods
  if let f@(.func _) ← askNamed seen ns 1 "__new__" then putStr ns "__new__" (← mkObj staticT (.staticm (← mkU f)))
  if let f@(.func _) ← askNamed seen ns 2 "__init_subclass__" then putStr ns "__init_subclass__" (← mkObj classmT (.classm (← mkU f)))
  if let f@(.func _) ← askNamed seen ns 3 "__class_getitem__" then putStr ns "__class_getitem__" (← mkObj classmT (.classm (← mkU f)))
  let (equal, hashed) := (← hasNamed seen ns 4 "__eq__", ← hasNamed seen ns 5 "__hash__")
  if equal then
    cd := { cd with ownEq := true }
  let classcell ← askNamed seen ns 6 "__classcell__"
  if !(classcell matches .unbound) then discard <| dropStr ns "__classcell__"
  let dictcell ← askNamed seen ns 7 "__classdictcell__"
  if !(dictcell matches .unbound) then discard <| dropStr ns "__classdictcell__"
  let r ← mkU cd
  clsGrew
  let c := Value.cls r
  match ← askNamed seen ns 8 "__qualname__" with
  | .unbound => pure ()
  | q => match q.prim with
    | .str q | .wide q => do
      discard <| dropStr ns "__qualname__"
      modCls r ({ · with qual := q })
    | _ => typeError s!"type __qualname__ must be a str, not {← typeName q}"
  if !(← hasNamed seen ns 9 "__module__") then
    if let some f ← curFrame.get then
      match ← askStr f.globals "__name__" with
      | .unbound => pure ()
      | m => putStr ns "__module__" m
  let (ga, sa, de) := (← hasNamed seen ns 10 "__getattribute__", (← hasNamed seen ns 11 "__setattr__") || (← hasNamed seen ns 12 "__delattr__"), ← hasNamed seen ns 13 "__del__")
  let last := ((← rdDict ns).getStr? "__getattr__").isSome
  modCls r fun cd => { cd with
    layout := if members.isEmpty && !(layout matches .unbound) then layout else c
    nslots := cd.nslots + members.size
    members
    hasGetattribute := cd.hasGetattribute || ga
    hasGetattr := cd.hasGetattr || last
    hasSetattr := cd.hasSetattr || sa
    hasDel := cd.hasDel || de }
  for h : i in [0:members.size] do putStr ns members[i] (← mkMember c members[i] (cd.nslots + i) (cd.nslots + members.size) i)
  -- a slot may have one of the names that follow
  let seen := if members.isEmpty then seen else 0xFFFFFFFF
  let (dd, wd) := (← dictDescr.get) c
  if cd.hasDict && !baseDict then if !(← hasNamed seen ns 14 "__dict__") then putStr ns "__dict__" (← dd)
  if cd.hasWeak && !baseWeak then putStr ns "__weakref__" (← wd)
  if !(← hasNamed seen ns 15 "__doc__") then putStr ns "__doc__" .none
  if !(classcell matches .unbound) then match cell? classcell with
    | some u => (u.ref Value).set c
    | none => typeError s!"__classcell__ must be a nonlocal cell, not {← clsText (← typeOfM classcell)}"
  if !(dictcell matches .unbound) then match cell? dictcell with
    -- from now on what the class has: no more the mapping of `__prepare__`
    | some u => (u.ref Value).set (.dict ns)
    | none => typeError s!"__classdictcell__ must be a nonlocal cell, not {← clsText (← typeOfM dictcell)}"
  let mro ← match ← customMro c mcls with
    | some l => pure l
    | none => ownMro c bases
  modCls r fun cd => { cd with mro }
  if equal && !hashed then putStr ns "__hash__" .none
  clsGrew
  let key ← guardKey c
  -- every class is a cycle, and takes the place of ten small objects
  for _ in [0:10] do Gc.tick 0
  for b in bases do
    if let .cls br := b then
      let subs ← tidySubs (← (br.ref ClassData).modifyGet fun bd => (bd.subs, { bd with subs := #[] }))
      modCls br ({ · with subs := subs.push (r.raw, key) })
  -- an entry in the table marks the class as alive
  weakTab.modify fun t => if t.contains key then t else t.insert key #[]
  for (k, v) in (← rdDict ns).items do
    if let .obj vc _ _ := v then
      if let some f ← lookupMro vc "__set_name__" then
        try discard <| call (← bind f v vc) #[c, k]
        catch e =>
          if let some kn := k.prim.text? then
            if let .exc _ := e.prim then
              if let .obj _ ed _ := e then
                let note := mkText s!"Error calling __set_name__ on '{← typeName v}' instance '{kn}' in '{name}'"
                match (← rdDict ed).getStr? "__notes__" with
                | some (.list l) => (l.ref (Array Value)).modify (·.push note)
                | _ => modDict ed (·.setStr "__notes__" (← mkList #[note]))
          throw e
  if !((← rdCls r).mro.any (isCls c ·)) then typeError "super(type, obj): obj must be an instance or subtype of type"
  if let some f ← superAttr c c c "__init_subclass__" then discard <| callKw f #[] kw
  return c
where
  qname (bd : ClassData) : BaseIO String := do
    match (← rdDict bd.ns).getStr? "__module__" with
    | some (.str m) | some (.wide m) => return if m == "builtins" then bd.name else m ++ "." ++ bd.name
    | _ => return if bd.builtin && bd.module != "builtins" then bd.module ++ "." ++ bd.name else bd.name
  isVar (l : Value) : Bool := [intT, boolT, bytesT, tupleT, typeT].any (isCls l ·)
  isIdent (s : String) : Bool := match s.toList with
    | [] => false
    | c :: r => (c.isAlpha || c == '_' || c.toNat ≥ 0xAA) && r.all fun c => c.isAlphanum || c == '_' || c.toNat ≥ 0xAA

/-- Has an instance of a Python class with a finalizer been made? -/
initialize anyDel : Cell Bool ← mkCell false

/-- What an object refers to directly, except for what native iterators and opaque states hold. -/
def referents (v : Value) : BaseIO (Array Value) := do
  let dict (r : U) : BaseIO (Array Value) := return (← rdDict r).items.foldl (fun a (k, x) => (a.push k).push x) #[]
  let plain (v : Value) : BaseIO (Array Value) := do
    match v with
    | .list r => rdList r
    | .tuple t => return t
    | .dict r => dict r
    | .module r => return #[.dict r]
    | .set r | .fset r => return (← rdSet r).tab.filterMap fun e => if e.k matches .unbound | .dummy then none else some e.k
    | .slice a b c => return #[a, b, c]
    | .meth a b _ => return if b matches .bi _ 0 _ | .bi _ 1 _ | .bi _ 2 _ | .bi _ 3 _ then #[a] else #[boundFn b, a]
    | .mproxy a => return #[a]
    | .cell r | .staticm r | .classm r => return #[← (r.ref Value).get]
    | .cls r => do
      let d ← rdCls r
      return d.bases.push (.dict d.ns)
    | .func r => do
      let f ← rdFunc r
      return f.defaults ++ f.caps ++ #[f.kwDefaults, ← globalsOf f.globals f.builtins, .dict (← funcDict r), f.code.self]
    | .gen _ r => do
      -- as in CPython, a running frame does not show what it holds
      let st ← (r.ref GenState).get
      if st.status matches .running then return #[] else st.frame.locals.get
    | _ => return #[]
  -- a cell seen from Python has no attributes
  if let some u := cell? v then return ← plain (.cell u)
  match v with
  | .obj c d _ =>
    let x ← rdDict d
    return #[c] ++ (← plain v.prim) ++ x.slots ++ (← dict (x.fwd.getD d))
  | v => plain v

/-- What the `tp_traverse` of an object of C code shows, given its block, in its order; its class too if it shows that. -/
initialize blockRefs : Cell (USize → BaseIO (Array Value)) ← mkCell fun _ => pure #[]
/-- Is this object of C followed by the collector? None: it is not one that C code gives to the collector or takes back. -/
initialize nativeTracked : Cell (Value → BaseIO (Option Bool)) ← mkCell fun _ => pure none
/-- The objects that C code gave to the collector. -/
initialize blocksOfC : Cell (BaseIO (Array Value)) ← mkCell (pure #[])
/-- `referents`, for `gc.get_referents` and `gc.get_referrers`. -/
partial def allReferents (v : Value) : BaseIO (Array Value) := do
  let r ← referents v
  let iter (u : U) : BaseIO (Array Value) := do
    match ← (u.ref Iter).get with
    | .done | .str .. | .range .. => return #[]  -- one form: an iterator
    | .arr a _ => return #[.tuple a]
    | .list l _ | .revList l _ => return #[.list l]
    | .dict _ d .. => return #[.dict d]
    | .set s .. => return #[.set s]
    | .revSeq o .. | .getitem o _ | .held o _ | .coro o => return #[o]
    | .map f its => return its.push f
    | .filter f it => return #[f, it]
    | .zip its _ last => return #[.tuple its, .tuple (← last.get)]
    | .enum it _ last => return #[it, .tuple (← last.get)]
    | .call f s => return #[f, s]
    | .agen g _ v => return #[g, v]
    | .fn _ s | .via _ s => s.get
  match v with
  | .iter _ u =>
    -- the types of `itertools` are made at run time: their objects hold them
    let c := typeOf v
    let own ← match c with | .cls r => pure ((← rdCls r).module == "itertools") | _ => pure false
    return (if own then #[c] else #[]) ++ (← iter u)
  | .dview _ d => return #[.dict d]
  | .super c s t => return if s matches .none then #[c] else #[s, c, t]
  | .obj _ _ (.super ..) => return match ← superOf v with | some (c, s, t) => if s matches .none then #[c] else #[s, c, t] | none => r
  | .obj _ _ (.iter _ u) => return r ++ (← iter u)
  | .obj _ _ (.prop u) =>
    let p ← (u.ref PropData).get
    return r ++ #[p.get, p.set, p.del, p.doc].filter fun x => !(x matches .none)
  | .obj c _ (.owned g _) =>
    let b ← g.block
    if b == 0 then return r
    -- `r` has the class already
    return r ++ (← (← blockRefs.get) b).filter fun x => match x, c with | .cls a, .cls b => a.addr != b.addr | _, _ => true
  | _ => return r

/-- Identity of a container, 0 for what refers to nothing, `none` for one rebuilt at each use. -/
def heapKey : Value → Option USize
  | .list r | .dict r | .set r | .fset r | .cell r | .staticm r | .classm r | .cls r | .func r | .gen _ r => some r.addr
  -- a module and its dictionary share their storage
  | .module r => some (r.addr + 1)
  | .obj _ d _ => some d.addr
  | .tuple _ | .slice .. | .meth .. | .mproxy _ => none
  | _ => some 0

/-- What `referents` leaves out, for `reach`: exceptions, tracebacks and the variables of their frames. -/
def raisedRefs (v : Value) : BaseIO (Array Value) := do
  match v.prim with
  | .exc r => do
    let d ← rdExc r
    return d.args ++ #[d.cause, d.context, d.tb].filter fun x => !(x matches .none | .unbound)
  | .opq u =>
    let .obj c .. := v | return #[]
    if isCls c tracebackT then
      let d ← (u.ref TbData).get
      return (← d.frame.locals.get).push d.next
    if isCls c frameT then (← (u.ref Frame).get).locals.get else return #[]
  | _ => return #[]

/-- Call `f` for everything that can be reached from `roots`, them included, breadth first. The dictionaries whose storage is in `shut` are not entered. Also returns the
keys of what was met (`heapKey`), to be freed by the caller, and whether all was: there may be no memory for this. -/
@[specialize] def reach (roots : Array Value) (f : Value → BaseIO Unit) (shut : Std.HashSet USize := {}) (weak := true) : BaseIO (Gc.Keys × Bool) := do
  let seen ← Gc.Keys.new
  let mut all := true
  -- what waits, in pieces: one array for the whole heap may not find its place
  let mut todo := #[roots]
  let mut last := #[]
  let mut i := 0
  while i < todo.size || !last.isEmpty do
    if i == todo.size then
      todo := #[last]
      last := #[]
      i := 0
    let part := todo[i]!
    todo := todo.set! i #[]
    i := i + 1
    for v in part do
      -- also what only a native frame holds, as the module locks of `importlib`
      if weak then if let .weak w := v.prim then if let some x ← weakGet (← (w.ref WeakData).get) then last := last.push x
      if let .dict r := v then if shut.contains r.addr then continue
      if let some k := heapKey v then
        if k == 0 then continue
        match ← seen.add k with
        | some true => pure ()
        | some false => continue
        | none => all := false; continue
      f v
      for x in (← referents v) ++ (← raisedRefs v) do
        if let some k := heapKey x then if ← if k == 0 then pure (!weak || !(x.prim matches .weak _)) else seen.has k then continue
        last := last.push x
        if last.size == 4096 then
          todo := todo.push last
          last := #[]
  return (seen, all)

/-- Everything that can be reached from `roots`, them included. -/
def reachable (roots : Array Value) : BaseIO (Array Value) := do
  let out ← mkCell #[]
  let (seen, _) ← reach roots fun v => out.modify (·.push v)
  seen.free
  out.get

/-- Hooks installed by `sys.addaudithook`. -/
initialize auditHooks : Cell (Array Value) ← mkCell #[]
/-- Whether there is anyone to tell about audit events. -/
initialize audited : Cell Bool ← mkCell false
/-- Tell the audit hooks of an event (set by the `sys` module). -/
initialize tellHook : Cell (String → Array Value → M Unit) ← mkCell fun _ _ => pure ()
@[inline] def audit (event : String) (args : Array Value) : M Unit := do
  if ← audited.get then (← tellHook.get) event args

/-- New instance of `c` with an empty dict, tracked if the class has a finalizer. -/
def newObj (c prim : Value) : M Value := do
  let .cls r := c | mkObj c prim
  let cd ← rdCls r
  let attrs ← if cd.nslots > 0 && !cd.builtin && (prim matches .unbound) then newSlotsOf r cd.nslots else newAttrsOf r
  if cd.hasDel then
    if let some v ← (← nativeNew.get) c prim then return v
    if !(← rdCls r).builtin then anyDel.set true; beOrderly
    -- the owner refers to the attributes, so they outlive the instance
    return .obj c attrs (.owned (← mkOwner (← mkU (Value.obj c attrs prim))) prim)
  return .obj c attrs prim

end LeanPython.VM
