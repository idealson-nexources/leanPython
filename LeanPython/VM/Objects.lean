/- `object`, `type`, functions, descriptors, generators, frames, tracebacks, code objects, weak references. -/
import LeanPython.VM.Types
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

def stopIter {α : Type} (r : Value) : M α := do
  throw (← stopWith r)
/-- The end of a generator: with a value, `_PyGen_SetStopIterationValue` gives the exception no context. -/
def stopGen {α : Type} (r : Value) : M α := do
  let e ← stopWith r
  if !(r matches .none) then outOfContext e
  throw e

-- ============================================================
-- object
-- ============================================================

/-- The class of an object was set: `Py_TYPE` of what C has of it follows (`Capi/Type.lean`). -/
initialize classSet : Cell (Value → Value → M Unit) ← mkCell fun _ _ => pure ()

def defaultRepr (v : Value) : M String := do
  return s!"<{← qualName (← typeOfM v)} object at {← idText v}>"

/-- Docstrings and signatures of CPython's built-in objects (see `tools/docs.py`): name, signature, text. -/
def docsText : String := include_str "docs.txt"
@[extern c inline "({\n%:ifndef __APPLE__\n extern void* memrchr(const void*, int, size_t);\n%:endif\n \
  const char* p_ = lean_string_cstr(#1); const char* k_ = lean_string_cstr(#2); size_t m_ = lean_string_size(#2) - 1; \
  const char *lo_ = p_, *hi_ = p_ + lean_string_size(#1) - 1, *end_ = hi_, *r_ = p_, *z_ = p_; \
  while (lo_ < hi_) { \
    const char* mid_ = lo_ + (hi_ - lo_) / 2; \
    const char* s_;\n%:ifdef __APPLE__\n for (s_ = mid_; s_ > lo_ && s_[-1] != 1; s_--) {}\n%:else\n s_ = (const char*)memrchr(lo_, 1, mid_ - lo_); s_ = s_ ? s_ + 1 : lo_;\n%:endif\n \
    const char* q_ = (const char*)__builtin_memchr(s_, 2, end_ - s_); size_t n_ = q_ - s_; \
    int c_ = __builtin_memcmp(s_, k_, n_ < m_ ? n_ : m_); if (c_ == 0) c_ = n_ < m_ ? -1 : n_ > m_; \
    const char* e_ = (const char*)__builtin_memchr(q_, 1, end_ - q_); if (!e_) e_ = end_; \
    if (c_ == 0) { r_ = q_ + 1; z_ = (const char*)__builtin_memchr(r_, 2, e_ - r_); if (!#3) { r_ = z_ + 1; z_ = e_; } break; } \
    if (c_ < 0) lo_ = e_ < end_ ? e_ + 1 : end_; else hi_ = s_; } \
  lean_mk_string_from_bytes(r_, z_ - r_); })"]
private opaque docField (text key : @& String) (sig : Bool) : String
/-- The signature or the text of an entry, looked for by halves: `docs.py` sorts the names. Empty without one. -/
@[noinline] def docEntry (key : String) (sig : Bool) : String := docField docsText key sig
/-- `module.name` of a built-in class. -/
def docKey (c : Value) : BaseIO String := do
  let .cls r := c | return ""
  let cd ← rdCls r
  let m := match (← rdDict cd.ns).getStr? "__module__" with | some (.str m) | some (.wide m) => m | _ => if cd.name == "TypeAliasType" then "typing" else cd.module
  return m ++ "." ++ cd.name
/-- `docs.py` writes one character for a text that is empty (3), and for what has none though the same name in a base has one (4). -/
def docText (d : String) : Value := if d.isEmpty || d == "\x04" then .none else mkText (if d == "\x03" then "" else d)
def docOf (key : String) : Value := docText (docEntry key false)
/-- The entry of a class: its key has a suffix when a function of the module has the same name. -/
def classEntry (c : Value) (sig : Bool) : BaseIO String := do
  let k ← docKey c
  let own := k ++ " class"
  return docEntry (if docEntry own false != "" || docEntry own true != "" then own else k) sig
def docOfClass (c : Value) : BaseIO Value := return docText (← classEntry c false)
/-- The text or the signature of a function of a class. A function that CPython does not have there, because its class inherits it, has those of the base. -/
def docIn (c : Value) (name : String) (sig : Bool) : BaseIO String := do
  let .cls r := c | return ""
  for b in #[c] ++ ((← rdCls r).mro.filter (!isCls c ·)) do
    let k := (← docKey b) ++ "." ++ name
    let (d, s) := (docEntry k false, docEntry k true)
    if !(d.isEmpty && s.isEmpty) then return if sig then s else d
  return ""

/-- Names found through the classes of an MRO, as `type.__dir__` collects them. -/
partial def classDir (c : Value) (d : Dict) : M Dict := do
  let mut d := d
  if let .cls r := c then
    for (k, _) in (← rdDict (← rdCls r).ns).items do d ← dictSet d k .none
    for b in (← rdCls r).bases do d ← classDir b d
  return d

/-- A built-in function as the current frame sees it (`_PyEval_GetBuiltin`). -/
def builtinHere (n : String) : M Value := do
  match ← builtinOf (match ← curFrame.get with | some f => f.builtins | none => builtinsD) n with
  | .unbound => attrError n
  | f => return f

def codeOf (v : Value) : M Code := do
  match v with
  | .obj c _ (.opq u) => if isCls c codeT then do let k ← (u.ref Code).get; return .mk k.info k.body_ v else typeError "expected a code object"
  | _ => typeError s!"expected a code object, got {← typeName v}"

/-- `copyreg._slotnames`, `copyreg.__newobj__`… -/
def fromCopyreg (n : String) : M Value := do getattr (← importModule "copyreg") n

/-- Unimplemented abstract methods, sorted. -/
def abstractNames (c : Value) : M (Array String) := do
  match ← lookupMro c "__abstractmethods__" with
  | some s => (← sortV (← toArr s) .none false).filterMapM fun | .str s | .wide s => return some s | _ => return none
  | none => return #[]

/-- Sizes of the instances of built-in types in CPython on 64 bits: fixed part, then per item; `(16, 0)` when missing. -/
def typeSizes : Std.HashMap String (Nat × Nat) := .ofList [
  ("bool", 24, 4), ("memoryview", 144, 8), ("bytearray", 56, 0), ("bytes", 33, 1), ("classmethod", 32, 0), ("complex", 32, 0), ("dict", 48, 0),
  ("enumerate", 56, 0), ("filter", 32, 0), ("float", 24, 0), ("frozenset", 200, 0), ("property", 64, 0), ("int", 24, 4), ("list", 40, 0),
  ("map", 32, 0), ("range", 48, 0), ("reversed", 32, 0), ("set", 200, 0), ("slice", 40, 0), ("staticmethod", 32, 0), ("str", 64, 0), ("super", 40, 0),
  ("tuple", 24, 8), ("type", 920, 40), ("zip", 48, 0), ("function", 144, 0), ("code", 192, 2), ("mappingproxy", 24, 0), ("SimpleNamespace", 24, 0),
  ("cell", 24, 0), ("generator", 144, 8), ("coroutine", 144, 8), ("async_generator", 144, 8), ("method", 48, 0), ("builtin_function_or_method", 56, 0),
  ("wrapper_descriptor", 56, 0), ("method-wrapper", 32, 0), ("method_descriptor", 56, 0), ("classmethod_descriptor", 56, 0), ("module", 56, 0),
  ("traceback", 40, 0), ("frame", 120, 8), ("getset_descriptor", 48, 0), ("member_descriptor", 48, 0), ("GenericAlias", 64, 0), ("UnionType", 32, 0),
  ("OrderedDict", 112, 0), ("EncodingMap", 64, 0), ("Element", 56, 0), ("_deque_iterator", 56, 0), ("_deque_reverse_iterator", 56, 0), ("Random", 2520, 0), ("ReferenceType", 64, 0), ("CallableProxyType", 64, 0), ("ProxyType", 64, 0), ("date", 32, 0), ("datetime", 48, 0),
  ("time", 40, 0), ("timedelta", 40, 0), ("timezone", 32, 0), ("Decimal", 104, 0), ("Context", 96, 0), ("list_iterator", 32, 0),
  ("tuple_iterator", 32, 0), ("str_ascii_iterator", 32, 0), ("dict_keyiterator", 56, 0), ("dict_itemiterator", 56, 0), ("dict_valueiterator", 56, 0),
  ("set_iterator", 48, 0), ("bytes_iterator", 32, 0), ("range_iterator", 40, 0), ("longrange_iterator", 40, 0), ("dict_keys", 24, 0),
  ("dict_items", 24, 0), ("dict_values", 24, 0), ("callable_iterator", 32, 0), ("list_reverseiterator", 32, 0),
  ("blake2b", 448, 0), ("blake2s", 240, 0), ("BZ2Compressor", 112, 0), ("BZ2Decompressor", 152, 0), ("Dialect", 48, 0), ("reader", 88, 0),
  ("writer", 72, 0), ("_element_iterator", 64, 0), ("HASH", 32, 0), ("HASHXOF", 32, 0), ("HMAC", 32, 0), ("Encoder", 80, 0), ("Scanner", 72, 0),
  ("LZMACompressor", 192, 0), ("LZMADecompressor", 224, 0), ("Pickler", 152, 0), ("PicklerMemoProxy", 24, 0), ("Unpickler", 272, 0),
  ("UnpicklerMemoProxy", 24, 0), ("SimpleQueue", 56, 0), ("SHA224Type", 40, 0), ("SHA256Type", 40, 0), ("SHA384Type", 40, 0), ("SHA512Type", 40, 0),
  ("mmap", 80, 0), ("xmlparser", 88, 0), ("TreeBuilder", 168, 0), ("XMLParser", 136, 0), ("Compress", 168, 0), ("Decompress", 168, 0),
  ("_ZlibDecompressor", 184, 0), ("Blob", 48, 0), ("Connection", 224, 0), ("Cursor", 104, 0), ("PrepareProtocol", 16, 0), ("Row", 32, 0),
  ("Statement", 32, 0)]
/-- Those of `typeSizes` outside `builtins` that the collector of CPython visits. -/
def gcTypes : Std.HashSet String := .ofList [
  "Dialect", "reader", "writer", "_element_iterator", "Encoder", "Scanner", "Pickler", "PicklerMemoProxy", "Unpickler", "UnpicklerMemoProxy", "SimpleQueue", "SHA224Type", "SHA256Type", "SHA384Type", "SHA512Type", "mmap",
  "xmlparser", "Element", "TreeBuilder", "XMLParser", "Blob", "Connection", "Cursor", "PrepareProtocol", "Row", "Statement"]

/-- `(__basicsize__, __itemsize__)` as CPython would compute them. -/
partial def sizesOf (c : Value) : M (Nat × Nat) := do
  let .cls r := c | return (16, 0)
  let cd ← rdCls r
  if cd.builtin then
    if let some s := typeSizes[cd.name]? then return s
    -- the table made for the C API knows the other classes
    let ask (n : String) : M Nat := return match ← (← nativeAttr.get) n c with | some (.int n) => n.toNat | _ => 0
    return (max 16 (← ask "__basicsize__"), ← ask "__itemsize__")
  let mut b := (16, 0)
  -- slots within the size of the base: `defaultdict` keeps its factory in one
  let mut within := 0
  let mut k ← baseOf c
  repeat
    let .cls kr := k | break
    let kd ← rdCls kr
    if kd.builtin then
      b ← sizesOf k
      within := kd.nslots
      break
    -- a metaclass written in C
    if kd.native then if let some (.int n) ← (← nativeAttr.get) "__basicsize__" k then
      b := (n.toNat, match ← (← nativeAttr.get) "__itemsize__" k with | some (.int n) => n.toNat | _ => 0)
      break
    k ← baseOf k
  return (b.1 + 8 * (cd.nslots - within), b.2)

/-- Where instances keep their `__dict__` or their weak references: in front of them if this is less than 0, unless a class written in C, whose
place its subclasses keep, says otherwise. -/
def offsetIn (name : String) (has : ClassData → Bool) (front : Int) (c : Value) : M Int := do
  if let some (.int x) ← (← nativeAttr.get) name c then return x
  let .cls r := c | return 0
  let cd ← rdCls r
  if !has cd then return 0
  if !cd.builtin then
    for b in cd.mro do
      if let .cls q := b then if (← rdCls q).builtin then
        if let some (.int x) ← (← nativeAttr.get) name b then if x > 0 then return x
  return front
def dictOffset : Value → M Int := offsetIn "__dictoffset__" (·.hasDict) (-1)
def weakOffset : Value → M Int := offsetIn "__weakrefoffset__" (·.hasWeak) (-32)

/-- The first class written in C along the MRO, but `object`. -/
def nativeBase (c : Value) : BaseIO (Option Value) := do
  let .cls r := c | return none
  for k in (← rdCls r).mro do
    if let .cls kr := k then
      let kd ← rdCls kr
      if (kd.builtin || kd.native) && !isCls k objectT then return some k
  return none
/-- `(tp_basicsize, tp_itemsize)` of the class `c`, whose first base in C is `k`. One of ours that nobody gave a size counts as big. -/
def sizesIn (c k : Value) : M (Nat × Nat) := do
  let ask (n : String) : M (Option Nat) := return match ← (← nativeAttr.get) n c with | some (.int n) => some n.toNat | _ => none
  if let some n ← ask "__basicsize__" then return (n, (← ask "__itemsize__").getD 0)
  if let .cls r := k then
    let d ← rdCls r
    if d.builtin && !typeSizes.contains d.name then if ((← (← nativeAttr.get) "__basicsize__" k)).isNone then return (1000, 0)
  sizesOf c

/-- `object.__getstate__`; `required` refuses objects that hold more than attributes and slots: what the size of their class says in CPython. -/
def getState (v : Value) (required : Bool) : M Value := do
  let c ← typeOfM v
  let mut state := Value.none
  if let .obj .. := v then
    if let some d ← dictOf? v then
      if (← rdDict d).live > 0 then
        if let some x ← tryAttr v "__dict__" then state := x
  let names ← match c with | .cls r => if !(← rdCls r).builtin then toArr (← call (← fromCopyreg "_slotnames") #[c]) else pure #[] | _ => pure #[]
  if required then if let some k ← nativeBase c then
    let size ← sizesIn c k
    if size.2 != 0 then typeError s!"cannot pickle {← typeName v} objects"
    let place (n : Int) : Nat := if n > 0 then 8 else 0
    if size.1 > 16 + place (← dictOffset c) + place (← weakOffset c) + 8 * names.size then
      typeError s!"cannot pickle {strRepr (← typeName v)} object"
  let mut slots := Dict.empty
  for n in names do
    if let some n := n.prim.text? then if let some x ← tryAttr v n then slots := slots.setStr n x
  if slots.live > 0 then return .tuple #[state, .dict (← mkU slots)]
  return state

/-- `_PyObject_GetState`: what `v.__getstate__()` answers. -/
def askState (v : Value) (required := false) : M Value := do
  let getter ← getattr v "__getstate__"
  let own ← match getter with | .meth s f _ => (if (← s.is v) then isObjectFn f "__getstate__" else pure false) | _ => pure false
  if own then getState v required else call getter #[]

def reduceNew (v : Value) : M Value := do
  let c ← typeOfM v
  let closed ← match c with | .cls r => (·.noNew) <$> rdCls r | _ => pure false
  if ← if closed then pure true else (·.isNone) <$> lookupMro c "__new__" then typeError s!"cannot pickle {strRepr (← typeName v)} object"
  let mut args := none
  let mut kwargs := Value.none
  match ← special v "__getnewargs_ex__" with
  | some f =>
    match ← call f #[v] with
    | .tuple #[a, k] =>
      if !(a.prim matches .tuple _) then typeError s!"first item of the tuple returned by __getnewargs_ex__ must be a tuple, not '{← typeName a}'"
      if !(k.prim matches .dict _) then typeError s!"second item of the tuple returned by __getnewargs_ex__ must be a dict, not '{← typeName k}'"
      args := some (← toArr a)
      kwargs := k
    | .tuple a => valueError s!"__getnewargs_ex__ should return a tuple of length 2, not {a.size}"
    | r => typeError s!"__getnewargs_ex__ should return a tuple, not '{← typeName r}'"
  | none => if let some f ← special v "__getnewargs__" then
      match (← call f #[v]).prim with
      | .tuple a => args := some a
      | r => typeError s!"__getnewargs__ should return a tuple, not '{← typeName r}'"
  let isL := v.prim matches .list _
  let isD := v.prim matches .dict _
  let state ← askState v (args.isNone && !isL && !isD)
  let li ← if isL then getIter v else pure .none
  let di ← if isD then do getIter (← callMeth v "items" #[]) else pure .none
  let hasKw := match kwargs with | .none => false | _ => true
  let nKw ← if hasKw then pyLen kwargs else pure 0
  if nKw > 0 then
    return .tuple #[← fromCopyreg "__newobj_ex__", .tuple #[c, .tuple (args.getD #[]), kwargs], state, li, di]
  return .tuple #[← fromCopyreg "__newobj__", .tuple (#[c] ++ args.getD #[]), state, li, di]

/-- Size in CPython of the table of a dict filled item by item, and its number of slots. -/
def tableSize (d : Dict) : Nat × Nat := Id.run do
  let n := d.live
  if n == 0 then return (0, 0)
  let mut size := 8
  while size * 2 / 3 < n do
    let used := size * 2 / 3
    while size < used * 3 do size := size * 2
  let index := if size ≤ 128 then 1 else if size ≤ 32768 then 2 else 4
  let text := d.allKeys fun k => k matches .str _ | .wide _
  return (32 + size * index + size * 2 / 3 * (if text then 16 else 24), size)
/-- Does the collector follow the instances of `c`? What is allocated by it is freed by another `tp_free`. -/
def followed (c : Value) : M Bool := do
  let .cls r := c | return false
  let d ← rdCls r
  if d.native then if let some (.int f) ← (← nativeAttr.get) "__flags__" c then return f.toNat &&& 0x4000 != 0
  if !d.builtin || d.name == "Generic" then return true
  return if d.module == "builtins" then !["object", "int", "bool", "float", "complex", "str", "bytes", "bytearray", "range", "NoneType", "ellipsis"].contains d.name else gcTypes.contains d.name
/-- `compatible_with_tp_base`, again and again: the highest base that has the very layout of `c`. -/
partial def sameAs (c : Value) : M Value := do
  let .cls r := c | return c
  let d ← rdCls r
  if d.builtin || !d.native && isCls d.layout c then return c
  let b@(.cls br) ← baseOf c | return c
  let bd ← rdCls br
  if d.native then
    if ((← (← nativeAttr.get) "own tp_dealloc" c)).isSome then return c
    if (← sizesIn c c) != (← sizesIn b b) || (← dictOffset c) != (← dictOffset b) || (← weakOffset c) != (← weakOffset b) || (← followed c) != (← followed b) then return c
  else if d.hasDict != bd.hasDict || d.hasWeak != bd.hasWeak || !(← followed b) then return c
  sameAs b
/-- `compatible_for_assignment`: may `new` stand where the class or base `old` stood? -/
def fitting (old new : Value) (what : String) : M Unit := do
  let differs (t : String) : M Unit := do typeError s!"{what} assignment: '{← tpName new}' {t} differs from '{← tpName old}'"
  if (← followed old) != (← followed new) then differs "deallocator"
  let (x, y) := (← sameAs old, ← sameAs new)
  if !isCls x y then
    let (.cls xr, .cls yr) := (x, y) | differs "object layout"
    let (xd, yd) := (← rdCls xr, ← rdCls yr)
    if xd.builtin || yd.builtin || xd.native || yd.native || xd.members != yd.members || !isCls (← baseOf x) (← baseOf y) then differs "object layout"
  -- the words before the object
  let before (c : Value) : M (Bool × Bool) := return ((← dictOffset c) == -1, (← weakOffset c) == -32)
  if (← before old) != (← before new) then differs "object layout"
/-- `best_base`: the one that gives its layout to a class with these bases. -/
def bestBase (bs : Array Value) : M Value := do
  let mut best := bs[0]!
  for h : i in [0:bs.size] do
    let b := bs[i]
    let .cls br := b | typeError "bases must be types"
    if (← rdCls br).final then typeError s!"type '{← tpName b}' is not an acceptable base type"
    if i > 0 then
      let (x, y) := (← layoutOf best, ← layoutOf b)
      if ← isSubclassRaw x y then pure ()
      else if ← isSubclassRaw y x then best := b
      else typeError "multiple bases have instance lay-out conflict"
  return best

def initObject : BaseIO Unit := do
  regNewRaw objectT fun a kw => do
    let some c := a[0]? | typeError "object.__new__(): not enough arguments"
    let .cls r := c | typeError s!"object.__new__(X): X is not a type object ({← typeName c})"
    let cd ← rdCls r
    if cd.noNew then notSafe objectT c
    if cd.hasDel then if (← mine newFromC).isNone then if ((← (← nativeAttr.get) "no tp_new" c)).isSome then
      typeError s!"object.__new__({← tpName c}) is not safe, use {← tpName c}.__new__()"
    let l ← coreOf c
    if let .cls lr := l then
      let ld ← rdCls lr
      if (ld.builtin || ld.native) && !isCls l objectT then if let some n ← lookupMro l "__new__" then
        if !(← isObjectFn n "__new__") then if !(← wasFromC) then checkNew objectT c
    if a.size > 1 || !kw.isEmpty then
      if let some n ← lookupMro c "__new__" then
        if !(← isObjectFn n "__new__") || (← pyNew c) then typeError "object.__new__() takes exactly one argument (the type to instantiate)"
      if let some i ← lookupMro c "__init__" then
        if ← isObjectFn i "__init__" then typeError s!"{← tpName c}() takes no arguments"
    if !(cd.tpNew matches .unbound) then return ← callKw cd.tpNew a kw
    if cd.abstract then
      let ns ← abstractNames c
      if ns.size > 0 then
        typeError s!"Can't instantiate abstract class {cd.name} without an implementation for abstract method{if ns.size == 1 then "" else "s"} {", ".intercalate (ns.toList.map fun n => s!"'{n}'")}"
    newObj c .unbound
  reg objectT "__init__" fun a kw => do
    if a.size > 1 || !kw.isEmpty then
      let c ← typeOfM a[0]!
      if let some i ← lookupMro c "__init__" then
        if !(← isObjectFn i "__init__") then typeError "object.__init__() takes exactly one argument (the instance to initialize)"
      if let some n ← lookupMro c "__new__" then
        if ← isObjectFn n "__new__" then typeError s!"{← clsName c}.__init__() takes exactly one argument (the instance to initialize)"
    return .none
  let m1 (n : String) (k : Nat) (f : Array Value → M Value) := reg objectT n fun a kw => do
    if !kw.isEmpty || a.size != k + 1 then slotArgs "object" n (a.size - 1) !kw.isEmpty
    if !kw.isEmpty then typeError s!"object.{n}() takes no keyword arguments"
    if a.size != k + 1 then
      typeError (if k == 0 then s!"object.{n}() takes no arguments ({a.size - 1} given)" else if k == 1 then s!"object.{n}() takes exactly one argument ({a.size - 1} given)"
        else s!"expected {k} argument{if k == 1 then "" else "s"}, got {a.size - 1}")
    f a
  m1 "__eq__" 1 fun a => return if (← a[0]!.is a[1]!) then .bool true else .notImpl
  m1 "__ne__" 1 fun a => do
    match ← special a[0]! "__eq__" with
    | some f =>
      let r ← call f a
      held a[0]!
      if r matches .notImpl then return r
      return .bool !(← truthy r)
    | none => return .notImpl
  for n in ["__lt__", "__le__", "__gt__", "__ge__"] do m1 n 1 fun _ => return .notImpl
  m1 "__hash__" 0 fun a => do if a[0]! matches .float _ then return .int (← hashV a[0]!).toInt64.toInt else if let .gen _ r := a[0]! then return .int ((← genAddr r) / 16) else return .int ((← idOf a[0]!) / 16)
  m1 "__repr__" 0 fun a => return mkText (← defaultRepr a[0]!)
  m1 "__str__" 0 fun a => reprObj a[0]!
  m1 "__format__" 1 fun a => do
    if !(← strArg a[1]! "__format__() argument").isEmpty then typeError s!"unsupported format string passed to {← typeName a[0]!}.__format__"
    return mkText (← strV a[0]!)
  let attrName (v : Value) : M String := do
    match v.prim with | .str s | .wide s => return s | _ => typeError s!"attribute name must be string, not '{← typeName v}'"
  m1 "__setattr__" 2 fun a => do
    if a[0]! matches .cls _ then typeError s!"can't apply this __setattr__ to {← typeName a[0]!} object"
    let n ← attrName a[1]!
    if a[1]! matches .obj .. then discard <| attrByKey a[0]! a[1]! n a[2]! (plain := true) else objSetattr a[0]! n a[2]!
    return .none
  m1 "__delattr__" 1 fun a => do
    if a[0]! matches .cls _ then typeError s!"can't apply this __delattr__ to {← typeName a[0]!} object"
    let n ← attrName a[1]!
    if a[1]! matches .obj .. then discard <| attrByKey a[0]! a[1]! n (some .unbound) (plain := true) else objDelattr a[0]! n
    return .none
  m1 "__getattribute__" 1 fun a => do
    let n ← attrName a[1]!
    match ← if a[1]! matches .obj .. then attrByKey a[0]! a[1]! n none (plain := true) else plainAttr a[0]! n with
    | some v => return v
    | none => noAttr a[0]! n (plain := true)
  m1 "__dir__" 0 fun a => do
    let mut d := Dict.empty
    if let some x ← tryAttr a[0]! "__dict__" then
      if x.prim matches .dict _ then d ← rdDict (match x.prim with | .dict r => r | _ => builtinsD)
    let c ← match ← tryAttr a[0]! "__class__" with | some c => pure c | none => pure .none
    mkList (← classDir c d.copy).keys
  m1 "__sizeof__" 0 fun a => do
    match a[0]! with
    | v =>
      let (b, i) ← sizesOf (typeOf v)
      -- `Py_SIZE`
      let n ← if i == 0 then pure 0 else match v.prim with
        | .tuple a => pure a.size
        | .bytes a => pure a.size
        | .mview r => pure (3 * (← (r.ref MView).get).shape.size)
        | _ => try pyLen v catch _ => pure 0
      return .int (b + i * n : Nat)
  m1 "__getstate__" 0 fun a => getState a[0]! false
  let reduce (v proto : Value) : M Value := do
    let p ← index proto
    if p < 2 then call (← fromCopyreg "_reduce_ex") #[v, .int p] else reduceNew v
  m1 "__reduce__" 0 fun a => reduce a[0]! (.int 0)
  m1 "__reduce_ex__" 1 fun a => do
    if let some f ← lookupMro (← typeOfM a[0]!) "__reduce__" then
      if !(← isObjectFn f "__reduce__") then return ← callMeth a[0]! "__reduce__" #[]
    reduce a[0]! a[1]!
  regClass objectT "__init_subclass__" fun a kw => do
    if !kw.isEmpty then typeError s!"{← clsName a[0]!}.__init_subclass__() takes no keyword arguments"
    if a.size > 1 then typeError s!"{← clsName a[0]!}.__init_subclass__() takes no arguments ({a.size - 1} given)"
    return .none
  regClass objectT "__subclasshook__" fun _ _ => return .notImpl
  regGet objectT "__class__" typeOfM' (some setClass)
where
  typeOfM' (v : Value) : M Value := do typeOfM v
  setClass (v c : Value) : M Unit := do
    if c matches .unbound then typeError "can't delete __class__ attribute"
    let .cls nr := c | typeError s!"__class__ must be set to a class, not '{← typeName c}' object"
    audit "object.__setattr__" #[v, .lit "__class__", c]
    match v with
    | .obj .. => do
      let bad {α : Type} : M α := typeError "__class__ assignment only supported for mutable types or ModuleType subclasses"
      let old := typeOf v
      let .cls or := old | bad
      let od ← rdCls or
      let nd ← rdCls nr
      if od.builtin || nd.builtin && !(isCls c moduleT) then bad
      if (isCls c moduleT || (← isSubclassRaw c moduleT)) && (← isSubclassRaw old moduleT) then
        setObjClass v c
        (← classSet.get) v c
        return
      if nd.builtin then bad
      fitting old c "__class__"
      setObjClass v c
      (← classSet.get) v c
    | .module _ => do
      if isCls c moduleT then return
      let nd ← rdCls nr
      if nd.builtin || !(← isSubclassRaw c moduleT) then typeError "__class__ assignment only supported for mutable types or ModuleType subclasses"
      if nd.nslots > 0 then typeError s!"__class__ assignment: '{nd.name}' object layout differs from 'module'"
      if !(← moduleToObj v c) then raise "NotImplementedError" "__class__ assignment is not supported for this module"
    | .cls r => do
      let old := typeOf v
      let .cls or := old | return
      if (← rdCls or).builtin && !isCls old typeT || (← rdCls nr).builtin && !isCls c typeT || (← rdCls r).builtin || !(← isSubclassRaw c typeT) then
        typeError "__class__ assignment only supported for mutable types or ModuleType subclasses"
      modCls r ({ · with mcls := if isCls c typeT then .unbound else c })
      (← classSet.get) v c
    | _ => typeError "__class__ assignment only supported for mutable types or ModuleType subclasses"

-- ============================================================
-- type
-- ============================================================

/-- Is `v` reached from `b` through base classes, whatever the linearisations? -/
partial def reaches (b v : Value) : BaseIO Bool := do
  if isCls b v then return true
  let .cls r := b | return false
  for c in (← rdCls r).bases do if ← reaches c v then return true
  return false

/-- Recompute the linearisation of a class and its subclasses; `old` collects what to put back after an error. -/
partial def remro (r : U) (old : Cell (Array (U × ClassData))) : M Unit := do
  let cd ← rdCls r
  let c := Value.cls r
  let l ← match ← customMro c (← typeOfM c) with
    | some l => pure l
    | none => ownMro c cd.bases
  old.modify (·.push (r, cd))
  modCls r ({ · with mro := l })
  clsGrew
  -- methods that need special care may have come or gone
  let mut (ga, sa, de, eq, last) := (false, false, false, false, false)
  for k in l do
    if let .cls kr := k then
      let kd ← rdCls kr
      last := last || ((← rdDict kd.ns).getStr? "__getattr__").isSome
      if kd.builtin then (ga, sa, de) := (ga || kd.hasGetattribute, sa || kd.hasSetattr, de || kd.hasDel)
      else
        let ns ← rdDict kd.ns
        eq := eq || (ns.getStr? "__eq__").isSome
        ga := ga || (ns.getStr? "__getattribute__").isSome
        sa := sa || (ns.getStr? "__setattr__").isSome || (ns.getStr? "__delattr__").isSome
        -- those of a class written in C are its blocks (`newObj`)
        de := de || kd.native || (ns.getStr? "__del__").isSome
  modCls r ({ · with hasGetattribute := ga, hasSetattr := sa, hasDel := de, ownEq := eq, hasGetattr := last })
  for s in ← subclassesOf r do if let .cls sr := s then remro sr old

/-- The instance of a subclass of `dict` that was given to an object as its `__dict__`; `x` is what the object began with. -/
def wholeDict (x : Dict) : Option Value := do
  let new ← x.fwd
  let w@(.obj ..) ← x.slots.back? | none
  let .dict r := w.prim | none
  if r.addr == new.addr then some w else none
/-- The attributes of an object are from now on in the dict `new`; `d` is where they are when none was given. If something else holds the former
dict (`held`), it stays as it is; otherwise its items end here. `whole`: the instance of a subclass of `dict` that `new` belongs to; it is kept
after the values of `__slots__`, of which there are `n`. -/
def giveDict (d new : @& U) (held : Bool) (whole : Value) (n : Nat) : BaseIO Unit := do
  modDict d fun old =>
    let slots := if (wholeDict old).isSome then old.slots.pop else old.slots
    let slots := if whole matches .unbound then slots else (slots ++ Array.replicate (n - slots.size) Value.unbound).push whole
    if new.addr == d.addr then { old with slots, fwd := none }
    else if held then { old with slots, fwd := some new }
    else { Dict.empty with slots, guard := old.guard, fwd := some new }

@[extern c inline "((uint8_t)(!(((lean_object*)#1)->m_other & 129)))"] private opaque notInCPrim (d : @& U) : BaseIO Bool
/-- Gives the attributes of an instance a cell of their own, and returns it; see `takeBack`. -/
@[noinline] private def dictApart (v : @& Value) : BaseIO (Option U) := do
  let shared ← dictShared v
  let .obj _ d _ := v | return none
  if !(← notInCPrim d) then return none
  let x ← rdDict d
  if ← match x.guard with | some g => pure ((← g.key) &&& 1 != 0) | none => pure true then if shared then return none
  let new ← mkU { x with slots := #[], guard := none, fwd := none }
  modDict d fun old => { Dict.empty with live := 1, slots := old.slots, guard := old.guard, fwd := some new }
  return some new
/-- `__dict__` of an object. -/
def instDict (v : Value) : M Value := do
  if let .cls r := v then return .mproxy (.dict (← rdCls r).ns)
  if let .obj (.cls c) d p := v then
    -- `__reduce__` shows a dict that was asked for, even an empty one
    if let .exc r := p then modExc r fun x => { x with fields := x.fields.setStr "$dict" (.bool true) }
    let x ← rdDict d
    -- not `dictOf?`: it would take the attributes back
    if let some f := x.fwd then return (wholeDict x).getD (.dict f)
    let cd ← rdCls c
    -- without its owner, an object whose class has a finalizer is being finalized: a dict that is kept then outlives it
    if x.guard.isSome || (cd.hasDel && !(p matches .owned ..)) then if cd.hasDict then if let some new ← dictApart v then return .dict new
  let some d ← dictOf? v | noAttr v "__dict__"
  let w ← match v with
    | .obj _ own _ => pure (wholeDict (← rdDict own))
    | .func r => let x ← rdDict (← rdFunc r).attrs; pure (if x.slots[0]? matches some Value.dummy then wholeDict x else none)
    | _ => pure none
  return w.getD (.dict d)
def setInstDict (v x : Value) : M Unit := do
  if v matches .cls _ then attrError s!"attribute '__dict__' of 'type' objects is not writable"
  let new ← match x with
    | .unbound => mkU Dict.empty
    | x => match x.prim with
      | .dict r => pure r
      | _ => typeError s!"__dict__ must be set to a dictionary, not a '{← typeName x}'"
  if ← isSubclassRaw (typeOf v) moduleT then attrError "readonly attribute"
  let held ← dictShared v
  match v with
  | .func r =>
    -- see `funcDict`
    let new ← if x matches .obj .. then mkU { Dict.empty with slots := #[.dummy, x], fwd := some new } else pure new
    (r.ref FuncData).modify ({ · with attrs := new })
  | .obj c d _ => giveDict d new held (if x matches .obj .. then x else .unbound) (← match c with | .cls r => pure (← rdCls r).nslots | _ => pure 0)
  | _ => typeError "readonly attribute"
/-- The same for the types of which CPython writes this attribute in C. -/
def setOwnDict (v x : Value) : M Unit := do
  if x matches .unbound then if !(← isSubclassRaw (typeOf v) moduleT) then typeError "cannot delete __dict__"
  setInstDict v x

def initType : BaseIO Unit := do
  for t in [noneT, ellipsisT, notImplT, funcT, biT, mdescT, wdescT, cdescT, mwrapT, getsetT, memberT, mproxyT, cellT, methT, genT, coroT, agenT, keysT, valuesT,
      itemsT, tracebackT, frameT, codeT, mviewT] do if let .cls r := t then modCls r ({ · with final := true })
  let cr (v : Value) : M U := do match v with | .cls r => return r | _ => typeError s!"descriptor requires a 'type' object but received '{← typeName v}'"
  let heap (r : U) (n : String) (x : Value) : M Unit := do
    let cd ← rdCls r
    if cd.builtin && !cd.openT then immutable cd n
    if x matches .unbound then typeError s!"cannot delete '{n}' attribute of immutable type '{cd.fullName}'"
    audit "object.__setattr__" #[.cls r, mkText n, x]
  regStatic typeT "__new__" fun a kw => do
    let some meta_ := a[0]? | typeError "type.__new__(): not enough arguments"
    if a.size != 4 then typeError s!"type.__new__() takes exactly 3 arguments ({a.size - 1} given)"
    let some name := a[1]!.prim.text? | typeError s!"type.__new__() argument 1 must be str, not {← typeName a[1]!}"
    let .tuple bs := a[2]!.prim | typeError s!"type.__new__() argument 2 must be tuple, not {← typeName a[2]!}"
    let .dict src := a[3]!.prim | typeError s!"type.__new__() argument 3 must be dict, not {← typeName a[3]!}"
    if let some doc := ((← rdDict src).getStr? "__doc__" |>.getD .none).text? then if hasSurr doc then discard <| encodeS doc "utf-8" "strict"
    if hasSurr name then discard <| encodeS name "utf-8" "strict"
    if hasChar name '\x00' then valueError "type name must not contain null characters"
    let mut mt := meta_
    for b in bs do
      if !(b matches .cls _) then
        if (← tryAttr b "__mro_entries__").isSome then
          typeError "type() doesn't support MRO entry resolution; use types.new_class()"
      let m ← typeOfM b
      if ← isSubclassRaw mt m then pure ()
      else if ← isSubclassRaw m mt then mt := m
      else typeError "metaclass conflict: the metaclass of a derived class must be a (non-strict) subclass of the metaclasses of all its bases"
    if !isCls mt meta_ then
      if let some n ← lookupMro mt "__new__" then
        let stock ← match n with | .bi "__new__" 0 r => (do return (isCls (← rdFn r).owner typeT)) | _ => pure false
        if !stock then return ← callKw (← getattr mt "__new__") (#[mt] ++ a.extract 1 a.size) kw
    let src ← if (← plainDict? a[3]!).isSome then pure src else dref (← dictCopy a[3]!)
    newClass mt name bs (← mkU { (← rdDict src) with guard := none, fwd := none }) kw
  reg typeT "__init__" fun a kw => do
    if a.size == 2 && !kw.isEmpty then typeError "type.__init__() takes no keyword arguments"
    if a.size != 2 && a.size != 4 then typeError "type.__init__() takes 1 or 3 arguments"
    return .none
  reg typeT "__call__" fun a kw => do
    instantiate a[0]! (a.extract 1 a.size) kw
  regClass typeT "__prepare__" fun _ _ => newDict Dict.empty
  reg typeT "__instancecheck__" fun a _ => return .bool (← typeInstCheck a[1]! a[0]!)
  reg typeT "__subclasscheck__" fun a _ => do
    match a[1]! with
    | .cls _ => return .bool (← isSubclassRaw a[1]! a[0]!)
    | v => return .bool (← plainSubclass v a[0]!)
  regO typeT "mro" 0 fun a => do
    let r ← cr a[0]!
    mkList (← ownMro a[0]! (← rdCls r).bases)
  reg typeT "__subclasses__" fun a _ => do mkList (← subclassesOf (← cr a[0]!))
  reg typeT "__repr__" fun a _ => return mkText s!"<class '{← qualName a[0]!}'>"
  reg typeT "__or__" fun a _ => return (← (← binHook.get) .bitOr a[0]! a[1]!).getD .notImpl
  reg typeT "__ror__" fun a _ => return (← (← binHook.get) .bitOr a[1]! a[0]!).getD .notImpl
  reg typeT "__setattr__" fun a _ => do clsSetattr (← cr a[0]!) (← strArg a[1]! "attribute name") a[2]!; return .none
  reg typeT "__delattr__" fun a _ => do clsSetattr (← cr a[0]!) (← strArg a[1]! "attribute name") .unbound; return .none
  reg typeT "__getattribute__" fun a _ => do
    let n ← strArg a[1]! "attribute name"
    match ← clsAttr (← cr a[0]!) n with
    | some v => return v
    | none => noAttr a[0]! n
  reg typeT "__dir__" fun a _ => do mkList (← classDir a[0]! Dict.empty).keys
  -- a class made at run time has more, and the table of the names of attributes that its instances share if they have their dict from it
  reg typeT "__sizeof__" fun a _ => do
    let .int f ← getattr a[0]! "__flags__" | return .int 416
    return .int (if f.toNat &&& 0x200 == 0 then 416 else if f.toNat &&& 0x10 == 0 then 920 else 1688)
  let own (n : String) (v : Value) : M (Option Value) := do
    -- the dict of `type` holds the descriptors themselves
    if isCls v typeT then return if n == "__module__" then some (.lit "builtins") else none
    return match ← askStr (← rdCls (← cr v)).ns n with | .unbound => none | x => some x
  let put (n : String) (v x : Value) : M Unit := do
    let ns := (← rdCls (← cr v)).ns
    if x matches .unbound then discard <| dropStr ns n else putStr ns n x
  regGet typeT "__name__" (fun v => do
    let d ← rdCls (← cr v)
    -- a type of C has no object for its name
    return mkText (← if d.builtin then newText d.name else pure d.name)) (some fun v x => do
    let r ← cr v
    heap r "__name__" x
    let some s := x.prim.text? | typeError s!"can only assign string to {(← rdCls r).name}.__name__, not '{← typeName x}'"
    if hasSurr s then discard <| encodeS s "utf-8" "strict"
    if hasChar s '\x00' then valueError "type name must not contain null characters"
    modCls r fun d => { d with name := s, qual := d.qualname })
  regGet typeT "__qualname__" (fun v => return mkText (← rdCls (← cr v)).qualname) (some fun v x => do
    let r ← cr v
    heap r "__qualname__" x
    let some s := x.prim.text? | typeError s!"can only assign string to {(← rdCls r).name}.__qualname__, not '{← typeName x}'"
    modCls r ({ · with qual := s }))
  regGet typeT "__module__" (fun v => do
    let cd ← rdCls (← cr v)
    -- a static type is known by its full name (`type_module`): its dict may hold a descriptor for the instances
    let static ← if cd.native then pure (match ← (← nativeAttr.get) "__flags__" v with | some (.int f) => f.toNat &&& 0x200 == 0 | _ => false)
      else pure (cd.builtin && !cd.openT)
    match ← own "__module__" v with
    | some m => return if static && (cd.native || !(m matches .str _ | .wide _)) then mkText cd.module else m
    | none => if static then return mkText cd.module else if cd.builtin && !cd.native then return .lit "builtins" else attrError "__module__") (some fun v x => do
    heap (← cr v) "__module__" x
    put "__module__" v x)
  regGet typeT "__bases__" (fun v => return .tuple (← rdCls (← cr v)).bases) (some fun v x => do
    let r ← cr v
    heap r "__bases__" x
    let cd ← rdCls r
    let .tuple bs := x.prim | typeError s!"can only assign tuple to {cd.name}.__bases__, not {← typeName x}"
    if bs.isEmpty then typeError s!"can only assign non-empty tuple to {cd.name}.__bases__, not ()"
    for b in bs do
      if !(b matches .cls _) then typeError s!"{cd.name}.__bases__ must be tuple of classes, not '{← typeName b}'"
      if (← isSubclassRaw b v) || (← reaches b v) then typeError "a __bases__ item causes an inheritance cycle"
    fitting (← baseOf v) (← bestBase bs) "__bases__"
    let old := cd.bases
    modCls r ({ · with bases := bs })
    if bs.size > 1 then modCls r ({ · with mixed := true })
    let mros ← mkCell #[]
    -- `mro()` may itself assign the bases; that assignment is then the one that counts
    let mine : M Bool := do
      let now := (← rdCls r).bases
      return now.size == bs.size && (now.zip bs).all fun (a, b) => isCls a b
    try remro r mros catch e =>
      if ← mine then
        for (r, o) in (← mros.get).reverse do
          modCls r ({ · with mro := o.mro, hasGetattribute := o.hasGetattribute, hasSetattr := o.hasSetattr, hasDel := o.hasDel, ownEq := o.ownEq, hasGetattr := o.hasGetattr })
        clsGrew
        modCls r ({ · with bases := old })
      throw e
    if !(← mine) then return
    let key ← guardKey v
    for b in old do if let .cls br := b then modCls br fun d => { d with subs := d.subs.filter (·.1 != r.raw) }
    for b in bs do
      if let .cls br := b then
        modCls br fun d => { d with subs := d.subs.push (r.raw, key) }
    if let some f ← classChanged.get then f v "__bases__")
  regGet typeT "__mro__" (fun v => do let m := (← rdCls (← cr v)).mro; return if m.isEmpty then .none else .tuple m)
  regGet typeT "__base__" (fun v => do discard <| cr v; baseOf v) none true
  regGet typeT "__dict__" fun v => do
    let cd ← rdCls (← cr v)
    if cd.builtin then
      if let some (.obj c ..) := (← rdDict cd.ns).getStr? "__doc__" then
        if (isCls c lazyDocT) then let d ← docOfClass v; modDict cd.ns (·.setStr "__doc__" d)
    return .mproxy (.dict cd.ns)
  reg lazyDocT "__get__" fun a _ => do
    let c := if (a[1]?.getD .none) matches .none then a[2]?.getD .none else typeOf a[1]!
    docOfClass c
  regGet typeT "__doc__" (fun v => do
    if isCls v typeT then return docOf "builtins.type"
    match ← own "__doc__" v with
    | some d => match d with
      -- in the dictionary of `property`, `function`… it describes the instances
      | .desc .. => match v with
        | .cls r => do
          let t ← if (← rdCls r).builtin then docOfClass v else pure .none
          return if t matches .none then d else t
        | _ => return d
      | .obj c .. => match ← lookupMro c "__get__" with
        | some g => call g #[d, .none, v]
        | none => return d
      | .func _ => bind d v typeT
      | d => return d
    | none => return .none) (some fun v x => do
    let r ← cr v
    heap r "__doc__" x
    put "__doc__" v x)
  regGet typeT "__abstractmethods__" (fun v => do
    if isCls v typeT then attrError "__abstractmethods__"
    match ← own "__abstractmethods__" v with | some x => return x | none => attrError "__abstractmethods__") (some fun v x => do
    let r ← cr v
    if x matches .unbound then
      if (← own "__abstractmethods__" v).isNone then attrError "__abstractmethods__"
    let t ← if x matches .unbound then pure false else truthy x
    put "__abstractmethods__" v x
    modCls r ({ · with «abstract» := t })
    if let some f ← classChanged.get then f v "__abstractmethods__")
  regGet typeT "__annotations__" (fun v => do
    let r ← cr v
    if (← rdCls r).builtin then attrError s!"type object '{← tpName v}' has no attribute '__annotations__'"
    match ← own "__annotations__" v with
    | some x => return x
    | none => let d := Value.dict (← mkU Dict.empty); put "__annotations__" v d; return d) (some fun v x => do
    let r ← cr v
    if (← rdCls r).builtin then immutable (← rdCls r) "__annotations__"
    if x matches .unbound then if (← own "__annotations__" v).isNone then attrError "__annotations__"
    put "__annotations__" v x)
  regGet typeT "__type_params__" (fun v => return (← own "__type_params__" v).getD (.tuple #[])) (some fun v x => do
    heap (← cr v) "__type_params__" x
    put "__type_params__" v x)
  regGet typeT "__text_signature__" fun v => do
    if let some x ← (← nativeAttr.get) "__text_signature__" v then return x
    if let .cls r := v then if (← rdCls r).builtin then let s ← classEntry v true; return if s.isEmpty then .none else mkText s
    -- a docstring may begin with a signature
    match ← own "__doc__" v with
    | some (.str d) | some (.wide d) =>
      let n := (← rdCls (← cr v)).name
      let sig := (d.splitOn ")\n--\n\n").headD ""
      if d.startsWith (n ++ "(") && sig.length < d.length && (sig.splitOn "\n\n").length == 1 then
        return mkText (String.ofList (sig.toList.drop n.length) ++ ")")
      return .none
    | _ => return .none
  regGet typeT "__flags__" (fun v => do
    if let some x ← (← nativeAttr.get) "__flags__" v then return x
    let cd ← rdCls (← cr v)
    let mut f : Nat := 0x1000 + (if cd.builtin && !cd.openT then 0x100 else 0x200) + (if cd.final then 0 else 0x400) + (if cd.abstract then 0x100000 else 0) + (cd.seqMap <<< 5)
    -- a dict or a list of weak references that a class in C keeps in a place of its own is not one of those in front of the object
    if !cd.builtin then f := f + 0x4000 + (if (← dictOffset v) == -1 then 0x10 else 0) + (if (← weakOffset v) == -32 then 8 else 0)
    else if cd.module != "builtins" && gcTypes.contains cd.name then f := f + 0x4000
    if !cd.builtin then
      -- inherited from a class in C: where its items are, and that it is called by its vector unless a subclass has a `__call__`
      let ask (c : Value) : M Nat := return match ← (← nativeAttr.get) "__flags__" c with | some (.int x) => x.toNat | _ => 0
      if let some b ← nativeBase v then f := f + ((← ask b) &&& 0x800000)
      for c in cd.mro do
        if let .cls r := c then
          let d ← rdCls r
          if ← hasStr d.ns "__call__" then
            if d.builtin then f := f + ((← ask c) &&& 0x800)
            break
    for (t, b) in [(intT, 24), (listT, 25), (tupleT, 26), (bytesT, 27), (strT, 28), (dictT, 29), (baseExcT, 30), (typeT, 31)] do
      if ← isSubclassRaw v t then f := f + (1 <<< b)
    -- a class pattern with one argument matches the object itself
    if ← [intT, floatT, strT, bytesT, bytearrayT, tupleT, listT, dictT, setT, fsetT].anyM (isSubclassRaw v ·) then f := f + (1 <<< 22)
    return .int f) none true
  regGet typeT "__basicsize__" (fun v => do
    if let some x ← (← nativeAttr.get) "__basicsize__" v then return x
    return .int (← sizesOf v).1) none true
  regGet typeT "__itemsize__" (fun v => do
    if let some x ← (← nativeAttr.get) "__itemsize__" v then return x
    return .int (← sizesOf v).2) none true
  regGet typeT "__dictoffset__" (fun v => return .int (← dictOffset v)) none true
  regGet typeT "__weakrefoffset__" (fun v => return .int (← weakOffset v)) none true
  -- descriptors given to classes whose instances have a dict or can be weakly referenced
  for t in [typeT, moduleT] do if let .cls r := t then modCls r ({ · with hasDict := true, hasWeak := true })
  for t in [setT, fsetT, excT "ExceptionGroup"] do if let .cls r := t then modCls r ({ · with hasWeak := true })
  let setDict (v x : Value) : M Unit := do
    -- as the class written in C does that gives a dict to its instances (`subtype_setdict`)
    if x matches .unbound then if let .obj (.cls r) .. := v then
      if ← (← rdCls r).mro.anyM fun c => do
        let .cls c := c | return false
        let d ← rdCls c
        return d.builtin && d.hasDict && (d.module == "builtins" || d.module == "collections") then return ← setOwnDict v x
    setInstDict v x
  dictDescr.set fun c => (
    return .desc false (← mkU ({ name := "__dict__", owner := c, get := instDict, set := some setDict, doc := .lit "dictionary for instance variables" } : DescData)),
    return .desc false (← mkU ({ name := "__weakref__", owner := c, get := weakList, doc := .lit "list of weak references to the object" } : DescData)))
  for t in [funcT, moduleT, baseExcT] do regGet t "__dict__" instDict (some setOwnDict)
where
  weakList (v : Value) : M Value := do
    if let .cls c := typeOf v then if !(← rdCls c).hasWeak then attrError "This object has no __weakref__"
    let .obj _ d _ := v | return .none
    let some g := (← rdDict d).guard | return .none
    let some w := (← LeanPython.VM.weakList (← g.key))[0]? | return .none
    let wd ← (w.ref WeakData).get
    weakSelf wd w

-- ============================================================
-- Functions and descriptors
-- ============================================================

/-- Attribute that must be a string. -/
def needStr (n : String) (x : Value) : M String := do
  match x.prim with | .str s | .wide s => return s | _ => typeError s!"{n} must be set to a string object"

def isAbstractFn (v : Value) : M Bool := do
  askRoom
  match ← tryAttr v "__isabstractmethod__" with | some x => truthy x | none => return false

/-- Copy the attributes that wrappers take from the wrapped function. -/
def copyWrapped (self f : Value) : M Unit := do
  if let .obj _ d _ := self then
    for n in ["__module__", "__name__", "__qualname__", "__doc__", "__annotations__"] do
      if let some x ← tryAttr f n then putStr d n x

def initFuncs : BaseIO Unit := do
  let fr (v : Value) : M U := do match v with | .func r => return r | _ => typeError s!"expected a function, got {← typeName v}"
  let getF (n : String) (f : FuncData → M Value) (s : Option (U → Value → M Unit) := none) (member := false) :=
    let known := ["__code__", "__defaults__", "__kwdefaults__"].contains n
    regGet funcT n (fun v => do
      if known then audit "object.__getattr__" #[v, mkText n]
      f (← ((← fr v).ref FuncData).get)) (s.map fun s v x => do
        if known then
          if x matches .unbound then audit "object.__delattr__" #[v, mkText n] else audit "object.__setattr__" #[v, mkText n, x]
        s (← fr v) x) member
  let upd (r : U) (f : FuncData → FuncData) : M Unit := (r.ref FuncData).modify f
  regStatic funcT "__new__" fun a kw => do
    onlyNamed kw "function()" ["code", "globals", "name", "argdefs", "closure"]
    for (n, i) in [("code", 1), ("globals", 2)] do
      if argOr a kw i n .unbound matches .unbound then typeError s!"function() missing required argument '{n}' (pos {i})"
    let .obj _ _ (.opq cu) := argOr a kw 1 "code" .none | typeError s!"function() argument 'code' must be code, not {← typeName (argOr a kw 1 "code" .none)}"
    let .dict g := (argOr a kw 2 "globals" .none).prim | typeError s!"function() argument 'globals' must be dict, not {← typeName (argOr a kw 2 "globals" .none)}"
    audit "function.__new__" #[argOr a kw 1 "code" .none]
    (← globalsHook.get) (argOr a kw 2 "globals" .none)
    let c0 ← (cu.ref Code).get
    let code := Code.mk c0.info c0.body_ (argOr a kw 1 "code" .none)
    let i := code.info
    let name ← match argOr a kw 3 "name" .none with
      | .none => pure i.name
      | n => match n.prim with | .str s | .wide s => pure s | _ => typeError "arg 3 (name) must be None or string"
    let defaults ← match argOr a kw 4 "argdefs" .none with
      | .none => pure #[]
      | d => match d.prim with | .tuple a => pure a | _ => typeError "arg 4 (defaults) must be None or tuple"
    let caps ← match argOr a kw 5 "closure" .none with
      | .none => if i.caps.isEmpty then pure #[] else typeError "arg 5 (closure) must be tuple"
      | d => match d.prim with
        | .tuple a => do
          if a.size != i.caps.size then valueError s!"{i.name} requires closure of length {i.caps.size}, not {a.size}"
          a.mapM fun c => do match cell? c with
            | some u => pure (Value.cell u)
            | none => typeError s!"arg 5 (closure) expected cell, found {← typeName c}"
        | _ => typeError "arg 5 (closure) must be None or tuple"
    return ← newFunc { code := ← observedIn code g, defaults, caps, globals := g, attrs := ← mkU Dict.empty, name, qual := i.qual, builtins := ← builtinsFor g (argOr a kw 2 "globals" .none) }
  getF "__name__" (fun d => return mkText d.name) (some fun r x => do let s ← needStr "__name__" x; upd r ({ · with name := s }))
  getF "__qualname__" (fun d => return mkText d.qual) (some fun r x => do let s ← needStr "__qualname__" x; upd r ({ · with qual := s }))
  getF "__module__" (fun d => do match d.module with
    | .unbound => return ((← rdDict d.globals).getStr? "__name__").getD .none
    | m => return m) (some fun r x => upd r ({ · with module := if x matches .unbound then .none else x })) true
  getF "__doc__" (fun d => return match d.doc with
    | .unbound => match d.code.info.doc with | some s => mkText s | none => .none
    | x => x) (some fun r x => upd r ({ · with doc := if x matches .unbound then .none else x })) true
  -- `event`: see `funcWatch`
  let renew (r : U) (event : Nat) (x : Value) (f : FuncData → FuncData) : M Unit := do
    tellFunc event (.func r) (if x matches .none then .unbound else x)
    let version ← nextFuncTag
    upd r fun d => { f d with version }
  getF "__defaults__" (fun d => return d.defaultsV) (some fun r x => do
    match x.prim with
    | .none | .unbound => renew r 3 x ({ · with defaults := #[], noDefaults := false })
    | .tuple a => renew r 3 x ({ · with defaults := a, noDefaults := a.isEmpty })
    | _ => typeError "__defaults__ must be set to a tuple object")
  getF "__kwdefaults__" (fun d => return d.kwDefaults) (some fun r x => do
    match x.prim with
    | .none | .unbound => renew r 4 x ({ · with kwDefaults := .none })
    | .dict k => renew r 4 x ({ · with kwDefaults := .dict k })
    | _ => typeError "__kwdefaults__ must be set to a dict object")
  getF "__code__" (fun d => return d.code.self) (some fun r x => do
    let .obj _ _ (.opq cu) := x | typeError "__code__ must be set to a code object"
    if !isCls (typeOf x) codeT then typeError "__code__ must be set to a code object"
    let c ← codeOf x
    let d ← (r.ref FuncData).get
    if c.info.caps.size != d.caps.size then
      valueError s!"{d.name}() requires a code object with {d.caps.size} free vars, not {c.info.caps.size}"
    let code ← observedIn (.mk c.info c.body_ x) d.globals
    renew r 2 x (·.withCode code))
  getF "__globals__" (fun d => globalsOf d.globals d.builtins) none true
  getF "__builtins__" (fun d => builtinsOf d.builtins) none true
  getF "__closure__" (fun d => return if d.caps.isEmpty then .none else .tuple (d.caps.map cellV)) none true
  regGet funcT "__annotations__" (fun v => do
    let r ← fr v
    match ← annotationsOf r with
    | .none => let d := Value.dict (← mkU Dict.empty); upd r ({ · with ann := d }); return d
    | a => return a) (some fun v x => do
    let r ← fr v
    match x.prim with
    | .none | .unbound => upd r ({ · with ann := .none })
    | .dict _ => upd r ({ · with ann := x })
    | _ => typeError "__annotations__ must be set to a dict object")
  getF "__type_params__" (fun d => return if d.typeParams matches .none then .tuple #[] else d.typeParams) (some fun r x => do
    if !(x.prim matches .tuple _) then typeError "__type_params__ must be set to a tuple"
    upd r ({ · with typeParams := x }))
  for t in [funcT, methT, biT, mdescT, wdescT, cdescT, mwrapT] do reg t "__call__" fun a kw => callKw a[0]! (a.extract 1 a.size) kw
  reg funcT "__repr__" fun a _ => return mkText (← reprV a[0]!)
  let getter (t : Value) := reg t "__get__" fun a _ => do
    let obj := a[1]?.getD .none
    if obj matches .none then
      if (a[2]?.getD .none) matches .none then typeError "__get__(None, None) is invalid"
      if let .bi n 3 r := a[0]! then
        cmethodCls n (← rdFn r).owner a[2]!
        return .meth a[2]! a[0]!
      return a[0]!
    if let .bi n k r := a[0]! then
      let o := (← rdFn r).owner
      if k == 3 then
        let c ← match a[2]?.getD .none with | .none => typeOfM obj | c => pure c
        cmethodCls n o c
        return .meth c a[0]!
      if !(← isSubclassRaw (typeOf obj) o) && !(← isSubclassRaw (← typeOfM obj) o) then
        typeError s!"descriptor '{n}' for '{← tpName o}' objects doesn't apply to a '{← typeName obj}' object"
    bind a[0]! obj (← typeOfM obj)
  for t in [funcT, mdescT, wdescT, cdescT, getsetT, memberT] do getter t
  reg methT "__get__" fun a _ => return a[0]!
  -- built-in functions and methods
  let nf (v : Value) : M (String × Nat × NFn × Value) := do
    match v with
    | .bi n k r =>
      let d ← rdFn r
      return (n, k, d, if d.self matches .unbound then .none else d.self)
    | .meth s (.bi n k r) _ => return (n, k, ← rdFn r, s)
    | _ => typeError "not a built-in function"
  for t in [biT, mdescT, wdescT, cdescT, mwrapT] do
    regGet t "__name__" fun v => do return mkText (← newText (← nf v).1)
    regGet t "__qualname__" fun v => do
      let (n, k, f, s) ← nf v
      -- a bound method is named after the class of its object, one made from a slot after the class that has it
      let o := match f.owner, v with
        | .cls _, .meth (.cls c) _ _ => if k == 2 then f.owner else .cls c
        | .cls _, .meth .. => if k == 2 then f.owner else typeOf s
        | .cls _, _ => f.owner
        | _, _ => match s with | .none | .module _ => .none | s => typeOf s
      match o with | .none => return mkText n | o => return mkText ((← match o with | .cls r => (·.qualname) <$> rdCls r | o => clsName o) ++ "." ++ n)
    let entry (v : Value) (sig : Bool) : M String := do
      let (n, _, f, s) ← nf v
      match f.owner, s with
      | .cls _, _ => docIn f.owner n sig
      | .str m, _ | .wide m, _ => return docEntry (m ++ "." ++ n) sig
      | _, .none => return docEntry ("builtins." ++ n) sig
      | _, s => docIn (typeOf s) n sig
    regGet t "__doc__" fun v => do
     let (n, _, f, _) ← nf v
     if f.cdef != 0 then return (← (← cdefDoc.get) n (f.cdef + 24)).1
     match f.doc with | .unbound => return docText (← entry v false) | d => return d
    regGet t "__text_signature__" fun v => do
     let (n, _, f, _) ← nf v
     if f.cdef != 0 then return (← (← cdefDoc.get) n (f.cdef + 24)).2
     match f.sig with | .unbound => let s ← entry v true; return if s.isEmpty then .none else mkText s | s => return s
  for t in [mdescT, wdescT, cdescT, mwrapT] do regGet t "__objclass__" fun v => return (← nf v).2.2.1.owner
  regGet biT "__module__" (fun v => return match (← nf v).2.2.1.owner with | .unbound | .cls _ => .none | m => m) (some fun v x => do
    let .bi _ 0 u := v | attrError "__module__"
    (u.ref NFn).modify ({ · with owner := if x matches .unbound then .none else x }))
  regGet biT "__self__" fun v => do
    let (_, k, f, s) ← nf v
    if k == 0 && s matches .none then
      match f.owner with
      -- the module of C calls itself `decimal`
      | .str m | .wide m => return ((← rdDict sysModules).getStr? (if m == "decimal" then "_decimal" else m)).getD .none
      -- a static method (`str.maketrans`): `PyCFunction_GET_SELF` hides the class that it was made with
      | .cls c => return if v matches .bi "__new__" .. then .cls c else .none
      | o => return o
    return s
  regGet mwrapT "__self__" fun v => return (← nf v).2.2.2
  for t in [biT, mwrapT] do
    reg t "__reduce__" fun a _ => do
      let (n, _, f, s) ← nf a[0]!
      match s with
      | .none | .module _ =>
        if f.owner matches .cls _ then return .tuple #[← getattr (.module builtinsD) "getattr", .tuple #[f.owner, mkText n]]
        return mkText n
      | s => return .tuple #[← getattr (.module builtinsD) "getattr", .tuple #[s, mkText n]]
  reg cdescT "__reduce__" fun _ _ => typeError "cannot pickle 'classmethod_descriptor' object"
  for t in [mdescT, wdescT] do
    reg t "__reduce__" fun a _ => do
      let (n, _, f, _) ← nf a[0]!
      return .tuple #[← getattr (.module builtinsD) "getattr", .tuple #[f.owner, mkText n]]
  -- bound methods
  regStatic methT "__new__" fun a _ => do
    if a.size != 3 then typeError s!"method expected 2 arguments, got {a.size - 1}"
    if a[2]! matches .none then typeError "instance must not be None"
    if (← lookupMro (← typeOfM a[1]!) "__call__").isNone then typeError "first argument must be callable"
    return methodOf a[2]! a[1]!
  regGet methT "__func__" (fun v => return match v with | .meth _ f _ => boundFn f | _ => .none) none true
  regGet methT "__self__" (fun v => return match v with | .meth s _ _ => s | _ => .none) none true
  regGet methT "__doc__" fun v => do match v with | .meth _ f _ => return (← tryAttr (boundFn f) "__doc__").getD .none | _ => return .none
  reg methT "__reduce__" fun a _ => do
    let .meth s f _ := a[0]! | return .none
    return .tuple #[← getattr (.module builtinsD) "getattr", .tuple #[s, ← getattr (boundFn f) "__name__"]]
  -- attribute descriptors
  for t in [getsetT, memberT] do
    let dd (v : Value) : M DescData := do match v with | .desc _ r => (r.ref DescData).get | _ => return default
    regGet t "__name__" fun v => return mkText (← dd v).name
    regGet t "__objclass__" fun v => return (← dd v).owner
    regGet t "__doc__" fun v => do
      let d ← dd v
      if d.cdef != 0 then return (← (← cdefDoc.get) "" (d.cdef + (if (isCls t memberT) then 32 else 24))).1
      match d.doc, d.owner with
      | .none, .cls r => if (← rdCls r).builtin then return docText (← docIn d.owner d.name false) else return .none
      | x, _ => return x
    regGet t "__qualname__" fun v => do let d ← dd v; return mkText s!"{← clsName d.owner}.{d.name}"
    let chk (v o : Value) : M DescData := do
      let d ← dd v
      if !(← isSubclassRaw (← typeOfM o) d.owner) then
        typeError s!"descriptor '{d.name}' for '{← tpName d.owner}' objects doesn't apply to a '{← typeName o}' object"
      return d
    reg t "__get__" fun a _ => do
      if (a[1]?.getD .none) matches .none then return a[0]!
      (← chk a[0]! a[1]!).get a[1]!
    let put (d : DescData) (o x : Value) : M Value := do
      match d.set with
      | some s => s o x; return .none
      | none => if (isCls t memberT) then attrError "readonly attribute" else attrError s!"attribute '{d.name}' of '{← tpName d.owner}' objects is not writable"
    reg t "__set__" fun a _ => do put (← chk a[0]! a[1]!) a[1]! a[2]!
    reg t "__delete__" fun a _ => do put (← chk a[0]! a[1]!) a[1]! .unbound
    if isCls t memberT then reg t "__reduce__" fun a _ => do let d ← dd a[0]!; return .tuple #[← getattr (.module builtinsD) "getattr", .tuple #[d.owner, mkText d.name]]
  -- property
  let pr (v : Value) : M (Cell PropData) := do match v.prim with | .prop r => return r.ref PropData | _ => typeError "expected a property"
  regStatic propT "__new__" fun a _ => do newObj a[0]! (.prop (← mkU ({} : PropData)))
  reg propT "__init__" fun a kw => do
    let n := a.size - 1
    if n + kw.size > 4 then typeError s!"property() takes at most 4 {if n == 0 then "keyword " else ""}arguments ({n + kw.size} given)"
    let names := ["fget", "fset", "fdel", "doc"]
    for (k, _) in kw do if let some i := names.idxOf? k then if i < n then typeError s!"argument for property() given by name ('{k}') and position ({i + 1})"
    onlyNamed kw "property()" names
    let g := argOr a kw 1 "fget" .none
    let mut d : PropData := { get := g, set := argOr a kw 2 "fset" .none, del := argOr a kw 3 "fdel" .none, doc := argOr a kw 4 "doc" .none }
    if d.doc matches .none then
      if !(g matches .none) then
        if let some x ← tryAttr g "__doc__" then d := { d with doc := x, getDoc := true }
    if d.doc matches .none then d := { d with getDoc := false }
    if isCls (typeOf a[0]!) propT then (← pr a[0]!).set d else
      -- subclasses keep the docstring in their own dict
      (← pr a[0]!).set { d with doc := .none }
      try setattr a[0]! "__doc__" d.doc catch e => if d.getDoc || !(← isExc e "AttributeError") then throw e
    return .none
  for (n, f) in [("fget", fun (d : PropData) => d.get), ("fset", (·.set)), ("fdel", (·.del))] do
    regGet propT n (fun v => return f (← (← pr v).get)) none true
  regGet propT "__doc__" (fun v => return (← (← pr v).get).doc) (some fun v x => do (← pr v).modify ({ · with doc := if x matches .unbound then .none else x })) true
  regGet propT "__isabstractmethod__" fun v => do
    let d ← (← pr v).get
    return .bool (← #[d.get, d.set, d.del].anyM isAbstractFn)
  let what (d : PropData) (o : Value) (k : String) : M Value := do
    let c ← typeOfM o
    let q ← match c with | .cls r => (·.qualname) <$> rdCls r | _ => pure "?"
    match d.name with
    | .none => attrError s!"property of {strRepr q} object has no {k}"
    | n => attrError s!"property {← reprV n} of {strRepr q} object has no {k}"
  reg propT "__get__" fun a _ => do
    if (a[1]?.getD .none) matches .none then return a[0]!
    let d ← (← pr a[0]!).get
    if d.get matches .none then what d a[1]! "getter" else call d.get #[a[1]!]
  reg propT "__set__" fun a _ => do
    let d ← (← pr a[0]!).get
    if d.set matches .none then what d a[1]! "setter" else do discard <| call d.set #[a[1]!, a[2]!]; return .none
  reg propT "__delete__" fun a _ => do
    let d ← (← pr a[0]!).get
    if d.del matches .none then what d a[1]! "deleter" else do discard <| call d.del #[a[1]!]; return .none
  reg propT "__set_name__" fun a _ => do
    if a.size != 3 then typeError s!"__set_name__() takes 2 positional arguments but {a.size - 1} were given"
    (← pr a[0]!).modify ({ · with name := a[2]! }); return .none
  for (n, i) in [("getter", 0), ("setter", 1), ("deleter", 2)] do
    regO propT n 1 fun a => do
      let d ← (← pr a[0]!).get
      let f := a[1]!
      let old := if i == 0 then d.get else if i == 1 then d.set else d.del
      let f := if f matches .none then old else f
      let doc := if d.getDoc && !((if i == 0 then f else d.get) matches .none) then Value.none else d.doc
      let r ← call (typeOf a[0]!) #[if i == 0 then f else d.get, if i == 1 then f else d.set, if i == 2 then f else d.del, doc]
      if let .prop _ := r.prim then (← pr r).modify ({ · with name := d.name })
      return r
  -- staticmethod, classmethod
  for (t, isS) in [(staticT, true), (classmT, false)] do
    let inner (v : Value) : M (Cell Value) := do
      match v.prim with | .staticm r | .classm r => return r.ref Value | _ => typeError "expected a method wrapper"
    -- one whose `__init__` was not called has none
    let set? (v : Value) : M Value := do
      match ← (← inner v).get with | .unbound => raise "RuntimeError" s!"uninitialized {← clsName t} object" | f => return f
    regStatic t "__new__" fun a _ => do let u ← mkU Value.unbound; newObj a[0]! (if isS then .staticm u else .classm u)
    reg t "__init__" fun a kw => do
      if !kw.isEmpty then typeError s!"{← clsName t}() takes no keyword arguments"
      if a.size != 2 then typeError s!"{← clsName t} expected 1 argument, got {a.size - 1}"
      (← inner a[0]!).set a[1]!
      copyWrapped a[0]! a[1]!
      return .none
    reg t "__get__" fun a _ => do
      let f ← set? a[0]!
      if isS then return f
      let c ← match a[2]?.getD .none with | .none => typeOfM a[1]! | c => pure c
      -- chained descriptors
      match f with
      | .obj fc .. => match ← lookupMro fc "__get__" with
        | some g => call g #[f, c, c]
        | none => return .meth c f
      | .bi _ 1 _ | .bi _ 2 _ | .bi _ 3 _ => call (← getattr f "__get__") #[c, c]
      | _ => return methodOf c f
    for n in ["__func__", "__wrapped__"] do regGet t n (fun v => return match ← (← inner v).get with | .unbound => .none | f => f) none true
    regGet t "__isabstractmethod__" fun v => return .bool (← isAbstractFn (← (← inner v).get))
    regGet t "__dict__" instDict (some setOwnDict)
    reg t "__repr__" fun a _ => do
      let f ← (← inner a[0]!).get
      return mkText s!"<{← clsName t}({← if f matches .unbound then pure "<NULL>" else reprV f})>"
    if isS then reg t "__call__" fun a kw => do callKw (← set? a[0]!) (a.extract 1 a.size) kw
    if let .cls r := t then modCls r ({ · with hasDict := true })
  -- super
  -- the class and the object that `super` is given, and the class by which it looks (`supercheck`)
  let given (a : Array Value) (kw : Kw) : M (Value × Value × Value) := do
    if !kw.isEmpty then typeError "super() takes no keyword arguments"
    let chk (c o : Value) : M Value := do
      if !(c matches .cls _) then typeError s!"super() argument 1 must be a type, not {← typeName c}"
      if o matches .none then return .none
      if o matches .cls _ then if ← isSubclassRaw o c then return o
      let t ← typeOfM o
      if ← isSubclassRaw t c then return t
      if let some k ← tryAttr o "__class__" then if k matches .cls _ then if ← isSubclassRaw k c then return k
      typeError "super(type, obj): obj must be an instance or subtype of type"
    match a.size with
    | 1 => do
      let some f ← curFrame.get | raise "RuntimeError" "super(): no current frame"
      if f.code.info.npos == 0 then raise "RuntimeError" "super(): no arguments"
      let self ← rawLoc f 0
      if self matches .unbound then raise "RuntimeError" "super(): arg[0] deleted"
      match f.code.info.slotNames.idxOf? "__class__" with
      | none => raise "RuntimeError" "super(): __class__ cell not found"
      | some i =>
        let c ← rawLoc f i
        if c matches .unbound then raise "RuntimeError" "super(): empty __class__ cell"
        return (c, self, ← chk c self)
    | 2 => return (a[1]!, .none, ← chk a[1]! .none)
    | 3 => return (a[1]!, a[2]!, ← chk a[1]! a[2]!)
    | n => typeError s!"super() expected at most 2 arguments, got {n - 1}"
  -- `__init__` gives them, into a cell, null before; what is most common has them at once, and no cell: where `__class__` need not be asked for, since `__init__` comes after
  regStatic superT "__new__" fun a kw => do
    if isCls a[0]! superT && a.size == 3 && kw.isEmpty then if let .cls c := a[1]! then
      match ← superFits c a[2]! with | .unbound => pure () | t => return .super a[1]! a[2]! t
    newObj a[0]! (.super (.cell (← mkU (Value.tuple #[]))) .unbound .unbound)
  reg superT "__init__" fun a kw => do
    match a[0]! with
    | .super c o t =>
        let (c', o', t') ← given a kw
        if !((← c.is c') && (← o.is o') && (← t.is t')) then raise "NotImplementedError" "a super object that exists cannot take another class or object, nor its object with another __class__"
    | v => if let .super (.cell u) _ _ := v.prim then
        let (c, o, t) ← given a kw
        (u.ref Value).set (.tuple #[c, o, t])
    return .none
  regGet superT "__thisclass__" (fun v => do return match ← superOf v with | some (c, _, _) => c | _ => .none) none true
  regGet superT "__self__" (fun v => do return match ← superOf v with | some (_, s, _) => s | _ => .none) none true
  regGet superT "__self_class__" (fun v => do return match ← superOf v with | some (_, _, t) => t | _ => .none) none true
  reg superT "__get__" fun a _ => do
    match ← superOf a[0]!, a[1]?.getD .none with
    | some (c, .none, _), o => if o matches .none then return a[0]! else call (typeOf a[0]!) #[c, o]
    | _, _ => return a[0]!
  if let .cls r := superT then modCls r ({ · with hasGetattribute := true })
  reg superT "__getattribute__" fun a _ => do
    let n ← strArg a[1]! "attribute name"
    let r ← match ← superOf a[0]! with
      | some (c, s, t) => if s matches .none then objAttr a[0]! n else if n == "__class__" then pure (some (typeOf a[0]!)) else match ← superAttr c s t n with
        | some x => pure (some x)
        | none => objAttr a[0]! n
      | _ => objAttr a[0]! n
    match r with | some x => return x | none => noAttr a[0]! n
  -- modules
  regStatic moduleT "__new__" fun a _ => do
    if isCls a[0]! moduleT then return ← mkModule (← mkU Dict.empty)
    newObj a[0]! .unbound
  reg moduleT "__init__" fun a kw => do
    onlyNamed kw "module()" ["name", "doc"]
    let n := argOr a kw 1 "name" .unbound
    if n matches .unbound then typeError "module() missing required argument 'name' (pos 1)"
    if !(n.prim matches .str _ | .wide _) then typeError s!"module() argument 'name' must be str, not {← typeName n}"
    if let some d ← dictOf? a[0]! then
      for (k, v) in [("__name__", n), ("__doc__", argOr a kw 2 "doc" .none), ("__package__", .none), ("__loader__", .none), ("__spec__", .none)] do putStr d k v
    return .none
  -- `repr()` does not look for these
  for t in [notImplT, ellipsisT, biT, mdescT, wdescT, cdescT, mwrapT, getsetT, memberT, genT, coroT, agenT, superT] do
    regN t "__repr__" 0 0 fun a => return mkText (← reprV a[0]!)
  regN methT "__repr__" 0 0 fun a => return mkText (← reprV a[0]!)
  for t in [biT, mwrapT, methT] do
    regN t "__hash__" 0 0 fun a => return .int (← hashV a[0]!).toInt64.toInt
    for n in ["__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__"] do
      regN t n 1 1 fun a => do
        if !(n == "__eq__" || n == "__ne__") || !isCls (typeOf a[1]!) t then return .notImpl
        return .bool ((← eqv a[0]! a[1]!) == (n == "__eq__"))
  regN moduleT "__repr__" 0 0 fun a => do
    -- an instance of a subclass has its names as attributes
    match a[0]!, ← dictOf? a[0]! with
    | .obj .., some d => return mkText (← reprV (.module d))
    | v, _ => return mkText (← reprV v)
  -- a real module is looked up by `getattr?`; the instances of its subclasses ask here
  if let .cls r := moduleT then modCls r ({ · with hasGetattribute := true })
  reg moduleT "__getattribute__" fun a _ => do
    let n ← strArg a[1]! "attribute name"
    let some d ← dictOf? a[0]! | noAttr a[0]! n
    let r ← match a[0]! with
      | .obj .. => do
        -- an `AttributeError`, that of a property for instance, is forgotten
        match ← tryCatch (objAttr a[0]! n) fun e => do if ← isExc e "AttributeError" then pure none else throw e with
        | some x => pure (some x)
        | none => match ← askStr d "__getattr__" with | .unbound => pure none | g => some <$> call g #[mkText n]
      | v => getattr? v n
    -- the lookup that asked says of what object and of what name
    match r with | some v => return v | none => attrError (← notInModule d n)
  reg moduleT "__dir__" fun a _ => do
    let x ← getattr a[0]! "__dict__"
    let .dict d := x.prim | typeError "<module>.__dict__ is not a dictionary"
    match ← askStr d "__dir__" with
    | .unbound => mkList (← rdDict d).keys
    | f => call f #[]
  regGet moduleT "__annotations__" (fun v => do
    let some d ← dictOf? v | return .none
    match ← askStr d "__annotations__" with
    | .unbound => let x := Value.dict (← mkU Dict.empty); putStr d "__annotations__" x; return x
    | x => return x) (some fun v x => do
    let some d ← dictOf? v | return
    if x matches .unbound then
      if !(← dropStr d "__annotations__") then attrError "__annotations__"
    else putStr d "__annotations__" x)
  -- cells
  regStatic cellT "__new__" fun a _ => return cellV (.cell (← mkU (a[1]?.getD .unbound)))
  regGet cellT "cell_contents" (fun v => do match cell? v with
    | some r => match ← (r.ref Value).get with | .unbound => valueError "Cell is empty" | x => return x
    | _ => return .none) (some fun v x => do if let some r := cell? v then (r.ref Value).set x)
  reg cellT "__repr__" fun a _ => do
    let some r := cell? a[0]! | return .none
    match ← (r.ref Value).get with
    | .unbound => return mkText s!"<cell at {← addrText a[0]!}: empty>"
    | x => return mkText s!"<cell at {← addrText a[0]!}: {← typeName x} object at {← idText x}>"
  for (n, op) in cmpOps do
    reg cellT n fun a _ => do
      match cell? a[0]!, cell? a[1]! with
      | some x, some y => match ← (x.ref Value).get, ← (y.ref Value).get with
        | .unbound, .unbound => return .bool (ordBool op false true)
        | .unbound, _ => return .bool (ordBool op true false)
        | _, .unbound => return .bool (ordBool op false false)
        | x, y => recurse " in comparison" (richcmp op x y)
      | _, _ => return .notImpl
  regV cellT "__hash__" .none
  -- singletons
  let bare (c x : Value) := do
    let n ← clsName c
    regStatic c "__new__" fun a kw => do if a.size > 1 || !kw.isEmpty then typeError s!"{n} takes no arguments" else return x
  bare noneT .none
  regN noneT "__bool__" 0 0 fun _ => return .bool false
  bare ellipsisT .ellipsis
  bare notImplT .notImpl
  reg notImplT "__bool__" fun _ _ => do
    issue "DeprecationWarning" "NotImplemented should not be used in a boolean context"
    return .bool true
  reg ellipsisT "__reduce__" fun _ _ => return .lit "Ellipsis"
  reg notImplT "__reduce__" fun _ _ => return .lit "NotImplemented"

-- ============================================================
-- Generators and iterators
-- ============================================================

def initGens : BaseIO Unit := do
  let gs (v : Value) : M (Nat × U) := do match v with | .gen k r => return (k, r) | _ => typeError "expected a generator"
  let send (v x : Value) : M Value := do
    match ← stepSub v (.ok x) with
    | .inl y => return y
    | .inr r => stopIter r
  for t in [genT, coroT] do
    regN t "send" 1 1 fun a => do
      let (_, r) ← gs a[0]!
      match ← (← genHook.get) r (.ok a[1]!) with
      | some y => return y
      | none => stopGen (← (r.ref GenState).get).ret
    regN t "throw" 1 3 fun a => do
      let (_, r) ← gs a[0]!
      let e ← excOfArgs a
      match ← (← genHook.get) r (.error e) with
      | some y => return y
      | none => stopGen (← (r.ref GenState).get).ret
    regN t "close" 0 0 fun a => do let (k, r) ← gs a[0]!; closeGen k r; return .none
  regN genT "__iter__" 0 0 fun a => return a[0]!
  regN genT "__next__" 0 0 fun a => do
    let (_, r) ← gs a[0]!
    match ← (← genHook.get) r (.ok .none) with
    | some y => return y
    | none => stopGen (← (r.ref GenState).get).ret
  regN coroT "__await__" 0 0 fun a => mkIter "coroutine_wrapper" (.coro a[0]!)
  for t in [genT, coroT, agenT] do
    let st (f : U → GenState → M Value) (v : Value) : M Value := do let (_, r) ← gs v; f r (← (r.ref GenState).get)
    let p := if isCls t genT then "gi" else if isCls t coroT then "cr" else "ag"
    regN t "__del__" 0 0 fun a => do
      try (← closeHook.get) a[0]! catch e => (← unraisableHook.get) e "Exception ignored in: " a[0]!
      return .none
    regGet t (p ++ "_running") (st fun _ s => return .bool (if p == "ag" then s.running else s.status matches .running))
    regGet t (p ++ "_suspended") (st fun _ s => return .bool (s.status matches .suspended))
    regGet t (p ++ "_frame") (fun v => do audit "object.__getattr__" #[v, mkText (p ++ "_frame")]; v |> st fun r s => do
      if s.status matches .done then return .none
      -- the frame of a generator that has not started is at its first line
      if s.status matches .created then markPos s.frame s.pos
      frameObj (if s.frame.gen matches .gen .. then s.frame else { s.frame with gen := .gen (if p == "cr" then 1 else if p == "ag" then 2 else 0) r }))
    regGet t (p ++ "_code") (fun v => do audit "object.__getattr__" #[v, mkText (p ++ "_code")]; v |> st fun _ s => return s.frame.code.self)
    regGet t (if p == "gi" then "gi_yieldfrom" else p ++ "_await") (st fun _ s => return if s.status matches .running then .none else s.sub.getD .none)
    if p == "cr" then regGet t "cr_origin" (st fun _ s => return s.origin)
    regGet t "__name__" (st fun _ s => return mkText s.name) (some fun v x => do
      let (_, r) ← gs v; let s ← needStr "__name__" x; setStatus r ({ · with name := s }))
    regGet t "__qualname__" (st fun _ s => return mkText s.qual) (some fun v x => do
      let (_, r) ← gs v; let s ← needStr "__qualname__" x; setStatus r ({ · with qual := s }))
    if p == "ag" then regClass t "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  -- async generators
  let first (g : Value) : M Unit := do
    let (_, r) ← gs g
    if (← (r.ref GenState).get).hooked then return
    setStatus r ({ · with hooked := true })
    let (ini, fin) ← agenHooks.get
    setStatus r ({ · with finalizer := fin })
    if !(ini matches .none) then discard <| call ini #[g]
  let step (n : String) (g : Value) (mode : Nat) (v : Value) : M Value := do first g; mkIter n (.agen g mode v)
  regN agenT "__aiter__" 0 0 fun a => return a[0]!
  regN agenT "__anext__" 0 0 fun a => step "async_generator_asend" a[0]! 0 .none
  regN agenT "asend" 1 1 fun a => step "async_generator_asend" a[0]! 0 a[1]!
  -- the exception is checked when it is thrown
  regN agenT "athrow" 1 3 fun a => do
    if a.size > 2 then issue "DeprecationWarning" "the (type, exc, tb) signature of athrow() is deprecated, use the single-arg signature instead."
    step "async_generator_athrow" a[0]! 1 (.tuple (a.extract 1 a.size))
  regN agenT "aclose" 0 0 fun a => step "async_generator_athrow" a[0]! 2 .none
  -- iterators
  let noHint := ["memory_iterator", "odict_iterator", "zip", "map", "filter", "enumerate", "callable_iterator", "coroutine_wrapper", "async_generator_asend",
    "async_generator_athrow", "anext_awaitable"]
  let rows := ["line_iterator", "positions_iterator"]
  for (k, t) in iterTypes.toList do
    -- the object as it is: `regN` gives what a subclass is made of
    regRaw t "__iter__" fun a kw => do
      if a.isEmpty then typeError "unbound method __iter__() needs an argument"
      if a.size > 1 || !kw.isEmpty then slotArgs (← clsName t) "__iter__" (a.size - 1) !kw.isEmpty
      return a[0]!
    regN t "__next__" 0 0 fun a => do
      match a[0]! with
      | .iter "async_generator_asend" _ | .iter "async_generator_athrow" _ | .iter "anext_awaitable" _ | .iter "coroutine_wrapper" _ => send a[0]! .none
      | v => match ← iterNext? v with
        | some x => return x
        | none => stopIter .none
    if ["async_generator_asend", "async_generator_athrow", "anext_awaitable", "coroutine_wrapper"].contains k then
      regN t "__await__" 0 0 fun a => return a[0]!
      regN t "send" 1 1 fun a => send a[0]! a[1]!
      regN t "throw" 1 3 fun a => do
        match ← stepSub a[0]! (.error (← excOfArgs a)) true with
        | .inl y => return y
        | .inr r => stopIter r
      regN t "close" 0 0 fun a => do
        let .iter k r := a[0]! | return .none
        if k == "anext_awaitable" then
          if let .agen v _ _ ← (r.ref Iter).get then return ← callMeth (← awaitIter v) "close" #[]
          return .none
        if let .coro (.gen k g) ← (r.ref Iter).get then closeGen k g; return .none
        if let .agen g m _ ← (r.ref Iter).get then (r.ref Iter).set (.agen g (if m == 0 || m == 3 then 5 else 6) .none)
        return .none
    if !noHint.contains k && !rows.contains k && k != "arrayiterator" then regN t "__length_hint__" 0 0 fun a => do
      let .iter _ r := a[0]! | return .int 0
      match ← (← iterRef r).1.get with
      | .arr a i => return .int (a.size - i : Nat)
      | .list l i => return .int ((← rdList l).size - i : Nat)
      | .revList l i => return .int (if i ≤ (← rdList l).size then i else 0)
      | .range _ _ n => return .int n
      | .str s p => return .int (lenP (String.Pos.Raw.extract s p s.rawEndPos))  -- one form: an iterator
      | .dict _ d _ live _ => do if (← rdDict d).live != live then return .int 0 else return .int (← left a[0]!)
      | .set s _ used => do if (← rdSet s).used != used then return .int 0 else return .int (← left a[0]!)
      | .getitem o i => return .int (max 0 ((← pyLen o : Int) - i))
      | .revSeq o _ i => return .int (if (← pyLen o : Int) < i + 1 then 0 else i + 1)
      | .done => return .int 0
      | _ => return .notImpl
    if !rows.contains k then regN t "__reduce__" 0 0 fun a => reduceIter a[0]!
    if k == "zip" || !(noHint.contains k || rows.contains k || k.startsWith "dict_" || k == "set_iterator") then regN t "__setstate__" 1 1 fun a => do
      let .iter _ r := a[0]! | return .none
      let n := (← index a[1]!).toNat
      let (c, _) ← iterRef r
      match ← c.get with
      | .arr a _ => c.set (.arr a (min n a.size))
      | .list l _ => c.set (.list l n)
      | .revList l _ => c.set (.revList l (min ((← index a[1]!) + 1).toNat (← rdList l).size))
      | .getitem o _ => c.set (.getitem o n)
      | .revSeq o xs _ => c.set (.revSeq o xs (max (-1) (min (← index a[1]!) ((← pyLen o : Int) - 1))))
      | .range x st k =>
        let i := min n k
        c.set (.range (x + st * i) st (k - i))
      | .str s _ => c.set (.str s (spell ((points s).toList.take n)).rawEndPos)  -- one form: an iterator
      | _ => pure ()
      return .none
where
  /-- Remaining number of items of a dict or set iterator. -/
  left (v : Value) : M Int := do
    let .iter _ r := v | return 0
    match ← (← iterRef r).1.get with
    | .dict k _ _ live n => return if k ≥ 6 then live else n
    | .set s i _ => return (((← rdSet s).tab.extract i (← rdSet s).tab.size).filter fun e => !(e.k matches .unbound | .dummy)).size
    | _ => return 0
  reduceIter (v : Value) : M Value := do
    let .iter _ r := v | return .none
    let b := builtinHere
    let kind := match v with | .iter k _ => k | _ => ""
    -- finding the function may run code that uses the iterator
    let mut found := none
    if !((← (r.ref Iter).get) matches .map .. | .filter .. | .zip .. | .enum ..) then
      found := some (← b (if kind == "list_reverseiterator" || kind == "reversed" then "reversed" else "iter"))
    let b (n : String) : M Value := do match found with | some f => return f | none => b n
    let (c, whole) ← iterRef r
    let it (x : Value) (i : Option Int) : M Value := do
      return .tuple (#[← b "iter", .tuple #[if i.isSome then whole.getD x else x]] ++ (match i with | some i => #[.int i] | none => #[]))
    match ← c.get with
    | .done => match v with
      | .iter "list_reverseiterator" _ => return .tuple #[← b "reversed", .tuple #[← mkList #[]]]
      | .iter "reversed" _ => return .tuple #[← b "reversed", .tuple #[.tuple #[]]]
      | .iter "list_iterator" _ => it (← mkList #[]) none
      | .iter "str_iterator" _ | .iter "str_ascii_iterator" _ => it (.lit "") none
      | .iter "memory_iterator" _ => typeError "cannot pickle 'memory_iterator' object"
      | _ => if kind.startsWith "dict_" || kind == "set_iterator" || kind == "odict_iterator" then it (← mkList #[]) none else it (.tuple #[]) none
    | .arr a i =>
      let bs : ByteArray := ⟨a.map fun | .int n => n.toNat.toUInt8 | _ => 0⟩
      match v with
      | .iter "bytes_iterator" _ => it (.bytes bs) (some i)
      | .iter "bytearray_iterator" _ => it (.bytearray (← mkU bs)) (some i)
      | _ => it (.tuple a) (some i)
    | .list l i => it (.list l) (some i)
    | .revList l i => return .tuple #[← b "reversed", .tuple #[whole.getD (.list l)], .int ((i : Int) - 1)]
    | .str s p => it (mkText s) (some (lenP (String.Pos.Raw.extract s 0 p)))  -- one form: an iterator
    | .range x st n => return .tuple #[← b "iter", .tuple #[.range x (x + st * n) st], .none]
    | .revSeq o _ i => do
      let f ← b "reversed"
      return .tuple (if i < 0 then #[f, .tuple #[.tuple #[]]] else #[f, .tuple #[o], .int i])
    | .dict k d i live n => do
      let c ← mkIter "x" (.dict k d i live n)
      let xs ← toArr c
      it (← mkList xs) none
    | .set s i used => do let xs ← toArr (← mkIter "x" (.set s i used)); it (← mkList xs) none
    | .map f its => return .tuple #[typeOf v, .tuple (#[f] ++ its)]
    | .filter f i => return .tuple #[typeOf v, .tuple #[f, i]]
    | .zip its strict _ => return .tuple (#[typeOf v, .tuple its] ++ (if strict then #[.bool true] else #[]))
    | .enum i n _ => return .tuple #[typeOf v, .tuple #[i, .int n]]
    | .getitem o i => if kind == "memory_iterator" then typeError "cannot pickle 'memory_iterator' object" else it o (some i)
    | .call f s => return .tuple #[← b "iter", .tuple #[f, s]]
    | .fn .. | .via .. | .agen .. | .coro _ | .held .. => typeError s!"cannot pickle '{← typeName v}' object"

-- ============================================================
-- Code objects, frames, tracebacks
-- ============================================================

def frameOf (v : Value) : M Frame := do
  match v with
  | .obj c _ (.opq u) => if isCls c frameT then return ← (u.ref Frame).get else typeError "expected a frame"
  | _ => typeError s!"expected a frame, got {← typeName v}"
def tbOf (v : Value) : M (Cell TbData) := do
  match v with
  | .obj c _ (.opq u) => if isCls c tracebackT then return u.ref TbData else typeError "expected a traceback"
  | _ => typeError s!"expected a traceback, got {← typeName v}"

mutual
/-- Positions of the statements of a block, in order. -/
partial def blockPos (b : Block) : Array Nat := Id.run do
  let .mk ss ps _ := b
  let mut out := #[]
  for s in ss, p in ps do out := (out.push p) ++ stmtPos s
  return out
partial def stmtPos (s : S) : Array Nat :=
  match s with
  | .ite _ a b | .loop _ a b | .for_ _ _ _ a b => blockPos a ++ blockPos b
  | .with_ _ _ _ b => blockPos b
  | .try_ b hs e f _ => blockPos b ++ (hs.map fun (.mk _ _ _ b) => blockPos b).flatten ++ blockPos e ++ blockPos f
  | .match_ _ cs => (cs.map fun (.mk _ _ _ b) => blockPos b).flatten
  | _ => #[]
end

def isAsyncFor : Block → Bool
  | .mk ss _ _ => match ss[0]? with
    | some (S.try_ _ #[H.mk _ (some (E.const c)) none _] _ _ _) => (isCls c (excT "StopAsyncIteration"))
    | _ => false
/-- Whether a loop is left by a `break` of its body. -/
partial def hasBreak (b : Block) : Bool := match b with
  | .mk ss _ _ => ss.any fun
    | .brk => true
    | .ite _ a b => hasBreak a || hasBreak b
    | .loop _ _ e | .for_ _ _ _ _ e => hasBreak e
    | .with_ _ _ _ b => hasBreak b
    | .try_ b hs e f _ => hasBreak b || hasBreak e || hasBreak f || hs.any fun (.mk _ _ _ b) => hasBreak b
    | .match_ _ cs => cs.any fun (.mk _ _ _ b) => hasBreak b
    | _ => false
/-- Whether the end of a block is out of reach; CPython drops the code that follows. -/
partial def neverEnds (b : Block) : Bool := match b with
  | .mk ss _ _ => ss.any fun
    | .ret _ | .raise .. | .brk | .cont => true
    | .ite _ a b => neverEnds a && neverEnds b
    | .loop (.const v) b _ => (v matches .bool true) && !hasBreak b
    | .try_ b hs e f _ => neverEnds f || ((neverEnds b || neverEnds e) && hs.all fun (.mk _ _ _ b) => neverEnds b)
    | _ => false
mutual
/-- Lines of a block that begin something, with the constructs around each: statement, branch, and why the
    branch cannot be entered from outside (`""` if it can). -/
partial def jumpLines (b : Block) (up : List (Nat × Nat × String)) : Array (Nat × List (Nat × Nat × String)) := Id.run do
  let .mk ss ps _ := b
  let mut out := #[]
  for h : i in [0:ss.size] do
    if ps[i]! != 0 then out := out.push (ps[i]!, up)
    out := out ++ jumpLinesIn ss[i] i up
    if neverEnds (.mk #[ss[i]] #[0] false) then break
  return out
partial def jumpLinesIn (s : S) (i : Nat) (up : List (Nat × Nat × String)) : Array (Nat × List (Nat × Nat × String)) :=
  let sub (k : Nat) (why : String) (b : Block) := jumpLines b ((i, k, why) :: up)
  match s with
  | .loop _ a b => sub 0 (if isAsyncFor a then "can't jump into the body of a for loop" else "") a ++ sub 1 "" b
  | .ite _ a b => sub 0 "" a ++ sub 1 "" b
  | .for_ _ _ _ a b => sub 0 "can't jump into the body of a for loop" a ++ sub 1 "" b
  | .with_ _ _ _ b => sub 0 "incompatible stacks" b
  | .try_ b hs e f _ =>
    let no := "can't jump into an 'except' block as there's no exception"
    let into := match b with
      -- `async with`
      | .mk #[.try_ _ #[.mk _ (some (.const c)) none _] _ _ _] _ _ => if (isCls c baseExcT) then "incompatible stacks" else ""
      | _ => ""
    sub 0 into b ++ (hs.mapIdx fun j (.mk p _ _ b) => #[(p, (i, j + 3, no) :: up)] ++ sub (j + 3) no b).flatten ++ sub 1 "" e ++ sub 2 "" f
  | .match_ _ cs => (cs.mapIdx fun j (.mk _ _ _ b) => sub j "" b).flatten
  | _ => #[]
end

/-- A jump to another line may lead where the compiler takes variables to be bound. -/
def bindMissing (f : Frame) : M Unit := do
  let names := f.code.info.slotNames
  let raw ← f.locals.get
  let mut missing := #[]
  for h : i in [0:names.size] do
    if !names[i].startsWith slotMark && raw[i]! matches .unbound then missing := missing.push i
  if !missing.isEmpty then
    issue "RuntimeWarning" s!"assigning None to {missing.size} unbound local{if missing.size == 1 then "" else "s"}"
    for i in missing do f.locals.modify (·.set! i .none)

/-- Makes a frame that runs bytecode go on at a line. -/
initialize codeJump : Cell (Frame → Int → M Unit) ← mkCell fun _ _ => raise "NotImplementedError" "bytecode"

/-- Assignment to `f_lineno`. -/
def setLine (f : Frame) (v : Value) : M Value := do
  if v matches .unbound then raise "AttributeError" "cannot delete attribute"
  let .int l := v | valueError "lineno must be an integer"
  match ← traceEvent.get with
  | "" => valueError "f_lineno can only be set in a trace function"
  | "line" => pure ()
  | "call" => valueError "can't jump from the 'call' trace event of a new frame"
  | "resume" | "yield" => raise "NotImplementedError" "jumping to another line of a suspended generator is not supported"
  | "c_call" | "c_return" => valueError "can't jump during a call"
  | _ => valueError "can only jump from a 'line' trace event"
  if !((← tracedFrame.get).any (sameFrame · f)) then raise "NotImplementedError" "jumping to another line is supported in the running frame only"
  if l > 0x7fffffff || l < -0x80000000 then valueError "lineno out of range"
  if l < f.code.info.line then valueError s!"line {l} comes before the current code block"
  if f.code.info.coded then
    (← codeJump.get) f l
    return .none
  let all := jumpLines f.code.body []
  let some new := (all.filterMap fun (p, _) => if (posLine p : Int) ≥ l then some (posLine p) else none).min?
    | valueError s!"line {l} comes after the current code block"
  let cur ← framePos f
  -- the innermost statement, when at another of its lines
  let near := all.foldl (init := 0) fun n (p, _) => if posLine p ≤ posLine cur then max n (posLine p) else n
  let here := (((all.find? (·.1 == cur)).orElse fun _ => all.findRev? (posLine ·.1 == near)).map (·.2)).getD []
  let here := here.reverse
  let rec common : List (Nat × Nat × String) → List (Nat × Nat × String) → List (Nat × Nat × String)
    | x :: xs, y :: ys => if x.1 == y.1 && x.2.1 == y.2.1 then common xs ys else y :: ys
    | _, r => r
  -- a line in the middle of a statement
  if (new : Int) != l then forEach (← callMeth f.code.self "co_lines" #[]) fun t => do
    if let .tuple #[_, _, .int n] := t then
      if n ≥ l && n < new && n != f.code.info.line then valueError "can't jump into the middle of a statement: incompatible stacks"
    return true
  let mut why := ""
  let mut ok := false
  for (p, up) in all do
    if posLine p == new then
      match (common here up.reverse).reverse.find? (·.2.2 != "") with
      | none => ok := true
      | some w => why := w.2.2
  if !ok then
    let kinds (x : List (Nat × Nat × String)) := (x.map (·.2.2)).filter (· != "")
    if all.any fun (p, up) => posLine p == new && kinds up.reverse == kinds here then
      raise "NotImplementedError" "jumping from a block to another of the same kind is not supported"
    valueError why
  bindMissing f
  jumpTo.set (some new)
  return .none

/-- Code unit at a position of a code object (see `Bytecode/CodeType.lean`, which also has the attributes about bytecode): the first one there if `first`,
else the one that runs something. -/
initialize codeUnit : Cell (Value → Nat → Bool → M Nat) ← mkCell fun _ _ _ => pure 0
def posIndex (code : Value) (p : Nat) (first : Bool := false) : M Nat := do (← codeUnit.get) code p first

/-- The unit that suspends a generator at a position, or that made it (`none`). -/
initialize yieldUnit : Cell (Value → Option Nat → M (Option Nat)) ← mkCell fun _ _ => pure none
/-- `f_lasti` of a frame that stands at `p`. `created`: that of a generator that has not started, `suspended`: of one that waits in a `yield`. -/
def lastiAt (f : Frame) (p : Nat) (created suspended : Bool) : M Int := do
  if p == 0 then return -1
  if let some (i, q) ← notedUnit f then if q == p then return 2 * i
  if created || suspended then if let some i ← (← yieldUnit.get) f.code.self (if created then none else some p) then return 2 * i
  return 2 * (← posIndex f.code.self p)

def initCode : BaseIO Unit := do
  Mon.offsetHook.set fun c p => return 2 * (← match Mon.exact? p with | some i => pure (i : Int) | none => posIndex c p true)
  let get (n : String) (f : CodeInfo → Value) := regGet codeT n (fun v => return f (← codeOf v).info) none true
  get "co_name" fun i => mkText i.name
  get "co_qualname" fun i => mkText i.qual
  get "co_filename" fun i => mkText i.file
  get "co_firstlineno" fun i => .int i.line
  get "co_argcount" fun i => .int i.npos
  get "co_posonlyargcount" fun i => .int i.nposonly
  get "co_kwonlyargcount" fun i => .int i.nkw
  get "co_flags" fun i => .int i.flags
  reg codeT "__repr__" fun a _ => do
    let i := (← codeOf a[0]!).info
    return mkText s!"<code object {i.name} at {← addrText a[0]!}, file \"{i.file}\", line {i.line}>"
  -- frames
  let fget (n : String) (f : Frame → M Value) (s : Option (Frame → Value → M Unit) := none) (member := false) :=
    regGet frameT n (fun v => do f (← frameOf v)) (s.map fun s v x => do s (← frameOf v) x) member
  regGet frameT "f_code" (fun v => do audit "object.__getattr__" #[v, .lit "f_code"]; return (← frameOf v).code.self) none true
  fget "f_globals" (fun f => globalsOf f.globals f.builtins) none true
  fget "f_builtins" (fun f => builtinsOf f.builtins) none true
  fget "f_locals" localsOf
  fget "f_back" fun f => do
    -- a frame that is running knows its caller better than a stored one
    let mut cur ← curFrame.get
    repeat
      match cur with
      | some c =>
        if sameFrame c f then match c.back with | some b => return ← frameObj b | none => return .none
        cur := c.back
      | none => break
    let some b := f.back | return .none
    -- that of a generator has a caller while it runs, and keeps the last one
    if let .gen _ r ← frameGen f then if !((← (r.ref GenState).get).status matches .done) then return .none
    frameObj b
  fget "f_lineno" (fun f => do let p ← framePos f; return if p == 0 && f.code.info.raw.isSome then .none else .int (if p == 0 then f.code.info.line else posLine p)) (some fun f x => discard <| setLine f x)
  fget "f_lasti" (fun f => do
    let status ← match ← frameGen f with | .gen _ r => do pure (← (r.ref GenState).get).status | _ => pure .running
    return .int (← lastiAt f (← framePos f) (status matches .created) (status matches .suspended)))
  let slot (n : String) (d : Value) := fget n (fun f => return ((← rdDict (← frameDict f)).getStr? n).getD d) (some fun f x => do
    modDict (← frameDict f) (·.setStr n (if x matches .unbound then .none else x)))
  slot "f_trace" .none
  slot "f_trace_lines" (.bool true)
  fget "f_trace_opcodes" (fun f => return ((← rdDict (← frameDict f)).getStr? "f_trace_opcodes").getD (.bool false)) (some fun f x => do
    let .bool b := x | typeError "attribute value type must be bool"
    if b then opcodesSet.set true
    modDict (← frameDict f) (·.setStr "f_trace_opcodes" x))
  regO frameT "clear" 0 fun a => do
    let f ← frameOf a[0]!
    for top in #[← curFrame.get] ++ (← (← otherFrames.get)).map (some ·.1) do
      let mut cur := top
      repeat
        match cur with
        | some c =>
          if sameFrame c f then raise "RuntimeError" "cannot clear an executing frame"
          cur := c.back
        | none => break
    if let g@(.gen k r) ← frameGen f then
      let status := (← (r.ref GenState).get).status
      closeGen k r
      if status == .created && k == 1 then warnUnawaited g
      -- as in CPython 3.12, the variables of one that had not ended stay
      if status != .done then return .none
    let n := f.code.info.slotNames.size
    let l ← f.locals.get
    f.locals.set ((Array.replicate n Value.unbound) ++ l.extract n l.size)
    -- the trace function first
    let u ← frameDict f
    let trace := (← rdDict u).getStr? "f_trace"
    modDict u fun d => if trace.isSome then d.setStr "f_trace" .none else d
    endAll (trace.toArray ++ l.extract 0 n)
    return .none
  reg frameT "__repr__" fun a _ => do
    let f ← frameOf a[0]!
    return mkText s!"<frame at {← addrText a[0]!}, file {strRepr f.code.info.file}, line {posLine (← framePos f)}, code {f.code.info.name}>"
  -- tracebacks
  regStatic tracebackT "__new__" fun a kw => do
    onlyNamed kw "TracebackType()" ["tb_next", "tb_frame", "tb_lasti", "tb_lineno"]
    let nx := argOr a kw 1 "tb_next" .none
    if !(nx matches .none) then
      if !isCls (typeOf nx) tracebackT then typeError s!"expected traceback object or None, got '{← typeName nx}'"
    let fv := argOr a kw 2 "tb_frame" .none
    if !isCls (typeOf fv) frameT then typeError s!"TracebackType() argument 'tb_frame' must be frame, not {← typeName fv}"
    let lasti ← index (argOr a kw 3 "tb_lasti" .none)
    let l := (← index (argOr a kw 4 "tb_lineno" .none)).toNat
    mkObj tracebackT (.opq (← mkU ({ frame := ← frameOf fv, pos := packPos l l 0 0, next := nx, lasti := some lasti } : TbData)))
  regGet tracebackT "tb_frame" (fun v => do frameObj (← (← tbOf v).get).frame) none true
  regGet tracebackT "tb_lineno" fun v => do
    let l := posLine (← (← tbOf v).get).pos
    return if l == 0 then .none else .int l
  regGet tracebackT "tb_lasti" (fun v => do let d ← (← tbOf v).get; if let some i := d.lasti then return .int i else return .int (2 * (← posIndex d.frame.code.self d.pos))) none true
  regGet tracebackT "tb_next" (fun v => return (← (← tbOf v).get).next) (some fun v x => do
    if x matches .unbound then typeError "can't delete tb_next attribute"
    if !(x matches .none) then
      if !isCls (typeOf x) tracebackT then typeError s!"expected traceback object, got '{← typeName x}'"
    let mut c := x
    repeat
      if c matches .none then break
      if (← c.is v) then valueError "traceback loop detected"
      c := (← (← tbOf c).get).next
    (← tbOf v).modify ({ · with next := x }))
  reg tracebackT "__dir__" fun _ _ => mkList #[.lit "tb_frame", .lit "tb_next", .lit "tb_lasti", .lit "tb_lineno"]

-- ============================================================
-- Weak references
-- ============================================================

def initWeak : BaseIO Unit := do
  -- the first slot: the callback
  if let .cls r := weakT then modCls r ({ · with nslots := 1 })
  let wd (v : Value) : M (Cell WeakData) := do match v.prim with | .weak r => return r.ref WeakData | _ => typeError "expected a weak reference"
  let target (v : Value) : M (Option Value) := do weakGet (← (← wd v).get)
  regStatic weakT "__new__" fun a _ => do
    if a.size < 2 then typeError s!"__new__ expected at least 1 argument, got {a.size - 1}"
    if a.size > 3 then typeError s!"__new__ expected at most 2 arguments, got {a.size - 1}"
    mkWeak a[0]! a[1]! (a[2]?.getD .none) (if isCls a[0]! weakT && (a[2]?.getD .none) matches .none then 1 else 0)
  reg weakT "__init__" fun a kw => do
    if !kw.isEmpty then typeError "ref() takes no keyword arguments"
    if a.size > 3 then typeError s!"__init__ expected at most 2 arguments, got {a.size - 1}"
    return .none
  reg weakT "__call__" fun a kw => do
    if a.size > 1 || !kw.isEmpty then typeError s!"weakref.__call__() takes no arguments"
    return (← target a[0]!).getD .none
  regGet weakT "__callback__" (fun v => do weakCallback (← (← wd v).get)) none true
  let cmp (op : CmpOp) (a : Array Value) : M Value := do
    if !(a[1]!.prim matches .weak _) then return .notImpl
    match ← target a[0]!, ← target a[1]! with
    | some x, some y => recurse " in comparison" (richcmp op x y)
    | _, _ => return .bool ((← a[0]!.is a[1]!) == (op == .eq))
  reg weakT "__eq__" fun a _ => cmp .eq a
  reg weakT "__ne__" fun a _ => cmp .notEq a
  reg weakT "__hash__" fun a _ => do
    let .weak w := a[0]!.prim | typeError "expected a weak reference"
    return .int (← hashWeak w).toInt64.toInt
  reg weakT "__repr__" fun a _ => do
    match ← target a[0]! with
    | none => return mkText s!"<weakref at {← addrText a[0]!}; dead>"
    | some x =>
      let n ← match ← lookupMro (← typeOfM x) "__name__" with
        | some d => match ← bind d x (← typeOfM x) with | .str s | .wide s => pure s!" ({s})" | _ => pure ""
        | none => pure ""
      return mkText s!"<weakref at {← addrText a[0]!}; to '{← typeName x}' at {← idText x}{n}>"
  regClass weakT "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!

end LeanPython.VM
