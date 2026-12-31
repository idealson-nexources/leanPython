/- `abstract.h` and the functions of `object.h` that work on any object: the operators, protocols and calls of the interpreter. -/
import LeanPython.VM.Capi.Direct
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 toI)
open LeanPython.AST (BinOp CmpOp UnaryOp)

/-- A built-in function. -/
def bltn (n : String) (a : Array Value) : M Value := do
  let some f := (← rdDict builtinsD).getStr? n | raise "RuntimeError" s!"lost builtins.{n}"
  call f a
/-- Body of an exported function that returns a boolean, or -1 with an exception. -/
@[inline] def bool0 (act : M Bool) : BaseIO USize := api (0 - 1) do return ofBool (← act)
/-- Body of an exported function that returns a boolean and cannot fail: an exception counts as false. -/
@[inline] def test (act : M Bool) : BaseIO USize := do
  syncIn.toBaseIO >>= fun _ => pure ()
  let r ← match ← act.toBaseIO with | .ok b => pure b | .error _ => pure false
  syncOut
  return ofBool r
@[inline] def size0 (act : M Int) : BaseIO USize := api (0 - 1) do return Ffi.usz (← act)
def sz (n : USize) : Value := .int (toI n)
/-- Does the type of a value have this special method? -/
def has (v : Value) (n : Nm) : M Bool := return (← special v n).isSome

-- ============================================================
-- Objects
-- ============================================================

@[export PyObject_Type] def objectType (o : USize) : BaseIO USize := leaf 0 do
  if o == 0 then raise "SystemError" "null argument to internal routine"
  let t ← tyOf o
  incRef t
  return t
/-- CPython allows `C_RECURSION_LIMIT` calls from C to the interpreter in progress. `units`: 0 for what counts itself. -/
def deeper {α : Type} (act : M α) (units : Nat := 1) : M α := do
  let n ← cDepth.get
  if n + units > cLimit then raise "RecursionError" "maximum recursion depth exceeded while calling a Python object"
  cDepth.set (n + units)
  let r ← act.toBaseIO
  -- what the call dropped is finalized before C goes on (greenlet: on the same stack)
  pending
  cDepth.set n
  match r with | .ok r => return r | .error e => throw e

@[export PyObject_Repr] def objectRepr (o : USize) : BaseIO USize := obj do if o == 0 then return .lit "<NULL>" else deeper (reprObj (← fromC o)) 0
@[export PyObject_Str] def objectStr (o : USize) : BaseIO USize := do
  let r ← directStr o
  if r != noWay then return r
  obj do if o == 0 then return .lit "<NULL>" else deeper (strObj (← fromC o)) 0
@[export PyObject_ASCII] def objectAscii (o : USize) : BaseIO USize := obj do if o == 0 then return .lit "<NULL>" else
  let r ← reprObj (← fromC o)
  let some s := r.prim.text? | return r
  let plain : Bool := s.all fun (c : Char) => c.toNat < 128
  if plain then return r else textOk s 12; return mkText (asciiText s)
@[export PyObject_Bytes] def objectBytes (o : USize) : BaseIO USize := obj do
  if o == 0 then return .bytes "<NULL>".toUTF8
  let v ← fromC o
  if v matches .bytes _ then return v
  if let some f ← special v "__bytes__" then
    let r ← call f #[v]
    if !(r.prim matches .bytes _) then typeError s!"__bytes__ returned non-bytes (type {← typeName r})"
    return r
  bytesFrom v
where
  bytesFrom (v : Value) : M Value := do
    if v.prim matches .str _ | .wide _ then typeError s!"cannot convert '{← typeName v}' object to bytes"
    if (← index? v).isNone then return ← call bytesT #[v]
    -- `bytes(v)` would make that many zeros
    if let some b ← bytesOf? v then return .bytes b
    if !(← has v "__iter__") then typeError s!"cannot convert '{← typeName v}' object to bytes"
    call bytesT #[← mkList (← toArr v)]
@[extern c inline "({ extern size_t PyType_Ready(size_t); PyType_Ready(#1); })"] private opaque readyC (t : USize) : BaseIO USize
@[export PyObject_Hash] def objectHash (o : USize) : BaseIO USize := do
  -- a type is made ready by its first use
  let t ← tyOf o
  if (← peek (t + Off.ty.tp_dict)) == 0 then if (← readyC t).toUInt32 != 0 then return 0 - 1
  api (0 - 1) do
    let v ← fromC o
    if !(v matches .str _ | .wide _) then return (← hashV v).toUSize
    -- it stays in the block, where Cython compares it
    let h ← peek (o + Off.ascii.hash)
    if h != 0 - 1 then return h
    let h ← hashV v
    poke (o + Off.ascii.hash) h.toUSize
    return h.toUSize
@[export PyObject_HashNotImplemented] def objectHashNot (o : USize) : BaseIO USize := leaf (0 - 1) do typeError s!"unhashable type: '{← nameOf o}'"
/-- Number of items that the block of a list, tuple or bytes tells; a class made of one may have its own `__len__`. -/
@[inline] def quickSize (o : USize) : BaseIO (Option USize) := do
  if o == 0 then return none
  let fl ← flagsOf (← tyOf o)
  if fl &&& (fTuple ||| fList ||| fBytes) != 0 && fl &&& fHeap == 0 then return some (← peek (o + 16)) else return none
@[export PyObject_IsTrue] def objectIsTrue (o : USize) : BaseIO USize := do
  if o == trueC then return 1
  if o == falseC || o == noneC then return 0
  if let some n ← quickSize o then return if n != 0 then 1 else 0
  if o != 0 then if (← tyOf o) == (← intTy) then return if (← peek (o + Off.long.lv_tag)) ≥ 8 then 1 else 0
  let r ← directTrue o
  if r != noWay then return if r == 2 then 1 else r
  bool0 do truthy (← fromC o)
@[export PyObject_Not] def objectNot (o : USize) : BaseIO USize := do
  if o == trueC then return 0
  if o == falseC || o == noneC then return 1
  let r ← directTrue o
  if r != noWay then return if r == 2 then 0 else if r == 0 then 1 else r
  bool0 do return !(← truthy (← fromC o))
@[export PyCallable_Check] def callableCheck (o : USize) : BaseIO USize := do if o == 0 then return 0 else test do isCallable (← fromC o)
@[export PyObject_Dir] def objectDir (o : USize) : BaseIO USize := obj do if o == 0 then bltn "dir" #[] else bltn "dir" #[← fromC o]
@[export PyObject_SelfIter] def selfIter (o : USize) : BaseIO USize := do incRef o; return o

def cmpOf (op : UInt32) : M CmpOp := match op with
  | 0 => pure .lt | 1 => pure .ltE | 2 => pure .eq | 3 => pure .notEq | 4 => pure .gt | 5 => pure .gtE
  | _ => raise "SystemError" "bad argument to internal function"
@[export PyObject_RichCompare] def richCompare (a b : USize) (op : UInt32) : BaseIO USize := obj do
  if a == 0 || b == 0 then raise "SystemError" "bad argument to internal function"
  richcmp (← cmpOf op) (← fromC a) (← fromC b)
@[export PyObject_RichCompareBool] def richCompareBool (a b : USize) (op : UInt32) : BaseIO USize := do
  if a == b then
    if op == 2 then return 1
    if op == 3 then return 0
  bool0 do
    let x ← fromC a
    let y ← fromC b
    -- two blocks may stand for one object: a NaN is equal to itself here
    if op == 2 then eqv x y
    else if op == 3 && keyEqFast x y == some true then return false
    else truthy (← richcmp (← cmpOf op) x y)

def isAttrErr (e : Value) : BaseIO Bool := isExc e "AttributeError"
@[export PyObject_GetAttr] def getAttrC (o n : USize) : BaseIO USize := do
  let .ok name ← (attrName n).toBaseIO | obj do getattr (← fromC o) (← attrName n)
  let r ← boundTo o (← classHas o name)
  if r != noWay then return r
  obj do getattr (← fromC o) name
@[export PyObject_GetAttrString] def getAttrS (o n : USize) : BaseIO USize := do
  let r ← directAttr o n
  if r != noWay then return r
  obj do getattr (← fromC o) (← nameAt n)
@[export PyObject_HasAttr] def hasAttrC (o n : USize) : BaseIO USize := test do return (← tryAttr (← fromC o) (← attrName n)).isSome
@[export PyObject_HasAttrString] def hasAttrS (o n : USize) : BaseIO USize := test do return (← tryAttr (← fromC o) (.of (← textAt n))).isSome
def setAttrV (o v : USize) (n : Nm) : M Unit := do if v == 0 then delattr (← fromC o) n else setattr (← fromC o) n (← fromC v)
@[export PyObject_SetAttr] def setAttrC (o n v : USize) : BaseIO USize := int0 do setAttrV o v (← attrName n)
@[export PyObject_SetAttrString] def setAttrS (o n v : USize) : BaseIO USize := int0 do setAttrV o v (.of (← textAt n))
/-- 1 with the attribute, 0 and no exception if there is none, -1 for another exception. -/
@[export PyLean_PyObject_LookupAttr] def lookupAttr (o n res : USize) : BaseIO USize := api (0 - 1) do
  poke res 0
  match ← classHas o (← attrName n) with
  | .unbound | .dummy => pure ()
  | v =>
    let r ← boundTo o v
    if r != noWay then
      if r == 0 then if let some e ← getErr then if ← isAttrErr e then return 0 else throw e
      poke res r
      return 1
  match ← tryAttr (← fromC o) (← attrName n) with
  | some v => poke res (← toC v); return 1
  | none => return 0
/-- 1 with a function that takes the object first, 0 with the attribute itself (or NULL and an exception). -/
@[export PyLean_PyObject_GetMethod] def getMethod (o n res : USize) : BaseIO USize := api 0 do
  poke res 0
  poke res (← toC (← getattr (← fromC o) (← attrName n)))
  return 0

-- ============================================================
-- Sizes, items
-- ============================================================

def sizeC (o : USize) : BaseIO USize := do
  if let some n ← quickSize o then return n
  size0 do return (← pyLen (← fromC o) : Nat)
@[export PyObject_Size] def objectSize (o : USize) : BaseIO USize := sizeC o
@[export PyObject_Length] def objectLength (o : USize) : BaseIO USize := sizeC o
@[export PyObject_LengthHint] def objectHint (o dflt : USize) : BaseIO USize := size0 do lengthHint (← fromC o) (toI dflt)
@[export PyLean_PyObject_HasLen] def hasLen (o : USize) : BaseIO USize := test do has (← fromC o) "__len__"
@[export PyObject_GetItem] def getItemC (o k : USize) : BaseIO USize := obj do getitem (← fromC o) (← fromC k)
@[export PyObject_SetItem] def setItemC (o k v : USize) : BaseIO USize := int0 do
  let d ← fromC o
  -- the key itself, as `PyDict_SetItem`
  if let .dict r := d then if (← rdDict r).begun then modDict r (·.own)
  setitem d (← fromC k) (← fromC v)
@[export PyObject_DelItem] def delItemC (o k : USize) : BaseIO USize := int0 do delitem (← fromC o) (← fromC k)
@[export PyObject_DelItemString] def delItemS (o k : USize) : BaseIO USize := int0 do delitem (← fromC o) (mkText (← textAt k))
@[export PyObject_GetIter] def getIterC (o : USize) : BaseIO USize := obj do getIter (← fromC o)
@[export PyObject_GetAIter] def getAIterC (o : USize) : BaseIO USize := obj do bltn "aiter" #[← fromC o]
@[export PyObject_Format] def objectFormat (o spec : USize) : BaseIO USize := obj do
  let s ← if spec == 0 then pure (Value.lit "") else fromC spec
  if !(s.prim matches .str _ | .wide _) then raise "SystemError" s!"Format specifier must be a string, not {← typeName s}"
  formatObj (← fromC o) s
@[extern c inline "({ extern char PyType_Type[]; (size_t)PyType_Type; })"] private opaque typeTyP (u : Unit) : USize
@[export PyObject_IsInstance] def isInstanceC (o c : USize) : BaseIO USize := do
  let t ← tyOf o
  if t == c then return 1
  -- as in C, without a reference to the object: `tp_dealloc` may ask
  if (← tyOf c) == typeTyP () then
    let (a, b) := (← peek (t + Off.ty.tp_cache), ← peek (c + Off.ty.tp_cache))
    if a != 0 && b != 0 then if let (.cls a, .cls b) := (← getV a, ← getV b) then if ← inMro a b then return 1
  bool0 do isInstance (← fromC o) (← fromC c)
@[export PyObject_IsSubclass] def isSubclassC (o c : USize) : BaseIO USize := do
  if o == c then return 1
  bool0 do isSubclass (← fromC o) (← fromC c)
@[export PyLean_PyObject_RealIsInstance] def realIsInstance (o c : USize) : BaseIO USize := bool0 do
  let v ← fromC o; let k ← fromC c
  if !(k matches .cls _) then return ← isInstance v k
  if ← isSubclassRaw (← typeOfM v) k then return true
  instByClass v k
@[export PyLean_PyObject_RealIsSubclass] def realIsSubclass (o c : USize) : BaseIO USize := bool0 do plainSubclass (← fromC o) (← fromC c)

-- ============================================================
-- Numbers
-- ============================================================

@[inline] def bin (op : BinOp) (a b : USize) (inplace : Bool := false) : BaseIO USize := obj do
  let x ← fromC a; let y ← fromC b
  if inplace then augment op x y else binop op x y
@[export PyNumber_Add] def nAdd (a b : USize) : BaseIO USize := bin .add a b
@[export PyNumber_Subtract] def nSub (a b : USize) : BaseIO USize := bin .sub a b
@[export PyNumber_Multiply] def nMul (a b : USize) : BaseIO USize := bin .mult a b
@[export PyNumber_MatrixMultiply] def nMat (a b : USize) : BaseIO USize := bin .matMult a b
@[export PyNumber_FloorDivide] def nFloor (a b : USize) : BaseIO USize := bin .floorDiv a b
@[export PyNumber_TrueDivide] def nDiv (a b : USize) : BaseIO USize := bin .div a b
@[export PyNumber_Remainder] def nMod (a b : USize) : BaseIO USize := bin .mod a b
@[export PyNumber_Lshift] def nLsh (a b : USize) : BaseIO USize := bin .lShift a b
@[export PyNumber_Rshift] def nRsh (a b : USize) : BaseIO USize := bin .rShift a b
@[export PyNumber_And] def nAnd (a b : USize) : BaseIO USize := bin .bitAnd a b
@[export PyNumber_Or] def nOr (a b : USize) : BaseIO USize := bin .bitOr a b
@[export PyNumber_Xor] def nXor (a b : USize) : BaseIO USize := bin .bitXor a b
@[export PyNumber_InPlaceAdd] def niAdd (a b : USize) : BaseIO USize := bin .add a b true
@[export PyNumber_InPlaceSubtract] def niSub (a b : USize) : BaseIO USize := bin .sub a b true
@[export PyNumber_InPlaceMultiply] def niMul (a b : USize) : BaseIO USize := bin .mult a b true
@[export PyNumber_InPlaceMatrixMultiply] def niMat (a b : USize) : BaseIO USize := bin .matMult a b true
@[export PyNumber_InPlaceFloorDivide] def niFloor (a b : USize) : BaseIO USize := bin .floorDiv a b true
@[export PyNumber_InPlaceTrueDivide] def niDiv (a b : USize) : BaseIO USize := bin .div a b true
@[export PyNumber_InPlaceRemainder] def niMod (a b : USize) : BaseIO USize := bin .mod a b true
@[export PyNumber_InPlaceLshift] def niLsh (a b : USize) : BaseIO USize := bin .lShift a b true
@[export PyNumber_InPlaceRshift] def niRsh (a b : USize) : BaseIO USize := bin .rShift a b true
@[export PyNumber_InPlaceAnd] def niAnd (a b : USize) : BaseIO USize := bin .bitAnd a b true
@[export PyNumber_InPlaceOr] def niOr (a b : USize) : BaseIO USize := bin .bitOr a b true
@[export PyNumber_InPlaceXor] def niXor (a b : USize) : BaseIO USize := bin .bitXor a b true
@[export PyNumber_Divmod] def nDivmod (a b : USize) : BaseIO USize := obj do bltn "divmod" #[← fromC a, ← fromC b]
@[export PyNumber_Power] def nPow (a b c : USize) : BaseIO USize := obj do
  let c ← fromC c
  if c matches .none then binop .pow (← fromC a) (← fromC b) else bltn "pow" #[← fromC a, ← fromC b, c]
@[export PyNumber_InPlacePower] def niPow (a b c : USize) : BaseIO USize := obj do
  let c ← fromC c
  if c matches .none then return ← augment .pow (← fromC a) (← fromC b)
  -- `__ipow__` is given no third argument
  let x ← fromC a
  if x matches .obj .. then if let some f ← special x "__ipow__" then
    let r ← call f #[x, ← fromC b]
    if !(r matches .notImpl) then return r
  bltn "pow" #[← fromC a, ← fromC b, c]
@[export PyNumber_Negative] def nNeg (a : USize) : BaseIO USize := obj do unop .uSub (← fromC a)
@[export PyNumber_Positive] def nPos (a : USize) : BaseIO USize := obj do unop .uAdd (← fromC a)
@[export PyNumber_Invert] def nInv (a : USize) : BaseIO USize := obj do unop .invert (← fromC a)
@[export PyNumber_Absolute] def nAbs (a : USize) : BaseIO USize := obj do bltn "abs" #[← fromC a]
@[export PyNumber_Check] def nCheck (o : USize) : BaseIO USize := if o == 0 then pure 0 else test do
  let v ← fromC o
  if v.prim matches .int _ | .bool _ | .float _ | .complex .. then return true
  return (← has v "__index__") || (← has v "__int__") || (← has v "__float__")
@[export PyIndex_Check] def indexCheck (o : USize) : BaseIO USize := test do
  let v ← fromC o
  if v matches .int _ | .bool _ then return true else has v "__index__"
/-- What `__index__` gives, an exact int. -/
@[export PyNumber_Index] def nIndex (o : USize) : BaseIO USize := obj do return .int (← index (← fromC o))
@[export PyLean_PyNumber_Index] def nIndex_ (o : USize) : BaseIO USize := obj do
  let v ← fromC o
  if v.prim matches .int _ | .bool _ then return v else return .int (← index v)
@[export PyNumber_Long] def nLong (o : USize) : BaseIO USize := obj do
  let v ← fromC o
  if v matches .int _ then return v else call intT #[v]
@[export PyNumber_Float] def nFloat (o : USize) : BaseIO USize := obj do
  let v ← fromC o
  if v matches .float _ then return v else call floatT #[v]
@[export PyNumber_ToBase] def nToBase (o : USize) (base : UInt32) : BaseIO USize := obj do
  let n := Value.int (← index (← fromC o))
  match base with
  | 2 => bltn "bin" #[n] | 8 => bltn "oct" #[n] | 16 => bltn "hex" #[n] | 10 => strObj n
  | _ => raise "SystemError" "PyNumber_ToBase: base must be 2, 8, 10 or 16"
@[export PyNumber_AsSsize_t] def nAsSsize (o err : USize) : BaseIO USize := api (0 - 1) do
  let v ← fromC o
  let n ← index v
  if -0x8000000000000000 ≤ n && n < 0x8000000000000000 then return Ffi.usz n
  if err == 0 then return if n < 0 then 0x8000000000000000 else 0x7FFFFFFFFFFFFFFF
  throw (← call (← fromC err) #[mkText s!"cannot fit '{← typeName v}' into an index-sized integer"])

-- ============================================================
-- Sequences
-- ============================================================

/-- Has the type an item function of sequences? Mappings in C and dict do not. -/
def isSeqish (v : Value) : M Bool := do
  match v.prim with
  | .str _ | .wide _ | .bytes _ | .bytearray _ | .tuple _ | .list _ | .range .. | .mview _ => return true
  | .dict _ | .mproxy _ => return false
  | .set _ | .fset _ => has v "__getitem__"
  | _ =>
    let p ← nativeOf v
    if p == 0 then return ← has v "__getitem__"
    -- `sq_item` of the type
    let s ← peek ((← tyOf p) + Off.ty.tp_as_sequence)
    if s == 0 then return false else return (← peek (s + 24)) != 0
/-- Its class is written in Python: it has a slot for every method, whatever the protocol. -/
def ofUser (v : Value) : M Bool := do
  if let .cls c := ← typeOfM v then return !(← rdCls c).builtin else return false
def needSeq (v : Value) (what : String) : M Unit := do
  if ← isSeqish v then return
  -- a class written in Python on top of dict has the slot when it has the method
  if (v.prim matches .dict _) && (← ofUser v) then return
  if ← has v "__getitem__" then typeError s!"{← typeName v} is not a sequence"
  typeError s!"'{← typeName v}' object {what}"
@[export PySequence_Check] def sCheck (o : USize) : BaseIO USize := do if o == 0 then return 0 else test do isSeqish (← fromC o)
def seqSize (o : USize) : BaseIO USize := do
  if let some n ← quickSize o then return n
  size0 do
    let v ← fromC o
    if (v.prim matches .dict _) && !(← ofUser v) then typeError s!"{← typeName v} is not a sequence"
    return (← pyLen v : Nat)
@[export PySequence_Size] def sSize (o : USize) : BaseIO USize := seqSize o
@[export PySequence_Length] def sLength (o : USize) : BaseIO USize := seqSize o
initialize seqCheck.set isSeqish
@[export PySequence_Concat] def sConcat (a b : USize) : BaseIO USize := obj do seqConcat false (← fromC a) (← fromC b)
@[export PySequence_InPlaceConcat] def sIConcat (a b : USize) : BaseIO USize := obj do seqConcat true (← fromC a) (← fromC b)
@[export PySequence_Repeat] def sRepeat (a n : USize) : BaseIO USize := obj do
  let x ← fromC a
  if !(← isSeqish x) then typeError s!"'{← typeName x}' object can't be repeated"
  binop .mult x (sz n)
@[export PySequence_InPlaceRepeat] def sIRepeat (a n : USize) : BaseIO USize := obj do
  let x ← fromC a
  if !(← isSeqish x) then typeError s!"'{← typeName x}' object can't be repeated"
  augment .mult x (sz n)
@[export PySequence_GetItem] def sGetItem (o i : USize) : BaseIO USize := do
  let fl ← if o == 0 then pure 0 else flagsOf (← tyOf o)
  if fl &&& (fTuple ||| fList) != 0 && fl &&& fHeap == 0 then if i < (← peek (o + Off.var.ob_size)) then
    let q ← if fl &&& fTuple != 0 then pure (o + Off.tuple.ob_item) else peek (o + Off.list.ob_item)
    let x ← peek (q + i * 8)
    if x != 0 then
      incRef x
      return x
  obj do
    let v ← fromC o
    needSeq v "does not support indexing"
    getitem v (sz i)
@[export PySequence_SetItem] def sSetItem (o i v : USize) : BaseIO USize := int0 do
  let x ← fromC o
  needSeq x "does not support item assignment"
  if v == 0 then delitem x (sz i) else setitem x (sz i) (← fromC v)
@[export PySequence_DelItem] def sDelItem (o i : USize) : BaseIO USize := int0 do
  let x ← fromC o
  needSeq x "doesn't support item deletion"
  delitem x (sz i)
def span (i j : USize) : Value := .slice (sz i) (sz j) .none
@[export PySequence_GetSlice] def sGetSlice (o i j : USize) : BaseIO USize := obj do getitem (← fromC o) (span i j)
@[export PySequence_SetSlice] def sSetSlice (o i j v : USize) : BaseIO USize := int0 do
  if v == 0 then delitem (← fromC o) (span i j) else setitem (← fromC o) (span i j) (← fromC v)
@[export PySequence_DelSlice] def sDelSlice (o i j : USize) : BaseIO USize := int0 do delitem (← fromC o) (span i j)
@[export PySequence_Tuple] def sTuple (o : USize) : BaseIO USize := obj do
  let v ← fromC o
  if v matches .tuple _ then return v else return .tuple (← toArr v)
@[export PySequence_List] def sList (o : USize) : BaseIO USize := obj do mkList (← toArr (← fromC o))
@[export PySequence_Fast] def sFast (o msg : USize) : BaseIO USize := obj do
  let v ← fromC o
  if v matches .tuple _ | .list _ then return v
  let it ← try getIter v catch e => if ← isExc e "TypeError" then typeError (← cstr msg) else throw e
  mkList (← toArr it)
@[export PySequence_Contains] def sContains (o x : USize) : BaseIO USize := do
  let r ← directHas o x
  if r != notHere then return r
  bool0 do
    let v ← fromC o
    -- nothing is compared
    if x == 0 then if (match v.prim with | .tuple a => a.isEmpty | .list _ => true | _ => false) then if (← pyLen v) == 0 then return false
    contains v (← fromC x)
@[export PySequence_In] def sIn (o x : USize) : BaseIO USize := sContains o x
@[export PySequence_Count] def sCount (o x : USize) : BaseIO USize := size0 do
  let x ← fromC x
  let it ← getIter (← fromC o)
  let mut n : Nat := 0
  repeat
    let some y ← next? it | break
    if ← eqv y x then n := n + 1
  return n
@[export PySequence_Index] def sIndex (o x : USize) : BaseIO USize := size0 do
  let x ← fromC x
  let it ← getIter (← fromC o)
  let mut n : Nat := 0
  repeat
    let some y ← next? it | break
    if ← eqv y x then return n
    n := n + 1
  valueError "sequence.index(x): x not in sequence"

-- ============================================================
-- Mappings
-- ============================================================

@[export PyMapping_Check] def mCheck (o : USize) : BaseIO USize := do if o == 0 then return 0 else test do has (← fromC o) "__getitem__"
def mapSize (o : USize) : BaseIO USize := size0 do
  let v ← fromC o
  if (v.prim matches .set _ | .fset _) && !(← ofUser v) then typeError s!"{← typeName v} is not a mapping"
  return (← pyLen v : Nat)
@[export PyMapping_Size] def mSize (o : USize) : BaseIO USize := mapSize o
@[export PyMapping_Length] def mLength (o : USize) : BaseIO USize := mapSize o
@[export PyMapping_GetItemString] def mGetS (o k : USize) : BaseIO USize := obj do getitem (← fromC o) (mkText (← textAt k))
@[export PyMapping_SetItemString] def mSetS (o k v : USize) : BaseIO USize := int0 do setitem (← fromC o) (mkText (← textAt k)) (← fromC v)
@[export PyMapping_HasKey] def mHas (o k : USize) : BaseIO USize := test do discard <| getitem (← fromC o) (← fromC k); return true
@[export PyMapping_HasKeyString] def mHasS (o k : USize) : BaseIO USize := test do discard <| getitem (← fromC o) (mkText (← textAt k)); return true
def listed (o : USize) (n : Nm) : BaseIO USize := obj do
  let v ← fromC o
  let r ← callMeth v n #[]
  let it ← try getIter r catch e =>
    if ← isExc e "TypeError" then typeError s!"{← typeName v}.{n.s}() returned a non-iterable (type {← typeName r})" else throw e
  mkList (← toArr it)
@[export PyMapping_Keys] def mKeys (o : USize) : BaseIO USize := listed o "keys"
@[export PyMapping_Values] def mValues (o : USize) : BaseIO USize := listed o "values"
@[export PyMapping_Items] def mItems (o : USize) : BaseIO USize := listed o "items"

-- ============================================================
-- Iterators
-- ============================================================

@[export PyIter_Check] def iterCheck (o : USize) : BaseIO USize := test do has (← fromC o) "__next__"
@[export PyAIter_Check] def aiterCheck (o : USize) : BaseIO USize := test do has (← fromC o) "__anext__"
@[export PyIter_Next] def iterNext (o : USize) : BaseIO USize := do
  let q ← listStep o
  if q != 0 then return q
  let q ← directNext o
  if q != noWay then
    if q == 0 then if ← errSet then
      -- a `StopIteration` is the end and goes
      discard <| leaf 0 do
        let some e ← getErr | return 0
        if ← isExc e "StopIteration" then return 0 else throw e
    return q
  api 0 do
    match ← next? (← fromC o) with
    | some x => toC x
    | none => return 0
/-- 1 with what is yielded, 0 with the value returned, -1 for an exception. -/
@[export PyIter_Send] def iterSend (o arg res : USize) : BaseIO USize := do
  let r ← directSend o arg res
  if r != notHere then return r
  api (0 - 1) do
    poke res 0
    let v ← fromC o
    let a ← fromC arg
    try
      let r ← if a matches .none then (do if ← has v "__next__" then callMeth v "__next__" #[] else callMeth v "send" #[a]) else callMeth v "send" #[a]
      poke res (← toC r)
      return 1
    catch e =>
      if !(← isExc e "StopIteration") then throw e
      poke res (← toC (← excField e "value"))
      return 0

-- ============================================================
-- Calls
-- ============================================================

def fVector : USize := (1 : USize) <<< 11
/-- `vectorcall` function of an object, or 0. -/
@[inline] def vectorOf (f : USize) : BaseIO USize := do
  let ty ← tyOf f
  if (← flagsOf ty) &&& fVector == 0 then return 0
  peek (f + (← peek (ty + Off.ty.tp_vectorcall_offset)))
@[export PyVectorcall_Function] def vcFunction (f : USize) : BaseIO USize := vectorOf f
def nargsOf (n : USize) : USize := n &&& 0x7FFFFFFFFFFFFFFF
@[export PyVectorcall_NARGS] def vcNargs (n : USize) : BaseIO USize := return nargsOf n

def argsAt (p n : USize) : M (Array Value) := do
  let mut a := Array.mkEmpty n.toNat
  for i in [0:n.toNat] do a := a.push (← fromC (← peek (p + i.toUSize * 8)))
  return a
def kwDict (kw : USize) : M Kw := do
  if kw == 0 then return #[]
  let .dict r := (← fromC kw).prim | raise "SystemError" "bad argument to internal function"
  (← rdDict r).items.mapM fun (k, v) => return (← argName k, v)
/-- Keywords of a vector call: the names, their values after the arguments. -/
def kwTuple (names args : USize) : M Kw := do
  if names == 0 then return #[]
  let .tuple ns := (← fromC names).prim | raise "SystemError" "bad argument to internal function"
  let vs ← argsAt args ns.usize
  ns.zip vs |>.mapM fun (k, v) => return (← argName k, v)

@[export PyObject_Vectorcall] def vectorcall (f args nargsf names : USize) : BaseIO USize := do
  let g ← vectorOf f
  if g != 0 then return ← callRaw g f args nargsf names
  if names == 0 then
    let r ← direct f args (nargsOf nargsf) 0 0
    if r != noWay then return r
  obj do
    let n := nargsOf nargsf
    let (f, a, k) := (← fromC f, ← argsAt args n, ← kwTuple names (args + n * 8))
    deeper (callNamed f a k)
@[export PyObject_VectorcallDict] def vectorcallDict (f args nargsf kw : USize) : BaseIO USize := obj do
  callNamed (← fromC f) (← argsAt args (nargsOf nargsf)) (← kwDict kw)
@[export PyLean_PyObject_FastCall] def fastCall (f args n : USize) : BaseIO USize := vectorcall f args n 0
@[export PyLean_PyObject_MakeTpCall] def makeTpCall (_ts f args n kw : USize) : BaseIO USize := do
  if kw == 0 then
    let r ← direct f args n 0 0
    if r != noWay then return r
  obj do
    let k ← if kw == 0 then pure #[] else if (← flagsOf (← tyOf kw)) &&& fTuple != 0 then kwTuple kw (args + n * 8) else kwDict kw
    callNamed (← fromC f) (← argsAt args n) k
@[export PyObject_VectorcallMethod] def vectorcallMethod (name args nargsf names : USize) : BaseIO USize := do
  let n := nargsOf nargsf
  let known ← (attrName name).toBaseIO
  if let .ok name := known then if names == 0 && n != 0 then
    let r ← directMethod (← peek args) name (args + 8) (n - 1) 0 false
    if r != noWay then return r
  obj do
    let all ← argsAt args n
    let some self := all[0]? | raise "SystemError" "bad argument to internal function"
    callMeth self (← match known with | .ok n => pure n | .error e => throw e) (all.extract 1 all.size) (← kwTuple names (args + n * 8))
@[export PyObject_CallNoArgs] def callNoArgs (f : USize) : BaseIO USize := vectorcall f 0 0 0
@[export PyObject_CallOneArg] def callOneArg (f x : USize) : BaseIO USize := do
  let g ← vectorOf f
  if g != 0 then
    -- the place before the arguments may be used by the function that is called
    let a ← calloc 16
    poke (a + 8) x
    let r ← callRaw g f (a + 8) (1 ||| 0x8000000000000000) 0
    cfree a
    return r
  let r ← directOne f x
  if r != noWay then return r
  obj do call (← fromC f) #[← fromC x]
def callTuple (f args kw : USize) : BaseIO USize := do
  if args == 0 then
    let r ← direct f 0 0 0 kw
    if r != noWay then return r
  else if (← flagsOf (← tyOf args)) &&& fTuple != 0 then
    let r ← direct f (args + Off.tuple.ob_item) (← peek (args + Off.var.ob_size)) args kw
    if r != noWay then return r
  obj do
    if args == 0 then return ← callNamed (← fromC f) #[] (← kwDict kw)
    if (← flagsOf (← tyOf args)) &&& fTuple == 0 then typeError "argument list must be a tuple"
    -- from the block: the caller may have put another item in a tuple that is already known here
    let a ← items (args + Off.tuple.ob_item) (← peek (args + Off.var.ob_size))
    let (f, k) := (← fromC f, ← kwDict kw)
    deeper (callNamed f a k)
@[export PyObject_Call] def objectCall (f args kw : USize) : BaseIO USize := callTuple f args kw
/-- New references to values, one after the other from an address. -/
private partial def putRefs (a : @& Array Value) (i q : USize) : BaseIO Unit := do
  if h : i.toNat < a.size then
    poke q (← toC (a.uget i h))
    putRefs a (i + 1) (q + 8)
/-- Release the references between two addresses. -/
private partial def dropRefs (q stop : USize) : BaseIO Unit := do
  if q < stop then
    decRef (← peek q)
    dropRefs (q + 8) stop
/-- Call of a `vectorcall` function by `run`. -/
@[inline] def vecCall (run : USize → USize → USize → USize → USize → M USize) (v f : USize) (a : Array Value) (kw : Kw) : M USize := .of do
  let n := a.usize + kw.usize
  let room ← calloc ((n + 1) * 8)
  let first := room + 8
  putRefs a 0 first
  if !kw.isEmpty then putRefs (kw.map (·.2)) 0 (first + a.usize * 8)
  let names ← namesC kw
  let r ← (run v f first (a.usize ||| 0x8000000000000000) names).run
  dropRefs first (first + n * 8)
  decRef? names
  cfree room
  return r
/-- By the `vectorcall` function of the object itself: this is the `tp_call` of the types that have one. The flag of the type is not asked:
the method of a class written in Python may have taken it away and come here by `super()`. -/
@[export PyVectorcall_Call] def vcCall (f args kw : USize) : BaseIO USize := do
  let t ← tyOf f
  if (← flagsOf t) &&& fMirror != 0 then return ← callTuple f args kw
  let off ← peek (t + Off.ty.tp_vectorcall_offset)
  let v ← if off == 0 || off >>> 63 == 1 then pure 0 else peek (f + off)
  if v == 0 then return ← leaf 0 do typeError s!"'{← nameOf f}' object does not support vectorcall"
  api 0 do
    let kw ← kwDict kw
    let .tuple a := (← fromC args).prim | raise "SystemError" "bad argument to internal function"
    vecCall (fun v a b c d => callRaw v a b c d) v f a kw
@[export PyObject_CallObject] def callObject (f args : USize) : BaseIO USize := callTuple f args 0

/-- A call with arguments made from a format, as `PyObject_CallFunction` reads them: one tuple stands for its items. `quick` makes it from C to C if
it can, given the arguments, their number, and their tuple. -/
@[inline] def withFormat (fmt va : USize) (sized : Bool) (quick : USize → USize → USize → BaseIO USize) (slow : Array Value → M Value) : BaseIO USize := do
  if ← noFormat fmt then
    let r ← quick 0 0 0
    if r != noWay then return r
    return ← obj (slow #[])
  let a ← buildValue fmt va sized
  if a == 0 then
    if ← errSet then return 0
    return ← leaf 0 do raise "SystemError" "NULL object passed to Py_BuildValue"
  let t ← if (← flagsOf (← tyOf a)) &&& fTuple != 0 then pure a else do
    let t ← quickNew (← tupleTy) (Off.tuple.ob_item + 8)
    poke (t + Off.var.ob_size) 1
    poke (t + Off.tuple.ob_item) a
    pure t
  let r ← quick (t + Off.tuple.ob_item) (← peek (t + Off.var.ob_size)) t
  if r != noWay then
    decRefC t
    return r
  obj do
    let .tuple xs := (← takeC t).prim | raise "SystemError" "bad argument to internal function"
    slow xs
where
  noFormat (fmt : USize) : BaseIO Bool := do
    if fmt == 0 then return true
    let c ← peek8 fmt
    if c == 0 then return true
    if c > 32 then return false
    return (← cstr fmt).trimAscii.isEmpty
def callFormat (f fmt va : USize) (sized : Bool) : BaseIO USize :=
  withFormat fmt va sized (fun a n t => direct f a n t 0) fun xs => do call (← fromC f) xs
/-- The name is a text of C. -/
def methFormat (o name fmt va : USize) (sized : Bool) : BaseIO USize :=
  withFormat fmt va sized (fun a n t => directText o name a n t true) fun xs => do callMeth (← fromC o) (← nameAt name) xs
/-- Objects up to NULL. -/
partial def objectArgs (va : USize) (acc : Array Value := #[]) : M (Array Value) := do
  let p ← vaNext va
  if p == 0 then return acc
  objectArgs va (acc.push (← fromC p))
@[export PyLean_VaCallFunction] def vaCallFunction (f fmt va : USize) : BaseIO USize := callFormat f fmt va false
@[export PyLean_VaCallFunction_SizeT] def vaCallFunctionS (f fmt va : USize) : BaseIO USize := callFormat f fmt va true
@[export PyLean_VaCallMethod] def vaCallMethod (o n fmt va : USize) : BaseIO USize := methFormat o n fmt va false
@[export PyLean_VaCallMethod_SizeT] def vaCallMethodS (o n fmt va : USize) : BaseIO USize := methFormat o n fmt va true
@[export PyLean_VaCallMethodId] def vaCallMethodId (o id fmt va : USize) : BaseIO USize := do methFormat o (← peek id) fmt va false
@[export PyLean_VaCallMethodId_SizeT] def vaCallMethodIdS (o id fmt va : USize) : BaseIO USize := do methFormat o (← peek id) fmt va true
/-- `_PyObject_CallMethod`: the name is an object. -/
@[export PyLean_VaCallMethodObj] def vaCallMethodO (o n fmt va : USize) : BaseIO USize :=
  withFormat fmt va false (fun a k t => directNamed o n a k t true) fun xs => do callMeth (← fromC o) (← attrName n) xs
@[export PyLean_VaCallMethodIdObjArgs] def vaCallMethodIdObj (o id va : USize) : BaseIO USize := do
  let r ← withObjects va fun a n => do directText o (← peek id) a n 0
  if r != noWay then return r
  obj do callMeth (← fromC o) (.of (← cstr (← peek id))) (← onVaM va (objectArgs ·))
@[export PyLean_VaCallFunctionObjArgs] def vaCallFunctionObj (f va : USize) : BaseIO USize := do
  let r ← withObjects va fun a n => direct f a n 0 0
  if r != noWay then return r
  obj do call (← fromC f) (← onVaM va (objectArgs ·))
@[export PyLean_VaCallMethodObjArgs] def vaCallMethodObj (o n va : USize) : BaseIO USize := do
  let r ← withObjects va fun a k => directNamed o n a k 0
  if r != noWay then return r
  obj do callMeth (← fromC o) (← attrName n) (← onVaM va (objectArgs ·))
@[export PyLean_PyStack_AsDict] def stackAsDict (values names : USize) : BaseIO USize := obj do
  let mut d := Dict.empty
  for (k, v) in ← kwTuple names values do d := d.setStr k v
  mkDict d

-- Names that begin with an underscore
underscored abstractNames "_PyObject_LookupAttr _PyObject_GetMethod _PyObject_HasLen _PyObject_RealIsInstance _PyObject_RealIsSubclass _PyNumber_Index _PyObject_FastCall _PyObject_MakeTpCall _Py_CheckFunctionResult _PyStack_AsDict"

end LeanPython.VM.Capi
