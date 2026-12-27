/- Calls from C to C without Lean in between, and other short work that needs nothing but the blocks.

An extension that calls one of its own types or methods through the API comes back to its own functions: `type_call`, `cfunction_call` and their like
are done here as in CPython, from block to block, when nothing of Lean has a part in them. Lean learns of an object when it meets its block
(`fromC`), as of those that C makes by calling `tp_new` itself: nothing is told here.
`noWay` stands for "not a case for here": the caller goes through the interpreter. It is never an address. -/
import LeanPython.VM.Capi.Args
import LeanPython.VM.Capi.Slots
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 toI int32)
open Off

abbrev noWay : USize := 1

@[extern c inline "({ extern char PyBaseObject_Type[]; (size_t)PyBaseObject_Type; })"] private opaque objTyP (u : Unit) : USize
@[extern c inline "({ extern char PyLean_subtype_dealloc[] __attribute__((weak)); (size_t)PyLean_subtype_dealloc; })"] private opaque subtypeP (u : Unit) : USize
@[extern c inline "({ extern char PyLean_object_new[] __attribute__((weak)); (size_t)PyLean_object_new; })"] private opaque objectNewP (u : Unit) : USize
@[extern c inline "({ extern char PyObject_GenericGetAttr[] __attribute__((weak)); (size_t)PyObject_GenericGetAttr; })"] private opaque genericGetP (u : Unit) : USize
/-- Does this function of a slot belong to Lean (`mkStub`)? -/
@[extern c inline "({ extern char PyLean_stubs[]; (uint8_t)((size_t)#1 - (size_t)PyLean_stubs < 32768 * 16); })"] private opaque stubP (f : USize) : BaseIO Bool

@[extern c inline "({ size_t* t_ = (size_t*)#1; size_t b_ = #2; uint8_t r_ = (size_t)t_ == b_; size_t* m_ = (size_t*)t_[#3 / 8]; \
  if (!r_ && m_) { for (size_t i_ = 0; i_ < m_[2]; i_++) if (m_[3 + i_] == b_) { r_ = 1; break; } } \
  else if (!r_) { while (t_ && (size_t)t_ != b_) t_ = (size_t*)t_[#4 / 8]; r_ = t_ != 0; } r_; })"]
private opaque subtypePrim (t b mro base : USize) : BaseIO Bool
@[extern c inline "({ extern size_t PyLean_direct(size_t, size_t, size_t, size_t, size_t); size_t a_[2]; a_[0] = 0; a_[1] = #2; PyLean_direct(#1, (size_t)(a_ + 1), 1, 0, 0); })"]
private opaque onePrim (f x : USize) : BaseIO USize
/-- Number of the arguments that follow in a `va_list`, up to NULL, when that is among those of the registers; else -1. -/
@[extern c inline "({\n%:ifdef __APPLE__\nsize_t n_ = 0; while (((size_t*)#1)[n_]) n_++; n_;\n%:else\n uint32_t g_ = ((uint32_t*)#1)[0]; size_t n_ = (size_t)-1; if (g_ < 48) { size_t k_ = 0, m_ = (48 - g_) / 8; size_t* a_ = (size_t*)(((size_t*)#1)[2] + g_); \
  while (k_ < m_ && a_[k_]) k_++; if (k_ < m_) n_ = k_; } n_; \n%:endif\n})"]
private opaque vaCountPrim (va : USize) : BaseIO USize

@[extern c inline "({ extern size_t PyLean_type_call(size_t, size_t, size_t); (size_t)PyLean_type_call; })"] private opaque typeCallP (u : Unit) : USize
/-- What a function returned, with the exception that says so when it did not keep its word. -/
@[export PyLean_Py_CheckFunctionResult] def checkResult (_ts f r where_ : USize) : BaseIO USize := do
  let err ← errSet
  if (r != 0) != err then return r
  leaf 0 do
    let who := do if f != 0 then reprV (← fromC f) else cstr where_
    if r == 0 then raise "SystemError" s!"{← who} returned NULL without setting an exception"
    let old ← getErr
    decRef r
    let n ← mkExc (excT "SystemError") #[mkText s!"{← who} returned a result with an exception set"]
    if let some e := old then if let .obj _ _ (.exc x) := n then modExc x ({ · with cause := e, context := e, suppress := true })
    throw n

/-- One more call in progress: CPython allows `C_RECURSION_LIMIT` of them, and the stack of a thread may be short before. -/
@[inline] def nested (act : BaseIO USize) : BaseIO USize := do
  let n ← cDepth.get
  let low ← stackLow
  if low || n ≥ cLimit then return ← leaf 0 do raise "RecursionError" "maximum recursion depth exceeded while calling a Python object"
  cDepth.set (n + 1)
  let r ← act
  -- C code may have left this stack and come back, with nothing of Lean on the way to notice it: this one would find its depth as it was within `act`
  discard <| moved.toBaseIO
  cDepth.set n
  return r

/-- Tuple of the `n` objects at `args`. -/
def tupleAt (args n : USize) : BaseIO USize := do
  if n == 0 then return ← toC (.tuple #[])
  let t ← quickNew (← tupleTy) (tuple.ob_item + n * 8)
  poke (t + var.ob_size) n
  copyRefs (t + tuple.ob_item) args n
  return t

/-- Is `t` a subtype of `b`? By `tp_mro`, or by `tp_base` for a type that is not ready. -/
def subtypeAt (t b : USize) : BaseIO Bool := subtypePrim t b ty.tp_mro ty.tp_base

/-- Does a call of this type run C code alone? Its metaclass has the call of `type`, it was made by C and not by a class statement, nobody gave it a
`__new__` or an `__init__` since (`updateSlot` would have put a function of Lean there), and it has no call of its own (`tp_vectorcall`).
Not `type` itself nor other metaclasses, whose call may be `type(x)`. -/
def callsC (t : USize) : BaseIO Bool := do
  if (← peek ((← tyOf t) + ty.tp_call)) != typeCallP () then return false
  let fl ← flagsOf t
  if fl &&& (fMirror ||| fType) != 0 || fl &&& 0x1000 == 0 then return false
  if (← peek (t + ty.tp_dealloc)) == subtypeP () || (← peek (t + ty.tp_vectorcall)) != 0 then return false
  let new ← peek (t + ty.tp_new)
  if new == 0 then return false
  if ← stubP new then return false
  let init ← peek (t + ty.tp_init)
  if init == (← peek (objTyP () + ty.tp_init)) then return true
  return !(← stubP init)

/-- `type_call`: `args` is a tuple, `kw` a dict or 0. -/
def typeCall (t args kw : USize) : BaseIO USize := do
  let r ← checkResult 0 t (← callRaw (← peek (t + ty.tp_new)) t args kw) 0
  if r == 0 then return 0
  let u ← tyOf r
  if u != t then if !(← subtypeAt u t) then return r
  let init ← peek (u + ty.tp_init)
  if init == 0 then return r
  -- `object_init` only looks for arguments that nobody takes: none for a type with its own `tp_new`
  if init == (← peek (objTyP () + ty.tp_init)) then
    if (← peek (u + ty.tp_new)) != objectNewP () then return r
    if (← peek (args + var.ob_size)) == 0 && kw == 0 then return r
  if (← callRaw init r args kw).toUInt32.toInt32 < 0 then
    decRefC r
    return 0
  return r

/-- `type.__call__` as a function of C, for what is not for `typeCall`. -/
initialize typeCallStub : Cell USize ← mkCell 0
/-- `tp_call` of `type`: `type_call`. -/
@[export PyLean_type_call] def typeCallSlot (f args kw : USize) : BaseIO USize := do
  if ← callsC f then return ← nested (typeCall f args kw)
  callRaw (← typeCallStub.get) f args kw

/-- Call of the function of a `PyMethodDef` with the `n` objects at `args`; `tup` is a tuple with the same objects, if there is one, and `kw` a dict or 0.
What it does not accept is left to the interpreter, which says why. -/
def defCall (d self args n tup kw : USize) : BaseIO USize := do
  let f ← peek (d + ml.ml_meth)
  if ← stubP f then return noWay
  let fl ← peek32 (d + ml.ml_flags)
  let conv := fl &&& 0x28F
  let self := if fl &&& 0x20 != 0 then 0 else self
  if conv == 1 || conv == 3 then
    if kw != 0 && conv == 1 then return noWay
    let t ← if tup != 0 then pure tup else tupleAt args n
    let r ← nested (callRaw f self t kw)
    if tup == 0 then decRefC t
    return r
  if kw != 0 then return noWay
  if conv == 4 then if n == 0 then nested (callRaw f self 0) else return noWay
  else if conv == 8 then if n == 1 then nested do callRaw f self (← peek args) else return noWay
  else if conv == 0x80 || conv == 0x82 then nested (callRaw f self args n 0)
  else return noWay

/-- Call of `f` with the `n` objects at `args`, from C to C; `tup` and `kw` as for `defCall`. -/
@[export PyLean_direct] def direct (f args n tup kw : USize) : BaseIO USize := do
  if f == 0 then return noWay
  let t ← tyOf f
  let fl ← flagsOf t
  if fl &&& fType != 0 then
    if !(← callsC f) then return noWay
    let a ← if tup != 0 then pure tup else tupleAt args n
    let r ← nested (typeCall f a kw)
    if tup == 0 then decRefC a
    return ← checkResult 0 f r 0
  if t == cfuncTyP () then
    let d ← peek (f + cfunc.m_ml)
    if d == 0 then return noWay
    let r ← defCall d (← peek (f + cfunc.m_self)) args n tup kw
    if r == noWay then return noWay
    return ← checkResult 0 f r 0
  if fl &&& fMirror != 0 then return noWay
  let g ← peek (t + ty.tp_call)
  if g == 0 || (← peek (t + ty.tp_dealloc)) == subtypeP () then return noWay
  if ← stubP g then return noWay
  let a ← if tup != 0 then pure tup else tupleAt args n
  let r ← nested (callRaw g f a kw)
  if tup == 0 then decRefC a
  checkResult 0 f r 0

/-- `direct` with one object. -/
@[noinline] def directOne (f x : USize) : BaseIO USize := onePrim f x
/-- Address and number of the objects of a `va_list`, up to NULL, when all are in the area of the registers, one after the other. -/
@[inline] def withObjects (va : USize) (act : USize → USize → BaseIO USize) : BaseIO USize := do
  let n ← vaCountPrim va
  if n == 0 - 1 then return noWay
  act (← if Ffi.isMac then pure va else do pure ((← peek (va + 16)) + (← peek32 va).toUSize)) n

-- ============================================================
-- Names and attributes
-- ============================================================

@[extern c inline "(uint8_t)(__builtin_strcmp(lean_string_cstr(#1), (const char*)#2) == 0)"] private opaque sameTextP (s : @& String) (p : USize) : BaseIO Bool
/-- Names that C code gave by the address of their text, which is compared: the same few are asked for again and again. -/
initialize names : Cell (Array Nm) ← mkCell (Array.replicate 256 (.of ""))
def nameAt (p : USize) : M Nm := do
  if p == 0 then badCall
  let i := ((p ^^^ (p >>> 8)) &&& 255).toNat
  let n := (← names.get)[i]?.getD (.of "")
  if ← sameTextP n.s p then return n
  let n := Nm.of (← textAt p)
  names.modify (·.set! i n)
  return n
/-- Name of an attribute given as an object, whose block may know its hash. -/
def attrName (n : USize) : M Nm := do
  match (← fromC n).prim with
  | .str s | .wide s => return .of s
  | _ => typeError s!"attribute name must be string, not '{← nameOf n}'"

/-- What the class of an object has under a name, when the object can have nothing else there: an instance of a type made by C, with the ordinary access
to attributes and no attributes of its own. `unbound` if there is nothing, `dummy` when it is for the interpreter to say. `ordinary`: that access is what
is asked for, whatever the type has. -/
def classHas (o : USize) (n : Nm) (ordinary := false) : BaseIO Value := do
  if o == 0 then return .dummy
  let t ← tyOf o
  let fl ← flagsOf t
  if fl &&& (fMirror ||| fType) != 0 then return .dummy
  if !ordinary then if (← peek (t + ty.tp_getattro)) != genericGetP () then return .dummy
  if fl &&& fAttrs != 0 then if (← peek (extraAt o)) != 0 then return .dummy
  let off ← peek (t + ty.tp_dictoffset)
  if off != 0 then
    if off >>> 63 != 0 then return .dummy
    if (← peek (o + off)) != 0 then return .dummy
  let w ← peek (t + ty.tp_cache)
  if w == 0 then return .dummy
  match ← getV w with
  | .cls r => mroStr r n.h n.s
  | _ => return .dummy
/-- Definition in C of a method of this object that `classHas` found, or 0. Not one of another class that somebody put there. -/
def cMethod (o : USize) (v : Value) : BaseIO USize := do
  let .bi _ 1 u := v | return 0
  let f ← rdFn u
  if f.cdef == 0 then return 0
  let .cls c := f.owner | return 0
  let w ← peek ((← tyOf o) + ty.tp_cache)
  let .cls r ← getV w | return 0
  if r.addr == c.addr then return f.cdef
  return if ← inMro r c then f.cdef else 0
/-- `builtin_function_or_method` of a method defined in C and its object. Its value is made when somebody asks for it (`read`). -/
def boundC (d o : USize) : BaseIO USize := do
  let p ← quickNew (cfuncTyP ()) cfuncSize
  poke (p + cfunc.m_ml) d
  incRef o
  poke (p + cfunc.m_self) o
  return p

/-- Call of a method by its name, from C to C: see `direct`. `bound`: a message about it tells the object. -/
def directMethod (o : USize) (n : Nm) (args k tup : USize) (bound : Bool) : BaseIO USize := do
  let v ← classHas o n
  let d ← cMethod o v
  if d == 0 then return noWay
  let r ← defCall d o args k tup 0
  if r == noWay then return noWay
  if r != 0 then if !(← errSet) then return r
  if r == 0 then if ← errSet then return r
  let f ← if bound then boundC d o else toC v
  let r ← checkResult 0 f r 0
  decRefC f
  return r

/-- `directMethod` with a name given as an object, or by its text. -/
def directNamed (o name args k tup : USize) (bound := false) : BaseIO USize := do
  match ← (attrName name).toBaseIO with
  | .ok n => directMethod o n args k tup bound
  | .error _ => return noWay
def directText (o name args k tup : USize) (bound := false) : BaseIO USize := do
  match ← (nameAt name).toBaseIO with
  | .ok n => directMethod o n args k tup bound
  | .error _ => return noWay

@[extern c inline "({ const uint8_t* s_ = (const uint8_t*)#1; size_t n_ = #2, i_ = 0, r_ = 0; for (; i_ + 8 <= n_; i_ += 8) { uint64_t w_; __builtin_memcpy(&w_, s_ + i_, 8); if (w_ & 0x8080808080808080ULL) break; } \
  while (i_ < n_ && s_[i_] < 128) i_++; \
  if (i_ == n_) { extern size_t lp_zeroed(size_t); extern char PyUnicode_Type[]; size_t* q_ = (size_t*)lp_zeroed(n_ + 89); extern size_t lp_calloc(size_t); if (!q_) q_ = (size_t*)lp_calloc(n_ + 89); \
    size_t* p_ = q_ + 6; p_[0] = 1; p_[1] = (size_t)PyUnicode_Type; p_[2] = n_; p_[3] = (size_t)-1; ((uint32_t*)p_)[8] = 4 | 32 | 64; __builtin_memcpy(p_ + 5, s_, n_); r_ = (size_t)p_; } r_; })"]
private opaque asciiPrim (p n : USize) : BaseIO USize
/-- Text of these bytes if they are ASCII, or 0; that of one character is the one that never ends (`lasting`). -/
@[noinline] def asciiBlock (p n : USize) : BaseIO USize := do
  if n > 1 then return ← if n > 0x100000 then pure 0 else asciiPrim p n
  if n == 0 then return 0
  let c ← peek8 p
  if c ≥ 128 then return 0
  let made := (← lastings.get)[259 + c.toNat]?.getD 0
  if made != 0 then return made
  toC (mkText (String.singleton (Char.ofNat c.toNat)))
/-- Block of `n` bytes that C will fill, or 0, as `newBlockC`. -/
def freshBytes (n : USize) : BaseIO USize := do
  let p ← newBlockC (← bytesTy) (bytesSize + n)
  if p == 0 then return 0
  poke (p + Off.var.ob_size) n
  poke (p + Off.bytes.ob_shash) (0 - 1)
  return p
/-- The bytes of a text that is ASCII, in one of the encodings that extend it. -/
def asciiBytes (o : USize) : BaseIO USize := do
  if o == 0 then return noWay
  if (← flagsOf (← tyOf o)) &&& fStr == 0 then return noWay
  if (← peek32 (o + ascii.state)) &&& 0x60 != 0x60 then return noWay
  let n ← peek (o + ascii.length)
  -- the shortest ones have one block each; for a big one, the long way asks first whether there is room
  if n < 2 || n > 0x100000 then return noWay
  let p ← freshBytes n
  memcpy (p + bytes.ob_sval) (o + asciiSize) n
  return p

/-- Digits of an int of 60 bits at most, whose block begins with `tag` and has its digits at #1, in a text of its own; 0 for one digit, whose text is shared. -/
@[extern c inline "({ uint32_t* d_ = (uint32_t*)#1; size_t g_ = #2, r_ = 0; uint64_t v_ = d_[0]; if (g_ >= 16) v_ |= (uint64_t)d_[1] << 30; \
  if (g_ >= 8 && (v_ >= 10 || (g_ & 3) == 2)) { char b_[24]; char* e_ = b_ + 24; char* q_ = e_; do *--q_ = (char)(48 + v_ % 10); while (v_ /= 10); if ((g_ & 3) == 2) *--q_ = 45; \
    size_t n_ = e_ - q_; extern size_t lp_zeroed(size_t); extern char PyUnicode_Type[]; size_t* m_ = (size_t*)lp_zeroed(n_ + 89); extern size_t lp_calloc(size_t); if (!m_) m_ = (size_t*)lp_calloc(n_ + 89); \
    size_t* p_ = m_ + 6; p_[0] = 1; p_[1] = (size_t)PyUnicode_Type; p_[2] = n_; p_[3] = (size_t)-1; ((uint32_t*)p_)[8] = 4 | 32 | 64; __builtin_memcpy(p_ + 5, q_, n_); r_ = (size_t)p_; } r_; })"]
private opaque digitsPrim (d tag : USize) : BaseIO USize
/-- `str()` of a text or of a small int, whose classes are the built-in ones. -/
def directStr (o : USize) : BaseIO USize := do
  if o == 0 then return noWay
  let t ← tyOf o
  if t == (← strTy) then
    incRef o
    return o
  if t != (← intTy) then
    -- the function `tp_str` of a type made by C; too deep, it is for the interpreter to say
    if (← flagsOf t) &&& (fMirror ||| fType) != 0 then return noWay
    let f ← peek (t + ty.tp_str)
    if f == 0 || (← stubP f) || (← cDepth.get) ≥ cLimit || (← stackLow) then return noWay
    let r ← nested (callRaw f o)
    if r == 0 then return 0
    if (← flagsOf (← tyOf r)) &&& fStr != 0 then return r
    let n ← peek ((← tyOf r) + ty.tp_name)
    decRefC r
    return ← leaf 0 do typeError s!"__str__ returned non-string (type {← cstr n})"
  let tag ← peek (o + long.lv_tag)
  if tag ≥ 24 then return noWay
  let r ← digitsPrim (o + long.ob_digit) tag
  return if r == 0 then noWay else r

/-- Text "'TYPE' object has no attribute 'NAME'" in a buffer, which the next call writes again. -/
@[extern c inline "({ static char b_[512]; const char* t_ = (const char*)#1; const char* n_ = (const char*)#2; size_t j_ = __builtin_strlen(t_), k_ = __builtin_strlen(n_), r_ = 0; if (j_ > 100) j_ = 100; \
  if (k_ < 300) { char* p_ = b_; *p_++ = 39; __builtin_memcpy(p_, t_, j_); p_ += j_; __builtin_memcpy(p_, \"' object has no attribute '\", 27); p_ += 27; __builtin_memcpy(p_, n_, k_); p_ += k_; *p_++ = 39; *p_ = 0; \
    r_ = (size_t)b_; } r_; })"]
private opaque missingPrim (t n : USize) : BaseIO USize
@[noinline] private def missingText (t n : USize) : BaseIO USize := missingPrim t n
/-- Set the `AttributeError` for a name that C code asks an object for, which it will most often clear at once: only its block is made. False if the
texts are not ASCII, or if it has a `__context__`. -/
def noAttrC (o name : USize) : BaseIO Bool := do
  if (← handledAt) != 0 then return false
  let at_ ← missingText (← peek ((← tyOf o) + ty.tp_name)) name
  if at_ == 0 then return false
  let m ← asciiBlock at_ (← strlen at_)
  if m == 0 then return false
  let n ← asciiBlock name (← strlen name)
  if n == 0 then
    decRef m
    return false
  if (← attrErr.get) == 0 then attrErr.set (← typeC (excT "AttributeError"))
  let p ← quickNew (← attrErr.get) excAttrSize
  let a ← quickNew (← tupleTy) (tuple.ob_item + 8)
  poke (a + var.ob_size) 1
  poke (a + tuple.ob_item) m
  poke (p + exc.args) a
  incRef o
  poke (p + excAttr.obj) o
  poke (p + excAttr.name) n
  let cur := (← tstate.get) + ts.current_exception
  let old ← peek cur
  poke cur p
  decRef? old
  return true
/-- `PyObject_GetAttrString` for a method defined in C, or a name that is not there. -/
def directAttr (o name : USize) : BaseIO USize := do
  let .ok n ← (nameAt name).toBaseIO | return noWay
  match ← classHas o n with
  | .unbound => if n.s.startsWith "__" then return noWay else if ← noAttrC o name then return 0 else return noWay
  | v =>
    let d ← cMethod o v
    if d == 0 then return noWay
    if (← peek32 (d + ml.ml_flags)) &&& 0x200 != 0 then return noWay
    boundC d o
/-- An attribute that the class has: a method defined in C, or an object of C, which binds itself (`tp_descr_get`: the functions of Cython). -/
def boundTo (o : USize) (v : Value) : BaseIO USize := do
  let d ← cMethod o v
  if d != 0 then return ← if (← peek32 (d + ml.ml_flags)) &&& 0x200 != 0 then pure noWay else boundC d o
  let q ← nativeOf v
  if q == 0 then
    -- a `PyGetSetDef` of the class or of one of its bases
    let .desc false u := v | return noWay
    let g ← u.ref DescData |>.get
    if g.cdef == 0 then return noWay
    let .cls c := g.owner | return noWay
    let w ← peek ((← tyOf o) + ty.tp_cache)
    let .cls r ← getV w | return noWay
    if r.addr != c.addr then if !(← inMro r c) then return noWay
    let f ← peek (g.cdef + 8)
    if f == 0 then return noWay
    -- NULL without an exception too: the C code that asked meets it
    return ← nested (callRaw f o (← peek (g.cdef + 32)))
  let f ← peek ((← tyOf q) + ty.tp_descr_get)
  if f != 0 then if ← stubP f then return noWay
  incRef q
  if f == 0 then return q
  let r ← callRaw f q o (← tyOf o)
  decRefC q
  return r
/-- `PyObject_GetAttr` where `classHas` knows, or `noWay`. -/
def directGet (o name : USize) (ordinary := false) : BaseIO USize := do
  let .ok n ← (attrName name).toBaseIO | return noWay
  boundTo o (← classHas o n ordinary)
/-- `PyObject_IsTrue` of an object of C, by the slots of its type; 2 for true, `noWay` when it is for the interpreter to say. -/
def directTrue (o : USize) : BaseIO USize := do
  if o == 0 then return noWay
  let t ← tyOf o
  if (← flagsOf t) &&& (fMirror ||| fType) != 0 then return noWay
  let slot (group at_ : USize) : BaseIO USize := do
    let g ← peek (t + group)
    if g == 0 then return 0 else peek (g + at_)
  -- `nb_bool`, `mp_length`, `sq_length`
  let f ← slot ty.tp_as_number 72
  if f != 0 then
    if ← stubP f then return noWay
    let r := (← callRaw f o).toUInt32.toInt32
    return if r > 0 then 2 else if r == 0 then 0 else 0 - 1
  let f ← slot ty.tp_as_mapping 0
  let f ← if f == 0 then slot ty.tp_as_sequence 0 else pure f
  if f == 0 then return 2
  if ← stubP f then return noWay
  let r ← callRaw f o
  return if toI r > 0 then 2 else r
/-- `noWay` for the functions that may answer 1: more than an `int` holds. -/
abbrev notHere : USize := 0x100000000
/-- `PySequence_Contains` of an object of C whose type has `sq_contains`: its answer as it is, 1 or another number; `notHere` when it is for the
interpreter to say. -/
def directHas (o x : USize) : BaseIO USize := do
  if o == 0 || x == 0 then return notHere
  let t ← tyOf o
  if (← flagsOf t) &&& (fMirror ||| fType) != 0 then return notHere
  let g ← peek (t + ty.tp_as_sequence)
  if g == 0 then return notHere
  let f ← peek (g + (slotOff "sq_contains").2)
  if f == 0 || (← stubP f) then return notHere
  -- an `int`: the upper half of the register says nothing
  return (← callRaw f o x) &&& 0xffffffff
/-- `tp_iternext` of an iterator of C, called from C: 0 at the end or for an exception, as that function leaves it; `noWay` when it is for the
interpreter to say. -/
def directNext (o : USize) : BaseIO USize := do
  if o == 0 then return noWay
  let t ← tyOf o
  if (← flagsOf t) &&& (fMirror ||| fType) != 0 then return noWay
  let f ← peek (t + ty.tp_iternext)
  if f == 0 || (← stubP f) then return noWay
  let (_, _, never) ← iterStubs.get
  if f == never then return noWay
  nested (callRaw f o)
/-- The value of the `StopIteration` that is set, which goes, `None` if nothing is set, 0 for another exception, which stays. -/
def stopValue : BaseIO USize := do
  if !(← errSet) then return noneC
  leaf 0 do
    let some e ← getErr | return noneC
    if ← isExc e "StopIteration" then toC (← excField e "value") else throw e
/-- `PyIter_Send` of an object of C, by `am_send` or, for `None`, `tp_iternext`; `notHere` when it is for the interpreter to say. -/
def directSend (o arg res : USize) : BaseIO USize := do
  if o == 0 then return notHere
  let t ← tyOf o
  if (← flagsOf t) &&& (fMirror ||| fType) != 0 then return notHere
  let g ← peek (t + ty.tp_as_async)
  -- `am_send`, the last of the four
  let f ← if g == 0 then pure 0 else peek (g + 24)
  if f != 0 then
    if ← stubP f then return notHere
    return (← callRaw f o arg res) &&& 0xffffffff
  if arg != noneC then return notHere
  let r ← directNext o
  if r == noWay then return notHere
  if r != 0 then
    poke res r
    return 1
  let v ← stopValue
  poke res v
  return if v == 0 then 0 - 1 else 0

end LeanPython.VM.Capi
