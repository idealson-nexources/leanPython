/- `longobject.h`, `floatobject.h`, `complexobject.h`, `boolobject.h`, `sliceobject.h`. -/
import LeanPython.VM.Capi.Abstract
import LeanPython.VM.Capi.Errors
import LeanPython.VM.NumFmt
import LeanPython.VM.Memview
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 toI)

-- ============================================================
-- int
-- ============================================================

def fromI64 (n : USize) : BaseIO USize := intOf n
/-- Number of at most 18 digits of ASCII, with nothing else than a minus sign before it; 1 << 63 for another text. -/
@[extern c inline "({ const char* s_ = (const char*)#1; int neg_ = *s_ == 45; size_t k_ = 0; int64_t v_ = 0; s_ += neg_; while (k_ < 19 && s_[k_] >= 48 && s_[k_] <= 57) v_ = v_ * 10 + (s_[k_++] - 48); \
  k_ == 0 || k_ > 18 || s_[k_] || (k_ > 1 && *s_ == 48) ? (size_t)1 << 63 : (size_t)(neg_ ? -v_ : v_); })"]
private opaque decimalPrim (s : USize) : BaseIO USize
def fromU64 (n : USize) : BaseIO USize := newInt n.toNat
@[export PyLong_FromLong] def longFromLong (n : USize) : BaseIO USize := fromI64 n
@[export PyLong_FromLongLong] def longFromLongLong (n : USize) : BaseIO USize := fromI64 n
@[export PyLong_FromSsize_t] def longFromSsize (n : USize) : BaseIO USize := fromI64 n
@[export PyLong_FromUnsignedLong] def longFromUlong (n : USize) : BaseIO USize := fromU64 n
@[export PyLong_FromUnsignedLongLong] def longFromUlonglong (n : USize) : BaseIO USize := fromU64 n
@[export PyLong_FromSize_t] def longFromSize (n : USize) : BaseIO USize := fromU64 n
/-- Mirrors of values without a cell of their own (`hasCell`) whose address was given as a number; those of the others stay where they are. -/
initialize told : Cell (Std.HashSet USize) ← mkCell {}
def ownPlace (n : USize) : BaseIO Bool := do
  -- the block of a type ends with its class
  if (← flagsOf (← tyOf n)) &&& fType != 0 then return true
  let w ← peek (wordAt n)
  if w == 0 then return ← asleep n
  return hasCell (← getV w)
/-- The number may be made an object again later (`PyLong_AsVoidPtr`), as long as the object lives: the collector lets go of those that ended (`dropTold`). -/
@[export PyLong_FromVoidPtr] def longFromPtr (n : USize) : BaseIO USize := do
  if n != 0 then if ← isMirror n then if !(← told.get).contains n then if !(← ownPlace n) then
    incRef n
    told.modify (·.insert n)
  fromU64 n
@[export PyLong_FromDouble] def longFromDouble (f : Float) : BaseIO USize := obj do call intT #[.float f]
def longFromText (s end_ : USize) (base : UInt32) : BaseIO USize := obj do
  let b := base.toInt32.toInt
  if (b != 0 && b < 2) || b > 36 then valueError "int() arg 2 must be >= 2 and <= 36"
  let bytes ← getBytes s (← strlen s)
  let t := latin1 bytes
  if end_ != 0 then
    -- the longest beginning that is a number
    let mut k := bytes.size
    while k > 0 && (parseInt? (latin1 (bytes.extract 0 k)) b.toNat).isNone do k := k - 1
    poke end_ (s + k.toUSize)
  call intT #[mkText t, .int b]
/-- `end_` receives where reading stopped, for texts in the memory of C. -/
@[export PyLong_FromString] def longFromString (s end_ : USize) (base : UInt32) : BaseIO USize := do
  if base == 10 || base == 0 then
    let n ← decimalPrim s
    if n != (1 : USize) <<< 63 then
      if end_ != 0 then poke end_ (s + (← strlen s))
      return ← fromI64 n
  longFromText s end_ base
@[export PyLong_FromUnicodeObject] def longFromUnicode (u : USize) (base : UInt32) : BaseIO USize := obj do call intT #[← fromC u, .int base.toInt32.toInt]
@[export PyLong_GetInfo] def longInfo : BaseIO USize := obj do getattr (← importModule "sys") "int_info"

/-- Value of an int whose digits fit in 60 bits, read from its block. -/
@[inline] def quickInt (o : USize) : BaseIO (Option USize) := do
  if o == 0 then return none
  if (← flagsOf (← tyOf o)) &&& fInt == 0 then return none
  let tag ← peek (o + Off.long.lv_tag)
  if tag ≥ 24 then return none
  let d ← peek32 (o + Off.long.ob_digit)
  let n ← if tag < 16 then pure d.toUSize else pure (d.toUSize ||| ((← peek32 (o + Off.long.ob_digit + 4)).toUSize <<< 30))
  let n := if tag < 8 then 0 else n
  return some (if tag &&& 3 == 2 then 0 - n else n)
/-- The int of an object that has `__index__`. -/
def longOf (o : USize) : M Int := do
  if o == 0 then badCall
  index (← fromC o)
/-- The int of an int. -/
def longOnly (o : USize) : M Int := do
  if o == 0 then badCall
  if (← flagsOf (← tyOf o)) &&& fInt == 0 then typeError "an integer is required"
  match (← fromC o).prim with | .int n => return n | .bool b => return if b then 1 else 0 | _ => typeError "an integer is required"
def signedOf (o : USize) (ty : String) : BaseIO USize := do
  if let some n ← quickInt o then return n
  api (0 - 1) do
    let n ← longOf o
    if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then overflow s!"Python int too large to convert to C {ty}"
    return Ffi.usz n
@[export PyLong_AsLong] def longAsLong (o : USize) : BaseIO USize := signedOf o "long"
@[export PyLong_AsLongLong] def longAsLongLong (o : USize) : BaseIO USize := do
  if let some n ← quickInt o then return n
  api (0 - 1) do
    let n ← longOf o
    if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then overflow "int too big to convert"
    return Ffi.usz n
@[export PyLean_PyLong_AsInt] def longAsInt (o : USize) : BaseIO USize := api (0 - 1) do
  let n ← longOf o
  if n < -0x80000000 || n > 0x7FFFFFFF then overflow "Python int too large to convert to C int"
  return Ffi.usz n
@[export PyLong_AsSsize_t] def longAsSsize (o : USize) : BaseIO USize := do
  if let some n ← quickInt o then return n
  leaf (0 - 1) do
    let n ← longOnly o
    if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then overflow "Python int too large to convert to C ssize_t"
    return Ffi.usz n
/-- `over` receives -1 or 1, with no exception, when the int is too small or too large. -/
def andOverflow (o over : USize) : BaseIO USize := do
  poke32 over 0
  if let some n ← quickInt o then return n
  api (0 - 1) do
    let n ← longOf o
    if n < -0x8000000000000000 then poke32 over 0xFFFFFFFF; return 0 - 1
    if n > 0x7FFFFFFFFFFFFFFF then poke32 over 1; return 0 - 1
    return Ffi.usz n
@[export PyLong_AsLongAndOverflow] def longAndOverflow (o over : USize) : BaseIO USize := andOverflow o over
@[export PyLong_AsLongLongAndOverflow] def longLongAndOverflow (o over : USize) : BaseIO USize := andOverflow o over
def unsignedOf (o : USize) (ty : String) : BaseIO USize := leaf (0 - 1) do
  let n ← longOnly o
  if n < 0 then overflow (if ty.isEmpty then "can't convert negative int to unsigned" else s!"can't convert negative value to {if ty == "size_t" then ty else "unsigned int"}")
  if n > 0xFFFFFFFFFFFFFFFF then overflow (if ty.isEmpty then "int too big to convert" else s!"Python int too large to convert to C {ty}")
  return n.toNat.toUSize
@[export PyLong_AsUnsignedLong] def longAsUlong (o : USize) : BaseIO USize := unsignedOf o "unsigned long"
@[export PyLong_AsUnsignedLongLong] def longAsUlonglong (o : USize) : BaseIO USize := unsignedOf o ""
@[export PyLong_AsSize_t] def longAsSize (o : USize) : BaseIO USize := unsignedOf o "size_t"
def maskedOf (o : USize) : BaseIO USize := do
  if let some n ← quickInt o then return n
  api (0 - 1) do return maskOf (← longOf o)
@[export PyLong_AsUnsignedLongMask] def longAsUlongMask (o : USize) : BaseIO USize := maskedOf o
@[export PyLong_AsUnsignedLongLongMask] def longAsUlonglongMask (o : USize) : BaseIO USize := maskedOf o
@[export PyLong_AsVoidPtr] def longAsPtr (o : USize) : BaseIO USize := leaf 0 do
  let n ← longOnly o
  if n < -0x8000000000000000 || n > 0xFFFFFFFFFFFFFFFF then overflow (if n < 0 then "Python int too large to convert to C long" else "int too big to convert")
  return maskOf n
@[export PyLong_AsDouble] def longAsDouble (o : USize) : BaseIO Float := do
  match ← (do toFloat (.int (← longOnly o))).toBaseIO with
  | .ok f => return f
  | .error e => setErr e; return -1

@[export PyUnstable_Long_IsCompact] def longCompact (o : USize) : BaseIO USize := return ofBool ((← peek (o + Off.long.lv_tag)) < 16)
@[export PyUnstable_Long_CompactValue] def longCompactValue (o : USize) : BaseIO USize := return ((← quickInt o).getD 0)
@[export PyLean_PyLong_Sign] def longSign (o : USize) : BaseIO USize := return 1 - ((← peek (o + Off.long.lv_tag)) &&& 3)
@[export PyLean_PyLong_NumBits] def longNumBits (o : USize) : BaseIO USize := leaf (0 - 1) do
  let n ← longOnly o
  return if n == 0 then 0 else (Nat.log2 n.natAbs + 1).toUSize
@[export PyLean_PyLong_FromByteArray] def longFromBytes (p n : USize) (little signed : UInt32) : BaseIO USize := do
  let v := readNat (← getBytes p n) 0 n.toNat (little == 0)
  let top := 1 <<< (8 * n.toNat)
  newInt (if signed != 0 && n != 0 && 2 * v ≥ top then (v : Int) - top else v)
@[export PyLean_PyLong_AsByteArray] def longAsBytes (o p n : USize) (little signed : UInt32) : BaseIO USize := leaf (0 - 1) do
  let v ← longOnly o
  if v < 0 && signed == 0 then overflow "can't convert negative int to unsigned"
  let top : Int := (1 <<< (8 * n.toNat) : Nat)
  if (if signed != 0 then 2 * v ≥ top || 2 * v < -top else v ≥ top) then overflow "int too big to convert"
  putBytes p (writeNat (if v < 0 then (v + top).toNat else v.toNat) n.toNat (little == 0))
  return 0
@[export PyLean_PyLong_Format] def longFormat (o : USize) (base : UInt32) : BaseIO USize := nToBase o base
@[export PyLean_PyLong_GCD] def longGcd (a b : USize) : BaseIO USize := obj do return .int (Int.gcd (← longOnly a) (← longOnly b))
@[export PyLean_PyLong_DivmodNear] def longDivmodNear (a b : USize) : BaseIO USize := obj do
  let a ← longOnly a; let b ← longOnly b
  if b == 0 then raise "ZeroDivisionError" "integer division or modulo by zero"
  let q := a.fdiv b
  let r := a - q * b
  -- to the nearest, ties to even
  let up := if b > 0 then 2 * r > b || (2 * r == b && q % 2 != 0) else 2 * r < b || (2 * r == b && q % 2 != 0)
  return .tuple (if up then #[.int (q + 1), .int (r - b)] else #[.int q, .int r])
@[export PyLean_PyLong_Lshift] def longLsh (a n : USize) : BaseIO USize := obj do binop .lShift (.int (← longOnly a)) (.int n.toNat)
@[export PyLean_PyLong_Rshift] def longRsh (a n : USize) : BaseIO USize := obj do binop .rShift (.int (← longOnly a)) (.int n.toNat)
/-- Converters of `PyArg_Parse`: 1, or 0 with an exception. -/
def unsignedConv (o p : USize) (bits : Nat) (ty : String) : BaseIO USize := api 0 do
  let n ← longOf o
  if n < 0 then valueError "value must be positive"
  if n ≥ (1 <<< bits : Nat) then overflow s!"Python int too large for C {ty}"
  putBytes p (writeNat n.toNat (bits / 8))
  return 1
@[export PyLean_PyLong_UnsignedShort_Converter] def convUshort (o p : USize) : BaseIO USize := unsignedConv o p 16 "unsigned short"
@[export PyLean_PyLong_UnsignedInt_Converter] def convUint (o p : USize) : BaseIO USize := unsignedConv o p 32 "unsigned int"
@[export PyLean_PyLong_UnsignedLong_Converter] def convUlong (o p : USize) : BaseIO USize := unsignedConv o p 64 "unsigned long"
@[export PyLean_PyLong_UnsignedLongLong_Converter] def convUlonglong (o p : USize) : BaseIO USize := unsignedConv o p 64 "unsigned long long"
@[export PyLean_PyLong_Size_t_Converter] def convSize (o p : USize) : BaseIO USize := unsignedConv o p 64 "size_t"

-- ============================================================
-- bool
-- ============================================================

@[export PyBool_FromLong] def boolFromLong (n : USize) : BaseIO USize := return if n != 0 then trueC else falseC
@[export Py_IsTrue] def isTrueC (o : USize) : BaseIO USize := return ofBool (o == trueC)
@[export Py_IsFalse] def isFalseC (o : USize) : BaseIO USize := return ofBool (o == falseC)

-- ============================================================
-- float, complex
-- ============================================================

@[export PyFloat_FromDouble] def floatFromDouble (f : Float) : BaseIO USize := newFloat f
@[export PyFloat_FromString] def floatFromString (o : USize) : BaseIO USize := obj do
  let v ← fromC o
  if !(v.prim matches .str _ | .wide _ | .bytes _ | .bytearray _) then
    if (← bytesPlain? v).isNone then typeError s!"float() argument must be a string or a real number, not '{← typeName v}'"
  call floatT #[v]
/-- Value of a float, or of what can become one; `bad` with an exception. -/
def doubleOf (o : USize) : BaseIO Float := do
  if o != 0 then if (← tyOf o) == (← floatTy) then return ← peekF (o + Off.float.ob_fval)
  match ← (do
    if o == 0 then typeError "bad argument type for built-in operation"
    syncIn
    let v ← fromC o
    match v.prim with
    | .float f => return f
    | _ =>
      if let some f ← special v "__float__" then
        let r ← call f #[v]
        let .float x := r.prim | typeError s!"{← typeName v}.__float__ returned non-float (type {← typeName r})"
        if r matches .obj .. then subclassNote s!"{← typeName v}.__float__" r "float"
        return x
      if let some n ← index? v then return ← toFloat (.int n)
      typeError s!"must be real number, not {← typeName v}").toBaseIO with
  | .ok f => syncOut; return f
  | .error e => setErr e; syncOut; return -1
@[export PyFloat_AsDouble] def floatAsDouble (o : USize) : BaseIO Float := doubleOf o
@[export PyFloat_GetMax] def floatMax : BaseIO Float := return Float.ofBits 0x7FEFFFFFFFFFFFFF
@[export PyFloat_GetMin] def floatMin : BaseIO Float := return Float.ofBits 0x0010000000000000
@[export PyFloat_GetInfo] def floatInfo : BaseIO USize := obj do getattr (← importModule "sys") "float_info"
def packAt (f : Float) (p n : USize) (little : UInt32) : BaseIO USize := leaf (0 - 1) do
  putBytes p (writeNat (← packFloat f n.toNat false) n.toNat (little == 0))
  return 0
@[export PyFloat_Pack2] def floatPack2 (f : Float) (p : USize) (little : UInt32) : BaseIO USize := packAt f p 2 little
@[export PyFloat_Pack4] def floatPack4 (f : Float) (p : USize) (little : UInt32) : BaseIO USize := packAt f p 4 little
@[export PyFloat_Pack8] def floatPack8 (f : Float) (p : USize) (little : UInt32) : BaseIO USize := packAt f p 8 little
def unpackAt (p : USize) (n : Nat) (c : Char) (little : UInt32) : BaseIO Float := do
  match unpackItem c (← getBytes p n.toUSize) 0 n (little == 0) with
  | some (.float f) => return f
  | _ => return -1
@[export PyFloat_Unpack2] def floatUnpack2 (p : USize) (little : UInt32) : BaseIO Float := unpackAt p 2 'e' little
@[export PyFloat_Unpack4] def floatUnpack4 (p : USize) (little : UInt32) : BaseIO Float := unpackAt p 4 'f' little
@[export PyFloat_Unpack8] def floatUnpack8 (p : USize) (little : UInt32) : BaseIO Float := unpackAt p 8 'd' little
@[export PyLean_Py_HashDouble] def hashDouble (o : USize) (f : Float) : BaseIO USize := do
  if f.isNaN then return ((o >>> 4) ||| (o <<< 60))
  return (hashFloat f).toUSize

@[export PyComplex_FromDoubles] def complexFrom (a b : Float) : BaseIO USize := toC (.complex a b)
/-- `Py_complex` is passed in two registers, like two doubles. -/
@[export PyComplex_FromCComplex] def complexFromC (a b : Float) : BaseIO USize := toC (.complex a b)
def complexOf (o : USize) : M (Float × Float) := do
  if o == 0 then badCall
  let v ← fromC o
  if let .complex a b := v.prim then return (a, b)
  if let some f ← special v "__complex__" then
    let r ← call f #[v]
    let .complex a b := r.prim | typeError s!"__complex__ returned non-complex (type {← typeName r})"
    if r matches .obj .. then subclassNote "__complex__" r "complex"
    return (a, b)
  match ← (doubleOf o : BaseIO Float) with
  | f => match ← getErr with
    | some e => throw e
    | none => return (f, 0)
@[export PyComplex_RealAsDouble] def complexReal (o : USize) : BaseIO Float := do
  if o != 0 then if let some (a, _) ← isComplex o then return a
  doubleOf o
where
  isComplex (o : USize) : BaseIO (Option (Float × Float)) := do
    match ← (fromC o).toBaseIO with
    | .ok v => match v.prim with | .complex a b => return some (a, b) | _ => return none
    | .error _ => return none
@[export PyComplex_ImagAsDouble] def complexImag (o : USize) : BaseIO Float := do
  match ← (fromC o).toBaseIO with
  | .ok v => match v.prim with | .complex _ b => return b | _ => return 0
  | .error e => setErr e; return -1
/-- `PyComplex_AsCComplex`: the result is written at `out`; -1 with an exception. -/
@[export PyLean_ComplexAs] def complexAs (o out : USize) : BaseIO Unit := do
  match ← (complexOf o).toBaseIO with
  | .ok (a, b) => pokeF out a; pokeF (out + 8) b
  | .error e => setErr e; pokeF out (-1); pokeF (out + 8) 0
/-- The `errno` that C code reads. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define __errno_location __error\n%:endif\n extern int* __errno_location(void); *__errno_location() = #1; lean_box(0); })"] opaque setErrno (n : UInt32) : BaseIO Unit
/-- The arithmetic of `Py_complex`; `op`: 0 sum, 1 difference, 2 product, 3 quotient, 4 power, 5 opposite. -/
@[export PyLean_ComplexOp] def complexOp (a b c d : Float) (op out : USize) : BaseIO Unit := do
  let (x, y) ← match op.toNat with
    | 0 => pure (a + c, b + d) | 1 => pure (a - c, b - d) | 2 => pure (cmul (a, b) (c, d))
    | 3 => orDomain (cdiv (a, b) (c, d))
    | 4 => orDomain (cpow (a, b) (c, d))
    | _ => pure (-a, -b)
  pokeF out x
  pokeF (out + 8) y
where
  orDomain (r : Option (Float × Float)) : BaseIO (Float × Float) := do
    if let some z := r then return z
    -- EDOM
    setErrno 33
    return (0, 0)
@[export PyLean_Py_c_abs] def complexAbs (a b : Float) : BaseIO Float := do
  let r := hypotF a b
  setErrno (if r.isInf && a.isFinite && b.isFinite then 34 else 0)
  return r

-- Functions that return a `Py_complex`, in xmm0 and xmm1, which Lean cannot do.
@[extern c inline "({\n%:ifdef __APPLE__\n__asm__(\".ifndef __Py_c_sum\\n.pushsection __TEXT,__text,regular,pure_instructions\\n.macro cstub name, target, set:vararg\\n.globl _\\\\name\\n.p2align 2\\n_\\\\name:\\n stp x29, x30, [sp, -32]!\\n mov x29, sp\\n \\\\set\\n\
 add x1, sp, 16\\n bl _\\\\target\\n ldp d0, d1, [sp, 16]\\n ldp x29, x30, [sp], 32\\n ret\\n.endm\\n\
cstub _Py_c_sum, PyLean_ComplexOp, mov w0, 0\\n\
cstub _Py_c_diff, PyLean_ComplexOp, mov w0, 1\\n\
cstub _Py_c_prod, PyLean_ComplexOp, mov w0, 2\\n\
cstub _Py_c_quot, PyLean_ComplexOp, mov w0, 3\\n\
cstub _Py_c_pow, PyLean_ComplexOp, mov w0, 4\\n\
cstub _Py_c_neg, PyLean_ComplexOp, mov w0, 5\\n\
cstub PyComplex_AsCComplex, PyLean_ComplexAs, nop\\n\
.purgem cstub\\n.popsection\\n.endif\\n\");\n%:else\n__asm__(\".ifndef _Py_c_sum\\n.pushsection .text\\n\
.macro cstub name, target, set:vararg\\n.globl \\\\name\\n.type \\\\name, @function\\n\\\\name:\\n sub $24, %rsp\\n \\\\set\\n mov %rsp, %rsi\\n call \\\\target@PLT\\n\
 movsd (%rsp), %xmm0\\n movsd 8(%rsp), %xmm1\\n add $24, %rsp\\n ret\\n.endm\\n\
cstub _Py_c_sum, PyLean_ComplexOp, mov $0, %edi\\n\
cstub _Py_c_diff, PyLean_ComplexOp, mov $1, %edi\\n\
cstub _Py_c_prod, PyLean_ComplexOp, mov $2, %edi\\n\
cstub _Py_c_quot, PyLean_ComplexOp, mov $3, %edi\\n\
cstub _Py_c_pow, PyLean_ComplexOp, mov $4, %edi\\n\
cstub _Py_c_neg, PyLean_ComplexOp, mov $5, %edi\\n\
cstub PyComplex_AsCComplex, PyLean_ComplexAs, nop\\n\
.purgem cstub\\n.popsection\\n.endif\\n\");\n%:endif\nlean_box(0); })"]
private opaque complexStubs (u : Unit) : BaseIO Unit
@[noinline] private def defineComplex : BaseIO Unit := complexStubs ()
initialize defineComplex

-- ============================================================
-- slice
-- ============================================================

@[export PySlice_New] def sliceNew (a b c : USize) : BaseIO USize := obj do
  let v (p : USize) : M Value := if p == 0 then pure .none else fromC p
  return .slice (← v a) (← v b) (← v c)
@[export PyLean_PySlice_FromIndices] def sliceFromIndices (a b : USize) : BaseIO USize := toC (span a b)
def clampIdx (v : Value) (dflt : Int) : M Int := do
  if v matches .none then return dflt
  let some n ← index? v | typeError "slice indices must be integers or None or have an __index__ method"
  return max (-0x8000000000000000) (min 0x7FFFFFFFFFFFFFFF n)
@[export PySlice_Unpack] def sliceUnpack (s start stop step : USize) : BaseIO USize := int0 do
  let .slice a b c := (← fromC s).prim | badCall
  let k ← clampIdx c 1
  if k == 0 then valueError "slice step cannot be zero"
  let k := max (-0x7FFFFFFFFFFFFFFF) k
  poke step (Ffi.usz k)
  poke start (Ffi.usz (← clampIdx a (if k < 0 then 0x7FFFFFFFFFFFFFFF else 0)))
  poke stop (Ffi.usz (← clampIdx b (if k < 0 then -0x8000000000000000 else 0x7FFFFFFFFFFFFFFF)))
@[export PySlice_AdjustIndices] def sliceAdjust (len start stop step : USize) : BaseIO USize := do
  let n := toI len; let k := toI step
  let fix (i : Int) : Int :=
    if i < 0 then (let j := i + n; if j < 0 then (if k < 0 then -1 else 0) else j) else if i ≥ n then (if k < 0 then n - 1 else n) else i
  let a := fix (toI (← peek start)); let b := fix (toI (← peek stop))
  poke start (Ffi.usz a)
  poke stop (Ffi.usz b)
  return Ffi.usz (if k < 0 then (if b < a then (a - b - 1) / (-k) + 1 else 0) else if a < b then (b - a - 1) / k + 1 else 0)
@[export PySlice_GetIndicesEx] def sliceIndicesEx (s len start stop step count : USize) : BaseIO USize := do
  if toI (← sliceUnpack s start stop step) < 0 then return 0 - 1
  poke count (← sliceAdjust len start stop (← peek step))
  return 0
@[export PySlice_GetIndices] def sliceIndices (s len start stop step : USize) : BaseIO USize := do
  match ← (do
    let .slice a b c := (← fromC s).prim | return false
    let n := toI len
    let exact (v : Value) (d : Int) : Option Int := match v with | .none => some d | .int k => some k | .bool b => some (if b then 1 else 0) | _ => none
    let some k := exact c 1 | return false
    let some i := exact a (if k < 0 then n - 1 else 0) | return false
    let some j := exact b (if k < 0 then -1 else n) | return false
    let i := if !(a matches .none) && i < 0 then i + n else i
    let j := if !(b matches .none) && j < 0 then j + n else j
    poke step (Ffi.usz k); poke start (Ffi.usz i); poke stop (Ffi.usz j)
    return !(j > n || i ≥ n || k == 0)).toBaseIO with
  | .ok true => return 0
  | _ => return 0 - 1

-- Names that begin with an underscore
underscored numNames "_PyLong_AsInt _PyLong_Sign _PyLong_NumBits _PyLong_FromByteArray _PyLong_AsByteArray _PyLong_Format _PyLong_GCD _PyLong_DivmodNear _PyLong_Lshift _PyLong_Rshift _PyLong_UnsignedShort_Converter _PyLong_UnsignedInt_Converter _PyLong_UnsignedLong_Converter _PyLong_UnsignedLongLong_Converter _PyLong_Size_t_Converter _Py_HashDouble _Py_c_abs _PySlice_FromIndices"

end LeanPython.VM.Capi
