/- C API: functions with a variable number of arguments (`Python/getargs.c`, `Python/modsupport.c`, `PyUnicode_FromFormat`).

C passes such arguments in registers and on the stack. A few instructions of assembly (`defineVariadic`) gather them into a `va_list`
and call the exported function of the same family that takes one; `vaNext` reads the next argument of a `va_list`. -/
import LeanPython.VM.Capi.Core
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 toI usz)

-- `vastub name, off, reg, target`: `name` takes `off / 8` fixed arguments, `target` the same and then, in `reg`, the address of a `va_list`
-- (x86-64 System V); it also stands on the stack for a function with six of them (then `reg` is `rax`).
@[extern c inline "({\n%:ifdef __APPLE__\n__asm__(\".pushsection __TEXT,__text,regular,pure_instructions\\n.ifndef _PyArg_ParseTuple\\n.macro vastub name, reg, target\\n.globl _\\\\name\\n.p2align 2\\n_\\\\name:\\n mov x\\\\reg, sp\\n b _\\\\target\\n.endm\\n\
vastub PyArg_ParseTuple, 2, PyArg_VaParse\\n\
vastub _PyArg_ParseTuple_SizeT, 2, _PyArg_VaParse_SizeT\\n\
vastub PyArg_Parse, 2, PyLean_VaParseOld\\n\
vastub _PyArg_Parse_SizeT, 2, PyLean_VaParseOld_SizeT\\n\
vastub PyArg_ParseTupleAndKeywords, 4, PyArg_VaParseTupleAndKeywords\\n\
vastub _PyArg_ParseTupleAndKeywords_SizeT, 4, _PyArg_VaParseTupleAndKeywords_SizeT\\n\
vastub PyArg_UnpackTuple, 4, PyLean_VaUnpackTuple\\n\
vastub Py_BuildValue, 1, Py_VaBuildValue\\n\
vastub _Py_BuildValue_SizeT, 1, _Py_VaBuildValue_SizeT\\n\
vastub PyUnicode_FromFormat, 1, PyUnicode_FromFormatV\\n\
vastub PyErr_Format, 2, PyErr_FormatV\\n\
vastub PyTuple_Pack, 1, PyLean_VaTuplePack\\n\
vastub PyObject_CallFunction, 2, PyLean_VaCallFunction\\n\
vastub _PyObject_CallFunction_SizeT, 2, PyLean_VaCallFunction_SizeT\\n\
vastub PyEval_CallFunction, 2, PyLean_VaCallFunction\\n\
vastub PyObject_CallMethod, 3, PyLean_VaCallMethod\\n\
vastub PyEval_CallMethod, 3, PyLean_VaCallMethod\\n\
vastub _PyObject_CallMethod_SizeT, 3, PyLean_VaCallMethod_SizeT\\n\
vastub _PyObject_CallMethodId, 3, PyLean_VaCallMethodId\\n\
vastub _PyObject_CallMethodId_SizeT, 3, PyLean_VaCallMethodId_SizeT\\n\
vastub _PyObject_CallMethod, 3, PyLean_VaCallMethodObj\\n\
vastub PyObject_CallFunctionObjArgs, 1, PyLean_VaCallFunctionObjArgs\\n\
vastub PyObject_CallMethodObjArgs, 2, PyLean_VaCallMethodObjArgs\\n\
vastub _PyObject_CallMethodIdObjArgs, 2, PyLean_VaCallMethodIdObjArgs\\n\
vastub PyBytes_FromFormat, 1, PyBytes_FromFormatV\\n\
vastub PyErr_WarnFormat, 3, PyLean_VaWarnFormat\\n\
vastub _PyErr_FormatFromCause, 2, PyLean_VaFormatFromCause\\n\
vastub PyErr_ResourceWarning, 3, PyLean_VaResourceWarning\\n\
vastub PyErr_WarnExplicitFormat, 6, PyLean_VaWarnExplicitFormat\\n\
vastub _PyArg_UnpackStack, 5, PyLean_VaUnpackStack\\n\
vastub _PyArg_ParseStack, 3, PyLean_VaParseStack\\n\
vastub _PyArg_ParseStack_SizeT, 3, PyLean_VaParseStack\\n\
vastub _PyArg_ParseStackAndKeywords, 4, PyLean_VaParseStackKw\\n\
vastub _PyArg_ParseStackAndKeywords_SizeT, 4, PyLean_VaParseStackKw\\n\
vastub _PyArg_ParseTupleAndKeywordsFast, 3, PyLean_VaParseTupleKwFast\\n\
vastub _PyArg_ParseTupleAndKeywordsFast_SizeT, 3, PyLean_VaParseTupleKwFast\\n\
.purgem vastub\\n.endif\\n.popsection\\n\");\n%:else\n__asm__(\".pushsection .text\\n.ifndef PyArg_ParseTuple\\n\
.macro vastub name, off, reg, target\\n.globl \\\\name\\n.type \\\\name, @function\\n.balign 16\\n\\\\name:\\n.cfi_startproc\\n\
subq $216, %rsp\\n.cfi_adjust_cfa_offset 216\\n\
movq %rdi, 32(%rsp)\\nmovq %rsi, 40(%rsp)\\nmovq %rdx, 48(%rsp)\\nmovq %rcx, 56(%rsp)\\nmovq %r8, 64(%rsp)\\nmovq %r9, 72(%rsp)\\n\
testb %al, %al\\nje 1f\\n\
movaps %xmm0, 80(%rsp)\\nmovaps %xmm1, 96(%rsp)\\nmovaps %xmm2, 112(%rsp)\\nmovaps %xmm3, 128(%rsp)\\n\
movaps %xmm4, 144(%rsp)\\nmovaps %xmm5, 160(%rsp)\\nmovaps %xmm6, 176(%rsp)\\nmovaps %xmm7, 192(%rsp)\\n1:\\n\
movl $\\\\off, 8(%rsp)\\nmovl $48, 12(%rsp)\\nleaq 224(%rsp), %rax\\nmovq %rax, 16(%rsp)\\nleaq 32(%rsp), %rax\\nmovq %rax, 24(%rsp)\\n\
leaq 8(%rsp), %\\\\reg\\nsubq $16, %rsp\\nmovq %rax, (%rsp)\\ncall \\\\target@PLT\\naddq $232, %rsp\\n.cfi_adjust_cfa_offset -216\\nret\\n.cfi_endproc\\n.size \\\\name, .-\\\\name\\n.endm\\n\
vastub PyArg_ParseTuple, 16, rdx, PyArg_VaParse\\n\
vastub _PyArg_ParseTuple_SizeT, 16, rdx, _PyArg_VaParse_SizeT\\n\
vastub PyArg_Parse, 16, rdx, PyLean_VaParseOld\\n\
vastub _PyArg_Parse_SizeT, 16, rdx, PyLean_VaParseOld_SizeT\\n\
vastub PyArg_ParseTupleAndKeywords, 32, r8, PyArg_VaParseTupleAndKeywords\\n\
vastub _PyArg_ParseTupleAndKeywords_SizeT, 32, r8, _PyArg_VaParseTupleAndKeywords_SizeT\\n\
vastub PyArg_UnpackTuple, 32, r8, PyLean_VaUnpackTuple\\n\
vastub Py_BuildValue, 8, rsi, Py_VaBuildValue\\n\
vastub _Py_BuildValue_SizeT, 8, rsi, _Py_VaBuildValue_SizeT\\n\
vastub PyUnicode_FromFormat, 8, rsi, PyUnicode_FromFormatV\\n\
vastub PyErr_Format, 16, rdx, PyErr_FormatV\\n\
vastub PyTuple_Pack, 8, rsi, PyLean_VaTuplePack\\n\
vastub PyObject_CallFunction, 16, rdx, PyLean_VaCallFunction\\n\
vastub _PyObject_CallFunction_SizeT, 16, rdx, PyLean_VaCallFunction_SizeT\\n\
vastub PyEval_CallFunction, 16, rdx, PyLean_VaCallFunction\\n\
vastub PyObject_CallMethod, 24, rcx, PyLean_VaCallMethod\\n\
vastub PyEval_CallMethod, 24, rcx, PyLean_VaCallMethod\\n\
vastub _PyObject_CallMethod_SizeT, 24, rcx, PyLean_VaCallMethod_SizeT\\n\
vastub _PyObject_CallMethodId, 24, rcx, PyLean_VaCallMethodId\\n\
vastub _PyObject_CallMethodId_SizeT, 24, rcx, PyLean_VaCallMethodId_SizeT\\n\
vastub _PyObject_CallMethod, 24, rcx, PyLean_VaCallMethodObj\\n\
vastub PyObject_CallFunctionObjArgs, 8, rsi, PyLean_VaCallFunctionObjArgs\\n\
vastub PyObject_CallMethodObjArgs, 16, rdx, PyLean_VaCallMethodObjArgs\\n\
vastub _PyObject_CallMethodIdObjArgs, 16, rdx, PyLean_VaCallMethodIdObjArgs\\n\
vastub PyBytes_FromFormat, 8, rsi, PyBytes_FromFormatV\\n\
vastub PyErr_WarnFormat, 24, rcx, PyLean_VaWarnFormat\\n\
vastub _PyErr_FormatFromCause, 16, rdx, PyLean_VaFormatFromCause\\n\
vastub PyErr_ResourceWarning, 24, rcx, PyLean_VaResourceWarning\\n\
vastub PyErr_WarnExplicitFormat, 48, rax, PyLean_VaWarnExplicitFormat\\n\
vastub _PyArg_UnpackStack, 40, r9, PyLean_VaUnpackStack\\n\
vastub _PyArg_ParseStack, 24, rcx, PyLean_VaParseStack\\n\
vastub _PyArg_ParseStack_SizeT, 24, rcx, PyLean_VaParseStack\\n\
vastub _PyArg_ParseStackAndKeywords, 32, r8, PyLean_VaParseStackKw\\n\
vastub _PyArg_ParseStackAndKeywords_SizeT, 32, r8, PyLean_VaParseStackKw\\n\
vastub _PyArg_ParseTupleAndKeywordsFast, 24, rcx, PyLean_VaParseTupleKwFast\\n\
vastub _PyArg_ParseTupleAndKeywordsFast_SizeT, 24, rcx, PyLean_VaParseTupleKwFast\\n\
.purgem vastub\\n.endif\\n.popsection\\n\");\n%:endif\nlean_box(0); })"]
private opaque variadicPrim (u : Unit) : BaseIO Unit
@[noinline] private def defineVariadic : BaseIO Unit := variadicPrim ()
initialize defineVariadic

/-- Next argument that is an integer or an address. -/
def vaNext (va : USize) : BaseIO USize := do
  if Ffi.isMac then
    let p ← peek va
    poke va (p + 8)
    return ← peek p
  let gp ← peek32 va
  if gp < 48 then
    poke32 va (gp + 8)
    peek ((← peek (va + 16)) + gp.toUSize)
  else
    let p ← peek (va + 8)
    poke (va + 8) (p + 8)
    peek p
/-- Next `double`. -/
def vaFloat (va : USize) : BaseIO Float := do
  if Ffi.isMac then
    let p ← peek va
    poke va (p + 8)
    return ← peekF p
  let fp ← peek32 (va + 4)
  if fp < 176 then
    poke32 (va + 4) (fp + 16)
    peekF ((← peek (va + 16)) + fp.toUSize)
  else
    let p ← peek (va + 8)
    poke (va + 8) (p + 8)
    peekF p
def vaInt (va : USize) : BaseIO Int := return Ffi.int32 (toI (← vaNext va))
/-- `va_copy`: functions given a `va_list` leave it as it was. On macOS a `va_list` is not the address of a structure but that of the next argument: the copy
is a word that holds it, so `va` has the same meaning for `vaNext` on both systems. -/
def withVa {α : Type} (va : USize) (f : USize → M α) : M α := do
  let c ← calloc 24
  if Ffi.isMac then poke c va else memcpy c va 24
  try f c finally cfree c
/-- For who reads a `va_list` that nobody uses afterwards: on macOS the word that `vaNext` moves is made first. -/
@[inline] def onVa {α : Type} (va : USize) (f : USize → BaseIO α) : BaseIO α := do
  if Ffi.isMac then
    let c ← calloc 8
    poke c va
    let r ← f c
    cfree c
    return r
  else f va
@[inline] def onVaM {α : Type} (va : USize) (f : USize → M α) : M α := if Ffi.isMac then withVa va f else f va

/-- Text of the bytes at an address; `n` is their number, or -1 for up to the zero. -/
def utf8At (p : USize) (n : Int := -1) : M Value := do
  let b ← getBytes p (← if n < 0 then strlen p else pure n.toNat.toUSize)
  match String.fromUTF8? b with
  | some s => return mkText (ofRaw s)
  -- raises the right UnicodeDecodeError
  | none => callMeth (.bytes b) "decode" #[.lit "utf-8"]
def textAt (p : USize) : M String := do
  if p == 0 then badCall
  let some s := (← utf8At p).text? | badCall
  return s

/-- `PyUnicode_AsUTF8AndSize`: address and size of the text in UTF-8, kept by the object. -/
def asUtf8 (p : USize) : M (USize × USize) := do
  if (← flagsOf (← tyOf p)) &&& fStr == 0 then typeError "bad argument type for built-in operation"
  let st ← peek32 (p + Off.ascii.state)
  if st &&& 0x60 == 0x60 then return (p + asciiSize, ← peek (p + Off.ascii.length))
  let q ← peek (p + Off.compact.utf8)
  if q != 0 then return (q, ← peek (p + Off.compact.utf8_length))
  let .bytes b ← callMeth (← fromC p) "encode" #[.lit "utf-8"] | raise "SystemError" "encoding a str did not give bytes"
  roomFor b.usize
  let q ← calloc (b.usize + 1)
  putBytes q b
  poke (p + Off.compact.utf8) q
  poke (p + Off.compact.utf8_length) b.usize
  return (q, b.usize)

-- ============================================================
-- PyUnicode_FromFormat
-- ============================================================

partial def fromFormat (fmt : USize) (va : USize) : M String := do
  let f ← getBytes fmt (← strlen fmt)
  let at_ (i : Nat) : Char := (f[i]?.map fun b => Char.ofNat b.toNat).getD '\x00'
  let mut out := ""
  let mut i := 0
  let mut lit := ByteArray.empty
  while i < f.size do
    if at_ i != '%' then
      if f[i]! ≥ 128 then valueError s!"PyUnicode_FromFormatV() expects an ASCII-encoded format string, got a non-ASCII byte: 0x{String.ofList (Nat.toDigits 16 f[i]!.toNat)}"
      lit := lit.push f[i]!
      i := i + 1
      continue
    out := out ++ Ffi.fsDecode lit
    lit := .empty
    let start := i
    i := i + 1
    if at_ i == '%' then out := out.push '%'; i := i + 1; continue
    let mut (left, zero) := (false, false)
    while at_ i == '-' || at_ i == '0' do
      if at_ i == '-' then left := true else zero := true
      i := i + 1
    let mut width : Int := -1
    if at_ i == '*' then
      width := ← vaInt va
      if width < 0 then left := true; width := -width
      i := i + 1
    else if (at_ i).isDigit then
      width := 0
      while (at_ i).isDigit do width := width * 10 + ((at_ i).toNat - 48 : Nat); i := i + 1
      if width > 0x7FFFFFFFFFFFFFFF then valueError "width too big"
    let mut prec : Int := -1
    if at_ i == '.' then
      i := i + 1
      if at_ i == '*' then
        prec := ← vaInt va
        if prec < 0 then prec := -2
        i := i + 1
      else if (at_ i).isDigit then
        prec := 0
        while (at_ i).isDigit do prec := prec * 10 + ((at_ i).toNat - 48 : Nat); i := i + 1
        if prec > 0x7FFFFFFFFFFFFFFF then valueError "precision too big"
    let mut long := false
    let mut sized := false
    if at_ i == 'l' then
      sized := true
      if at_ (i + 1) == 'l' then i := i + 2 else long := true; i := i + 1
    else if at_ i == 'z' || at_ i == 't' || at_ i == 'j' then sized := true; i := i + 1
    let c := at_ i
    let bad : M Unit := do raise "SystemError" s!"invalid format string: {Ffi.fsDecode (f.extract start f.size)}"
    let str (s : String) : String :=
      let s := if prec ≥ 0 then cutP s prec.toNat else s
      let fill := String.ofList (List.replicate (width.toNat - lenP s) ' ')
      if left then s ++ fill else fill ++ s
    -- cut before it is decoded, so that a character is not split
    let cstring (p : USize) : M String := do
      let n ← if prec == -1 then strlen p else do
        let mut n : USize := 0
        while ← andAlso (prec < 0 || (n.toNat : Int) < prec) (return (← peek8 (p + n)) != 0) do n := n + 1
        pure n
      let some s := (← callMeth (.bytes (← getBytes p n)) "decode" #[.lit "utf-8", .lit "replace"]).text? | return ""
      return str s
    let wide (p : USize) : M String := do
      let mut s := ""
      let mut q := p
      while ← andAlso (prec < 0 || (lenP s : Int) < prec) (return (← peek32 q) != 0) do s := pushN s (← peek32 q).toNat; q := q + 4
      return str s
    match c with
    | 'c' =>
      if sized || width ≥ 0 || prec ≥ 0 then bad
      let n ← vaInt va
      if n < 0 || n > 0x10FFFF then raise "OverflowError" "character argument not in range(0x110000)"
      out := pushN out n.toNat
    | 'd' | 'i' | 'o' | 'u' | 'x' | 'X' =>
      let x ← vaNext va
      let signed := c == 'd' || c == 'i'
      let n : Int := if sized then (if signed then toI x else x.toNat) else if signed then Ffi.int32 (toI x) else x.toUInt32.toNat
      let ds := Nat.toDigits (match c with | 'o' => 8 | 'x' | 'X' => 16 | _ => 10) n.natAbs
      let ds := if c == 'X' then ds.map Char.toUpper else ds
      let sign := if n < 0 then 1 else 0
      let mut p := max prec.toNat ds.length
      let w := max width.toNat (p + sign)
      if zero && !left then p := w - sign
      let s := (if n < 0 then "-" else "") ++ String.ofList (List.replicate (p - ds.length) '0' ++ ds)
      let fill := String.ofList (List.replicate (w - s.length) ' ')
      out := out ++ (if left then s ++ fill else fill ++ s)
    | 'p' =>
      if sized || width ≥ 0 || prec ≥ 0 then bad
      out := out ++ "0x" ++ String.ofList (Nat.toDigits 16 (← vaNext va).toNat)
    | 's' =>
      if sized && !long then bad
      let p ← vaNext va
      out := out ++ (← if sized then wide p else cstring p)
    | 'U' | 'S' | 'R' | 'A' =>
      if sized then bad
      let v ← fromC (← vaNext va)
      let s ← match c with
        | 'U' => match v.prim with | .str s | .wide s => pure s | _ => raise "SystemError" "bad argument to internal function"
        | 'S' => strV v
        | 'R' => reprV v
        | _ => match ← call ((← rdDict builtinsD).getStr? "ascii" |>.getD .none) #[v] with | .str s | .wide s => pure s | _ => pure ""
      out := out ++ str s
    | 'V' =>
      if sized && !long then bad
      let p ← vaNext va
      let q ← vaNext va
      if p != 0 then
        let some s := ((← fromC p).prim).text? | raise "SystemError" "bad argument to internal function"
        out := out ++ str s
      else out := out ++ (← if sized then wide q else cstring q)
    | _ => bad
    i := i + 1
  return out ++ Ffi.fsDecode lit

@[export PyUnicode_FromFormatV] def unicodeFromFormatV (fmt va : USize) : BaseIO USize := obj do
  return mkText (← withVa va (fromFormat fmt ·))
@[export PyErr_FormatV] def errFormatV (exc fmt va : USize) : BaseIO USize := api 0 do
  discard <| getErr
  let s ← withVa va (fromFormat fmt ·)
  throw (← newExc (← fromC exc) (mkText s))

-- ============================================================
-- PyArg_Parse...
-- ============================================================

/-- What a conversion needs: the format and the place in it, the arguments, what to undo after a failure. -/
structure Parse where
  fmt : ByteArray
  pos : Cell Nat
  va : USize
  /-- `#` gives a `Py_ssize_t`. -/
  sized : Bool
  undo : Cell (Array (M Unit))
  levels : Cell (Array Nat)

def Parse.at (s : Parse) (i : Nat) : Char := (s.fmt[i]?.map fun b => Char.ofNat b.toNat).getD '\x00'
def Parse.cur (s : Parse) : BaseIO Char := return s.at (← s.pos.get)
def Parse.skip (s : Parse) : BaseIO Unit := s.pos.modify (· + 1)

def isTuple (p : USize) : BaseIO Bool := return (← flagsOf (← tyOf p)) &&& fTuple != 0
def tupleLen (p : USize) : BaseIO Nat := return (← peek (p + Off.var.ob_size)).toNat
def tupleItem (p : USize) (i : Nat) : BaseIO USize := peek (p + Off.tuple.ob_item + i.toUSize * 8)
def overflow {α : Type} (m : String) : M α := raise "OverflowError" m
/-- `PyLong_AsLong` -/
def asLong (p : USize) : M Int := do
  let n ← index (← fromC p)
  if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then overflow "Python int too large to convert to C long"
  return n
def maskOf (n : Int) : USize := (n % 0x10000000000000000).toNat.toUSize
def nameOf (p : USize) : BaseIO String := do
  if p == noneC then return "None"
  cstr (← peek ((← tyOf p) + Off.ty.tp_name))
def cut (s : String) (n : Nat) : String := cutP s n

/-- Functions of the buffer protocol, found by name. -/
def bufferCall (f : String) (a b c : USize := 0) : M USize := do
  let some q ← Ffi.sym? f | raise "NotImplementedError" s!"{f} is not available"
  callRaw q a b c
/-- `PyBuffer_FillInfo` for memory that only is read. -/
def fillInfo (view obj p n : USize) : M Unit := do
  for i in [0:(bufSize / 8).toNat] do poke (view + i.toUSize * 8) 0
  if obj != 0 then incRef obj
  poke (view + Off.buf.obj) obj
  poke (view + Off.buf.buf) p
  poke (view + Off.buf.len) n
  poke (view + Off.buf.itemsize) 1
  poke32 (view + Off.buf.readonly) 1
  poke32 (view + Off.buf.ndim) 1

mutual
/-- Convert one item; the message is `none` when it went well. -/
partial def convItem (s : Parse) (p : USize) : M (Option String) := do
  if (← s.cur) == '(' then
    s.skip
    let r ← convTuple s p
    if r.isNone then s.skip
    return r
  let r ← convSimple s p
  if r.isSome then s.levels.set #[]
  return r

partial def convTuple (s : Parse) (p : USize) : M (Option String) := do
  let mut level := 0
  let mut n := 0
  let mut i ← s.pos.get
  repeat
    let c := s.at i
    i := i + 1
    if c == '(' then
      if level == 0 then n := n + 1
      level := level + 1
    else if c == ')' then
      if level == 0 then break
      level := level - 1
    else if c == ':' || c == ';' || c == '\x00' then break
    else if level == 0 && c.isAlpha && c != 'e' then n := n + 1
  let v ← fromC p
  let seq ← match v.prim with
    | .bytes _ => pure false
    | .dict _ => pure false
    | _ => pure ((← lookupMro (← typeOfM v) "__getitem__").isSome)
  if !seq then
    s.levels.set #[]
    return s!"must be {n}-item sequence, not {cut (← nameOf p) 50}"
  let len ← pyLen v
  if len != n then
    s.levels.set #[]
    return s!"must be sequence of length {n}, not {len}"
  for k in [0:n] do
    let q ← if ← isTuple p then do let q ← tupleItem p k; incRef q; pure q else
      match ← (getitem v (.int k)).toBaseIO with
      | .ok x => toC x
      | .error _ => s.levels.set #[k + 1]; return some "is not retrievable"
    let r ← try convItem s q finally decRef q
    if r.isSome then
      s.levels.modify (#[k + 1] ++ ·)
      return r
  return none

partial def convSimple (s : Parse) (p : USize) : M (Option String) := do
  let c ← s.cur
  s.skip
  let next := vaNext s.va
  let err (what : String) : M (Option String) := do
    if what.startsWith "(" then return some (cut what 100)
    return some s!"must be {cut what 50}, not {cut (← nameOf p) 50}"
  let has (f : USize) : BaseIO Bool := return (← flagsOf (← tyOf p)) &&& f != 0
  let clean : M Unit := do if !s.sized then raise "SystemError" "PY_SSIZE_T_CLEAN macro must be defined for '#' formats"
  let suffix (x : Char) : BaseIO Bool := do if (← s.cur) == x then s.skip; return true else return false
  let small (what : String) (lo hi : Int) (put : Int → USize → BaseIO Unit) : M (Option String) := do
    let q ← next
    let n ← asLong p
    if n < lo then overflow s!"{what} is less than minimum"
    if n > hi then overflow s!"{what} is greater than maximum"
    put n q
    return none
  let bits (put : USize → USize → BaseIO Unit) : M (Option String) := do
    let q ← next
    put q (maskOf (← index (← fromC p)))
    return none
  let object (f : USize) (what : String) : M (Option String) := do
    let q ← next
    if !(← has f) then return ← err what
    poke q p
    return none
  -- a view, then what is wrong with it
  let view (q : USize) (flags : USize) (what : String) : M (Option String) := do
    if (← has fBytes) && flags == 0 then
      fillInfo q p (p + Off.bytes.ob_sval) (← peek (p + Off.var.ob_size))
      return none
    if Ffi.int32 (toI (← bufferCall "PyObject_GetBuffer" p q flags)) != 0 then
      if let some e ← getErr then if flags == 0 then throw e
      return ← err what
    if Ffi.int32 (toI (← bufferCall "PyBuffer_IsContiguous" q 67)) == 0 then
      discard <| bufferCall "PyBuffer_Release" q
      return ← err "contiguous buffer"
    return none
  let undoView (q : USize) : BaseIO Unit := s.undo.modify (·.push (do discard <| bufferCall "PyBuffer_Release" q))
  -- address and size of the contents of an object that cannot change
  let contents : M (Except (Option String) (USize × USize)) := do
    if ← has fBytes then return .ok (p + Off.bytes.ob_sval, ← peek (p + Off.var.ob_size))
    let procs ← peek ((← tyOf p) + Off.ty.tp_as_buffer)
    if procs != 0 then if (← peek (procs + 8)) != 0 then return .error (← err "read-only bytes-like object")
    -- built-in ones that have to be told when the view ends
    let v ← fromC p
    if (v.prim matches .bytearray _ | .mview _) || ["array.array", "mmap.mmap"].contains (← tpName (← typeOfM v)) then
      return .error (← err "read-only bytes-like object")
    let q ← calloc bufSize
    if let some m ← view q 0 "bytes-like object" then cfree q; return .error (some m)
    let r := (← peek (q + Off.buf.buf), ← peek (q + Off.buf.len))
    discard <| bufferCall "PyBuffer_Release" q
    cfree q
    return .ok r
  let utf8 : M (Except (Option String) (USize × USize)) := do
    match ← (asUtf8 p).toBaseIO with
    | .ok r => return .ok r
    | .error e => setErr e; return .error (some "(unicode conversion error)")
  match c with
  | 'b' => small "unsigned byte integer" 0 255 fun n q => poke8 q n.toNat.toUInt8
  | 'B' => bits fun q n => poke8 q n.toUInt8
  | 'h' => small "signed short integer" (-0x8000) 0x7FFF fun n q => poke16 q (maskOf n).toUInt16
  | 'H' => bits fun q n => poke16 q n.toUInt16
  | 'i' => do
    let q ← next
    let n ← asLong p
    if n > 0x7FFFFFFF then overflow "signed integer is greater than maximum"
    if n < -0x80000000 then overflow "signed integer is less than minimum"
    poke32 q (maskOf n).toUInt32
    return none
  | 'I' => bits fun q n => poke32 q n.toUInt32
  | 'n' => do
    let q ← next
    let n ← index (← fromC p)
    if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then overflow "Python int too large to convert to C ssize_t"
    poke q (maskOf n)
    return none
  | 'l' => do
    let q ← next
    poke q (maskOf (← asLong p))
    return none
  | 'L' => do
    let q ← next
    let n ← index (← fromC p)
    if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then overflow "int too big to convert"
    poke q (maskOf n)
    return none
  | 'k' | 'K' => do
    let q ← next
    if !(← has fInt) then return ← err "int"
    poke q (maskOf (← index (← fromC p)))
    return none
  | 'f' => do
    let q ← next
    poke32 q (rawBits32 (← toFloat (← fromC p)).toFloat32)
    return none
  | 'd' => do
    let q ← next
    pokeF q (← toFloat (← fromC p))
    return none
  | 'D' => do
    let q ← next
    let v ← fromC p
    let v ← match v.prim with
      | .complex .. => pure v.prim
      | _ => if (← lookupMro (← typeOfM v) "__complex__").isSome then call complexT #[v] else pure (Value.complex (← toFloat v) 0)
    if let .complex a b := v then pokeF q a; pokeF (q + 8) b
    return none
  | 'c' => do
    let q ← next
    match (← fromC p).prim with
    | .bytes b => if b.size == 1 then poke8 q b[0]!; return none
    | .bytearray r => let b ← (r.ref ByteArray).get; if b.size == 1 then poke8 q b[0]!; return none
    | _ => pure ()
    err "a byte string of length 1"
  | 'C' => do
    let q ← next
    if let some x := ((← fromC p).prim).text? then if lenP x == 1 then poke32 q (points x)[0]!.toUInt32; return none
    err "a unicode character"
  | 'p' => do
    let q ← next
    poke32 q (if ← truthy (← fromC p) then 1 else 0)
    return none
  | 'y' => do
    let q ← next
    if ← suffix '*' then
      if let some m ← view q 0 "bytes-like object" then return some m
      undoView q
      return none
    let (a, n) ← match ← contents with | .ok r => pure r | .error m => return m
    poke q a
    if ← suffix '#' then clean; poke (← next) n
    else if (← strlen a) != n then valueError "embedded null byte"
    return none
  | 's' | 'z' => do
    let q ← next
    let null := c == 'z' && p == noneC
    if ← suffix '*' then
      if null then fillInfo q 0 0 0
      else if ← has fStr then match ← utf8 with | .ok (a, n) => fillInfo q p a n | .error m => return m
      else if let some m ← view q 0 "bytes-like object" then return some m
      undoView q
      return none
    if ← suffix '#' then
      clean
      let size ← next
      let (a, n) ← if null then pure (0, 0) else match ← (if ← has fStr then utf8 else contents) with | .ok r => pure r | .error m => return m
      poke q a
      poke size n
      return none
    if null then poke q 0; return none
    if !(← has fStr) then return ← err (if c == 'z' then "str or None" else "str")
    let (a, n) ← match ← utf8 with | .ok r => pure r | .error m => return m
    if (← strlen a) != n then valueError "embedded null character"
    poke q a
    return none
  | 'e' => do
    let enc ← next
    let enc ← if enc == 0 then pure "utf-8" else cstr enc
    let recode ← if ← suffix 's' then pure true else if ← suffix 't' then pure false else return ← err "(unknown parser marker combination)"
    let q ← next
    if q == 0 then return ← err "(buffer is NULL)"
    let v := (← fromC p).prim
    let b ← match recode, v with
      | false, .bytes b => pure b
      | false, .bytearray r => (r.ref ByteArray).get
      | _, .str _ | _, .wide _ => match ← (callMeth v "encode" #[mkText enc]).toBaseIO with
        | .ok (.bytes b) => pure b
        | .ok _ => return ← err "(encoding failed)"
        | .error e => setErr e; return ← err "(encoding failed)"
      | _, _ => return ← err (if recode then "str" else "str, bytes or bytearray")
    if ← suffix '#' then
      clean
      let size ← next
      if size == 0 then return ← err "(buffer_len is NULL)"
      if (← peek q) != 0 then
        let room ← peek size
        if b.usize + 1 > room then valueError s!"encoded string too long ({b.size}, maximum length {toI room - 1})"
        putBytes (← peek q) b
        poke8 ((← peek q) + b.usize) 0
        poke size b.usize
        return none
      poke size b.usize
    else if b.data.contains 0 then return ← err "encoded string without null bytes"
    -- the caller frees it with `PyMem_Free`
    roomFor b.usize
    let a ← calloc (b.usize + 1)
    putBytes a b
    poke q a
    s.undo.modify (·.push (do cfree a; poke q 0))
    return none
  | 'S' => object fBytes "bytes"
  | 'U' => object fStr "str"
  | 'Y' => do
    let q ← next
    if !((← fromC p).prim matches .bytearray _) then return ← err "bytearray"
    poke q p
    return none
  | 'O' => do
    if ← suffix '!' then
      let ty ← next
      let q ← next
      if (← tyOf p) != ty then if !(← isSubclassRaw (← clsOf (← tyOf p)) (← clsOf ty)) then return ← err (← cstr (← peek (ty + Off.ty.tp_name)))
      poke q p
      return none
    if ← suffix '&' then
      let f ← next
      let q ← next
      let r ← callC f p q
      if r.toUInt32 == 0 then return ← err "(unspecified)"
      if r.toUInt32 == 0x20000 then s.undo.modify (·.push (do discard <| callC f 0 q))
      return none
    poke (← next) p
    return none
  | 'w' => do
    let q ← next
    if !(← suffix '*') then return ← err "(invalid use of 'w' format character)"
    if let some m ← view q 1 "read-write bytes-like object" then return some m
    undoView q
    return none
  | _ => err "(impossible<bad format char>)"
end

/-- Pass over an item that has no argument. -/
partial def skipItem (s : Parse) : M (Option String) := do
  let c ← s.cur
  s.skip
  let next : M Unit := do discard <| vaNext s.va
  let suffix (x : Char) : BaseIO Bool := do if (← s.cur) == x then s.skip; return true else return false
  if "bBhHiIlkLKnfdDcCpSYU".contains c then next; return none
  match c with
  | 'e' =>
    next
    if !((← suffix 's') || (← suffix 't')) then return some "impossible<bad format char>"
    next
    if ← suffix '#' then next
    return none
  | 's' | 'z' | 'y' | 'w' =>
    next
    if ← suffix '#' then
      if !s.sized then return some "PY_SSIZE_T_CLEAN macro must be defined for '#' formats"
      next
    else discard <| suffix '*'
    return none
  | 'O' =>
    if (← suffix '!') || (← suffix '&') then next
    next
    return none
  | '(' =>
    while (← s.cur) != ')' do
      if (← s.cur) == '\x00' then return some "Unmatched left paren in format string"
      if let some m ← skipItem s then return some m
    s.skip
    return none
  | ')' => return some "Unmatched right paren in format string"
  | _ => return some "impossible<bad format char>"

/-- Raise what a conversion complains of, unless it raised something itself. -/
def convError {α : Type} (s : Parse) (arg : Nat) (msg : String) (fname custom : Option String) : M α := do
  if let some e ← getErr then throw e
  let text ← match custom with
    | some m => pure m
    | none => do
      let mut t := match fname with | some n => cut n 200 ++ "() " | none => ""
      t := t ++ "argument" ++ (if arg > 0 then s!" {arg}" else "")
      if arg > 0 then for l in ← s.levels.get do if l > 0 then t := t ++ s!", item {l - 1}"
      pure (t ++ " " ++ cut msg 256)
  raise (if msg.startsWith "(" then "SystemError" else "TypeError") text

/-- Run a parse; what it allocated goes away if it fails. -/
def withParse (fmt va : USize) (sized : Bool) (act : Parse → M Unit) : M USize := do
  let c ← calloc 24
  if Ffi.isMac then poke c va else memcpy c va 24
  let s : Parse := { fmt := ← getBytes fmt (← strlen fmt), pos := ← mkCell 0, va := c, sized, undo := ← mkCell #[], levels := ← mkCell #[] }
  try act s
  catch e =>
    for u in ← s.undo.get do u
    cfree c
    throw e
  cfree c
  return 1

/-- Function name after `:`, message after `;`. -/
def formatEnd (fmt : ByteArray) : Option String × Option String :=
  let s := (String.fromUTF8? fmt).getD ""
  match s.splitOn ":" with
  | _ :: rest@(_ :: _) => (some (":".intercalate rest), none)
  | _ => match s.splitOn ";" with
    | _ :: rest@(_ :: _) => (none, some (";".intercalate rest))
    | _ => (none, none)

/-- `vgetargs1_impl` -/
partial def parseArgs (s : Parse) (old : Option USize) (args : Array USize) : M Unit := do
  let mut (least, max, level, i) := ((none : Option Nat), 0, 0, 0)
  repeat
    let c := s.at i
    i := i + 1
    if c == '(' then
      if level == 0 then max := max + 1
      level := level + 1
    else if c == ')' then
      if level == 0 then raise "SystemError" "excess ')' in getargs format"
      level := level - 1
    else if c == '\x00' || c == ':' || c == ';' then break
    else if c == '|' then least := if level == 0 then some max else least
    else if level == 0 && c.isAlpha && c != 'e' then max := max + 1
  if level != 0 then raise "SystemError" "missing ')' in getargs format"
  let min := least.getD max
  let (fname, custom) := formatEnd s.fmt
  let fn := match fname with | some n => cut n 200 ++ "()" | none => "function"
  if let some p := old then
    if max == 0 then
      if p != 0 then typeError s!"{fn} takes no arguments"
    else if min == 1 && max == 1 then
      if p == 0 then typeError s!"{fn} takes at least one argument"
      if let some m ← convItem s p then
        -- the levels begin with the argument itself
        let l ← s.levels.get
        s.levels.set (l.extract 1 l.size)
        convError s (l[0]?.getD 0) m fname custom
    else raise "SystemError" "old style getargs format uses new features"
    return
  let n := args.size
  if n < min || max < n then
    if let some m := custom then typeError m
    let k := if n < min then min else max
    typeError s!"{fn} takes {if min == max then "exactly" else if n < min then "at least" else "at most"} {k} argument{if k == 1 then "" else "s"} ({n} given)"
  for h : k in [0:n] do
    if (← s.cur) == '|' then s.skip
    if let some m ← convItem s args[k] then convError s (k + 1) m fname custom
  let c ← s.cur
  if c != '\x00' && !c.isAlpha && !['(', '|', ':', ';'].contains c then raise "SystemError" s!"bad format string: {cut (Ffi.fsDecode s.fmt) 200}"

def parseTuple (args fmt va : USize) (sized : Bool) : BaseIO USize := api 0 do
  if !(← isTuple args) then raise "SystemError" "new style getargs format but argument is not a tuple"
  let a ← (Array.range (← tupleLen args)).mapM (tupleItem args ·)
  withParse fmt va sized fun s => parseArgs s none a
/-- The usual formats with arguments of the exact types, read at once: 1, or 0 to go the long way (`va` is then as it was). -/
@[extern c inline "({ size_t* t_ = (size_t*)#1; const char* f_ = (const char*)#2; size_t r_ = 0; \
  extern char PyLong_Type[], PyFloat_Type[], PyUnicode_Type[], PyBytes_Type[], _Py_NoneStruct[], _Py_TrueStruct[], _Py_FalseStruct[]; \
  if (t_ && (((size_t*)t_[1])[21] >> 26 & 1)) { size_t n_ = t_[2], k_ = 0; int opt_ = 0; __builtin_va_list ap_; \n%:ifdef __APPLE__\nap_ = (__builtin_va_list)#3;\n%:else\n__builtin_va_copy(ap_, *(__builtin_va_list*)#3);\n%:endif\n \
    for (;;) { char c_ = *f_++; if (!c_ || c_ == ':' || c_ == ';') { r_ = k_ == n_; break; } if (c_ == '|') { opt_ = 1; continue; } \
      if (k_ == n_) { r_ = opt_; break; } if (c_ == '$') break; \
      size_t* p_ = (size_t*)t_[3 + k_++]; size_t ty_ = p_[1]; \
      if (c_ == 'O') { if (*f_ == '!') { f_++; size_t w_ = __builtin_va_arg(ap_, size_t); size_t* o_ = __builtin_va_arg(ap_, size_t*); if (ty_ != w_) break; *o_ = (size_t)p_; } \
        else if (*f_ == '&') break; else *__builtin_va_arg(ap_, size_t*) = (size_t)p_; } \
      else if (c_ == 'U' || c_ == 'S') { size_t* o_ = __builtin_va_arg(ap_, size_t*); if (ty_ != (size_t)(c_ == 'U' ? PyUnicode_Type : PyBytes_Type)) break; *o_ = (size_t)p_; } \
      else if (c_ == 'i' || c_ == 'l' || c_ == 'n' || c_ == 'L') { size_t g_ = p_[2]; if (ty_ != (size_t)PyLong_Type || g_ >= 24) break; \
        int64_t v_ = g_ < 8 ? 0 : ((uint32_t*)p_)[6]; if (g_ >= 16) v_ |= (int64_t)((uint32_t*)p_)[7] << 30; if ((g_ & 3) == 2) v_ = -v_; \
        if (c_ == 'i') { if (v_ != (int32_t)v_) break; *__builtin_va_arg(ap_, int32_t*) = (int32_t)v_; } else *__builtin_va_arg(ap_, int64_t*) = v_; } \
      else if (c_ == 'd' || c_ == 'f') { if (ty_ != (size_t)PyFloat_Type) break; double v_ = ((double*)p_)[2]; \
        if (c_ == 'd') *__builtin_va_arg(ap_, double*) = v_; else *__builtin_va_arg(ap_, float*) = (float)v_; } \
      else if (c_ == 'p') { if (p_ != (size_t*)_Py_TrueStruct && p_ != (size_t*)_Py_FalseStruct) break; *__builtin_va_arg(ap_, int32_t*) = p_ == (size_t*)_Py_TrueStruct; } \
      else if ((c_ == 's' || c_ == 'z') && *f_ != '*') { size_t* o_ = __builtin_va_arg(ap_, size_t*); int h_ = *f_ == '#'; if (h_) { if (!#4) break; f_++; } \
        const char* a_ = 0; size_t l_ = 0; if (ty_ == (size_t)PyUnicode_Type) { if ((((uint32_t*)p_)[8] & 0x60) != 0x60) break; a_ = (const char*)(p_ + 5); l_ = p_[2]; if (!h_ && __builtin_strlen(a_) != l_) break; } \
        else if (c_ != 'z' || p_ != (size_t*)_Py_NoneStruct) break; \
        *o_ = (size_t)a_; if (h_) *__builtin_va_arg(ap_, size_t*) = l_; } \
      else break; } \
    __builtin_va_end(ap_); } r_; })"]
private opaque quickPrim (args fmt va : USize) (sized : Bool) : BaseIO USize
@[noinline] def quickParse (args fmt va : USize) (sized : Bool) : BaseIO USize := quickPrim args fmt va sized

@[export PyArg_VaParse] def argVaParse (args fmt va : USize) : BaseIO USize := do
  if (← quickParse args fmt va false) == 1 then return 1
  parseTuple args fmt va false
@[export PyLean_PyArg_VaParse_SizeT] def argVaParseS (args fmt va : USize) : BaseIO USize := do
  if (← quickParse args fmt va true) == 1 then return 1
  parseTuple args fmt va true
@[export PyLean_VaParseOld] def argVaParseOld (p fmt va : USize) : BaseIO USize := api 0 do withParse fmt va false fun s => parseArgs s (some p) #[]
@[export PyLean_VaParseOld_SizeT] def argVaParseOldS (p fmt va : USize) : BaseIO USize := api 0 do withParse fmt va true fun s => parseArgs s (some p) #[]

/-- Keyword arguments, wherever they come from: number, borrowed reference by name (or 0), names. -/
structure KwArgs where
  count : Nat := 0
  get : String → M USize := fun _ => return 0
  names : M (Array Value) := return #[]
def dictKw (kwargs : USize) : M KwArgs := do
  if kwargs == 0 then return {}
  let .dict r := (← fromC kwargs).prim | raise "SystemError" "bad argument to internal function"
  let d ← rdDict r
  return { count := d.live, get := fun s => do match ← d.ask s with | some v => lend kwargs (hashStr s) v | none => return 0, names := return d.keys }
def unexpectedKw (kw : KwArgs) (keys : Array String) (fn : String) : M Unit := do
  for k in ← kw.names do
    let some n := k.prim.text? | typeError "keywords must be strings"
    if !keys.contains n then typeError s!"'{n}' is an invalid keyword argument for {fn}"
  typeError s!"invalid keyword argument for {fn}"

/-- `vgetargskeywords` -/
partial def parseKw (s : Parse) (args : Array USize) (kw : KwArgs) (names : USize) : M Unit := do
  let (fname, custom) := formatEnd s.fmt
  let fn := match fname with | some n => cut n 200 ++ "()" | none => "function"
  let mut keys := #[]
  repeat
    let q ← peek (names + keys.usize * 8)
    if q == 0 then break
    keys := keys.push (← cstr q)
  let mut pos := 0
  while keys[pos]? == some "" do pos := pos + 1
  if (keys.extract pos keys.size).contains "" then raise "SystemError" "Empty keyword parameter name"
  let len := keys.size
  let nargs := args.size
  let mut nkw := kw.count
  let s' (n : Nat) := if n == 1 then "" else "s"
  if nargs + nkw > len then
    typeError s!"{fn} takes at most {len} {if nargs == 0 then "keyword " else ""}argument{s' len} ({nargs + nkw} given)"
  let mut min : Option Nat := none
  let mut max : Option Nat := none
  let mut skip := false
  let mut i := 0
  while i < len do
    if (← s.cur) == '|' then
      if min.isSome then raise "SystemError" "Invalid format string (| specified twice)"
      min := some i
      s.skip
      if max.isSome then raise "SystemError" "Invalid format string ($ before |)"
    if (← s.cur) == '$' then
      if max.isSome then raise "SystemError" "Invalid format string ($ specified twice)"
      max := some i
      s.skip
      if i < pos then raise "SystemError" "Empty parameter name after $"
      if skip then break
      if i < nargs then
        if i == 0 then typeError s!"{fn} takes no positional arguments"
        typeError s!"{fn} takes {if min.isSome then "at most" else "exactly"} {i} positional argument{s' i} ({nargs} given)"
    if ['\x00', ':', ';'].contains (← s.cur) then raise "SystemError" s!"More keyword list entries ({len}) than format specifiers ({i})"
    if !skip then
      let arg ← if h : i < args.size then pure args[i]
        else if nkw > 0 && i ≥ pos then kw.get keys[i]!
        else pure 0
      if arg != 0 && i ≥ nargs then nkw := nkw - 1
      if arg != 0 then
        if let some m ← convItem s arg then convError s (i + 1) m fname custom
        i := i + 1
        continue
      if min.all (i < ·) then
        if i < pos then skip := true
        else typeError s!"{fn} missing required argument '{keys[i]!}' (pos {i + 1})"
      if nkw == 0 && !skip then return
    let start ← s.pos.get
    if let some m ← skipItem s then raise "SystemError" s!"{m}: '{Ffi.fsDecode (s.fmt.extract start s.fmt.size)}'"
    i := i + 1
  if skip then
    let k := match min with | some m => Nat.min pos m | none => pos
    typeError s!"{fn} takes {if k < i then "at least" else "exactly"} {k} positional argument{s' k} ({nargs} given)"
  if !['\x00', ':', ';', '|', '$'].contains (← s.cur) then
    raise "SystemError" s!"more argument specifiers than keyword list entries (remaining format:'{Ffi.fsDecode (s.fmt.extract (← s.pos.get) s.fmt.size)}')"
  if nkw > 0 then
    for j in [pos:nargs] do
      if (← kw.get keys[j]!) != 0 then typeError s!"argument for {fn} given by name ('{keys[j]!}') and position ({j + 1})"
    unexpectedKw kw (keys.extract pos len) (if fname.isSome then fn else "this function")

def parseTupleKw (args kwargs fmt names va : USize) (sized : Bool) : BaseIO USize := api 0 do
  let ok ← if args == 0 || fmt == 0 || names == 0 then pure false else isTuple args
  if !ok then raise "SystemError" "bad argument to internal function"
  withParse fmt va sized fun s => do
    parseKw s (← (Array.range (← tupleLen args)).mapM (tupleItem args ·)) (← dictKw kwargs) names
@[export PyArg_VaParseTupleAndKeywords] def argVaKw (args kwargs fmt names va : USize) : BaseIO USize := do
  if kwargs == 0 then if (← quickParse args fmt va false) == 1 then return 1
  parseTupleKw args kwargs fmt names va false
@[export PyLean_PyArg_VaParseTupleAndKeywords_SizeT] def argVaKwS (args kwargs fmt names va : USize) : BaseIO USize := do
  if kwargs == 0 then if (← quickParse args fmt va true) == 1 then return 1
  parseTupleKw args kwargs fmt names va true

@[export PyLean_VaUnpackTuple] def argUnpack (args name min max va : USize) : BaseIO USize := leaf 0 do
  if !(← isTuple args) then raise "SystemError" "PyArg_UnpackTuple() argument list is not a tuple"
  let n ← tupleLen args
  let fn ← if name == 0 then pure "unpacked tuple should have " else pure ((← cstr name) ++ " expected ")
  let bad (how : String) (k : Nat) : M USize := typeError
    s!"{fn}{if min == max then "" else how}{k} {if name == 0 then "element" else "argument"}{if k == 1 then "" else "s"}, {if name == 0 then "but has" else "got"} {n}"
  if n < min.toNat then return ← bad "at least " min.toNat
  if n > max.toNat then return ← bad "at most " max.toNat
  onVaM va fun va => do for i in [0:n] do poke (← vaNext va) (← tupleItem args i)
  return 1

@[export PyArg_ValidateKeywordArguments] def argValidateKw (kwargs : USize) : BaseIO USize := api 0 do
  let .dict r := (← fromC kwargs).prim | raise "SystemError" "bad argument to internal function"
  if (← rdDict r).keys.any fun k => !(k.prim matches .str _ | .wide _) then typeError "keywords must be strings"
  return 1

-- ============================================================
-- Py_BuildValue
-- ============================================================

/-- Number of items up to a closing character. -/
def countItems (s : Parse) (close : Char) : M Nat := do
  let mut (n, level, i) := (0, 0, ← s.pos.get)
  while level > 0 || s.at i != close do
    let c := s.at i
    if c == '\x00' then raise "SystemError" "unmatched paren in format"
    if c == '(' || c == '[' || c == '{' then
      if level == 0 then n := n + 1
      level := level + 1
    else if c == ')' || c == ']' || c == '}' then level := level - 1
    else if !['#', '&', ',', ':', ' ', '\t'].contains c then if level == 0 then n := n + 1
    i := i + 1
  return n

mutual
partial def buildItems (s : Parse) (close : Char) (n : Nat) : M (Array Value) := do
  let mut a := #[]
  -- a failure is raised after the others are read, whose references (`N`) are given to us
  let mut err := none
  for _ in [0:n] do
    match ← (buildItem s).toBaseIO with
    | .ok v => a := a.push v
    | .error e => if err.isNone then err := some e
  if let some e := err then throw e
  if (← s.cur) != close then raise "SystemError" "Unmatched paren in format"
  if close != '\x00' then s.skip
  return a

partial def buildItem (s : Parse) : M Value := do
  let c ← s.cur
  s.skip
  let next := vaNext s.va
  let suffix (x : Char) : BaseIO Bool := do if (← s.cur) == x then s.skip; return true else return false
  let size : M Int := do
    if !(← suffix '#') then return -1
    if !s.sized then
      discard next
      raise "SystemError" "PY_SSIZE_T_CLEAN macro must be defined for '#' formats"
    return toI (← next)
  match c with
  | '(' => return .tuple (← buildItems s ')' (← countItems s ')'))
  | '[' => mkList (← buildItems s ']' (← countItems s ']'))
  | '{' =>
    let n ← countItems s '}'
    if n % 2 == 1 then raise "SystemError" "Bad dict format"
    let a ← buildItems s '}' n
    let mut d := Dict.empty
    for i in [0:n / 2] do d ← dictSet d a[2 * i]! a[2 * i + 1]!
    mkDict d
  | 'b' | 'B' | 'h' | 'i' => return .int (← vaInt s.va)
  | 'H' | 'I' => return .int (← next).toUInt32.toNat
  | 'n' | 'l' | 'L' => return .int (toI (← next))
  | 'k' | 'K' => return .int (← next).toNat
  | 'f' | 'd' => return .float (← vaFloat s.va)
  | 'D' => let p ← next; return .complex (← peekF p) (← peekF (p + 8))
  | 'c' => return .bytes ⟨#[(← next).toUInt8]⟩
  | 'C' =>
    let n ← vaInt s.va
    if n < 0 || n > 0x10FFFF then valueError "chr() arg not in range(0x110000)"
    return mkText (strN n.toNat)
  | 'u' =>
    let p ← next
    let n ← size
    if p == 0 then return .none
    let mut t := ""
    let mut q := p
    while (← if n < 0 then pure ((← peek32 q) != 0) else pure (decide ((lenP t : Int) < n))) do t := pushN t (← peek32 q).toNat; q := q + 4
    return mkText t
  | 's' | 'z' | 'U' =>
    let p ← next
    let n ← size
    if p == 0 then return .none else utf8At p n
  | 'y' =>
    let p ← next
    let n ← size
    if p == 0 then return .none
    return .bytes (← getBytes p (← if n < 0 then strlen p else pure n.toNat.toUSize))
  | 'N' | 'S' | 'O' =>
    if ← suffix '&' then
      let f ← next
      return ← result (← callC f (← next))
    let p ← next
    if p == 0 then
      if let some e ← getErr then throw e
      raise "SystemError" "NULL object passed to Py_BuildValue"
    if c == 'N' then takeC p else fromC p
  | ':' | ',' | ' ' | '\t' => buildItem s
  | _ => raise "SystemError" "bad format char passed to Py_BuildValue"
end

def buildValue (fmt va : USize) (sized : Bool) : BaseIO USize := do
  -- a NULL argument means that the current exception goes on
  api 0 do
    let out ← mkCell (0 : USize)
    discard <| withParse fmt va sized fun s => do
      let n ← countItems s '\x00'
      out.set (← toC (← if n == 0 then pure .none else if n == 1 then buildItem s else pure (.tuple (← buildItems s '\x00' n))))
    out.get
@[export Py_VaBuildValue] def vaBuildValue (fmt va : USize) : BaseIO USize := buildValue fmt va false
@[export PyLean_Py_VaBuildValue_SizeT] def vaBuildValueS (fmt va : USize) : BaseIO USize := buildValue fmt va true

@[export PyLean_VaTuplePack] def tuplePack (n va : USize) : BaseIO USize := do
  if toI n < 0 then return ← leaf 0 badCall
  if n > 0x80000000000 then return ← leaf 0 do roomFor (0 - 1); return 0
  if n == 0 then return ← toC (.tuple #[])
  -- the items are looked at when somebody needs them: the type of an instance may not be ready yet (NumPy)
  let p ← newBlock (← tupleTy) (Off.tuple.ob_item + n * 8)
  poke (p + Off.var.ob_size) n
  onVa va fun va => do for i in [0:n.toNat] do
    let x ← vaNext va
    incRef x
    poke (p + Off.tuple.ob_item + i.toUSize * 8) x
  return p

-- What Argument Clinic uses (`_PyArg_...`)

@[export PyLean_PyArg_BadArgument] def argBad (fname display expected p : USize) : BaseIO Unit := do
  discard <| leaf 0 do typeError s!"{cut (← cstr fname) 200}() {cut (← cstr display) 200} must be {cut (← cstr expected) 50}, not {cut (← nameOf p) 50}"
def checkCount (name : USize) (n min max : Nat) : M Unit := do
  let fn ← if name == 0 then pure "unpacked tuple should have " else pure ((← cstr name) ++ " expected ")
  let bad (how : String) (k : Nat) : M Unit := typeError
    s!"{fn}{if min == max then "" else how}{k} {if name == 0 then "element" else "argument"}{if k == 1 then "" else "s"}, {if name == 0 then "but has" else "got"} {n}"
  if n < min then bad "at least " min
  if n > max then bad "at most " max
@[export PyLean_PyArg_CheckPositional] def argCheckPositional (name n min max : USize) : BaseIO USize := leaf 0 do
  checkCount name n.toNat min.toNat max.toNat
  return 1
@[export PyLean_VaUnpackStack] def argUnpackStack (args n name min max va : USize) : BaseIO USize := leaf 0 do
  checkCount name n.toNat min.toNat max.toNat
  onVaM va fun va => do for i in [0:n.toNat] do poke (← vaNext va) (← peek (args + i.toUSize * 8))
  return 1
@[export PyLean_PyArg_NoKeywords] def argNoKeywords (name kw : USize) : BaseIO USize := api 0 do
  if kw == 0 then return 1
  let .dict r ← fromC kw | raise "SystemError" "bad argument to internal function"
  if (← rdDict r).live == 0 then return 1
  typeError s!"{cut (← cstr name) 200}() takes no keyword arguments"
@[export PyLean_PyArg_NoPositional] def argNoPositional (name args : USize) : BaseIO USize := leaf 0 do
  if args == 0 then return 1
  if !(← isTuple args) then raise "SystemError" "bad argument to internal function"
  if (← tupleLen args) == 0 then return 1
  typeError s!"{cut (← cstr name) 200}() takes no positional arguments"
@[export PyLean_PyArg_NoKwnames] def argNoKwnames (name names : USize) : BaseIO USize := leaf 0 do
  if names == 0 then return 1
  if (← tupleLen names) == 0 then return 1
  typeError s!"{← cstr name}() takes no keyword arguments"

def readStack (args n : USize) : BaseIO (Array USize) := (Array.range n.toNat).mapM fun i => peek (args + i.toUSize * 8)
def stackKw (args n names : USize) : M KwArgs := do
  if names == 0 then return {}
  let k ← tupleLen names
  let ns ← (Array.range k).mapM fun i => do fromC (← tupleItem names i)
  let vs ← readStack (args + n * 8) k.toUSize
  return { count := k, get := fun s => return match ns.findIdx? (fun v => match v.prim with | .str x | .wide x => x == s | _ => false) with | some i => vs[i]! | none => 0, names := pure ns }
@[export PyLean_VaParseStack] def argParseStack (args n fmt va : USize) : BaseIO USize := api 0 do
  withParse fmt va true fun s => do parseArgs s none (← readStack args n)
/-- With a `_PyArg_Parser`, whose names are in an array and whose format may be missing. -/
def parserKeys (parser : USize) : M (Array String × Nat) := do
  let names ← peek (parser + Off.parser.keywords)
  let mut keys := #[]
  repeat
    let q ← peek (names + keys.usize * 8)
    if q == 0 then break
    keys := keys.push (← cstr q)
  let mut pos := 0
  while keys[pos]? == some "" do pos := pos + 1
  return (keys, pos)
def parserName (parser : USize) : M (Option String) := do
  let f ← peek (parser + Off.parser.fname)
  if f != 0 then return some (← cstr f)
  let format ← peek (parser + Off.parser.format)
  if format == 0 then return none
  return (formatEnd (← getBytes format (← strlen format))).1
@[export PyLean_VaParseStackKw] def argParseStackKw (args n kwnames parser va : USize) : BaseIO USize := api 0 do
  withParse (← peek (parser + Off.parser.format)) va true fun s => do
    parseKw s (← readStack args n) (← stackKw args n kwnames) (← peek (parser + Off.parser.keywords))
@[export PyLean_VaParseTupleKwFast] def argParseTupleKwFast (args kwargs parser va : USize) : BaseIO USize := api 0 do
  withParse (← peek (parser + Off.parser.format)) va true fun s => do
    parseKw s (← (Array.range (← tupleLen args)).mapM (tupleItem args ·)) (← dictKw kwargs) (← peek (parser + Off.parser.keywords))

@[export PyLean_PyArg_UnpackKeywords] def argUnpackKeywords (args0 n0 kwargs kwnames parser : USize) (minpos maxpos minkw : UInt32) (buf : USize) : BaseIO USize := api 0 do
  if parser == 0 then raise "SystemError" "bad argument to internal function"
  let args := if args0 == 0 && n0 == 0 then buf else args0
  let n := n0.toNat
  let (minpos, maxpos, minkw) := (minpos.toNat, maxpos.toNat, minkw.toNat)
  let limit := if minkw > 0 then maxpos + minkw else minpos
  let kw ← if kwargs != 0 then dictKw kwargs else stackKw args n0 kwnames
  if kw.count == 0 && minkw == 0 && minpos ≤ n && n ≤ maxpos then return args
  let (keys, pos) ← parserKeys parser
  let name ← parserName parser
  let fn := match name with | some s => cut s 200 ++ "()" | none => "function"
  let s' (k : Nat) := if k == 1 then "" else "s"
  if n + kw.count > keys.size then
    typeError s!"{fn} takes at most {keys.size} {if n == 0 then "keyword " else ""}argument{s' keys.size} ({n + kw.count} given)"
  if n > maxpos then
    if maxpos == 0 then typeError s!"{fn} takes no positional arguments"
    typeError s!"{fn} takes {if minpos < maxpos then "at most" else "exactly"} {maxpos} positional argument{s' maxpos} ({n} given)"
  let minonly := Nat.min pos minpos
  if n < minonly then typeError s!"{fn} takes {if minonly < maxpos then "at least" else "exactly"} {minonly} positional argument{s' minonly} ({n} given)"
  memcpy buf args (n0 * 8)
  let mut left := kw.count
  for i in [max n pos : keys.size] do
    if left == 0 && i ≥ limit then break
    let p ← if left > 0 then kw.get keys[i]! else pure 0
    poke (buf + i.toUSize * 8) p
    if p != 0 then left := left - 1
    else if i < minpos || (maxpos ≤ i && i < limit) then typeError s!"{fn} missing required argument '{keys[i]!}' (pos {i + 1})"
  if left > 0 then
    for i in [pos:n] do
      if (← kw.get keys[i]!) != 0 then typeError s!"argument for {fn} given by name ('{keys[i]!}') and position ({i + 1})"
    unexpectedKw kw (keys.extract pos keys.size) (if name.isSome then fn else "this function")
  return buf

@[export PyLean_VaWarnExplicitFormat] def errWarnExplicitFormat (cat file : USize) (line : UInt32) (module reg fmt va : USize) : BaseIO USize := do
  let some f ← Ffi.sym? "PyErr_WarnExplicitObject" | return 0 - 1
  let m ← obj do return mkText (← withVa va (fromFormat fmt ·))
  if m == 0 then return 0 - 1
  let a ← toC (mkText (← cstr file))
  let b ← if module == 0 then pure 0 else toC (mkText (← cstr module))
  let r ← callRaw f cat m a line.toUSize b reg
  for p in [m, a, b] do decRef? p
  return r

underscored argsNames "_PyArg_VaParse_SizeT _PyArg_VaParseTupleAndKeywords_SizeT _Py_VaBuildValue_SizeT _PyArg_BadArgument _PyArg_CheckPositional _PyArg_NoKeywords _PyArg_NoPositional _PyArg_NoKwnames _PyArg_UnpackKeywords"

end LeanPython.VM.Capi
