/- C API: private functions that CPython's own parser asks (`pegen.c`, `tokenizer.c`, `Python-ast.c`…) when it is compiled into an extension module, as
`test_peg_generator` does: arenas, tokens, escapes of literals. -/
import LeanPython.VM.Capi.Str
import LeanPython.VM.Capi.Seq
import LeanPython.VM.Capi.State
import LeanPython.VM.Capi.Os
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek poke32)

-- ============================================================
-- Arenas (`pyarena.c`)
-- ============================================================

-- An arena: 0 its first block, 8 the current one, 16 the objects that it owns, 24 how many, 32 the room for them.
-- A block: 0 the next one, 8 its size, 16 what is taken; its memory follows.
private def arenaBlock (size : USize) : BaseIO USize := do
  let b ← callocC (size + 24)
  if b != 0 then poke (b + 8) size
  return b
private def arenaRoom : USize := 8192
private partial def arenaBlocksFree (b : USize) : BaseIO Unit := do
  if b == 0 then return
  let next ← peek b
  cfree b
  arenaBlocksFree next

@[export PyLean_PyArena_New] def arenaNew : BaseIO USize := do
  let b ← arenaBlock arenaRoom
  if b == 0 then return 0
  let a ← calloc 40
  poke a b
  poke (a + 8) b
  return a
/-- The objects go from the last one, as those of the list that CPython has. -/
@[export PyLean_PyArena_Free] def arenaEnd (a : USize) : BaseIO Unit := do
  arenaBlocksFree (← peek a)
  let its ← peek (a + 16)
  let n ← peek (a + 24)
  cfree a
  for i in [0 : n.toNat] do decRef (← peek (its + 8 * (n - 1 - i.toUSize)))
  cfree its
@[export PyLean_PyArena_Malloc] def arenaMalloc (a size : USize) : BaseIO USize := do
  if size > 0x3FFFFFFFFFFFFFFF then return ← leaf 0 outOfMemory
  let size := (size + 7) &&& (0 - 8)
  let b ← peek (a + 8)
  let used ← peek (b + 16)
  if used + size ≤ (← peek (b + 8)) then
    poke (b + 16) (used + size)
    return b + 24 + used
  let new ← arenaBlock (max size arenaRoom)
  if new == 0 then return 0
  poke b new
  poke (a + 8) new
  poke (new + 16) size
  return new + 24
/-- The arena takes the reference; if it fails, the caller keeps it. -/
@[export PyLean_PyArena_AddPyObject] def arenaAdd (a o : USize) : BaseIO USize := do
  if o == 0 then return ← leaf (0 - 1) badCall
  let n ← peek (a + 24)
  let room ← peek (a + 32)
  if n == room then
    let its ← peek (a + 16)
    let more := if room == 0 then 32 else 2 * room
    let new ← callocC (8 * more)
    if new == 0 then return 0 - 1
    if n != 0 then memcpy new its (8 * n)
    cfree its
    poke (a + 16) new
    poke (a + 32) more
  poke ((← peek (a + 16)) + 8 * n) o
  poke (a + 24) (n + 1)
  return 0

-- ============================================================
-- Tokens (`token.c`)
-- ============================================================

/-- Numbers of the operators, as in `pycore_token.h`; 55 is `OP`, for what is none. -/
private def opOf (s : String) : UInt32 := match s with
  | "(" => 7 | ")" => 8 | "[" => 9 | "]" => 10 | ":" => 11 | "," => 12 | ";" => 13 | "+" => 14 | "-" => 15 | "*" => 16 | "/" => 17 | "|" => 18
  | "&" => 19 | "<" => 20 | ">" => 21 | "=" => 22 | "." => 23 | "%" => 24 | "{" => 25 | "}" => 26 | "==" => 27 | "!=" => 28 | "<>" => 28 | "<=" => 29
  | ">=" => 30 | "~" => 31 | "^" => 32 | "<<" => 33 | ">>" => 34 | "**" => 35 | "+=" => 36 | "-=" => 37 | "*=" => 38 | "/=" => 39 | "%=" => 40
  | "&=" => 41 | "|=" => 42 | "^=" => 43 | "<<=" => 44 | ">>=" => 45 | "**=" => 46 | "//" => 47 | "//=" => 48 | "@" => 49 | "@=" => 50 | "->" => 51
  | "..." => 52 | ":=" => 53 | "!" => 54 | _ => 55
private def opChars (cs : List UInt32) : UInt32 :=
  if cs.all (fun c => 32 < c && c < 127) then opOf (String.ofList (cs.map fun c => Char.ofNat c.toNat)) else opOf ""
@[export PyLean_PyToken_OneChar] def tokenOne (a : UInt32) : BaseIO UInt32 := return opChars [a]
@[export PyLean_PyToken_TwoChars] def tokenTwo (a b : UInt32) : BaseIO UInt32 := return opChars [a, b]
@[export PyLean_PyToken_ThreeChars] def tokenThree (a b c : UInt32) : BaseIO UInt32 := return opChars [a, b, c]

-- ============================================================
-- Texts
-- ============================================================

/-- Say which escape was the first invalid one: its character, or the number of an octal one that is too big, -1 if there is none; and its address. -/
private def noteEscape (inv : Option BadEscape) (s charAt ptrAt : USize) : BaseIO Unit := do
  let some (e, i) := inv | return
  poke32 charAt (if e.length > 1 then e.foldl (fun n c => n * 8 + (c.toNat - 48)) 0 else e.foldl (fun _ c => c.toNat) 0).toUInt32
  if let some i := i then poke ptrAt (s + i.toUSize)
private def noEscape (charAt ptrAt : USize) : BaseIO Unit := do
  poke32 charAt 0xFFFFFFFF
  poke ptrAt 0
@[export PyLean_PyBytes_DecodeEscape2] def bytesEscape2 (s n errors charAt ptrAt : USize) : BaseIO USize := do
  noEscape charAt ptrAt
  obj do
    roomFor n
    let (b, inv) ← bytesUnescape (← getBytes s n) (← errorsOf errors)
    noteEscape inv s charAt ptrAt
    return .bytes b
@[export PyLean_PyUnicode_DecodeUnicodeEscapeInternal2] def unicodeEscape2 (s n errors consumed charAt ptrAt : USize) : BaseIO USize := do
  noEscape charAt ptrAt
  obj do
    roomFor n
    let (t, used, inv) ← decEscape (← getBytes s n) (← errorsOf errors) (consumed == 0) false
    noteEscape inv s charAt ptrAt
    if consumed != 0 then poke consumed used.toUSize
    return mkText t

/-- Number of characters at the start of a text that make an identifier. -/
@[export PyLean_PyUnicode_ScanIdentifier] def scanIdentifier (o : USize) : BaseIO USize := leaf 0 do
  let s ← textOnly o
  let ok (c : Char) : Bool := if c.toNat < 128 then c.isAlphanum || c == '_' else Uni.tIdCont.get.has c.toNat
  match s.toList with
  | [] => return 0
  | c :: r =>
    if !(if c.toNat < 128 then c.isAlpha || c == '_' else Uni.tIdStart.get.has c.toNat) then return 0
    return (r.takeWhile ok).length.toUSize + 1
@[export PyLean_PyUnicode_InternMortal] def internMortal (_interp at_ : USize) : BaseIO Unit := internInPlace at_
@[export PyLean_PyUnicode_InternImmortal] def internForEver (_interp at_ : USize) : BaseIO Unit := do
  internInPlace at_
  let o ← peek at_
  if o != 0 then if (← tyOf o) == (← strTy) then poke o immortal

-- ============================================================
-- Files, threads, compiler
-- ============================================================

@[extern c inline "({\n%:ifdef __APPLE__\n%:define __errno_location __error\n%:endif\n extern int getc_unlocked(void*); extern int ungetc(int, void*); extern void flockfile(void*); \
  extern void funlockfile(void*); extern int* __errno_location(void); char* b_ = (char*)#1; char* p_ = b_; int n_ = (int)#2, c_; void* f_ = (void*)#3; \
  if (#4) *__errno_location() = 6; else { flockfile(f_); \
  while (--n_ > 0 && (c_ = getc_unlocked(f_)) != -1) { if (c_ == '\\r') { c_ = getc_unlocked(f_); if (c_ != '\\n') { ungetc(c_, f_); c_ = '\\n'; } } *p_++ = (char)c_; if (c_ == '\\n') break; } \
  funlockfile(f_); *p_ = 0; } (size_t)(p_ - b_); })"]
private opaque linePrim (buf : USize) (n : UInt32) (file fobj : USize) : BaseIO USize
/-- `fgets` that reads each end of line as `\n`. With `fobj`, CPython fails too (`ENXIO`). -/
@[export PyLean_Py_UniversalNewlineFgetsWithSize] def universalFgets (buf : USize) (n : UInt32) (file fobj size : USize) : BaseIO USize := do
  let k ← linePrim buf n file fobj
  if k == 0 then return 0
  poke size k
  return buf
@[export Py_UniversalNewlineFgets] def universalFgets0 (buf : USize) (n : UInt32) (file fobj : USize) : BaseIO USize := do
  return if (← linePrim buf n file fobj) == 0 then 0 else buf

@[export PyLean_Py_dup] def dupC (fd : UInt32) : BaseIO USize := leaf (0 - 1) do
  let r := Ffi.int32 (← Ffi.blocking "fcntl" #[.i fd.toNat, .i (Ffi.plat 1030 67), .i 0])
  if r < 0 then Ffi.osErr
  return r.toNat.toUSize
@[export PyLean_PyThreadState_GetCurrent] def threadStateCurrent : BaseIO USize := current
/-- The tree of C structures would have to be read; the compiler of this interpreter starts from its own. -/
@[export PyLean_PyAST_Compile] def astCompile (_mod _file _flags : USize) (_optimize : UInt32) (_arena : USize) : BaseIO USize := leaf 0 do
  raise "NotImplementedError" "_PyAST_Compile: the compiler does not take a tree made by C code"

underscored pegenNames "_PyArena_New _PyArena_Free _PyArena_Malloc _PyArena_AddPyObject _PyToken_OneChar _PyToken_TwoChars _PyToken_ThreeChars _PyBytes_DecodeEscape2 _PyUnicode_DecodeUnicodeEscapeInternal2 _PyUnicode_ScanIdentifier _PyUnicode_InternMortal _PyUnicode_InternImmortal _Py_UniversalNewlineFgetsWithSize _Py_dup _PyThreadState_GetCurrent _PyAST_Compile"

end LeanPython.VM.Capi
