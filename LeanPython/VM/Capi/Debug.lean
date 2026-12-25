/- C API: the checks around allocated memory that `PYTHONMALLOC=debug` asks for (`obmalloc.c`, `_PyMem_Debug*`).

A block of the domains "raw" and "memory" is laid out as in CPython: 8 bytes with its size (big-endian), the letter of the domain,
7 forbidden bytes, the data, 8 forbidden bytes. An object has our own prefix before it, so its size is noted at the end: the data,
forbidden bytes, then `tailMark` ^^^ size in the last word that `malloc` gave. -/
import LeanPython.VM.Capi.State
import LeanPython.VM.Capi.Mem
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek8 poke8)

@[extern c inline "({ __builtin_memset((void*)#1, (int)#2, #3); lean_box(0); })"] private opaque fill (p byte n : USize) : BaseIO Unit
@[extern c inline "({ \n%:ifdef __APPLE__\n%:define malloc_usable_size malloc_size\n%:endif\nextern size_t malloc_usable_size(void*); malloc_usable_size((void*)#1); })"] private opaque usable (p : USize) : BaseIO USize
@[extern c inline "__builtin_bswap64(#1)"] private opaque swap (n : USize) : USize
private def tailMark : USize := 0x5DEB061A110C5000
private def tooLong (n : USize) : Bool := n > 0x7fffffffffffff00

/-- `_PyObject_DebugDumpAddress` -/
@[noinline] private def dump (p : USize) : BaseIO Unit := do
  let byte (a : USize) : BaseIO Nat := return (← peek8 a).toNat
  let id ← byte (p - 8)
  let n := swap (← peek (p - 16))
  let mut out := s!"Debug memory block at address p=0x{hexPad p.toNat 1}: API '{Char.ofNat id}'\n    {n} bytes originally requested\n    The 7 pad bytes at p-7 are "
  let mut bad := false
  for i in [1:8] do if (← byte (p - i.toUSize)) != 0xFD then bad := true
  if bad then
    out := out ++ "not all FORBIDDENBYTE (0xfd):\n"
    for k in [0:7] do
      let b ← byte (p - (7 - k).toUSize)
      out := out ++ s!"        at p-{7 - k}: 0x{hexPad b 2}{if b != 0xFD then " *** OUCH" else ""}\n"
    out := out ++ "    Because memory is corrupted at the start, the count of bytes requested\n       may be bogus, and checking the trailing pad bytes may segfault.\n"
  else out := out ++ "FORBIDDENBYTE, as expected.\n"
  discard <| (IO.eprint out).toBaseIO
  out := s!"    The 8 pad bytes at tail=0x{hexPad (p + n).toNat 1} are "
  bad := false
  for i in [0:8] do if (← byte (p + n + i.toUSize)) != 0xFD then bad := true
  if bad then
    out := out ++ "not all FORBIDDENBYTE (0xfd):\n"
    for i in [0:8] do
      let b ← byte (p + n + i.toUSize)
      out := out ++ s!"        at tail+{i}: 0x{hexPad b 2}{if b != 0xFD then " *** OUCH" else ""}\n"
  else out := out ++ "FORBIDDENBYTE, as expected.\n"
  if n != 0 then
    out := out ++ "    Data at p:"
    let n := n.toNat
    for i in [0:min n 8] do out := out ++ " " ++ hexPad (← byte (p + i.toUSize)) 2
    if n > 16 then out := out ++ " ..."
    for i in [max 8 (n - 8):n] do out := out ++ " " ++ hexPad (← byte (p + i.toUSize)) 2
    out := out ++ "\n"
  discard <| (IO.eprint (out ++ "\nEnable tracemalloc to get the memory block allocation traceback\n\n")).toBaseIO

/-- Eight forbidden bytes. -/
private def forbidden : USize := 0xFDFDFDFDFDFDFDFD
/-- `_PyMem_DebugCheckAddress` -/
private def check (f : String) (api p : USize) : BaseIO Unit := do
  let head ← peek (p - 8)
  if head &&& 0xFF != api then
    dump p
    fatal f s!"bad ID: Allocated using API '{Char.ofNat (head &&& 0xFF).toNat}', verified using API '{Char.ofNat api.toNat}'"
  if head >>> 8 != forbidden >>> 8 then dump p; fatal f "bad leading pad byte"
  if (← peek (p + swap (← peek (p - 16)))) != forbidden then dump p; fatal f "bad trailing pad byte"

private def checkGil (f : String) : BaseIO Unit := do
  if (← gilStateCheck) == 0 then fatal f "Python memory allocator called without holding the GIL"

private def rawAlloc (zero : Bool) (api n : USize) : BaseIO USize := do
  if tooLong n then return 0
  let q ← if zero then calloc (n + 24) else crealloc 0 (n + 24)
  if q == 0 then return 0
  poke q (swap n)
  poke (q + 8) ((forbidden <<< 8) ||| api)
  if !zero then fill (q + 16) 0xCD n
  poke (q + 16 + n) forbidden
  return q + 16
private def rawFree' (f : String) (api p : USize) : BaseIO Unit := do
  if p != 0 then
    check f api p
    fill (p - 16) 0xDD (swap (← peek (p - 16)) + 24)
    cfree (p - 16)
private def rawRealloc' (f : String) (api p n : USize) : BaseIO USize := do
  if p == 0 then return ← rawAlloc false api n
  check f api p
  let q ← rawAlloc false api n
  if q != 0 then
    let old := swap (← peek (p - 16))
    memcpy q p (min old n)
    fill (p - 16) 0xDD (old + 24)
    cfree (p - 16)
  return q
private def times (n size : USize) : USize := if size != 0 && n > 0x7fffffffffffffff / size then 0 - 1 else n * size

@[export PyLean_dbg_rmalloc] def dbgRawMalloc (c n : USize) : BaseIO USize := rawAlloc false c n
@[export PyLean_dbg_rcalloc] def dbgRawCalloc (c n size : USize) : BaseIO USize := rawAlloc true c (times n size)
@[export PyLean_dbg_rrealloc] def dbgRawRealloc (c p n : USize) : BaseIO USize := rawRealloc' "_PyMem_DebugRawRealloc" c p n
@[export PyLean_dbg_rfree] def dbgRawFree (c p : USize) : BaseIO Unit := rawFree' "_PyMem_DebugRawFree" c p
@[export PyLean_dbg_mmalloc] def dbgMalloc (c n : USize) : BaseIO USize := do checkGil "_PyMem_DebugMalloc"; rawAlloc false c n
@[export PyLean_dbg_mcalloc] def dbgCalloc (c n size : USize) : BaseIO USize := do checkGil "_PyMem_DebugCalloc"; rawAlloc true c (times n size)
@[export PyLean_dbg_mrealloc] def dbgRealloc (c p n : USize) : BaseIO USize := do checkGil "_PyMem_DebugRealloc"; rawRealloc' "_PyMem_DebugRawRealloc" c p n
@[export PyLean_dbg_mfree] def dbgFree (c p : USize) : BaseIO Unit := do checkGil "_PyMem_DebugFree"; rawFree' "_PyMem_DebugRawFree" c p

/-- Forbidden bytes from the end of the data to the size, noted last. -/
private def endMark (p n : USize) : BaseIO Unit := do
  let stop := p - prefixSize + (← usable (p - prefixSize)) - 8
  fill (p + n) 0xFD (stop - (p + n))
  poke stop (tailMark ^^^ n)
/-- Size of an object made by the functions below: 2 ^ 64 - 1 for another one, whose size is not known. -/
private partial def sealed (f : String) (p : USize) : BaseIO USize := do
  let room ← usable (p - prefixSize)
  let stop := p - prefixSize + room - 8
  let n := (← peek stop) ^^^ tailMark
  if n > room then return 0 - 1
  let rec go (a : USize) : BaseIO Unit := do
    if a < stop then
      if (← peek8 a) != 0xFD then fatal f s!"bad trailing pad byte: object at 0x{hexPad p.toNat 1}, {n} bytes requested, byte {a - p}"
      go (a + 1)
  go (p + n)
  return n
@[export PyLean_dbg_omalloc] def dbgObjMalloc (_c n : USize) : BaseIO USize := do
  checkGil "_PyMem_DebugMalloc"
  if tooLong n then return 0
  let p ← blockAlloc (n + 16)
  if p != 0 then
    fill p 0xCD n
    endMark p n
  return p
@[export PyLean_dbg_ocalloc] def dbgObjCalloc (_c n size : USize) : BaseIO USize := do
  checkGil "_PyMem_DebugCalloc"
  let n := times n size
  if tooLong n then return 0
  let p ← blockAlloc (n + 16)
  if p != 0 then endMark p n
  return p
@[export PyLean_dbg_orealloc] def dbgObjRealloc (c p n : USize) : BaseIO USize := do
  if p == 0 then return ← dbgObjMalloc c n
  checkGil "_PyMem_DebugRealloc"
  if tooLong n then return 0
  let old ← sealed "_PyMem_DebugRawRealloc" p
  beforeMove p
  let q ← crealloc (p - prefixSize) (n + 16 + prefixSize)
  if q == 0 then return 0
  let q := q + prefixSize
  if old < n then fill (q + old) 0xCD (n - old)
  endMark q n
  return q
@[export PyLean_dbg_ofree] def dbgObjFree (_c p : USize) : BaseIO Unit := do
  checkGil "_PyMem_DebugFree"
  if p != 0 then
    let n ← sealed "_PyMem_DebugRawFree" p
    untrack p
    if n != 0 - 1 then fill p 0xDD n
    blockFree p

/-- Only the functions in use that are ours are replaced. -/
@[export PyMem_SetupDebugHooks] def setupDebugHooks : BaseIO Unit := do
  for (d, api, k) in [((0 : USize), 'r', "r"), (1, 'm', "m"), (2, 'o', "o")] do
    let t := allocTable + 40 * d
    if (← peek (t + 8)) == 0 then
      let names := ["malloc", "calloc", "realloc", "free"]
      for (n, i) in names.zipIdx do poke (t + 8 * (i + 1).toUSize) (← symAddr s!"PyLean_dbg_{k}{n}")
      poke t api.toNat.toUSize
initialize debugAlloc.set setupDebugHooks

end LeanPython.VM.Capi
