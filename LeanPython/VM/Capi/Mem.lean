/- C API: memory, creation of objects, tracking by the collector (`pymem.h`, `objimpl.h`). -/
import Std.Data.HashSet
import LeanPython.VM.Capi.Errors
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32)

/-- `tp_traverse` and `tp_clear` run for the collector, which looks at the attributes that Lean holds and empties them by itself. -/
initialize inCollector : Cell (ByThread Unit) ← mkCell #[]

-- ============================================================
-- `PyMem_*`: C alone, which may be called without the lock
-- ============================================================

@[extern c inline "({ extern void* malloc(size_t); (size_t)malloc(#1 ? #1 : 1); })"] private opaque mallocPrim (n : USize) : BaseIO USize
@[extern c inline "({ extern void* calloc(size_t, size_t); (size_t)((#1 && #2) ? calloc(#1, #2) : calloc(1, 1)); })"] private opaque callocPrim (n size : USize) : BaseIO USize
@[extern c inline "({ extern void* realloc(void*, size_t); size_t n_ = #2 ? #2 : 1; (size_t)(#3 && mi_is_in_heap_region((void*)#1) ? mi_realloc((void*)#1, n_) : realloc((void*)#1, n_)); })"]
private opaque reallocPrim (p n : USize) (strays : Bool) : BaseIO USize
def crealloc (p n : USize) : BaseIO USize := do reallocPrim p n (← strays)
private def tooBig (n : USize) : Bool := n > 0x7fffffffffffffff

/-- `PyMemAllocatorEx` of each domain (raw, memory, objects), empty as long as `PyMem_SetAllocator` was not called. -/
@[extern c inline "({ static size_t t_[15]; (size_t)t_; })"] private opaque tablePrim (u : UInt8) : BaseIO USize
-- an action: C asks for memory before the constants of a module are there
@[noinline] def allocTable : BaseIO USize := tablePrim 0
/-- The function `i` (1 malloc, 2 calloc, 3 realloc, 4 free) of a domain, or what stands for it here. -/
@[inline] def viaAlloc (domain i : USize) (a b : USize) (own : BaseIO USize) : BaseIO USize := do
  let t := (← allocTable) + 40 * domain
  let f ← peek (t + 8 * i)
  if f == 0 then own else callRaw f (← peek t) a b
private def malloc' (d n : USize) : BaseIO USize := do if tooBig n then return 0 else viaAlloc d 1 n 0 (mallocPrim n)
private def calloc' (d n size : USize) : BaseIO USize := do
  if size != 0 && n > 0x7fffffffffffffff / size then return 0 else viaAlloc d 2 n size (callocPrim n size)
private def realloc' (d p n : USize) : BaseIO USize := do if tooBig n then return 0 else viaAlloc d 3 p n (crealloc p n)
private def free' (d p : USize) : BaseIO Unit := discard <| viaAlloc d 4 p 0 do cfree p; return 0
@[export PyMem_RawMalloc] def rawMalloc (n : USize) : BaseIO USize := malloc' 0 n
@[export PyMem_RawCalloc] def rawCalloc (n size : USize) : BaseIO USize := calloc' 0 n size
@[export PyMem_RawRealloc] def rawRealloc (p n : USize) : BaseIO USize := realloc' 0 p n
@[export PyMem_RawFree] def rawFree (p : USize) : BaseIO Unit := free' 0 p
@[export PyMem_Malloc] def memMalloc (n : USize) : BaseIO USize := malloc' 1 n
@[export PyMem_Calloc] def memCalloc (n size : USize) : BaseIO USize := calloc' 1 n size
@[export PyMem_Realloc] def memRealloc (p n : USize) : BaseIO USize := realloc' 1 p n
@[export PyMem_Free] def memFree (p : USize) : BaseIO Unit := free' 1 p
private def dup (d s : USize) : BaseIO USize := do
  let n := (← strlen s) + 1
  let p ← malloc' d n
  if p != 0 then memcpy p s n
  return p
@[export PyLean_PyMem_RawStrdup] def rawStrdup (s : USize) : BaseIO USize := dup 0 s
@[export PyLean_PyMem_Strdup] def memStrdup (s : USize) : BaseIO USize := dup 1 s
@[extern c inline "({ extern size_t wcslen(const int*); wcslen((int*)#1); })"] opaque wcslen (s : USize) : BaseIO USize
@[export PyLean_PyMem_RawWcsdup] def rawWcsdup (s : USize) : BaseIO USize := do
  let n := ((← wcslen s) + 1) * 4
  let p ← mallocPrim n
  if p != 0 then memcpy p s n
  return p
@[extern c inline "((size_t)(#1 ? \"malloc_debug\" : \"malloc\"))"] private opaque mallocName (debug : UInt8) : BaseIO USize
@[export PyLean_PyMem_GetCurrentAllocatorName] def allocatorName : BaseIO USize := do
  let f ← peek ((← allocTable) + 48)
  if f == 0 then return ← mallocName 0
  -- functions that a program installed have no name
  if f == (← symAddr "PyLean_dbg_mmalloc") then mallocName 1 else return 0

-- The functions in use, with the argument that they ignore. An object needs the prefix that `PyObject_Malloc` puts before it:
-- what replaces the allocator of objects must end in a call of the one it replaces.
@[export PyLean_ctx_malloc] def ctxMalloc (_c n : USize) : BaseIO USize := do if tooBig n then return 0 else mallocPrim n
@[export PyLean_ctx_calloc] def ctxCalloc (_c n size : USize) : BaseIO USize := do if size != 0 && n > 0x7fffffffffffffff / size then return 0 else callocPrim n size
@[export PyLean_ctx_realloc] def ctxRealloc (_c p n : USize) : BaseIO USize := do if tooBig n then return 0 else crealloc p n
@[export PyLean_ctx_free] def ctxFree (_c p : USize) : BaseIO Unit := cfree p
@[extern c inline "({ extern void* mmap(void*, size_t, int, int, int, long); size_t r_ = (size_t)mmap(0, #1, 3, \n%:ifdef __APPLE__\n0x1002\n%:else\n0x22\n%:endif\n, -1, 0); r_ == (size_t)-1 ? 0 : r_; })"] private opaque mapPrim (n : USize) : BaseIO USize
@[extern c inline "({ extern int munmap(void*, size_t); munmap((void*)#1, #2); lean_box(0); })"] private opaque unmapPrim (p n : USize) : BaseIO Unit
@[export PyLean_arena_alloc] def arenaAlloc (_c n : USize) : BaseIO USize := mapPrim n
@[export PyLean_arena_free] def arenaFree (_c p n : USize) : BaseIO Unit := do
  if n == stackMark then
    let i ← peek (p + 24)
    cfree p
    dropStack i
  else unmapPrim p n
@[extern c inline "({ static size_t a_[3]; (size_t)a_; })"] private opaque arenaPrim (u : UInt8) : BaseIO USize
-- by their addresses: this may be called before the start, when no name can be looked up
@[extern c inline "({ size_t* o_ = (size_t*)#1; o_[0] = 0; o_[1] = (size_t)PyLean_arena_alloc; o_[2] = (size_t)PyLean_arena_free; lean_box(0); })"]
private opaque ownArenas (out : USize) : BaseIO Unit
/-- What `PyObject_SetArenaAllocator` gave, empty before. Nothing is asked of it: objects do not live in arenas here (README). -/
@[noinline] private def arenaTable : BaseIO USize := arenaPrim 0
@[export PyObject_SetArenaAllocator] def setArenaAllocator (a : USize) : BaseIO Unit := do memcpy (← arenaTable) a 24
@[export PyObject_GetArenaAllocator] def getArenaAllocator (out : USize) : BaseIO Unit := do
  let t ← arenaTable
  if (← peek (t + 8)) != 0 then
    memcpy out t 24
    return
  ownArenas out

/-- Does the memory of an object look freed? -/
@[export PyLean_PyObject_IsFreed] def isFreed (p : USize) : BaseIO UInt32 := do
  let gone (v : USize) : Bool := v == 0 || [0xCDCDCDCDCDCDCDCD, 0xDDDDDDDDDDDDDDDD, 0xFDFDFDFDFDFDFDFD].contains v
  if gone p then return 1
  return if gone (← peek (p + 8)) then 1 else 0

-- ============================================================
-- Blocks of objects
-- ============================================================

/-- Head of the chain of tracked objects: a false object, whose `next` is the first of them. -/
@[extern c inline "({ static size_t h_[6]; (size_t)(h_ + 6); })"] private opaque headPrim (u : UInt8) : USize
@[noinline] def gcHead : USize := headPrim 0
/-- Next and previous objects in the chain; the previous one is 0 outside of it. -/
def nextAt (p : USize) : USize := p - 48
def prevAt (p : USize) : USize := p - 40
def tracked (p : USize) : BaseIO Bool := return (← peek (prevAt p)) != 0
def track (p : USize) : BaseIO Unit := do
  if !(← tracked p) then
    let n ← peek (nextAt gcHead)
    poke (nextAt p) n
    poke (prevAt p) gcHead
    if n != 0 then poke (prevAt n) p
    poke (nextAt gcHead) p
def untrack (p : USize) : BaseIO Unit := do
  let prev ← peek (prevAt p)
  if prev != 0 then
    let n ← peek (nextAt p)
    poke (nextAt prev) n
    if n != 0 then poke (prevAt n) prev
    poke (nextAt p) 0
    poke (prevAt p) 0

private def ownMalloc (n : USize) : BaseIO USize := do if tooBig n then return 0 else blockAlloc (max n 1)
private def ownCalloc (n size : USize) : BaseIO USize := do
  if size != 0 && n > 0x7fffffffffffffff / size then return 0 else blockAlloc (max (n * size) 1)
/-- C code gives this block another size, and perhaps another place: the value that it stood for goes, and is read again from what C puts there. -/
def beforeMove (p : USize) : BaseIO Unit := do if (← peek (wordAt p)) != 0 then unbindC p
private def ownRealloc (p n : USize) : BaseIO USize := do
  if p == 0 then return ← ownMalloc n
  if tooBig n then return 0
  beforeMove p
  let q ← crealloc (p - prefixSize) ((if n < 16 then 16 else n) + prefixSize)
  return if q == 0 then 0 else q + prefixSize
private def ownFree (p : USize) : BaseIO Unit := do
  if p != 0 then
    if ← isGuest p then
      -- as in CPython, where such a block goes to `free`
      if let some g ← guestAt p then if !g.fixed then
        guests.modify (·.erase p)
        dropWord g.word
        cfree p
      return
    untrack p
    blockFree p
@[export PyObject_Malloc] def objMalloc (n : USize) : BaseIO USize := viaAlloc 2 1 n 0 (ownMalloc n)
@[export PyObject_Calloc] def objCalloc (n size : USize) : BaseIO USize := viaAlloc 2 2 n size (ownCalloc n size)
@[export PyObject_Realloc] def objRealloc (p n : USize) : BaseIO USize := viaAlloc 2 3 p n (ownRealloc p n)
@[export PyObject_Free] def objFree (p : USize) : BaseIO Unit := discard <| viaAlloc 2 4 p 0 do ownFree p; return 0
@[export PyObject_GC_Del] def gcDel (p : USize) : BaseIO Unit := objFree p
def leanGcAlloc (n : USize) : BaseIO USize := do
  Gc.tick 0
  objMalloc n
-- `PyType_GenericAlloc`: C code finds its fields empty, also when the functions of `PYTHONMALLOC=debug` or of a program give the memory
@[export PyLean_alloc] def zeroAlloc (n : USize) : BaseIO USize := objCalloc 1 n
@[export PyLean_gc_alloc] def zeroGcAlloc (n : USize) : BaseIO USize := do
  Gc.tick 0
  objCalloc 1 n

-- Instances of a heap type own a reference to it.
def initObj (p ty : USize) : BaseIO Unit := do
  poke (p + 8) ty
  if (← flagsOf ty) &&& fHeap != 0 then incRef ty
  poke p 1
def noMemory : BaseIO USize := leaf 0 outOfMemory
@[extern c inline "({ extern int dladdr(const void*, void*); size_t i_[4]; dladdr((void*)#1, i_) ? i_[1] : (size_t)0; })"]
private opaque libraryPrim (p : USize) : BaseIO USize
/-- The library that has this address in its image: where it begins, or 0. -/
@[noinline] def libraryAt (p : USize) : BaseIO USize := libraryPrim p
/-- Did `malloc` give this very address? macOS says so. With glibc the word before a block has its size, where `PyObject_Malloc` leaves 0 and a block in use has 0 or an object of Lean
(`extraAt`). At the start of a page that word may be in no memory, and then the block is not ours. With another allocator the answer may be a false no. -/
@[extern c inline "({ uint8_t r_;\n%:ifdef __APPLE__\nextern size_t malloc_size(const void*); r_ = malloc_size((void*)#1) != 0;\n%:else\nextern int mincore(void*, size_t, unsigned char*); unsigned char v_; \
if (#1 % 4096 == 0 && mincore((void*)(#1 - 4096), 1, &v_) != 0) r_ = 1; else { size_t h_ = *(size_t*)(#1 - 8); r_ = h_ != 0 && !mi_is_in_heap_region((void*)h_); }\n%:endif\nr_; })"]
private opaque barePrim (p : USize) : BaseIO Bool
@[noinline] def bare (p : USize) : BaseIO Bool := barePrim p
/-- C code makes an object where it wants. One of a built-in type needs the words before it, as `PyObject_Malloc` leaves them; elsewhere it becomes a `Guest`. -/
@[noinline] def settled (p ty : USize) : BaseIO Unit := do
  if (← libraryAt p) != 0 then newGuest p ty true
  else if ← bare p then
    newGuest p ty false
    poke p immortal
def ownInit (p ty : USize) : BaseIO USize := do
  if p == 0 then return ← noMemory
  initObj p ty
  return p
def ownInitVar (p ty n : USize) : BaseIO USize := do
  if p == 0 then return ← noMemory
  poke (p + Off.var.ob_size) n
  initObj p ty
  return p
@[export PyObject_Init] def objInit (p ty : USize) : BaseIO USize := do
  let r ← ownInit p ty
  if r != 0 then if (← flagsOf ty) &&& fMirror != 0 then settled p ty
  return r
@[export PyObject_InitVar] def objInitVar (p ty n : USize) : BaseIO USize := do
  let r ← ownInitVar p ty n
  if r != 0 then if (← flagsOf ty) &&& fMirror != 0 then settled p ty
  return r

/-- From `p` to `stop`, the next object whose type is one of `n` at `types` and whose count is that of `PyObject_HEAD_INIT`, or 0. -/
@[extern c inline "({ size_t *p_ = (size_t*)#1, *e_ = (size_t*)#2, *t_ = (size_t*)#3, r_ = 0; for (; p_ + 1 < e_; p_++) if (p_[0] == 1 || p_[0] == 0xFFFFFFFF) { size_t i_ = 0; while (i_ < #4 && t_[i_] != p_[1]) i_++; \
if (i_ < #4) { r_ = (size_t)p_; break; } } r_; })"]
private opaque nextHead (p stop types n : USize) : BaseIO USize
/-- Where the data that may be written stands in the library that begins at `base`, as its file fills it: the segments of an ELF file or of a Mach-O one, each from its start to its end. -/
def writtenData (base : USize) : BaseIO (Array (USize × USize)) := do
  let mut out := #[]
  let magic ← peek32 base
  if magic == 0x464C457F then
    let heads := base + (← peek (base + 32))
    let each := ((← peek32 (base + 52)) >>> 16).toUSize
    let num := ((← peek32 (base + 56)) &&& 0xFFFF).toNat
    let mut low := 0
    let mut first := true
    for i in [0:num] do
      let h := heads + each * i.toUSize
      if (← peek32 h) == 1 then
        let v ← peek (h + 16)
        if first then low := v &&& ~~~0xFFF
        first := false
        if (← peek32 (h + 4)) &&& 2 != 0 then
          let start := base - low + v
          out := out.push (start, start + (← peek (h + 32)))
  else if magic == 0xFEEDFACF then
    -- `LC_SEGMENT_64`: vmaddr at 24, filesize at 48, initprot at 60. The segment that begins the file has the head: `base` is its place in memory.
    let num := (← peek32 (base + 16)).toNat
    let mut h := base + 32
    let mut low := 0
    for _ in [0:num] do
      if (← peek32 h) == 0x19 then
        let v ← peek (h + 24)
        let size ← peek (h + 48)
        if (← peek (h + 40)) == 0 && size != 0 then low := v
        if (← peek32 (h + 60)) &&& 2 != 0 then out := out.push (v, v + size)
      h := h + (← peek32 (h + 4)).toUSize
    out := out.map fun (a, b) => (base - low + a, base - low + b)
  return out
/-- The static objects of built-in types that a library was compiled with (`PyObject_HEAD_INIT(&PyFloat_Type)`): they are where its data that may be written has a count and
the address of such a type. `at_` is in the library. Those of the types whose value cannot be read from their fields alone are let be when the words before them are zeros. -/
def findStatics (at_ : USize) : BaseIO Unit := do
  let base ← libraryAt at_
  if base == 0 then return
  let data ← writtenData base
  if data.isEmpty then return
  let mut types : Array USize := #[]
  for n in typeSymbols do
    let t ← symAddr n
    if t != 0 then if (← flagsOf t) &&& fMirror != 0 then types := types.push t
  let list ← calloc (types.usize * 8 + 8)
  for h : i in [0:types.size] do poke (list + 8 * i.toUSize) types[i]
  let plain := #[← symAddr "PyFloat_Type", ← symAddr "PyLong_Type", ← symAddr "PyComplex_Type", ← symAddr "PyBytes_Type", ← symAddr "PyUnicode_Type", ← symAddr "PyTuple_Type"]
  for (start, stop) in data do
    let mut p ← nextHead ((start + 7) &&& ~~~7) stop list types.usize
    while p != 0 do
      let ty ← peek (p + 8)
      let mut mark := plain.contains ty
      if !mark then for k in [1:7] do if (← peek (p - 8 * k.toUSize)) != 0 then mark := true
      if mark then newGuest p ty true
      p ← nextHead (p + 16) stop list types.usize
  cfree list

/-- `_PyObject_VAR_SIZE` -/
def varSizeOf (ty n : USize) : BaseIO USize := do
  let n := if n.toNat ≥ 2 ^ 63 then 0 - n else n
  return ((← peek (ty + Off.ty.tp_basicsize)) + n * (← peek (ty + Off.ty.tp_itemsize)) + 7) &&& (0 - 8)
@[export PyLean_ctx_omalloc] def ctxObjMalloc (_c n : USize) : BaseIO USize := ownMalloc n
@[export PyLean_ctx_ocalloc] def ctxObjCalloc (_c n size : USize) : BaseIO USize := ownCalloc n size
@[export PyLean_ctx_orealloc] def ctxObjRealloc (_c p n : USize) : BaseIO USize := ownRealloc p n
@[export PyLean_ctx_ofree] def ctxObjFree (_c p : USize) : BaseIO Unit := ownFree p
/-- Domains: 0 raw, 1 memory, 2 objects. -/
@[extern c inline "({ static const size_t f_[2][4] = {{(size_t)PyLean_ctx_malloc, (size_t)PyLean_ctx_calloc, (size_t)PyLean_ctx_realloc, (size_t)PyLean_ctx_free}, \
  {(size_t)PyLean_ctx_omalloc, (size_t)PyLean_ctx_ocalloc, (size_t)PyLean_ctx_orealloc, (size_t)PyLean_ctx_ofree}}; f_[#1][#2 & 3]; })"]
private opaque ctxPrim (objects : UInt8) (i : USize) : BaseIO USize
/-- Our functions (0 malloc, 1 calloc, 2 realloc, 3 free) in the form of `PyMemAllocatorEx`. -/
@[noinline] private def ctxFunction (objects : UInt8) (i : USize) : BaseIO USize := ctxPrim objects i
/-- Is there an allocator of C that Lean must ask (`otherAlloc`)? -/
def allocatorsChanged : BaseIO Unit := do
  let own ← symAddr "PyLean_trace_malloc"
  let other (d : USize) : BaseIO Bool := do let f ← peek ((← allocTable) + 40 * d + 8); return f != 0 && f != own
  let others ← other 1 <||> other 2
  otherAlloc.set others
  if others then attention.set true
@[export PyMem_GetAllocator] def getAllocator (domain : UInt32) (out : USize) : BaseIO Unit := do
  if domain > 2 then zero out 40
  else
    let t := (← allocTable) + 40 * domain.toUSize
    if (← peek (t + 8)) != 0 then memcpy out t 40 else
      let k := if domain == 2 then 1 else 0
      poke out 0
      poke (out + 8) (← ctxFunction k 0)
      poke (out + 16) (← ctxFunction k 1)
      poke (out + 24) (← ctxFunction k 2)
      poke (out + 32) (← ctxFunction k 3)
@[export PyMem_SetAllocator] def setAllocator (domain : UInt32) (a : USize) : BaseIO Unit := do
  if domain ≤ 2 then
    let t := (← allocTable) + 40 * domain.toUSize
    memcpy t a 40
    -- back to ours: nothing between a call and its function
    if (← peek (a + 8)) == (← ctxFunction (if domain == 2 then 1 else 0) 0) then zero t 40
    if ← unstarted then discard <| later 12 0 else allocatorsChanged
@[export PyLean_PyObject_New] def objNew (ty : USize) : BaseIO USize := do ownInit (← objMalloc (← peek (ty + Off.ty.tp_basicsize))) ty
@[export PyLean_PyObject_NewVar] def objNewVar (ty n : USize) : BaseIO USize := do ownInitVar (← objMalloc (← varSizeOf ty n)) ty n
@[export PyLean_PyObject_GC_New] def gcNew (ty : USize) : BaseIO USize := do ownInit (← leanGcAlloc (← peek (ty + Off.ty.tp_basicsize))) ty
@[export PyLean_PyObject_GC_NewVar] def gcNewVar (ty n : USize) : BaseIO USize := do
  if n.toNat ≥ 2 ^ 63 then return ← leaf 0 do raise "SystemError" "bad argument to internal function"
  ownInitVar (← leanGcAlloc (← varSizeOf ty n)) ty n
@[export PyUnstable_Object_GC_NewWithExtraData] def gcNewExtra (ty extra : USize) : BaseIO USize := do
  ownInit (← leanGcAlloc ((← varSizeOf ty 0) + extra)) ty
@[export PyLean_PyObject_GC_Resize] def gcResize (p n : USize) : BaseIO USize := do
  let q ← objRealloc p (← varSizeOf (← tyOf p) n)
  if q == 0 then return ← noMemory
  poke (q + Off.var.ob_size) n
  return q

-- ============================================================
-- Tracking
-- ============================================================

/-- Objects with a header of the collector: `PyObject_IS_GC`. -/
def isGc (p : USize) : BaseIO Bool := do
  let ty ← tyOf p
  if (← flagsOf ty) &&& 0x4000 == 0 then return false
  let f ← peek (ty + Off.ty.tp_is_gc)
  if f == 0 then return true else return (← callRaw f p).toUInt32 != 0
/-- Has it a prefix of its own that the collector may use? Mirrors are looked at through their value, types are not collected. -/
def isNode (p : USize) : BaseIO Bool := do
  let fl ← flagsOf (← tyOf p)
  return fl &&& (fMirror ||| fType) == 0 && fl &&& 0x4000 != 0

@[export PyObject_GC_Track] def gcTrack (p : USize) : BaseIO Unit := do if ← isNode p then track p
@[export PyObject_GC_UnTrack] def gcUntrack (p : USize) : BaseIO Unit := do if ← isNode p then untrack p
@[export PyObject_GC_IsTracked] def gcIsTracked (p : USize) : BaseIO UInt32 := do
  if !(← isGc p) then return 0
  if ← isNode p then return if ← tracked p then 1 else 0
  match ← (do truthy (← call (← getattr (← importModule "gc") "is_tracked") #[← fromC p]) : M Bool).toBaseIO with
  | .ok true => return 1
  | _ => return 0
initialize nativeTracked.set fun v => do
  let p ← nativeOf v
  if p == 0 then return none
  if ← isNode p then return some (← tracked p)
  return if ← isGc p then none else some false
/-- Bit of the work word of an object whose finalizer has run. -/
def doneBit : USize := (1 : USize) <<< 63
@[export PyObject_GC_IsFinalized] def gcIsFinalized (p : USize) : BaseIO UInt32 := do
  if ← isNode p then return if (← peek (workAt p)) &&& doneBit != 0 then 1 else 0
  return 0
@[export PyObject_IS_GC] def objIsGc (p : USize) : BaseIO UInt32 := return if ← isGc p then 1 else 0

@[export PyGC_Collect] def gcCollect : BaseIO USize := do
  if !(← gcEnabled.get) then return 0
  -- an exception that is set stays set
  let old ← getErr
  discard <| syncIn.toBaseIO
  let n ← collect 2
  syncOut
  if let some e := old then setErr e
  return n.toUSize
@[export PyGC_Enable] def gcEnable : BaseIO UInt32 := do
  let was ← gcEnabled.get
  gcSwitch true
  return if was then 1 else 0
@[export PyGC_Disable] def gcDisable : BaseIO UInt32 := do
  let was ← gcEnabled.get
  gcSwitch false
  return if was then 1 else 0
@[export PyGC_IsEnabled] def gcIsEnabled : BaseIO UInt32 := return if ← gcEnabled.get then 1 else 0
@[export PyUnstable_GC_VisitObjects] def gcVisitObjects (f arg : USize) : BaseIO Unit := do
  let was ← gcEnabled.get
  gcSwitch false
  let mut p ← peek (nextAt gcHead)
  while p != 0 do
    incRef p
    let r ← callRaw f p arg
    let n ← peek (nextAt p)
    decRef p
    if r.toUInt32 == 0 then
      gcSwitch was
      return
    p := n
  -- the blocks that C holds, whose objects may be in nothing of Lean
  let mut held := #[]
  for (_, q) in ← tableAll do
    if !(← asleep q) then if (← flagsOf (← tyOf q)) &&& ((1 : USize) <<< 14) != 0 then
      incRef q
      held := held.push q
  let mut go := true
  for q in held do
    if go then go := (← callRaw f q arg).toUInt32 != 0
  let done := Std.HashSet.ofArray held
  for q in held do decRef q
  if !go then
    gcSwitch was
    return
  -- those of Lean, which the collector knows without a chain
  let vs ← match ← (do toArr (← call (← getattr (← importModule "gc") "get_objects") #[]) : M (Array Value)).toBaseIO with
    | .ok vs => pure vs
    | .error _ => pure #[]
  for v in vs do
    if !(v matches .obj _ _ (.owned ..)) then
      let q ← toC v
      let r ← if done.contains q then pure 1 else callRaw f q arg
      decRef q
      if r.toUInt32 == 0 then break
  gcSwitch was

/-- `PyObject_CallFinalizer`: once for each object that the collector knows. -/
@[export PyObject_CallFinalizer] def callFinalizer (p : USize) : BaseIO Unit := do
  let f ← peek ((← tyOf p) + Off.ty.tp_finalize)
  if f == 0 then return
  let node ← isNode p
  if node then if (← peek (workAt p)) &&& doneBit != 0 then return
  discard <| callRaw f p
  if node then poke (workAt p) ((← peek (workAt p)) ||| doneBit)
/-- 0, or -1 when the object came back. -/
@[export PyObject_CallFinalizerFromDealloc] def callFinalizerDealloc (p : USize) : BaseIO UInt32 := do
  poke p 1
  callFinalizer p
  -- the references of Lean values that were met in the finalizer: those already released wait for a safe point
  let n := (← peek p) - (← dropDead (· == p))
  poke p n
  if n == 1 then
    poke p 0
    return 0
  poke p (n - 1)
  return 0xFFFFFFFF

underscored memNames "_PyTraceMalloc_GetTraceback _PyObject_IsFreed _PyMem_RawStrdup _PyMem_Strdup _PyMem_RawWcsdup _PyMem_GetCurrentAllocatorName _PyObject_New _PyObject_NewVar _PyObject_GC_New _PyObject_GC_NewVar _PyObject_GC_Resize"

end LeanPython.VM.Capi
