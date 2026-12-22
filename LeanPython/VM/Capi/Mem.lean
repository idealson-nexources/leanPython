/- C API: memory, creation of objects, tracking by the collector (`pymem.h`, `objimpl.h`). -/
import LeanPython.VM.Capi.Errors
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32)

-- ============================================================
-- `PyMem_*`: C alone, which may be called without the lock
-- ============================================================

@[extern c inline "({ extern void* malloc(size_t); (size_t)malloc(#1 ? #1 : 1); })"] private opaque mallocPrim (n : USize) : BaseIO USize
@[extern c inline "({ extern void* calloc(size_t, size_t); (size_t)((#1 && #2) ? calloc(#1, #2) : calloc(1, 1)); })"] private opaque callocPrim (n size : USize) : BaseIO USize
@[extern c inline "({ extern void* realloc(void*, size_t); (size_t)realloc((void*)#1, #2 ? #2 : 1); })"] opaque crealloc (p n : USize) : BaseIO USize
private def tooBig (n : USize) : Bool := n > 0x7fffffffffffffff

@[export PyMem_RawMalloc] def rawMalloc (n : USize) : BaseIO USize := do if tooBig n then return 0 else mallocPrim n
@[export PyMem_RawCalloc] def rawCalloc (n size : USize) : BaseIO USize := do if size != 0 && n > 0x7fffffffffffffff / size then return 0 else callocPrim n size
@[export PyMem_RawRealloc] def rawRealloc (p n : USize) : BaseIO USize := do if tooBig n then return 0 else crealloc p n
@[export PyMem_RawFree] def rawFree (p : USize) : BaseIO Unit := cfree p
@[export PyMem_Malloc] def memMalloc (n : USize) : BaseIO USize := rawMalloc n
@[export PyMem_Calloc] def memCalloc (n size : USize) : BaseIO USize := rawCalloc n size
@[export PyMem_Realloc] def memRealloc (p n : USize) : BaseIO USize := rawRealloc p n
@[export PyMem_Free] def memFree (p : USize) : BaseIO Unit := cfree p
@[export PyLean_PyMem_RawStrdup] def rawStrdup (s : USize) : BaseIO USize := do
  let n := (← strlen s) + 1
  let p ← mallocPrim n
  if p != 0 then memcpy p s n
  return p
@[export PyLean_PyMem_Strdup] def memStrdup (s : USize) : BaseIO USize := rawStrdup s
@[extern c inline "({ extern size_t wcslen(const int*); wcslen((int*)#1); })"] opaque wcslen (s : USize) : BaseIO USize
@[export PyLean_PyMem_RawWcsdup] def rawWcsdup (s : USize) : BaseIO USize := do
  let n := ((← wcslen s) + 1) * 4
  let p ← mallocPrim n
  if p != 0 then memcpy p s n
  return p
@[extern c inline "((size_t)\"malloc\")"] private opaque mallocName (u : UInt8) : BaseIO USize
@[export PyLean_PyMem_GetCurrentAllocatorName] def allocatorName : BaseIO USize := mallocName 0

-- The functions in use, with the argument that they ignore. They cannot be replaced: there is no `PyMem_SetAllocator`.
@[export PyLean_ctx_malloc] def ctxMalloc (_c n : USize) : BaseIO USize := rawMalloc n
@[export PyLean_ctx_calloc] def ctxCalloc (_c n size : USize) : BaseIO USize := rawCalloc n size
@[export PyLean_ctx_realloc] def ctxRealloc (_c p n : USize) : BaseIO USize := rawRealloc p n
@[export PyLean_ctx_free] def ctxFree (_c p : USize) : BaseIO Unit := cfree p
@[extern c inline "({ extern void* mmap(void*, size_t, int, int, int, long); size_t r_ = (size_t)mmap(0, #1, 3, 0x22, -1, 0); r_ == (size_t)-1 ? 0 : r_; })"] private opaque mapPrim (n : USize) : BaseIO USize
@[extern c inline "({ extern int munmap(void*, size_t); munmap((void*)#1, #2); lean_box(0); })"] private opaque unmapPrim (p n : USize) : BaseIO Unit
@[export PyLean_arena_alloc] def arenaAlloc (_c n : USize) : BaseIO USize := mapPrim n
@[export PyLean_arena_free] def arenaFree (_c p n : USize) : BaseIO Unit := unmapPrim p n
@[export PyObject_GetArenaAllocator] def getArenaAllocator (out : USize) : BaseIO Unit := do
  poke out 0
  poke (out + 8) (← symAddr "PyLean_arena_alloc")
  poke (out + 16) (← symAddr "PyLean_arena_free")

-- `tracemalloc.h`: nothing is traced
@[export PyTraceMalloc_Track] def traceTrack (_domain : UInt32) (_p _n : USize) : BaseIO UInt32 := return (0 - 2)
@[export PyTraceMalloc_Untrack] def traceUntrack (_domain : UInt32) (_p : USize) : BaseIO UInt32 := return (0 - 2)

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

@[export PyObject_Malloc] def objMalloc (n : USize) : BaseIO USize := do if tooBig n then return 0 else blockAlloc (max n 1)
@[export PyObject_Calloc] def objCalloc (n size : USize) : BaseIO USize := do
  if size != 0 && n > 0x7fffffffffffffff / size then return 0 else blockAlloc (max (n * size) 1)
@[export PyObject_Realloc] def objRealloc (p n : USize) : BaseIO USize := do
  if p == 0 then return ← objMalloc n
  if tooBig n then return 0
  let q ← crealloc (p - prefixSize) (n + prefixSize)
  return if q == 0 then 0 else q + prefixSize
@[export PyObject_Free] def objFree (p : USize) : BaseIO Unit := do
  if p != 0 then
    untrack p
    blockFree p
@[export PyObject_GC_Del] def gcDel (p : USize) : BaseIO Unit := objFree p
@[export PyLean_alloc] def leanAlloc (n : USize) : BaseIO USize := objMalloc n
@[export PyLean_gc_alloc] def leanGcAlloc (n : USize) : BaseIO USize := do
  Gc.tick 0
  objMalloc n

/-- Borrowed references that nothing keeps: the last ones given stay valid. -/
initialize pool : Cell (Array USize) ← mkCell #[]
initialize poolAt : Cell Nat ← mkCell 0
def borrow (v : Value) : BaseIO USize := do
  let p ← toC v
  if (← pool.get).size < 256 then pool.modify (·.push p)
  else
    let i ← poolAt.modifyGet fun i => (i, (i + 1) % 256)
    let old := (← pool.get)[i]!
    pool.modify (·.set! i p)
    decRef old
  return p

-- Instances of a heap type own a reference to it.
def initObj (p ty : USize) : BaseIO Unit := do
  poke (p + 8) ty
  if (← flagsOf ty) &&& fHeap != 0 then incRef ty
  poke p 1
def noMemory : BaseIO USize := leaf 0 do throw (← mkExc (excT "MemoryError") #[])
@[export PyObject_Init] def objInit (p ty : USize) : BaseIO USize := do
  if p == 0 then return ← noMemory
  initObj p ty
  return p
@[export PyObject_InitVar] def objInitVar (p ty n : USize) : BaseIO USize := do
  if p == 0 then return ← noMemory
  poke (p + Off.var.ob_size) n
  initObj p ty
  return p
/-- `_PyObject_VAR_SIZE` -/
def varSizeOf (ty n : USize) : BaseIO USize := do
  let n := if n.toNat ≥ 2 ^ 63 then 0 - n else n
  return ((← peek (ty + Off.ty.tp_basicsize)) + n * (← peek (ty + Off.ty.tp_itemsize)) + 7) &&& (0 - 8)
@[export PyLean_ctx_omalloc] def ctxObjMalloc (_c n : USize) : BaseIO USize := objMalloc n
@[export PyLean_ctx_ocalloc] def ctxObjCalloc (_c n size : USize) : BaseIO USize := objCalloc n size
@[export PyLean_ctx_orealloc] def ctxObjRealloc (_c p n : USize) : BaseIO USize := objRealloc p n
@[export PyLean_ctx_ofree] def ctxObjFree (_c p : USize) : BaseIO Unit := objFree p
/-- Domains: 0 raw, 1 memory, 2 objects. -/
@[export PyMem_GetAllocator] def getAllocator (domain : UInt32) (out : USize) : BaseIO Unit := do
  let k := if domain == 2 then "o" else ""
  poke out 0
  for (n, i) in [("malloc", 1), ("calloc", 2), ("realloc", 3), ("free", 4)] do poke (out + 8 * i) (← symAddr s!"PyLean_ctx_{k}{n}")
@[export PyLean_PyObject_New] def objNew (ty : USize) : BaseIO USize := do objInit (← objMalloc (← peek (ty + Off.ty.tp_basicsize))) ty
@[export PyLean_PyObject_NewVar] def objNewVar (ty n : USize) : BaseIO USize := do objInitVar (← objMalloc (← varSizeOf ty n)) ty n
@[export PyLean_PyObject_GC_New] def gcNew (ty : USize) : BaseIO USize := do objInit (← leanGcAlloc (← peek (ty + Off.ty.tp_basicsize))) ty
@[export PyLean_PyObject_GC_NewVar] def gcNewVar (ty n : USize) : BaseIO USize := do
  if n.toNat ≥ 2 ^ 63 then return ← leaf 0 do raise "SystemError" "bad argument to internal function"
  objInitVar (← leanGcAlloc (← varSizeOf ty n)) ty n
@[export PyUnstable_Object_GC_NewWithExtraData] def gcNewExtra (ty extra : USize) : BaseIO USize := do
  objInit (← leanGcAlloc ((← varSizeOf ty 0) + extra)) ty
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
  let n ← collect
  syncOut
  if let some e := old then setErr e
  return n.toUSize
@[export PyGC_Enable] def gcEnable : BaseIO UInt32 := do
  let was ← gcEnabled.get
  gcEnabled.set true
  return if was then 1 else 0
@[export PyGC_Disable] def gcDisable : BaseIO UInt32 := do
  let was ← gcEnabled.get
  gcEnabled.set false
  return if was then 1 else 0
@[export PyGC_IsEnabled] def gcIsEnabled : BaseIO UInt32 := return if ← gcEnabled.get then 1 else 0
/-- Only the objects made by C are visited. -/
@[export PyUnstable_GC_VisitObjects] def gcVisitObjects (f arg : USize) : BaseIO Unit := do
  let was ← gcEnabled.get
  gcEnabled.set false
  let mut p ← peek (nextAt gcHead)
  while p != 0 do
    incRef p
    let r ← callRaw f p arg
    let n ← peek (nextAt p)
    decRef p
    p := if r.toUInt32 == 0 then 0 else n
  gcEnabled.set was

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
  let mine ← deadRefs.modifyGet fun a => a.partition (· == p)
  let n := (← peek p) - mine.size.toUSize
  poke p n
  if n == 1 then
    poke p 0
    return 0
  poke p (n - 1)
  return 0xFFFFFFFF

underscored memNames "_PyMem_RawStrdup _PyMem_Strdup _PyMem_RawWcsdup _PyMem_GetCurrentAllocatorName _PyObject_New _PyObject_NewVar _PyObject_GC_New _PyObject_GC_NewVar _PyObject_GC_Resize"

end LeanPython.VM.Capi
