/- C API: `tracemalloc.h`, and the memory of C code while `tracemalloc` is on.
Allocators are put in front of those in use, as `PyMem_SetAllocator` does; what `PyMem_RawMalloc` gives to a thread without the lock is not counted. -/
import LeanPython.VM.Capi.Mem
import LeanPython.VM.Capi.State
import LeanPython.VM.Lib.Tracemalloc
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek)

/-- With the lock. -/
@[inline] private def locked {α : Type} (act : Unit → BaseIO α) : BaseIO α := do
  let had ← gilStateCheck
  let s ← if had != 0 then pure 0 else gilStateEnsure
  let r ← act ()
  if had == 0 then gilStateRelease s
  return r

@[export PyTraceMalloc_Track] def traceTrack (domain : UInt32) (p n : USize) : BaseIO UInt32 := do
  if !(← memOn.get) then return 0 - 2
  locked fun _ => Tracemalloc.track domain p n.toNat
  return 0
@[export PyTraceMalloc_Untrack] def traceUntrack (domain : UInt32) (p : USize) : BaseIO UInt32 := do
  if !(← memOn.get) then return 0 - 2
  locked fun _ => Tracemalloc.untrack domain p
  return 0
@[export PyLean_PyTraceMalloc_GetTraceback] def traceGet (domain : UInt32) (p : USize) : BaseIO USize := obj do Tracemalloc.blockTrace domain p

/-- The allocators that were in use, as `PyMemAllocatorEx`, one after the other. -/
@[extern c inline "({ static size_t t_[15]; (size_t)t_; })"] private opaque beforePrim (u : UInt8) : USize
@[noinline] private def before : USize := beforePrim 0
/-- Call the function `i` of the allocator that was there; `d` is its domain. -/
@[inline] private def inner (d i a b : USize) : BaseIO USize := do
  let t := before + 40 * d
  callRaw (← peek (t + 8 * i)) (← peek t) a b
private def noted (p : USize) (n : Nat) : BaseIO USize := do
  if p != 0 then if ← memOn.get then if (← gilStateCheck) != 0 then Tracemalloc.track 0 p n
  return p
private def gone (p : USize) : BaseIO Unit := do
  if p != 0 then if ← memOn.get then if (← gilStateCheck) != 0 then Tracemalloc.untrack 0 p
@[export PyLean_trace_malloc] def traceMalloc (d n : USize) : BaseIO USize := do noted (← inner d 1 n 0) n.toNat
@[export PyLean_trace_calloc] def traceCalloc (d n size : USize) : BaseIO USize := do noted (← inner d 2 n size) (n * size).toNat
@[export PyLean_trace_realloc] def traceRealloc (d p n : USize) : BaseIO USize := do
  let q ← inner d 3 p n
  if q != 0 then gone p
  noted q n.toNat
@[export PyLean_trace_free] def traceFree (d p : USize) : BaseIO Unit := do
  gone p
  discard <| inner d 4 p 0

initialize startHooks.modify (·.push do
  let own ← symAddr "PyLean_trace_malloc"
  let turn (on : Bool) : BaseIO Unit := do
    for d in [0, 1, 2] do
      let t := before + 40 * d.toUSize
      if on then
        getAllocator d t
        let mine ← calloc 40
        poke mine d.toUSize
        for (n, i) in [("malloc", 1), ("calloc", 2), ("realloc", 3), ("free", 4)] do poke (mine + 8 * i) (← symAddr s!"PyLean_trace_{n}")
        setAllocator d mine
        cfree mine
      -- one that was put in front of ours since then goes on calling it
      else if (← peek ((← allocTable) + 40 * d.toUSize + 8)) == own then setAllocator d t
  Tracemalloc.whenC.set turn
  if ← memOn.get then turn true)

-- The values of Lean are not in what an allocator of C code gives, but it is asked where CPython always needs new memory: for an instance of a class
-- written in Python, and to compile. If it refuses, `MemoryError` is raised.
initialize allocHook.set fun attrs => do
  -- the object, then its attributes, from the domain of `PyMem_Malloc`
  let mut held := #[]
  let mut refused := false
  for d in if attrs then #[2, 1] else #[2] do
    let t := (← allocTable) + 40 * d
    let f ← peek (t + 8)
    if f == 0 || refused then continue
    let ctx ← peek t
    let p ← callRaw f ctx 64 0
    if p == 0 then refused := true else held := held.push (← peek (t + 32), ctx, p)
  for (free, ctx, p) in held do discard <| callRaw free ctx p 0
  if refused then outOfMemory

end LeanPython.VM.Capi
