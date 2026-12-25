/- What C code asked to be told of functions, code objects and dicts (`Capi/Observe.lean`). All of it is empty while nobody asks: programs that load no such
extension must not pay for it. -/
import LeanPython.VM.Obj
set_option autoImplicit false

namespace LeanPython.VM

/-- `PyFunction_AddWatcher`: called with each function that is made (0) and, before the change, with its new code (2), defaults (3) or keyword defaults
(4; `unbound`: none), the numbers of `PyFunction_WatchEvent`. -/
initialize funcWatch : Cell (Option (Nat → Value → Value → BaseIO Unit)) ← mkCell none
/-- `PyCode_AddWatcher`: called with each code object that is made. -/
initialize codeWatch : Cell (Option (Value → BaseIO Unit)) ← mkCell none
/-- `PyDict_AddWatcher`: called with a dict that is about to be cleared (`unbound`) or, while it has nothing, to get all that another dict has. The other changes
are seen by those who write the cell. -/
initialize dictWatch : Cell (Option (U → Value → BaseIO Unit)) ← mkCell none
initialize perInterp funcWatch none
initialize perInterp codeWatch none
initialize perInterp dictWatch none

@[noinline] def tellFunc (event : Nat) (f v : Value) : BaseIO Unit := do if let some g ← funcWatch.get then g event f v
@[noinline] def tellDict (r : U) (from_ : Value) : BaseIO Unit := do if let some g ← dictWatch.get then g r from_

/- The mark 128 on the cell of a dict (`m_other`, see `cellSet` in `Value.lean`): C code watches it. Who else has this bit:
- Lean (`LEAN_LINEAR_MARK_MASK` in lean.h) in arrays, arrays of bytes and texts, never in cells, whose `m_other` it sets to 0 when it makes them;
- `Mon.watched`, on the cell of the attributes of a code object. No program reaches these as a dict, so that C cannot watch them; the functions below are called
  for them and find nothing;
- the collector has 8, 16 and 64 there (`anchorBit`, `writtenBit`, `oldBit`), and its two marks of a search lie below, in the size; `Capi/Core.lean` has 1, 2
  and 4, and `markCell` changes only those that it is given; `tracemalloc` has 32. The heads that `Gc.take` compares are of constructors. -/
/-- Before the content of such a cell is taken out, to be changed. -/
initialize watchTake : Cell (USize → BaseIO Unit) ← mkCell fun _ => pure ()
/-- Before another content is written, whose address is given: what is written, that one or another. The word is a reference; who gives back another one
has seen to the first. -/
initialize watchSet : Cell (USize → USize → BaseIO USize) ← mkCell fun _ new => pure new
@[export lp_watch_take] private def watchTakeC (r : USize) : BaseIO Unit := do (← watchTake.get) r
@[export lp_watch_set] private def watchSetC (r new : USize) : BaseIO USize := do (← watchSet.get) r new

end LeanPython.VM
