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
are seen by those who write the cell (`watchSet`, `Value.lean`). -/
initialize dictWatch : Cell (Option (U → Value → BaseIO Unit)) ← mkCell none
initialize perInterp funcWatch none
initialize perInterp codeWatch none
initialize perInterp dictWatch none

@[noinline] def tellCode (c : Value) : BaseIO Unit := do if let some g ← codeWatch.get then g c
@[noinline] def tellFunc (event : Nat) (f v : Value) : BaseIO Unit := do if let some g ← funcWatch.get then g event f v
@[noinline] def tellDict (r : U) (from_ : Value) : BaseIO Unit := do if let some g ← dictWatch.get then g r from_
/-- For what CPython does in C and we in Python, as writing an error: the functions and code objects that it makes are ours, and not told of. A watcher that fails
would otherwise be called for those that show its error, without end. -/
def untold {α : Type} (act : M α) : M α := do
  let (f, c) := (← funcWatch.get, ← codeWatch.get)
  if f.isNone && c.isNone then return ← act
  funcWatch.set none
  codeWatch.set none
  try act finally
    funcWatch.set f
    codeWatch.set c

end LeanPython.VM
