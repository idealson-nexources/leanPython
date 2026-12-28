/- A program in Lean, translated from Python, hands a call to the interpreter that runs, and goes on with what comes back. `docs/resume.md` says what crosses and what does not. -/
import LeanPython.VM.Ffi
import LeanPython.VM.Eval
set_option autoImplicit false

namespace LeanPython.VM
namespace Resume

/-- Why nothing was run. -/
inductive Refusal where
  /-- This thread has not the turn (the GIL), or no thread has it: it may touch no object. -/
  | turn
  /-- An exception is on its way, which nobody has taken: the call would lose it. -/
  | pending
  deriving BEq, Repr, Inhabited

/-- What came back from a call. -/
inductive Answer where
  | value (v : Value)
  | raised (e : Value)
  /-- Nothing was run. -/
  | refused (why : Refusal)

/-- May this thread run Python now? It only reads. -/
@[noinline] def refusal : BaseIO (Option Refusal) := do
  if (← Ffi.holder.get) != (← Ffi.thisThread) then return some .turn
  if (← pendErr.get) matches .none then return none
  return some .pending

/-- Call `f` with these very values, as the interpreter does (`call`), once; the exception, if there is one, is taken from `pendErr`. What was read before the call is of before:
the call may have written in any object that a Python program reaches. -/
def hand (f : Value) (args : Array Value) : M Answer := do
  if let some why ← refusal then return .refused why
  (call f args).cases (fun v => return .value v) fun e => return .raised e

/-- Go on with an answer: the exception is again on its way, the same object. A refusal raises too: a translated program that has begun has no other way out, and `enter` lets none begin
where a call would be refused. -/
def Answer.back : Answer → M Value
  | .value v => return v
  | .raised e => throw e
  | .refused _ => raise "SystemError" "a call that this thread may not make"

/-- Begin a translated program `code`, from Lean, in place of the call of the Python function `f` that it was translated from. All that can refuse does so here, before the first effect.
A program that is traced, profiled or monitored would see that `code` has no frame and no lines: `f` itself is then called. -/
def enter (f : Value) (args : Array Value) (code : M Value) : M Answer := do
  if let some why ← refusal then return .refused why
  if (← tracing.get) || (← Mon.watching.get) then return ← hand f args
  code.cases (fun v => return .value v) fun e => return .raised e

end Resume
end LeanPython.VM
