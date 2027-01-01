/- What an import at the top of a module leaves to the statement that follows: is attention asked for, and how many objects may still be made? No theorem speaks of imports. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelConst
set_option autoImplicit false

namespace ImportsTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def withPython (act : M String) : BaseIO String := do
  hosted.set true
  hereIsMain
  config.set { argv := #[""] }
  let r ← (do start (← libPath); runSource "" "t.py" none; act : M String).toBaseIO
  let r ← match r with
    | .ok s => pure s
    | .error e => match ← (formatExc.headline e).toBaseIO with | .ok m => pure m | .error _ => pure "exception"
  discard <| finish.toBaseIO
  return r

/-- The statement `s`, then a list of one constant, in an interpreter that has just started and where the attention is asked for after `n` objects more. Is it asked for after `s`, after the list? -/
private def after_ (s : String) (n : Nat) : BaseIO String := withPython do
  let .module d ← mkModule (← mkU (Dict.ofStrs [("__name__", .lit "m"), ("__doc__", .none)])) | return "no module"
  let code ← parseCode (s ++ "\n__all__ = ['a']\n") "m.py" .exec { file := "m.py" }
  let fr : Frame := { locals := ← mkCell #[], globals := d, ns := none, code, builtins := builtinsD }
  let .mk ss _ _ := code.body
  runPending
  Gc.within n.toUSize
  let early ← attending
  discard <| execB fr ss[0]!
  let first ← attending
  discard <| execB fr ss[1]!
  let last ← attending
  return if early then "before" else if first then "statement" else if last then "list" else "none"
/-- How many of these `n` give each answer. -/
private def counts (s : String) (ns : List Nat) : BaseIO String := do
  let all ← ns.mapM (after_ s)
  return ", ".intercalate (["before", "statement", "list", "none"].map fun k => s!"{k} {all.count k}")

-- So that the test is seen to see: a statement that makes three lists asks for the attention where one of them is the last that may be made; then the list after it.
/-- info: "before 0, statement 3, list 1, none 4" -/
#guard_msgs in #eval counts "y = ([1], [2], [3])" (List.range' 1 8)
-- An import never does, wherever the limit falls in it: the body of the module that is imported answers before it ends (`bodyValue`). But nothing may be left: for one `n` the list that follows asks.
/-- info: "before 0, statement 0, list 1, none 7" -/
#guard_msgs in #eval counts "import math" (List.range' 1 8)
/-- info: "before 0, statement 0, list 1, none 59" -/
#guard_msgs in #eval counts "from __future__ import annotations" (List.range' 1 60)
-- `typing` makes more than 1023 objects: every 1024 of them the interpreter looks up, and the import goes on.
/-- info: "before 0, statement 0" -/
#guard_msgs in #eval do
  let r ← counts "from typing import Optional" ((List.range 90).map (· * 40 + 1) ++ List.range' 3300 100)
  return ", ".intercalate ((r.splitOn ", ").take 2)
end ImportsTest
