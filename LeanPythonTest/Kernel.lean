import LeanPython.VM.Kernel
-- The theorems of `VM/Kernel.lean` are about the functions that run, not about a model, and rest on the axioms of Lean only (`docs/kernel.md`)
set_option autoImplicit false
namespace KernelTest
open LeanPython.VM LeanPython.VM.M LeanPython.VM.Kernel

/-- A witness: two constants. -/
example (fr : Frame) (w : World) : view (evalArgs fr #[.const (.int 1), .const (.bool true)] #[] 0) w = .ok #[.int 1, .bool true] w :=
  args_ok (.cons (quick_const ..) (.cons (quick_const ..) (.nil w))) 0 #[] rfl


/-- info: 'LeanPython.VM.Kernel.args_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms args_ok
/-- info: 'LeanPython.VM.Kernel.args_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms args_err
/-- info: 'LeanPython.VM.Kernel.append_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append_eq
/-- info: 'LeanPython.VM.Kernel.call_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_one_eq
/-- info: 'LeanPython.VM.Kernel.len_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms len_list
/-- info: 'LeanPython.VM.Kernel.expr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms expr_eq
/-- info: 'LeanPython.VM.genStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms genStep
end KernelTest
