/- `KernelWalkModel.lean`: the axioms. -/
import LeanPython.VM.KernelWalkModel
set_option autoImplicit false
namespace WalkModelTest
open LeanPython.VM.Kernel
/-- info: 'LeanPython.VM.Kernel.Model.walk_ground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.walk_ground
/-- info: 'LeanPython.VM.Kernel.Model.walk_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.walk_world
end WalkModelTest
