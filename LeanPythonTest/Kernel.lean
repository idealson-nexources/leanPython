import LeanPython.VM.KernelExc
-- The theorems of `VM/Kernel.lean` and `VM/KernelExc.lean` are about the functions that run, not about a model, and rest on the axioms of Lean only (`docs/kernel.md`)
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
/-- info: 'LeanPython.VM.Kernel.quick_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quick_const
/-- info: 'LeanPython.VM.Kernel.quick_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quick_loc
/-- info: 'LeanPython.VM.Kernel.quick_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quick_unbound
/-- info: 'LeanPython.VM.Kernel.args_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms args_step
/-- info: 'LeanPython.VM.Kernel.args_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms args_end
/-- info: 'LeanPython.VM.Kernel.view_of_run' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms view_of_run
/-- info: 'LeanPython.VM.Kernel.body_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_end
/-- info: 'LeanPython.VM.Kernel.body_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_other
/-- info: 'LeanPython.VM.Kernel.body_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_next
/-- info: 'LeanPython.VM.Kernel.body_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_left
/-- info: 'LeanPython.VM.Kernel.body_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_err
/-- info: 'LeanPython.VM.Kernel.body_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_ret
/-- info: 'LeanPython.VM.Kernel.body_ret_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_ret_err
/-- info: 'LeanPython.VM.Kernel.value_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_ok
/-- info: 'LeanPython.VM.Kernel.value_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_err
/-- info: 'LeanPython.VM.Kernel.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_ok
/-- info: 'LeanPython.VM.Kernel.run_too_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_too_deep
/-- info: 'LeanPython.VM.Kernel.run_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_err
/-- info: 'LeanPython.VM.Kernel.error_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms error_eq
/-- info: 'LeanPython.VM.Kernel.mkExc_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mkExc_class
/-- info: 'LeanPython.VM.Kernel.raise_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raise_eq
/-- info: 'LeanPython.VM.Kernel.quick_loc_raises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quick_loc_raises
/-- info: 'LeanPython.VM.Kernel.call_usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_usual
/-- info: 'LeanPython.VM.Kernel.bind_positional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bind_positional
/-- info: 'LeanPython.VM.Kernel.bind_defaults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bind_defaults
/-- info: 'LeanPython.VM.Kernel.call_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_plain
/-- info: 'LeanPython.VM.Kernel.Keeps.step' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms Keeps.step
/-- info: 'LeanPython.VM.Kernel.depth_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms depth_ok
/-- info: 'LeanPython.VM.Kernel.depth_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms depth_err
/-- info: 'LeanPython.VM.Kernel.says_of' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms says_of
/-- info: 'LeanPython.VM.Kernel.call_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_body
/-- info: 'LeanPython.VM.Kernel.call_body_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_body_err
/-- info: 'LeanPython.VM.Kernel.keeps_true' does not depend on any axioms -/
#guard_msgs in #print axioms keeps_true
/-- info: 'LeanPython.VM.Kernel.leaves_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_true
/-- info: 'LeanPython.VM.Kernel.unwinds_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unwinds_true
/-- info: 'LeanPython.VM.Kernel.call_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_param
/-- info: 'LeanPython.VM.Kernel.call_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_unbound
/-- info: 'LeanPython.VM.Kernel.block_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block_end
/-- info: 'LeanPython.VM.Kernel.block_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block_eq
/-- info: 'LeanPython.VM.Kernel.block_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block_next
/-- info: 'LeanPython.VM.Kernel.block_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block_err
/-- info: 'LeanPython.VM.Kernel.block_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block_ret
/-- info: 'LeanPython.VM.Kernel.ret_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ret_eq
/-- info: 'LeanPython.VM.Kernel.toExc_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms toExc_instance
/-- info: 'LeanPython.VM.Kernel.toExc_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms toExc_class
/-- info: 'LeanPython.VM.Kernel.raise_exc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raise_exc
/-- info: 'LeanPython.VM.Kernel.raise_exc_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raise_exc_err
/-- info: 'LeanPython.VM.Kernel.raise_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raise_again
/-- info: 'LeanPython.VM.Kernel.try_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_eq
/-- info: 'LeanPython.VM.Kernel.try_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_next
/-- info: 'LeanPython.VM.Kernel.try_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_ret
/-- info: 'LeanPython.VM.Kernel.try_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_never
/-- info: 'LeanPython.VM.Kernel.try_caught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_caught
/-- info: 'LeanPython.VM.Kernel.try_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_passes
/-- info: 'LeanPython.VM.Kernel.try_raises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_raises
/-- info: 'LeanPython.VM.Kernel.clause_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clause_hit
/-- info: 'LeanPython.VM.Kernel.clause_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clause_miss
/-- info: 'LeanPython.VM.Kernel.clause_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clause_all
/-- info: 'LeanPython.VM.Kernel.clause_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clause_named
/-- info: 'LeanPython.VM.Kernel.clause_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clause_none
/-- info: 'LeanPython.VM.Kernel.try_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_once
/-- info: 'LeanPython.VM.Kernel.write_then_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms write_then_raise
/-- info: 'LeanPython.VM.Kernel.append_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append_stmt
/-- info: 'LeanPython.VM.Kernel.call_append_caught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_append_caught

-- The compiler gives the bodies that `call_append_caught`, `call_param` and `call_unbound` speak of
/-- The body of the function that `src` defines. -/
private def fnBody (src : String) : IO (Option Block) := do
  match ← (parseCode src "t.py").toBaseIO with
  | .error _ => return none
  | .ok c => let .mk ss _ _ := c.body; return ss.findSome? fun | .assign _ (.fn c ..) => some c.body | _ => none
private def src := "def f(a, x, y, e):\n    try:\n        a.append(x)\n        raise e\n    except ValueError:\n        a.append(y)\n        return 7\n"
/-- info: "as in call_append_caught, statements 1, clauses 1, finally 0, names true true" -/
#guard_msgs in #eval do
  let some (.mk ss _ _) ← fnBody src | return "none"
  match (ss[0]? : Option S) with
  | some (.try_ (.mk #[.expr (.meth _ _ (.loc 0 _ _) n1 #[.loc 1 _ _]), .raise (some (.loc 3 _ _)) none] _ _) hs _ fin false) =>
    match (hs[0]? : Option H) with
    | some (.mk _ (some _) none (.mk #[.expr (.meth _ _ (.loc 0 _ _) n2 #[.loc 2 _ _]), .ret (.const (.int 7))] _ _)) =>
      return s!"as in call_append_caught, statements {ss.size}, clauses {hs.size}, finally {fin.size}, names {n1.h == appendH} {n2.h == appendH}"
    | _ => return "other clause"
  | _ => return "other"
/-- info: "as in call_param" -/
#guard_msgs in #eval do
  let some (.mk ss _ _) ← fnBody "def f(a, b):\n    return b\n" | return "none"
  return if ss matches #[.ret (.loc 1 _ _)] then "as in call_param" else "other"
/-- info: "return x: 2 statements, p ≠ 0: true" -/
#guard_msgs in #eval do
  let some (.mk ss _ _) ← fnBody "def f(a):\n    return x\n    x = 1\n" | return "none"
  return if let some (.ret (.loc 1 _ p)) := (ss[0]? : Option S) then s!"return x: {ss.size} statements, p ≠ 0: {p != 0}" else "other"
end KernelTest
