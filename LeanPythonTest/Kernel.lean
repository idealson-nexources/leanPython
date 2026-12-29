import LeanPython.VM.KernelCalls
import LeanPython.VM.Containers
-- The theorems of `VM/Kernel.lean`, `KernelExc.lean`, `KernelInt.lean`, `KernelLoop.lean`, `KernelFinally.lean` and
-- `KernelCalls.lean` are about the functions that run, not about a model, and rest on the axioms of Lean only (`docs/kernel.md`)
set_option autoImplicit false
namespace KernelTest
open LeanPython.VM LeanPython.VM.M LeanPython.VM.Kernel

/-- A witness: two constants. -/
example (fr : Frame) (w : World) : view (evalArgs fr #[.const (.int 1), .const (.bool true)] #[] 0) w = .ok #[.int 1, .bool true] w :=
  args_ok (.cons (quick_const ..) (.cons (quick_const ..) (.nil w))) 0 #[] rfl


/-- The laws ask for no memory without end: a run whose list stays within the bound, of values that fit, is enough. -/
example {fr : Frame} {r : U} {Fit : Value → Prop} {P : Array Value → World → Prop} (lists : Lists fr r Fit P) :
    Lists fr r Fit fun l w => l.size ≤ 0x20000 ∧ P l w := by
  have both (l : Array Value) {α : Type} {x : BaseIO α} (k : Keeps (P l) x) : Keeps (fun w => l.size ≤ 0x20000 ∧ P l w) x := fun w h => ⟨h.1, k w h.2⟩
  have steady (l : Array Value) : Steady fr fun w => l.size ≤ 0x20000 ∧ P l w := by
    obtain ⟨⟨a, b, c, d, e, f, k⟩, g, h, i, j⟩ := lists.steady l
    exact ⟨⟨fun w h => a w h.2, fun w h => b w h.2, fun w h => c w h.2, both l d, both l e, both l f, fun n => both l (k n)⟩, both l g, both l h, fun n => both l (i n), both l j⟩
  refine ⟨⟨fun l => (steady l).toStill, fun l w h => lists.closed l w h.2, fun l => both l (lists.closed_keeps l), fun l w h => lists.calm l w h.2,
    fun l => both l (lists.calm_keeps l), fun l => both l (lists.let_go l), fun l v w small fit h => ?_⟩, steady⟩
  obtain ⟨t, run, pt⟩ := lists.push l v w small fit h.2
  exact ⟨t, run, by simp; omega, pt⟩
/-- Nor those of the variables: what fits and what was there at the start are enough. -/
example {fr : Frame} {Fit : Value → Prop} {P : Vars → World → Prop} (slots : Slots fr Fit P) (σ₀ : Vars) :
    Slots fr Fit fun σ w => (∀ i, Fit (σ i) ∨ σ i = σ₀ i) ∧ P σ w := by
  have both (σ : Vars) {α : Type} {x : BaseIO α} (k : Keeps (P σ) x) : Keeps (fun w => (∀ i, Fit (σ i) ∨ σ i = σ₀ i) ∧ P σ w) x := fun w h => ⟨h.1, k w h.2⟩
  have set {σ : Vars} {i : Nat} {v : Value} (fit : Fit v) (h : ∀ i, Fit (σ i) ∨ σ i = σ₀ i) (j : Nat) : Fit (σ.set i v j) ∨ σ.set i v j = σ₀ j := by
    unfold Vars.set; split
    · exact .inl fit
    · exact h j
  have steady (σ : Vars) : Steady fr fun w => (∀ i, Fit (σ i) ∨ σ i = σ₀ i) ∧ P σ w := by
    obtain ⟨⟨a, b, c, d, e, f, k⟩, g, h, i, j⟩ := slots.steady σ
    exact ⟨⟨fun w h => a w h.2, fun w h => b w h.2, fun w h => c w h.2, both σ d, both σ e, both σ f, fun n => both σ (k n)⟩, both σ g, both σ h, fun n => both σ (i n), both σ j⟩
  refine ⟨⟨fun σ => (steady σ).toStill, fun σ => both σ (slots.place σ), fun σ i w small h => slots.read σ i w small h.2, fun σ i => both σ (slots.read_keeps σ i),
    fun σ i v w small old fit h => ⟨set fit h.1, slots.put σ i v w small old fit h.2⟩, fun σ i n w small fit h => ⟨?_, slots.int σ i n w small fit h.2⟩⟩, steady⟩
  split
  · exact set fit h.1
  · exact h.1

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
/-- info: 'LeanPython.VM.Kernel.throws_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms throws_raise
/-- info: 'LeanPython.VM.Kernel.try_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_once
/-- info: 'LeanPython.VM.Kernel.write_then_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms write_then_raise
/-- info: 'LeanPython.VM.Kernel.append_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append_stmt
/-- info: 'LeanPython.VM.Kernel.call_append_caught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_append_caught
/-- info: 'LeanPython.VM.Kernel.cond_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cond_int
/-- info: 'LeanPython.VM.Kernel.compareOp_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareOp_int
/-- info: 'LeanPython.VM.Kernel.value_cmp_quick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_cmp_quick
/-- info: 'LeanPython.VM.Kernel.value_cmp_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_cmp_general
/-- info: 'LeanPython.VM.Kernel.cond_loc_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cond_loc_int
/-- info: 'LeanPython.VM.Kernel.cond_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cond_not
/-- info: 'LeanPython.VM.Kernel.cond_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cond_and
/-- info: 'LeanPython.VM.Kernel.cond_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cond_or
/-- info: 'LeanPython.VM.Kernel.if_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms if_eq
/-- info: 'LeanPython.VM.Kernel.if_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms if_err
/-- info: 'LeanPython.VM.Kernel.if_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms if_skip
/-- info: 'LeanPython.VM.Kernel.elif_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms elif_eq
/-- info: 'LeanPython.VM.Kernel.value_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_arith
/-- info: 'LeanPython.VM.Kernel.binop_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms binop_int
/-- info: 'LeanPython.VM.Kernel.augment_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms augment_int
/-- info: 'LeanPython.VM.Kernel.setInt_in_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setInt_in_place
/-- info: 'LeanPython.VM.Kernel.setInt_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setInt_new
/-- info: 'LeanPython.VM.Kernel.assign_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assign_arith
/-- info: 'LeanPython.VM.Kernel.assign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assign_eq
/-- info: 'LeanPython.VM.Kernel.aug_quick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aug_quick
/-- info: 'LeanPython.VM.Kernel.aug_mult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aug_mult
/-- info: 'LeanPython.VM.Kernel.value_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_neg
/-- info: 'LeanPython.VM.Kernel.does_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_loc
/-- info: 'LeanPython.VM.Kernel.does_loc_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_loc_eval
/-- info: 'LeanPython.VM.Kernel.does_setLoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_setLoc
/-- info: 'LeanPython.VM.Kernel.does_setInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_setInt
/-- info: 'LeanPython.VM.Kernel.does_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_const
/-- info: 'LeanPython.VM.Kernel.does_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_cmp
/-- info: 'LeanPython.VM.Kernel.does_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_arith
/-- info: 'LeanPython.VM.Kernel.does_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_neg
/-- info: 'LeanPython.VM.Kernel.does_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_if
/-- info: 'LeanPython.VM.Kernel.does_assign_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_assign_arith
/-- info: 'LeanPython.VM.Kernel.does_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_assign
/-- info: 'LeanPython.VM.Kernel.does_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_ret
/-- info: 'LeanPython.VM.Kernel.does_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_step
/-- info: 'LeanPython.VM.Kernel.does_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_end
/-- info: 'LeanPython.VM.Kernel.does_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_only
/-- info: 'LeanPython.VM.Kernel.does_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_body
/-- info: 'LeanPython.VM.Kernel.does_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_return
/-- info: 'LeanPython.VM.Kernel.does_aug' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_aug
/-- info: 'LeanPython.VM.Kernel.call_does' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_does
/-- info: 'LeanPython.VM.Kernel.call_three_ways' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_three_ways
/-- info: 'LeanPython.VM.Kernel.range_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range_end
/-- info: 'LeanPython.VM.Kernel.range_goes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range_goes
/-- info: 'LeanPython.VM.Kernel.range_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range_stops
/-- info: 'LeanPython.VM.Kernel.range_rule_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range_rule_any
/-- info: 'LeanPython.VM.Kernel.range_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range_rule
/-- info: 'LeanPython.VM.Kernel.rangeLen_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms rangeLen_one
/-- info: 'LeanPython.VM.Kernel.does_for_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_for_range
/-- info: 'LeanPython.VM.Kernel.does_for_break' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_for_break
/-- info: 'LeanPython.VM.Kernel.does_for_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_for_return
/-- info: 'LeanPython.VM.Kernel.list_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms list_rule
/-- info: 'LeanPython.VM.Kernel.does_for_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_for_list
/-- info: 'LeanPython.VM.Kernel.call_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_weighted
/-- info: 'LeanPython.VM.Kernel.call_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_in
/-- info: 'LeanPython.VM.Kernel.call_in_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_in_err
/-- info: 'LeanPython.VM.Kernel.view_try' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms view_try
/-- info: 'LeanPython.VM.Kernel.append_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append_after
/-- info: 'LeanPython.VM.Kernel.append_arg_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append_arg_err
/-- info: 'LeanPython.VM.Kernel.weighted_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weighted_over
/-- info: 'LeanPython.VM.Kernel.finally_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finally_left
/-- info: 'LeanPython.VM.Kernel.finally_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finally_passes
/-- info: 'LeanPython.VM.Kernel.finally_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finally_drops
/-- info: 'LeanPython.VM.Kernel.finally_replaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finally_replaces
/-- info: 'LeanPython.VM.Kernel.finally_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finally_never
/-- info: 'LeanPython.VM.Kernel.ends_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_step
/-- info: 'LeanPython.VM.Kernel.ends_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_here
/-- info: 'LeanPython.VM.Kernel.ends_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_block
/-- info: 'LeanPython.VM.Kernel.body_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_ends
/-- info: 'LeanPython.VM.Kernel.raises_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raises_raise
/-- info: 'LeanPython.VM.Kernel.goes_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_step
/-- info: 'LeanPython.VM.Kernel.goes_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_here
/-- info: 'LeanPython.VM.Kernel.goes_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_block
/-- info: 'LeanPython.VM.Kernel.body_goes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_goes
/-- info: 'LeanPython.VM.Kernel.goes_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_after
/-- info: 'LeanPython.VM.Kernel.raised_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raised_raise
/-- info: 'LeanPython.VM.Kernel.raised_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raised_bare
/-- info: 'LeanPython.VM.Kernel.goes_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_clause
/-- info: 'LeanPython.VM.Kernel.goes_finally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_finally
/-- info: 'LeanPython.VM.Kernel.raised_finally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raised_finally
/-- info: 'LeanPython.VM.Kernel.Passes.told' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Passes.told
/-- info: 'LeanPython.VM.Kernel.try_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_left
/-- info: 'LeanPython.VM.Kernel.try_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_through
/-- info: 'LeanPython.VM.Kernel.try_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_bare
/-- info: 'LeanPython.VM.Kernel.try_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_clause
/-- info: 'LeanPython.VM.Kernel.finally_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finally_runs
/-- info: 'LeanPython.VM.Kernel.call_finally_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_finally_return
/-- info: 'LeanPython.VM.Kernel.call_finally_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_finally_raise
/-- info: 'LeanPython.VM.Kernel.call_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_expr
/-- info: 'LeanPython.VM.Kernel.call_arg_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_arg_err
/-- info: 'LeanPython.VM.Kernel.glob_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms glob_found
/-- info: 'LeanPython.VM.Kernel.item_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms item_eq
/-- info: 'LeanPython.VM.Kernel.ends_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_call
/-- info: 'LeanPython.VM.Kernel.goes_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_call
/-- info: 'LeanPython.VM.Kernel.does_glob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_glob
/-- info: 'LeanPython.VM.Kernel.does_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_item
/-- info: 'LeanPython.VM.Kernel.does_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_len
/-- info: 'LeanPython.VM.Kernel.does_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_expr
/-- info: 'LeanPython.VM.Kernel.ends_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_enter
/-- info: 'LeanPython.VM.Kernel.Enters.quits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Enters.quits
/-- info: 'LeanPython.VM.Kernel.goes_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_enter
/-- info: 'LeanPython.VM.Kernel.goes_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_each
/-- info: 'LeanPython.VM.Kernel.ends_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_each
/-- info: 'LeanPython.VM.Kernel.Ends.then_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ends.then_
/-- info: 'LeanPython.VM.Kernel.does_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_var
/-- info: 'LeanPython.VM.Kernel.mutate_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutate_returns
/-- info: 'LeanPython.VM.Kernel.mutate_raises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutate_raises
/-- info: 'LeanPython.VM.Kernel.Owns.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Owns.first
/-- info: 'LeanPython.VM.Kernel.call_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_test
/-- info: 'LeanPython.VM.Kernel.call_test_raises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_test_raises
/-- info: 'LeanPython.VM.Kernel.call_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_twice
/-- info: 'LeanPython.VM.Kernel.does_bind' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms does_bind
/-- info: 'LeanPython.VM.Kernel.does_pure' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms does_pure
/-- info: 'LeanPython.VM.Kernel.does_read' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms does_read
/-- info: 'LeanPython.VM.Kernel.objectFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms objectFn
/-- info: 'LeanPython.VM.Kernel.range_instantiate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range_instantiate
/-- info: 'LeanPython.VM.Kernel.range_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range_any
/-- info: 'LeanPython.VM.Kernel.range_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range_made
/-- info: 'LeanPython.VM.Kernel.matches_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms matches_same
/-- info: 'LeanPython.VM.Kernel.does_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_range

-- The compiler gives the bodies that the theorems on whole calls speak of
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
/-- info: "as in call_three_ways, statements 2" -/
#guard_msgs in #eval do
  let some (.mk ss _ _) ← fnBody "def f(a, b):\n    if a < b:\n        r = a + b\n    elif a == b:\n        r = a * b\n    else:\n        r = a - b\n    return r\n" | return "none"
  match (ss[0]? : Option S), (ss[1]? : Option S) with
  | some (.ite (.cmp _ (.loc 0 _ _) #[(.lt, .loc 1 _ _)]) (.mk #[.assign #[.loc 2] (.bin _ .add (.loc 0 _ _) (.loc 1 _ _))] _ _) (.mk #[
      .ite (.cmp _ (.loc 0 _ _) #[(.eq, .loc 1 _ _)]) (.mk #[.assign #[.loc 2] (.bin _ .mult (.loc 0 _ _) (.loc 1 _ _))] _ _)
        (.mk #[.assign #[.loc 2] (.bin _ .sub (.loc 0 _ _) (.loc 1 _ _))] _ _)] _ _)), some (.ret (.loc 2 _ _)) => return s!"as in call_three_ways, statements {ss.size}"
  | _, _ => return "other"
/-- info: "return: as in call_finally_return; raise in the handler: as in call_finally_raise" -/
#guard_msgs in #eval do
  let some (.mk one _ _) ← fnBody "def f(a, x, y):\n    try:\n        a.append(x)\n        return 3\n    finally:\n        a.append(y)\n" | return "none"
  let some (.mk two _ _) ← fnBody "def f(a, x, y, e, e2):\n    try:\n        a.append(x)\n        raise e\n    except ValueError:\n        raise e2\n    finally:\n        a.append(y)\n" | return "none"
  let fst := match one with
    | #[.try_ (.mk #[.expr (.meth _ _ (.loc 0 _ _) _ #[.loc 1 _ _]), .ret (.const (.int 3))] _ _) #[] _ (.mk #[.expr (.meth _ _ (.loc 0 _ _) _ #[.loc 2 _ _])] _ _) false] =>
      "as in call_finally_return"
    | _ => "other"
  let snd := match two with
    | #[.try_ (.mk #[.expr (.meth _ _ (.loc 0 _ _) _ #[.loc 1 _ _]), .raise (some (.loc 3 _ _)) none] _ _) #[.mk _ (some (.glob _ _)) none (.mk #[.raise (some (.loc 4 _ _)) none] _ _)] _
        (.mk #[.expr (.meth _ _ (.loc 0 _ _) _ #[.loc 2 _ _])] _ _) false] => "as in call_finally_raise"
    | _ => "other"
  return s!"return: {fst}; raise in the handler: {snd}"
/-- info: "as in call_test, mutate, len, true; as in mutate_returns true; as in mutate_raises true; as in call_twice" -/
#guard_msgs in #eval do
  let some (.mk test _ _) ← fnBody "def test(rows: list[list[int]]) -> int:\n    rows[0].append(mutate(rows[0]))\n    return len(rows[0])\n" | return "none"
  let some (.mk gives _ _) ← fnBody "def mutate(a: list[int]) -> int:\n    a.append(7)\n    return 9\n" | return "none"
  let some (.mk raises _ _) ← fnBody "def mutate(a, e):\n    a.append(7)\n    raise e\n" | return "none"
  let some (.mk twice _ _) ← fnBody "def twice(a):\n    mutate(a)\n    return mutate(a)\n" | return "none"
  let a := match test with
    | #[.expr (.meth _ _ (.sub _ (.loc 0 _ _) (.const (.int 0))) app #[.call _ (.glob fn _) #[.sub _ (.loc 0 _ _) (.const (.int 0))]]),
        .ret (.call _ (.glob len _) #[.sub _ (.loc 0 _ _) (.const (.int 0))])] => s!"as in call_test, {fn.s}, {len.s}, {app.h == appendH}"
    | _ => "other"
  let b := match gives with
    | #[.expr (.meth _ _ (.loc 0 _ _) n #[.const (.int 7)]), .ret (.const (.int 9))] => s!"as in mutate_returns {n.h == appendH}"
    | _ => "other"
  let c := match raises with
    | #[.expr (.meth _ _ (.loc 0 _ _) n #[.const (.int 7)]), .raise (some (.loc 1 _ _)) none] => s!"as in mutate_raises {n.h == appendH}"
    | _ => "other"
  let d := match twice with
    | #[.expr (.call _ (.glob f _) #[.loc 0 _ _]), .ret (.call _ (.glob g _) #[.loc 0 _ _])] => if f.s == g.s then "as in call_twice" else "other"
    | _ => "other"
  return s!"{a}; {b}; {c}; {d}"
/-- The functions that `mutate_returns` and `mutate_raises` speak of are ones that `call_test` and `call_test_raises` may call, one deeper. -/
example {t rows a g : U} {d : Nat} {fr : Frame} {Fit : Value → Prop} {C : Array Value → World → Prop} {R : World → Prop} {l : Array Value} {v z : Value}
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 q1 q2 q3 p q q0 : Nat} {na nr tag : String} {app fn len n : Nm} {lines lines' : Array Nat} {susp susp' : Bool} {gl : U}
    {general : Array Value → Kw → M Value} {w : World} (code : fr.code.body = .mk #[
      .expr (.meth p1 p2 (.sub p3 (.loc 0 nr q1) (.const (.int 0))) app #[.call p4 (.glob fn p5) #[.sub p6 (.loc 0 nr q2) (.const (.int 0))]]),
      .ret (.call p7 (.glob len p8) #[.sub p9 (.loc 0 nr q3) (.const (.int 0))])] lines susp)
    (enters : Enters t #[.list rows] d fr (C l) (C ((l.push v).push z)) R w) (owns : Owns fr rows a Fit C) (taken : Waits) (written : ∀ d, Depths d)
    (name : app.h = appendH) (name' : n.h = appendH) (short : l.size + 1 < 0x20000) (fits : Fit z) (fits' : Fit v) (target : Named fr fn (.func g) (C l))
    (lent : ∀ w, C l w → ∃ fr K R, Lent g a (d + 1) Fit C (.mk #[.expr (.meth p q (.loc 0 na q0) n #[.const v]), .ret (.const z)] lines' susp') l (l.push v) fr K R w)
    (length : Named fr len (.bi tag 0 gl) (C ((l.push v).push z))) (record : ∀ w, C ((l.push v).push z) w → (rdFn gl w).val.one = some (lenOne general))
    (record_keeps : Keeps (C ((l.push v).push z)) (rdFn gl)) (held : ∀ u, C ((l.push v).push z) u → R u) :
    ∃ u, view (callFunc t #[.list rows] #[]) w = .ok (.int (l.size + 2)) u ∧ Reads depth d u ∧ R u :=
  call_test code enters owns taken (written d) name short fits target (mutate_returns name' (by omega) fits' taken (written (d + 1)) lent) length record record_keeps held
/-- What `Ranges` says of the class `range`, asked of the interpreter; then the function that `range.__new__` holds, tried on some integers (`Ranges.fn` says which one it is). -/
private def rangeFacts : BaseIO (List Bool) := do
  let .cls c := rangeT | return []
  let cd ← rdCls c
  let some (.bi "__new__" 0 new) ← lookupMro rangeT "__new__" | return []
  let some (.bi "__init__" _ init) ← lookupMro rangeT "__init__" | return []
  let some (.bi _ 0 gl) := (← lookupMro rangeT "__new__") | return []
  let newD ← rdFn new
  let mut made := gl.addr == new.addr
  for n in [0, 1, 3, -5, 10 ^ 30] do
    match ← (newD.fn (consArr rangeT #[.int n]) #[]).toBaseIO with
    | .ok (.range 0 m 1) => made := made && m == n
    | _ => made := false
  return [cd.mcls matches .unbound, !cd.native, !cd.noNew, cd.tpNew matches .unbound, !cd.mixed, cd.builtin, !newD.keeps, !isCls newD.owner objectT, isCls (← rdFn init).owner objectT,
    [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT].all (!isCls rangeT ·), made]
/-- info: [true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in #eval rangeFacts
/-- info: "as in call_weighted, statements 4, over range, 3" -/
#guard_msgs in #eval do
  let some (.mk ss _ _) ← fnBody "def weighted(x: int) -> int:\n    if x < 0:\n        x = -x\n    total = 0\n    for i in range(3):\n        total += x\n    return total\n" | return "none"
  match (ss[0]? : Option S), (ss[1]? : Option S), (ss[2]? : Option S), (ss[3]? : Option S) with
  | some (.ite (.cmp _ (.loc 0 _ _) #[(.lt, .const (.int 0))]) (.mk #[.assign #[.loc 0] (.un _ .uSub (.loc 0 _ _))] _ _) (.mk #[] _ _)),
    some (.assign #[.loc 1] (.const (.int 0))), some (.for_ _ (.loc 2) (.call _ (.glob f _) #[.const (.int n)]) (.mk #[.aug (.loc 1) .add (.loc 0 _ _) _] _ _) (.mk #[] _ _)),
    some (.ret (.loc 1 _ _)) => return s!"as in call_weighted, statements {ss.size}, over {f.s}, {n}"
  | _, _, _, _ => return "other"
end KernelTest
