import LeanPython.VM.Builtins
-- What the kernel knows of the evaluator that runs (`docs/kernel.md`): these are equations of its own functions, not of a model
set_option autoImplicit false
namespace KernelTest
open LeanPython.VM LeanPython.VM.M

/-- A constant is its value, and touches nothing. -/
theorem quick_const (fr : Frame) (v : Value) (w : World) : view (quick evalB fr (.const v)) w = .ok v w := view_pure v w

/-- A local variable: its slot is read once, and what it holds is the result, if it is bound. -/
theorem quick_loc (fr : Frame) (i p : Nat) (n : String) (w t : World) (v : Value) (read : view (rawLoc fr i) w = .ok v t) (bound : v ≠ .unbound) :
    view (quick evalB fr (.loc i n p)) w = .ok v t := by
  simp only [quick, view_bind, read, End.next]
  exact view_pure v t

/-- An unbound one goes on in `evalB`, from the world after the read. -/
theorem quick_unbound (fr : Frame) (i p : Nat) (n : String) (w t : World) (read : view (rawLoc fr i) w = .ok .unbound t) :
    view (quick evalB fr (.loc i n p)) w = view (evalB fr (.loc i n p)) t := by
  simp only [quick, view_bind, read, End.next]

/-- Arguments, one by one: `x` first, then the others, from the world that `x` has left. An exception or an endless call in `x` ends it all. -/
theorem args_step (fr : Frame) (es : Array E) (a : Array Value) (i : Nat) (h : i < es.size) (w : World) :
    view (evalArgs fr es a i) w = (view (quick evalB fr es[i]) w).next .err fun v t => view (evalArgs fr es (a.push v) (i + 1)) t := by
  rw [evalArgs.eq_1, dite_eq_left h, view_bind]
theorem args_end (fr : Frame) (es : Array E) (a : Array Value) (i : Nat) (h : ¬i < es.size) (w : World) : view (evalArgs fr es a i) w = .ok a w := by
  rw [evalArgs.eq_1, dite_eq_right h, view_pure]

/-- Runs of the expressions `es`, each from the world that the one before has left. -/
inductive Runs (fr : Frame) : List E → World → List Value → World → Prop where
  | nil (w : World) : Runs fr [] w [] w
  | cons {e : E} {es : List E} {v : Value} {vs : List Value} {w t u : World} (one : view (quick evalB fr e) w = .ok v t) (more : Runs fr es t vs u) : Runs fr (e :: es) w (v :: vs) u

/-- All have a value: the values stand in the order of the source. -/
theorem args_ok {fr : Frame} {es : Array E} {l : List E} {vs : List Value} {w u : World} (r : Runs fr l w vs u) : ∀ (i : Nat) (a : Array Value), es.toList.drop i = l →
    view (evalArgs fr es a i) w = .ok (a ++ vs.toArray) u := by
  induction r with
  | nil w => intro i a e; rw [args_end _ _ _ _ (by simpa using e)]; simp
  | @cons e es' v vs w t u one _ ih =>
    intro i a d
    have h : i < es.size := by
      refine Nat.lt_of_not_le fun le => ?_
      rw [List.drop_eq_nil_of_le (by simpa using le)] at d; cases d
    rw [List.drop_eq_getElem_cons (by simpa using h)] at d
    obtain ⟨rfl, rest⟩ := List.cons.inj d
    rw [args_step _ _ _ _ h, show view (quick evalB fr es[i]) w = .ok v t from one]
    simp only [End.next, ih (i + 1) (a.push v) rest]
    simp

/-- The first that raises ends it, in the world that it has left: nothing is said of those after it because none of them runs. -/
theorem args_err {fr : Frame} {es : Array E} {l more : List E} {e : E} {vs : List Value} {w t u : World} (r : Runs fr l w vs t) (bad : view (quick evalB fr e) t = .err u) :
    ∀ (i : Nat) (a : Array Value), es.toList.drop i = l ++ e :: more → view (evalArgs fr es a i) w = .err u := by
  induction r with
  | nil w =>
    intro i a d
    have h : i < es.size := by
      refine Nat.lt_of_not_le fun le => ?_
      rw [List.drop_eq_nil_of_le (by simpa using le)] at d; cases d
    rw [List.drop_eq_getElem_cons (by simpa using h)] at d
    obtain ⟨rfl, _⟩ := List.cons.inj d
    rw [args_step _ _ _ _ h, show view (quick evalB fr es[i]) w = .err u from bad]; rfl
  | @cons e' es' v vs w t u' one _ ih =>
    intro i a d
    have h : i < es.size := by
      refine Nat.lt_of_not_le fun le => ?_
      rw [List.drop_eq_nil_of_le (by simpa using le)] at d; cases d
    rw [List.drop_eq_getElem_cons (by simpa using h)] at d
    obtain ⟨rfl, rest⟩ := List.cons.inj d
    rw [args_step _ _ _ _ h, show view (quick evalB fr es[i]) w = .ok v t from one]
    simp only [End.next]
    exact ih bad (i + 1) (a.push v) rest

/-- A witness: two constants. -/
example (fr : Frame) (w : World) : view (evalArgs fr #[.const (.int 1), .const (.bool true)] #[] 0) w = .ok #[.int 1, .bool true] w :=
  args_ok (.cons (quick_const ..) (.cons (quick_const ..) (.nil w))) 0 #[] rfl


/-- `evalB` on `o.name(x)`, for a list and `append`, when nothing asks for attention: the receiver is evaluated first, then the argument, then the list is written.
`listPush` is the function that the interpreter runs. -/
theorem append_eq (fr : Frame) (p q : Nat) (o x : E) (n : Nm) (w w1 w2 w3 w4 : World) (r : U) (v : Value) (name : n.h = appendH)
    (recv : view (quick evalB fr o) w = .ok (.list r) w1) (quiet : view (liftM attending : M Bool) (setPos q w1).state = .ok false w2)
    (closed : view (liftM listOpen.get : M Bool) w2 = .ok false w3) (arg : view (quick evalB fr x) w3 = .ok v w4) :
    view (evalB fr (.meth p q o n #[x])) w = (view (listPush r v) w4).next .err fun _ t => .ok .none t := by
  rw [evalB.eq_def]
  simp only [view_bind, recv, End.next, view_lift (setPos q), quiet, name]
  simp [view_bind, closed, arg, End.next, view_pure, -bind_pure_comp]

/-- `evalB` on `f(x)` for a built-in function of one argument (`len`), found by its record: the function first, then the argument, then what it runs. -/
theorem call_one_eq (fr : Frame) (p : Nat) (f x : E) (w w1 w2 w3 w4 w5 : World) (tag : String) (r : U) (v : Value) (d : NFn) (g : Value → M Value)
    (fn : view (quick evalB fr f) w = .ok (.bi tag 0 r) w1) (rec : view (liftM (rdFn r) : M NFn) w1 = .ok d w2) (one : d.one = some g)
    (arg : view (quick evalB fr x) w2 = .ok v w3) (quiet : view (liftM attending : M Bool) (setPos p w3).state = .ok false w4)
    (room : view (liftM stackLow : M Bool) w4 = .ok false w5) :
    view (evalB fr (.call p f #[x])) w = view (g v) w5 := by
  rw [evalB.eq_def]
  simp only [view_bind, fn, End.next]
  simp [view_bind, rec, one, arg, view_lift (setPos p), quiet, room, End.next]

/-- `len` of a list reads it once, and gives the size of what was read. -/
theorem len_list (fn : Array Value → Kw → M Value) (r : U) (w : World) :
    view (lenOne fn (.list r)) w = .ok (.int (rdList r w).val.size) (rdList r w).state := by
  simp only [lenOne, view_bind, view_lift, End.next, view_pure]

/-- A statement that is an expression: its value is dropped, then what waits is dealt with. -/
theorem expr_eq (fr : Frame) (e : E) (w w1 w2 : World) (v : Value) (val : view (eval fr e) w = .ok v w1)
    (quiet : view (liftM hailed : M Bool) (letEnd v w1).state = .ok false w2) : view (execB fr (.expr e)) w = .ok .next w2 := by
  rw [execB.eq_def]
  simp [view_bind, val, view_lift (letEnd v), quiet, End.next, view_pure]

/-- info: 'KernelTest.append_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append_eq
/-- info: 'KernelTest.call_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_one_eq
/-- info: 'KernelTest.len_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms len_list
/-- info: 'KernelTest.expr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms expr_eq
/-- info: 'KernelTest.args_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms args_ok
/-- info: 'KernelTest.args_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms args_err
/-- info: 'LeanPython.VM.genStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms genStep
end KernelTest
