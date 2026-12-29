/- Theorems about the evaluator that runs: blocks, `raise`, `try … except`, and a whole call that writes, raises, catches and writes again. After `Kernel.lean`; nothing of the
program imports this file. `docs/kernel.md` says what they rest on. -/
import LeanPython.VM.Kernel
set_option autoImplicit false

namespace LeanPython.VM.Kernel
open M

-- ------------------------------------------------------------
-- Blocks
-- ------------------------------------------------------------

theorem block_end (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : ¬i < ss.size) (w : World) :
    view (execFrom fr (.mk ss lines susp) i) w = .ok .next w := by
  rw [execFrom.eq_1]
  simp only [dite_eq_right h, view_pure]

/-- A statement of a block (the body of a `try`, a clause): its outcome says what follows. An exception ends the block, in the world that the statement has left. -/
theorem block_eq (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : i < ss.size) (w wa : World) (quiet : says attending w = .ok false wa) :
    view (execFrom fr (.mk ss lines susp) i) w = (view (execB fr ss[i]) (after (setPos lines[i]!) wa)).next .err fun
      | .next, t => view (execFrom fr (.mk ss lines susp) (i + 1)) t
      | .jump l, t => view (jumpIn fr (.mk ss lines susp) l) t
      | f, t => .ok f t := by
  rw [execFrom.eq_1]
  simp only [dite_eq_left h, view_bind, quiet, End.next, Bool.false_eq_true, ↓reduceIte, view_lift (setPos _)]
  generalize view (execB fr _) _ = r
  rcases r with _ | t | ⟨f, t⟩ <;> try rfl
  cases f <;> simp only [view_pure]
  split
  · rfl
  · next last => rw [block_end _ _ _ _ _ last, view_pure]

theorem block_next (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : i < ss.size) (w wa t : World) (quiet : says attending w = .ok false wa)
    (run : view (execB fr ss[i]) (after (setPos lines[i]!) wa) = .ok .next t) :
    view (execFrom fr (.mk ss lines susp) i) w = view (execFrom fr (.mk ss lines susp) (i + 1)) t := by
  rw [block_eq fr ss lines susp i h w wa quiet, run]; simp only [End.next]
theorem block_err (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : i < ss.size) (w wa t : World) (quiet : says attending w = .ok false wa)
    (run : view (execB fr ss[i]) (after (setPos lines[i]!) wa) = .err t) : view (execFrom fr (.mk ss lines susp) i) w = .err t := by
  rw [block_eq fr ss lines susp i h w wa quiet, run]; rfl
theorem block_ret (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : i < ss.size) (w wa t : World) (v : Value) (quiet : says attending w = .ok false wa)
    (run : view (execB fr ss[i]) (after (setPos lines[i]!) wa) = .ok (.ret v) t) : view (execFrom fr (.mk ss lines susp) i) w = .ok (.ret v) t := by
  rw [block_eq fr ss lines susp i h w wa quiet, run]; rfl

/-- `return e` within a block. -/
theorem ret_eq (fr : Frame) (e : E) (w t u : World) (v : Value) (run : view (quick evalB fr e) w = .ok v t) (still : says attending t = .ok false u) :
    view (execB fr (.ret e)) w = .ok (.ret v) u := by
  rw [execB.eq_def]
  simp only [view_bind, run, still, End.next, Bool.false_eq_true, ↓reduceIte, view_pure]

-- ------------------------------------------------------------
-- `raise`
-- ------------------------------------------------------------

/-- An instance of an exception class is raised as it stands. -/
theorem toExc_instance (c : Value) (a) (k) (what : String) (w t : World) (is : says (isSubclassRaw c baseExcT) w = .ok true t) :
    view (toExc (.obj c a k) what) w = .ok (.obj c a k) t := by
  simp only [toExc, view_bind, is, End.next, ↓reduceIte, view_pure]
/-- A class is called, without arguments, and what it gives is raised. -/
theorem toExc_class (c : U) (what : String) (w w1 w2 w3 : World) (e : Value) (is : says (isSubclassRaw (.cls c) baseExcT) w = .ok true w1)
    (made : view (call (.cls c) #[]) w1 = .ok e w2) (good : says (isSubclassRaw (typeOf e) baseExcT) w2 = .ok true w3) : view (toExc (.cls c) what) w = .ok e w3 := by
  simp only [toExc, view_bind, is, made, good, End.next, Bool.not_true, Bool.false_eq_true, ↓reduceIte, view_pure]

/-- `raise e`: the exception `x` made from the value of `e` is raised, `setContext` has been called with the one being handled, and what `e`
did stays done. -/
theorem raise_exc (fr : Frame) (e : E) (p : Nat) (v x c : Value) (w w1 w2 w3 w4 : World) (place : says curPos.get w = .ok p w1) (val : view (eval fr e) w1 = .ok v w2)
    (exc : view (toExc v) (after (setPos p) w2) = .ok x w3) (handled : says curExc.get w3 = .ok c w4) :
    view (execB fr (.raise (some e) none)) w = .err (after (pendErr.set x) (after (setContext x c) w4)) := by
  rw [execB.eq_def]
  simp only
  rw [execRare.eq_def]
  simp only [view_bind, place, val, exc, handled, End.next, Option.mapM_none, view_pure, view_lift (setPos _), view_lift (setContext _ _), view_throw]
/-- `raise e` where `e` itself raises: that exception goes on. -/
theorem raise_exc_err (fr : Frame) (e : E) (c : Option E) (p : Nat) (w w1 t : World) (place : says curPos.get w = .ok p w1) (val : view (eval fr e) w1 = .err t) :
    view (execB fr (.raise (some e) c)) w = .err t := by
  rw [execB.eq_def]
  simp only
  rw [execRare.eq_def]
  simp only [view_bind, place, val, End.next]
/-- `raise` alone, in a handler: the exception being handled, again. -/
theorem raise_again (fr : Frame) (x : Value) (w w1 w2 : World) (handled : says curExc.get w = .ok x w1) (some : x ≠ .none) (untraced : says tracing.get w1 = .ok false w2) :
    view (execB fr (.raise none none)) w = .err (after (pendErr.set x) (after (tbDone.set true) w2)) := by
  rw [execB.eq_def]
  simp only
  rw [execRare.eq_def]
  simp only [view_bind, handled, untraced, End.next, Bool.false_eq_true, ↓reduceIte, rethrow, view_lift (tbDone.set _), view_throw]

-- ------------------------------------------------------------
-- `try … except`
-- ------------------------------------------------------------

/-- A `try` without `finally`. -/
theorem try_eq (fr : Frame) (body orelse fin : Block) (hs : Array H) (star : Bool) (none : fin.size = 0) :
    execB fr (.try_ body hs orelse fin star) = execTry fr body hs orelse star := by
  rw [execB.eq_def]
  simp only
  rw [execRare.eq_def]
  simp only [none, beq_self_eq_true, ↓reduceIte]

/-- Nothing raised: `else` runs, no clause does. -/
theorem try_next (fr : Frame) (body orelse : Block) (hs : Array H) (star : Bool) (w t : World) (run : view (execBlock fr body) w = .ok .next t) :
    view (execTry fr body hs orelse star) w = view (execBlock fr orelse) t := by
  rw [execTry.eq_1]
  simp only [view_cases, run, End.next]
/-- A `return` in the body: neither `else` nor a clause runs. -/
theorem try_ret (fr : Frame) (body orelse : Block) (hs : Array H) (star : Bool) (w t : World) (v : Value) (run : view (execBlock fr body) w = .ok (.ret v) t) :
    view (execTry fr body hs orelse star) w = .ok (.ret v) t := by
  rw [execTry.eq_1]
  simp only [view_cases, run, End.next, view_pure]
/-- A body that never ends is no exception: no clause runs. -/
theorem try_never (fr : Frame) (body orelse : Block) (hs : Array H) (star : Bool) (w : World) (run : view (execBlock fr body) w = .never) :
    view (execTry fr body hs orelse star) w = .never := by
  rw [execTry.eq_1]
  simp only [view_cases, run, End.next]

/-- The exception that waits after a body that raised in `t`. -/
abbrev raised (t : World) : Value := (takeErr t).val
/-- The world where the clauses are looked through, after a body that raised in `t`: `raised t` has its traceback, and is the exception being handled. -/
abbrev handling (fr : Frame) (w : World) : World := after (enterHandler (raised w)) (after tracing.get (after (caughtAt fr (raised w)) (after takeErr w)))
/-- What was to be restored. -/
abbrev outer (fr : Frame) (w : World) : Value := (enterHandler (raised w) (after tracing.get (after (caughtAt fr (raised w)) (after takeErr w)))).val

/-- The world after the clauses, when `u` is where they ended: the exception that was handled before is again the one being handled, and the one that was caught is let go of. -/
abbrev handled (fr : Frame) (t u : World) : World := after (letEnd (raised t)) (after (leaveHandler (outer fr t)) u)

theorem view_try {α : Type} (x : M α) (h : Value → M α) (w : World) :
    view (tryCatch x h) w = (view x w).next (fun t => view (h (takeErr t).val) (takeErr t).state) .ok := view_tryCatch x h w

/-- The body raised, in the world `t`, and a clause has run to its end, in `u`: its outcome is that of the `try`. The clauses are looked through **from what `t` has become**:
nothing goes back to `w`, where the body began, so what the body wrote stays; and they are looked through once. -/
theorem try_caught (fr : Frame) (body orelse : Block) (hs : Array H) (w t u : World) (f : Flow) (run : view (execBlock fr body) w = .err t) (some : hs.isEmpty = false)
    (untraced : (tracing.get (after (caughtAt fr (raised t)) (after takeErr t))).val = false)
    (clause : view (execTry.handle fr hs (raised t) 0) (handling fr t) = .ok (.ok f) u) :
    view (execTry fr body hs orelse false) w = .ok f (handled fr t u) := by
  rw [execTry.eq_1]
  simp only [view_cases, run, End.next, some, Bool.false_eq_true, ↓reduceIte, view_bind, view_lift (caughtAt _ _), monHandled, view_lift tracing.get, untraced, view_pure,
    view_lift (enterHandler _), view_try, clause, view_lift (leaveHandler _), view_lift (letEnd _)]

/-- No clause took the exception, or one with a name raised another (`e2`): it leaves the `try`, and no clause sees it. -/
theorem try_passes (fr : Frame) (body orelse : Block) (hs : Array H) (w t u : World) (e2 : Value) (run : view (execBlock fr body) w = .err t) (some : hs.isEmpty = false)
    (untraced : (tracing.get (after (caughtAt fr (raised t)) (after takeErr t))).val = false)
    (clause : view (execTry.handle fr hs (raised t) 0) (handling fr t) = .ok (.error e2) u) (still : (tracing.get (handled fr t u)).val = false) :
    view (execTry fr body hs orelse false) w = .err (after (pendErr.set e2) (after (tbDone.set true) (after tracing.get (handled fr t u)))) := by
  rw [execTry.eq_1]
  simp only [view_cases, run, End.next, some, Bool.false_eq_true, ↓reduceIte, view_bind, view_lift (caughtAt _ _), monHandled, view_lift tracing.get, untraced, view_pure,
    view_lift (enterHandler _), view_try, clause, view_lift (leaveHandler _), view_lift (letEnd _), monReraise, still, rethrow, view_lift (tbDone.set _), view_throw]

/-- The clause raises, in `u` (its body, or the expression of its class): that exception leaves the `try`, once the frame is in its traceback, and no clause sees it. -/
theorem try_raises (fr : Frame) (body orelse : Block) (hs : Array H) (w t u : World) (run : view (execBlock fr body) w = .err t) (some : hs.isEmpty = false)
    (untraced : (tracing.get (after (caughtAt fr (raised t)) (after takeErr t))).val = false)
    (clause : view (execTry.handle fr hs (raised t) 0) (handling fr t) = .err u)
    (still : (tracing.get (handled fr t (after (caughtAt fr (raised u)) (after takeErr u)))).val = false) :
    view (execTry fr body hs orelse false) w =
      .err (after (pendErr.set (raised u)) (after (tbDone.set true) (after tracing.get (handled fr t (after (caughtAt fr (raised u)) (after takeErr u)))))) := by
  rw [execTry.eq_1]
  simp only [view_cases, run, End.next, some, Bool.false_eq_true, ↓reduceIte, view_bind, view_lift (caughtAt _ _), monHandled, view_lift tracing.get, untraced, view_pure,
    view_lift (enterHandler _), view_try, clause, view_lift (leaveHandler _), view_lift (letEnd _), monReraise, still, rethrow, view_lift (tbDone.set _), view_throw]

/-- The first test of `except T:`: an instance of `T` itself matches, and nothing else is looked at. -/
theorem matches_same (k a c : U) : excMatches (.obj (.cls k) a (.exc c)) (.cls k) = pure true := by
  unfold excMatches; simp
/-- `except T:` where `T` is the class of `e`, or one above it: the body of the clause runs, **once**, and those after it are not looked at. `match_`: the answer of `excMatches`
(`matches_same` gives it for the class itself). -/
theorem clause_hit (fr : Frame) (hs : Array H) (e ty : Value) (i p : Nat) (t : E) (b : Block) (h : i < hs.size) (at_ : hs[i] = .mk p (some t) none b) (w w1 w2 w3 w4 : World)
    (quiet : says attending w = .ok false w1) (type : view (eval fr t) (after (setPos p) w1) = .ok ty w2) (match_ : view (excMatches e ty) w2 = .ok true w3)
    (untraced : says tracing.get w3 = .ok false w4) :
    view (execTry.handle fr hs e i) w = (view (execBlock fr b) w4).next .err fun f u => .ok (.ok f) u := by
  rw [execTry.handle.eq_1]
  simp only [dite_eq_left h, at_, view_bind, quiet, type, match_, untraced, End.next, Bool.false_eq_true, ↓reduceIte, Bool.not_true, view_lift (setPos _), view_pure,
    map_eq_pure_bind]
/-- `except T:` for another class: the next clause is asked, and the body of this one does not run. -/
theorem clause_miss (fr : Frame) (hs : Array H) (e ty : Value) (i p : Nat) (t : E) (name : Option T) (b : Block) (h : i < hs.size) (at_ : hs[i] = .mk p (some t) name b)
    (w w1 w2 w3 w4 : World) (quiet : says attending w = .ok false w1) (type : view (eval fr t) (after (setPos p) w1) = .ok ty w2)
    (match_ : view (excMatches e ty) w2 = .ok false w3) (untraced : says tracing.get w3 = .ok false w4) :
    view (execTry.handle fr hs e i) w = view (execTry.handle fr hs e (i + 1)) w4 := by
  rw [execTry.handle.eq_1]
  simp only [dite_eq_left h, at_, view_bind, quiet, type, match_, untraced, End.next, Bool.false_eq_true, ↓reduceIte, Bool.not_false, view_lift (setPos _), view_pure]
/-- `except:` takes all. -/
theorem clause_all (fr : Frame) (hs : Array H) (e : Value) (i p : Nat) (b : Block) (h : i < hs.size) (at_ : hs[i] = .mk p none none b) (w w1 : World)
    (quiet : says attending w = .ok false w1) :
    view (execTry.handle fr hs e i) w = (view (execBlock fr b) (after (setPos p) w1)).next .err fun f u => .ok (.ok f) u := by
  rw [execTry.handle.eq_1]
  simp only [dite_eq_left h, at_, view_bind, quiet, End.next, Bool.false_eq_true, ↓reduceIte, Bool.not_true, view_lift (setPos _), view_pure, map_eq_pure_bind]
/-- `except T as x:` the variable has the exception while the body of the clause runs, once, and no value after it. -/
theorem clause_named (fr : Frame) (hs : Array H) (e ty : Value) (i p : Nat) (t : E) (x : T) (b : Block) (h : i < hs.size) (at_ : hs[i] = .mk p (some t) (some x) b)
    (w w1 w2 w3 w4 w5 w6 w7 : World) (f : Flow) (quiet : says attending w = .ok false w1) (type : view (eval fr t) (after (setPos p) w1) = .ok ty w2)
    (match_ : view (excMatches e ty) w2 = .ok true w3) (untraced : says tracing.get w3 = .ok false w4) (named : view (assign fr x e) w4 = .ok () w5)
    (run : view (execBlock fr b) w5 = .ok f w6) (gone : view (unbind fr (some x)) w6 = .ok () w7) :
    view (execTry.handle fr hs e i) w = .ok (.ok f) w7 := by
  rw [execTry.handle.eq_1]
  simp only [dite_eq_left h, at_, view_bind, quiet, type, match_, untraced, named, run, gone, End.next, Bool.false_eq_true, ↓reduceIte, Bool.not_true, view_lift (setPos _),
    view_pure, view_try, map_eq_pure_bind]
/-- No clause is left: the exception goes on. -/
theorem clause_none (fr : Frame) (hs : Array H) (e : Value) (i p : Nat) (h : ¬i < hs.size) (w w1 w2 : World) (untraced : says tracing.get w = .ok false w1)
    (place : says curPos.get w1 = .ok p w2) : view (execTry.handle fr hs e i) w = .ok (.error e) (after (leftAt fr p) w2) := by
  rw [execTry.handle.eq_1]
  simp only [dite_eq_right h, view_bind, untraced, place, End.next, Bool.false_eq_true, ↓reduceIte, view_lift (leftAt _ _), view_pure]

-- ------------------------------------------------------------
-- What a `try` keeps
-- ------------------------------------------------------------

/-- The end of a clause that has taken `e`, or of a `finally` that has run with it: the exception that was handled when it began, in a world of `From`, is put back, and `e` is let go of. `P` stays true.
Not of any value that could be put back: `leaveHandler` lets go of the exception that is handled, and the end of one that nothing told keeps may run a program. `In`: the worlds where `e` is
handled, as `P` in all but that; `P` itself, if it says nothing of which exception is handled. -/
structure Drops (e : Value) (From P : World → Prop) (In : World → Prop := P) : Prop where
  leave : ∀ w, From w → Leads In (leaveHandler (enterHandler e w).val) P
  let_go : Keeps P (letEnd e)
/-- What the interpreter does between the exception `e` and the body of the clause that takes it, and after that body: from `P` to `Q` by the object that the traceback gets
(`Unwinds`), and `Q` stays true, or `In` while `e` is handled (`Drops`). -/
structure Handles (fr : Frame) (e : Value) (P Q : World → Prop) (In : World → Prop := Q) : Prop extends Unwinds fr e P Q where
  enter : Leads Q (enterHandler e) In
  leave : ∀ w, Q w → Leads In (leaveHandler (enterHandler e w).val) Q
  let_go : Keeps Q (letEnd e)
theorem Handles.drops {fr : Frame} {e : Value} {P Q In : World → Prop} (h : Handles fr e P Q In) : Drops e Q Q In := ⟨h.leave, h.let_go⟩

/-- **What was written before the exception stays, and the clause runs once.** The body raised in `t`; once the exception is taken, `R` is true (a list has one more element…); the first clause takes
the exception, with a traceback (`R1`), and its body leads from `R1` to `R'`. Then the `try` ends as the clause does, and `R'` is true at its end. With `R` and `R'` that
count the runs of the clause (`n` and `n + 1`): it has run neither zero times nor twice. `I1` and `I'` are `R1` and `R'` while the exception is handled. The other clauses can be anything. -/
theorem try_once (fr : Frame) (body orelse b : Block) (hs : Array H) (p : Nat) (c : E) (f : Flow) (R R1 R' I1 I' : World → Prop) (any : 0 < hs.size) (first : hs[0] = .mk p (some c) none b)
    (steady : Still fr R1) (inside : Still fr I1)
    (w t : World) (handles : Handles fr (raised t) R R1 I1) (ends : Drops (raised t) R1 R' I') (run : view (execBlock fr body) w = .err t) (there : R (after takeErr t))
    (type : ∀ s, I1 s → ∃ ty t1 t2, view (eval fr c) s = .ok ty t1 ∧ view (excMatches (raised t) ty) t1 = .ok true t2 ∧ I1 t2)
    (clause : ∀ s, I1 s → ∃ u, view (execBlock fr b) s = .ok f u ∧ I' u) :
    ∃ u, view (execTry fr body hs orelse false) w = .ok f u ∧ R' u := by
  have r1 := handles.caught _ there
  have r2 : I1 (handling fr t) := handles.enter _ (steady.untraced_keeps _ r1)
  obtain ⟨ty, t1, t2, val, match_, r3⟩ := type _ (inside.pos_keeps p _ (inside.quiet_keeps _ r2))
  obtain ⟨u, last, ru⟩ := clause _ (inside.untraced_keeps _ r3)
  refine ⟨_, try_caught fr body orelse hs w t u f run ?_ (steady.untraced _ r1) ?_, ends.let_go _ (ends.leave _ (steady.untraced_keeps _ r1) _ ru)⟩
  · rw [Array.isEmpty_eq_false_iff]; intro e; simp [e] at any
  · rw [clause_hit fr hs (raised t) ty 0 p c b any first _ _ _ _ _ (says_of attending _ _ (inside.quiet _ r2)) val match_ (says_of tracing.get _ _ (inside.untraced _ r3)), last]
    rfl

/-- `x` gives a value, **which the world decides**: `B a t` tells of the value and of the world where it ends. A call that makes a new object gives another one each time; `∃ a, …` for all the
worlds of `A` at once would be false of it. -/
def Yields {α : Type} (A : World → Prop) (x : M α) (B : α → World → Prop) : Prop := ∀ w, A w → ∃ a t, view x w = .ok a t ∧ B a t

/-- `raise ex` in the worlds of `K`: `ex` has a value, `toExc` makes an exception of it, and `E x` is true of this exception `x` where it is raised. **Which one it is depends on the world**:
`ValueError("…")` makes a new object each time. `E` tells what is known of it (that it is new, its class, its text) besides what the world is after it (one object more was made), and the raising changes none of that. -/
structure Throws (fr : Frame) (ex : E) (K : World → Prop) (E : Value → World → Prop) : Prop where
  made : ∃ Y : Value → World → Prop, Yields K (eval fr ex) Y ∧ (∀ v p, Keeps (Y v) (setPos p)) ∧ ∀ v, Yields (Y v) (toExc v) E
  wait : ∀ x, Carries (E x) x
  /-- The context is what is handled there, and no other value: `x` keeps it, and ends with it. -/
  linked : ∀ x w, E x w → Keeps (E x) (setContext x (curExc.get w).val)
  handled : ∀ x, Keeps (E x) curExc.get

/-- `raise e`, by `Throws`. -/
theorem throws_raise {fr : Frame} {e : E} {K : World → Prop} {E : Value → World → Prop} (throws : Throws fr e K E) (place : Keeps K curPos.get) (w : World) (kw : K w) :
    ∃ x t, view (execB fr (.raise (some e) none)) w = .err (after (pendErr.set x) t) ∧ E x (after takeErr (after (pendErr.set x) t)) := by
  obtain ⟨Y, val, back, exc⟩ := throws.made
  obtain ⟨v, t2, two, y2⟩ := val _ (place _ kw)
  obtain ⟨x, t3, three, x3⟩ := exc v _ (back v (curPos.get w).val _ y2)
  exact ⟨x, _, raise_exc fr e _ v x _ _ _ _ _ _ (says_of curPos.get _ _ rfl) two three (says_of curExc.get _ _ rfl),
    throws.wait x _ (throws.linked x t3 x3 _ (throws.handled x _ x3))⟩

/-- A statement, then `raise e`: the block ends with an exception of which `E` tells, and what the statement wrote is there. -/
theorem write_then_raise (fr : Frame) (s : S) (e : E) (lines : Array Nat) (susp : Bool) (P R : World → Prop) (E : Value → World → Prop) (before : Still fr P) (then_ : Still fr R)
    (place : Keeps R curPos.get) (write : ∀ w, P w → ∃ t, view (execB fr s) w = .ok .next t ∧ R t) (throws : Throws fr e R E) (w : World) (start : P w) :
    ∃ x t, view (execBlock fr (.mk #[s, .raise (some e) none] lines susp)) w = .err (after (pendErr.set x) t) ∧ E x (after takeErr (after (pendErr.set x) t)) := by
  obtain ⟨t1, one, r1⟩ := write _ (before.pos_keeps lines[0]! _ (before.quiet_keeps _ start))
  obtain ⟨x, t, run, xt⟩ := throws_raise throws place _ (then_.pos_keeps lines[1]! _ (then_.quiet_keeps _ r1))
  refine ⟨x, t, ?_, xt⟩
  rw [execBlock.eq_1, block_next fr #[s, .raise (some e) none] lines susp 0 (by simp) w _ t1 (says_of attending _ _ (before.quiet _ start)) one]
  exact block_err fr #[s, .raise (some e) none] lines susp 1 (by simp) _ _ _ (says_of attending _ _ (then_.quiet _ r1)) run

/-- `P l`: the frame `fr` runs undisturbed, and the list `r` holds `l`. What the primitives do to that, and `push`, the law of `listPush` on a list of fewer than 131,072 items:
from that size on, `listPush` asks for memory and may be refused it. `Fit`: the values that this run may put there. Without these two bounds, one world where the list holds `l` would
give one with a list of any length, and no real memory has such a `P`. -/
structure Grows (fr : Frame) (r : U) (Fit : Value → Prop) (P : Array Value → World → Prop) : Prop where
  still : ∀ l, Still fr (P l)
  closed : ∀ l w, P l w → (listOpen.get w).val = false
  closed_keeps : ∀ l, Keeps (P l) listOpen.get
  calm : ∀ l w, P l w → (hailed w).val = false
  calm_keeps : ∀ l, Keeps (P l) hailed
  let_go : ∀ l, Keeps (P l) (letEnd .none)
  push : ∀ l v w, l.size < 0x20000 → Fit v → P l w → ∃ t, view (listPush r v) w = .ok () t ∧ P (l.push v) t

/-- The same where `P` says nothing of the depth. -/
structure Lists (fr : Frame) (r : U) (Fit : Value → Prop) (P : Array Value → World → Prop) : Prop extends Grows fr r Fit P where
  steady : ∀ l, Steady fr (P l)
  still := fun l => (steady l).toStill

/-- `o.append(e)` as a statement: `o`, then `e`, whose evaluation may change the list from `l` to `m` (`a.append(f(a))`), then one element more at the end of **what the list holds
then**. -/
theorem append_after (fr : Frame) (r : U) (Fit : Value → Prop) (P : Array Value → World → Prop) (lists : Grows fr r Fit P) (p q : Nat) (o e : E) (n : Nm)
    (v : Value) (l m : Array Value) (name : n.h = appendH) (short : m.size < 0x20000) (fits : Fit v)
    (recv : ∀ w, P l w → ∃ t, view (quick evalB fr o) w = .ok (.list r) t ∧ P l t) (arg : ∀ w, P l w → ∃ t, view (quick evalB fr e) w = .ok v t ∧ P m t) (w : World) (start : P l w) :
    ∃ t, view (execB fr (.expr (.meth p q o n #[e]))) w = .ok .next t ∧ P (m.push v) t := by
  obtain ⟨w1, one, p1⟩ := recv w start
  have p2 := (lists.still l).pos_keeps q _ p1
  have p3 := (lists.still l).quiet_keeps _ p2
  obtain ⟨w4, two, p4⟩ := arg _ (lists.closed_keeps l _ p3)
  obtain ⟨w5, three, p5⟩ := lists.push m v w4 short fits p4
  have p6 := lists.let_go _ _ p5
  refine ⟨_, expr_eq fr _ w w5 _ .none ?_ (says_of hailed _ _ (lists.calm _ _ p6)), lists.calm_keeps _ _ p6⟩
  rw [eval.eq_1, append_eq fr p q o e n w w1 _ _ w4 r v name one (says_of attending _ _ ((lists.still l).quiet _ p2)) (says_of listOpen.get _ _ (lists.closed l _ p3)) two, three]
  rfl
/-- The argument raises: nothing is appended. -/
theorem append_arg_err (fr : Frame) (r : U) (Fit : Value → Prop) (P : Array Value → World → Prop) (lists : Grows fr r Fit P) (p q : Nat) (o e : E) (n : Nm) (l : Array Value)
    (name : n.h = appendH) (w w1 u : World) (recv : view (quick evalB fr o) w = .ok (.list r) w1) (p1 : P l w1)
    (arg : view (quick evalB fr e) (after listOpen.get (after attending (after (setPos q) w1))) = .err u) : view (execB fr (.expr (.meth p q o n #[e]))) w = .err u := by
  have p2 := (lists.still l).pos_keeps q _ p1
  rw [execB.eq_def]
  simp only [view_bind]
  rw [eval.eq_1, evalB.eq_def]
  simp only [view_bind, recv, End.next, view_lift (setPos q), says_of attending _ _ ((lists.still l).quiet _ p2), name]
  simp [view_bind, says_of listOpen.get _ _ (lists.closed l _ ((lists.still l).quiet_keeps _ p2)), arg, End.next, -bind_pure_comp]
/-- One element more, at the end. -/
theorem append_stmt (fr : Frame) (r : U) (Fit : Value → Prop) (P : Array Value → World → Prop) (lists : Grows fr r Fit P) (p q : Nat) (o e : E) (n : Nm)
    (v : Value) (l : Array Value) (name : n.h = appendH) (short : l.size < 0x20000) (fits : Fit v)
    (recv : ∀ w, P l w → ∃ t, view (quick evalB fr o) w = .ok (.list r) t ∧ P l t) (arg : ∀ w, P l w → ∃ t, view (quick evalB fr e) w = .ok v t ∧ P l t) (w : World) (start : P l w) :
    ∃ t, view (execB fr (.expr (.meth p q o n #[e]))) w = .ok .next t ∧ P (l.push v) t := append_after fr r Fit P lists p q o e n v l l name short fits recv arg w start

/-- **A whole call.** For
```
def f(…):
    try:
        a.append(x)
        raise e
    except T:
        a.append(y)
        return z
```
`f(…)` gives the value of `z`, the depth is that of the caller, and the list `a`, which held `l` (at most 131,070 items), holds `l + [x, y]`: the write made before the exception
is there, and the clause has run once. `P n m`: the list holds `m`, and **at least `n` more objects can be made before something is due**: the exception is one, its traceback another; hence
`P 2` at the start. `X`: what is known of the exception, whichever it is. `z` is a constant. The clauses after the first, `else` and an empty `finally` can be anything. -/
theorem call_append_caught (r : U) (args : Array Value) (fr : Frame) (d : Nat) (a : U) (Fit : Value → Prop) (P : Nat → Array Value → World → Prop) (lists : ∀ n, Lists fr a Fit (P n))
    (l : Array Value) (short : l.size + 1 < 0x20000)
    (p1 q1 p2 q2 p : Nat) (o1 o2 ex ey e c : E) (n1 n2 : Nm) (x y z : Value) (X : Value → Prop) (hs : Array H) (orelse fin : Block) (l0 l1 l2 : Array Nat) (s0 s1 s2 : Bool)
    (code : fr.code.body = .mk #[.try_ (.mk #[.expr (.meth p1 q1 o1 n1 #[ex]), .raise (some e) none] l1 s1) hs orelse fin false] l0 s0)
    (any : 0 < hs.size) (first : hs[0] = .mk p (some c) none (.mk #[.expr (.meth p2 q2 o2 n2 #[ey]), .ret (.const z)] l2 s2)) (bare : fin.size = 0)
    (name1 : n1.h = appendH) (name2 : n2.h = appendH) (fits1 : Fit x) (fits2 : Fit y)
    -- the expressions: their values, and that they leave the list alone
    (recv1 : ∀ n m w, P n m w → ∃ t, view (quick evalB fr o1) w = .ok (.list a) t ∧ P n m t) (recv2 : ∀ n m w, P n m w → ∃ t, view (quick evalB fr o2) w = .ok (.list a) t ∧ P n m t)
    (arg1 : ∀ n m w, P n m w → ∃ t, view (quick evalB fr ex) w = .ok x t ∧ P n m t) (arg2 : ∀ n m w, P n m w → ∃ t, view (quick evalB fr ey) w = .ok y t ∧ P n m t)
    (type : ∀ exc, X exc → ∀ n m w, P n m w → ∃ ty t1 t2, view (eval fr c) w = .ok ty t1 ∧ view (excMatches exc ty) t1 = .ok true t2 ∧ P n m t2)
    -- the runtime: exceptions
    (throws : ∀ n m, Throws fr e (P (n + 1) m) fun exc t => X exc ∧ P n m t) (handles : ∀ exc, X exc → ∀ n m, Handles fr exc (P (n + 1) m) (P n m))
    (drops : ∀ exc, X exc → ∀ m m', Drops exc (P 0 m) (P 0 m'))
    (place : ∀ n m, Keeps (P n m) curPos.get)
    (taken : ∀ e w, (takeErr (after (pendErr.set e) w)).val = e)
    -- the call
    (w w1 w2 : World) (usual : says (usualCall r args #[] tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P 2 l w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val)
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) (R : Array Value → World → Prop) (calm : ∀ m, Leaves fr fun w => Reads depth d w ∧ R m w)
    (held : ∀ n m w, P n m w → R m w) (still : ∀ m, Keeps (R m) attending) (back : ∀ m, Keeps (R m) (setPosPrim depth.ref d)) :
    ∃ u, view (callFunc r args #[]) w = .ok z u ∧ Reads depth d u ∧ R ((l.push x).push y) u := by
  refine call_body r args #[] fr d z (P 2 l) (P 0 ((l.push x).push y)) _ ((lists 2).steady l) ((lists 0).steady _) w w1 w2 usual opened start deep room (fun s ps => ?_) written (calm _) (still _) (back _)
  have first_ := ((lists 2).steady l).pos_keeps l0[0]! _ (((lists 2).steady l).quiet_keeps _ ps)
  obtain ⟨exc, t, body, is, pt⟩ := write_then_raise fr (.expr (.meth p1 q1 o1 n1 #[ex])) e l1 s1 (P 2 l) (P 2 (l.push x)) _ ((lists 2).still l) ((lists 2).still _) (place 2 _)
    (append_stmt fr a Fit (P 2) (lists 2).toGrows p1 q1 o1 ex n1 x l name1 (by omega) fits1 (recv1 2 l) (arg1 2 l)) (throws 1 _) _ first_
  obtain ⟨u, run, pu⟩ := try_once fr _ orelse _ hs p c (.ret z) (P 1 (l.push x)) (P 0 (l.push x)) (P 0 ((l.push x).push y)) (P 0 (l.push x)) (P 0 ((l.push x).push y)) any first ((lists 0).still _) ((lists 0).still _) _ _
    (by rw [raised, taken]; exact handles _ is 0 _) (by rw [raised, taken]; exact drops _ is _ _) body pt
    (by rw [raised, taken]; exact type _ is 0 _) (fun s ps => by
      have st := (lists 0).steady (l.push x)
      have st' := (lists 0).steady ((l.push x).push y)
      obtain ⟨t, one, pt⟩ := append_stmt fr a Fit (P 0) (lists 0).toGrows p2 q2 o2 ey n2 y _ name2 (by simpa using short) fits2 (recv2 _ _) (arg2 _ _) _ (st.pos_keeps l2[0]! _ (st.quiet_keeps _ ps))
      have p3 := st'.pos_keeps l2[1]! _ (st'.quiet_keeps _ pt)
      refine ⟨_, ?_, st'.quiet_keeps _ p3⟩
      rw [execBlock.eq_1, block_next fr #[.expr (.meth p2 q2 o2 n2 #[ey]), .ret (.const z)] l2 s2 0 (by simp) s _ t (says_of attending _ _ (st.quiet _ ps)) one]
      exact block_ret fr #[.expr (.meth p2 q2 o2 n2 #[ey]), .ret (.const z)] l2 s2 1 (by simp) _ _ _ z (says_of attending _ _ (st'.quiet _ pt))
        (ret_eq fr _ _ _ _ z (quick_const fr z _) (says_of attending _ _ (st'.quiet _ p3))))
  refine ⟨u, ?_, pu, held _ _ _ pu⟩
  rw [code]
  exact body_left fr _ l0 s0 0 (by simp) s _ u z (by simp) (says_of attending _ _ (((lists 2).steady l).quiet _ ps)) (by
    show view (execB fr (.try_ _ hs orelse fin false)) _ = _
    rw [try_eq fr _ orelse fin hs false bare]; exact run)

end LeanPython.VM.Kernel
