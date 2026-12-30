/- Theorems about the evaluator that runs: the loops over a `range` and over a list, by an invariant, with their end; and a whole call with a loop. After `KernelInt.lean`; nothing of
the program imports this file. `docs/kernel.md` says what they rest on. -/
import LeanPython.VM.KernelInt
set_option autoImplicit false

namespace LeanPython.VM.Kernel
open M

-- ------------------------------------------------------------
-- `for i in range(…)`
-- ------------------------------------------------------------

/-- The ways to leave a loop before its end: `break`, `return`, an exception, a body that never ends. -/
def Stops : End Flow → Prop | .never | .err _ | .ok .brk _ | .ok (.ret _) _ => True | _ => False

theorem range_end (fr : Frame) (p i : Nat) (body : Block) (x step : Int) (w w1 : World) (quiet : says attending w = .ok false w1) :
    view (rangeLoop fr p (.loc i) body x step 0) w = .ok .next w1 := by
  rw [rangeLoop.eq_def]
  simp only [view_bind, quiet, End.next, Bool.false_eq_true, ↓reduceIte, view_pure]
/-- One turn whose body runs to its end, or to a `continue`: the variable, the body, then the other turns. -/
theorem range_goes (fr : Frame) (p i : Nat) (body : Block) (x step : Int) (n : Nat) (f : Flow) (w w1 w2 t t1 : World) (quiet : says attending w = .ok false w1)
    (put : view (setInt fr i x) w1 = .ok () w2) (run : view (execFrom fr body 0) w2 = .ok f t) (goes : f = .next ∨ f = .cont) (still : says attending t = .ok false t1) :
    view (rangeLoop fr p (.loc i) body x step (n + 1)) w = view (rangeLoop fr p (.loc i) body (x + step) step n) (after (setPos p) t1) := by
  rw [rangeLoop.eq_def]
  rcases goes with rfl | rfl <;> simp only [view_bind, quiet, put, run, still, End.next, Bool.false_eq_true, ↓reduceIte, view_lift (setPos p)]
private theorem next_stops (r : End Flow) (k : Flow → World → End Flow) (stops : Stops r) (brk : ∀ t, k .brk t = .ok .brk t) (ret : ∀ v t, k (.ret v) t = .ok (.ret v) t) :
    r.next .err k = r := by
  rcases r with _ | t | ⟨f, t⟩ <;> try rfl
  cases f <;> first | exact stops.elim | exact brk t | exact ret _ t
/-- One whose body leaves the loop: its outcome is that of the loop, and the other turns do not run. -/
theorem range_stops (fr : Frame) (p i : Nat) (body : Block) (x step : Int) (n : Nat) (w w1 w2 : World) (r : End Flow) (quiet : says attending w = .ok false w1)
    (put : view (setInt fr i x) w1 = .ok () w2) (run : view (execFrom fr body 0) w2 = r) (stops : Stops r) :
    view (rangeLoop fr p (.loc i) body x step (n + 1)) w = r := by
  rw [rangeLoop.eq_def]
  simp only [view_bind, quiet, put, run, show ∀ (a : Bool) (u : World) (g : World → End Flow) (k : Bool → World → End Flow), (End.ok a u).next g k = k a u from fun _ _ _ _ => rfl,
    show ∀ (a : Unit) (u : World) (g : World → End Flow) (k : Unit → World → End Flow), (End.ok a u).next g k = k a u from fun _ _ _ _ => rfl, Bool.false_eq_true, ↓reduceIte]
  exact next_stops _ _ stops (fun t => view_pure _ t) (fun v t => view_pure _ t)

/-- **The rule of the loop that runs, for a body that may leave it.** `I k`: the invariant, before the turn number `k`; `J k`: the same once the variable has the value of that
turn, `x + k * step`. Each turn either goes on, and leads to `I (k + 1)`, or stops the loop with an outcome of which `Q` is true. Then the loop has made its `n` turns and `I n` is
true, or it has stopped with an outcome of which `Q` is true. If `Q` refuses `never`, the body ends each time, and so does the loop; if it allows it, this is partial correctness.
By induction on `n`: `n = 0` is a loop whose body does not run. -/
theorem range_rule_any (fr : Frame) (p i : Nat) (body : Block) (step : Int) (Q : End Flow → Prop) (n : Nat) : ∀ (x : Int) (I J : Nat → World → Prop), (∀ k, k ≤ n → Still fr (I k)) →
    (∀ k, k < n → Does (I k) (setInt fr i (x + k * step)) () (J k)) →
    (∀ k, k < n → ∀ s, J k s → (∃ f t, view (execFrom fr body 0) s = .ok f t ∧ (f = .next ∨ f = .cont) ∧ I (k + 1) t) ∨
      (∃ r, view (execFrom fr body 0) s = r ∧ Stops r ∧ Q r)) →
    ∀ w, I 0 w → (∃ u, view (rangeLoop fr p (.loc i) body x step n) w = .ok .next u ∧ I n u) ∨ Q (view (rangeLoop fr p (.loc i) body x step n) w) := by
  induction n with
  | zero =>
    intro x I J steady _ _ w iw
    exact .inl ⟨_, range_end fr p i body x step w _ (says_of attending _ _ ((steady 0 (by omega)).quiet _ iw)), (steady 0 (by omega)).quiet_keeps _ iw⟩
  | succ n ih =>
    intro x I J steady bind turn w iw
    have s0 := steady 0 (by omega)
    obtain ⟨t, put, jt⟩ := bind 0 (by omega) _ (s0.quiet_keeps _ iw)
    rw [show x + ((0 : Nat) : Int) * step = x by simp] at put
    have quiet := says_of attending _ _ (s0.quiet _ iw)
    rcases turn 0 (by omega) t jt with ⟨f, u, run, goes, iu⟩ | ⟨r, run, stops, q⟩
    · have s1 := steady 1 (by omega)
      rw [range_goes fr p i body x step n f w _ t u _ quiet put run goes (says_of attending _ _ (s1.quiet _ iu))]
      exact ih (x + step) (fun k => I (k + 1)) (fun k => J (k + 1)) (fun k h => steady (k + 1) (by omega)) (fun k h => by
        have := bind (k + 1) (by omega)
        rwa [show x + ((k + 1 : Nat) : Int) * step = x + step + (k : Int) * step by rw [Int.natCast_add, Int.add_mul]; simp; omega] at this)
        (fun k h => turn (k + 1) (by omega)) _ (s1.pos_keeps p _ (s1.quiet_keeps _ iu))
    · rw [range_stops fr p i body x step n w _ t r quiet put run stops]
      exact .inr q

/-- **The rule of `for i in range(…)` with an invariant.** The body, in each turn, ends without leaving the loop (`continue` included) and leads from `J k` to `I (k + 1)`: then the
loop **ends**, after exactly `n` turns, with `I n`. -/
theorem range_rule {fr : Frame} {p i : Nat} {body : Block} {x step : Int} {n : Nat} {I J : Nat → World → Prop} (steady : ∀ k, k ≤ n → Still fr (I k))
    (bind : ∀ k, k < n → Does (I k) (setInt fr i (x + k * step)) () (J k)) (turn : ∀ k, k < n → Does (J k) (execFrom fr body 0) .next (I (k + 1))) :
    Does (I 0) (rangeLoop fr p (.loc i) body x step n) .next (I n) := fun w iw =>
  (range_rule_any fr p i body step (fun _ => False) n x I J steady bind (fun k h s js => by
    obtain ⟨t, run, it⟩ := turn k h s js; exact .inl ⟨_, t, run, .inl rfl, it⟩) w iw).resolve_right id

/-- How many turns: for `range(n)`, `n`, and none if `n` is negative. -/
theorem rangeLen_one (n : Int) : rangeLen 0 n 1 = n.toNat := by simp [rangeLen]

/-- **`for i in it: body else: orelse`** when `it` gives a `range`: no iterator is made, the loop is `rangeLoop`. It ends by itself: `else` runs. -/
theorem does_for_range {fr : Frame} {A B C D : World → Prop} {p : Nat} {t : T} {it : E} {body orelse : Block} {a b s : Int} {f : Flow}
    (iter : Does A (eval fr it) (.range a b s) B) (loop : Does B (rangeLoop fr p t body a s (rangeLen a b s)) .next C) (last : Does C (execFrom fr orelse 0) f D) :
    Does A (execB fr (.for_ p t it body orelse)) f D := by
  intro w aw; obtain ⟨t1, one, b1⟩ := iter w aw; obtain ⟨t2, two, c2⟩ := loop t1 b1; obtain ⟨u, three, du⟩ := last t2 c2
  refine ⟨u, ?_, du⟩
  rw [execB.eq_def]
  simp only [view_bind, one, two, End.next, three]
/-- It ends by `break`: `else` does not run. -/
theorem does_for_break {fr : Frame} {A B C : World → Prop} {p : Nat} {t : T} {it : E} {body orelse : Block} {a b s : Int}
    (iter : Does A (eval fr it) (.range a b s) B) (loop : Does B (rangeLoop fr p t body a s (rangeLen a b s)) .brk C) : Does A (execB fr (.for_ p t it body orelse)) .next C := by
  intro w aw; obtain ⟨t1, one, b1⟩ := iter w aw; obtain ⟨t2, two, c2⟩ := loop t1 b1
  refine ⟨t2, ?_, c2⟩
  rw [execB.eq_def]
  simp only [view_bind, one, two, End.next, view_pure]
/-- And by `return`. -/
theorem does_for_return {fr : Frame} {A B C : World → Prop} {p : Nat} {t : T} {it : E} {body orelse : Block} {a b s : Int} {v : Value}
    (iter : Does A (eval fr it) (.range a b s) B) (loop : Does B (rangeLoop fr p t body a s (rangeLen a b s)) (.ret v) C) : Does A (execB fr (.for_ p t it body orelse)) (.ret v) C := by
  intro w aw; obtain ⟨t1, one, b1⟩ := iter w aw; obtain ⟨t2, two, c2⟩ := loop t1 b1
  refine ⟨t2, ?_, c2⟩
  rw [execB.eq_def]
  simp only [view_bind, one, two, End.next, view_pure]

-- ------------------------------------------------------------
-- `for x in l`, for a list
-- ------------------------------------------------------------

/-- **The rule of a loop over a list.** No iterator is made either: `listLoop` reads the list again at each turn, so `held` asks that it still is `xs` (a body that appends to it
is not of this rule, and may never end). The loop ends after `xs.size` turns. By induction on what is left. -/
theorem list_rule {fr : Frame} {p i : Nat} {body : Block} {l : U} {xs : Array Value} {I J : Nat → World → Prop} (steady : ∀ k, k ≤ xs.size → Still fr (I k))
    (held : ∀ k s, I k s → (rdList l s).val = xs) (held_keeps : ∀ k, Keeps (I k) (rdList l))
    (bind : ∀ k (h : k < xs.size), Does (I k) (setLoc fr i xs[k]) () (J k)) (turn : ∀ k, k < xs.size → Does (J k) (execFrom fr body 0) .next (I (k + 1))) :
    ∀ (m k : Nat), k + m = xs.size → Does (I k) (listLoop fr p (.loc i) body l k) .next (I xs.size) := by
  intro m
  induction m with
  | zero =>
    intro k e w iw
    have s0 := steady k (by omega)
    have i1 := s0.pos_keeps p _ iw
    have i2 := held_keeps k _ i1
    obtain rfl : k = xs.size := by omega
    refine ⟨_, ?_, s0.quiet_keeps _ i2⟩
    rw [listLoop.eq_def]
    simp only [view_bind, view_lift (setPos p), view_lift (rdList l), held _ _ i1, End.next, Nat.lt_irrefl, not_false_eq_true, getElem?_neg, says_of attending _ _ (s0.quiet _ i2),
      Bool.false_eq_true, ↓reduceIte, view_pure]
  | succ m ih =>
    intro k e w iw
    have h : k < xs.size := by omega
    have s0 := steady k (by omega)
    have i1 := s0.pos_keeps p _ iw
    have i2 := held_keeps k _ i1
    obtain ⟨t, put, jt⟩ := bind k h _ (s0.quiet_keeps _ i2)
    obtain ⟨u, run, iu⟩ := turn k h t jt
    have s1 := steady (k + 1) (by omega)
    obtain ⟨z, rest, iz⟩ := ih (k + 1) (by omega) _ (s1.quiet_keeps _ iu)
    refine ⟨z, ?_, iz⟩
    rw [listLoop.eq_def]
    simp only [view_bind, view_lift (setPos p), view_lift (rdList l), held _ _ i1, End.next, h, getElem?_pos, says_of attending _ _ (s0.quiet _ i2), says_of attending _ _ (s1.quiet _ iu),
      Bool.false_eq_true, ↓reduceIte, put, run, rest]
/-- One turn whose body runs to its end, or to a `continue`; `v`: the item that stands at `k` when the turn begins. -/
theorem list_goes (fr : Frame) (p i : Nat) (body : Block) (l : U) (k : Nat) (v : Value) (f : Flow) (w w1 w2 t t1 : World) (item : (rdList l (after (setPos p) w)).val[k]? = some v)
    (quiet : says attending (after (rdList l) (after (setPos p) w)) = .ok false w1) (put : view (setLoc fr i v) w1 = .ok () w2) (run : view (execFrom fr body 0) w2 = .ok f t) (goes : f = .next ∨ f = .cont)
    (still : says attending t = .ok false t1) : view (listLoop fr p (.loc i) body l k) w = view (listLoop fr p (.loc i) body l (k + 1)) t1 := by
  rw [listLoop.eq_def]
  rcases goes with rfl | rfl <;> simp only [view_bind, view_lift (setPos p), view_lift (rdList l), item, quiet, put, run, still, End.next, Bool.false_eq_true, ↓reduceIte]
/-- One whose body leaves the loop, by `break`, `return` or an exception: its outcome is that of the loop. -/
theorem list_stops (fr : Frame) (p i : Nat) (body : Block) (l : U) (k : Nat) (v : Value) (w w1 w2 : World) (r : End Flow) (item : (rdList l (after (setPos p) w)).val[k]? = some v)
    (quiet : says attending (after (rdList l) (after (setPos p) w)) = .ok false w1) (put : view (setLoc fr i v) w1 = .ok () w2) (run : view (execFrom fr body 0) w2 = r) (stops : Stops r) :
    view (listLoop fr p (.loc i) body l k) w = r := by
  rw [listLoop.eq_def]
  simp only [view_bind, view_lift (setPos p), view_lift (rdList l), item, quiet, put, run, show ∀ (a : Bool) (u : World) (g : World → End Flow) (k : Bool → World → End Flow), (End.ok a u).next g k = k a u from fun _ _ _ _ => rfl,
    show ∀ (a : Unit) (u : World) (g : World → End Flow) (k : Unit → World → End Flow), (End.ok a u).next g k = k a u from fun _ _ _ _ => rfl,
    show ∀ (a : Array Value) (u : World) (g : World → End Flow) (k : Array Value → World → End Flow), (End.ok a u).next g k = k a u from fun _ _ _ _ => rfl, Bool.false_eq_true, ↓reduceIte]
  exact next_stops _ _ stops (fun t => view_pure _ t) (fun v t => view_pure _ t)
/-- **The rule of `for x in l` for a body that may change the list, and may leave the loop.** `L k`: what the list holds before the turn `k`, where the loop reads it again; `n`: the first number of turns that is not
below the length that the list has then. So a body that makes the list longer makes the loop longer, and one that adds an item in each turn has no such `n`. `Q`: as in `range_rule_any`. -/
theorem list_rule_any {fr : Frame} {p i : Nat} {body : Block} {l : U} (Q : End Flow → Prop) {n : Nat} {L : Nat → Array Value} {I J : Nat → World → Prop} (steady : ∀ k, k ≤ n → Still fr (I k))
    (held : ∀ k s, I k s → (rdList l s).val = L k) (held_keeps : ∀ k, Keeps (I k) (rdList l)) (more : ∀ k, k < n → k < (L k).size) (last : (L n).size ≤ n)
    (bind : ∀ k (h : k < n), Does (I k) (setLoc fr i ((L k)[k]'(more k h))) () (J k))
    (turn : ∀ k, k < n → ∀ s, J k s → (∃ f t, view (execFrom fr body 0) s = .ok f t ∧ (f = .next ∨ f = .cont) ∧ I (k + 1) t) ∨ (∃ r, view (execFrom fr body 0) s = r ∧ Stops r ∧ Q r)) :
    ∀ m k, k + m = n → ∀ w, I k w → (∃ u, view (listLoop fr p (.loc i) body l k) w = .ok .next u ∧ I n u) ∨ Q (view (listLoop fr p (.loc i) body l k) w) := by
  intro m
  induction m with
  | zero =>
    intro k e w iw
    obtain rfl : k = n := by omega
    have s0 := steady k (by omega)
    have i1 := s0.pos_keeps p _ iw
    have i2 := held_keeps k _ i1
    have none_ : (L k)[k]? = none := by simp [last]
    refine .inl ⟨_, ?_, s0.quiet_keeps _ i2⟩
    rw [listLoop.eq_def]
    simp only [view_bind, view_lift (setPos p), view_lift (rdList l), held _ _ i1, End.next, none_, says_of attending _ _ (s0.quiet _ i2), Bool.false_eq_true, ↓reduceIte, view_pure]
  | succ m ih =>
    intro k e w iw
    have h : k < n := by omega
    have s0 := steady k (by omega)
    have i1 := s0.pos_keeps p _ iw
    have i2 := held_keeps k _ i1
    have item : (rdList l (after (setPos p) w)).val[k]? = some ((L k)[k]'(more k h)) := by rw [held _ _ i1]; simp [more k h]
    have quiet := says_of attending _ _ (s0.quiet _ i2)
    obtain ⟨t, put, jt⟩ := bind k h _ (s0.quiet_keeps _ i2)
    rcases turn k h t jt with ⟨f, u, run, goes, iu⟩ | ⟨r, run, stops, q⟩
    · have s1 := steady (k + 1) (by omega)
      rw [list_goes fr p i body l k _ f w _ t u _ item quiet put run goes (says_of attending _ _ (s1.quiet _ iu))]
      exact ih (k + 1) (by omega) _ (s1.quiet_keeps _ iu)
    · rw [list_stops fr p i body l k _ w _ t r item quiet put run stops]
      exact .inr q
/-- The same for a body that leaves no turn early but by `continue`: the loop ends, after `n` turns. -/
theorem list_rule_changed {fr : Frame} {p i : Nat} {body : Block} {l : U} {n : Nat} {L : Nat → Array Value} {I J : Nat → World → Prop} (steady : ∀ k, k ≤ n → Still fr (I k))
    (held : ∀ k s, I k s → (rdList l s).val = L k) (held_keeps : ∀ k, Keeps (I k) (rdList l)) (more : ∀ k, k < n → k < (L k).size) (last : (L n).size ≤ n)
    (bind : ∀ k (h : k < n), Does (I k) (setLoc fr i ((L k)[k]'(more k h))) () (J k)) (turn : ∀ k, k < n → ∃ f, (f = .next ∨ f = .cont) ∧ Does (J k) (execFrom fr body 0) f (I (k + 1))) :
    Does (I 0) (listLoop fr p (.loc i) body l 0) .next (I n) := fun w iw =>
  (list_rule_any (fun _ => False) steady held held_keeps more last bind (fun k h s js => by
    obtain ⟨f, goes, does⟩ := turn k h; obtain ⟨t, run, it⟩ := does s js; exact .inl ⟨f, t, run, goes, it⟩) n 0 (by omega) w iw).resolve_right id
theorem does_for_list {fr : Frame} {A B C D : World → Prop} {p i : Nat} {it : E} {body orelse : Block} {l : U} {f : Flow} (plain : onlyStarred it = false)
    (iter : Does A (eval fr it) (.list l) B) (loop : Does B (listLoop fr p (.loc i) body l 0) .next C) (last : Does C (execFrom fr orelse 0) f D) :
    Does A (execB fr (.for_ p (.loc i) it body orelse)) f D := by
  intro w aw; obtain ⟨t1, one, b1⟩ := iter w aw; obtain ⟨t2, two, c2⟩ := loop t1 b1; obtain ⟨u, three, du⟩ := last t2 c2
  refine ⟨u, ?_, du⟩
  rw [execB.eq_def]
  simp only [view_bind, one, plain, Bool.false_eq_true, ↓reduceIte, two, End.next, three]

/-- The loop over a list ends by `break`: `else` does not run. -/
theorem does_for_list_break {fr : Frame} {A B C : World → Prop} {p i : Nat} {it : E} {body orelse : Block} {l : U} (plain : onlyStarred it = false)
    (iter : Does A (eval fr it) (.list l) B) (loop : Does B (listLoop fr p (.loc i) body l 0) .brk C) : Does A (execB fr (.for_ p (.loc i) it body orelse)) .next C := by
  intro w aw; obtain ⟨t1, one, b1⟩ := iter w aw; obtain ⟨t2, two, c2⟩ := loop t1 b1
  refine ⟨t2, ?_, c2⟩
  rw [execB.eq_def]
  simp only [view_bind, one, plain, Bool.false_eq_true, ↓reduceIte, two, End.next, view_pure]
/-- And by `return`. -/
theorem does_for_list_return {fr : Frame} {A B C : World → Prop} {p i : Nat} {it : E} {body orelse : Block} {l : U} {v : Value} (plain : onlyStarred it = false)
    (iter : Does A (eval fr it) (.list l) B) (loop : Does B (listLoop fr p (.loc i) body l 0) (.ret v) C) : Does A (execB fr (.for_ p (.loc i) it body orelse)) (.ret v) C := by
  intro w aw; obtain ⟨t1, one, b1⟩ := iter w aw; obtain ⟨t2, two, c2⟩ := loop t1 b1
  refine ⟨t2, ?_, c2⟩
  rw [execB.eq_def]
  simp only [view_bind, one, plain, Bool.false_eq_true, ↓reduceIte, two, End.next, view_pure]

-- ------------------------------------------------------------
-- A loop from the call to the value
-- ------------------------------------------------------------

/-- **For any integers `x` and `n`** and
```
def weighted(x):
    if x < 0:
        x = -x
    total = 0
    for i in range(n):
        total += x
    return total
```
where `n` is a constant: `weighted(x)` **ends**, gives `n * |x|`, 0 if `n` is not positive, and the depth is that of the
caller. The loop is never unrolled: before the turn `k`, `total` is `k * |x|`, and `i` is what the turn before has left. `iter`: `range(n)` gives the range
(`call_weighted`, in `KernelCalls.lean`, follows that call too). `positive`, `turns`, `sums`: the values that the variables take are among those that the run may hold (`Slots`). -/
theorem weighted_over (r : U) (fr : Frame) (d : Nat) (x n : Int) (Fit : Value → Prop) (P : Vars → World → Prop) (slots : Slots fr Fit P)
    (size : fr.code.info.slotNames.size = 3) (positive : Fit (.int x.natAbs)) (turns : ∀ k : Nat, k < n.toNat → Fit (.int k))
    (sums : ∀ k : Nat, k ≤ n.toNat → Fit (.int (k * x.natAbs)))
    (p1 p2 p3 q1 q2 q3 q4 back : Nat) (nx nt : String) (it : E) (l0 l1 l2 l3 l4 : Array Nat) (s0 s1 s2 s3 s4 : Bool)
    (code : fr.code.body = .mk #[
      .ite (.cmp p1 (.loc 0 nx q1) #[(.lt, .const (.int 0))]) (.mk #[.assign #[.loc 0] (.un p2 .uSub (.loc 0 nx q2))] l1 s1) (.mk #[] l2 s2),
      .assign #[.loc 1] (.const (.int 0)),
      .for_ p3 (.loc 2) it (.mk #[.aug (.loc 1) .add (.loc 0 nx q3) back] l3 s3) (.mk #[] l4 s4),
      .ret (.loc 1 nt q4)] l0 s0)
    (iter : ∀ σ, Does (P σ) (eval fr it) (.range 0 n 1) (P σ))
    (w w1 w2 : World) (usual : says (usualCall r #[.int x] #[] tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r #[.int x] curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P (.of #[.int x]) w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val)
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) {R : World → Prop} (held : ∀ σ w, P σ w → R w)
    (look : Keeps R attending) (home : Keeps R (setPosPrim depth.ref d)) (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    ∃ u, view (callFunc r #[.int x] #[]) w = .ok (.int (n.toNat * x.natAbs)) u ∧ Reads depth d u ∧ R u := by
  have st (σ) := (slots.steady σ).toStill
  -- the three variables
  let at_ (a b c : Value) : Vars := fun | 0 => a | 1 => b | 2 => c | _ => .unbound
  have set0 (a b c v) : (at_ a b c).set 0 v = at_ v b c := by funext j; rcases j with _ | _ | _ | j <;> rfl
  have set1 (a b c v) : (at_ a b c).set 1 v = at_ a v c := by funext j; rcases j with _ | _ | _ | j <;> rfl
  have set2 (a b c v) : (at_ a b c).set 2 v = at_ a b v := by funext j; rcases j with _ | _ | _ | j <;> rfl
  have init : Vars.of #[.int x] = at_ (.int x) .unbound .unbound := by funext j; rcases j with _ | _ | _ | j <;> simp [Vars.of, at_]
  let y : Int := x.natAbs
  have absolute : Does (P (at_ (.int x) .unbound .unbound)) (execB fr (.ite (.cmp p1 (.loc 0 nx q1) #[(.lt, .const (.int 0))])
      (.mk #[.assign #[.loc 0] (.un p2 .uSub (.loc 0 nx q2))] l1 s1) (.mk #[] l2 s2))) .next (P (at_ (.int y) .unbound .unbound)) := by
    refine does_if (st _) (does_cmp rfl (does_loc slots.toLocals (by omega) (by simp [at_])) (does_const _)) ?_
    by_cases neg : x < 0
    · simp only [intTest, neg, decide_true, ↓reduceIte]
      refine does_only (st _) (by simp) (does_assign (B := P (at_ (.int x) .unbound .unbound)) (by simp) (st _)
        (does_neg (st _) (does_loc_eval slots.toLocals (i := 0) (by omega) (by simp [at_]))) ?_)
      rw [show y = -x by omega]
      have put := does_setLoc slots.toLocals (σ := at_ (.int x) .unbound .unbound) (i := 0) (.int (-x)) (by omega) rfl (by rw [show -x = (x.natAbs : Int) by omega]; exact positive)
      rw [set0] at put
      exact put
    · simp only [intTest, neg, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show y = x by omega]
      exact does_end (by simp)
  let I (k : Nat) : World → Prop := P (at_ (.int y) (.int (k * y)) (if k = 0 then .unbound else .int (k - 1 : Int)))
  have loop : Does (I 0) (rangeLoop fr p3 (.loc 2) (.mk #[.aug (.loc 1) .add (.loc 0 nx q3) back] l3 s3) 0 1 n.toNat) .next (I n.toNat) := by
    refine range_rule (J := fun k => P (at_ (.int y) (.int (k * y)) (.int k))) (fun k _ => st _) (fun k _ => ?_) (fun k _ => ?_)
    · rw [show (0 : Int) + k * 1 = k by omega, ← set2 _ _ (if k = 0 then .unbound else .int (k - 1 : Int))]
      exact does_setInt slots.toLocals _ (by omega) (by show light (if k = 0 then .unbound else .int (k - 1 : Int)) = true; split <;> rfl) (turns k ‹_›)
    · refine does_only (st _) (by simp) (does_aug slots.toLocals (by omega) (.inl rfl) rfl (does_loc slots.toLocals (by omega) (by simp [at_])) ?_)
      have next : I (k + 1) = P ((at_ (.int y) (.int (k * y)) (.int k)).set 1 (.int (intArith .add (k * y) y))) := by
        simp only [I, set1, intArith]
        rw [show ((k + 1 : Nat) : Int) * y = k * y + y by rw [Int.natCast_add, Int.add_mul]; simp]
        simp
      rw [next]
      refine does_setInt slots.toLocals _ (by omega) rfl ?_
      rw [show intArith .add (k * y) y = ((k + 1 : Nat) : Int) * y by rw [intArith, Int.natCast_add, Int.add_mul]; simp]
      exact sums (k + 1) (by omega)
  have body : Does (P (.of #[.int x])) (bodyFrom fr fr.code.body 0) (.int (n.toNat * y)) (I n.toNat) := by
    rw [code, init]
    refine does_body (by simp) (st _) (fun e h => by cases h) absolute (does_body (B := I 0) (by simp) (st _) (fun e h => by cases h) ?_
      (does_body (by simp) (st _) (fun e h => by cases h) ?_ (does_return (by simp) rfl (st _) (st _) (does_loc slots.toLocals (i := 1)
        (σ := at_ (.int y) (.int (n.toNat * y)) (if n.toNat = 0 then .unbound else .int (n.toNat - 1 : Int))) (by omega) (by simp [at_])))))
    · refine does_assign (by simp) (st _) (does_const _) ?_
      have zero : I 0 = P ((at_ (.int y) .unbound .unbound).set 1 (.int 0)) := by simp [I, set1]
      rw [zero]
      exact does_setLoc slots.toLocals _ (by omega) rfl (by simpa using sums 0 (by omega))
    · exact does_for_range (iter _) (by rw [rangeLen_one]; exact loop) (does_end (by simp))
  exact call_does r _ #[] fr d _ _ _ (slots.steady _) (slots.steady _) w w1 w2 usual opened start deep room body written (held _) look home calm

end LeanPython.VM.Kernel
