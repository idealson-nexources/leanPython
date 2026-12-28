/- Theorems about the evaluator that runs: `try … finally`, on every way out of what stands before it, and two whole calls with a `finally` that writes. After `KernelLoop.lean`;
nothing of the program imports this file. `docs/kernel.md` says what they rest on. -/
import LeanPython.VM.KernelLoop
set_option autoImplicit false

namespace LeanPython.VM.Kernel
open M

-- ------------------------------------------------------------
-- `finally`, step by step
-- ------------------------------------------------------------

/-- The body, a clause or `else` ended without an exception, in `t`, by `f`: its end, `return`, `break` or `continue`. Then the block of `finally` runs from `t`, once. If it runs to its end the
statement ends by `f`; else (it returns, breaks, raises…) as this block does, and `f` is dropped. A jump is one that a debugger asks for (`f_lineno`). -/
theorem finally_left (fr : Frame) (body orelse fin : Block) (hs : Array H) (star : Bool) (f : Flow) (w t : World) (some : (fin.size == 0) = false) (goes : ∀ l, f ≠ .jump l)
    (run : view (execTry fr body hs orelse star) w = .ok f t) :
    view (execB fr (.try_ body hs orelse fin star)) w = (view (execBlock fr fin) t).next .err fun | .next, u => .ok f u | g, u => .ok g u := by
  rw [execB.eq_def]
  simp only
  rw [execRare.eq_def]
  simp only [some, Bool.false_eq_true, ↓reduceIte, view_bind, view_try, map_eq_pure_bind, run, End.next, view_pure]
  cases f <;> first | exact absurd rfl (goes _) | skip
  all_goals
    generalize view (execBlock fr fin) t = r
    rcases r with _ | u | ⟨g, u⟩ <;> try rfl
    cases g <;> simp only [view_pure]

/-- The world after the block of `finally`, when `u` is where it ended: the exception that was handled before is again the one being handled. -/
abbrev unhandled (fr : Frame) (t u : World) : World := after (leaveHandler (outer fr t)) u

section
variable (fr : Frame) (body orelse fin : Block) (hs : Array H) (star : Bool) (w t u : World) (some : (fin.size == 0) = false)
  (run : view (execTry fr body hs orelse star) w = .err t) (untraced : (tracing.get (after (caughtAt fr (raised t)) (after takeErr t))).val = false)
include some run untraced

/-- They raised, in `t` (the body when no clause took it, a clause, `else`): the block of `finally` runs from what `t` has become, once, with that exception as the one being handled.
It runs to its end, in `u`: the same exception goes on. -/
theorem finally_passes (last : view (execBlock fr fin) (handling fr t) = .ok .next u) (still : (tracing.get (unhandled fr t u)).val = false) :
    view (execB fr (.try_ body hs orelse fin star)) w =
      .err (after (pendErr.set (raised t)) (after (tbDone.set true) (after (leftAt fr (lastPos fin)) (after tracing.get (unhandled fr t u))))) := by
  rw [execB.eq_def]
  simp only
  rw [execRare.eq_def]
  simp only [some, Bool.false_eq_true, ↓reduceIte, view_bind, view_try, map_eq_pure_bind, run, End.next, view_pure, view_lift (caughtAt _ _), monHandled, view_lift tracing.get, untraced,
    view_lift (enterHandler _), last, view_lift (leaveHandler _), monReraise, still, view_lift (leftAt _ _), rethrow, view_lift (tbDone.set _), view_throw]
/-- It returns, breaks or continues: the exception is dropped. -/
theorem finally_drops (g : Flow) (goes : g ≠ .next) (last : view (execBlock fr fin) (handling fr t) = .ok g u) :
    view (execB fr (.try_ body hs orelse fin star)) w = .ok g (after (letEnd (raised t)) (unhandled fr t u)) := by
  rw [execB.eq_def]
  simp only
  rw [execRare.eq_def]
  simp only [some, Bool.false_eq_true, ↓reduceIte, view_bind, view_try, map_eq_pure_bind, run, End.next, view_pure, view_lift (caughtAt _ _), monHandled, view_lift tracing.get, untraced,
    view_lift (enterHandler _), last, view_lift (leaveHandler _)]
  cases g <;> first | exact absurd rfl goes | rw [view_lift (letEnd _)]
/-- It raises, in `u`: that exception goes on, and not the first. -/
theorem finally_replaces (last : view (execBlock fr fin) (handling fr t) = .err u)
    (still : (tracing.get (unhandled fr t (after (caughtAt fr (raised u)) (after takeErr u)))).val = false) :
    view (execB fr (.try_ body hs orelse fin star)) w =
      .err (after (pendErr.set (raised u)) (after (tbDone.set true) (after tracing.get (unhandled fr t (after (caughtAt fr (raised u)) (after takeErr u)))))) := by
  rw [execB.eq_def]
  simp only
  rw [execRare.eq_def]
  simp only [some, Bool.false_eq_true, ↓reduceIte, view_bind, view_try, map_eq_pure_bind, run, End.next, view_pure, view_lift (caughtAt _ _), monHandled, view_lift tracing.get, untraced,
    view_lift (enterHandler _), last, view_lift (leaveHandler _), monReraise, still, rethrow, view_lift (tbDone.set _), view_throw]
end
/-- What never ends is no way out: `finally` does not run. -/
theorem finally_never (fr : Frame) (body orelse fin : Block) (hs : Array H) (star : Bool) (w : World) (some : (fin.size == 0) = false)
    (run : view (execTry fr body hs orelse star) w = .never) : view (execB fr (.try_ body hs orelse fin star)) w = .never := by
  rw [execB.eq_def]
  simp only
  rw [execRare.eq_def]
  simp only [some, Bool.false_eq_true, ↓reduceIte, view_bind, view_try, map_eq_pure_bind, run, End.next]

-- ------------------------------------------------------------
-- Every way out, followed with `A` and `B`
-- ------------------------------------------------------------

/-- From every world where `A` is true, `x` ends by raising `e`, in a world where `B` is true and `e` waits. -/
def Raises {α : Type} (A : World → Prop) (x : M α) (e : Value) (B : World → Prop) : Prop := ∀ w, A w → ∃ t, view x w = .err t ∧ raised t = e ∧ B t
/-- It ends, by a value or by an exception. -/
def Ends {α : Type} (A : World → Prop) (x : M α) (o : Except Value α) (B : World → Prop) : Prop :=
  match o with | .ok a => Does A x a B | .error e => Raises A x e B

/-- `pendErr` gives back what was just put there. -/
abbrev Waits : Prop := ∀ e w, (takeErr (after (pendErr.set e) w)).val = e

/-- What `raise`, the end of a clause and the end of `finally` do with `e` besides: `P` stays true. -/
structure Passes (fr : Frame) (e : Value) (P : World → Prop) : Prop extends Handles fr e P where
  mark : ∀ p, Keeps P (leftAt fr p)
  done : Keeps P (tbDone.set true)

section
variable {fr : Frame} {A B C : World → Prop}

/-- A statement of a block that runs to its end, then the others. -/
theorem ends_step {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {o : Except Value Flow} (h : i < ss.size) (still : Still fr A) (one : Does A (execB fr ss[i]) .next B)
    (rest : Ends B (execFrom fr (.mk ss lines susp) (i + 1)) o C) : Ends A (execFrom fr (.mk ss lines susp) i) o C := by
  cases o with
  | ok f => exact does_step h still one rest
  | error e =>
    intro w aw; obtain ⟨t, run, bt⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw)); obtain ⟨u, more, cu⟩ := rest t bt
    exact ⟨u, (block_next fr ss lines susp i h w _ t (says_of attending _ _ (still.quiet _ aw)) run).trans more, cu⟩
/-- One that leaves the block (`return`, `break`, `continue`, an exception): those after it do not run. -/
theorem ends_here {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {o : Except Value Flow} (h : i < ss.size) (still : Still fr A) (on : o ≠ .ok .next)
    (goes : ∀ l, o ≠ .ok (.jump l)) (one : Ends A (execB fr ss[i]) o B) : Ends A (execFrom fr (.mk ss lines susp) i) o B := by
  cases o with
  | ok f =>
    intro w aw; obtain ⟨t, run, bt⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw))
    refine ⟨t, ?_, bt⟩
    rw [block_eq fr ss lines susp i h w _ (says_of attending _ _ (still.quiet _ aw)), run]
    cases f <;> first | exact absurd rfl on | exact absurd rfl (goes _) | rfl
  | error e =>
    intro w aw; obtain ⟨t, run, bt⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw))
    exact ⟨t, block_err fr ss lines susp i h w _ t (says_of attending _ _ (still.quiet _ aw)) run, bt⟩
theorem ends_block {b : Block} {o : Except Value Flow} (run : Ends A (execFrom fr b 0) o B) : Ends A (execBlock fr b) o B := by rw [execBlock.eq_1]; exact run

/-- What a statement of the body of a function does by leaving it: a value, or an exception. -/
theorem body_ends {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {o : Except Value Value} (h : i < ss.size) (still : Still fr A) (other : ∀ e, ss[i] ≠ .ret e)
    (one : Ends A (execB fr ss[i]) (o.map .ret) B) : Ends A (bodyFrom fr (.mk ss lines susp) i) o B := by
  cases o with
  | ok v =>
    intro w aw; obtain ⟨t, run, bt⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw))
    exact ⟨t, body_left fr ss lines susp i h w _ t v other (says_of attending _ _ (still.quiet _ aw)) run, bt⟩
  | error e =>
    intro w aw; obtain ⟨t, run, bt⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw))
    exact ⟨t, body_err fr ss lines susp i h w _ t other (says_of attending _ _ (still.quiet _ aw)) run, bt⟩

/-- `raise e`, where `x` is the exception made of the value of `e`. -/
theorem raises_raise {e : E} {v x : Value} (taken : Waits) (place : Keeps A curPos.get) (val : Does A (eval fr e) v B) (back : ∀ p, Keeps B (setPos p)) (exc : Does B (toExc v) x C)
    (handled : Keeps C curExc.get) (linked : ∀ c, Keeps C (setContext x c)) (wait : Keeps C (pendErr.set x)) : Raises A (execB fr (.raise (some e) none)) x C := by
  intro w aw
  obtain ⟨t, two, bt⟩ := val _ (place _ aw)
  obtain ⟨u, three, cu⟩ := exc _ (back (curPos.get w).val _ bt)
  exact ⟨_, raise_exc fr e _ v x _ _ _ _ _ _ (says_of curPos.get _ _ rfl) two three (says_of curExc.get _ _ rfl), taken _ _, wait _ (linked (curExc.get u).val _ (handled _ cu))⟩

-- The ways out of what stands before `finally` (`execTry`).

/-- The body leaves by `return`, `break` or `continue`. -/
theorem try_left {body orelse : Block} {hs : Array H} {star : Bool} {f : Flow} (on : f ≠ .next) (run : Does A (execBlock fr body) f B) :
    Does A (execTry fr body hs orelse star) f B := by
  intro w aw; obtain ⟨t, one, bt⟩ := run w aw
  refine ⟨t, ?_, bt⟩
  rw [execTry.eq_1]
  simp only [view_cases, one, End.next, view_pure]
/-- It runs to its end: then `else` says. -/
theorem try_through {body orelse : Block} {hs : Array H} {star : Bool} {o : Except Value Flow} (run : Does A (execBlock fr body) .next B) (more : Ends B (execBlock fr orelse) o C) :
    Ends A (execTry fr body hs orelse star) o C := by
  cases o with
  | ok f => intro w aw; obtain ⟨t, one, bt⟩ := run w aw; obtain ⟨u, two, cu⟩ := more t bt; exact ⟨u, (try_next fr body orelse hs star w t one).trans two, cu⟩
  | error e => intro w aw; obtain ⟨t, one, bt⟩ := run w aw; obtain ⟨u, two, cu⟩ := more t bt; exact ⟨u, (try_next fr body orelse hs star w t one).trans two, cu⟩
/-- It raises, and there is no clause (`try … finally`). -/
theorem try_bare {body orelse : Block} {star : Bool} {e : Value} (taken : Waits) (unwinds : Unwinds fr e B) (run : Raises A (execBlock fr body) e B) :
    Raises A (execTry fr body #[] orelse star) e B := by
  intro w aw; obtain ⟨t, one, is, bt⟩ := run w aw
  refine ⟨after (pendErr.set (raised t)) (after takeErr t), ?_, by rw [raised, taken, is], is ▸ unwinds.wait _ (unwinds.take _ bt)⟩
  rw [execTry.eq_1]
  simp only [view_cases, one, End.next, Array.isEmpty_empty, ↓reduceIte, view_bind, view_throw]
/-- It raises, the first clause takes it, and the body of the clause says: it may end, leave, or **raise** `e2`. -/
theorem try_clause {body orelse b : Block} {hs : Array H} {p : Nat} {c : E} {e : Value} {o : Except Value Flow} (taken : Waits) (any : 0 < hs.size)
    (first : hs[0] = .mk p (some c) none b) (still : Still fr B) (still' : Still fr C) (into : Handles fr e B) (out : Handles fr e C)
    (then_ : ∀ e2, o = .error e2 → Passes fr e2 C) (run : Raises A (execBlock fr body) e B)
    (type : ∀ s, B s → ∃ ty t1 t2, view (eval fr c) s = .ok ty t1 ∧ view (excMatches e ty) t1 = .ok true t2 ∧ B t2) (clause : Ends B (execBlock fr b) o C) :
    Ends A (execTry fr body hs orelse false) o C := by
  have nonempty : hs.isEmpty = false := by rw [Array.isEmpty_eq_false_iff]; intro e; simp [e] at any
  cases o with
  | ok f =>
    intro w aw; obtain ⟨t, one, rfl, bt⟩ := run w aw
    exact try_once fr body orelse b hs p c f B C any first still w t into out one bt type clause
  | error e2 =>
    intro w aw; obtain ⟨t, one, rfl, bt⟩ := run w aw
    have r1 := into.caught _ (into.take _ bt)
    have r2 : B (handling fr t) := into.enter _ (still.untraced_keeps _ r1)
    obtain ⟨ty, t1, t2, val, match_, r3⟩ := type _ (still.pos_keeps p _ (still.quiet_keeps _ r2))
    obtain ⟨u, last, rfl, cu⟩ := clause _ (still.untraced_keeps _ r3)
    have on := then_ _ rfl
    have c1 := out.let_go _ (out.leave (outer fr t) _ (on.caught _ (on.take _ cu)))
    refine ⟨_, try_raises fr body orelse hs w t u one nonempty (still.untraced _ r1) ?_ (still'.untraced _ c1), taken _ _, on.wait _ (on.done _ (still'.untraced_keeps _ c1))⟩
    rw [clause_hit fr hs (raised t) ty 0 p c b any first _ _ _ _ _ (says_of attending _ _ (still.quiet _ r2)) val match_ (says_of tracing.get _ _ (still.untraced _ r3)), last]
    rfl

/-- How the statement ends, when what stands before `finally` ended by `o` and the block of `finally` by `last`: by `o` if this block runs to its end, else as this block. -/
def after_finally (o last : Except Value Flow) : Except Value Flow := match last with | .ok .next => o | _ => last

/-- **`try … finally`, on every way out.** What stands before `finally` (the body, the clauses, `else`) leads from `A` to `B` and ends by `o`: its end, `return`, `break`, `continue`, or an
exception, from the body or from a clause. Then the block of `finally` runs **once, from `B`**: what was written before is there. It leads to `C`, which is true at the end of the statement.
With `B` and `C` that count its runs (`n` and `n + 1`): it has run neither zero times nor twice. -/
theorem finally_runs {body orelse fin : Block} {hs : Array H} {star : Bool} {o last : Except Value Flow} (taken : Waits) (some : (fin.size == 0) = false) (goes : ∀ l, o ≠ .ok (.jump l))
    (still : Still fr B) (still' : Still fr C) (into : ∀ e, o = .error e → Handles fr e B) (out : ∀ e, (o = .error e ∨ last = .error e) → Passes fr e C)
    (first : Ends A (execTry fr body hs orelse star) o B) (block : Ends B (execBlock fr fin) last C) :
    Ends A (execB fr (.try_ body hs orelse fin star)) (after_finally o last) C := by
  cases o with
  | ok f =>
    have goes' : ∀ l, f ≠ .jump l := fun l h => goes l (h ▸ rfl)
    cases last with
    | ok g =>
      have all : ∀ w, A w → ∃ u, view (execB fr (.try_ body hs orelse fin star)) w = .ok (match g with | .next => f | g => g) u ∧ C u := by
        intro w aw; obtain ⟨t, one, bt⟩ := first w aw; obtain ⟨u, two, cu⟩ := block t bt
        refine ⟨u, ?_, cu⟩
        rw [finally_left fr body orelse fin hs star f w t some goes' one, two]; cases g <;> rfl
      cases g <;> exact all
    | error e =>
      intro w aw; obtain ⟨t, one, bt⟩ := first w aw; obtain ⟨u, two, cu⟩ := block t bt
      exact ⟨u, by rw [finally_left fr body orelse fin hs star f w t some goes' one, two]; rfl, cu⟩
  | error e =>
    have h := into e rfl
    have h' := out e (.inl rfl)
    have start : ∀ w, A w → ∃ t, view (execTry fr body hs orelse star) w = .err t ∧ raised t = e ∧ (tracing.get (after (caughtAt fr (raised t)) (after takeErr t))).val = false ∧
        B (handling fr t) := by
      intro w aw; obtain ⟨t, one, rfl, bt⟩ := first w aw
      have r1 := h.caught _ (h.take _ bt)
      exact ⟨t, one, rfl, still.untraced _ r1, h.enter _ (still.untraced_keeps _ r1)⟩
    cases last with
    | ok g =>
      by_cases on : g = .next
      · subst on
        intro w aw; obtain ⟨t, one, rfl, no, bt⟩ := start w aw; obtain ⟨u, two, cu⟩ := block _ bt
        have c1 := h'.leave (outer fr t) _ cu
        exact ⟨_, finally_passes fr body orelse fin hs star w t u some one no two (still'.untraced _ c1), taken _ _,
          h'.wait _ (h'.done _ (h'.mark _ _ (still'.untraced_keeps _ c1)))⟩
      · have all : Does A (execB fr (.try_ body hs orelse fin star)) g C := by
          intro w aw; obtain ⟨t, one, rfl, no, bt⟩ := start w aw; obtain ⟨u, two, cu⟩ := block _ bt
          exact ⟨_, finally_drops fr body orelse fin hs star w t u some one no g on two, h'.let_go _ (h'.leave _ _ cu)⟩
        cases g <;> first | exact absurd rfl on | exact all
    | error e2 =>
      intro w aw; obtain ⟨t, one, rfl, no, bt⟩ := start w aw; obtain ⟨u, two, rfl, cu⟩ := block _ bt
      have k := out _ (.inr rfl)
      have c1 := h'.leave (outer fr t) _ (k.caught _ (k.take _ cu))
      exact ⟨_, finally_replaces fr body orelse fin hs star w t u some one no two (still'.untraced _ c1), taken _ _, k.wait _ (k.done _ (still'.untraced_keeps _ c1))⟩
end

-- ------------------------------------------------------------
-- Whole calls with `finally`
-- ------------------------------------------------------------

/-- **`return` in the body, with a `finally` that writes.** For
```
def f(…):
    try:
        a.append(x)
        return z
    finally:
        a.append(y)
```
`f(…)` gives the value of `z`, and the list `a`, which held `l`, holds `l + [x, y]`: the block of `finally` has run, once, after the write of the body. -/
theorem call_finally_return (r : U) (args : Array Value) (fr : Frame) (d : Nat) (a : U) (Fit : Value → Prop) (P : Array Value → World → Prop) (lists : Lists fr a Fit P)
    (l : Array Value) (short : l.size + 1 < 0x20000)
    (p1 q1 p2 q2 : Nat) (o1 o2 ex ey : E) (n1 n2 : Nm) (x y z : Value) (orelse : Block) (l0 l1 l2 : Array Nat) (s0 s1 s2 : Bool)
    (code : fr.code.body = .mk #[.try_ (.mk #[.expr (.meth p1 q1 o1 n1 #[ex]), .ret (.const z)] l1 s1) #[] orelse (.mk #[.expr (.meth p2 q2 o2 n2 #[ey])] l2 s2) false] l0 s0)
    (name1 : n1.h = appendH) (name2 : n2.h = appendH) (fits1 : Fit x) (fits2 : Fit y)
    (recv1 : ∀ m, Does (P m) (quick evalB fr o1) (.list a) (P m)) (recv2 : ∀ m, Does (P m) (quick evalB fr o2) (.list a) (P m))
    (arg1 : ∀ m, Does (P m) (quick evalB fr ex) x (P m)) (arg2 : ∀ m, Does (P m) (quick evalB fr ey) y (P m)) (taken : Waits)
    (w w1 w2 : World) (usual : says (usualCall r args #[] tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P l w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val)
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) (calm : Leaves fr (Reads depth d)) (R : Array Value → World → Prop) (held : ∀ m w, P m w → R m w)
    (look : ∀ m, Keeps (R m) attending) (back : ∀ m, Keeps (R m) (setPosPrim depth.ref d)) (kept : ∀ m, Leaves fr (R m)) :
    ∃ u, view (callFunc r args #[]) w = .ok z u ∧ Reads depth d u ∧ R ((l.push x).push y) u := by
  refine call_body r args #[] fr d z (P l) (P ((l.push x).push y)) _ (lists.steady l) (lists.steady _) w w1 w2 usual opened start deep room (fun s ps => ?_) written calm (look _) (back _) (kept _)
  have body : Does (P l) (execBlock fr (.mk #[.expr (.meth p1 q1 o1 n1 #[ex]), .ret (.const z)] l1 s1)) (.ret z) (P (l.push x)) :=
    ends_block (o := .ok (.ret z)) (ends_step (by simp) (lists.still l) (append_stmt fr a Fit P lists.toGrows p1 q1 o1 ex n1 x l name1 (by omega) fits1 (recv1 l) (arg1 l))
      (ends_here (by simp) (lists.still _) (by simp) (by simp) (does_ret (lists.still _) (does_const z))))
  have last : Does (P (l.push x)) (execBlock fr (.mk #[.expr (.meth p2 q2 o2 n2 #[ey])] l2 s2)) .next (P ((l.push x).push y)) :=
    ends_block (o := .ok .next) (does_only (lists.still _) (by simp)
      (append_stmt fr a Fit P lists.toGrows p2 q2 o2 ey n2 y _ name2 (by simpa using short) fits2 (recv2 _) (arg2 _)))
  have all := finally_runs (o := .ok (.ret z)) (last := .ok .next) (hs := #[]) (star := false) (orelse := orelse) taken rfl (by simp) (lists.still _) (lists.still _) (by simp) (by simp)
    (try_left (by simp) body) last
  rw [code]
  obtain ⟨u, run, pu⟩ := body_ends (ss := #[.try_ _ #[] orelse _ false]) (lines := l0) (susp := s0) (i := 0) (o := .ok z) (by simp) (lists.still l) (fun _ => nofun) all s ps
  exact ⟨u, run, pu, held _ _ pu⟩

/-- **An exception raised in the handler, with a `finally` that writes.** For
```
def f(…):
    try:
        a.append(x)
        raise e1
    except T:
        raise e2
    finally:
        a.append(y)
```
`f(…)` raises the exception of `e2`, and the list `a`, which held `l`, holds `l + [x, y]`: the write made before the first exception is there, the block of `finally` has run, once, after it. -/
theorem call_finally_raise (r : U) (args : Array Value) (fr : Frame) (d : Nat) (a : U) (Fit : Value → Prop) (P : Array Value → World → Prop) (lists : Lists fr a Fit P)
    (l : Array Value) (short : l.size + 1 < 0x20000)
    (p1 q1 p2 q2 p : Nat) (o1 o2 ex ey e1 e2 c : E) (n1 n2 : Nm) (x y v1 v2 exc1 exc2 : Value) (hs : Array H) (orelse : Block) (l0 l1 l2 l3 : Array Nat) (s0 s1 s2 s3 : Bool)
    (code : fr.code.body = .mk #[.try_ (.mk #[.expr (.meth p1 q1 o1 n1 #[ex]), .raise (some e1) none] l1 s1) hs orelse (.mk #[.expr (.meth p2 q2 o2 n2 #[ey])] l2 s2) false] l0 s0)
    (any : 0 < hs.size) (first : hs[0] = .mk p (some c) none (.mk #[.raise (some e2) none] l3 s3))
    (name1 : n1.h = appendH) (name2 : n2.h = appendH) (fits1 : Fit x) (fits2 : Fit y)
    (recv1 : ∀ m, Does (P m) (quick evalB fr o1) (.list a) (P m)) (recv2 : ∀ m, Does (P m) (quick evalB fr o2) (.list a) (P m))
    (arg1 : ∀ m, Does (P m) (quick evalB fr ex) x (P m)) (arg2 : ∀ m, Does (P m) (quick evalB fr ey) y (P m))
    (val1 : ∀ m, Does (P m) (eval fr e1) v1 (P m)) (val2 : ∀ m, Does (P m) (eval fr e2) v2 (P m))
    (is1 : ∀ m, Does (P m) (toExc v1) exc1 (P m)) (is2 : ∀ m, Does (P m) (toExc v2) exc2 (P m))
    (type : ∀ m w, P m w → ∃ ty t1 t2, view (eval fr c) w = .ok ty t1 ∧ view (excMatches exc1 ty) t1 = .ok true t2 ∧ P m t2)
    (passes1 : ∀ m, Passes fr exc1 (P m)) (passes2 : ∀ m, Passes fr exc2 (P m)) (linked1 : ∀ m c, Keeps (P m) (setContext exc1 c)) (linked2 : ∀ m c, Keeps (P m) (setContext exc2 c))
    (place : ∀ m, Keeps (P m) curPos.get) (handled : ∀ m, Keeps (P m) curExc.get) (taken : Waits)
    (w w1 w2 : World) (usual : says (usualCall r args #[] tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P l w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val) (alone : ∀ m w, P m w → (traceErr.get (thrown fr d w)).val = none)
    (written : ∀ w, Reads depth d (after (depth.set d) w)) (calm : Leaves fr (Reads depth d)) (R : Array Value → World → Prop) (held : ∀ m w, P m w → R m w)
    (look : ∀ m, Keeps (R m) tracing.get) (back : ∀ m, Keeps (R m) (depth.set d)) (kept : ∀ m, Leaves fr (R m)) :
    ∃ u, view (callFunc r args #[]) w = .err u ∧ raised u = exc2 ∧ Reads depth d u ∧ R ((l.push x).push y) u := by
  have body : Raises (P l) (execBlock fr (.mk #[.expr (.meth p1 q1 o1 n1 #[ex]), .raise (some e1) none] l1 s1)) exc1 (P (l.push x)) :=
    ends_block (o := .error exc1) (ends_step (by simp) (lists.still l) (append_stmt fr a Fit P lists.toGrows p1 q1 o1 ex n1 x l name1 (by omega) fits1 (recv1 l) (arg1 l))
      (ends_here (by simp) (lists.still _) (by simp) (by simp)
        (raises_raise taken (place _) (val1 _) (lists.still _).pos_keeps (is1 _) (handled _) (linked1 _) (passes1 _).wait)))
  have clause : Raises (P (l.push x)) (execBlock fr (.mk #[.raise (some e2) none] l3 s3)) exc2 (P (l.push x)) :=
    ends_block (o := .error exc2) (ends_here (by simp) (lists.still _) (by simp) (by simp)
      (raises_raise taken (place _) (val2 _) (lists.still _).pos_keeps (is2 _) (handled _) (linked2 _) (passes2 _).wait))
  have last : Does (P (l.push x)) (execBlock fr (.mk #[.expr (.meth p2 q2 o2 n2 #[ey])] l2 s2)) .next (P ((l.push x).push y)) :=
    ends_block (o := .ok .next) (does_only (lists.still _) (by simp)
      (append_stmt fr a Fit P lists.toGrows p2 q2 o2 ey n2 y _ name2 (by simpa using short) fits2 (recv2 _) (arg2 _)))
  have all := finally_runs (o := .error exc2) (last := .ok .next) (orelse := orelse) taken rfl (by simp) (lists.still _) (lists.still _)
    (fun e h => by cases h; exact (passes2 _).toHandles) (fun e h => by rcases h with h | h <;> cases h; exact passes2 _)
    (try_clause (o := .error exc2) taken any first (lists.still _) (lists.still _) (passes1 _).toHandles (passes1 _).toHandles (fun e h => by cases h; exact passes2 _) body (type _) clause) last
  have p5 := (lists.steady l).enter_keeps _ ((lists.steady l).depth_keeps (d + 1) _ ((lists.steady l).limit_keeps _ ((lists.steady l).deep_keeps _ start)))
  obtain ⟨t, run, is, pt⟩ := body_ends (ss := #[.try_ _ hs orelse _ false]) (lines := l0) (susp := s0) (i := 0) (o := .error exc2) (by simp) (lists.still l) (fun _ => nofun) all _
    ((lists.still l).untraced_keeps _ p5)
  have pc := (passes2 _).caught _ ((passes2 _).take _ pt)
  obtain ⟨u, run, deep', ru⟩ := call_in_err r args #[] fr d exc2 (P l) _ _ (lists.still l) (lists.still _) w w1 w2 usual opened deep room t p5 (by rw [code]; exact run) is pc (held _ _ pc)
    (alone _) written calm (look _) (back _) (kept _)
  exact ⟨_, run, taken _ _, deep', ru⟩

end LeanPython.VM.Kernel
