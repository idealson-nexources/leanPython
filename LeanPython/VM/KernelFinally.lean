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

/-- From every world where `A` is true, `x` ends by raising `e`, in a world where `e` waits, and `B` is true once it is taken (`Carries`). -/
def Raises {α : Type} (A : World → Prop) (x : M α) (e : Value) (B : World → Prop) : Prop := ∀ w, A w → ∃ t, view x w = .err t ∧ raised t = e ∧ B (after takeErr t)
/-- It ends, by a value or by an exception. -/
def Ends {α : Type} (A : World → Prop) (x : M α) (o : Except Value α) (B : World → Prop) : Prop :=
  match o with | .ok a => Does A x a B | .error e => Raises A x e B

/-- From every world where `A` is true, `x` ends by raising **some exception, which this world decides**, in a world where `E` is true of it, once it is taken. `Raises A x e B` is
`Raised A x fun e' t => e' = e ∧ B t`: the same exception from every world of `A`, which is so of one that was there before, and of none that the program makes. -/
def Raised {α : Type} (A : World → Prop) (x : M α) (E : Value → World → Prop) : Prop := ∀ w, A w → ∃ t, view x w = .err t ∧ E (raised t) (after takeErr t)
/-- It ends: by the value `a`, if there is one, in a world where `B` is true; else by an exception of which `E` tells. -/
abbrev Goes {α : Type} (A : World → Prop) (x : M α) (o : Option α) (B : World → Prop) (E : Value → World → Prop) : Prop :=
  match o with | some a => Does A x a B | none => Raised A x E
theorem raises_iff {α : Type} {A B : World → Prop} {x : M α} {e : Value} : Raises A x e B ↔ Raised A x fun e' t => e' = e ∧ B t := Iff.rfl

/-- `pendErr` gives back what was just put there. -/
abbrev Waits : Prop := ∀ e w, (takeErr (after (pendErr.set e) w)).val = e

/-- What `raise`, the end of a clause and the end of `finally` do with `e` besides, once it has its traceback: `Q` stays true. -/
structure Passes (fr : Frame) (e : Value) (P Q : World → Prop) (In : World → Prop := Q) : Prop extends Handles fr e P Q In where
  mark : ∀ p, Keeps Q (leftAt fr p)
  done : Keeps Q (tbDone.set true)
  wait : Carries Q e

/-- What is known of an exception once and for all (its class, that it is new) goes beside what the worlds are: `fun e t => X e ∧ P t` is an `E`, by these four. -/
theorem Keeps.told {α : Type} {P : World → Prop} {x : BaseIO α} {q : Prop} (h : q → Keeps P x) : Keeps (fun t => q ∧ P t) x := fun w k => ⟨k.1, h k.1 w k.2⟩
theorem Leads.told {α : Type} {P Q : World → Prop} {x : BaseIO α} {q : Prop} (h : q → Leads P x Q) : Leads (fun t => q ∧ P t) x fun t => q ∧ Q t := fun w k => ⟨k.1, h k.1 w k.2⟩
theorem Carries.told {P : World → Prop} {e : Value} {q : Prop} (h : q → Carries P e) : Carries (fun t => q ∧ P t) e := fun w k => ⟨k.1, h k.1 w k.2⟩
theorem Still.told {fr : Frame} {P : World → Prop} (s : Still fr P) (q : Prop) : Still fr fun t => q ∧ P t :=
  ⟨fun w h => s.quiet w h.2, fun w h => s.untraced w h.2, fun w h => s.plain w h.2, .told fun _ => s.quiet_keeps, .told fun _ => s.untraced_keeps, .told fun _ => s.plain_keeps,
    fun p => .told fun _ => s.pos_keeps p⟩
theorem Unwinds.told {fr : Frame} {e : Value} {P Q : World → Prop} {q : Prop} (h : q → Unwinds fr e P Q) : Unwinds fr e (fun t => q ∧ P t) fun t => q ∧ Q t :=
  ⟨fun w k => ⟨k.1, (h k.1).caught w k.2⟩⟩
theorem Passes.told {fr : Frame} {e : Value} {P Q : World → Prop} {q : Prop} (h : q → Passes fr e P Q) : Passes fr e (fun t => q ∧ P t) fun t => q ∧ Q t :=
  { Unwinds.told fun k => (h k).toUnwinds with
    enter := .told fun k => (h k).enter, leave := fun w k => .told fun _ => (h k.1).leave w k.2, let_go := .told fun k => (h k).let_go, mark := fun p => .told fun k => (h k).mark p,
    done := .told fun k => (h k).done, wait := .told fun k => (h k).wait }
theorem Drops.told {e : Value} {F P : World → Prop} {p : Prop} (h : p → Drops e F P) (q : Prop) (is : p) : Drops e (fun t => p ∧ F t) fun t => q ∧ P t := ⟨fun w k => .told fun _ => (h is).leave w k.2, .told fun _ => (h is).let_go⟩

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
    (handled : Keeps C curExc.get) (linked : ∀ w, C w → Keeps C (setContext x (curExc.get w).val)) (wait : Carries C x) : Raises A (execB fr (.raise (some e) none)) x C := by
  intro w aw
  obtain ⟨t, two, bt⟩ := val _ (place _ aw)
  obtain ⟨u, three, cu⟩ := exc _ (back (curPos.get w).val _ bt)
  exact ⟨_, raise_exc fr e _ v x _ _ _ _ _ _ (says_of curPos.get _ _ rfl) two three (says_of curExc.get _ _ rfl), taken _ _, wait _ (linked u cu _ (handled _ cu))⟩

-- The same rules, for an exception that the world decides.

theorem goes_step {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {o : Option Flow} {E : Value → World → Prop} (h : i < ss.size) (still : Still fr A)
    (one : Does A (execB fr ss[i]) .next B) (rest : Goes B (execFrom fr (.mk ss lines susp) (i + 1)) o C E) : Goes A (execFrom fr (.mk ss lines susp) i) o C E := by
  cases o with
  | some f => exact does_step h still one rest
  | none =>
    intro w aw; obtain ⟨t, run, bt⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw)); obtain ⟨u, more, cu⟩ := rest t bt
    exact ⟨u, (block_next fr ss lines susp i h w _ t (says_of attending _ _ (still.quiet _ aw)) run).trans more, cu⟩
theorem goes_here {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {o : Option Flow} {E : Value → World → Prop} (h : i < ss.size) (still : Still fr A) (on : o ≠ some .next)
    (goes : ∀ l, o ≠ some (.jump l)) (one : Goes A (execB fr ss[i]) o B E) : Goes A (execFrom fr (.mk ss lines susp) i) o B E := by
  cases o with
  | some f => exact ends_here (o := .ok f) h still (fun q => on (by cases q; rfl)) (fun l q => goes l (by cases q; rfl)) one
  | none =>
    intro w aw; obtain ⟨t, run, bt⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw))
    exact ⟨t, block_err fr ss lines susp i h w _ t (says_of attending _ _ (still.quiet _ aw)) run, bt⟩
theorem goes_block {b : Block} {o : Option Flow} {E : Value → World → Prop} (run : Goes A (execFrom fr b 0) o B E) : Goes A (execBlock fr b) o B E := by rw [execBlock.eq_1]; exact run
theorem body_goes {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {o : Option Value} {E : Value → World → Prop} (h : i < ss.size) (still : Still fr A) (other : ∀ e, ss[i] ≠ .ret e)
    (one : Goes A (execB fr ss[i]) (o.map .ret) B E) : Goes A (bodyFrom fr (.mk ss lines susp) i) o B E := by
  cases o with
  | some v => exact body_ends (o := .ok v) h still other one
  | none =>
    intro w aw; obtain ⟨t, run, bt⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw))
    exact ⟨t, body_err fr ss lines susp i h w _ t other (says_of attending _ _ (still.quiet _ aw)) run, bt⟩
/-- One statement of the body of a function, then the others. -/
theorem goes_after {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {o : Option Value} {E : Value → World → Prop} (h : i < ss.size) (still : Still fr A) (other : ∀ e, ss[i] ≠ .ret e)
    (one : Does A (execB fr ss[i]) .next B) (rest : Goes B (bodyFrom fr (.mk ss lines susp) (i + 1)) o C E) : Goes A (bodyFrom fr (.mk ss lines susp) i) o C E := by
  have all : ∀ w, A w → ∃ t, B t ∧ view (bodyFrom fr (.mk ss lines susp) i) w = view (bodyFrom fr (.mk ss lines susp) (i + 1)) t := by
    intro w aw; obtain ⟨t, run, bt⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw))
    exact ⟨t, bt, body_next fr ss lines susp i h w _ t other (says_of attending _ _ (still.quiet _ aw)) run⟩
  cases o with
  | some v => intro w aw; obtain ⟨t, bt, eq⟩ := all w aw; obtain ⟨u, more, cu⟩ := rest t bt; exact ⟨u, eq.trans more, cu⟩
  | none => intro w aw; obtain ⟨t, bt, eq⟩ := all w aw; obtain ⟨u, more, cu⟩ := rest t bt; exact ⟨u, eq.trans more, cu⟩
theorem Raised.then_ {α : Type} {A : World → Prop} {x : M α} {E G : Value → World → Prop} (h : Raised A x E) (more : ∀ e w, E e w → G e w) : Raised A x G := by
  intro w aw; obtain ⟨t, run, bt⟩ := h w aw; exact ⟨t, run, more _ _ bt⟩
theorem Goes.then_ {α : Type} {A B C : World → Prop} {x : M α} {o : Option α} {E G : Value → World → Prop} (h : Goes A x o B E) (more : ∀ a, o = some a → ∀ w, B w → C w) (more' : o = none → ∀ e w, E e w → G e w) :
    Goes A x o C G := by
  cases o with
  | some a => intro w aw; obtain ⟨t, run, bt⟩ := h w aw; exact ⟨t, run, more a rfl t bt⟩
  | none => intro w aw; obtain ⟨t, run, bt⟩ := h w aw; exact ⟨t, run, more' rfl _ _ bt⟩

/-- `raise e`: some exception, by `Throws`. -/
theorem raised_raise {e : E} {E : Value → World → Prop} (taken : Waits) (place : Keeps A curPos.get) (throws : Throws fr e A E) : Raised A (execB fr (.raise (some e) none)) E := by
  intro w aw; obtain ⟨x, t, run, xt⟩ := throws_raise throws place w aw
  exact ⟨_, run, by rw [raised, taken]; exact xt⟩

/-- The body raises, and there is no clause. -/
theorem raised_bare {body orelse : Block} {star : Bool} {E : Value → World → Prop} (taken : Waits) (wait : ∀ e, Carries (E e) e) (run : Raised A (execBlock fr body) E) :
    Raised A (execTry fr body #[] orelse star) E := by
  intro w aw; obtain ⟨t, one, bt⟩ := run w aw
  refine ⟨after (pendErr.set (raised t)) (after takeErr t), ?_, by rw [raised, taken]; exact wait _ _ bt⟩
  rw [execTry.eq_1]
  simp only [view_cases, one, End.next, Array.isEmpty_empty, ↓reduceIte, view_bind, view_throw]
/-- It raises, the first clause takes the exception, whichever it is, and the body of the clause says: it may end, leave, or raise another one, of which `G` tells. `E1`, `G1`: the same, once the
exception has its traceback, which is one object more. -/
theorem goes_clause {body orelse b : Block} {hs : Array H} {p : Nat} {c : E} {o : Option Flow} {E E1 G G1 : Value → World → Prop} (taken : Waits) (any : 0 < hs.size)
    (first : hs[0] = .mk p (some c) none b) (still : ∀ e, Still fr (E1 e)) (still' : ∀ e, Still fr (G1 e)) (into : ∀ e, Handles fr e (E e) (E1 e))
    (out : ∀ e t, E e t → Drops e (E1 e) C ∧ ∀ e2, Drops e (E1 e) (G1 e2)) (then_ : ∀ e, Passes fr e (G e) (G1 e)) (run : Raised A (execBlock fr body) E)
    (type : ∀ e s, E1 e s → ∃ ty t1 t2, view (eval fr c) s = .ok ty t1 ∧ view (excMatches e ty) t1 = .ok true t2 ∧ E1 e t2) (clause : ∀ e, Goes (E1 e) (execBlock fr b) o C G) :
    Goes A (execTry fr body hs orelse false) o C G1 := by
  have nonempty : hs.isEmpty = false := by rw [Array.isEmpty_eq_false_iff]; intro e; simp [e] at any
  have go (w) (aw : A w) : ∃ t t3, view (execBlock fr body) w = .err t ∧ E (raised t) (after takeErr t) ∧ (tracing.get (after (caughtAt fr (raised t)) (after takeErr t))).val = false ∧
      E1 (raised t) (after tracing.get (after (caughtAt fr (raised t)) (after takeErr t))) ∧ E1 (raised t) t3 ∧
      view (execTry.handle fr hs (raised t) 0) (handling fr t) = (view (execBlock fr b) t3).next .err fun f u => .ok (.ok f) u := by
    obtain ⟨t, one, bt⟩ := run w aw
    have r1 := (into _).caught _ bt
    have r2 : E1 (raised t) (handling fr t) := (into _).enter _ ((still _).untraced_keeps _ r1)
    obtain ⟨ty, t1, t2, val, match_, r3⟩ := type _ _ ((still _).pos_keeps p _ ((still _).quiet_keeps _ r2))
    exact ⟨t, _, one, bt, (still _).untraced _ r1, (still _).untraced_keeps _ r1, (still _).untraced_keeps _ r3,
      clause_hit fr hs (raised t) ty 0 p c b any first _ _ _ _ _ (says_of attending _ _ ((still _).quiet _ r2)) val match_ (says_of tracing.get _ _ ((still _).untraced _ r3))⟩
  cases o with
  | some f =>
    intro w aw; obtain ⟨t, t3, one, bt, no, was, et, eq⟩ := go w aw
    obtain ⟨u, last, cu⟩ := clause _ t3 et
    exact ⟨_, try_caught fr body orelse hs w t u f one nonempty no (by rw [eq, last]; rfl), (out _ _ bt).1.let_go _ ((out _ _ bt).1.leave _ was _ cu)⟩
  | none =>
    intro w aw; obtain ⟨t, t3, one, bt, no, was, et, eq⟩ := go w aw
    obtain ⟨u, last, cu⟩ := clause _ t3 et
    have on := then_ (raised u)
    have dr := (out _ _ bt).2 (raised u)
    have c1 := dr.let_go _ (dr.leave _ was _ (on.caught _ cu))
    exact ⟨_, try_raises fr body orelse hs w t u one nonempty no (by rw [eq, last]; rfl) ((still' _).untraced _ c1),
      by rw [raised, taken]; exact on.wait _ (on.done _ ((still' _).untraced_keeps _ c1))⟩

/-- **`finally`, after an exception that the world decides**, of which `E` tells: the block runs once, from there, with that exception handled. If it runs to its end, that very exception goes
on, and `G` tells of it; if it leaves (`g`), the exception is dropped; if it raises, the other one goes on. `o` is how the block ends. `E1`, `G1`: as in `goes_clause`. -/
theorem raised_finally {body orelse fin : Block} {hs : Array H} {star : Bool} {o : Option Flow} {E E1 G G1 : Value → World → Prop} (taken : Waits) (some_ : (fin.size == 0) = false)
    (still : ∀ e, Still fr (E1 e)) (still' : ∀ e, Still fr (G1 e)) (into : ∀ e, Handles fr e (E e) (E1 e)) (passes : ∀ e, Passes fr e (G e) (G1 e))
    (out : ∀ e t, E e t → Drops e (E1 e) C ∧ ∀ e2, Drops e (E1 e) (G1 e2)) (first : Raised A (execTry fr body hs orelse star) E)
    (block : match o with | some .next => ∀ e, Does (E1 e) (execBlock fr fin) .next (G1 e) | o => ∀ e, Goes (E1 e) (execBlock fr fin) o C G) :
    Goes A (execB fr (.try_ body hs orelse fin star)) (match o with | some .next => none | o => o) C G1 := by
  have start : ∀ w, A w → ∃ t, view (execTry fr body hs orelse star) w = .err t ∧ E (raised t) (after takeErr t) ∧ (tracing.get (after (caughtAt fr (raised t)) (after takeErr t))).val = false ∧
      E1 (raised t) (after tracing.get (after (caughtAt fr (raised t)) (after takeErr t))) ∧ E1 (raised t) (handling fr t) := by
    intro w aw; obtain ⟨t, one, bt⟩ := first w aw
    have r1 := (into _).caught _ bt
    exact ⟨t, one, bt, (still _).untraced _ r1, (still _).untraced_keeps _ r1, (into _).enter _ ((still _).untraced_keeps _ r1)⟩
  cases o with
  | some g =>
    by_cases on : g = .next
    · subst on
      intro w aw; obtain ⟨t, one, et, no, was, bt⟩ := start w aw; obtain ⟨u, two, cu⟩ := block _ _ bt
      have c1 := ((out _ _ et).2 _).leave _ was _ cu
      exact ⟨_, finally_passes fr body orelse fin hs star w t u some_ one no two ((still' _).untraced _ c1),
        by rw [raised, taken]; exact (passes _).wait _ ((passes _).done _ ((passes _).mark _ _ ((still' _).untraced_keeps _ c1)))⟩
    · have all (block : ∀ e, Does (E1 e) (execBlock fr fin) g C) : Does A (execB fr (.try_ body hs orelse fin star)) g C := by
        intro w aw; obtain ⟨t, one, et, no, was, bt⟩ := start w aw; obtain ⟨u, two, cu⟩ := block _ _ bt
        exact ⟨_, finally_drops fr body orelse fin hs star w t u some_ one no g on two, (out _ _ et).1.let_go _ ((out _ _ et).1.leave _ was _ cu)⟩
      cases g <;> first | exact absurd rfl on | exact all block
  | none =>
    intro w aw; obtain ⟨t, one, et, no, was, bt⟩ := start w aw; obtain ⟨u, two, cu⟩ := block _ _ bt
    have k := passes (raised u)
    have c1 := ((out _ _ et).2 (raised u)).leave _ was _ (k.caught _ cu)
    exact ⟨_, finally_replaces fr body orelse fin hs star w t u some_ one no two ((still' _).untraced _ c1),
      by rw [raised, taken]; exact k.wait _ (k.done _ ((still' _).untraced_keeps _ c1))⟩

/-- What stands before `finally` left by `f`, and the block of `finally` runs from there: to its end, away by `last`, or by an exception that the world decides. -/
theorem goes_finally {body orelse fin : Block} {hs : Array H} {star : Bool} {f : Flow} {last : Option Flow} {E : Value → World → Prop} (some_ : (fin.size == 0) = false) (goes : ∀ l, f ≠ .jump l)
    (first : Does A (execTry fr body hs orelse star) f B) (block : Goes B (execBlock fr fin) last C E) :
    Goes A (execB fr (.try_ body hs orelse fin star)) (match last with | some .next => some f | o => o) C E := by
  cases last with
  | some g =>
    have all : ∀ w, A w → ∃ u, view (execB fr (.try_ body hs orelse fin star)) w = .ok (match g with | .next => f | g => g) u ∧ C u := by
      intro w aw; obtain ⟨t, one, bt⟩ := first w aw; obtain ⟨u, two, cu⟩ := block t bt
      refine ⟨u, ?_, cu⟩
      rw [finally_left fr body orelse fin hs star f w t some_ goes one, two]; cases g <;> rfl
    cases g <;> exact all
  | none =>
    intro w aw; obtain ⟨t, one, bt⟩ := first w aw; obtain ⟨u, two, cu⟩ := block t bt
    exact ⟨u, by rw [finally_left fr body orelse fin hs star f w t some_ goes one, two]; rfl, cu⟩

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
theorem try_bare {body orelse : Block} {star : Bool} {e : Value} (taken : Waits) (wait : Carries B e) (run : Raises A (execBlock fr body) e B) :
    Raises A (execTry fr body #[] orelse star) e B := by
  intro w aw; obtain ⟨t, one, is, bt⟩ := run w aw
  refine ⟨after (pendErr.set (raised t)) (after takeErr t), ?_, by rw [raised, taken, is], is ▸ wait _ bt⟩
  rw [execTry.eq_1]
  simp only [view_cases, one, End.next, Array.isEmpty_empty, ↓reduceIte, view_bind, view_throw]
/-- It raises, the first clause takes it, and the body of the clause says: it may end, leave, or **raise** `e2`. `B1`, `C1`: `B` and `C` with a traceback
made, one object more; `less`: what is true after that is so without it. -/
theorem try_clause {body orelse b : Block} {hs : Array H} {p : Nat} {c : E} {e : Value} {o : Except Value Flow} (taken : Waits) {B1 C1 : World → Prop} (any : 0 < hs.size)
    (first : hs[0] = .mk p (some c) none b) (still : Still fr B1) (still' : Still fr C1) (into : Handles fr e B B1) (out : Drops e B1 C1) (less : ∀ w, C w → C1 w)
    (then_ : ∀ e2, o = .error e2 → Passes fr e2 C C1) (run : Raises A (execBlock fr body) e B)
    (type : ∀ s, B1 s → ∃ ty t1 t2, view (eval fr c) s = .ok ty t1 ∧ view (excMatches e ty) t1 = .ok true t2 ∧ B1 t2) (clause : Ends B1 (execBlock fr b) o C) :
    Ends A (execTry fr body hs orelse false) o C1 := by
  have nonempty : hs.isEmpty = false := by rw [Array.isEmpty_eq_false_iff]; intro e; simp [e] at any
  cases o with
  | ok f =>
    intro w aw; obtain ⟨t, one, rfl, bt⟩ := run w aw
    exact try_once fr body orelse b hs p c f B B1 C1 B1 C1 any first still still w t into out one bt type fun s bs => by
      obtain ⟨u, last, cu⟩ := clause s bs; exact ⟨u, last, less u cu⟩
  | error e2 =>
    intro w aw; obtain ⟨t, one, rfl, bt⟩ := run w aw
    have r1 := into.caught _ bt
    have r2 : B1 (handling fr t) := into.enter _ (still.untraced_keeps _ r1)
    obtain ⟨ty, t1, t2, val, match_, r3⟩ := type _ (still.pos_keeps p _ (still.quiet_keeps _ r2))
    obtain ⟨u, last, rfl, cu⟩ := clause _ (still.untraced_keeps _ r3)
    have on := then_ _ rfl
    have c1 := out.let_go _ (out.leave _ (still.untraced_keeps _ r1) _ (on.caught _ cu))
    refine ⟨_, try_raises fr body orelse hs w t u one nonempty (still.untraced _ r1) ?_ (still'.untraced _ c1), taken _ _, on.wait _ (on.done _ (still'.untraced_keeps _ c1))⟩
    rw [clause_hit fr hs (raised t) ty 0 p c b any first _ _ _ _ _ (says_of attending _ _ (still.quiet _ r2)) val match_ (says_of tracing.get _ _ (still.untraced _ r3)), last]
    rfl

/-- How the statement ends, when what stands before `finally` ended by `o` and the block of `finally` by `last`: by `o` if this block runs to its end, else as this block. -/
def after_finally (o last : Except Value Flow) : Except Value Flow := match last with | .ok .next => o | _ => last

/-- **`try … finally`, on every way out.** What stands before `finally` (the body, the clauses, `else`) leads from `A` to `B` and ends by `o`: its end, `return`, `break`, `continue`, or an
exception, from the body or from a clause. Then the block of `finally` runs **once, from `B`**: what was written before is there. It leads to `C`, which is true at the end of the statement.
With `B` and `C` that count its runs (`n` and `n + 1`): it has run neither zero times nor twice. `B1`, `C1`: as in `try_clause`. -/
theorem finally_runs {body orelse fin : Block} {hs : Array H} {star : Bool} {o last : Except Value Flow} (taken : Waits) (some : (fin.size == 0) = false) {B1 C1 : World → Prop} (goes : ∀ l, o ≠ .ok (.jump l))
    (still : Still fr B1) (still' : Still fr C1) (less : ∀ w, B w → B1 w) (less' : ∀ w, C w → C1 w) (into : ∀ e, o = .error e → Handles fr e B B1)
    (out : ∀ e, (o = .error e ∨ last = .error e) → Passes fr e C C1) (back : ∀ e, o = .error e → Drops e B1 C1)
    (first : Ends A (execTry fr body hs orelse star) o B) (block : Ends B1 (execBlock fr fin) last C) :
    Ends A (execB fr (.try_ body hs orelse fin star)) (after_finally o last) C1 := by
  cases o with
  | ok f =>
    have goes' : ∀ l, f ≠ .jump l := fun l h => goes l (h ▸ rfl)
    cases last with
    | ok g =>
      have all : ∀ w, A w → ∃ u, view (execB fr (.try_ body hs orelse fin star)) w = .ok (match g with | .next => f | g => g) u ∧ C1 u := by
        intro w aw; obtain ⟨t, one, bt⟩ := first w aw; obtain ⟨u, two, cu⟩ := block t (less t bt)
        refine ⟨u, ?_, less' u cu⟩
        rw [finally_left fr body orelse fin hs star f w t some goes' one, two]; cases g <;> rfl
      cases g <;> exact all
    | error e =>
      intro w aw; obtain ⟨t, one, bt⟩ := first w aw; obtain ⟨u, two, cu⟩ := block t (less t bt)
      exact ⟨u, by rw [finally_left fr body orelse fin hs star f w t some goes' one, two]; rfl, cu.1, less' _ cu.2⟩
  | error e =>
    have h := into e rfl
    have h' := out e (.inl rfl)
    have b' := back e rfl
    have start : ∀ w, A w → ∃ t, view (execTry fr body hs orelse star) w = .err t ∧ raised t = e ∧ (tracing.get (after (caughtAt fr (raised t)) (after takeErr t))).val = false ∧
        B1 (after tracing.get (after (caughtAt fr (raised t)) (after takeErr t))) ∧ B1 (handling fr t) := by
      intro w aw; obtain ⟨t, one, rfl, bt⟩ := first w aw
      have r1 := h.caught _ bt
      exact ⟨t, one, rfl, still.untraced _ r1, still.untraced_keeps _ r1, h.enter _ (still.untraced_keeps _ r1)⟩
    cases last with
    | ok g =>
      by_cases on : g = .next
      · subst on
        intro w aw; obtain ⟨t, one, rfl, no, was, bt⟩ := start w aw; obtain ⟨u, two, cu⟩ := block _ bt
        have c1 := b'.leave _ was _ (less' _ cu)
        exact ⟨_, finally_passes fr body orelse fin hs star w t u some one no two (still'.untraced _ c1), taken _ _,
          h'.wait _ (h'.done _ (h'.mark _ _ (still'.untraced_keeps _ c1)))⟩
      · have all : Does A (execB fr (.try_ body hs orelse fin star)) g C1 := by
          intro w aw; obtain ⟨t, one, rfl, no, was, bt⟩ := start w aw; obtain ⟨u, two, cu⟩ := block _ bt
          exact ⟨_, finally_drops fr body orelse fin hs star w t u some one no g on two, b'.let_go _ (b'.leave _ was _ (less' _ cu))⟩
        cases g <;> first | exact absurd rfl on | exact all
    | error e2 =>
      intro w aw; obtain ⟨t, one, rfl, no, was, bt⟩ := start w aw; obtain ⟨u, two, rfl, cu⟩ := block _ bt
      have k := out _ (.inr rfl)
      have c1 := b'.leave _ was _ (k.caught _ cu)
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
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) (R : Array Value → World → Prop) (calm : ∀ m, Leaves fr fun w => Reads depth d w ∧ R m w)
    (held : ∀ m w, P m w → R m w) (look : ∀ m, Keeps (R m) attending) (back : ∀ m, Keeps (R m) (setPosPrim depth.ref d)) :
    ∃ u, view (callFunc r args #[]) w = .ok z u ∧ Reads depth d u ∧ R ((l.push x).push y) u := by
  refine call_body r args #[] fr d z (P l) (P ((l.push x).push y)) _ (lists.steady l) (lists.steady _) w w1 w2 usual opened start deep room (fun s ps => ?_) written (calm _) (look _) (back _)
  have body : Does (P l) (execBlock fr (.mk #[.expr (.meth p1 q1 o1 n1 #[ex]), .ret (.const z)] l1 s1)) (.ret z) (P (l.push x)) :=
    ends_block (o := .ok (.ret z)) (ends_step (by simp) (lists.still l) (append_stmt fr a Fit P lists.toGrows p1 q1 o1 ex n1 x l name1 (by omega) fits1 (recv1 l) (arg1 l))
      (ends_here (by simp) (lists.still _) (by simp) (by simp) (does_ret (lists.still _) (does_const z))))
  have last : Does (P (l.push x)) (execBlock fr (.mk #[.expr (.meth p2 q2 o2 n2 #[ey])] l2 s2)) .next (P ((l.push x).push y)) :=
    ends_block (o := .ok .next) (does_only (lists.still _) (by simp)
      (append_stmt fr a Fit P lists.toGrows p2 q2 o2 ey n2 y _ name2 (by simpa using short) fits2 (recv2 _) (arg2 _)))
  have all := finally_runs (o := .ok (.ret z)) (last := .ok .next) (hs := #[]) (star := false) (orelse := orelse) taken rfl (by simp) (lists.still _) (lists.still _) (fun _ h => h) (fun _ h => h) (by simp) (by simp) (by simp)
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
`f(…)` raises an exception of `e2`, of which `X2` is true, and the list `a`, which held `l`, holds `l + [x, y]`: the write made before the first exception is there, the block of `finally` has run, once, after it. `P n m`: as in
`call_append_caught`. `P 6` at the start: two exceptions, and the frame is asked four times to put itself in a traceback (`caughtAt`): by the clause, for the exception that leaves it, by `finally`, and by
the end of the call. (The last two find it there and make nothing: `tbDone`, of which `P` says nothing; the interpreter makes four objects.) -/
theorem call_finally_raise (r : U) (args : Array Value) (fr : Frame) (d : Nat) (a : U) (Fit : Value → Prop) (P : Nat → Array Value → World → Prop) (lists : ∀ n, Lists fr a Fit (P n))
    (l : Array Value) (short : l.size + 1 < 0x20000)
    (p1 q1 p2 q2 p : Nat) (o1 o2 ex ey e1 e2 c : E) (n1 n2 : Nm) (x y : Value) (X1 X2 : Value → Prop) (hs : Array H) (orelse : Block) (l0 l1 l2 l3 : Array Nat) (s0 s1 s2 s3 : Bool)
    (code : fr.code.body = .mk #[.try_ (.mk #[.expr (.meth p1 q1 o1 n1 #[ex]), .raise (some e1) none] l1 s1) hs orelse (.mk #[.expr (.meth p2 q2 o2 n2 #[ey])] l2 s2) false] l0 s0)
    (any : 0 < hs.size) (first : hs[0] = .mk p (some c) none (.mk #[.raise (some e2) none] l3 s3))
    (name1 : n1.h = appendH) (name2 : n2.h = appendH) (fits1 : Fit x) (fits2 : Fit y)
    (recv1 : ∀ n m, Does (P n m) (quick evalB fr o1) (.list a) (P n m)) (recv2 : ∀ n m, Does (P n m) (quick evalB fr o2) (.list a) (P n m))
    (arg1 : ∀ n m, Does (P n m) (quick evalB fr ex) x (P n m)) (arg2 : ∀ n m, Does (P n m) (quick evalB fr ey) y (P n m))
    (type : ∀ exc, X1 exc → ∀ n m w, P n m w → ∃ ty t1 t2, view (eval fr c) w = .ok ty t1 ∧ view (excMatches exc ty) t1 = .ok true t2 ∧ P n m t2)
    (throws1 : ∀ n m, Throws fr e1 (P (n + 1) m) fun exc t => X1 exc ∧ P n m t) (throws2 : ∀ n m, Throws fr e2 (P (n + 1) m) fun exc t => X2 exc ∧ P n m t)
    (passes1 : ∀ exc, X1 exc → ∀ n m, Passes fr exc (P (n + 1) m) (P n m)) (passes2 : ∀ exc, X2 exc → ∀ n m, Passes fr exc (P (n + 1) m) (P n m)) (place : ∀ n m, Keeps (P n m) curPos.get) (taken : Waits)
    (drops1 : ∀ exc, X1 exc → ∀ n n' m m', Drops exc (P n m) (P n' m')) (drops2 : ∀ exc, X2 exc → ∀ n n' m m', Drops exc (P n m) (P n' m'))
    (w w1 w2 : World) (usual : says (usualCall r args #[] tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P 6 l w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val) (alone : ∀ m w, P 0 m w → (traceErr.get (thrown fr d w)).val = none)
    (written : ∀ w, Reads depth d (after (depth.set d) w)) (R : Array Value → World → Prop) (calm : ∀ m, Leaves fr fun w => Reads depth d w ∧ R m w)
    (held : ∀ m w, P 0 m w → R m w) (look : ∀ m, Keeps (R m) tracing.get) (back : ∀ m, Keeps (R m) (depth.set d)) (seen : ∀ m, Keeps (R m) (hasFrameObj fr)) :
    ∃ u, view (callFunc r args #[]) w = .err u ∧ X2 (raised u) ∧ Reads depth d (after takeErr u) ∧ R ((l.push x).push y) (after takeErr u) := by
  have body : Raised (P 6 l) (execBlock fr (.mk #[.expr (.meth p1 q1 o1 n1 #[ex]), .raise (some e1) none] l1 s1)) fun e t => X1 e ∧ P 5 (l.push x) t :=
    goes_block (o := none) (B := P 0 l) (goes_step (ss := #[.expr (.meth p1 q1 o1 n1 #[ex]), .raise (some e1) none]) (i := 0) (by simp) ((lists _).still l)
      (append_stmt fr a Fit _ (lists 6).toGrows p1 q1 o1 ex n1 x l name1 (by omega) fits1 (recv1 _ l) (arg1 _ l))
      (goes_here (o := none) (ss := #[.expr (.meth p1 q1 o1 n1 #[ex]), .raise (some e1) none]) (i := 1) (B := P 0 l) (by simp) ((lists _).still _) (by simp) (by simp)
        (raised_raise taken (place _ _) (throws1 5 _))))
  have clause (e) : Raised (fun t => X1 e ∧ P 4 (l.push x) t) (execBlock fr (.mk #[.raise (some e2) none] l3 s3)) fun e t => X2 e ∧ P 3 (l.push x) t := fun w k =>
    goes_block (o := none) (B := P 0 l) (goes_here (o := none) (ss := #[.raise (some e2) none]) (i := 0) (B := P 0 l) (by simp) ((lists _).still _) (by simp) (by simp)
      (raised_raise taken (place _ _) (throws2 3 _))) w k.2
  have last (e) : Does (fun t => X2 e ∧ P 1 (l.push x) t) (execBlock fr (.mk #[.expr (.meth p2 q2 o2 n2 #[ey])] l2 s2)) .next fun t => X2 e ∧ P 1 ((l.push x).push y) t := fun w k => by
    obtain ⟨t, run, pt⟩ := ends_block (o := .ok .next) (does_only ((lists _).still _) (by simp)
      (append_stmt fr a Fit _ (lists 1).toGrows p2 q2 o2 ey n2 y _ name2 (by simpa using short) fits2 (recv2 _ _) (arg2 _ _))) w k.2
    exact ⟨t, run, k.1, pt⟩
  have told2 (n m e) : Passes fr e (fun t => X2 e ∧ P (n + 1) m t) fun t => X2 e ∧ P n m t := .told fun k => passes2 e k n m
  have told1 (n m e) : Passes fr e (fun t => X1 e ∧ P (n + 1) m t) fun t => X1 e ∧ P n m t := .told fun k => passes1 e k n m
  have all := raised_finally (o := some .next) (C := P 0 ((l.push x).push y)) (orelse := orelse) (star := false) taken rfl (fun e => ((lists 1).still _).told (X2 e))
    (fun e => ((lists 1).still _).told (X2 e)) (fun e => (told2 1 _ e).toHandles) (told2 1 _)
    (fun e t k => ⟨⟨fun w h => (drops2 e k.1 _ _ _ _).leave w h.2, (drops2 e k.1 1 0 l _).let_go⟩, fun e2 => .told (fun q => drops2 e q _ _ _ _) (X2 e2) k.1⟩)
    (goes_clause (o := none) (C := P 0 l) taken any first (fun e => ((lists 4).still _).told (X1 e)) (fun e => ((lists 2).still _).told (X2 e)) (fun e => (told1 4 _ e).toHandles)
      (fun e t k => ⟨⟨fun w h => (drops1 e k.1 _ _ _ _).leave w h.2, (drops1 e k.1 4 0 l l).let_go⟩, fun e2 => .told (fun q => drops1 e q _ _ _ _) (X2 e2) k.1⟩) (told2 2 _) body
      (fun e s k => by obtain ⟨ty, t1, t2, a, b, c⟩ := type e k.1 _ _ s k.2; exact ⟨ty, t1, t2, a, b, k.1, c⟩) clause) last
  have st := (lists 6).steady l
  have p5 := st.enter_keeps _ (st.depth_keeps (d + 1) _ (st.limit_keeps _ (st.deep_keeps _ start)))
  obtain ⟨t, run, is, pt⟩ := body_goes (ss := #[.try_ _ hs orelse _ false]) (lines := l0) (susp := s0) (i := 0) (o := none) (by simp) st.toStill (fun _ => nofun) all _
    (st.untraced_keeps _ p5)
  have pc := (passes2 _ is 0 _).caught _ pt
  obtain ⟨u, run, deep', ru⟩ := call_in_err r args #[] fr d _ (P 6 l) _ _ st.toStill ((lists 0).still _) w w1 w2 usual opened deep room t p5 (by rw [code]; exact run) rfl pc (held _ _ pc)
    (alone _) written (calm _) (look _) (back _) (seen _)
  exact ⟨_, run, by rw [raised, taken]; exact is, deep', ru⟩

end LeanPython.VM.Kernel
