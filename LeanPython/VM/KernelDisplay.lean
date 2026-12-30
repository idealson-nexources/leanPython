/- `[e1, …, en]` in a program: the items from left to right, each of which may write in lists that live or make others, then a new list; an item that raises, and then no list is made. `def line(a, …): return [a, …]`, from the call to the
value. The laws are those of `Ground` (`mkCell`, `Gc.tick`); altered ones are refused. After `KernelGround.lean`, of which it needs no more; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelGround
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

/-- What `evalStar` does with one item. -/
private abbrev itemStep (fr : Frame) (e : LeanPython.VM.E) (r : Array Value) : M (ForInStep (Array Value)) := do
  match e with
  | .star p x =>
    let v ← eval fr x
    setPos p
    if !(← iterable v) then typeError s!"Value after * must be an iterable, not {← typeName v}"
    pure (.yield (r ++ (← toArr v r.size)))
  | _ => pure (.yield (r.push (← eval fr e)))
private theorem star_eq (fr : Frame) (es : List LeanPython.VM.E) : evalStar fr es.toArray = (forIn es #[] (itemStep fr) >>= fun r => pure r) := by
  rw [evalStar.eq_def]; simp only [List.forIn_toArray]; rfl

/-- `*e`. -/
def _root_.LeanPython.VM.E.starred : LeanPython.VM.E → Bool | .star .. => true | _ => false
private theorem itemStep_eq (fr : Frame) {e : LeanPython.VM.E} (one : e.starred = false) (r : Array Value) (w : World) :
    view (itemStep fr e r) w = (view (eval fr e) w).next .err fun v t => .ok (.yield (r.push v)) t := by
  cases e <;> first | (cases one; done) | (simp only [itemStep, view_bind, view_pure]; done) | (simp only [itemStep, view_bind, view_pure]; rfl)
/-- An item of a display is read by `eval`, an operand by `quick evalB`. They are the same, but for a variable (`does_loc_eval`, `does_loc`): `quick` reads an unbound one again. -/
theorem eval_quick (fr : Frame) {e : LeanPython.VM.E} (no : ∀ i n p, e ≠ .loc i n p) : eval fr e = quick evalB fr e := by
  rw [eval.eq_1]
  cases e <;> first | exact absurd rfl (no _ _ _) | rfl | (rw [evalB.eq_def]; rfl)

/-- **The items of a display, from left to right**: from the memory `s` they give some values, and leave some memory, of which `Ψ` tells; `more` goes on from there, with these values behind those that it had. -/
def Items (P : Stock → World → Prop) (fr : Frame) (s : Stock) (es : List LeanPython.VM.E) (Ψ : List Value → Stock → Prop) : Prop :=
  ∀ w, P s w → ∃ vs s' t, (∀ r more, view (forIn (es ++ more) r (itemStep fr)) w = view (forIn more (r ++ vs.toArray) (itemStep fr)) t) ∧ Ψ vs s' ∧ P s' t

section
variable {P : Stock → World → Prop} {fr : Frame} {s : Stock} {T : Kinds Dict} {Fit : Kinds Value}
theorem Items.nil {Ψ : List Value → Stock → Prop} (is : Ψ [] s) : Items P fr s [] Ψ := fun w pw => ⟨[], s, w, fun r more => by simp, is, pw⟩
/-- An item, then the others **in the memory that it leaves**. -/
theorem Items.cons {e : LeanPython.VM.E} {es : List LeanPython.VM.E} {Φ : Value → Stock → Prop} {Ψ : List Value → Stock → Prop} (one : e.starred = false) (first : Makes P s (eval fr e) Φ)
    (rest : ∀ v s', Φ v s' → Items P fr s' es fun vs t => Ψ (v :: vs) t) : Items P fr s (e :: es) Ψ := by
  intro w pw
  obtain ⟨v, s1, t, run, is, pt⟩ := first w pw
  obtain ⟨vs, s2, u, all, is2, pu⟩ := rest v s1 is t pt
  refine ⟨v :: vs, s2, u, fun r more => ?_, is2, pu⟩
  rw [List.cons_append, List.forIn_cons, view_bind, itemStep_eq fr one, run]
  simp only [End.next]
  rw [all]; simp
/-- An item that reads, or that writes what one knows before. -/
theorem Items.does {e : LeanPython.VM.E} {es : List LeanPython.VM.E} {v : Value} {s' : Stock} {Ψ : List Value → Stock → Prop} (one : e.starred = false) (first : Does (P s) (eval fr e) v (P s'))
    (rest : Items P fr s' es fun vs t => Ψ (v :: vs) t) : Items P fr s (e :: es) Ψ :=
  .cons one (makes_does (Φ := fun x t => x = v ∧ t = s') first ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact rest)
/-- Items that change nothing. -/
theorem Items.reads : ∀ {es : List LeanPython.VM.E} {vs : List Value}, es.length = vs.length → (∀ i (h : i < es.length) (h' : i < vs.length), es[i].starred = false ∧ Does (P s) (eval fr es[i]) vs[i] (P s)) →
    Items P fr s es fun us t => us = vs ∧ t = s
  | [], [], _, _ => .nil ⟨rfl, rfl⟩
  | _ :: es, _ :: vs, same, all => .does (all 0 (by simp) (by simp)).1 (all 0 (by simp) (by simp)).2 fun w pw =>
    let ⟨us, s', t, run, is, pt⟩ := Items.reads (es := es) (vs := vs) (by simpa using same) (fun i h h' => all (i + 1) (by simpa using h) (by simpa using h')) w pw
    ⟨us, s', t, run, ⟨by rw [is.1]; rfl, is.2⟩, pt⟩

/-- The list that a display gives, where its items have given `vs` and left the memory `t`: **a cell that is none of those that live there**, these values in this order, and all else as in `t`; one object less can be made. -/
def Displayed (Ψ : List Value → Stock → Prop) (v : Value) (s' : Stock) : Prop := ∃ vs t r, Ψ vs t ∧ v = .list r ∧ ¬t.live r ∧ s' = t.list r vs.toArray

/-- **`[e1, …, en]`.** `after_`: once the items are there, one more object can be made, and the end of none of them runs code. -/
theorem makes_display (news : News T Fit P) {es : List LeanPython.VM.E} {Ψ : List Value → Stock → Prop} (items : Items P fr s es Ψ) (after_ : ∀ vs t, Ψ vs t → 0 < t.left ∧ ∀ v ∈ vs, Fit t.isList t.isDict v) :
    Makes P s (quick evalB fr (.list es.toArray)) (Displayed Ψ) := by
  show Makes P s (evalB fr _) _
  rw [evalB.eq_def]; simp only; rw [evalRare.eq_def]; simp only
  intro w pw
  obtain ⟨vs, s1, t, run, is, pt⟩ := items w pw
  obtain ⟨more, fits⟩ := after_ vs s1 is
  obtain ⟨v, s2, u, made, ⟨r, a, b, c⟩, pu⟩ := makes_list news more vs.toArray (by simpa using fits) t pt
  refine ⟨v, s2, u, ?_, ⟨vs, s1, r, is, a, b, c⟩, pu⟩
  have all := run #[] []
  rw [List.append_nil, List.forIn_nil, view_pure, Array.empty_append] at all
  rw [star_eq]
  simp only [view_bind, all, End.next, view_pure]
  exact made
/-- `[]`. -/
theorem makes_none (news : News T Fit P) (more : 0 < s.left) : Makes P s (quick evalB fr (.list #[])) fun v s' => ∃ r, v = .list r ∧ ¬s.live r ∧ s' = s.list r #[] :=
  makes_weak (makes_display news (.nil (Ψ := fun vs t => vs = [] ∧ t = s) ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨more, nofun⟩)) (by rintro _ _ ⟨_, _, r, ⟨rfl, rfl⟩, a, b, c⟩; exact ⟨r, a, b, c⟩)

/-- **An item that raises**: the ones before it have run, and what they wrote is there; none of those behind it runs, and no list is made. -/
theorem raised_display {es rest : List LeanPython.VM.E} {e : LeanPython.VM.E} {Ψ : List Value → Stock → Prop} {X : Value → World → Prop} (items : Items P fr s es Ψ) (one : e.starred = false)
    (bad : ∀ vs t, Ψ vs t → Raised (P t) (eval fr e) X) : Raised (P s) (quick evalB fr (.list (es ++ e :: rest).toArray)) X := by
  show Raised (P s) (evalB fr _) _
  rw [evalB.eq_def]; simp only; rw [evalRare.eq_def]; simp only
  intro w pw
  obtain ⟨vs, s1, t, run, is, pt⟩ := items w pw
  obtain ⟨u, stop, xu⟩ := bad vs s1 is t pt
  refine ⟨u, ?_, xu⟩
  have all : view (forIn (es ++ e :: rest) #[] (itemStep fr)) w = .err u := by rw [run, List.forIn_cons, view_bind, itemStep_eq fr one, stop]; rfl
  rw [star_eq]
  simp only [view_bind, all, End.next]
end

-- ------------------------------------------------------------
-- From the laws of `Ground`, and whole calls
-- ------------------------------------------------------------

/-- What the display `[e1, …, en]` leaves, where the values are known and nothing else is written. -/
theorem displayed_iff {s s' : Stock} {vs : List Value} {v : Value} : Displayed (fun us t => us = vs ∧ t = s) v s' ↔ ∃ r, v = .list r ∧ ¬s.live r ∧ s' = s.list r vs.toArray :=
  ⟨by rintro ⟨_, _, r, ⟨rfl, rfl⟩, a, b, c⟩; exact ⟨r, a, b, c⟩, fun ⟨r, a, b, c⟩ => ⟨vs, s, r, ⟨rfl, rfl⟩, a, b, c⟩⟩

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G
/-- **`[e1, …, en]` in the memory that is told**, from the laws of `Ground` alone. `F` may tell the variables of the frame that runs, by those of the stock. -/
theorem told_display {W : Vars → Frame → Option Vars} {fr : Frame} {es : List LeanPython.VM.E} {Ψ : List Value → Stock → Prop} (items : Items (fun s => Any.Told A s (W s.vars) d) fr s es Ψ)
    (after_ : ∀ vs t, Ψ vs t → 0 < t.left ∧ ∀ v ∈ vs, X.quiet t.isList t.isDict v) : Makes (fun s => Any.Told A s (W s.vars) d) s (quick evalB fr (.list es.toArray)) (Displayed Ψ) :=
  makes_display (news_iff.2 (Any.held_news (runtime_of G) (G := W))) items after_

/-- `def line(a, b, …): return [a, b, …]`: the names of the variables and the positions decide nothing. -/
def lineCode (names : List (String × Nat)) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.list (names.mapIdx fun i n => LeanPython.VM.E.loc i n.1 n.2).toArray)] lines susp

/-- **`line(a, b, …)`, from its call, for any number of arguments**: a new list, with these very values in this order; every list and dict that lived holds what it held (`Stock.list_old`). -/
theorem line_call {f : U} {fd : FuncData} {vs : List Value} {names : List (String × Nat)} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info vs.length) (slots : vs.length ≤ fd.code.info.slotNames.size)
    (room : d < X.limit) (code : fd.code.body = lineCode names lines susp) (count : names.length = vs.length) (real : ∀ v ∈ vs, v ≠ .unbound) (fits : ∀ v ∈ vs, X.quiet s.isList s.isDict v) (more : 0 < s.left) :
    Makes (fun s => Any.Told A s F d) s (callFunc f vs.toArray #[]) fun v s' => ∃ r, v = .list r ∧ ¬s.live r ∧ s' = { s.list r vs.toArray with vars := Vars.of vs.toArray } := by
  have R := runtime_of G
  refine makes_call R fn (by simpa using usual) (by simpa using fits) room fun fr _ fc _ _ => ?_
  have still (t : Stock) : Still fr (Any.Told A t (opened F fr t.vars) (d + 1)) := (calls_iff.2 (Any.held_calls R (Any.on_ F fr _))).toStill
  rw [fc, code]
  let s0 : Stock := { s with vars := Vars.of vs.toArray }
  have items : Items (fun s => Any.Told A s (opened F fr s.vars) (d + 1)) fr s0 (names.mapIdx fun i n => LeanPython.VM.E.loc i n.1 n.2) fun us t => us = vs ∧ t = s0 := by
    refine .reads (by simp [count]) fun i h1 h2 => ?_
    have at_ : Vars.of vs.toArray i = vs[i] := by simp [Vars.of, h2]
    refine ⟨by simp [LeanPython.VM.E.starred], ?_⟩
    have := does_loc_eval (n := (names[i]'(by omega)).1) (p := (names[i]'(by omega)).2) (locals_iff.2 (Any.held_locals R (s := s0) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of vs.toArray) (i := i) (by rw [fc]; omega)
      (by rw [at_]; exact real _ (List.getElem_mem h2))
    simpa [at_] using this
  intro w hw
  obtain ⟨v, s', t, run, made, pt⟩ := told_display G (W := fun σ => opened F fr σ) items (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨more, fits⟩) _ ((still s0).pos_keeps lines[0]! _ ((still s0).quiet_keeps _ hw))
  refine ⟨v, s', _, body_ret fr _ lines susp 0 (by simp) _ rfl w _ t _ v (says_of attending _ _ ((still s0).quiet _ hw)) run (says_of attending _ _ ((still s').quiet _ pt)), ?_, (still s').quiet_keeps _ pt⟩
  obtain ⟨r, a, b, c⟩ := displayed_iff.1 made
  exact ⟨r, a, b, by rw [c]; rfl⟩
end

namespace Model
/-- **The law that names the new list is refused**: that a display gives one cell `r`, in every world of which something is told. The list that was made before is told to live, and the next one is none of those. `tick`, `new_`, `list_`: laws of `Any.Core`, of any machine. -/
theorem one_cell_refused {W : Type} (k : Shop W) (X : Facts) (A : Life → W → Prop) (tick : ∀ (L : Life) w, 0 < L.left → A L w → A (L.less 1) (k.tick w)) (new_ : ∀ (L : Life) a w, A L w → ¬L.isLive (k.cell a w).1)
    (list_ : ∀ (L : Life) a w, A L w → (∀ v ∈ a, X.quiet L.isList L.isDict v) → A { L.list (k.cell a w).1 a with isList := fun u => L.isList u ∨ u = (k.cell a w).1 } (k.cell a w).2)
    (r : U) (one : ∀ L w, 0 < L.left → A L w → (k.cell #[] (k.tick w)).1 = r) (L : Life) (two : 2 ≤ L.left) (w : W) : ¬A L w := fun h => by
  have h1 := list_ _ #[] _ (tick L w (by omega) h) (by simp)
  have e1 := one L w (by omega) h
  rw [e1] at h1
  have more : 0 < L.left - 1 := by omega
  have h2 := tick _ _ more h1
  have e2 := one _ _ more h1
  exact new_ _ #[] _ h2 (by rw [e2]; exact .inl (.inr rfl))
/-- **The law that lets any item in is refused** (`list_` without `fits`): a list whose item has a finalizer would be told as any other, and then its end, which is told to run no code, gives the alert. `loud`: a class of which nothing is told. -/
theorem loud_item_refused (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (c : U) (loud : ¬X.tame c) (loud' : ¬X.mild c) (A : Life → Store → Prop) (quiet : ∀ L w, A L w → ((running X names ve args).attending w).1 = false)
    (tick : ∀ (L : Life) w, 0 < L.left → A L w → A (L.less 1) ((makes X names).tick w)) (ends : ∀ (L : Life) v, X.quiet L.isList L.isDict v → Stays (A L) ((running X names ve args).mem.letGo v))
    (list_ : ∀ (L : Life) a w, A L w → A { L.list ((makes X names).cell a w).1 a with isList := fun u => L.isList u ∨ u = ((makes X names).cell a w).1 } ((makes X names).cell a w).2)
    (L : Life) (more : 0 < L.left) (w : Store) : ¬A L w := fun h => by
  let a : Array Value := #[.obj (.cls c) c .unbound]
  let t := (makes X names).tick w
  let u := ((makes X names).cell a t).2
  let r := ((makes X names).cell a t).1
  have two := quiet _ _ (ends _ (.list r) (.list (Or.inr rfl)) _ (list_ _ a t (tick L w more h)))
  have alert : (u.ends X (· = .list r)).alert = true :=
    Store.ends_some rfl (.list (v := .obj (.cls c) c .unbound) (by show _ ∈ u.lists r; rw [show u.lists r = a from Heap.at_same ..]; simp [a]) (.inst loud loud'))
  have : ((u.ends X (· = .list r)).alert || _) = false := two
  rw [alert] at this; cases this
end Model
end LeanPython.VM.Kernel
