/- The import of a module that has constants beside its `def`s, and a docstring: `limit = 3` is one statement, `__doc__ = "…"` the same one, over the `None` that a new module has there. Each `def` finds its function, each constant its value.
After `KernelNote.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelNote
import LeanPython.VM.KernelInt
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open M

/-- **The law of a constant that a module writes under a name**, beside those of `Any.Loads`, for the same `B`. `u`: what the name has before, `unbound` where it has nothing. Both are light: to let go of `u` runs no code, and `v` holds no cell that `B` tells of. -/
structure Any.Consts {W : Type} (put : Nm → Value → W → Option W) (B : Loading → W → Prop) : Prop where
  const_ : ∀ I (n : Nm) u v w, n.h = hashOf (key n) → I.names n.s = some u → light u = true → light v = true → v ≠ .unbound → B I w → ∃ t, put n v w = some t ∧ B (I.name n.s v) t
/-- The law, of the interpreter, for the module whose names are in `g`. -/
abbrev Consts (g : U) (B : Loading → World → Prop) : Prop := Any.Consts (fun n v w => passed (view (putStr g n v) w)) B

/-- A statement of such a module. -/
inductive Item where
  | fn (d : Header)
  | const (n : Nm) (v : Value)
  /-- `pass`, and what the compiler leaves of a constant that stands alone, as the text of a docstring does once `__doc__` has it. -/
  | pass
/-- The name that it writes, if any. -/
def Item.names : Item → List String | .fn d => [d.name.s] | .const n _ => [n.s] | .pass => []
def Item.stmt : Item → S | .fn d => d.stmt | .const n v => .assign #[.name n] (.const v) | .pass => .pass
def Item.block (l : List (Item × Nat)) (susp : Bool) : Block := .mk (l.map (·.1.stmt)).toArray (l.map (·.2)).toArray susp
/-- What the theorem asks of a statement; `k`: how many aliases it makes. -/
inductive Item.Fits (K : Tools) (N : Nm → Value → Prop) : Item → Nat → Prop where
  | fn {d : Header} {k : Nat} (n : d.Noted K N k) : Fits K N (.fn d) k
  | const {n : Nm} {v : Value} (hash : n.h = hashOf (key n)) (l : light v = true) (some_ : v ≠ .unbound) : Fits K N (.const n v) 0
  | pass : Fits K N .pass 0
/-- What the name may have before: a `def` takes a new name, a constant may also take the place of a light value. -/
def Item.Free (I : Loading) (i : Item) : Prop := match i with
  | .fn d => I.names d.name.s = some .unbound
  | .const n _ => ∃ u, I.names n.s = some u ∧ light u = true
  | .pass => True

section
variable {K : Tools} {g : U} {b : Value} {fr : Frame} {C : Desk → World → Prop} (right : K.Right) (H : Notes K g fr.builtins C) (P : ∀ (left : Nat) (T : U → Option Alias), Consts g fun I => C ⟨left, I, T⟩)
  (top : Topmost fr g b) {N : Nm → Value → Prop}

/-- **The statement `NAME = constant` ends**, and the name has the value. -/
theorem const_ends {B : Loading → World → Prop} (L : Loads g B) (P : Consts g B) (top : Topmost fr g b) {I : Loading} {n : Nm} {u v : Value} (hash : n.h = hashOf (key n)) (was : I.names n.s = some u) (lu : light u = true)
    (lv : light v = true) (some_ : v ≠ .unbound) {w : World} (h : B I w) : ∃ t, view (execB fr (.assign #[.name n] (.const v))) w = .ok .next t ∧ B (I.name n.s v) t := by
  have q : (attending w).val = false := L.quiet _ _ h
  obtain ⟨t, put, last⟩ := P.const_ I n u v _ hash was lu lv some_ (L.quiet_keeps _ _ h)
  refine ⟨t, ?_, last⟩
  have wrote : view (putStr g n v) (after attending w) = .ok () t := by
    generalize view (putStr g n v) (after attending w) = x at put ⊢
    cases x with
    | ok a t => simp only [passed, Option.some.injEq] at put; rw [put]
    | err t => cases put
    | never => cases put
  have value := quick_const fr v w
  rw [execB.eq_def]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero]
  simp only [view_bind, value, End.next, view_lift]
  simp only [q, Bool.false_eq_true, ↓reduceIte, view_bind, assigns_name top]
  erw [wrote]
  exact view_pure ..

/-- What the name of a statement finds where the module ends; `T`: the aliases that the annotations have made. -/
def Item.Found (N : Nm → Value → Prop) (fr : Frame) (T : U → Option Alias) (J : Loading) : Item → Prop
  | .fn d => ∃ r a an, J.names d.name.s = some (.func r) ∧ J.funcs r = some (Header.data { d with an } fr a) ∧ d.Holds N T an
  | .const n v => J.names n.s = some v
  | .pass => True
/-- What stays from one statement to the next: the functions, and the names that are not written again. -/
def Loading.Kept (I J : Loading) (l : List (Item × Nat)) : Prop :=
  (∀ r fd, I.funcs r = some fd → J.funcs r = some fd) ∧ ∀ s, s ∉ l.flatMap (·.1.names) → J.names s = I.names s

include right H P top in
/-- **The import of a module of `def`s and constants ends.** `cost`: how many aliases a statement makes; the import has room for them all. Each name is written once, and none is read by an annotation. -/
theorem items_end (susp : Bool) (all : List (Item × Nat)) (cost : Item → Nat) : ∀ (l : List (Item × Nat)) (i : Nat), all.drop i = l → ∀ (D : Desk), D.made.names builtinsNm.s = some b → (∀ n v, N n v → K.Finds D.made n v) →
    (∀ x ∈ l, x.1.Fits K N (cost x.1) ∧ x.1.Free D.made ∧ builtinsNm.s ∉ x.1.names ∧ ∀ n v, N n v → n.s ∉ x.1.names) → (l.flatMap (·.1.names)).Nodup → (l.map (cost ·.1)).sum ≤ D.left → ∀ w, C D w →
    ∃ J T t, view (bodyFrom fr (Item.block all susp) i) w = .ok .none t ∧ D.made.Kept J l ∧ (∀ x ∈ l, x.1.Found N fr T J) ∧ Larger D.aliases T ∧ C ⟨D.left - (l.map (cost ·.1)).sum, J, T⟩ t
  | [], i, at_, D, _, _, _, _, _, w, h => by
    refine ⟨D.made, D.aliases, w, ?_, ⟨fun _ _ h => h, fun _ _ => rfl⟩, nofun, fun _ _ h => h, h⟩
    have : all.length ≤ i := List.drop_eq_nil_iff.1 at_
    rw [Item.block, bodyFrom.eq_1]
    simp only [List.size_toArray, List.length_map, dite_eq_right (show ¬i < all.length by omega), view_pure]
  | (x, p) :: l, i, at_, D, is, finds, plain, once, room, w, h => by
    have lt : i < all.length := Nat.lt_of_not_le fun le => by rw [List.drop_eq_nil_of_le le] at at_; cases at_
    rw [List.drop_eq_getElem_cons lt] at at_
    obtain ⟨this, rest⟩ := List.cons.inj at_
    rw [List.flatMap_cons, List.nodup_append] at once
    obtain ⟨_, once, apart_⟩ := once
    simp only [List.map_cons, List.sum_cons] at room ⊢
    obtain ⟨fits, free, other, apart⟩ := plain _ List.mem_cons_self
    simp only at fits free other apart
    have L := H.loads D.left D.aliases
    have q : (attending w).val = false := L.quiet D.made w h
    have h1 := L.pos_keeps D.made (all.map (·.2)).toArray[i]! _ (L.quiet_keeps D.made w h)
    -- one statement: it writes its name and no other, and keeps the functions
    have one : ∃ I T t, view (execB fr x.stmt) (setPos (all.map (·.2)).toArray[i]! (attending w).state).state = .ok .next t ∧ Larger D.aliases T ∧ C ⟨D.left - cost x, I, T⟩ t ∧ x.Found N fr T I ∧
        (∀ r fd, D.made.funcs r = some fd → I.funcs r = some fd) ∧ ∀ s, s ∉ x.names → I.names s = D.made.names s := by
      cases x with
      | fn d =>
        cases fits with | fn noted =>
        obtain ⟨an, t0, given, T, larger, h2, worth⟩ := header_ends right H top noted D _ finds (Nat.le_trans (Nat.le_add_right _ _) room) h1
        obtain ⟨r, a, t, run, new, h3⟩ := def_ends_noted (H.loads (D.left - cost (.fn d)) T) top is (d := { d with an }) ⟨noted.hash, noted.kw, noted.ns, noted.caps⟩ free given h2
        refine ⟨_, T, t, run, larger, h3, ⟨r, a, an, by simp [Loading.name], by simp [Loading.name, Loading.func], worth⟩, fun q fd k => ?_, fun s ne => ?_⟩
        · have ne : q ≠ r := by rintro rfl; rw [new] at k; cases k
          simp only [Loading.name, Loading.func, ne, ↓reduceIte]; exact k
        · exact if_neg fun e => ne (by simp [Item.names, e])
      | const n v =>
        obtain ⟨u, was, lu⟩ := free
        generalize e : cost (.const n v) = k at fits ⊢
        cases fits with | const hash lv some_ =>
        obtain ⟨t, run, h3⟩ := const_ends L (P D.left D.aliases) top hash was lu lv some_ h1
        exact ⟨_, D.aliases, t, run, fun _ _ h => h, h3, by simp [Item.Found, Loading.name], fun _ _ k => k, fun s ne => if_neg fun e => ne (by simp [Item.names, e])⟩
      | pass =>
        generalize e : cost .pass = k at fits ⊢
        cases fits
        exact ⟨D.made, D.aliases, _, by rw [Item.stmt, execB.eq_def]; exact view_pure .., fun _ _ h => h, h1, trivial, fun _ _ k => k, fun _ _ => rfl⟩
    obtain ⟨I, T, t, run, larger, h3, found, funcs, names⟩ := one
    obtain ⟨J, T', u, go, kept, all_, larger', last⟩ := items_end susp all cost l (i + 1) rest ⟨D.left - cost x, I, T⟩ (by rw [names _ other]; exact is)
      (fun n v m => by
        obtain ⟨hash, ok, found⟩ := finds n v m
        exact ⟨hash, ok, by simp only [names _ (apart n v m)]; exact found⟩)
      (fun y m => by
        obtain ⟨p1, p2, p3, p4⟩ := plain y (List.mem_cons_of_mem _ m)
        refine ⟨p1, ?_, p3, p4⟩
        have this (s : String) (here : s ∈ y.1.names) := names s fun e => apart_ s e s (List.mem_flatMap.2 ⟨y, m, here⟩) rfl
        obtain ⟨y, py⟩ := y
        cases y with
        | fn d => exact (this d.name.s (by simp [Item.names])).trans p2
        | const n v => obtain ⟨u, was, lu⟩ := p2; exact ⟨u, (this n.s (by simp [Item.names])).trans was, lu⟩
        | pass => trivial)
      once (by show _ ≤ D.left - cost x; omega) t h3
    refine ⟨J, T', u, ?_, ⟨fun r fd k => kept.1 _ _ (funcs _ _ k), fun s ne => ?_⟩, fun y m => ?_, larger.trans larger', ?_⟩
    · rw [Item.block] at go ⊢
      rw [bodyFrom.eq_1]
      simp only [List.size_toArray, List.length_map, dite_eq_left lt, List.getElem_toArray, List.getElem_map, this]
      simp only [view_bind, view_lift, End.next, q, Bool.false_eq_true, ↓reduceIte]
      cases x <;> simp only [Item.stmt, Header.stmt] at run go ⊢ <;> simp only [view_bind, run, End.next] <;> exact go
    · rw [List.flatMap_cons, List.mem_append, not_or] at ne
      rw [kept.2 s ne.2, names s ne.1]
    · rcases List.mem_cons.1 m with rfl | m
      · have same (s : String) (here : s ∈ x.names) := kept.2 s fun e => apart_ s here s e rfl
        cases x with
        | fn d => obtain ⟨r, a, an, n, f, o⟩ := found; exact ⟨r, a, an, (same _ (by simp [Item.names])).trans n, kept.1 _ _ f, o.grows larger'⟩
        | const n v => exact (same _ (by simp [Item.names])).trans found
        | pass => trivial
      · exact all_ y m
    · have e : D.left - (cost x + (l.map (cost ·.1)).sum) = D.left - cost x - (l.map (cost ·.1)).sum := by omega
      rw [e]; exact last

include right H P top in
/-- **From the text to the cells, with constants**, of the memory itself: the import ends by `None`; the name of each `def` finds its function, as `noted_holds` says; the name of each constant finds its value; the aliases of the annotations are what the text says. -/
theorem items_hold (susp : Bool) {l : List (Item × Nat)} (cost : Item → Nat) {D : Desk} (is : D.made.names builtinsNm.s = some b) (finds : ∀ n v, N n v → K.Finds D.made n v)
    (plain : ∀ x ∈ l, x.1.Fits K N (cost x.1) ∧ x.1.Free D.made ∧ builtinsNm.s ∉ x.1.names ∧ ∀ n v, N n v → n.s ∉ x.1.names) (once : (l.flatMap (·.1.names)).Nodup) (room : (l.map (cost ·.1)).sum ≤ D.left)
    {w : World} (h : C D w) :
    ∃ T t, view (bodyFrom fr (Item.block l susp) 0) w = .ok .none t ∧
      (∀ d p, (.fn d, p) ∈ l → ∃ r a an, (dictStr g d.name.h d.name.s t).val = .func r ∧ (rdFunc r t).val = Header.data { d with an } fr a ∧ d.Holds N T an) ∧
      (∀ n v p, (.const n v, p) ∈ l → (dictStr g n.h n.s t).val = v) ∧ ∀ u x, T u = some x → ((u.ref Alias).get t).val = x := by
  obtain ⟨J, T, t, run, _, all, _, last⟩ := items_end right H P top susp l cost l 0 rfl D is finds plain once room w h
  have L := H.loads (D.left - (l.map (cost ·.1)).sum) T
  refine ⟨T, t, run, fun d p m => ?_, fun n v p m => ?_, fun u x k => H.held_ _ u x t k last⟩
  · obtain ⟨r, a, an, name, func, kept⟩ := all _ m
    cases (plain _ m).1 with | fn noted =>
    exact ⟨r, a, an, L.ask_ J d.name _ t noted.hash name last, L.holds J r _ t func last, kept⟩
  · have fits := (plain _ m).1
    generalize cost _ = k at fits
    cases fits with | const hash _ _ => exact L.ask_ J n _ t hash (all _ m) last
end

namespace Model
open Classical in
/-- **The law holds together with those of `Notes` and `Loads`**: in the memory of `Model.notes`, told of by the same `Room.Tells`. That theorem has a module with any names: with `None` under `__doc__`, as a new one, too. -/
theorem consts (cells : Nat → U) (left : Nat) (T : U → Option Alias) :
    Any.Consts (fun n v w => some { w with names := fun m => if m = n.s then some v else w.names m }) fun I => Room.Tells cells ⟨left, I, T⟩ where
  const_ I n u v w _ _ _ _ _ h := by
    refine ⟨_, rfl, h.1, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    show (fun m => if m = n.s then some v else w.names m) = _
    rw [h.2.1]; rfl
end Model
end LeanPython.VM.Kernel
