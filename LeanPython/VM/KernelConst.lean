/- The import of a module that has constants beside its `def`s, and a docstring: `limit = 3` is one statement, `__doc__ = "…"` the same one, over the `None` that a new module has there. Each `def` finds its function, each constant its value. `__all__ = ["one"]` too: a list of constants, made there.
After `KernelNote.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelNote
import LeanPython.VM.KernelInt
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open M

/-- The lists that the body of a module has made, each with what it holds. -/
abbrev Lists_ : Type := U → Option (Array Value)
open Classical in
noncomputable def Lists_.with (V : Lists_) (r : U) (a : Array Value) : Lists_ := fun u => if u = r then some a else V u
/-- **The laws of a list that is made of light values**, as those of an alias (`Any.Notes`): its cell is none of the lists that `C` tells of, and it holds what it was given for as long as `C` tells of it. -/
structure Any.Listed {W : Type} (new : Array Value → Step W U) (held : U → Step W (Array Value)) (C : Lists_ → Desk → W → Prop) : Prop where
  fresh_ : ∀ V D a w, C V D w → V (new a w).1 = none
  list_ : ∀ V D a w, (∀ x ∈ a, light x = true) → C V D w → C (V.with (new a w).1 a) D (new a w).2
  content_ : ∀ V D r a w, V r = some a → C V D w → (held r w).1 = a
abbrev Listed (C : Lists_ → Desk → World → Prop) : Prop := Any.Listed (fun a => act (listNew a)) (fun r => act (r.ref (Array Value)).get) C
/-- What is told of lists stays, and others may come. -/
def More (V V' : Lists_) : Prop := ∀ r a, V r = some a → V' r = some a

/-- A statement of such a module. -/
inductive Item where
  | fn (d : Header)
  | const (n : Nm) (v : Value)
  /-- `NAME = [constant, …]`. -/
  | list (n : Nm) (vs : List Value)
  /-- `pass`, and what the compiler leaves of a constant that stands alone, as the text of a docstring does once `__doc__` has it. -/
  | pass
/-- The name that it writes, if any. -/
def Item.names : Item → List String | .fn d => [d.name.s] | .const n _ | .list n _ => [n.s] | .pass => []
def Item.stmt : Item → S | .fn d => d.stmt | .const n v => .assign #[.name n] (.const v) | .list n vs => .assign #[.name n] (.list (vs.map E.const).toArray) | .pass => .pass
def Item.block (l : List (Item × Nat)) (susp : Bool) : Block := .mk (l.map (·.1.stmt)).toArray (l.map (·.2)).toArray susp
/-- The code of a `def`. -/
def Item.codes : Item → List Code | .fn d => [d.code] | _ => []
/-- What the theorem asks of a statement; `k`: how many aliases it makes. -/
inductive Item.Fits (K : Tools) (N : Nm → Value → Prop) : Item → Nat → Prop where
  | fn {d : Header} {k : Nat} (n : d.Noted K N k) : Fits K N (.fn d) k
  | const {n : Nm} {v : Value} (hash : n.h = hashOf (key n)) (some_ : v ≠ .unbound) : Fits K N (.const n v) 0
  /-- The list is one object more. -/
  | list {n : Nm} {vs : List Value} (hash : n.h = hashOf (key n)) (l : ∀ v ∈ vs, light v = true) : Fits K N (.list n vs) 1
  | pass : Fits K N .pass 0
/-- What the name may have before: a `def` takes a new name, a constant may also take the place of a light value. -/
def Item.Free (I : Loading) (i : Item) : Prop := match i with
  | .fn d => I.names d.name.s = some .unbound
  | .const n _ | .list n _ => ∃ u, I.names n.s = some u ∧ light u = true
  | .pass => True

section
variable {K : Tools} {F : List Code} {g : U} {b : Value} {fr : Frame} {C : Lists_ → Desk → World → Prop} (right : K.Right) (H : ∀ V, Notes K F g fr.builtins (C V)) (Q : Listed C)
  (top : Topmost fr g b) {N : Nm → Value → Prop}

/-- **The statement `NAME = e` ends**, where `e` gives a value and the name has nothing or a light value, and the name has the value. -/
theorem writes_ends {B : Loading → World → Prop} (L : Loads F g B) (top : Topmost fr g b) {I : Loading} {n : Nm} {u v : Value} {e : E} (hash : n.h = hashOf (key n)) (was : I.names n.s = some u) (lu : light u = true)
    (some_ : v ≠ .unbound) {w0 w : World} (value : view (quick evalB fr e) w0 = .ok v w) (h : B I w) : ∃ t, view (execB fr (.assign #[.name n] e)) w0 = .ok .next t ∧ B (I.name n.s v) t := by
  have q : (attending w).val = false := L.quiet _ _ h
  obtain ⟨t, put, last⟩ := L.write_ I n u v _ hash was lu some_ (L.quiet_keeps _ _ h)
  refine ⟨t, ?_, last⟩
  have wrote : view (putStr g n v) (after attending w) = .ok () t := by
    generalize view (putStr g n v) (after attending w) = x at put ⊢
    cases x with
    | ok a t => simp only [passed, Option.some.injEq] at put; rw [put]
    | err t => cases put
    | never => cases put
  rw [execB.eq_def]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero]
  simp only [view_bind, value, End.next, view_lift]
  simp only [q, Bool.false_eq_true, ↓reduceIte, view_bind, assigns_name top]
  erw [wrote]
  exact view_pure ..

/-- `[constant, …]`: the count, then a new cell. -/
theorem list_value (H : ∀ V, Notes K F g fr.builtins (C V)) (Q : Listed C) {V : Lists_} {D : Desk} {vs : List Value} (l : ∀ v ∈ vs, light v = true) (room : 0 < D.left) {w : World} (h : C V D w) :
    ∃ r t, view (quick evalB fr (.list (vs.map E.const).toArray)) w = .ok (.list r) t ∧ V r = none ∧ C (V.with r vs.toArray) D.less t := by
  have h1 := (H V).tick_ D w room h
  refine ⟨_, _, ?_, Q.fresh_ V _ vs.toArray _ h1, Q.list_ V _ vs.toArray _ (by simpa using l) h1⟩
  have notes : ∀ vs : List Value, NoteList K (fun _ _ => False) (vs.map E.const) 0 := fun vs => by
    induction vs with
    | nil => exact .nil
    | cons v vs ih => exact .cons (j := 0) (.const v) ih
  have all : ∀ (vs : List Value) (w : World), view ((vs.map E.const).mapM (eval fr)) w = .ok vs w := fun vs => by
    induction vs with
    | nil => intro w; exact view_pure ..
    | cons v vs ih =>
      intro w
      have one : view (eval fr (.const v)) w = .ok v w := by rw [eval.eq_1, evalB.eq_def]; exact view_pure ..
      simp only [List.map_cons, List.mapM_cons, view_bind, one, End.next, ih, view_pure]
  show view (evalB fr _) w = _
  rw [evalB.eq_def]
  simp only []
  rw [evalRare.eq_def]
  simp only [star_notes (notes vs), view_bind, all, End.next, view_pure, view_lift]
  rfl

/-- What the name of a statement finds where the module ends; `V`: the lists that have been made, `T`: the aliases that the annotations have made. -/
def Item.Found (N : Nm → Value → Prop) (fr : Frame) (V : Lists_) (T : U → Option Alias) (J : Loading) : Item → Prop
  | .fn d => ∃ r a an, J.names d.name.s = some (.func r) ∧ J.funcs r = some (Header.data { d with an } fr a) ∧ d.Holds N T an
  | .const n v => J.names n.s = some v
  | .list n vs => ∃ r, J.names n.s = some (.list r) ∧ V r = some vs.toArray
  | .pass => True
/-- What stays from one statement to the next: the functions, and the names that are not written again. -/
def Loading.Kept (I J : Loading) (l : List (Item × Nat)) : Prop :=
  (∀ r fd, I.funcs r = some fd → J.funcs r = some fd) ∧ ∀ s, s ∉ l.flatMap (·.1.names) → J.names s = I.names s

include right H Q top in
/-- **The import of a module of `def`s and constants ends.** `cost`: how many aliases a statement makes; the import has room for them all. Each name is written once, and none is read by an annotation. -/
theorem items_end (susp : Bool) (all : List (Item × Nat)) (cost : Item → Nat) : ∀ (l : List (Item × Nat)) (i : Nat), all.drop i = l → ∀ (V : Lists_) (D : Desk), D.made.names builtinsNm.s = some b → (∀ n v, N n v → K.Finds D.made n v) →
    (∀ x ∈ l, x.1.Fits K N (cost x.1) ∧ x.1.Free D.made ∧ builtinsNm.s ∉ x.1.names ∧ ∀ n v, N n v → n.s ∉ x.1.names) → (l.flatMap (·.1.names)).Nodup → (∀ x ∈ l, ∀ c ∈ x.1.codes, c ∈ F) → (l.map (cost ·.1)).sum ≤ D.left → ∀ w, C V D w →
    ∃ V' J T t, view (bodyFrom fr (Item.block all susp) i) w = .ok .none t ∧ D.made.Kept J l ∧ (∀ x ∈ l, x.1.Found N fr V' T J) ∧ Larger D.aliases T ∧ More V V' ∧ C V' ⟨D.left - (l.map (cost ·.1)).sum, J, T⟩ t
  | [], i, at_, V, D, _, _, _, _, _, _, w, h => by
    refine ⟨V, D.made, D.aliases, w, ?_, ⟨fun _ _ h => h, fun _ _ => rfl⟩, nofun, fun _ _ h => h, fun _ _ h => h, h⟩
    have : all.length ≤ i := List.drop_eq_nil_iff.1 at_
    rw [Item.block, bodyFrom.eq_1]
    simp only [List.size_toArray, List.length_map, dite_eq_right (show ¬i < all.length by omega), view_pure]
  | (x, p) :: l, i, at_, V, D, is, finds, plain, once, known, room, w, h => by
    have lt : i < all.length := Nat.lt_of_not_le fun le => by rw [List.drop_eq_nil_of_le le] at at_; cases at_
    rw [List.drop_eq_getElem_cons lt] at at_
    obtain ⟨this, rest⟩ := List.cons.inj at_
    rw [List.flatMap_cons, List.nodup_append] at once
    obtain ⟨_, once, apart_⟩ := once
    simp only [List.map_cons, List.sum_cons] at room ⊢
    obtain ⟨fits, free, other, apart⟩ := plain _ List.mem_cons_self
    simp only at fits free other apart
    have L := (H V).loads D.left D.aliases
    have q : (attending w).val = false := L.quiet D.made w h
    have h1 := L.pos_keeps D.made (all.map (·.2)).toArray[i]! _ (L.quiet_keeps D.made w h)
    -- one statement: it writes its name and no other, and keeps the functions
    have one : ∃ V' I T t, view (execB fr x.stmt) (setPos (all.map (·.2)).toArray[i]! (attending w).state).state = .ok .next t ∧ Larger D.aliases T ∧ More V V' ∧ C V' ⟨D.left - cost x, I, T⟩ t ∧ x.Found N fr V' T I ∧
        (∀ r fd, D.made.funcs r = some fd → I.funcs r = some fd) ∧ ∀ s, s ∉ x.names → I.names s = D.made.names s := by
      cases x with
      | fn d =>
        cases fits with | fn noted =>
        obtain ⟨an, t0, given, T, larger, h2, worth⟩ := header_ends right (H V) top noted D _ finds (Nat.le_trans (Nat.le_add_right _ _) room) h1
        obtain ⟨r, a, t, run, new, h3⟩ := def_ends_noted ((H V).loads (D.left - cost (.fn d)) T) top is (d := { d with an }) ⟨noted.hash, noted.kw, noted.ns, noted.caps⟩ (known _ List.mem_cons_self _ (List.mem_singleton.2 rfl)) free given h2
        refine ⟨V, _, T, t, run, larger, fun _ _ h => h, h3, ⟨r, a, an, by simp [Loading.name], by simp [Loading.name, Loading.func], worth⟩, fun q fd k => ?_, fun s ne => ?_⟩
        · have ne : q ≠ r := by rintro rfl; rw [new] at k; cases k
          simp only [Loading.name, Loading.func, ne, ↓reduceIte]; exact k
        · exact if_neg fun e => ne (by simp [Item.names, e])
      | const n v =>
        obtain ⟨u, was, lu⟩ := free
        generalize e : cost (.const n v) = k at fits ⊢
        cases fits with | const hash some_ =>
        obtain ⟨t, run, h3⟩ := writes_ends L top hash was lu some_ (quick_const fr v _) h1
        exact ⟨V, _, D.aliases, t, run, fun _ _ h => h, fun _ _ h => h, h3, by simp [Item.Found, Loading.name], fun _ _ k => k, fun s ne => if_neg fun e => ne (by simp [Item.names, e])⟩
      | list n vs =>
        obtain ⟨u, was, lu⟩ := free
        generalize e : cost (.list n vs) = k at fits room ⊢
        cases fits with | list hash lv =>
        have some_ : 0 < D.left := by omega
        obtain ⟨r, t1, value, new, h2⟩ := list_value H Q lv some_ h1
        obtain ⟨t, run, h3⟩ := writes_ends ((H _).loads (D.left - 1) D.aliases) top hash was lu (v := .list r) nofun value h2
        refine ⟨_, _, D.aliases, t, run, fun _ _ h => h, fun q a k => ?_, h3, ⟨r, by simp [Loading.name], by simp [Lists_.with]⟩, fun _ _ k => k, fun s ne => ite_eq_right fun e => ne (by simp [Item.names, e])⟩
        have ne : q ≠ r := by rintro rfl; rw [new] at k; cases k
        simp only [Lists_.with, ne, ↓reduceIte]; exact k
      | pass =>
        generalize e : cost .pass = k at fits ⊢
        cases fits
        exact ⟨V, D.made, D.aliases, _, by rw [Item.stmt, execB.eq_def]; exact view_pure .., fun _ _ h => h, fun _ _ h => h, h1, trivial, fun _ _ k => k, fun _ _ => rfl⟩
    obtain ⟨V1, I, T, t, run, larger, more, h3, found, funcs, names⟩ := one
    obtain ⟨V', J, T', u, go, kept, all_, larger', more', last⟩ := items_end susp all cost l (i + 1) rest V1 ⟨D.left - cost x, I, T⟩ (by rw [names _ other]; exact is)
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
        | list n v => obtain ⟨u, was, lu⟩ := p2; exact ⟨u, (this n.s (by simp [Item.names])).trans was, lu⟩
        | pass => trivial)
      once (fun y m => known y (List.mem_cons_of_mem _ m)) (by show _ ≤ D.left - cost x; omega) t h3
    refine ⟨V', J, T', u, ?_, ⟨fun r fd k => kept.1 _ _ (funcs _ _ k), fun s ne => ?_⟩, fun y m => ?_, larger.trans larger', fun _ _ k => more' _ _ (more _ _ k), ?_⟩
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
        | list n vs => obtain ⟨r, name, holds⟩ := found; exact ⟨r, (same _ (by simp [Item.names])).trans name, more' _ _ holds⟩
        | pass => trivial
      · exact all_ y m
    · have e : D.left - (cost x + (l.map (cost ·.1)).sum) = D.left - cost x - (l.map (cost ·.1)).sum := by omega
      rw [e]; exact last

include right H Q top in
/-- **From the text to the cells, with constants**, of the memory itself: the import ends by `None`; the name of each `def` finds its function, as `noted_holds` says; the name of each constant finds its value, and that of a list one that holds what the text says; the aliases of the annotations are what the text says. -/
theorem items_hold (susp : Bool) {l : List (Item × Nat)} (cost : Item → Nat) {V : Lists_} {D : Desk} (is : D.made.names builtinsNm.s = some b) (finds : ∀ n v, N n v → K.Finds D.made n v)
    (plain : ∀ x ∈ l, x.1.Fits K N (cost x.1) ∧ x.1.Free D.made ∧ builtinsNm.s ∉ x.1.names ∧ ∀ n v, N n v → n.s ∉ x.1.names) (once : (l.flatMap (·.1.names)).Nodup) (known : ∀ x ∈ l, ∀ c ∈ x.1.codes, c ∈ F) (room : (l.map (cost ·.1)).sum ≤ D.left)
    {w : World} (h : C V D w) :
    ∃ T t, view (bodyFrom fr (Item.block l susp) 0) w = .ok .none t ∧
      (∀ d p, (.fn d, p) ∈ l → ∃ r a an, (dictStr g d.name.h d.name.s t).val = .func r ∧ (rdFunc r t).val = Header.data { d with an } fr a ∧ d.Holds N T an) ∧
      (∀ n v p, (.const n v, p) ∈ l → (dictStr g n.h n.s t).val = v) ∧
      (∀ n vs p, (.list n vs, p) ∈ l → ∃ r, (dictStr g n.h n.s t).val = .list r ∧ ((r.ref (Array Value)).get t).val = vs.toArray) ∧ ∀ u x, T u = some x → ((u.ref Alias).get t).val = x := by
  obtain ⟨V', J, T, t, run, _, all, _, _, last⟩ := items_end right H Q top susp l cost l 0 rfl V D is finds plain once known room w h
  have L := (H V').loads (D.left - (l.map (cost ·.1)).sum) T
  refine ⟨T, t, run, fun d p m => ?_, fun n v p m => ?_, fun n vs p m => ?_, fun u x k => (H V').held_ _ u x t k last⟩
  · obtain ⟨r, a, an, name, func, kept⟩ := all _ m
    cases (plain _ m).1 with | fn noted =>
    exact ⟨r, a, an, L.ask_ J d.name _ t noted.hash name last, L.holds J r _ t func last, kept⟩
  · have fits := (plain _ m).1
    generalize cost _ = k at fits
    cases fits with | const hash _ => exact L.ask_ J n _ t hash (all _ m) last
  · have fits := (plain _ m).1
    obtain ⟨r, name, holds⟩ := all _ m
    generalize cost _ = k at fits
    cases fits with | list hash _ => exact ⟨r, L.ask_ J n _ t hash name last, Q.content_ V' _ r _ t holds last⟩
end

namespace Model
/-! A memory inside another: `get` reads the inner one, `set` writes it, `R` says what the outer one has of its own. -/
section
variable {V W : Type} (get : W → V) (set : W → V → W)
def up {α : Type} (f : Step V α) : Step W α := fun w => ((f (get w)).1, set w (f (get w)).2)
def upBench (m : Bench V) : Bench W where
  odd := up get set m.odd
  built n := up get set (m.built n)
  rdCls r := up get set (m.rdCls r)
  kind n := up get set (m.kind n)
  own r := up get set (m.own r)
  type := up get set m.type
  low := up get set m.low
  rdFn u := up get set (m.rdFn u)
  hook := up get set m.hook
  tick w := set w (m.tick (get w))
  dict d := up get set (m.dict d)
  new a := up get set (m.new a)
  held u := up get set (m.held u)
/-- The laws of the import and of the annotations hold in the outer memory as they do in the inner one. -/
theorem upNotes (back : ∀ w t, get (set w t) = t) (R : W → Prop) (stay : ∀ w t, R w → R (set w t)) {K : Tools} {m : Bench V} {attending : Step V Bool} {setPos : Nat → V → V} {ask : Nm → Step V Value} {blank : Step V U} {new : FuncData → Step V U}
    {put : Nm → Value → V → Option V} {F : List Code} {watched : Step V Bool} {observing : Step V Nat} {rd : U → Step V FuncData} {C : Desk → V → Prop} (N : Any.Notes K m (Any.Loads attending setPos ask blank new put watched observing rd F) C) :
    Any.Notes K (upBench get set m) (Any.Loads (up get set attending) (fun p w => set w (setPos p (get w))) (fun n => up get set (ask n)) (up get set blank) (fun fd => up get set (new fd)) (fun n v w => (put n v (get w)).map (set w))
      (up get set watched) (up get set observing) (fun r => up get set (rd r)) F) (fun D w => C D (get w) ∧ R w) :=
  have on {D : Desk} {w : W} {t : V} (h : C D t) (r : R w) : C D (get (set w t)) ∧ R (set w t) := ⟨by rw [back]; exact h, stay _ _ r⟩
  { loads := fun n T => let L := N.loads n T
      { quiet := fun I w h => L.quiet I _ h.1, quiet_keeps := fun I w h => on (L.quiet_keeps I _ h.1) h.2, pos_keeps := fun I p w h => on (L.pos_keeps I p _ h.1) h.2, watched_ := fun I w h => L.watched_ I _ h.1, nobody := fun I w h => L.nobody I _ h.1
        blank_keeps := fun I w h => on (L.blank_keeps I _ h.1) h.2, new_ := fun I fd w h => L.new_ I fd _ h.1, made := fun I fd w known h => on (L.made I fd _ known h.1) h.2, holds := fun I r fd w is h => L.holds I r fd _ is h.1
        ask_ := fun I n v w hash is h => L.ask_ I n v _ hash is h.1, ask_keeps := fun I n w h => on (L.ask_keeps I n _ h.1) h.2
        write_ := fun I n u v w hash is lu some_ h => let ⟨t, e, p⟩ := L.write_ I n u v _ hash is lu some_ h.1; ⟨set w t, by simp only [e, Option.map_some], on p h.2⟩ }
    odd_ := fun D w h => N.odd_ D _ h.1
    odd_keeps := fun D w h => on (N.odd_keeps D _ h.1) h.2
    built_ := fun D n v w is h => N.built_ D n v _ is h.1
    built_keeps := fun D n w h => on (N.built_keeps D n _ h.1) h.2
    plain_ := fun D r x w is h => N.plain_ D r x _ is h.1
    kind_ := fun D n w is h => N.kind_ D n _ is h.1
    kind_keeps := fun D n w h => on (N.kind_keeps D n _ h.1) h.2
    own_ := fun D r tag u w is h => N.own_ D r tag u _ is h.1
    own_keeps := fun D r w h => on (N.own_keeps D r _ h.1) h.2
    type_ := fun D w h => N.type_ D _ h.1
    low_ := fun D w h => N.low_ D _ h.1
    low_keeps := fun D w h => on (N.low_keeps D _ h.1) h.2
    hands_ := fun D r x w is h => N.hands_ D r x _ is h.1
    hook_ := fun D w h => N.hook_ D _ h.1
    ends_ := fun D w h => N.ends_ D _ h.1
    tick_ := fun D w more h => on (N.tick_ D _ more h.1) h.2
    dict_keeps := fun D d w h => on (N.dict_keeps D d _ h.1) h.2
    new_ := fun D a w h => N.new_ D a _ h.1
    made_ := fun D a w h => on (N.made_ D a _ h.1) h.2
    held_ := fun D u a w is h => N.held_ D u a _ is h.1 }
end

/-- The memory of `Model.notes`, and beside it one for the lists: `made` cells, taken in turn from `cells`. -/
structure Lists (F : List Code) where
  room : Room F
  lists : Lists_
  made : Nat
noncomputable def Lists.make {F : List Code} (cells : Nat → U) (a : Array Value) : Step (Lists F) U := fun w => (cells w.made, { w with lists := w.lists.with (cells w.made) a, made := w.made + 1 })
open Classical in
/-- **All the laws of `items_hold` hold together**: those of `Notes`, with those of `Loads`, and of the lists; of a module that has no function yet, whatever its dict has by its names, with room for 1023 objects.
The functions and the aliases of that machine take one cell in two of `cells`, its lists the others.
**In any type `W` where the memories of that machine find room** (`keep`): in `World` itself, if it has as many worlds as there are such memories. `Lists F` holds no function of the world (`LeanPythonTest/Cantor.lean` looks), so that nothing says that it cannot; but what `World` is, Lean does not say, and this stays a condition; with `W := Lists F` and `id` it is gone. That `U` has cells without end (`cells`) is another, which the laws themselves ask.
The steps are any steps, not those of the interpreter: this shows that the form of the laws brings no contradiction, not that no code of `F` does, by what it runs (`LeanPythonTest/Cantor.lean`). -/
theorem items (K : Tools) (F : List Code) (cells : Nat → U) (apart : ∀ i j, cells i = cells j → i = j) {W : Type} (keep : Lists F → W) (one : ∀ a b, keep a = keep b → a = b) :
    ∃ (m : Bench W) (attending : Step W Bool) (setPos : Nat → W → W) (ask : Nm → Step W Value) (blank : Step W U) (new : FuncData → Step W U) (put : Nm → Value → W → Option W)
      (watched : Step W Bool) (observing : Step W Nat) (rd : U → Step W FuncData) (make : Array Value → Step W U) (held : U → Step W (Array Value)) (C : Lists_ → Desk → W → Prop),
    (∀ V, Any.Notes K m (Any.Loads attending setPos ask blank new put watched observing rd F) (C V)) ∧ Any.Listed make held C ∧
    ∀ names : String → Option Value, ∃ w, C (fun _ => none) ⟨1023, ⟨fun _ => none, names⟩, fun _ => none⟩ w := by
  have even : ∀ i j, cells (2 * i) = cells (2 * j) → i = j := fun i j e => by have := apart _ _ e; omega
  have odd : ∀ i j, cells (2 * i + 1) = cells (2 * j + 1) → i = j := fun i j e => by have := apart _ _ e; omega
  obtain ⟨N, start⟩ := Model.notes K F (fun i => cells (2 * i)) even
  let get (w : W) : Lists F := if h : ∃ a, keep a = w then Classical.choose h else ⟨⟨⟨fun _ => none, fun _ => none, 0⟩, fun _ => none, 0⟩, fun _ => none, 0⟩
  have back (a : Lists F) : get (keep a) = a := by
    have h : ∃ b, keep b = keep a := ⟨a, rfl⟩
    show (if h : ∃ b, keep b = keep a then Classical.choose h else _) = a
    rw [dite_eq_left h]; exact one _ _ (Classical.choose_spec h)
  let Own (V : Lists_) (w : Lists F) : Prop := w.lists = V ∧ ∀ u, V u ≠ none → ∃ i, i < w.made ∧ u = cells (2 * i + 1)
  have inner (V : Lists_) := upNotes (fun w : Lists F => w.room) (fun w t => { w with room := t }) (fun _ _ => rfl) (Own V) (fun _ _ h => h) N
  refine ⟨_, _, _, _, _, _, _, _, _, _, up get (fun _ => keep) ∘ Lists.make fun i => cells (2 * i + 1), fun r => up get (fun _ => keep) fun w => ((w.lists r).getD #[], w), _,
    fun V => upNotes get (fun _ => keep) (fun _ => back) (fun _ => True) (fun _ _ h => h) (inner V), ⟨fun V D a w h => ?_, fun V D a w _ h => ?_, fun V D r a w is h => ?_⟩, fun names => ?_⟩
  · refine Classical.byContradiction fun no => ?_
    obtain ⟨i, l, is⟩ := h.1.2.2 _ no; have := odd _ _ is; omega
  · refine ⟨?_, trivial⟩
    show _ ∧ _
    rw [show get (((up get fun _ => keep) ∘ Lists.make fun i => cells (2 * i + 1)) a w).2 = (Lists.make (fun i => cells (2 * i + 1)) a (get w)).2 from back _]
    refine ⟨h.1.1, ?_, fun u is => ?_⟩
    · show (get w).lists.with _ a = _; rw [h.1.2.1]; rfl
    · by_cases e : u = cells (2 * (get w).made + 1)
      · exact ⟨(get w).made, Nat.lt_succ_self _, e⟩
      · obtain ⟨i, l, is'⟩ := h.1.2.2 u (by simpa [Lists_.with, Lists.make, up, e] using is)
        exact ⟨i, Nat.lt_succ_of_lt l, is'⟩
  · show ((get w).lists r).getD _ = a; rw [h.1.2.1, is]; rfl
  · obtain ⟨w, h⟩ := start names
    refine ⟨keep ⟨w, fun _ => none, 0⟩, ?_, trivial⟩
    show _ ∧ _
    rw [back]; exact ⟨h, rfl, fun _ no => absurd rfl no⟩
end Model
end LeanPython.VM.Kernel
