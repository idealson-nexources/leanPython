/- Attributes of an instance of an ordinary class, in the evaluator that runs: `x.n`, `x.n = e`, `x.n += e`, `x.n.append(v)`, `x.m(…)` and a property. The attributes are the pairs of the
dict of the instance (`KernelDict.lean`). Nothing of the program imports this file. `docs/kernel.md` says what the theorems rest on. -/
import LeanPython.VM.KernelDict
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp)

/-- The key of a name. -/
abbrev key (n : Nm) : Value := mkText n.s
theorem plain_key (n : Nm) : plain (key n) = true := by unfold key mkText; split <;> rfl
theorem light_key (n : Nm) : light (key n) = true := by unfold key mkText; split <;> rfl

theorem look_live {d : Dict} {k v : Value} (h : look (pairs d) k = some v) : v ≠ .unbound := by
  have pl : place d k ≠ none := fun e => by rw [(place_absent d k).1 e] at h; cases h
  obtain ⟨i, at_⟩ := Option.ne_none_iff_exists'.1 pl
  obtain ⟨_, live, l, -⟩ := place_there d k i at_
  rw [l] at h; injection h with h; exact h ▸ live

/-- The instance `.obj (.cls c) d p` of an ordinary class, whose attributes are held by the dict `d` (`Dicts`). `N`: the names that this run uses for attributes of the instance: the class has
nothing by these names. Besides `Dicts`, the laws of what C does for attributes, for a name that is there. `kind`: the class has a `__dict__` for its instances, and no
`__getattribute__` or `__setattr__` of its own. `own`: the first look finds the value or gives up. `put`: the value was written in place, or nothing was done and the place of the name is told.
**An integer that is a key may have the hash of the name**: there `find` answers `.dummy` and `put` `Dict.unsure`, nothing is written, and the search made again in Lean compares by what `eqHook` holds (`asks`). -/
structure Fields (c d : U) (p : Value) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy : Value → Prop) (D : Dict → World → Prop) : Prop where
  dict : Dicts d T Fit Easy D
  kind : ∃ k, (k &&& 1 == 1) = false ∧ (k &&& 2 == 0) = false ∧ (k &&& 4 != 0) = false ∧ ∀ e w, D e w → (clsKind c w).val = k
  kind_keeps : ∀ e, Keeps (D e) (clsKind c)
  bare : ∀ e (n : Nm) w, N n → D e w → (mroStr c n.h n.s w).val = .unbound
  bare_keeps : ∀ e (n : Nm), Keeps (D e) (mroStr c n.h n.s)
  own : ∀ e (n : Nm) v w, N n → D e w → Keyed (pairs e) → look (pairs e) (key n) = some v → (ownStr (.obj (.cls c) d p) n.h n.s w).val = v ∨ (ownStr (.obj (.cls c) d p) n.h n.s w).val = .unbound
  own_keeps : ∀ e (n : Nm), Keeps (D e) (ownStr (.obj (.cls c) d p) n.h n.s)
  here : ∀ e, T e → e.fwd = none
  find : ∀ e (n : Nm) v w, N n → D e w → Keyed (pairs e) → look (pairs e) (key n) = some v → (dictStr d n.h n.s w).val = v ∨ (dictStr d n.h n.s w).val = .dummy ∧ n.h = hashOf (key n)
  find_keeps : ∀ e (n : Nm), Keeps (D e) (dictStr d n.h n.s)
  next : ∀ e (n : Nm) w, N n → D e w → Keyed (pairs e) → place e (key n) ≠ none → (e.nextIs n.h n.s w).val = false
  next_keeps : ∀ e (n : Nm), Keeps (D e) (e.nextIs n.h n.s)
  put : ∀ e (n : Nm) i v w, N n → D e w → Keyed (pairs e) → place e (key n) = some i → Easy (e.vals[i]!) → v ≠ .unbound → Fit v →
    (((privately LeanPython.VM.putAt) d n.h n.s v w).val = (0 : USize) - 3 ∧ D { e with vals := e.vals.set! i v } (after ((privately LeanPython.VM.putAt) d n.h n.s v) w)) ∨
    (((privately LeanPython.VM.putAt) d n.h n.s v w).val = i.toUSize ∧ D e (after ((privately LeanPython.VM.putAt) d n.h n.s v) w)) ∨
    (((privately LeanPython.VM.putAt) d n.h n.s v w).val = Dict.unsure ∧ n.h = hashOf (key n) ∧ D e (after ((privately LeanPython.VM.putAt) d n.h n.s v) w))
  /-- What the search in Lean compares the keys with, where C gives up. -/
  asks : ∀ e w, D e w → (eqHook.get w).val = eqv
  asks_keeps : ∀ e, Keeps (D e) eqHook.get
  more_keeps : ∀ e, Keeps (D e) (oneMore (.obj (.cls c) d p))
  held_keeps : ∀ e v, Keeps (D e) (held v)

theorem done_place (i : Nat) (h : i < 0x40000000) : (i.toUSize == (0 : USize) - 3) = false := by
  obtain ⟨-, n⟩ := index_small i h
  rw [beq_eq_false_iff_ne]
  intro e
  have e := congrArg USize.toNat e
  rw [n, USize.toNat_sub] at e
  rcases System.Platform.numBits_eq with h | h <;> simp [h] at e <;> omega

theorem view_withNum {β : Type} (x : BaseIO USize) (f : USize → M β) (w : World) : view (.withNum x f) w = view (f (x w).val) (after x w) := by with_unfolding_all rfl

section
variable {c d : U} {p : Value} {N : Nm → Prop} {T : Dict → Prop} {Fit Easy : Value → Prop} {D : Dict → World → Prop} {l : Pairs} {n : Nm} {v x : Value}

theorem unsure_done : (Dict.unsure == (0 : USize) - 3) = false := by
  rw [beq_eq_false_iff_ne]; intro e
  have e := congrArg USize.toNat e
  change (USize.ofNat 0xFFFFFFFFFFFFFFFE).toNat = _ at e
  rw [USize.toNat_ofNat', USize.toNat_sub] at e
  rcases System.Platform.numBits_eq with h | h <;> simp [h] at e

/-- Where C gives up, the search in Lean finds the place: an integer that is a key may have the hash of the name. -/
theorem does_askAt (fs : Fields c d p N T Fit Easy D) {e : Dict} (hash : n.h = hashOf (key n)) (ke : Keyed (pairs e)) : Does (D e) ((privately LeanPython.VM.askAt) d n) (place e (key n)) (D e) := by
  intro w dw
  obtain ⟨t, run, dt⟩ := does_find fs.dict ke (plain_key n) _ (fs.asks_keeps e w dw)
  refine ⟨t, ?_, dt⟩
  show view (do Dict.findIn d n.h (mkText n.s) (← eqHook.get)) w = _
  simp only [view_bind, says_of eqHook.get _ _ (fs.asks e w dw), End.next]
  rw [hash]; exact run
/-- And the write is made there. -/
theorem does_putRare (fs : Fields c d p N T Fit Easy D) {e : Dict} (hash : n.h = hashOf (key n)) (ke : Keyed (pairs e)) {i : Nat} (at_ : place e (key n) = some i) (is : v ≠ .unbound) (fits : Fit v) :
    Does (D e) ((privately LeanPython.VM.putRare) d n v) () (D { e with vals := e.vals.set! i v }) := by
  intro w dw
  obtain ⟨t, run, dt⟩ := does_askAt fs hash ke w dw
  obtain ⟨eq, tt⟩ := fs.dict.tables.set e (key n) v i (fs.dict.right e _ dt) at_ is fits
  have := fs.dict.write e (·.setAt i v) _ dt (by rw [eq]; exact tt)
  simp only [eq] at this
  refine ⟨_, ?_, this⟩
  show view (do match ← (privately LeanPython.VM.askAt) d n with
    | some i => (d.ref Dict).modify (·.setAt i v)
    | none => (d.ref Dict).modify (·.push n.h (mkText n.s) v) : M Unit) w = _
  simp only [view_bind, run, at_, End.next]
  exact view_lift (modDict d (·.setAt i v)) t

/-- What `putAttr` does for an attribute that is there: the value takes the place of the old one, in place or by a write in the cell. -/
theorem does_putAttr (fs : Fields c d p N T Fit Easy D) (nn : N n) (there_ : look l (key n) = some x) (easy : Easy x) (is : v ≠ .unbound) (fits : Fit v) :
    Does (Kept D l) (putAttr c d n v) () (Kept D (put l (key n) v)) := by
  rintro w ⟨e, dw, cols, ke, rfl⟩
  have pl : place e (key n) ≠ none := fun h => by rw [(place_absent e _).1 h] at there_; cases there_
  obtain ⟨i, at_⟩ := Option.ne_none_iff_exists'.1 pl
  obtain ⟨h, live, l1, -⟩ := place_there e _ i at_
  have old : Easy (e.vals[i]!) := by rw [l1] at there_; injection there_ with q; rw [q]; exact easy
  obtain ⟨made, cols'⟩ := set_pairs e cols (key n) v i at_ is
  have big := Nat.lt_trans h (fs.dict.tables.small e (fs.dict.right e w dw))
  obtain ⟨small, back⟩ := index_small i big
  have good (u : World) (du : D { e with vals := e.vals.set! i v } u) : Kept D (put (pairs e) (key n) v) u :=
    ⟨_, du, cols', made ▸ keyed_put ke (plain_key n), made⟩
  have d1 := fs.dict.reads_keeps e w dw
  have d2 := fs.next_keeps e n _ d1
  have still (u : World) (du : D e u) : ∃ t, view (putStr d n v) u = .ok () t ∧ Kept D (put (pairs e) (key n) v) t := by
    unfold putStr
    rw [view_withNum]
    rcases fs.put e n i v u nn du ke at_ old is fits with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, hash, b⟩
    · rw [a]; exact ⟨_, by simp only [beq_self_eq_true, ↓reduceIte, view_pure], good _ b⟩
    rotate_left
    · obtain ⟨t, run, dt⟩ := does_putRare fs hash ke at_ is fits _ b
      exact ⟨t, by rw [a]; simp only [unsure_done, USize.lt_irrefl, nowhere_is.2.2.2, Bool.false_eq_true, ↓reduceIte, run], good _ dt⟩
    rw [a]
    simp only [done_place i big, Bool.false_eq_true, ↓reduceIte, small, back]
    have b' := fs.dict.has_keeps e i v _ b
    cases h1 : (hasAt d i v (after ((privately LeanPython.VM.putAt) d n.h n.s v) u)).val with
    | true =>
      have same_ := fs.dict.has e i v _ b h h1
      have : ({ e with vals := e.vals.set! i v } : Dict) = e := by
        have : e.vals.set! i v = e.vals := by
          apply Array.ext (by simp)
          intro j _ hj
          rw [← getElem!_pos _ j, ← getElem!_pos e.vals j hj, set_get _ _ _ _ h]
          split
          · next q => rw [← q, same_]
          · rfl
        rw [this]
      rw [← this] at b'
      exact ⟨_, by simp only [view_bind, says_of (hasAt d i v) _ _ h1, End.next, ↓reduceIte, view_pure], good _ b'⟩
    | false =>
      obtain ⟨eq, t⟩ := fs.dict.tables.set e (key n) v i (fs.dict.right e _ b') at_ is fits
      have := fs.dict.write e (·.setAt i v) _ b' (by rw [eq]; exact t)
      simp only [eq] at this
      exact ⟨_, by simp only [view_bind, says_of (hasAt d i v) _ _ h1, End.next, Bool.false_eq_true, ↓reduceIte]; exact view_lift (modDict d (·.setAt i v)) _, good _ this⟩
  unfold putAttr
  have first : view (liftM (d.ref Dict).get : M Dict) w = .ok e (after (rdDict d) w) := says_of (rdDict d) w e (fs.dict.reads e w dw)
  simp only [view_bind, first, End.next, says_of (e.nextIs n.h n.s) _ _ (fs.next e n _ nn d1 ke pl), Bool.false_eq_true, ↓reduceIte, view_withNum]
  rcases fs.put e n i v _ nn d2 ke at_ old is fits with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, -, b⟩
  · rw [a]; exact ⟨_, by simp only [beq_self_eq_true, ↓reduceIte, view_pure], good _ b⟩
  rotate_left
  · rw [a]
    simp only [unsure_done, nowhere_is.2.2.2, Bool.false_eq_true, ↓reduceIte]
    exact still _ b
  rw [a]
  have no : (i.toUSize == Dict.nowhere) = false := by rw [beq_eq_false_iff_ne]; intro q; rw [q] at small; exact nowhere_is.1 small
  simp only [done_place i big, no, Bool.false_eq_true, ↓reduceIte]
  exact still _ b

theorem kept_keeps {α : Type} {f : BaseIO α} (keeps : ∀ e, Keeps (D e) f) : Keeps (Kept D l) f := fun w ⟨e, dw, rest⟩ => ⟨e, keeps e w dw, rest⟩

/-- `askStr`, for a name that is there: C finds it, or the search in Lean does. -/
theorem does_askStr (fs : Fields c d p N T Fit Easy D) {e : Dict} (nn : N n) (ke : Keyed (pairs e)) (there_ : look (pairs e) (key n) = some v) (real : v ≠ .dummy) : Does (D e) (askStr d n) v (D e) := by
  intro w dw
  have d1 := fs.find_keeps e n w dw
  have pl : place e (key n) ≠ none := fun h => by rw [(place_absent e _).1 h] at there_; cases there_
  obtain ⟨i, at_⟩ := Option.ne_none_iff_exists'.1 pl
  obtain ⟨h, live, l1, -⟩ := place_there e _ i at_
  have small := index_small i (Nat.lt_trans h (fs.dict.tables.small e (fs.dict.right e w dw)))
  have val : e.valAt i.toUSize = v := by
    unfold Dict.valAt; rw [l1, getElem!_pos e.vals i h] at there_; simpa [small.2, h] using there_
  have rare (hash : n.h = hashOf (key n)) (u : World) (du : D e u) : ∃ t, view ((privately LeanPython.VM.askRare) d n) u = .ok v t ∧ D e t := by
    obtain ⟨t, run, dt⟩ := does_askAt fs hash ke u du
    refine ⟨_, ?_, fs.dict.reads_keeps e _ dt⟩
    show view (do match ← (privately LeanPython.VM.askAt) d n with
      | some i => return (← (d.ref Dict).get).valAt i.toUSize
      | none => return .unbound : M Value) u = _
    simp only [view_bind, run, at_, End.next]
    rw [show view (liftM (d.ref Dict).get : M Dict) t = _ from says_of (rdDict d) t e (fs.dict.reads e t dt)]
    simp only [val, view_pure]
  unfold askStr
  rcases fs.find e n v w nn dw ke there_ with one | ⟨one, hash⟩
  · simp only [view_bind, says_of (dictStr d n.h n.s) _ _ one, End.next]
    exact ⟨_, view_pure .., d1⟩
  · simp only [view_bind, says_of (dictStr d n.h n.s) _ _ one, End.next]
    exact rare hash _ d1

/-- `fetch`, the general way, for the same name. -/
theorem does_fetch (fs : Fields c d p N T Fit Easy D) (nn : N n) (there_ : look l (key n) = some v) (real : v ≠ .dummy) :
    Does (Kept D l) (fetch (.obj (.cls c) d p) n) v (Kept D l) := by
  rintro w ⟨e, dw, cols, ke, rfl⟩
  obtain ⟨k, k1, k2, k4, kind⟩ := fs.kind
  have d1 := fs.kind_keeps e w dw
  have d2 := fs.bare_keeps e n _ d1
  have d3 := fs.dict.reads_keeps e _ d2
  have d4 := fs.find_keeps e n _ d3
  have head := kind e w dw
  rcases fs.find e n v _ nn d3 ke there_ with one | ⟨one, -⟩
  · refine ⟨_, ?_, e, d4, cols, ke, rfl⟩
    unfold fetch
    simp only [view_bind, says_of (clsKind c) _ _ head, End.next, k1, k2, Bool.false_eq_true, ↓reduceIte, says_of (mroStr c n.h n.s) _ _ (fs.bare e n _ nn d1),
      says_of (rdDict d) _ _ (fs.dict.reads e _ d2), fs.here e (fs.dict.right e _ d2), Option.isSome_none, says_of (dictStr d n.h n.s) _ _ one]
    cases v <;> first | exact absurd rfl real | exact absurd rfl (look_live there_) | simp only [view_pure]
  · obtain ⟨t, run, dt⟩ := does_askStr fs nn ke there_ real _ d4
    refine ⟨t, ?_, e, dt, cols, ke, rfl⟩
    unfold fetch
    simp only [view_bind, says_of (clsKind c) _ _ head, End.next, k1, k2, Bool.false_eq_true, ↓reduceIte, says_of (mroStr c n.h n.s) _ _ (fs.bare e n _ nn d1),
      says_of (rdDict d) _ _ (fs.dict.reads e _ d2), fs.here e (fs.dict.right e _ d2), Option.isSome_none, says_of (dictStr d n.h n.s) _ _ one, run]
    cases v <;> first | exact absurd rfl (look_live there_) | simp only [view_pure]

/-- **`x.n`**: the value that the name has in the dict of the instance, whether the first look finds it or `fetch` does. Nothing changes. -/
theorem does_attr (fs : Fields c d p N T Fit Easy D) {A : World → Prop} {fr : Frame} {q : Nat} {o : LeanPython.VM.E} (nn : N n) (there_ : look l (key n) = some v) (real : v ≠ .dummy)
    (obj : Does A (quick evalB fr o) (.obj (.cls c) d p) (Kept D l)) (pos : ∀ q, Keeps (Kept D l) (setPos q)) : Does A (quick evalB fr (.attr q o n)) v (Kept D l) := by
  intro w aw
  obtain ⟨t, run, e, dt, cols, ke, rfl⟩ := obj w aw
  have k1 : Kept D (pairs e) (after (ownStr (.obj (.cls c) d p) n.h n.s) t) := ⟨e, fs.own_keeps e n t dt, cols, ke, rfl⟩
  rcases fs.own e n v t nn dt ke there_ with one | one
  · refine ⟨_, ?_, k1⟩
    show view (evalB fr (.attr q o n)) w = _
    rw [evalB.eq_def]
    simp only [view_bind, run, End.next, says_of (ownStr (.obj (.cls c) d p) n.h n.s) t v one]
    split
    · exact absurd rfl (look_live there_)
    · exact view_pure ..
  · obtain ⟨u, more, ku⟩ := does_fetch fs nn there_ real _ (pos q _ k1)
    refine ⟨u, ?_, ku⟩
    show view (evalB fr (.attr q o n)) w = _
    rw [← eval.eq_1, attr_eq fr q o n _ w t run one, more]

/-- **`x.n = v`** for a name that is there. -/
theorem does_store (fs : Fields c d p N T Fit Easy D) (nn : N n) (there_ : look l (key n) = some x) (easy : Easy x) (is : v ≠ .unbound) (fits : Fit v) :
    Does (Kept D l) (store (.obj (.cls c) d p) n v) () (Kept D (put l (key n) v)) := by
  rintro w ⟨e, dw, cols, ke, rfl⟩
  obtain ⟨k, k1, k2, k4, kind⟩ := fs.kind
  have d1 := fs.kind_keeps e w dw
  have d2 := fs.bare_keeps e n _ d1
  obtain ⟨t, run, kt⟩ := does_putAttr fs nn there_ easy is fits _ ⟨e, fs.dict.reads_keeps e _ d2, cols, ke, rfl⟩
  refine ⟨t, ?_, kt⟩
  unfold store
  simp only [view_bind, says_of (clsKind c) _ _ (kind e w dw), End.next, k2, k4, Bool.false_eq_true, ↓reduceIte, says_of (mroStr c n.h n.s) _ _ (fs.bare e n _ nn d1),
    says_of (rdDict d) _ _ (fs.dict.reads e _ d2), fs.here e (fs.dict.right e _ d2), Option.isSome_none, run]

section
variable {A : World → Prop} {fr : Frame} {q back : Nat} {o ex : LeanPython.VM.E}
/-- The statement `x.n = ex`: `ex`, then `x`, then the write. -/
theorem does_assign_attr {B C : World → Prop} (steady : Still fr B) (val : Does A (quick evalB fr ex) v B) (obj : Does B (quick evalB fr o) x C) (pos : ∀ p, Keeps C (setPos p))
    {E' : World → Prop} (write : Does C (store x n v) () E') : Does A (execB fr (.assign #[.attr q o n] ex)) .next E' := by
  intro w aw
  obtain ⟨t, one, bt⟩ := val w aw
  obtain ⟨u, two, cu⟩ := obj _ (steady.quiet_keeps _ bt)
  obtain ⟨y, three, ey⟩ := write _ (pos q _ cu)
  refine ⟨y, ?_, ey⟩
  rw [execB.eq_def]
  simp only [List.size_toArray, List.length_singleton, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero]
  simp only [view_bind, one, End.next, says_of attending _ _ (steady.quiet _ bt), Bool.false_eq_true, ↓reduceIte, view_pure]
  rw [assign.eq_def]
  simp only [view_bind, two, End.next, view_lift (setPos q), three]

/-- **`x.n += ex`** on integers: the object is evaluated once, the attribute is read, then `ex` is evaluated, then the sum is written, in the same object. -/
theorem does_aug_attr (fs : Fields c d p N T Fit Easy D) (nn : N n) {op : BinOp} (three : threeOps op = true) {a b : Int} (there_ : look l (key n) = some (.int a)) (easy : Easy (.int a))
    (fits : Fit (.int (intArith op a b))) (still : Still fr (Kept D l)) (obj : Does (Kept D l) (quick evalB fr o) (.obj (.cls c) d p) (Kept D l))
    (val : Does (Kept D l) (quick evalB fr ex) (.int b) (Kept D l)) (place : Keeps (Kept D l) curPos.get) :
    Does (Kept D l) (execB fr (.aug (.attr q o n) op ex back)) .next (Kept D (put l (key n) (.int (intArith op a b)))) := by
  intro w kw
  obtain ⟨t, one, k1⟩ := obj _ (place _ kw)
  obtain ⟨t2, two, k2⟩ := does_fetch fs nn there_ (by nofun) _ (kept_keeps fs.more_keeps _ (still.pos_keeps q _ k1))
  have k3 := kept_keeps (fs.held_keeps · (oneMore (.obj (.cls c) d p) (after (setPos q) t)).val) _ k2
  obtain ⟨t4, four, k4⟩ := val _ k3
  obtain ⟨t5, five, k5⟩ := does_store fs nn there_ easy (v := .int (intArith op a b)) (by nofun) fits _ (still.pos_keeps back _ (still.pos_keeps (curPos.get w).val _ k4))
  refine ⟨t5, ?_, k5⟩
  rw [execB.eq_def]
  simp only
  rw [execRare.eq_def]
  simp only [view_bind, view_lift curPos.get, End.next, one, view_lift (setPos _), view_lift (oneMore _), two, view_lift (held _), four, augment_int op a b _ three, five, view_pure]
end

theorem attr_reaches {A B : World → Prop} {fr : Frame} {q : Nat} {ob : LeanPython.VM.E} (obj : Does A (quick evalB fr ob) (.obj (.cls c) d p) B)
    (own : ∀ w, B w → (ownStr (.obj (.cls c) d p) n.h n.s w).val = .unbound) (own_keeps : Keeps B (ownStr (.obj (.cls c) d p) n.h n.s)) (pos : ∀ q, Keeps B (setPos q)) (w : World) (aw : A w) :
    ∃ t, B t ∧ view (eval fr (.attr q ob n)) w = view (fetch (.obj (.cls c) d p) n) t := by
  obtain ⟨t, one, bt⟩ := obj w aw
  exact ⟨_, pos q _ (own_keeps _ bt), attr_eq fr q ob n _ w t one (own t bt)⟩
/-- **A property, in a program**: `x.n`, where the instance has nothing that comes first, calls the getter with the object, once, and ends as it does. -/
theorem ends_attr {A B C : World → Prop} {fr : Frame} {q : Nat} {ob : LeanPython.VM.E} {g : U} {o : Except Value Value} (obj : Does A (quick evalB fr ob) (.obj (.cls c) d p) B)
    (own : ∀ w, B w → (ownStr (.obj (.cls c) d p) n.h n.s w).val = .unbound) (own_keeps : Keeps B (ownStr (.obj (.cls c) d p) n.h n.s)) (pos : ∀ q, Keeps B (setPos q))
    (prop : Property c n g B) (hands : Hands B) (taken : Waits) (callee : Ends B (callFunc g #[.obj (.cls c) d p] #[]) o C) (passes : ∀ e, o = .error e → Through e C) :
    Ends A (eval fr (.attr q ob n)) o C := by
  have read := ends_property (n := n) prop hands taken callee passes
  have eq := attr_reaches (q := q) obj own own_keeps pos
  cases o with
  | ok v => intro w aw; obtain ⟨t, bt, e⟩ := eq w aw; rw [e]; exact read t bt
  | error x => intro w aw; obtain ⟨t, bt, e⟩ := eq w aw; rw [e]; exact read t bt
/-- The same, for an exception that the world decides. -/
theorem goes_attr {A B C : World → Prop} {fr : Frame} {q : Nat} {ob : LeanPython.VM.E} {g : U} {o : Option Value} {E : Value → World → Prop} (obj : Does A (quick evalB fr ob) (.obj (.cls c) d p) B)
    (own : ∀ w, B w → (ownStr (.obj (.cls c) d p) n.h n.s w).val = .unbound) (own_keeps : Keeps B (ownStr (.obj (.cls c) d p) n.h n.s)) (pos : ∀ q, Keeps B (setPos q))
    (prop : Property c n g B) (hands : Hands B) (taken : Waits) (callee : Goes B (callFunc g #[.obj (.cls c) d p] #[]) o C E) (passes : o = none → ∀ e, Through e (E e)) :
    Goes A (eval fr (.attr q ob n)) o C E := by
  have read := goes_property (n := n) prop hands taken callee passes
  have eq := attr_reaches (q := q) obj own own_keeps pos
  cases o with
  | some v => intro w aw; obtain ⟨t, bt, e⟩ := eq w aw; rw [e]; exact read t bt
  | none => intro w aw; obtain ⟨t, bt, e⟩ := eq w aw; rw [e]; exact read t bt

theorem method_reaches {A B C : World → Prop} {fr : Frame} {q r : Nat} {ob : LeanPython.VM.E} {args : Array LeanPython.VM.E} {all : Array Value} {g : U}
    (calls : Calls fr B) (calls' : Calls fr C) (obj : Does A (quick evalB fr ob) (.obj (.cls c) d p) B) (found : ∀ w, B w → (methStr (.obj (.cls c) d p) n.h n.s w).val = .func g)
    (found_keeps : Keeps B (methStr (.obj (.cls c) d p) n.h n.s)) (rest : Does B (evalArgs fr args #[.obj (.cls c) d p] 0) all C) (w : World) (aw : A w) :
    ∃ t, C t ∧ view (quick evalB fr (.meth q r ob n args)) w = view (callFunc g all #[]) t := by
  obtain ⟨t, one, bt⟩ := obj w aw
  have b1 := calls.pos_keeps r _ bt
  have b2 := calls.quiet_keeps _ b1
  have b3 := found_keeps _ b2
  obtain ⟨u, two, cu⟩ := rest _ (calls.empty_keeps (.func g) (args.size + 5) _ b3)
  have c1 := calls'.pos_keeps q _ cu
  have c2 := calls'.quiet_keeps _ c1
  refine ⟨_, calls'.room_keeps _ c2, ?_⟩
  show view (evalB fr (.meth q r ob n args)) w = _
  rw [evalB.eq_def]
  simp only [view_bind, one, End.next, view_lift (setPos r), says_of attending _ _ (calls.quiet _ b1), Bool.false_eq_true, ↓reduceIte, says_of (methStr _ n.h n.s) _ _ (found _ b2),
    says_of (argArr _ _) _ _ (calls.empty _ _ _ b3)]
  rw [callArgs.eq_1]
  simp only [view_bind, show (#[] : Array Value).push (.obj (.cls c) d p) = #[.obj (.cls c) d p] from rfl, two, End.next, view_lift (setPos q)]
  rw [callV.eq_def]
  simp only [view_bind, says_of attending _ _ (calls'.quiet _ c1), End.next, Bool.false_eq_true, ↓reduceIte, says_of stackLow _ _ (calls'.room _ c2)]
  rw [callFunc.eq_1]
/-- **`x.m(…)`**, a function of the class, under a name that the instance has not: the object, then the arguments, then the call, whose first argument is **the object itself**. -/
theorem ends_method {A B C F : World → Prop} {fr : Frame} {q r : Nat} {ob : LeanPython.VM.E} {args : Array LeanPython.VM.E} {all : Array Value} {g : U} {o : Except Value Value}
    (calls : Calls fr B) (calls' : Calls fr C) (obj : Does A (quick evalB fr ob) (.obj (.cls c) d p) B) (found : ∀ w, B w → (methStr (.obj (.cls c) d p) n.h n.s w).val = .func g)
    (found_keeps : Keeps B (methStr (.obj (.cls c) d p) n.h n.s)) (rest : Does B (evalArgs fr args #[.obj (.cls c) d p] 0) all C) (callee : Ends C (callFunc g all #[]) o F) :
    Ends A (quick evalB fr (.meth q r ob n args)) o F := by
  have eq := method_reaches (q := q) (r := r) calls calls' obj found found_keeps rest
  cases o with
  | ok v => intro w aw; obtain ⟨t, ct, e⟩ := eq w aw; rw [e]; exact callee t ct
  | error x => intro w aw; obtain ⟨t, ct, e⟩ := eq w aw; rw [e]; exact callee t ct
/-- The same, for an exception that the world decides. -/
theorem goes_method {A B C F : World → Prop} {fr : Frame} {q r : Nat} {ob : LeanPython.VM.E} {args : Array LeanPython.VM.E} {all : Array Value} {g : U} {o : Option Value} {E : Value → World → Prop}
    (calls : Calls fr B) (calls' : Calls fr C) (obj : Does A (quick evalB fr ob) (.obj (.cls c) d p) B) (found : ∀ w, B w → (methStr (.obj (.cls c) d p) n.h n.s w).val = .func g)
    (found_keeps : Keeps B (methStr (.obj (.cls c) d p) n.h n.s)) (rest : Does B (evalArgs fr args #[.obj (.cls c) d p] 0) all C) (callee : Goes C (callFunc g all #[]) o F E) :
    Goes A (quick evalB fr (.meth q r ob n args)) o F E := by
  have eq := method_reaches (q := q) (r := r) calls calls' obj found found_keeps rest
  cases o with
  | some v => intro w aw; obtain ⟨t, ct, e⟩ := eq w aw; rw [e]; exact callee t ct
  | none => intro w aw; obtain ⟨t, ct, e⟩ := eq w aw; rw [e]; exact callee t ct
end

-- ------------------------------------------------------------
-- A getter that writes in its object and in a list that it holds
-- ------------------------------------------------------------

/-- `S e m`: the frame `fr` of the getter runs; its first variable is the instance `.obj (.cls c) d p`, whose dict is `e`; the list `a` holds `m`. Writing in the one leaves the other. -/
structure Inside (fr : Frame) (c d a : U) (p : Value) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy Put : Value → Prop) (S : Dict → Array Value → World → Prop) : Prop where
  fields : ∀ m, Fields c d p N T Fit Easy (S · m)
  grows : ∀ l, Grows fr a Put fun m => Kept (S · m) l
  calls : ∀ l m, Calls fr (Kept (S · m) l)
  place : ∀ l m, Keeps (Kept (S · m) l) curPos.get
  var : ∀ l m w, Kept (S · m) l w → (slotGetPrim fr.locals.ref 0 w).val = .obj (.cls c) d p
  var_keeps : ∀ l m, Keeps (Kept (S · m) l) (slotGetPrim fr.locals.ref 0)
  holds : ∀ l m w, Kept (S · m) l w → (rdList a w).val = m
  holds_keeps : ∀ l m, Keeps (Kept (S · m) l) (rdList a)

/-- The names of `Gate`, all different. -/
structure Names (N : Nm → Prop) (calls seen cell fail : Nm) : Prop where
  calls_ : N calls
  seen_ : N seen
  cell_ : N cell
  fail_ : N fail
  once : [key calls, key seen, key cell, key fail].Nodup
/-- What the attributes are before the getter: `cell` is the list `a`, `calls` is `k`, `fail` is `b`. -/
structure Before (l : Pairs) (Fit Easy : Value → Prop) (calls seen cell fail : Nm) (a : U) (k : Int) (b : Bool) : Prop where
  keyed : Keyed l
  calls_ : look l (key calls) = some (.int k)
  seen_ : ∃ x, look l (key seen) = some x ∧ Easy x
  cell_ : look l (key cell) = some (.list a)
  fail_ : look l (key fail) = some (.bool b)
  easy : Easy (.int k)
  fits : Fit (.int (k + 1))
  fits' : ∀ m : Nat, Fit (.int m)
/-- And after it: one call more, and the length that the list had. -/
abbrev counted (l : Pairs) (calls seen : Nm) (k : Int) (m : Array Value) : Pairs := put (put l (key calls) (.int (k + 1))) (key seen) (.int m.size)

/-- `len`, a built-in name with its own record. -/
structure Length (fr : Frame) (n : Nm) (K : World → Prop) : Prop where
  named : ∃ tag r general, Named fr n (.bi tag 0 r) K ∧ (∀ w, K w → (rdFn r w).val.one = some (lenOne general)) ∧ Keeps K (rdFn r)

/-- One statement, then the others, by a value or by an exception. -/
theorem ends_after {fr : Frame} {A B C : World → Prop} {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {o : Except Value Value} (h : i < ss.size) (still : Still fr A)
    (other : ∀ e, ss[i] ≠ .ret e) (one : Does A (execB fr ss[i]) .next B) (rest : Ends B (bodyFrom fr (.mk ss lines susp) (i + 1)) o C) : Ends A (bodyFrom fr (.mk ss lines susp) i) o C := by
  cases o with
  | ok v => exact does_body h still other one rest
  | error e =>
    intro w aw; obtain ⟨t, run, bt⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw)); obtain ⟨u, more, cu⟩ := rest t bt
    exact ⟨u, (body_next fr ss lines susp i h w _ t other (says_of attending _ _ (still.quiet _ aw)) run).trans more, cu⟩

section
variable {fr : Frame} {c d a : U} {p : Value} {N : Nm → Prop} {T : Dict → Prop} {Fit Easy Put : Value → Prop} {D : Dict → Array Value → World → Prop} {l : Pairs} {m : Array Value}
  {calls seen cell fail len app : Nm} {k : Int} {b : Bool} {self : String} {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 q1 q2 q3 q4 q5 q6 back : Nat} {lines lines' lines0 : Array Nat}
  {susp susp' susp0 : Bool} {ex : LeanPython.VM.E} {E : Value → World → Prop}

/-- **The body of a getter that writes twice**:
```
self.calls += 1
self.seen = len(self.cell)
self.cell.append(7)
if self.fail: raise ex
return self.cell
```
It gives the list that the object holds, itself, the attributes are `counted` and the list has a 7 more; or it raises from there an exception, which the world decides and `E` tells of. -/
theorem value_ends (inside : Inside fr c d a p N T Fit Easy Put D) (names : Names N calls seen cell fail) (has : Before l Fit Easy calls seen cell fail a k b) (name : app.h = appendH)
    (short : m.size < 0x20000) (seven : Put (.int 7)) (taken : Waits) (length : Length fr len (Kept (D · m) (put l (key calls) (.int (k + 1)))))
    (throws : b = true → Throws fr ex (Kept (D · (m.push (.int 7))) (counted l calls seen k m)) E) :
    Goes (Kept (D · m) l) (bodyFrom fr (.mk #[.aug (.attr p1 (.loc 0 self q1) calls) .add (.const (.int 1)) back,
      .assign #[.attr p2 (.loc 0 self q2) seen] (.call p3 (.glob len p4) #[.attr p5 (.loc 0 self q3) cell]),
      .expr (.meth p6 p7 (.attr p8 (.loc 0 self q4) cell) app #[.const (.int 7)]),
      .ite (.attr p9 (.loc 0 self q5) fail) (.mk #[.raise (some ex) none] lines' susp') (.mk #[] lines0 susp0),
      .ret (.attr p10 (.loc 0 self q6) cell)] lines susp) 0) (if b then none else some (.list a)) (Kept (D · (m.push (.int 7))) (counted l calls seen k m)) E := by
  obtain ⟨tag, r, general, len_, record, record_keeps⟩ := length.named
  obtain ⟨x, seen_, light_⟩ := has.seen_
  have once := names.once
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at once
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := once
  have ne {i j : Nm} (h : key i ≠ key j) : same (key i) (key j) = false := by
    rw [Bool.eq_false_iff]; exact fun e => h ((same_iff (plain_key i) (plain_key j)).1 e)
  have keyed1 := keyed_put (v := .int (k + 1)) has.keyed (plain_key calls)
  have look1 (j : Nm) (h : key calls ≠ key j) : look (put l (key calls) (.int (k + 1))) (key j) = look l (key j) := by
    rw [look_put has.keyed.all (plain_key _) (plain_key _), ne h]; rfl
  have look2 (j : Nm) (h : key calls ≠ key j) (h' : key seen ≠ key j) : look (counted l calls seen k m) (key j) = look l (key j) := by
    rw [look_put keyed1.all (plain_key _) (plain_key _), ne h']; exact look1 j h
  have self_ (l m) (q : Nat) : Does (Kept (D · m) l) (quick evalB fr (.loc 0 self q)) (.obj (.cls c) d p) (Kept (D · m) l) := does_var nofun (inside.var l m) (inside.var_keeps l m)
  have still (l m) : Still fr (Kept (D · m) l) := (inside.calls l m).toStill
  have field {l m v} (q q' : Nat) (n : Nm) (nn : N n) (real : v ≠ .dummy) (h : look l (key n) = some v) : Does (Kept (D · m) l) (quick evalB fr (.attr q (.loc 0 self q') n)) v (Kept (D · m) l) :=
    does_attr (inside.fields m) nn h real (self_ l m q') (still l m).pos_keeps
  have cell1 := (look1 cell n2).trans has.cell_
  have cell2 := (look2 cell n2 n4).trans has.cell_
  have fail2 := (look2 fail n3 n5).trans has.fail_
  have one := does_aug_attr (q := p1) (back := back) (op := .add) (b := 1) (inside.fields m) names.calls_ rfl has.calls_ has.easy has.fits (still l m) (self_ l m q1) (does_const _) (inside.place l m)
  have two := does_assign_attr (q := p2) (still _ m) (does_len (p := p3) (does_glob (p := p4) rfl len_) record record_keeps (field p5 q3 cell names.cell_ nofun cell1) (inside.calls _ m)
    (inside.holds _ m) (inside.holds_keeps _ m)) (self_ _ m q2) (still _ m).pos_keeps
    (does_store (inside.fields m) names.seen_ ((look1 seen n1).trans seen_) light_ (v := .int m.size) nofun (has.fits' _))
  have three := append_stmt fr a Put _ (inside.grows (counted l calls seen k m)) p6 p7 _ _ app (.int 7) m name short seven (field p8 q4 cell names.cell_ nofun cell2) (does_const (.int 7))
  have test : Does (Kept (D · (m.push (.int 7))) (counted l calls seen k m)) (evalCond fr (.attr p9 (.loc 0 self q5) fail)) b (Kept (D · (m.push (.int 7))) (counted l calls seen k m)) := by
    intro w kw
    obtain ⟨t, run, kt⟩ := field p9 q5 fail names.fail_ (v := .bool b) nofun fail2 w kw
    refine ⟨t, ?_, kt⟩
    rw [evalCond.eq_def]
    simp only [view_bind, run, End.next, truthy, view_pure]
  refine goes_after (by simp) (still l m) (fun _ => nofun) one (goes_after (by simp) (still _ m) (fun _ => nofun) two (goes_after (by simp) (still _ m) (fun _ => nofun) three ?_))
  cases b with
  | false =>
    refine does_body (by simp) (still ..) (fun _ => nofun) (does_if (still ..) test (does_end (by simp))) (does_return (by simp) rfl (still ..) (still ..) ?_)
    exact field p10 q6 cell names.cell_ nofun cell2
  | true =>
    refine body_goes (o := none) (by simp) (still ..) (fun _ => nofun) ?_
    intro w kw
    obtain ⟨t, run, kt⟩ := test _ ((still ..).quiet_keeps _ kw)
    obtain ⟨u, more, ku⟩ := goes_here (o := none) (B := Kept (D · m) l) (ss := #[.raise (some ex) none]) (lines := lines') (susp := susp') (i := 0) (by simp) (still ..) nofun (fun _ => nofun)
      (raised_raise taken (inside.place _ _) (throws rfl)) t kt
    exact ⟨u, (if_eq fr _ _ _ true w _ t (says_of attending _ _ ((still ..).quiet _ kw)) run).trans more, ku⟩

/-- `C l m` is of the worlds where whoever reads the property runs: the attributes of the instance are `l`, and the list `a`, which one of them holds, holds `m`. From such a world the getter
`g`, called with the instance, opens the frame `fr`, in the worlds `Inside`, whose body is the one of `value_ends`; after it, the reader has its worlds again. If the getter raises (`b`), `E` tells of
the exception where its body ends, `RE` where the call does, and `X` is what the reader knows of it, and of its worlds. -/
structure Gated (g : U) (d0 : Nat) (c d a : U) (p : Value) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy Put : Value → Prop) (C : Pairs → Array Value → World → Prop)
    (body : Block) (len : Nm) (ex : LeanPython.VM.E) (X : Value → World → Prop) (b : Bool) (l l1 l2 : Pairs) (m m' : Array Value) (fr : Frame) (D : Dict → Array Value → World → Prop)
    (R : World → Prop) (E RE : Value → World → Prop) (w : World) : Prop extends Enters g #[.obj (.cls c) d p] d0 fr (Kept (D · m) l) (Kept (D · m') l2) R w where
  code : fr.code.body = body
  inside : Inside fr c d a p N T Fit Easy Put D
  length : Length fr len (Kept (D · m) l1)
  throws : b = true → Throws fr ex (Kept (D · m') l2) E
  quits : b = true → ∀ e, Quits fr d0 e (E e) (RE e)
  held : ∀ t, Kept (D · m') l2 t → R t
  again : ∀ t, Reads depth d0 t → R t → C l2 m' t
  again' : b = true → ∀ e t, Reads depth d0 t → RE e t → X e t

/-- **The call of the getter**, with the instance alone: by the value, the list itself, or by the exception. No argument is a list, and the list has changed. -/
theorem value_call {g : U} {d0 : Nat} {C : Pairs → Array Value → World → Prop} {X : Value → World → Prop} (names : Names N calls seen cell fail) (has : Before l Fit Easy calls seen cell fail a k b)
    (name : app.h = appendH) (short : m.size < 0x20000) (seven : Put (.int 7)) (taken : Waits) (written : Depths d0)
    (gated : ∀ w, C l m w → ∃ fr D R E RE, Gated g d0 c d a p N T Fit Easy Put C (.mk #[.aug (.attr p1 (.loc 0 self q1) calls) .add (.const (.int 1)) back,
      .assign #[.attr p2 (.loc 0 self q2) seen] (.call p3 (.glob len p4) #[.attr p5 (.loc 0 self q3) cell]),
      .expr (.meth p6 p7 (.attr p8 (.loc 0 self q4) cell) app #[.const (.int 7)]),
      .ite (.attr p9 (.loc 0 self q5) fail) (.mk #[.raise (some ex) none] lines' susp') (.mk #[] lines0 susp0),
      .ret (.attr p10 (.loc 0 self q6) cell)] lines susp) len ex X b l (put l (key calls) (.int (k + 1))) (counted l calls seen k m) m (m.push (.int 7)) fr D R E RE w) :
    Goes (C l m) (callFunc g #[.obj (.cls c) d p] #[]) (if b then none else some (.list a)) (C (counted l calls seen k m) (m.push (.int 7))) X := by
  refine goes_each fun w cw => ?_
  obtain ⟨fr, D, R, E, RE, h⟩ := gated w cw
  have yes (q : (if b then none else some (Value.list a)) = none) : b = true := by cases b <;> first | rfl | cases q
  refine (goes_enter h.toEnters taken written (fun q => h.quits (yes q)) (by rw [h.code]; exact value_ends h.inside names has name short seven taken h.length h.throws) h.held).then_
    (fun _ _ u hu => h.again u hu.1 hu.2) fun q e u hu => h.again' (yes q) e u hu.1 hu.2

/-- **`gate.value`, both ends, from a program in Lean**: `handRead` answers with the list itself or with the exception itself, once the getter has written in both objects. -/
theorem value_read {n : Nm} {g : U} {C C' : World → Prop} {X : Value → World → Prop} (prop : Property c n g C) (hands : Hands C) (taken : Waits)
    (call : Goes C (callFunc g #[.obj (.cls c) d p] #[]) (if b then none else some (.list a)) C' X) (passes : b = true → ∀ e, Through e (X e)) :
    Yields C (handRead (.obj (.cls c) d p) n) (Answered (if b then none else some (.list a)) C' X) :=
  goes_handRead prop hands taken call fun q => passes (by cases b <;> first | rfl | cases q)
end
end LeanPython.VM.Kernel
