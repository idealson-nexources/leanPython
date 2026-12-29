/- A new attribute, and what `Gate.__init__` makes of an instance that has none. After `KernelMixedModel.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelMixedModel
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp)

/-- The dict that began with the keys of another one: its next key is this very text. -/
theorem nextIs_key (d : Dict) (h : UInt64) (s : String) (w : World) (is : (d.nextIs h s w).val = true) : d.vals.size < d.ks.size ∧ d.ks[d.vals.size]! = mkText s := by
  unfold Dict.nextIs at is
  by_cases lt : d.vals.size < d.ks.size
  · refine ⟨lt, ?_⟩
    simp only [lt, ↓reduceDIte] at is
    rw [getElem!_pos d.ks _ lt]
    generalize d.ks[d.vals.size] = k at is
    split at is
    · next t pt =>
      have one : (sameStr t s w).val.1 = true := by
        cases q : (sameStr t s w).val.1 with
        | true => rfl
        | false =>
          have : ((do if (← sameStr t s).1 then return d.hashAt d.vals.size.toUSize == h else return false : BaseIO Bool) w).val = false := by
            show ((if (sameStr t s w).val.1 = true then (pure (d.hashAt d.vals.size.toUSize == h) : BaseIO Bool) else pure false) (after (sameStr t s) w)).val = false
            rw [q]; rfl
          exact this.symm.trans is
      have := (sameStr t s w).val.2 one
      subst this
      unfold mkText
      have not_ : ¬ hasEsc t = true := fun esc => by
        rw [hasEsc_eq, any_list, List.any_eq_true] at esc
        obtain ⟨x, m, q⟩ := esc
        have := List.all_eq_true.1 pt x m
        simp_all
      rw [dite_eq_right not_]; rfl
    · cases is
  · simp only [lt, ↓reduceDIte] at is; cases is

/-- **A key that the dict began with, and that now has its value, goes last too.** -/
theorem fill_pairs (d : Dict) (c : Cols d) (k v : Value) (at_ : d.vals.size < d.ks.size ∧ d.ks[d.vals.size]! = k) (is : v ≠ .unbound) :
    pairs (d.fill v) = pairs d ++ [(k, v)] ∧ Cols (d.fill v) := by
  obtain ⟨lt, key⟩ := at_
  have made : zipped d.ks (d.vals.push v) = zipped d.ks d.vals ++ [(k, v)] := by
    unfold zipped
    have split_ : d.ks.toList = d.ks.toList.take d.vals.size ++ d.ks.toList.drop d.vals.size := (List.take_append_drop ..).symm
    have next : d.ks.toList.drop d.vals.size = k :: d.ks.toList.drop (d.vals.size + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using lt)]
      rw [getElem!_pos d.ks _ lt] at key
      simp [key]
    have old : d.ks.toList.zip d.vals.toList = (d.ks.toList.take d.vals.size).zip d.vals.toList := by
      conv => lhs; rw [split_, ← List.append_nil d.vals.toList, List.zip_append (by simp; omega)]
      simp
    rw [old, Array.toList_push]
    conv => lhs; rw [split_, next, List.zip_append (by simp; omega), List.filter_append]
    simp [there_iff, is]
  refine ⟨made, ⟨by simp [Dict.fill]; omega, ?_, ?_⟩, ?_⟩
  · show d.live + 1 = (zipped _ _).length
    rw [show (d.fill v).ks = d.ks from rfl, show (d.fill v).vals = d.vals.push v from rfl, made, c.live]; simp [pairs]
  · intro i n h1 h2 h3
    have old (i : Nat) (h : i < d.vals.size) : (d.vals.push v)[i]! = d.vals[i]! := by
      rw [getElem!_pos _ i (by simp; omega), getElem!_pos d.vals i h, Array.getElem_push_lt h]
    simp only [Dict.fill, Array.size_push] at h1 h2 h3 ⊢
    by_cases last : i < d.vals.size
    · rw [old _ last] at h2
      obtain ⟨a, b⟩ := c.hints i n last h2 h3
      exact ⟨by omega, fun j x y => by rw [old _ (by omega)]; exact b j x y⟩
    · rw [show i = d.vals.size by omega, getElem!_pos _ _ (by simp), Array.getElem_push_eq] at h2
      exact absurd h2 is
  · have := c.tight; simp [Dict.fill]; omega

/-- What is asked besides `Fields` for a name that the instance has not. `fill`, `none_`: of the table of a dict, and of the C code that looks in it for a text (`lp_find_str`), which
is unsure where a key is an integer that has the hash of the name. `learn_keeps`, `share_keeps`: the class may take the keys of this instance for the next ones, and the dict may take those of another
one; what it has stays. `hash`: that a name carries the hash of its text. -/
structure Adds (c d : U) (p : Value) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy : Value → Prop) (D : Dict → World → Prop) : Prop extends Fields c d p N T Fit Easy D where
  hash : ∀ n, N n → n.h = hashOf (key n)
  name : ∀ n, N n → Fit (key n)
  fill : ∀ e n v w, N n → D e w → Keyed (pairs e) → place e (key n) = none → (e.nextIs n.h n.s w).val = true → v ≠ .unbound → Fit v → e.vals.size < 0x10000 → T (e.fill v)
  none_ : ∀ e n v w, N n → D e w → Keyed (pairs e) → place e (key n) = none → ((privately LeanPython.VM.putAt) d n.h n.s v w).val = Dict.nowhere ∨ ((privately LeanPython.VM.putAt) d n.h n.s v w).val = Dict.unsure
  none_keeps : ∀ e (n : Nm) v, N n → place e (key n) = none → Keeps (D e) ((privately LeanPython.VM.putAt) d n.h n.s v)
  learn_keeps : ∀ e, Keeps (D e) (learn c d)
  share_keeps : ∀ l, Keeps (Kept D l) (Dict.shareIn d)

section
variable {c d : U} {p : Value} {N : Nm → Prop} {T : Dict → Prop} {Fit Easy : Value → Prop} {D : Dict → World → Prop} {l : Pairs} {n : Nm} {v : Value}

theorem nowhere_done : (Dict.nowhere == (0 : USize) - 3) = false := by
  rw [beq_eq_false_iff_ne]; intro e
  have e := congrArg USize.toNat e
  change (USize.ofNat 0xFFFFFFFFFFFFFFFF).toNat = _ at e
  rw [USize.toNat_ofNat', USize.toNat_sub] at e
  rcases System.Platform.numBits_eq with h | h <;> simp [h] at e

/-- **What `putAttr` does for a name that is not there**: the pair goes last, whichever of the two ways the code takes. -/
theorem does_putAttr_new (as : Adds c d p N T Fit Easy D) (nn : N n) (new : look l (key n) = none) (is : v ≠ .unbound) (fits : Fit v) (short : l.length < 0x7FFC) :
    Does (Kept D l) (putAttr c d n v) () (Kept D (l ++ [(key n, v)])) := by
  rintro w ⟨e, dw, cols, ke, rfl⟩
  have pl : place e (key n) = none := (place_absent e _).2 new
  have small : e.vals.size < 0x10000 := by have := cols.tight; have := cols.live; omega
  have d1 := as.dict.reads_keeps e w dw
  have d2 := as.next_keeps e n _ d1
  have keyed : Keyed (pairs e ++ [(key n, v)]) := by rw [← put_new new]; exact keyed_put ke (plain_key n)
  unfold putAttr
  have first : view (liftM (d.ref Dict).get : M Dict) w = .ok e (after (rdDict d) w) := says_of (rdDict d) w e (as.dict.reads e w dw)
  simp only [view_bind, first, End.next]
  cases h : (e.nextIs n.h n.s (after (rdDict d) w)).val with
  | true =>
    obtain ⟨a, b⟩ := fill_pairs e cols (key n) v (nextIs_key e _ _ _ h) is
    refine ⟨_, by simp only [says_of (e.nextIs n.h n.s) _ _ h, ↓reduceIte]; exact view_lift (modDict d (·.fill v)) _, _, ?_, b, a ▸ keyed, a⟩
    exact as.dict.write e (·.fill v) _ d2 (as.fill e n v _ nn d1 ke pl h is fits small)
  | false =>
    obtain ⟨a, b⟩ := push_pairs e cols n.h (key n) v is
    have right (u : World) (du : D e u) : D (e.push n.h (key n) v) (after (modDict d (·.push n.h (key n) v)) u) := as.dict.write e (·.push n.h (key n) v) _ du
      (by rw [as.hash n nn]; exact as.dict.tables.push e (key n) v (as.dict.right e u du) ke (plain_key n) pl is (as.name n nn) fits small)
    have write (u : World) : view (liftM ((d.ref Dict).modify (·.push n.h (mkText n.s) v)) : M Unit) u = .ok () (after (modDict d (·.push n.h (key n) v)) u) := view_lift (modDict d (·.push n.h (key n) v)) u
    have good (u : World) (du : D (e.push n.h (key n) v) u) : Kept D (pairs e ++ [(key n, v)]) u := ⟨_, du, b, a ▸ keyed, a⟩
    have d3 := as.none_keeps e n v nn pl _ d2
    rcases as.none_ e n v _ nn d2 ke pl with at_ | at_
    · have d5 := as.learn_keeps _ _ (right _ d3)
      simp only [says_of (e.nextIs n.h n.s) _ _ h, Bool.false_eq_true, ↓reduceIte, view_withNum, at_, nowhere_done, nowhere_is.2.1, view_bind, write, End.next]
      cases q : (learn c d (after (modDict d (·.push n.h (key n) v)) (after ((privately LeanPython.VM.putAt) d n.h n.s v) (after (e.nextIs n.h n.s) (after (rdDict d) w))))).val with
      | true => exact ⟨_, by simp only [says_of (learn c d) _ _ q, Bool.not_true, Bool.false_eq_true, ↓reduceIte, view_pure], good _ d5⟩
      | false => exact ⟨_, by simp only [says_of (learn c d) _ _ q, Bool.not_false, ↓reduceIte]; exact view_lift _ _, as.share_keeps _ _ (good _ d5)⟩
    · -- C gives up: an integer has the hash of the name
      have d4 := as.none_keeps e n v nn pl _ d3
      simp only [says_of (e.nextIs n.h n.s) _ _ h, Bool.false_eq_true, ↓reduceIte, view_withNum, at_, unsure_done, nowhere_is.2.2.2]
      unfold putStr
      rw [view_withNum]
      rcases as.none_ e n v _ nn d3 ke pl with at' | at'
      · rw [at']; simp only [nowhere_done, nowhere_is.1, nowhere_is.2.1, Bool.false_eq_true, ↓reduceIte, write]
        exact ⟨_, rfl, good _ (right _ d4)⟩
      · rw [at']; simp only [unsure_done, USize.lt_irrefl, nowhere_is.2.2.2, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨t, run, dt⟩ := does_askAt as.toFields (as.hash n nn) ke _ d4
        refine ⟨_, ?_, good _ (right t dt)⟩
        show view (do match ← (privately LeanPython.VM.askAt) d n with
          | some i => (d.ref Dict).modify (·.setAt i v)
          | none => (d.ref Dict).modify (·.push n.h (mkText n.s) v) : M Unit) _ = _
        simp only [view_bind, run, pl, End.next, write]

/-- **`x.n = v`** for a name that is not there. -/
theorem does_store_new (as : Adds c d p N T Fit Easy D) (nn : N n) (new : look l (key n) = none) (is : v ≠ .unbound) (fits : Fit v) (short : l.length < 0x7FFC) :
    Does (Kept D l) (store (.obj (.cls c) d p) n v) () (Kept D (l ++ [(key n, v)])) := by
  rintro w ⟨e, dw, cols, ke, rfl⟩
  obtain ⟨k, k1, k2, k4, kind⟩ := as.kind
  have d1 := as.kind_keeps e w dw
  have d2 := as.bare_keeps e n _ d1
  obtain ⟨t, run, kt⟩ := does_putAttr_new as nn new is fits short _ ⟨e, as.dict.reads_keeps e _ d2, cols, ke, rfl⟩
  refine ⟨t, ?_, kt⟩
  unfold store
  simp only [view_bind, says_of (clsKind c) _ _ (kind e w dw), End.next, k2, k4, Bool.false_eq_true, ↓reduceIte, says_of (mroStr c n.h n.s) _ _ (as.bare e n _ nn d1),
    says_of (rdDict d) _ _ (as.dict.reads e _ d2), as.here e (as.dict.right e _ d2), Option.isSome_none, run]

-- ------------------------------------------------------------
-- `Gate.__init__`
-- ------------------------------------------------------------

variable {fr : Frame} {A B C E' : World → Prop}

/-- `x.n = v` as a target: `x`, then the write. -/
theorem does_to_attr {q : Nat} {o : LeanPython.VM.E} {x : Value} (obj : Does A (quick evalB fr o) x B) (pos : ∀ p, Keeps B (setPos p)) (write : Does B (store x n v) () C) :
    Does A (assign fr (.attr q o n) v) () C := by
  intro w aw
  obtain ⟨t, one, bt⟩ := obj w aw
  obtain ⟨u, two, cu⟩ := write _ (pos q _ bt)
  exact ⟨u, by rw [assign.eq_def]; simp only [view_bind, one, End.next, view_lift (setPos q), two], cu⟩

/-- `t1, t2, t3 = e1, e2, e3`: the three values first, then the targets from left to right. No tuple is made. -/
theorem does_assign_three {q : Nat} {t1 t2 t3 : LeanPython.VM.T} {e1 e2 e3 : LeanPython.VM.E} {x y z : Value} (still : Still fr A) (plain : ∀ p e, e1 ≠ .star p e) (plain' : ∀ p e, e2 ≠ .star p e)
    (plain'' : ∀ p e, e3 ≠ .star p e) (a : Does A (quick evalB fr e1) x A) (b : Does A (quick evalB fr e2) y A) (c : Does A (quick evalB fr e3) z A)
    (one : Does A (assign fr t1 x) () B) (two : Does B (assign fr t2 y) () C) (three : Does C (assign fr t3 z) () E') :
    Does A (execB fr (.assign #[.seq q #[t1, t2, t3] none] (.tuple #[e1, e2, e3]))) .next E' := by
  intro w aw
  have aw0 := still.quiet_keeps _ aw
  obtain ⟨u1, r1, k1⟩ := a _ aw0
  obtain ⟨u2, r2, k2⟩ := b u1 k1
  obtain ⟨u3, r3, k3⟩ := c u2 k2
  obtain ⟨v1, s1, l1⟩ := one _ (still.pos_keeps q _ k3)
  obtain ⟨v2, s2, l2⟩ := two v1 l1
  obtain ⟨v3, s3, l3⟩ := three v2 l2
  have args := args_ok (.cons r1 (.cons r2 (.cons r3 (.nil _)))) 0 (Array.mkEmpty 3) (es := #[e1, e2, e3]) rfl
  have stars (f : LeanPython.VM.E → Bool) (no : ∀ e, (∀ p x, e ≠ .star p x) → f e = false) : #[e1, e2, e3].any f 0 (0 + 1 + 1 + 1) = false := by
    simp [no e1 plain, no e2 plain', no e3 plain'']
  refine ⟨v3, ?_, l3⟩
  rw [execB.eq_def]
  simp only [List.size_toArray, List.length_cons, List.length_nil, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero]
  simp only [view_bind, says_of attending _ _ (still.quiet _ aw), End.next, BEq.rfl, Bool.not_false, Bool.and_true]
  rw [stars _ (by intro e h; split <;> first | rfl | exact absurd rfl (h _ _))]
  simp only [Bool.not_false, Bool.and_true, ↓reduceIte, view_bind, args, End.next, view_lift (setPos q)]
  rw [assignAll.eq_def]
  simp [view_bind, End.next, -bind_pure_comp, s1]
  rw [assignAll.eq_def]
  simp [view_bind, End.next, -bind_pure_comp, s2]
  rw [assignAll.eq_def]
  simp [view_bind, End.next, -bind_pure_comp, s3]
  rw [assignAll.eq_def]
  simp [view_pure]

theorem does_fall {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} (h : ¬i < ss.size) : Does A (bodyFrom fr (.mk ss lines susp) i) .none A := fun w aw =>
  ⟨w, body_end fr ss lines susp i h w, aw⟩

/-- The frame `fr` of `__init__` runs: its variables are the instance and the two arguments, and the attributes are in the dict that `S` follows. -/
structure Making (fr : Frame) (c d : U) (p x y : Value) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy : Value → Prop) (S : Dict → World → Prop) : Prop where
  adds : Adds c d p N T Fit Easy S
  still : ∀ l, Still fr (Kept S l)
  self_ : ∀ l w, Kept S l w → (slotGetPrim fr.locals.ref 0 w).val = .obj (.cls c) d p
  one : ∀ l w, Kept S l w → (slotGetPrim fr.locals.ref 1 w).val = x
  two : ∀ l w, Kept S l w → (slotGetPrim fr.locals.ref 2 w).val = y
  var_keeps : ∀ l i, i < 3 → Keeps (Kept S l) (slotGetPrim fr.locals.ref i)

/-- The code of `Gate.__init__`. -/
abbrev initBody (calls seen cell fail : Nm) (q p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 : Nat) (self nc nf : String) (lines : Array Nat) (susp : Bool) : Block :=
  .mk #[.assign #[.seq q #[.attr p1 (.loc 0 self q1) cell, .attr p2 (.loc 0 self q2) fail, .attr p3 (.loc 0 self q3) calls] none] (.tuple #[.loc 1 nc q4, .loc 2 nf q5, .const (.int 0)]),
    .assign #[.attr p4 (.loc 0 self q6) seen] (.const .none)] lines susp

/-- **`Gate.__init__`**, from an instance that has no attribute:
```
self.cell, self.fail, self.calls = cell, fail, 0
self.seen = None
```
It ends, and the attributes are the four, in this order, `cell` **being the list that was given**. -/
theorem init_ends {S : Dict → World → Prop} {e : U} {b : Bool} {calls seen cell fail : Nm} (making : Making fr c d p (.list e) (.bool b) N T Fit Easy S) (names : Names N calls seen cell fail)
    (fits : Fit (.list e)) (fits' : Fit (.bool b)) (zero : Fit (.int 0)) (none_ : Fit .none) {q p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 : Nat} {self nc nf : String} {lines : Array Nat} {susp : Bool} :
    Ends (Kept S []) (bodyFrom fr (initBody calls seen cell fail q p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 self nc nf lines susp) 0) (.ok .none) (Kept S (fresh calls seen cell fail e b)) := by
  have once := names.once
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at once
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := once
  have ne {i j : Nm} (h : key i ≠ key j) : same (key i) (key j) = false := by
    rw [Bool.eq_false_iff]; exact fun e => h ((same_iff (plain_key i) (plain_key j)).1 e)
  have still := making.still
  have me (l) (r : Nat) : Does (Kept S l) (quick evalB fr (.loc 0 self r)) (.obj (.cls c) d p) (Kept S l) := does_var nofun (making.self_ l) (making.var_keeps l 0 (by omega))
  have new {l} {n : Nm} {v : Value} (r r' : Nat) (nn : N n) (h : look l (key n) = none) (is : v ≠ .unbound) (f : Fit v) (short : l.length < 0x7FFC) :
      Does (Kept S l) (assign fr (.attr r (.loc 0 self r') n) v) () (Kept S (l ++ [(key n, v)])) := does_to_attr (me l r') (still l).pos_keeps (does_store_new making.adds nn h is f short)
  have three := does_assign_three (q := q) (x := .list e) (y := .bool b) (z := .int 0) (e1 := .loc 1 nc q4) (e2 := .loc 2 nf q5) (e3 := .const (.int 0)) (still []) nofun nofun nofun (does_var (n := nc) (p := q4) nofun (making.one []) (making.var_keeps [] 1 (by omega)))
    (does_var (n := nf) (p := q5) nofun (making.two []) (making.var_keeps [] 2 (by omega))) (does_const (.int 0))
    (new p1 q1 names.cell_ rfl nofun fits (by simp)) (new p2 q2 names.fail_ (by simp [look, ne n6]) nofun fits' (by simp))
    (new p3 q3 names.calls_ (by simp [look, ne (Ne.symm n2), ne (Ne.symm n3)]) nofun zero (by simp))
  have last := does_assign_attr (q := p4) (still _) (does_const .none) (me _ q6) (still _).pos_keeps
    (does_store_new making.adds names.seen_ (l := [(key cell, .list e), (key fail, .bool b), (key calls, .int 0)]) (by simp [look, ne (Ne.symm n4), ne (Ne.symm n5), ne n1]) nofun none_ (by simp))
  exact does_body (by simp) (still _) (fun _ => nofun) three (does_body (by simp) (still _) (fun _ => nofun) last (does_fall (by simp)))

/-- From `w`, where the caller runs and the instance has no attribute, `__init__` opens the frame `fr`; after it the caller has its worlds again (`C`). -/
structure Inits (f : U) (d0 : Nat) (C : Pairs → World → Prop) (c d : U) (p x y : Value) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy : Value → Prop) (body : Block) (l : Pairs) (fr : Frame)
    (S : Dict → World → Prop) (R : World → Prop) (w : World) : Prop extends Enters f #[.obj (.cls c) d p, x, y] d0 fr (Kept S []) (Kept S l) R w where
  code : fr.code.body = body
  making : Making fr c d p x y N T Fit Easy S
  held : ∀ t, Kept S l t → R t
  again : ∀ t, Reads depth d0 t → R t → C l t
/-- **`Gate.__init__(gate, cell, fail)`, from its call.** What it leaves is what `mixed_call` begins with (`fresh_before`). -/
theorem init_call {f : U} {d0 : Nat} {C : Pairs → World → Prop} {e : U} {b : Bool} {calls seen cell fail : Nm} (names : Names N calls seen cell fail)
    (fits : Fit (.list e)) (fits' : Fit (.bool b)) (zero : Fit (.int 0)) (none_ : Fit .none) (taken : Waits) (written : Depths d0)
    {q p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 : Nat} {self nc nf : String} {lines : Array Nat} {susp : Bool}
    (inits : ∀ w, C [] w → ∃ fr S R, Inits f d0 C c d p (.list e) (.bool b) N T Fit Easy (initBody calls seen cell fail q p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 self nc nf lines susp)
      (fresh calls seen cell fail e b) fr S R w) :
    Ends (C []) (callFunc f #[.obj (.cls c) d p, .list e, .bool b] #[]) (.ok .none) (C (fresh calls seen cell fail e b)) := by
  refine ends_each fun w cw => ?_
  obtain ⟨fr, S, R, h⟩ := inits w cw
  refine (ends_enter h.toEnters taken written (fun _ q => q) ?_ h.held).then_ fun u hu => h.again u hu.1 hu.2
  rw [h.code]; exact init_ends h.making names fits fits' zero none_
end

-- ------------------------------------------------------------
-- What `init_call` asks holds together
-- ------------------------------------------------------------

namespace Any
/-- `Adds`, field by field, for any machine; `learn` and `share` are what the class and the dict do of keys. -/
structure Adds {W F R : Type} (m : Machine W F R) (i : Instance W) (learn : Step W Bool) (share : W → W) (r : R) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy : Value → Prop)
    (D : Dict → W → Prop) : Prop extends Attrs m.mem i r N T Fit Easy D where
  hash : ∀ n, N n → n.h = hashOf (key n)
  name : ∀ n, N n → Fit (key n)
  fill : ∀ e n v w, N n → D e w → Keyed (pairs e) → place e (key n) = none → (i.next e n w).1 = true → v ≠ .unbound → Fit v → e.vals.size < 0x10000 → T (e.fill v)
  none_ : ∀ e n v w, N n → D e w → Keyed (pairs e) → place e (key n) = none → (i.put n v w).1 = Dict.nowhere ∨ (i.put n v w).1 = Dict.unsure
  none_keeps : ∀ e (n : Nm) v, N n → place e (key n) = none → Stays (D e) fun w => (i.put n v w).2
  learn_keeps : ∀ e, Stays (D e) learn.next
  share_keeps : ∀ l, Stays (Kept D l) share
structure Making {W F R : Type} (m : Machine W F R) (i : Instance W) (learn : Step W Bool) (share : W → W) (r : R) (fr : F) (o x y : Value) (N : Nm → Prop) (T : Dict → Prop)
    (Fit Easy : Value → Prop) (S : Dict → W → Prop) : Prop where
  adds : Adds m i learn share r N T Fit Easy S
  still : ∀ l, Still m fr (Kept S l)
  self_ : ∀ l w, Kept S l w → (m.get fr 0 w).1 = o
  one : ∀ l w, Kept S l w → (m.get fr 1 w).1 = x
  two : ∀ l w, Kept S l w → (m.get fr 2 w).1 = y
  var_keeps : ∀ l j, j < 3 → Stays (Kept S l) (m.get fr j).next
structure Inits {W F R : Type} (m : Machine W F R) (i : Instance W) (learn : Step W Bool) (share : W → W) (r : R) (f : U) (d0 : Nat) (C : Pairs → W → Prop) (o x y : Value) (N : Nm → Prop)
    (T : Dict → Prop) (Fit Easy : Value → Prop) (body : Block) (l : Pairs) (fr : F) (S : Dict → W → Prop) (Q : W → Prop) (w : W) : Prop
    extends Enters m f #[o, x, y] d0 fr (Kept S []) (Kept S l) Q w where
  code : m.body fr = body
  making : Making m i learn share r fr o x y N T Fit Easy S
  held : ∀ t, Kept S l t → Q t
  again : ∀ t, (m.deep t).1 = d0 → Q t → C l t
end Any

section
variable {fr : Frame} {c d f : U} {p x y : Value} {N : Nm → Prop} {T : Dict → Prop} {Fit Easy : Value → Prop} {S : Dict → World → Prop}
theorem adds_iff : Adds c d p N T Fit Easy S ↔ Any.Adds python (instanceOf c d p) (act (learn c d)) (after (Dict.shareIn d)) d N T Fit Easy S :=
  ⟨fun h => ⟨(fields_iff ..).1 h.toFields, h.hash, h.name, h.fill, h.none_, h.none_keeps, h.learn_keeps, h.share_keeps⟩,
    fun h => ⟨(fields_iff ..).2 h.toAttrs, h.hash, h.name, h.fill, h.none_, h.none_keeps, h.learn_keeps, h.share_keeps⟩⟩
theorem making_iff : Making fr c d p x y N T Fit Easy S ↔ Any.Making python (instanceOf c d p) (act (learn c d)) (after (Dict.shareIn d)) d fr (.obj (.cls c) d p) x y N T Fit Easy S :=
  ⟨fun h => ⟨adds_iff.1 h.adds, fun l => still_iff.1 (h.still l), h.self_, h.one, h.two, h.var_keeps⟩,
    fun h => ⟨adds_iff.2 h.adds, fun l => still_iff.2 (h.still l), h.self_, h.one, h.two, h.var_keeps⟩⟩
theorem inits_iff {d0 : Nat} {C : Pairs → World → Prop} {body : Block} {l : Pairs} {Q : World → Prop} {w : World} : Inits f d0 C c d p x y N T Fit Easy body l fr S Q w ↔
    Any.Inits python (instanceOf c d p) (act (learn c d)) (after (Dict.shareIn d)) d f d0 C (.obj (.cls c) d p) x y N T Fit Easy body l fr S Q w :=
  ⟨fun h => ⟨enters_iff.1 h.toEnters, h.code, making_iff.1 h.making, h.held, h.again⟩, fun h => ⟨enters_iff.2 h.toEnters, h.code, making_iff.2 h.making, h.held, h.again⟩⟩
end

namespace Model
theorem fill_right {e : Dict} {k v : Value} (t : Right e) (next : e.vals.size < e.ks.size ∧ e.ks[e.vals.size]! = k) (is : v ≠ .unbound) (small : e.vals.size < 0x10000) : Right (e.fill v) :=
  ⟨(fill_pairs e t.1 k v next is).2, by simp [Dict.fill]; omega, by simp [Dict.fill, t.2.2.1], by simpa [Dict.fill] using t.2.2.2⟩

/-- **All that `init_call` asks holds together**, for any list and either bit: there is a world where `Gate.__init__` can be called, `w0`, with an instance that has nothing yet. -/
theorem init_witness (f g d : U) (c p x : Value) (e : U) (b : Bool) (d0 : Nat) (n wn : Nm) (l : Pairs) (bodies : Nat → Block) :
    ∃ (m : Machine Whole Nat Nat) (i : Instance Whole) (learn : Step Whole Bool) (share : Whole → Whole) (C : Pairs → Whole → Prop) (w0 : Whole), C [] w0 ∧
      (∀ e w, (m.mem.take (m.mem.wait e w)).1 = e) ∧ (∀ d w, Any.Deep m d (m.deepen d w) ∧ Any.Deep m d (m.depth d w)) ∧ m.body = bodies ∧
      ∀ w, C [] w → ∃ fr S Q, Any.Inits m i learn share 1 f d0 C (.obj c d p) (.list e) (.bool b) (fun j => key j ≠ key n ∧ j.h = hashOf (key j)) Right (fun _ => True) Easy (bodies 0) l fr S Q w := by
  let m := whole wn f g (fun _ => x) bodies
  let i := gate n (.obj .none d (.prop g))
  let C (l : Pairs) : Whole → Prop := Kept (Kind 1 fun o w => w.depth = d0 ∧ Has (o 0) []) l
  let S : Dict → Whole → Prop := Kind 1 fun o w => (w.depth = d0 + 1 ∧ w.vars 0 = Vars.of #[.obj c d p, .list e, .bool b]) ∧ Has (o 0) []
  have isC (l w) : C l w ↔ w.depth = d0 ∧ Has (w.mem.cells 0) [] ∧ Has (w.mem.cells 1) l := both1 ..
  have isS (l w) : Kept S l w ↔ (w.depth = d0 + 1 ∧ w.vars 0 = Vars.of #[.obj c d p, .list e, .bool b]) ∧ Has (w.mem.cells 0) [] ∧ Has (w.mem.cells 1) l := both1 ..
  have bare : Has Dict.empty [] := ⟨⟨cols_empty.1, by simp [Dict.empty], bare_empty⟩, cols_empty.1, ⟨by simp [cols_empty.2, keys], by simp [cols_empty.2, keys]⟩, cols_empty.2⟩
  refine ⟨m, i, fun w => (false, w), id, C, ⟨⟨fun _ => .empty, id, .none, false⟩, d0, fun _ => Vars.of #[], fun _ => #[], 0⟩, ?_, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, fun w cw => ?_⟩
  · rw [isC]; exact ⟨rfl, bare, bare⟩
  rw [isC] at cw
  have fields := attrs_whole n (.obj .none d (.prop g)) (fun o w => (w.depth = d0 + 1 ∧ w.vars 0 = Vars.of #[.obj c d p, .list e, .bool b]) ∧ Has (o 0) []) fun _ _ _ h => h
  refine ⟨0, S, fun t => Has (t.mem.cells 0) [] ∧ Has (t.mem.cells 1) l, ?_⟩
  exact {
    toEnters := enters_whole cw.1 rfl (by rw [isS]; exact ⟨⟨rfl, rfl⟩, cw.2⟩) (fun _ _ h => h) fun _ _ h => h
    code := rfl
    making := {
      adds := {
        dict := fields.dict, kind := fields.kind, kind_keeps := fields.kind_keeps, own_keeps := fields.own_keeps, here := fields.here, find_keeps := fields.find_keeps, asks := fields.asks, asks_keeps := fields.asks_keeps
        next_keeps := fields.next_keeps, more_keeps := fields.more_keeps, held_keeps := fields.held_keeps, bare_keeps := fields.bare_keeps
        bare := fun e j w nj => fields.bare e j w nj.1
        own := fun e j v w nj => fields.own e j v w nj.1
        find := fun e j v w nj => fields.find e j v w nj.1
        next := fun e j w nj => fields.next e j w nj.1
        put := fun e j k v w nj => fields.put e j k v w nj.1
        hash := fun _ h => h.2
        name := fun _ _ => trivial
        fill := fun e j v w _ dw _ pl next is _ small => by
          obtain ⟨o, -, h⟩ := dw
          simp only [i, gate, lift, instance_, decide_eq_true_eq] at next
          exact fill_right h.2.1 next.2 is small
        none_ := fun e j v w _ dw _ pl => by
          obtain ⟨o, -, h⟩ := dw
          simp only [i, gate, lift, instance_, h.1, pl]
          split
          · exact .inr rfl
          · exact .inl rfl
        none_keeps := fun e j v _ pl w dw => by
          have h := dw
          obtain ⟨o, -, h⟩ := h
          simp only [i, gate, lift, instance_, h.1, pl]
          split <;> exact dw
        learn_keeps := fun _ _ h => h
        share_keeps := fun _ _ h => h }
      still := fun _ => still_whole ..
      self_ := fun l w k => by rw [isS] at k; exact congrFun k.1.2 0
      one := fun l w k => by rw [isS] at k; exact congrFun k.1.2 1
      two := fun l w k => by rw [isS] at k; exact congrFun k.1.2 2
      var_keeps := fun _ _ _ _ h => h }
    held := fun t k => by rw [isS] at k; exact k.2
    again := fun t dt k => by rw [isC]; exact ⟨dt, k⟩ }
end Model
end LeanPython.VM.Kernel
