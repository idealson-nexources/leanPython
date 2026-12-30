/- `for x in it` for any iterator, and `for k in d` for a dict: the keys in their order, a body that changes the values, and the `RuntimeError` after a body that changes how many there are. After `KernelDivide.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelDivide
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

-- ------------------------------------------------------------
-- A loop over an iterator
-- ------------------------------------------------------------

/-- One turn whose body runs to its end, or to a `continue`. -/
theorem iter_goes (fr : Frame) (p i : Nat) (body : Block) (it v : Value) (f : Flow) (w w1 w2 w3 t t1 : World) (item : view (nextV it) (after (setPos p) w) = .ok v w1) (is : v ≠ .unbound)
    (quiet : says attending w1 = .ok false w2) (put : view (setLoc fr i v) w2 = .ok () w3) (run : view (execFrom fr body 0) w3 = .ok f t) (goes : f = .next ∨ f = .cont)
    (still : says attending t = .ok false t1) : view (forLoop fr p (.loc i) body it) w = view (forLoop fr p (.loc i) body it) t1 := by
  conv => lhs; rw [forLoop.eq_def]
  rcases goes with rfl | rfl <;> cases v <;> first
    | exact absurd rfl is
    | simp only [view_bind, view_lift (setPos p), item, quiet, put, run, still, End.next, Bool.false_eq_true, ↓reduceIte]
/-- One whose body leaves the loop: its outcome is that of the loop. -/
theorem iter_stops (fr : Frame) (p i : Nat) (body : Block) (it v : Value) (w w1 w2 w3 : World) (r : End Flow) (item : view (nextV it) (after (setPos p) w) = .ok v w1) (is : v ≠ .unbound)
    (quiet : says attending w1 = .ok false w2) (put : view (setLoc fr i v) w2 = .ok () w3) (run : view (execFrom fr body 0) w3 = r) (stops : Stops r) :
    view (forLoop fr p (.loc i) body it) w = r := by
  rw [forLoop.eq_def]
  rcases r with _ | t | ⟨f, t⟩
  · cases v <;> first | exact absurd rfl is | simp only [view_bind, view_lift (setPos p), item, quiet, put, run, End.next, Bool.false_eq_true, ↓reduceIte]
  · cases v <;> first | exact absurd rfl is | simp only [view_bind, view_lift (setPos p), item, quiet, put, run, End.next, Bool.false_eq_true, ↓reduceIte]
  · cases f <;> first | exact stops.elim | (cases v <;> first | exact absurd rfl is | simp only [view_bind, view_lift (setPos p), item, quiet, put, run, End.next, Bool.false_eq_true, ↓reduceIte, view_pure])

/-- What the iterator does when the loop asks it: an item, its end, or an exception, which is the outcome of the loop. -/
inductive Asked (it : Value) (w : World) (N : Value → World → Prop) (E : World → Prop) (Q : End Flow → Prop) : Prop where
  | item (v : Value) (t : World) (run : view (nextV it) w = .ok v t) (is : v ≠ .unbound) (next : N v t)
  | over (t : World) (run : view (nextV it) w = .ok .unbound t) (last : E t)
  | error (t : World) (run : view (nextV it) w = .err t) (says : Q (.err t))

/-- **The rule of `for x in it`, whatever the iterator.** `I k`: before the turn `k`, where the iterator is asked; `N k v`: it gave `v`; `J k`: the variable has it. The loop ends after `n` turns at the most, in a world
of `E`, or with an outcome of which `Q` is true: that of the body, or the exception of the iterator. `Q`: as in `range_rule_any`. -/
theorem iter_rule_any {fr : Frame} {p i : Nat} {body : Block} {it : Value} (Q : End Flow → Prop) {n : Nat} {I J : Nat → World → Prop} {N : Nat → Value → World → Prop} {E : World → Prop}
    (steady : ∀ k, Still fr (I k)) (quiet : ∀ k v w, N k v w → (attending w).val = false) (untraced : ∀ w, E w → (tracing.get w).val = false) (over_keeps : Keeps E tracing.get)
    (ask : ∀ k, k ≤ n → ∀ w, I k w → Asked it w (fun v t => k < n ∧ N k v t) E Q)
    (bind : ∀ k, k < n → ∀ v w, N k v w → ∃ t, view (setLoc fr i v) (after attending w) = .ok () t ∧ J k t)
    (turn : ∀ k, k < n → ∀ s, J k s → (∃ f t, view (execFrom fr body 0) s = .ok f t ∧ (f = .next ∨ f = .cont) ∧ I (k + 1) t) ∨ (∃ r, view (execFrom fr body 0) s = r ∧ Stops r ∧ Q r)) :
    ∀ m k, k + m = n → ∀ w, I k w → (∃ u, view (forLoop fr p (.loc i) body it) w = .ok .next u ∧ E u) ∨ Q (view (forLoop fr p (.loc i) body it) w) := by
  intro m
  induction m with
  | zero =>
    intro k e w iw
    rcases ask k (by omega) _ ((steady k).pos_keeps p _ iw) with ⟨v, t, run, is, lt, -⟩ | ⟨t, run, last⟩ | ⟨t, run, q⟩
    · omega
    · refine .inl ⟨_, ?_, over_keeps _ last⟩
      rw [forLoop.eq_def]
      simp only [view_bind, view_lift (setPos p), run, End.next, says_of tracing.get _ _ (untraced _ last), Bool.false_eq_true, ↓reduceIte, view_pure]
    · refine .inr ?_
      rw [forLoop.eq_def]
      simpa only [view_bind, view_lift (setPos p), run, End.next] using q
  | succ m ih =>
    intro k e w iw
    rcases ask k (by omega) _ ((steady k).pos_keeps p _ iw) with ⟨v, t, run, is, lt, nt⟩ | ⟨t, run, last⟩ | ⟨t, run, q⟩
    · obtain ⟨u, put, ju⟩ := bind k lt v t nt
      have calm := says_of attending _ _ (quiet k v t nt)
      rcases turn k lt u ju with ⟨f, z, go, goes, iz⟩ | ⟨r, go, stops, q⟩
      · rw [iter_goes fr p i body it v f w t _ u z _ run is calm put go goes (says_of attending _ _ ((steady (k + 1)).quiet _ iz))]
        exact ih (k + 1) (by omega) _ ((steady (k + 1)).quiet_keeps _ iz)
      · rw [iter_stops fr p i body it v w t _ u r run is calm put go stops]
        exact .inr q
    · refine .inl ⟨_, ?_, over_keeps _ last⟩
      rw [forLoop.eq_def]
      simp only [view_bind, view_lift (setPos p), run, End.next, says_of tracing.get _ _ (untraced _ last), Bool.false_eq_true, ↓reduceIte, view_pure]
    · refine .inr ?_
      rw [forLoop.eq_def]
      simpa only [view_bind, view_lift (setPos p), run, End.next] using q

-- ------------------------------------------------------------
-- The iterator of a dict
-- ------------------------------------------------------------

/-- Where an iterator over a dict stands: the next place, the number of keys that the dict had, how many it has still to give. -/
structure Place where
  i : Nat
  live : Nat
  left : Nat
/-- What the iterator gives for an entry: the key, the value, or both, as `kind` says. -/
def itemOf (kind : Nat) (e : Entry) : Value := if kind = 0 then e.k else if kind = 1 then e.v else .tuple #[e.k, e.v]

/-- **The laws of the iterator `c` over the dict of the cell `r`.** `P d q`: the dict is `d`, and the iterator stands at `q`, or is at its end (`none`). `quick`: `iterStep`, which is C, either gives nothing and changes nothing, or gives
the item that stands at `q` and moves on, and this only while the dict has as many keys as at the start. -/
structure Walk (r c : U) (kind : Nat) (P : Dict → Option Place → World → Prop) : Prop where
  small : kind < 3
  quiet : ∀ d q w, P d q w → (attending w).val = false
  quiet_keeps : ∀ d q, Keeps (P d q) attending
  quick : ∀ d q w, P d (some q) w → (iterStep c w).val = .unbound ∧ P d (some q) (after (iterStep c) w) ∨
    ∃ j e, d.live = q.live ∧ 0 < q.left ∧ d.first q.i = some (j, e) ∧ (iterStep c w).val = itemOf kind e ∧ P d (some ⟨j + 1, q.live, q.left - 1⟩) (after (iterStep c) w)
  stands : ∀ d q w, P d (some q) w → ((c.ref Iter).get w).val = .dict kind r q.i q.live q.left
  stands_keeps : ∀ d q, Keeps (P d (some q)) (c.ref Iter).get
  reads : ∀ d q w, P d q w → (rdDict r w).val = d
  reads_keeps : ∀ d q, Keeps (P d q) (rdDict r)
  moves : ∀ d (q q' : Place), Leads (P d (some q)) ((c.ref Iter).set (.dict kind r q'.i q'.live q'.left)) (P d (some q'))
  finish : ∀ d q, Leads (P d (some q)) ((c.ref Iter).set .done) (P d none)

section
variable {r c : U} {kind : Nat} {P : Dict → Option Place → World → Prop} {d : Dict} {q : Place} {name : String}

/-- `iterMore` on the iterator of a dict, where the dict has as many keys as at the start. -/
theorem more_dict (h : Walk r c kind P) (same_ : d.live = q.live) (w : World) (pw : P d (some q) w) :
    match d.first q.i with
    | none => ∃ t, view (iterMore (.iter name c) c) w = .ok none t ∧ P d none t
    | some (j, e) => 0 < q.left → ∃ t, view (iterMore (.iter name c) c) w = .ok (some (itemOf kind e)) t ∧ P d (some ⟨j + 1, q.live, q.left - 1⟩) t := by
  have p1 := h.stands_keeps d q w pw
  have p2 := h.reads_keeps d _ _ p1
  have small : ¬ kind ≥ 6 := by have := h.small; omega
  have low : kind < 3 := h.small
  have mod : kind % 3 = kind := Nat.mod_eq_of_lt low
  have same' : (d.live != q.live) = false := by simp [same_]
  have start : view (iterMore (.iter name c) c) w = view (do
      match d.first q.i with
      | none => (c.ref Iter).set .done; return none
      | some (i, e) =>
        if q.left == 0 then raise "RuntimeError" "dictionary keys changed during iteration"
        (c.ref Iter).set (.dict kind r (i + 1) q.live (q.left - 1))
        return some (if kind == 0 then e.k else if kind == 1 then e.v else .tuple #[e.k, e.v]) : M (Option Value)) (after (rdDict r) (after (c.ref Iter).get w)) := by
    rw [iterMore.eq_def]
    simp only [view_bind, view_lift (c.ref Iter).get, h.stands d q w pw, End.next, small, ↓reduceIte, view_lift (rdDict r), h.reads d _ _ p1, same', Bool.false_eq_true, low, nextEntry, mod]
    rcases d.first q.i with _ | ⟨j, e⟩ <;> rfl
  rcases first : d.first q.i with _ | ⟨j, e⟩
  · refine ⟨_, ?_, h.finish d q _ p2⟩
    rw [start, first]; simp only [view_bind, view_lift ((c.ref Iter).set _), End.next, view_pure]
  · intro left
    refine ⟨_, ?_, h.moves d q ⟨j + 1, q.live, q.left - 1⟩ _ p2⟩
    have some_ : (q.left == 0) = false := by simp; omega
    rw [start, first]; simp only [some_, view_bind, view_lift ((c.ref Iter).set _), End.next, view_pure, Bool.false_eq_true, ↓reduceIte, itemOf, beq_iff_eq]

/-- **The next item**: from a place where an entry stands, and the dict has as many keys as at the start. By either way, that of C and that of Lean. -/
theorem does_next_dict (h : Walk r c kind P) (same_ : d.live = q.live) {j : Nat} {e : Entry} (first : d.first q.i = some (j, e)) (left : 0 < q.left) (is : itemOf kind e ≠ .unbound) :
    Does (P d (some q)) (nextV (.iter name c)) (itemOf kind e) (P d (some ⟨j + 1, q.live, q.left - 1⟩)) := by
  intro w pw
  rcases h.quick d q w pw with ⟨none_, stay⟩ | ⟨j', e', -, -, first', gives, moved⟩
  · have calm := says_of attending _ _ (h.quiet _ _ _ stay)
    have more := more_dict (name := name) h same_ _ (h.quiet_keeps _ _ _ stay)
    rw [first] at more; obtain ⟨t, run, pt⟩ := more left
    refine ⟨t, ?_, pt⟩
    unfold nextV nextLast
    rw [nextMore.eq_def]
    simp only [view_bind, view_lift (iterStep c), none_, End.next, view_try, memoryLeft, calm, Bool.false_eq_true, ↓reduceIte, view_pure, run]
  · rw [first] at first'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj first')
    refine ⟨_, ?_, moved⟩
    unfold nextV
    simp only [view_bind, view_lift (iterStep c), gives, End.next, view_pure]
/-- **The end.** -/
theorem does_next_over (h : Walk r c kind P) (same_ : d.live = q.live) (first : d.first q.i = none) : Does (P d (some q)) (nextV (.iter name c)) .unbound (P d none) := by
  intro w pw
  rcases h.quick d q w pw with ⟨none_, stay⟩ | ⟨j', e', -, -, first', -, -⟩
  · have calm := says_of attending _ _ (h.quiet _ _ _ stay)
    have more := more_dict (name := name) h same_ _ (h.quiet_keeps _ _ _ stay)
    rw [first] at more; obtain ⟨t, run, pt⟩ := more
    refine ⟨t, ?_, pt⟩
    unfold nextV nextLast
    rw [nextMore.eq_def]
    simp only [view_bind, view_lift (iterStep c), none_, End.next, view_try, memoryLeft, calm, Bool.false_eq_true, ↓reduceIte, view_pure, run]
  · rw [first] at first'; cases first'

/-- **The dict has more or fewer keys than at the start: this error**, whatever stands next, also where nothing does. The iterator is spent: it will say so each time (`2^64 - 1` keys, which no dict has). -/
theorem out_next_resized (h : Walk r c kind P) (other : d.live ≠ q.live) (w : World) (pw : P d (some q) w) :
    ∃ t, P d (some ⟨q.i, 0xFFFFFFFFFFFFFFFF, q.left⟩) t ∧ view (nextV (.iter name c)) w = view (do try raise "RuntimeError" "dictionary changed size during iteration" catch e => LeanPython.VM.ended Value.unbound e : M Value) t := by
  rcases h.quick d q w pw with ⟨none_, stay⟩ | ⟨j', e', same_, -, -, -, -⟩
  · have calm := says_of attending _ _ (h.quiet _ _ _ stay)
    have p0 := h.quiet_keeps _ _ _ stay
    have p1 := h.stands_keeps d q _ p0
    have p2 := h.reads_keeps d _ _ p1
    have p3 := h.moves d q ⟨q.i, 0xFFFFFFFFFFFFFFFF, q.left⟩ _ p2
    refine ⟨_, p3, ?_⟩
    have small : ¬ kind ≥ 6 := by have := h.small; omega
    have other' : (d.live != q.live) = true := by simp [other]
    obtain ⟨z, all⟩ := raise_ends "RuntimeError" "dictionary changed size during iteration" (after ((c.ref Iter).set (.dict kind r q.i 0xFFFFFFFFFFFFFFFF q.left)) (after (rdDict r) (after (c.ref Iter).get (after attending (after (iterStep c) w)))))
    unfold nextV nextLast
    rw [nextMore.eq_def]
    simp only [view_bind, view_lift (iterStep c), none_, End.next, view_try, memoryLeft, calm, Bool.false_eq_true, ↓reduceIte, view_pure]
    rw [iterMore.eq_def]
    simp only [view_bind, End.next, ↓reduceIte, view_lift (c.ref Iter).get, h.stands d q _ p0, small, view_lift (rdDict r),
      h.reads d _ _ p1, other', view_lift ((c.ref Iter).set _), all]
  · exact absurd same_ other

/-- **The iterator that `for` makes of a dict**: a new cell, at the first place, with the number of keys of that moment. -/
theorem getIter_dict (w : World) (dict : (rdDict r w).val = d) (plain_ : d.slots.size = 0) :
    view (getIter (.dict r)) w = .ok (.iter "dict_keyiterator" (mkU (Iter.dict 0 r 0 d.live d.live) (after (rdDict r) w)).val) (after (mkU (Iter.dict 0 r 0 d.live d.live)) (after (rdDict r) w)) := by
  unfold getIter
  rw [iterOpt.eq_def]
  simp only [view_bind, view_lift (rdDict r), dict, End.next, plain_, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, mkIter, view_pure]
  rfl
end

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {n : Nat}
  {r c : U} {kind : Nat} {P : Dict → Option Place → World → Prop} {d : Dict} {q : Place} {name : String}
include G
/-- **After a body that changed how many keys the dict has: a new `RuntimeError`**, "dictionary changed size during iteration", and the memory is as the body left it. `apart`: `RuntimeError` is no class of `StopIteration`. -/
theorem told_next_resized {re : U} (error : excT "RuntimeError" = .cls re) (more : 0 < s.left) (h : Walk r c kind P) (other : d.live ≠ q.live)
    (told : ∀ w, P d (some ⟨q.i, 0xFFFFFFFFFFFFFFFF, q.left⟩) w → Any.Told A s F n w)
    (apart : ∀ e t, Thrown (fun s => Any.Told A s F n) s re #[mkText "dictionary changed size during iteration"] e t → (isExc e "StopIteration" t).val = false) :
    Raised (P d (some q)) (nextV (.iter name c)) fun e t => Thrown (fun s => Any.Told A s F n) s re #[mkText "dictionary changed size during iteration"] e t := by
  intro w pw
  obtain ⟨t, pt, eq⟩ := out_next_resized (name := name) h other w pw
  obtain ⟨u, run, new⟩ := told_throw G (α := Value) more re (Any.one_fit (.small (light_text "dictionary changed size during iteration"))) t (told t pt)
  have run' : view (raise "RuntimeError" "dictionary changed size during iteration" : M Value) t = .err u := by rw [raise, error]; exact run
  have no := apart _ _ new
  have keeps {f : World → World} (hf : ∀ L w, A L w → A L (f w)) {e : Value} {z : World} (new : Thrown (fun s => Any.Told A s F n) s re #[mkText "dictionary changed size during iteration"] e z) :
      Thrown (fun s => Any.Told A s F n) s re #[mkText "dictionary changed size during iteration"] e (f z) := by
    obtain ⟨a, x, is, na, nx, old, now⟩ := new
    exact ⟨a, x, is, na, nx, old, Any.held_keeps hf _ now⟩
  refine ⟨after (pendErr.set (raised u)) (after (isExc (raised u) "StopIteration") (after takeErr u)), ?_, ?_⟩
  · rw [eq, view_try, run']
    simp only [End.next, LeanPython.VM.ended, view_bind]
    rw [show view (liftM (isExc (takeErr u).val "StopIteration") : M Bool) (takeErr u).state = .ok false (after (isExc (raised u) "StopIteration") (after takeErr u)) from says_of _ _ _ no]
    simp only [Bool.false_eq_true, ↓reduceIte, view_throw]
  · rw [show raised (after (pendErr.set (raised u)) _) = raised u from G.taken _ _]
    exact keeps (f := fun z => after takeErr (after (pendErr.set (raised u)) z)) (fun L => G.waits L _) (keeps (fun L => G.sub_keeps L _ _) new)
end

-- ------------------------------------------------------------
-- The keys, in their order
-- ------------------------------------------------------------

/-- What stands at a place is what the pairs from there on begin with. -/
theorem first_tail (d : Dict) (c : Near d) (i : Nat) (le : i ≤ d.vals.size) :
    d.first i = none ∧ tail d i = [] ∨ ∃ j e, d.first i = some (j, e) ∧ tail d i = (e.k, e.v) :: tail d (j + 1) ∧ j + 1 ≤ d.vals.size := by
  obtain ⟨a, b, dead, live⟩ := skip_spec d c.hints i le
  have same_ : tail d i = tail d (d.skip i) := by
    have := tail_skip d c.size (d.skip i - i) i (by omega) fun j x y => dead j x (by omega)
    rwa [show i + (d.skip i - i) = d.skip i by omega] at this
  by_cases h : d.skip i < d.vals.size
  · refine .inr ⟨d.skip i, d.at! (d.skip i), by simp [Dict.first, Dict.size, h], ?_, h⟩
    have is := live h
    rw [same_, tail_live d _ c.size h is]
    unfold Dict.at!
    generalize d.vals[d.skip i]! = v at *
    cases v <;> first | exact absurd rfl is | rfl
  · exact .inl ⟨by simp [Dict.first, Dict.size, h], by rw [same_, tail_end d _ (by omega)]⟩

private theorem names_set (l : Pairs) (i : Nat) (a x v : Value) (at_ : l[i]? = some (a, x)) (old : x ≠ .unbound) (new : v ≠ .unbound) :
    ((l.set i (a, v)).filter there).map (·.1) = (l.filter there).map (·.1) := by
  induction l generalizing i with
  | nil => rfl
  | cons p l ih => cases i with
    | zero =>
      obtain rfl : p = (a, x) := by simpa using at_
      simp [(there_iff a x).2 old, (there_iff a v).2 new]
    | succ i =>
      have := ih i (by simpa using at_)
      simp only [List.set_cons_succ, List.filter_cons]
      split <;> simp [this]
/-- **A value written for a key that is there changes neither the keys that are still to come, nor their order**, from any place on. -/
theorem names_kept (d : Dict) (c : Near d) (i j : Nat) (v : Value) (h : i < d.vals.size) (old : d.vals[i]! ≠ .unbound) (new : v ≠ .unbound) :
    (tail { d with vals := d.vals.set! i v } j).map (·.1) = (tail d j).map (·.1) := by
  have hk : i < d.ks.size := by have := c.size; omega
  have as_ : d.ks.toList.zip (d.vals.set! i v).toList = (d.ks.toList.zip d.vals.toList).set i (d.ks[i], v) := by
    rw [← zip_set]
    congr 1
    · exact (List.set_getElem_self (as := d.ks.toList) (i := i) (by simpa using hk)).symm
    · simp
  have at_ : (d.ks.toList.zip d.vals.toList)[i]? = some (d.ks[i], d.vals[i]) := by simp [List.getElem?_zip_eq_some, hk, h]
  rw [getElem!_pos d.vals i h] at old
  unfold tail
  show (((d.ks.toList.zip (d.vals.set! i v).toList).drop j).filter there).map _ = _
  rw [as_, List.drop_set]
  split
  · rfl
  · next le => exact names_set _ _ _ _ _ (by rw [List.getElem?_drop, show j + (i - j) = i by omega]; exact at_) old new

/-- The iterator stands at `q` in the dict `d`, which has as many keys as at the start; `l`: the keys that it has still to give, in their order. -/
structure Stand (d : Dict) (q : Place) (l : List Value) : Prop where
  near : Near d
  inside : q.i ≤ d.vals.size
  same_ : d.live = q.live
  left : q.left = l.length
  keys_ : (tail d q.i).map (·.1) = l
theorem stand_start {d : Dict} (c : Near d) : Stand d ⟨0, d.live, d.live⟩ (keys (pairs d)) :=
  ⟨c, Nat.zero_le _, rfl, by rw [c.live]; simp [keys], rfl⟩
/-- A body that writes a value for a key that is there leaves the iterator where it stands. -/
theorem Stand.written {d : Dict} {q : Place} {l : List Value} (h : Stand d q l) (c : Cols d) {k v : Value} {i : Nat} (at_ : place d k = some i) (is : v ≠ .unbound) :
    Stand { d with vals := d.vals.set! i v } q l := by
  obtain ⟨lt, live, -⟩ := place_there d k i at_
  exact ⟨(set_pairs d c k v i at_ is).2.toNear, by simpa using h.inside, h.same_, h.left, by rw [names_kept d h.near i q.i v lt live is]; exact h.keys_⟩

/-- **The rule of `for k in d`.** `ks`: the keys of the dict when the loop starts. `P k`: what is told before the turn `k`, of the dict, of the place of the iterator and of the rest, the variables for one. The body may change the
values of the dict; if it changes **how many** keys there are, the next turn ends the loop by the exception of `resized`, also where no key was left. `Q`: as in `range_rule_any`. -/
theorem dict_rule_any {fr : Frame} {p i : Nat} {body : Block} {r c : U} {name : String} (Q : End Flow → Prop) {ks : List Value} (real : ∀ k ∈ ks, k ≠ .unbound) {P : Nat → Dict → Option Place → World → Prop}
    {J : Nat → World → Prop} (walk : ∀ k, Walk r c 0 (P k)) (still : ∀ k d q, Still fr (P k d q))
    (resized : ∀ k d q w, d.live ≠ q.live → P k d (some q) w → ∃ t, view (nextV (.iter name c)) w = .err t ∧ Q (.err t))
    (bind : ∀ k (h : k < ks.length) d q, Stand d q (ks.drop (k + 1)) → Does (P k d (some q)) (setLoc fr i ks[k]) () (J k))
    (turn : ∀ k, k < ks.length → ∀ s, J k s →
      (∃ f t, view (execFrom fr body 0) s = .ok f t ∧ (f = .next ∨ f = .cont) ∧ ∃ d q, P (k + 1) d (some q) t ∧ (Stand d q (ks.drop (k + 1)) ∨ d.live ≠ q.live)) ∨
      (∃ r, view (execFrom fr body 0) s = r ∧ Stops r ∧ Q r))
    (d : Dict) (q : Place) (start : Stand d q ks) (w : World) (pw : P 0 d (some q) w) :
    (∃ u, view (forLoop fr p (.loc i) body (.iter name c)) w = .ok .next u ∧ ∃ d, P ks.length d none u) ∨ Q (view (forLoop fr p (.loc i) body (.iter name c)) w) := by
  let I (k : Nat) (w : World) : Prop := ∃ d q, P k d (some q) w ∧ (Stand d q (ks.drop k) ∨ d.live ≠ q.live)
  let N (k : Nat) (v : Value) (w : World) : Prop := ∃ h : k < ks.length, v = ks[k] ∧ ∃ d q, P k d (some q) w ∧ Stand d q (ks.drop (k + 1))
  have steady (k) : Still fr (I k) :=
    { quiet := fun w ⟨d, q, h, _⟩ => (still k d _).quiet w h, untraced := fun w ⟨d, q, h, _⟩ => (still k d _).untraced w h, plain := fun w ⟨d, q, h, _⟩ => (still k d _).plain w h,
      quiet_keeps := fun w ⟨d, q, h, o⟩ => ⟨d, q, (still k d _).quiet_keeps w h, o⟩, untraced_keeps := fun w ⟨d, q, h, o⟩ => ⟨d, q, (still k d _).untraced_keeps w h, o⟩,
      plain_keeps := fun w ⟨d, q, h, o⟩ => ⟨d, q, (still k d _).plain_keeps w h, o⟩, pos_keeps := fun p w ⟨d, q, h, o⟩ => ⟨d, q, (still k d _).pos_keeps p w h, o⟩ }
  refine iter_rule_any Q (n := ks.length) (I := I) (J := J) (N := N) (E := fun u => ∃ d, P ks.length d none u) steady (fun k v w ⟨_, _, d, q, h, _⟩ => (still k d _).quiet w h)
    (fun w ⟨d, h⟩ => (still _ d _).untraced w h) (fun w ⟨d, h⟩ => ⟨d, (still _ d _).untraced_keeps w h⟩) ?_ ?_ turn ks.length 0 (by omega) w ⟨d, q, pw, .inl (by simpa using start)⟩
  · intro k le w ⟨d, q, h, o⟩
    rcases o with o | o
    · rcases first_tail d o.near q.i o.inside with ⟨first, last⟩ | ⟨j, e, first, more, inside⟩
      · have none_ : ks.drop k = [] := by rw [← o.keys_, last]; rfl
        obtain rfl : k = ks.length := by have := congrArg List.length none_; simp at this; omega
        obtain ⟨t, run, pt⟩ := does_next_over (name := name) (walk _) o.same_ first w h
        exact .over t run ⟨d, pt⟩
      · have cons : e.k :: (tail d (j + 1)).map (·.1) = ks.drop k := by rw [← o.keys_, more]; rfl
        have lt : k < ks.length := by have := congrArg List.length cons; simp at this; omega
        rw [List.drop_eq_getElem_cons lt] at cons
        obtain ⟨key, rest⟩ := List.cons.inj cons
        have len := o.left; rw [List.drop_eq_getElem_cons lt, List.length_cons] at len
        have is : itemOf 0 e ≠ .unbound := by show e.k ≠ _; rw [key]; exact real _ (List.getElem_mem lt)
        obtain ⟨t, run, pt⟩ := does_next_dict (name := name) (walk k) o.same_ first (by omega) is w h
        exact .item _ t run is ⟨lt, lt, key, d, _, pt, ⟨o.near, inside, o.same_, by show q.left - 1 = _; omega, rest⟩⟩
    · obtain ⟨t, run, qt⟩ := resized k d q w o h
      exact .error t run qt
  · intro k lt v w ⟨_, is, d, q, h, o⟩
    subst is
    exact bind k lt d q o _ ((still k d _).quiet_keeps w h)

-- ------------------------------------------------------------
-- The statement
-- ------------------------------------------------------------

/-- **`for k in d: body else: orelse`**, for a dict: the iterator is made, then the loop is `forLoop`. It ends by itself: `else` runs. -/
theorem does_for_dict {fr : Frame} {A B C D : World → Prop} {p i : Nat} {it : E} {body orelse : Block} {r : U} {f : Flow} (plain_ : onlyStarred it = false) (iter : Does A (eval fr it) (.dict r) B)
    (loop : ∀ w, B w → ∃ v t u, view (getIter (.dict r)) (after (setPos p) w) = .ok v t ∧ view (forLoop fr p (.loc i) body v) t = .ok .next u ∧ C u) (last : Does C (execFrom fr orelse 0) f D) :
    Does A (execB fr (.for_ p (.loc i) it body orelse)) f D := by
  intro w aw; obtain ⟨t1, one, b1⟩ := iter w aw; obtain ⟨v, t2, u, made, two, cu⟩ := loop t1 b1; obtain ⟨z, three, dz⟩ := last u cu
  refine ⟨z, ?_, dz⟩
  rw [execB.eq_def]
  simp only [view_bind, one, End.next, view_lift (setPos p), plain_, Bool.false_eq_true, ↓reduceIte, made, two, three]
/-- It ends by an exception, of the body or of the iterator: this is the outcome, and `else` does not run. -/
theorem raises_for_dict {fr : Frame} {A B : World → Prop} {p i : Nat} {it : E} {body orelse : Block} {r : U} {E' : Value → World → Prop} (plain_ : onlyStarred it = false) (iter : Does A (eval fr it) (.dict r) B)
    (loop : ∀ w, B w → ∃ v t u, view (getIter (.dict r)) (after (setPos p) w) = .ok v t ∧ view (forLoop fr p (.loc i) body v) t = .err u ∧ E' (raised u) (after takeErr u)) :
    Raised A (execB fr (.for_ p (.loc i) it body orelse)) E' := by
  intro w aw; obtain ⟨t1, one, b1⟩ := iter w aw; obtain ⟨v, t2, u, made, two, eu⟩ := loop t1 b1
  refine ⟨u, ?_, eu⟩
  rw [execB.eq_def]
  simp only [view_bind, one, End.next, view_lift (setPos p), plain_, Bool.false_eq_true, ↓reduceIte, made, two]

-- ------------------------------------------------------------
-- The laws of the iterator do not contradict each other
-- ------------------------------------------------------------

/-- The fields of `Walk`, for any machine: `step` is `iterStep`, `get` and `set` the cell of the iterator, `read` that of the dict. -/
structure Any.Walk {W : Type} (attend : W → Bool × W) (step : W → Value × W) (get : W → Iter × W) (set : Iter → W → W) (read : W → Dict × W) (r : U) (kind : Nat) (P : Dict → Option Place → W → Prop) : Prop where
  small : kind < 3
  quiet : ∀ d q w, P d q w → (attend w).1 = false
  quiet_keeps : ∀ d q w, P d q w → P d q (attend w).2
  quick : ∀ d q w, P d (some q) w → (step w).1 = .unbound ∧ P d (some q) (step w).2 ∨
    ∃ j e, d.live = q.live ∧ 0 < q.left ∧ d.first q.i = some (j, e) ∧ (step w).1 = itemOf kind e ∧ P d (some ⟨j + 1, q.live, q.left - 1⟩) (step w).2
  stands : ∀ d q w, P d (some q) w → (get w).1 = .dict kind r q.i q.live q.left
  stands_keeps : ∀ d q w, P d (some q) w → P d (some q) (get w).2
  reads : ∀ d q w, P d q w → (read w).1 = d
  reads_keeps : ∀ d q w, P d q w → P d q (read w).2
  moves : ∀ d (q q' : Place) w, P d (some q) w → P d (some q') (set (.dict kind r q'.i q'.live q'.left) w)
  finish : ∀ d q w, P d (some q) w → P d none (set .done w)
theorem walk_iff (r c : U) (kind : Nat) (P : Dict → Option Place → World → Prop) : Walk r c kind P ↔ Any.Walk (fun w => ((attending w).val, after attending w)) (fun w => ((iterStep c w).val, after (iterStep c) w))
    (fun w => (((c.ref Iter).get w).val, after (c.ref Iter).get w)) (fun i => after ((c.ref Iter).set i)) (fun w => ((rdDict r w).val, after (rdDict r) w)) r kind P :=
  ⟨fun h => ⟨h.small, h.quiet, h.quiet_keeps, h.quick, h.stands, h.stands_keeps, h.reads, h.reads_keeps, h.moves, h.finish⟩,
   fun h => ⟨h.small, h.quiet, h.quiet_keeps, h.quick, h.stands, h.stands_keeps, h.reads, h.reads_keeps, h.moves, h.finish⟩⟩

/-- The step in C, on a memory that is one dict and one iterator. -/
def Model.step (kind : Nat) (r : U) (w : Dict × Iter) : Value × (Dict × Iter) := match w.2 with
  | .dict _ _ i live left => if w.1.live = live ∧ 0 < left then match w.1.first i with | some (j, e) => (itemOf kind e, (w.1, .dict kind r (j + 1) live (left - 1))) | none => (.unbound, w) else (.unbound, w)
  | _ => (.unbound, w)
/-- **They hold together**, for any dict and with each way of `quick` taken somewhere: in this small memory. Beside those of `Ground`, in one memory: `Model.walk_ground` (`KernelWalkModel.lean`). -/
theorem walk_model (r : U) (kind : Nat) (small : kind < 3) : Any.Walk (fun w => (false, w)) (Model.step kind r) (fun w => (w.2, w)) (fun i w => (w.1, i)) (fun w => (w.1, w)) r kind
    fun d q w => w.1 = d ∧ w.2 = match q with | some q => .dict kind r q.i q.live q.left | none => .done where
  small := small
  quiet := fun _ _ _ _ => rfl
  quiet_keeps := fun _ _ _ h => h
  quick := by
    rintro d q ⟨d', it⟩ ⟨rfl, is⟩
    simp only at is; subst is
    simp only [Model.step]
    split
    · next c =>
      rcases first : d'.first q.i with _ | ⟨j, e⟩
      · exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr ⟨j, e, c.1, c.2, rfl, rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
  stands := fun _ _ _ h => h.2
  stands_keeps := fun _ _ _ h => h
  reads := fun _ _ _ h => h.1
  reads_keeps := fun _ _ _ h => h
  moves := fun _ _ _ _ h => ⟨h.1, rfl⟩
  finish := fun _ _ _ h => ⟨h.1, rfl⟩
end LeanPython.VM.Kernel
