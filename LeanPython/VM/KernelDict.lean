/- Theorems on `dict`, for keys that are texts or integers: the pairs that a `Dict` stands for, what `push`, `setAt` and `eraseAt` make of them, and then `d[k]`, `d[k] = v`, `del d[k]`,
`k in d` and `len(d)` in the evaluator that runs. After `KernelResume.lean`; nothing of the program imports this file. `docs/kernel.md` says what they rest on. -/
import LeanPython.VM.KernelResume
set_option autoImplicit false

namespace LeanPython.VM.Kernel
open M

-- ------------------------------------------------------------
-- The columns of a `Dict` and the pairs that they stand for
-- ------------------------------------------------------------

open Lean Elab Term Meta in
/-- A definition that is `private` in `Value.lean`, by its name. -/
elab "privately " n:ident : term => do
  mkConstWithFreshMVarLevels (mkPrivateNameCore `LeanPython.VM.Value n.getId)

/-- Keys and values, in the order in which a program sees them. -/
abbrev Pairs := List (Value × Value)
/-- Not the place of an erased entry. -/
def there (p : Value × Value) : Bool := match p.2 with | .unbound => false | _ => true
theorem there_iff (k v : Value) : there (k, v) = true ↔ v ≠ .unbound := by unfold there; cases v <;> simp
theorem there_not (k : Value) : there (k, .unbound) = false := rfl
def zipped (ks vs : Array Value) : Pairs := (ks.toList.zip vs.toList).filter there
def pairs (d : Dict) : Pairs := zipped d.ks d.vals

theorem pushTight_eq (a : Array Value) (x : Value) : (privately LeanPython.VM.Dict.pushTight) a x = a.push x := by
  show (if _ then ((a.foldl (fun (b : Array Value) y => b.push y) (Array.mkEmpty _)).push x) else a.push x) = _
  split
  · have h (l : List Value) (b : Array Value) : l.foldl (fun (b : Array Value) y => b.push y) b = b ++ l.toArray := by
      induction l generalizing b with
      | nil => simp
      | cons x l ih => simp [ih]
    rw [← Array.foldl_toList, h]
    simp
  · rfl

theorem zipped_push (ks vs : Array Value) (k v : Value) (h : ks.size = vs.size) (there_ : v ≠ .unbound) : zipped (ks.push k) (vs.push v) = zipped ks vs ++ [(k, v)] := by
  unfold zipped
  rw [Array.toList_push, Array.toList_push, List.zip_append (by simpa using h), List.filter_append]
  simp [(there_iff k v).2 there_]

theorem folds (d : Dict) (f : Array Value → Entry → Array Value) (a : Array Value) (i : Nat) :
    d.foldEntries f a i = if d.skip i < d.size then d.foldEntries f (f a (d.at! (d.skip i))) (d.skip i + 1) else a := by
  rw [Dict.foldEntries.eq_def]; simp only [dite_eq_ite]

/-- The places that say where to go on (`dropFirst`) say it rightly: nothing stands between. -/
def Hinted (d : Dict) : Prop := ∀ i n : Nat, i < d.vals.size → d.vals[i]! = .unbound → d.ks[i]! = .int (.ofNat n) → n ≤ d.vals.size ∧ ∀ j, i ≤ j → j < n → d.vals[j]! = .unbound

theorem skip_spec (d : Dict) (hints : Hinted d) (i : Nat) (le : i ≤ d.vals.size) : i ≤ d.skip i ∧ d.skip i ≤ d.vals.size ∧ (∀ j, i ≤ j → j < d.skip i → d.vals[j]! = .unbound) ∧
    (d.skip i < d.vals.size → d.vals[d.skip i]! ≠ .unbound) := by
  fun_induction Dict.skip d i with
  | case1 i h e n is lt ih =>
    have e : d.vals[i]! = .unbound := by rw [getElem!_pos d.vals i h, e]
    obtain ⟨small, dead⟩ := hints i n h e is
    obtain ⟨a, b, c, f⟩ := ih small
    exact ⟨by omega, b, fun j x y => if z : j < n then dead j x z else c j (by omega) y, f⟩
  | case2 i h e n is lt ih | case3 i h e no ih =>
    have e : d.vals[i]! = .unbound := by rw [getElem!_pos d.vals i h, e]
    obtain ⟨a, b, c, f⟩ := ih (by omega)
    exact ⟨by omega, b, fun j x y => if z : j = i then z ▸ e else c j (by omega) y, f⟩
  | case4 i h no => exact ⟨Nat.le_refl _, le, fun j x y => by omega, fun _ => by rw [getElem!_pos d.vals i h]; exact no⟩
  | case5 i h => exact ⟨le, Nat.le_refl _, fun j x y => by omega, fun x => by omega⟩

/-- The pairs from the place `i` on. -/
def tail (d : Dict) (i : Nat) : Pairs := ((d.ks.toList.zip d.vals.toList).drop i).filter there
theorem tail_dead (d : Dict) (i : Nat) (cols : d.vals.size ≤ d.ks.size) (h : i < d.vals.size) (dead : d.vals[i]! = .unbound) : tail d i = tail d (i + 1) := by
  unfold tail
  rw [List.drop_eq_getElem_cons (by simp; omega), List.filter_cons]
  rw [getElem!_pos d.vals i h] at dead
  simp [dead, there_not]
theorem tail_live (d : Dict) (i : Nat) (cols : d.vals.size ≤ d.ks.size) (h : i < d.vals.size) (live : d.vals[i]! ≠ .unbound) : tail d i = (d.ks[i]!, d.vals[i]!) :: tail d (i + 1) := by
  unfold tail
  rw [List.drop_eq_getElem_cons (by simp; omega), List.filter_cons]
  rw [getElem!_pos d.vals i h] at live ⊢
  rw [getElem!_pos d.ks i (by omega)]
  simp [there_iff, live]
theorem tail_end (d : Dict) (i : Nat) (h : d.vals.size ≤ i) : tail d i = [] := by
  unfold tail; rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
theorem tail_skip (d : Dict) (cols : d.vals.size ≤ d.ks.size) (n i : Nat) (le : i + n ≤ d.vals.size) (dead : ∀ j, i ≤ j → j < i + n → d.vals[j]! = .unbound) : tail d i = tail d (i + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ih (by omega) fun j a b => dead j a (by omega), tail_dead d (i + n) cols (by omega) (dead _ (by omega) (by omega))]; rfl

theorem fold_keys (d : Dict) (cols : d.vals.size ≤ d.ks.size) (hints : Hinted d) (n i : Nat) (left : d.vals.size - i ≤ n) (le : i ≤ d.vals.size) (a : Array Value) :
    d.foldEntries (fun a e => a.push e.k) a i = a ++ ((tail d i).map (·.1)).toArray := by
  induction n generalizing i a with
  | zero =>
    obtain ⟨x, y, -, -⟩ := skip_spec d hints i le
    rw [folds, ite_eq_right (by unfold Dict.size; omega), tail_end d i (by omega)]; simp
  | succ n ih =>
    obtain ⟨x, y, dead, live⟩ := skip_spec d hints i le
    have to := tail_skip d cols (d.skip i - i) i (by omega) fun j p q => dead j p (by omega)
    rw [show i + (d.skip i - i) = d.skip i by omega] at to
    rw [folds]
    by_cases h : d.skip i < d.size
    · rw [ite_eq_left h, ih (d.skip i + 1) (by omega) (by unfold Dict.size at h; omega), to, tail_live d _ cols h (live h)]
      have key : (d.at! (d.skip i)).k = d.ks[d.skip i]! := by
        unfold Dict.at!; split
        · exact absurd (by assumption) (live h)
        · rfl
      simp [key]
    · rw [ite_eq_right h, to, tail_end d _ (by unfold Dict.size at h; omega)]; simp

/-- Of the columns: enough keys, `live` counts the pairs, and the places that say where to go on say it rightly. -/
structure Near (d : Dict) : Prop where
  size : d.vals.size ≤ d.ks.size
  live : d.live = (pairs d).length
  hints : Hinted d
/-- And there are not many more erased places than pairs. `push`, `setAt` and `eraseAt` keep all this (`push_pairs`, `set_pairs`, `erase_pairs`). -/
structure Cols (d : Dict) : Prop extends Near d where
  tight : d.vals.size ≤ 2 * d.live + 8

theorem vals_filter (p : Value → Bool) (is : ∀ v, p v = there (.none, v)) (ks vs : Array Value) (h : vs.size ≤ ks.size) : vs.filter p = ((zipped ks vs).map (·.2)).toArray := by
  apply Array.toList_inj.1
  rw [Array.toList_filter]
  unfold zipped
  have h' : vs.toList.length ≤ ks.toList.length := by simpa using h
  generalize ks.toList = a at h' ⊢
  generalize vs.toList = b at h' ⊢
  induction b generalizing a with
  | nil => simp
  | cons v b ih =>
    cases a with
    | nil => simp at h'
    | cons k a =>
      have rest := ih a (by simpa using h')
      have same : there (k, v) = there (.none, v) := rfl
      simp only [List.zip_cons_cons, List.filter_cons, is, same] at rest ⊢
      split <;> simp_all

theorem zipped_unzip (l : Pairs) (all : ∀ p ∈ l, there p = true) : zipped (l.map (·.1)).toArray (l.map (·.2)).toArray = l := by
  unfold zipped
  simp only [List.zip_map', List.map_id', Prod.eta]
  simpa using all
theorem pairs_there (d : Dict) : ∀ p ∈ pairs d, there p = true := fun _ h => (List.mem_filter.1 h).2

theorem pairs_length (d : Dict) : (pairs d).length ≤ d.vals.size := by
  unfold pairs zipped
  refine Nat.le_trans (List.length_filter_le ..) ?_
  simp; omega
/-- None erased: then all are there. -/
theorem pairs_full (d : Dict) (cols : d.vals.size ≤ d.ks.size) (full : (pairs d).length = d.vals.size) : ∀ i, i < d.vals.size → d.vals[i]! ≠ .unbound := by
  intro i h is
  unfold pairs zipped at full
  have len : (d.ks.toList.zip d.vals.toList).length = d.vals.size := by simp; omega
  have all := List.length_filter_eq_length_iff.1 (by rw [full, len])
  have at_ := all _ (List.getElem_mem (h := by rw [len]; exact h))
  rw [List.getElem_zip] at at_
  rw [getElem!_pos d.vals i h] at is
  simp [is, there_not] at at_

theorem rebuild_eq (d : Dict) : (privately LeanPython.VM.Dict.rebuild) d =
    if d.live == d.vals.size && !d.begun then { d with tab := (privately LeanPython.VM.Dict.tablePrim) d d.live.toUSize 0 } else
    ⟨if d.live == d.vals.size then d.vals else d.vals.filter fun | .unbound => false | _ => true, (privately LeanPython.VM.Dict.tablePrim) d d.live.toUSize 0, d.live, d.slots, d.fwd,
      d.guard, d.foldEntries (fun a e => a.push e.k) (Array.mkEmpty (d.live + d.live / 2 + 2))⟩ := rfl
/-- A dict made again has the same pairs in the same order, and no erased place. -/
theorem rebuild_pairs (d : Dict) (c : Near d) :
    pairs ((privately LeanPython.VM.Dict.rebuild) d) = pairs d ∧ ((privately LeanPython.VM.Dict.rebuild) d).live = d.live ∧
    ((privately LeanPython.VM.Dict.rebuild) d).vals.size = ((privately LeanPython.VM.Dict.rebuild) d).ks.size ∧ ((privately LeanPython.VM.Dict.rebuild) d).vals.size = d.live := by
  have cols := c.size
  rw [rebuild_eq]
  split
  · next h =>
    simp only [Dict.begun, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact ⟨rfl, rfl, by show d.vals.size = d.ks.size; omega, h.1.symm⟩
  · have ks : d.foldEntries (fun a e => a.push e.k) (Array.mkEmpty (d.live + d.live / 2 + 2)) = ((pairs d).map (·.1)).toArray := by
      rw [fold_keys d cols c.hints _ 0 (Nat.le_refl _) (Nat.zero_le _)]
      simp [tail, pairs, zipped]
    have vs : (if d.live == d.vals.size then d.vals else d.vals.filter fun | .unbound => false | _ => true) = ((pairs d).map (·.2)).toArray := by
      have f := vals_filter (fun | .unbound => false | _ => true) (fun _ => rfl) d.ks d.vals cols
      split
      · next full =>
        rw [pairs, ← f, eq_comm, Array.filter_eq_self]
        intro v m
        obtain ⟨i, h, is⟩ := Array.getElem_of_mem m
        have := pairs_full d cols (by rw [← c.live]; simpa using full) i h
        rw [getElem!_pos d.vals i h, is] at this
        exact (there_iff .none v).2 this
      · exact f
    rw [ks, vs]
    exact ⟨zipped_unzip _ (pairs_there d), rfl, by simp, by simp [c.live]⟩

/-- A dict made again holds nothing that it did not hold. -/
theorem rebuild_from (d : Dict) (c : Near d) :
    (∀ v ∈ ((privately LeanPython.VM.Dict.rebuild) d).vals, v ∈ d.vals) ∧ ∀ k ∈ ((privately LeanPython.VM.Dict.rebuild) d).ks, k ∈ d.ks := by
  rw [rebuild_eq]
  split
  · exact ⟨fun _ h => h, fun _ h => h⟩
  · refine ⟨fun v h => ?_, fun k h => ?_⟩
    · dsimp only at h
      split at h
      · exact h
      · exact (Array.mem_filter.1 h).1
    · dsimp only at h
      rw [fold_keys d c.size c.hints _ 0 (Nat.le_refl _) (Nat.zero_le _)] at h
      simp only [Array.mem_append, List.mem_toArray, List.mem_map] at h
      obtain h | ⟨p, h, rfl⟩ := h
      · simp at h
      · exact Array.mem_toList_iff.1 (List.of_mem_zip (List.mem_filter.1 (by simpa [tail] using h) |>.1)).1

theorem hinted_full {d : Dict} (h : ∀ i, i < d.vals.size → d.vals[i]! ≠ .unbound) : Hinted d := fun i _ x y _ => absurd y (h i x)

theorem push_eq (d : Dict) (h : UInt64) (k v : Value) : ∃ e tab fw, (e = d ∧ d.begun = false ∨ e = (privately LeanPython.VM.Dict.rebuild) d) ∧
    d.push h k v = ⟨e.vals.push v, tab, e.live + 1, e.slots, fw, e.guard, e.ks.push k⟩ := by
  refine ⟨if d.begun || (if (privately LeanPython.VM.Dict.width) d == 0 then d.vals.size ≥ 8 else (d.vals.size + 1) * 2 > ((privately LeanPython.VM.Dict.width) d).toNat) then
    (privately LeanPython.VM.Dict.rebuild) d else d, (d.push h k v).tab, (d.push h k v).fwd, ?_, ?_⟩
  rotate_left
  · rw [← pushTight_eq, ← pushTight_eq]; rfl
  · have either (b : Bool) : (if (d.begun || b) = true then (privately LeanPython.VM.Dict.rebuild) d else d) = d ∧ d.begun = false ∨
        (if (d.begun || b) = true then (privately LeanPython.VM.Dict.rebuild) d else d) = (privately LeanPython.VM.Dict.rebuild) d := by
      cases d.begun <;> cases b <;> simp
    exact either _

/-- **A new key goes last**, whatever was erased before. -/
theorem push_pairs (d : Dict) (c : Cols d) (h : UInt64) (k v : Value) (is : v ≠ .unbound) : pairs (d.push h k v) = pairs d ++ [(k, v)] ∧ Cols (d.push h k v) := by
  obtain ⟨e, tab, fw, from_, eq⟩ := push_eq d h k v
  have cols := c.size
  have all : pairs e = pairs d ∧ e.live = d.live ∧ e.vals.size = e.ks.size ∧ Hinted e ∧ e.vals.size ≤ 2 * e.live + 8 := by
    rcases from_ with ⟨rfl, whole⟩ | rfl
    · simp only [Dict.begun, decide_eq_false_iff_not] at whole
      exact ⟨rfl, rfl, by omega, c.hints, c.tight⟩
    · obtain ⟨a, b, f, g⟩ := rebuild_pairs d c.toNear
      exact ⟨a, b, f, hinted_full (pairs_full _ (by omega) (by rw [a, g, c.live])), by omega⟩
  obtain ⟨p, l, s, hints, tight⟩ := all
  rw [eq]
  have made : zipped (e.ks.push k) (e.vals.push v) = pairs d ++ [(k, v)] := by rw [zipped_push _ _ _ _ s.symm is, ← p]; rfl
  refine ⟨made, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [s]
  · show e.live + 1 = (zipped _ _).length
    rw [made, l, c.live]; simp
  · have old (a : Array Value) (x : Value) (i : Nat) (h : i < a.size) : (a.push x)[i]! = a[i]! := by
      rw [getElem!_pos _ i (by simp; omega), getElem!_pos a i h, Array.getElem_push_lt h]
    intro i n h1 h2 h3
    simp only [Array.size_push] at h1 h2 h3 ⊢
    by_cases last : i < e.vals.size
    · rw [old _ _ _ last] at h2
      rw [old _ _ _ (by omega)] at h3
      obtain ⟨a, b⟩ := hints i n last h2 h3
      exact ⟨by omega, fun j x y => by rw [old _ _ _ (by omega)]; exact b j x y⟩
    · rw [show i = e.vals.size by omega, getElem!_pos _ _ (by simp), Array.getElem_push_eq] at h2
      exact absurd h2 is
  · simp; omega

-- ------------------------------------------------------------
-- Pairs, by key
-- ------------------------------------------------------------

/-- The keys spoken of here: texts and integers. `hash` and `==` of these run no Python code. `True` is not one of them, though `True == 1`; nor is an instance of a class, whatever its
`__hash__` and `__eq__` are. -/
def plain : Value → Bool | .str _ | .wide _ | .int _ => true | _ => false
/-- The same key, by the function that the searches use. -/
def same (a b : Value) : Bool := keyEqFast a b == some true
theorem same_iff {a b : Value} (pa : plain a = true) (pb : plain b = true) : same a b = true ↔ a = b := by
  unfold plain at pa pb
  split at pa <;> split at pb <;> simp_all [same, keyEqFast]
  all_goals exact ⟨fun h => by subst h; rfl, fun h => by injection h with h; injection h⟩

def look (l : Pairs) (k : Value) : Option Value := match l with | [] => none | (a, v) :: l => if same a k then some v else look l k
/-- The value of a key that is there, in its place; a new key goes last. -/
def put (l : Pairs) (k v : Value) : Pairs := match l with | [] => [(k, v)] | (a, x) :: l => if same a k then (a, v) :: l else (a, x) :: put l k v
def drop (l : Pairs) (k : Value) : Pairs := match l with | [] => [] | (a, x) :: l => if same a k then l else (a, x) :: drop l k
def keys (l : Pairs) : List Value := l.map (·.1)

/-- Texts and integers, all different. -/
structure Keyed (l : Pairs) : Prop where
  all : ∀ k ∈ keys l, plain k = true
  once : (keys l).Nodup

theorem look_none {l : Pairs} {k : Value} (p : Keyed l) (pk : plain k = true) : look l k = none ↔ k ∉ keys l := by
  obtain ⟨all, -⟩ := p
  induction l with
  | nil => simp [look, keys]
  | cons x l ih =>
    have h := same_iff (all x.1 (by simp [keys])) pk
    have ih := ih fun k m => all k (by simp_all [keys])
    unfold look
    rw [show keys (x :: l) = x.1 :: keys l from rfl, List.mem_cons, not_or]
    split
    · next e => exact ⟨nofun, fun n => absurd (h.1 e).symm n.1⟩
    · next e => rw [ih]; exact ⟨fun n => ⟨fun q => e (h.2 q.symm), n⟩, fun n => n.2⟩
theorem look_put {l : Pairs} {k j v : Value} (p : ∀ k ∈ keys l, plain k = true) (pk : plain k = true) (pj : plain j = true) :
    look (put l k v) j = if same k j then some v else look l j := by
  induction l with
  | nil => simp [look, put]
  | cons x l ih =>
    have px := p x.1 (by simp [keys])
    have ih := ih fun k m => p k (by simp_all [keys])
    have a := same_iff px pk; have b := same_iff px pj; have c := same_iff pk pj
    by_cases h1 : same x.1 k = true <;> by_cases h2 : same x.1 j = true <;> by_cases h3 : same k j = true <;> simp_all [look, put]
/-- Order: of a key that is there nothing moves. -/
theorem keys_put {l : Pairs} {k v : Value} : keys (put l k v) = if (look l k).isSome then keys l else keys l ++ [k] := by
  induction l with
  | nil => simp [look, put, keys]
  | cons x l ih => unfold put look; split <;> simp_all [keys]; split <;> simp_all
theorem put_new {l : Pairs} {k v : Value} (new : look l k = none) : put l k v = l ++ [(k, v)] := by
  induction l with
  | nil => rfl
  | cons x l ih => unfold look at new; unfold put; split <;> simp_all
theorem keyed_put {l : Pairs} {k v : Value} (p : Keyed l) (pk : plain k = true) : Keyed (put l k v) := by
  have h := look_none p pk
  refine ⟨?_, ?_⟩ <;> rw [keys_put] <;> cases e : look l k <;> simp_all
  · intro j m; rcases m with m | rfl
    · exact p.all j m
    · exact pk
  · exact p.all
  · exact List.nodup_append.2 ⟨p.once, by simp, by simp; rintro a m rfl; exact h m⟩
  · exact p.once
theorem drop_sub (l : Pairs) (k : Value) : (drop l k).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons x l ih => unfold drop; split; exact .cons _ (.refl _); exact .cons_cons _ ih
theorem keyed_drop {l : Pairs} (k : Value) (p : Keyed l) : Keyed (drop l k) :=
  ⟨fun j m => p.all j ((drop_sub l k).map (·.1) |>.subset m), (show (keys (drop l k)).Sublist (keys l) from (drop_sub l k).map _).nodup p.once⟩
theorem look_drop {l : Pairs} {k j : Value} (p : Keyed l) (pk : plain k = true) (pj : plain j = true) : look (drop l k) j = if same k j then none else look l j := by
  induction l with
  | nil => simp [look, drop]
  | cons x l ih =>
    have px := p.all x.1 (by simp [keys])
    have once := p.once
    have rest : Keyed l := ⟨fun k m => p.all k (by simp_all [keys]), by simp_all [keys]⟩
    have ih := ih rest
    have n := look_none rest pk
    have a := same_iff px pk; have b := same_iff px pj; have c := same_iff pk pj
    by_cases h1 : same x.1 k = true <;> by_cases h2 : same x.1 j = true <;> by_cases h3 : same k j = true <;> simp_all [look, drop, keys]
/-- **A key taken out and written again goes last**; the others keep their order. -/
theorem put_drop {l : Pairs} {k v : Value} (p : Keyed l) (pk : plain k = true) : put (drop l k) k v = drop l k ++ [(k, v)] :=
  put_new (by rw [look_drop p pk pk, (same_iff pk pk).2 rfl]; rfl)
theorem drop_length {l : Pairs} {k : Value} (there : (look l k).isSome) : (drop l k).length + 1 = l.length := by
  induction l with
  | nil => simp [look] at there
  | cons x l ih => unfold look at there; unfold drop; split <;> simp_all
/-- The other keys, in their order. -/
theorem keys_drop {l : Pairs} {k : Value} (p : Keyed l) (pk : plain k = true) : keys (drop l k) = (keys l).filter fun a => !same a k := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have px := p.all x.1 (by simp [keys])
    have once := p.once
    have rest : Keyed l := ⟨fun k m => p.all k (by simp_all [keys]), by simp_all [keys]⟩
    have a := same_iff px pk
    unfold drop
    by_cases h : same x.1 k = true
    · have : x.1 = k := a.1 h
      simp only [h, ↓reduceIte, keys, List.map_cons, List.filter_cons, Bool.not_true, Bool.false_eq_true]
      rw [eq_comm, List.filter_eq_self]
      intro b m
      have pb := rest.all b m
      have := same_iff pb pk
      have : b ≠ k := by rintro rfl; simp_all [keys]
      simp_all
    · simp_all [keys]

-- ------------------------------------------------------------
-- The place of a key, and writes at a place
-- ------------------------------------------------------------

/-- The place of the key `k`: the first one that has it and was not erased. -/
def place (d : Dict) (k : Value) : Option Nat := (d.ks.toList.zip d.vals.toList).findIdx? fun p => there p && same p.1 k

theorem place_none (z : Pairs) (k : Value) : z.findIdx? (fun p => there p && same p.1 k) = none ↔ look (z.filter there) k = none := by
  induction z with
  | nil => simp [look]
  | cons x z ih =>
    rw [List.findIdx?_cons, List.filter_cons]
    by_cases a : there x = true <;> by_cases b : same x.1 k = true <;> simp_all [look]
theorem place_some (z : Pairs) (k : Value) (i : Nat) (at_ : z.findIdx? (fun p => there p && same p.1 k) = some i) : ∃ h : i < z.length,
    look (z.filter there) k = some z[i].2 ∧ there z[i] = true ∧ (∀ v, v ≠ .unbound → (z.set i (z[i].1, v)).filter there = put (z.filter there) k v) ∧
    ∀ a, (z.set i (a, .unbound)).filter there = drop (z.filter there) k := by
  induction z generalizing i with
  | nil => simp at at_
  | cons x z ih =>
    rw [List.findIdx?_cons] at at_
    by_cases a : there x = true <;> by_cases b : same x.1 k = true
    · simp [a, b] at at_; subst at_
      refine ⟨by simp, by simp [a, look, b], a, fun v is => ?_, fun q => ?_⟩
      · simp [a, put, b, (there_iff x.1 v).2 is]
      · simp [a, drop, b, there_not]
    all_goals
      simp [a, b] at at_
      obtain ⟨j, f, rfl⟩ := at_
      obtain ⟨h, l, t, p, q⟩ := ih j f
      refine ⟨by simp; omega, by simpa [List.filter_cons, a, look, b] using l, by simpa using t, fun v is => ?_, fun w => ?_⟩
      · simpa [List.filter_cons, a, put, b] using p v is
      · simpa [List.filter_cons, a, drop, b] using q w

theorem set_get (a : Array Value) (i j : Nat) (x : Value) (h : i < a.size) : (a.set! i x)[j]! = if i = j then x else a[j]! := by
  by_cases e : i = j
  · subst e; simp [h]
  · simp [getElem!_def, e]
theorem zip_set (a b : List Value) (i : Nat) (x y : Value) : (a.set i x).zip (b.set i y) = (a.zip b).set i (x, y) := by
  induction a generalizing b i with
  | nil => simp
  | cons p a ih => cases b with
    | nil => simp
    | cons q b => cases i with
      | zero => simp
      | succ i => simp [ih]
theorem place_absent (d : Dict) (k : Value) : place d k = none ↔ look (pairs d) k = none := place_none _ k
/-- What stands at the place of a key, and what a write there makes of the pairs. -/
theorem place_there (d : Dict) (k : Value) (i : Nat) (at_ : place d k = some i) : i < d.vals.size ∧ d.vals[i]! ≠ .unbound ∧ look (pairs d) k = some d.vals[i]! ∧
    (∀ v, v ≠ .unbound → zipped d.ks (d.vals.set! i v) = put (pairs d) k v) ∧
    zipped d.ks (d.vals.set! i .unbound) = drop (pairs d) k ∧ ∀ a, zipped (d.ks.set! i a) (d.vals.set! i .unbound) = drop (pairs d) k := by
  obtain ⟨h, l, t, p, q⟩ := place_some _ k i at_
  have h2 : i < d.ks.size ∧ i < d.vals.size := by simpa [Nat.lt_min] using h
  have set (a v : Value) : zipped (d.ks.set! i a) (d.vals.set! i v) = ((d.ks.toList.zip d.vals.toList).set i (a, v)).filter there := by
    unfold zipped
    rw [Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, Array.toList_setIfInBounds, zip_set]
  have own : d.ks.set! i d.ks[i]! = d.ks := by
    apply Array.ext (by simp)
    intro j _ h
    rw [← getElem!_pos _ j, ← getElem!_pos d.ks j h, set_get _ _ _ _ h2.1]
    split
    · next e => rw [e]
    · rfl
  rw [List.getElem_zip] at l t p
  simp only [Array.getElem_toList] at l t p
  have v : d.vals[i]! = d.vals[i] := getElem!_pos d.vals i h2.2
  refine ⟨h2.2, by rw [v]; exact (there_iff _ _).1 t, by rw [v]; exact l, fun w is => ?_, ?_, fun a => (set a _).trans (q a)⟩
  · have := set d.ks[i]! w
    rw [own, getElem!_pos d.ks i h2.1] at this
    exact this.trans (p w is)
  · have := set d.ks[i]! .unbound
    rw [own] at this
    exact this.trans (q _)

theorem erase_eq (d : Dict) (i : Nat) : ∃ ks, (ks = d.ks ∧ (∀ n, d.ks[i]! ≠ .int n) ∨ ks = d.ks.set! i .unbound) ∧ d.eraseAt i =
    (let e : Dict := ⟨d.vals.set! i .unbound, d.tab, d.live - 1, d.slots, d.fwd, d.guard, ks⟩; if e.vals.size > 2 * e.live + 8 then (privately LeanPython.VM.Dict.rebuild) e else e) := by
  refine ⟨if d.ks.size ≤ 30 && (match d.ks[i]! with | .str s => s.utf8ByteSize ≤ 100 | _ => false) then d.ks else d.ks.set! i .unbound, ?_, rfl⟩  -- one form: as in `eraseAt`
  have which (b : Bool) (h : b = true → ∀ n, d.ks[i]! ≠ .int n) : (if b = true then d.ks else d.ks.set! i .unbound) = d.ks ∧ (∀ n, d.ks[i]! ≠ .int n) ∨
      (if b = true then d.ks else d.ks.set! i .unbound) = d.ks.set! i .unbound := by
    cases b
    · exact .inr rfl
    · exact .inl ⟨rfl, h rfl⟩
  exact which _ fun h n is => by rw [is] at h; simp at h

/-- The columns with a hole, before a dict that has many is made again. -/
theorem erase_near (d : Dict) (c : Cols d) (k : Value) (i : Nat) (at_ : place d k = some i) : ∃ e : Dict, Near e ∧ pairs e = drop (pairs d) k ∧ e.vals = d.vals.set! i .unbound ∧
    (e.ks = d.ks ∨ e.ks = d.ks.set! i .unbound) ∧ d.eraseAt i = if e.vals.size > 2 * e.live + 8 then (privately LeanPython.VM.Dict.rebuild) e else e := by
  obtain ⟨h, live, is, -, gone, gone'⟩ := place_there d k i at_
  obtain ⟨ks, which, eq⟩ := erase_eq d i
  have size : ks.size = d.ks.size := by rcases which with ⟨rfl, -⟩ | rfl <;> simp
  have cols := c.size
  have made : zipped ks (d.vals.set! i .unbound) = drop (pairs d) k := by rcases which with ⟨rfl, -⟩ | rfl; exact gone; exact gone' _
  have less := drop_length (l := pairs d) (k := k) (by rw [is]; rfl)
  have count := c.live
  rw [eq]
  generalize e_is : (⟨d.vals.set! i .unbound, d.tab, d.live - 1, d.slots, d.fwd, d.guard, ks⟩ : Dict) = e
  have ev : e.vals = d.vals.set! i .unbound := by rw [← e_is]
  have ek : e.ks = ks := by rw [← e_is]
  have el : e.live = d.live - 1 := by rw [← e_is]
  have pe : pairs e = drop (pairs d) k := by rw [← e_is]; exact made
  have hints : Hinted e := by
    intro a n h1 h2 h3
    rw [ev] at h1 h2 ⊢
    rw [ek] at h3
    have sz : (d.vals.set! i .unbound).size = d.vals.size := by simp
    rw [sz] at h1 ⊢
    have set (j : Nat) : (d.vals.set! i .unbound)[j]! = if i = j then .unbound else d.vals[j]! := set_get _ _ _ _ h
    by_cases q : a = i
    · subst q
      rcases which with ⟨rfl, no⟩ | rfl
      · exact absurd h3 (no _)
      · rw [set_get _ _ _ _ (by omega), ite_eq_left rfl] at h3; cases h3
    · rw [set, ite_eq_right (Ne.symm q)] at h2
      have h3 : d.ks[a]! = .int (.ofNat n) := by
        rcases which with ⟨rfl, -⟩ | rfl
        · exact h3
        · rwa [set_get _ _ _ _ (by omega), ite_eq_right (Ne.symm q)] at h3
      obtain ⟨x, y⟩ := c.hints a n h1 h2 h3
      exact ⟨x, fun j p r => by rw [set]; split; rfl; exact y j p r⟩
  have near : Near e := ⟨by rw [ev, ek, size]; simpa using cols, by rw [el, pe]; omega, hints⟩
  exact ⟨e, near, pe, ev, by rw [ek]; exact which.imp (·.1) id, rfl⟩
/-- **A key is erased**: the others keep their values and their order. -/
theorem erase_pairs (d : Dict) (c : Cols d) (k : Value) (i : Nat) (at_ : place d k = some i) : pairs (d.eraseAt i) = drop (pairs d) k ∧ Cols (d.eraseAt i) := by
  obtain ⟨e, near, pe, -, -, eq⟩ := erase_near d c k i at_
  rw [eq]
  split
  · obtain ⟨p, l, s, t⟩ := rebuild_pairs e near
    exact ⟨p.trans pe, ⟨Nat.le_of_eq s, by rw [l, p, near.live], hinted_full (pairs_full _ (Nat.le_of_eq s) (by rw [p, t, near.live]))⟩, by omega⟩
  · exact ⟨pe, near, by omega⟩

/-- **What a dict holds after a key more, and after a key less, it held before**, or it is this key and its value: also in the places that no pair has. -/
theorem push_from (d : Dict) (c : Cols d) (h : UInt64) (k v : Value) : (∀ x ∈ (d.push h k v).vals, x = v ∨ x ∈ d.vals) ∧ ∀ x ∈ (d.push h k v).ks, x = k ∨ x ∈ d.ks := by
  obtain ⟨e, tab, fw, from_, eq⟩ := push_eq d h k v
  have all : (∀ x ∈ e.vals, x ∈ d.vals) ∧ ∀ x ∈ e.ks, x ∈ d.ks := by
    rcases from_ with ⟨rfl, -⟩ | rfl
    · exact ⟨fun _ h => h, fun _ h => h⟩
    · exact rebuild_from d c.toNear
  rw [eq]
  exact ⟨fun x m => (Array.mem_push.1 m).symm.imp_right (all.1 x), fun x m => (Array.mem_push.1 m).symm.imp_right (all.2 x)⟩
theorem erase_from (d : Dict) (c : Cols d) (k : Value) (i : Nat) (at_ : place d k = some i) : (∀ x ∈ (d.eraseAt i).vals, x = .unbound ∨ x ∈ d.vals) ∧ ∀ x ∈ (d.eraseAt i).ks, x = .unbound ∨ x ∈ d.ks := by
  obtain ⟨e, near, -, ev, ek, eq⟩ := erase_near d c k i at_
  have wrote (a : Array Value) : ∀ x ∈ a.set! i .unbound, x = .unbound ∨ x ∈ a := fun x m => by
    rw [Array.set!_eq_setIfInBounds] at m; exact (Array.mem_or_eq_of_mem_setIfInBounds m).symm
  have all : (∀ x ∈ e.vals, x = .unbound ∨ x ∈ d.vals) ∧ ∀ x ∈ e.ks, x = .unbound ∨ x ∈ d.ks := by
    refine ⟨ev ▸ wrote _, ?_⟩
    rcases ek with q | q <;> rw [q]
    · exact fun x m => .inr m
    · exact wrote _
  rw [eq]
  split
  · obtain ⟨p, q⟩ := rebuild_from e near
    exact ⟨fun x m => all.1 x (p x m), fun x m => all.2 x (q x m)⟩
  · exact all

/-- **A value is written in the place of a key that is there**: the key stays the one that was there, and stays where it was. -/
theorem set_pairs (d : Dict) (c : Cols d) (k v : Value) (i : Nat) (at_ : place d k = some i) (is : v ≠ .unbound) :
    pairs { d with vals := d.vals.set! i v } = put (pairs d) k v ∧ Cols { d with vals := d.vals.set! i v } := by
  obtain ⟨h, live, there_, set, -, -⟩ := place_there d k i at_
  have made : pairs { d with vals := d.vals.set! i v } = put (pairs d) k v := set v is
  have sz : (d.vals.set! i v).size = d.vals.size := by simp
  refine ⟨made, ⟨sz ▸ c.size, ?_, ?_⟩, sz ▸ c.tight⟩
  · rw [made]; show d.live = _
    have := congrArg List.length (keys_put (l := pairs d) (k := k) (v := v))
    rw [there_] at this
    rw [c.live]; simpa [keys] using this.symm
  · intro a n h1 h2 h3
    simp only at h1 h2 h3 ⊢
    rw [sz] at h1 ⊢
    rw [set_get _ _ _ _ h] at h2
    split at h2
    · exact absurd h2 is
    · next q =>
      obtain ⟨x, y⟩ := c.hints a n h1 h2 h3
      refine ⟨x, fun j p r => ?_⟩
      have dead := y j p r
      rw [set_get _ _ _ _ h]
      split
      · next e => subst e; exact absurd dead live
      · exact dead

/-- An empty dict is a beginning. -/
theorem cols_empty : Cols .empty ∧ pairs .empty = [] := ⟨⟨⟨Nat.le_refl _, rfl, fun i _ h => absurd h (Nat.not_lt_zero i)⟩, by decide⟩, rfl⟩

-- ------------------------------------------------------------
-- The first lines of the functions, then what is asked of the table and of the memory
-- ------------------------------------------------------------

/-- The hash of a key, as the interpreter has it. -/
def hashOf : Value → UInt64 | .str s | .wide s => hashStr s | .int n => hashInt n | _ => 0

theorem hashV_eq (k : Value) (p : plain k = true) : hashV k = pure (hashOf k) := by
  rw [hashV.eq_def]; unfold plain at p; split at p <;> first | rfl | cases p
theorem find_eq (r : U) (h : UInt64) (k : Value) (eq : Value → Value → M Bool) : Dict.findIn r h k eq = (do
    let d ← rdDict r
    let i := d.findFast h k
    if i < Dict.unsure then return some i.toNat else if i == Dict.nowhere then return none else Dict.findIn.go r h k eq d ((privately LeanPython.VM.Dict.seek) d h Dict.nowhere)) := rfl
theorem getitem_eq (r : U) (k : Value) : getitem (.dict r) k = (do match ← dictGetR r k with | some v => return v | none => keyError k) := by rw [getitem.eq_def]; rfl
theorem contains_eq (r : U) (k : Value) : contains (.dict r) k = (do return (← dictGetR r k).isSome) := by rw [contains.eq_def]

/-- `T d`: the bytes of `d.tab`, which only C reads and writes, are the right table of the keys of `d`. Then the search finds the first entry with the key, or none, or answers `unsure`
(for a text, when an integer has the same hash); a write or a new entry makes a dict of which this is true again. `Fit`: the keys and values that this run may put there. `set` says too
that `setAt`, which may write in place, gives what its other branch gives. -/
structure Tables (T : Dict → Prop) (Fit : Value → Prop) : Prop where
  small : ∀ d, T d → d.vals.size < 0x40000000
  find : ∀ d k, T d → Keyed (pairs d) → plain k = true →
    d.findFast (hashOf k) k = Dict.unsure ∨ d.findFast (hashOf k) k = match place d k with | some i => i.toUSize | none => Dict.nowhere
  push : ∀ d k v, T d → Keyed (pairs d) → plain k = true → place d k = none → v ≠ .unbound → Fit k → Fit v → d.vals.size < 0x10000 → T (d.push (hashOf k) k v)
  set : ∀ d k v i, T d → place d k = some i → v ≠ .unbound → Fit v → d.setAt i v = { d with vals := d.vals.set! i v } ∧ T { d with vals := d.vals.set! i v }
  erase : ∀ d k i, T d → place d k = some i → T (d.eraseAt i)

/-- `D d`: the worlds where the cell `r` holds the dict `d`, whose table is right. `odd`: where the first look is `unsure`, the loop of `findIn` compares each key with the same hash, and
finds the same place. `Easy`: the values whose end runs no code of Python. -/
structure Dicts (r : U) (T : Dict → Prop) (Fit Easy : Value → Prop) (D : Dict → World → Prop) : Prop where
  tables : Tables T Fit
  right : ∀ d w, D d w → T d
  reads : ∀ d w, D d w → (rdDict r w).val = d
  reads_keeps : ∀ d, Keeps (D d) (rdDict r)
  write : ∀ d f w, D d w → T (f d) → D (f d) (after (modDict r f) w)
  odd : ∀ d k, Keyed (pairs d) → plain k = true → d.findFast (hashOf k) k = Dict.unsure → Does (D d) (Dict.findIn r (hashOf k) k eqv) (place d k) (D d)
  room : ∀ d, d.vals.size < 0x10000 → Does (D d) (dictRoom r) () (D d)
  has : ∀ d i v w, D d w → i < d.vals.size → (hasAt r i v w).val = true → d.vals[i]! = v
  has_keeps : ∀ d i v, Keeps (D d) (hasAt r i v)
  order_keeps : ∀ d, Keeps (D d) orderly
  let_go : ∀ d v, Easy v → Keeps (D d) (letEnd v)
  easy : Easy .unbound

/-- The cell holds a dict with these pairs, whose keys are texts and integers, all different. -/
def Kept {W : Type} (D : Dict → W → Prop) (l : Pairs) (w : W) : Prop := ∃ d, D d w ∧ Cols d ∧ Keyed (pairs d) ∧ pairs d = l

theorem index_small (i : Nat) (h : i < 0x40000000) : i.toUSize < Dict.unsure ∧ i.toUSize.toNat = i := by
  have n : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt_32 (by omega)
  refine ⟨?_, n⟩
  rw [USize.lt_iff_toNat_lt, n]
  show i < (USize.ofNat 0xFFFFFFFFFFFFFFFE).toNat
  rw [USize.toNat_ofNat']
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
theorem nowhere_is : ¬Dict.nowhere < Dict.unsure ∧ (Dict.nowhere == Dict.nowhere) = true ∧ ¬Dict.unsure < Dict.unsure ∧ (Dict.unsure == Dict.nowhere) = false := by
  have ne : Dict.unsure ≠ Dict.nowhere := by
    intro h
    have h := congrArg USize.toNat h
    change (USize.ofNat 0xFFFFFFFFFFFFFFFE).toNat = (USize.ofNat 0xFFFFFFFFFFFFFFFF).toNat at h
    rw [USize.toNat_ofNat', USize.toNat_ofNat'] at h
    rcases System.Platform.numBits_eq with n | n <;> rw [n] at h <;> omega
  refine ⟨?_, by simp, USize.lt_irrefl _, by simpa using ne⟩
  rw [USize.lt_iff_toNat_lt]
  show ¬(USize.ofNat 0xFFFFFFFFFFFFFFFF).toNat < (USize.ofNat 0xFFFFFFFFFFFFFFFE).toNat
  rw [USize.toNat_ofNat', USize.toNat_ofNat']
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

section
variable {r : U} {T : Dict → Prop} {Fit Easy : Value → Prop} {D : Dict → World → Prop} {d : Dict} {k : Value}

/-- The search in the cell gives the place of the key, and runs no `__eq__`. -/
theorem does_find (ds : Dicts r T Fit Easy D) (p : Keyed (pairs d)) (pk : plain k = true) : Does (D d) (Dict.findIn r (hashOf k) k eqv) (place d k) (D d) := by
  by_cases odd : d.findFast (hashOf k) k = Dict.unsure
  · exact ds.odd d k p pk odd
  intro w dw
  have td := ds.right d w dw
  have fast := (ds.tables.find d k td p pk).resolve_left odd
  refine ⟨_, ?_, ds.reads_keeps d w dw⟩
  rw [find_eq]
  simp only [view_bind, says_of (rdDict r) w d (ds.reads d w dw), End.next, fast]
  cases at_ : place d k with
  | none => simp only [nowhere_is, ↓reduceIte, view_pure]
  | some i =>
    obtain ⟨a, b⟩ := index_small i (Nat.lt_trans (place_there d k i at_).1 (ds.tables.small d td))
    simp only [a, b, ↓reduceIte, view_pure]

theorem does_get (ds : Dicts r T Fit Easy D) (p : Keyed (pairs d)) (pk : plain k = true) : Does (D d) (dictGetR r k) (look (pairs d) k) (D d) := by
  have val : ∀ w, D d w → ∀ i, i = d.findFast (hashOf k) k → ∃ t, view (if i < Dict.unsure then pure (some (d.valAt i)) else if i == Dict.nowhere then pure none else
      dictGetR.asked r k (hashOf k)) (after (rdDict r) w) = .ok (look (pairs d) k) t ∧ D d t := by
    intro w dw i is
    have td := ds.right d w dw
    have d1 := ds.reads_keeps d w dw
    have at_place (i : Nat) (at_ : place d k = some i) : look (pairs d) k = some (d.valAt i.toUSize) ∧ i.toUSize < Dict.unsure := by
      obtain ⟨h, live, l, -⟩ := place_there d k i at_
      obtain ⟨a, b⟩ := index_small i (Nat.lt_trans h (ds.tables.small d td))
      refine ⟨?_, a⟩
      rw [l]; unfold Dict.valAt; rw [getElem!_pos d.vals i h]; simp [b, h]
    by_cases odd : d.findFast (hashOf k) k = Dict.unsure
    · obtain ⟨t, run, dt⟩ := ds.odd d k p pk odd _ d1
      rw [is, odd]
      simp only [nowhere_is, ↓reduceIte, Bool.false_eq_true]
      unfold dictGetR.asked
      cases at_ : place d k with
      | none =>
        rw [at_] at run
        exact ⟨t, by simp only [view_bind, run, End.next, view_pure, (place_absent d k).1 at_], dt⟩
      | some i =>
        rw [at_] at run
        exact ⟨_, by simp only [view_bind, run, End.next, says_of (rdDict r) t d (ds.reads d t dt), view_pure, (at_place i at_).1], ds.reads_keeps d t dt⟩
    · refine ⟨_, ?_, d1⟩
      rw [is, (ds.tables.find d k td p pk).resolve_left odd]
      cases at_ : place d k with
      | none => simp only [nowhere_is, ↓reduceIte, view_pure, (place_absent d k).1 at_]
      | some i => simp only [(at_place i at_).2, ↓reduceIte, view_pure, (at_place i at_).1]
  intro w dw
  unfold dictGetR
  split
  · next s p' =>
    simp only [view_bind, says_of (rdDict r) w d (ds.reads d w dw), End.next]
    exact val w dw _ rfl
  · rw [hashV_eq k pk]
    simp only [view_bind, view_pure, says_of (rdDict r) w d (ds.reads d w dw), End.next]
    exact val w dw _ rfl

variable {l : Pairs} {v : Value}
theorem Kept.keyed {w : World} (h : Kept D l w) : Keyed l := by obtain ⟨d, -, -, p, rfl⟩ := h; exact p
theorem kept_look (ds : Dicts r T Fit Easy D) (pk : plain k = true) : Does (Kept D l) (dictGetR r k) (look l k) (Kept D l) := by
  rintro w ⟨d, dw, c, p, rfl⟩
  obtain ⟨t, run, dt⟩ := does_get ds p pk w dw
  exact ⟨t, run, d, dt, c, p, rfl⟩

/-- **`d[k]`**: the value that `k` has, and nothing changes. -/
theorem does_getitem (ds : Dicts r T Fit Easy D) (pk : plain k = true) (there_ : look l k = some v) : Does (Kept D l) (getitem (.dict r) k) v (Kept D l) := by
  rw [getitem_eq]
  refine does_bind (kept_look ds pk) ?_
  rw [there_]; exact does_pure v
/-- From `w`, `x` raises a `KeyError`, and then `P` is true. -/
def Misses {α : Type} (x : M α) (P : World → Prop) (w : World) : Prop := ∃ a c t, view x w = .err t ∧ raised t = .obj (excT "KeyError") a (.exc c) ∧ P (after takeErr t)
/-- `D'`: the worlds of `D` once the exception is made, which is one object more. -/
theorem misses {D' : Dict → World → Prop} (make : ∀ d, Leads (D d) (mkExc (excT "KeyError") #[k]) (D' d)) (wait : ∀ d e, Carries (D' d) e) (taken : Waits)
    {α : Type} (w : World) (dw : Kept D l w) : Misses (keyError k : M α) (Kept D' l) w := by
  obtain ⟨d, dw, rest⟩ := dw
  obtain ⟨a, x, is⟩ := mkExc_class (excT "KeyError") #[k] w
  refine ⟨a, x, _, ?_, ?_, d, wait d (mkExc (excT "KeyError") #[k] w).val _ (make d w dw), rest⟩
  · unfold keyError; simp only [view_bind, view_lift, End.next, view_throw]
  · exact (taken _ _).trans is

/-- **`KeyError`**: `d[k]` for a key that is not there; the dict is as before. -/
theorem raises_getitem {D' : Dict → World → Prop} (ds : Dicts r T Fit Easy D) (make : ∀ d, Leads (D d) (mkExc (excT "KeyError") #[k]) (D' d))
    (wait : ∀ d e, Carries (D' d) e) (taken : Waits) (pk : plain k = true) (new : k ∉ keys l) (w : World) (kw : Kept D l w) :
    Misses (getitem (.dict r) k) (Kept D' l) w := by
  obtain ⟨t, one, kt⟩ := kept_look ds pk w kw
  obtain ⟨a, c, u, run, rest⟩ := misses make wait taken (α := Value) t kt
  rw [(look_none kw.keyed pk).2 new] at one
  exact ⟨a, c, u, by rw [getitem_eq]; simp only [view_bind, one, End.next, run], rest⟩
/-- **`k in d`**. -/
theorem does_contains (ds : Dicts r T Fit Easy D) (pk : plain k = true) : Does (Kept D l) (contains (.dict r) k) (look l k).isSome (Kept D l) := by
  rw [contains_eq]
  exact does_bind (kept_look ds pk) (does_pure _)
/-- **`len(d)`**: the number of pairs, whatever was erased. -/
theorem does_dict_len (ds : Dicts r T Fit Easy D) (fn : Array Value → Kw → M Value) : Does (Kept D l) (lenOne fn (.dict r)) (.int l.length) (Kept D l) := by
  rintro w ⟨d, dw, c, p, rfl⟩
  refine ⟨_, ?_, d, ds.reads_keeps d w dw, c, p, rfl⟩
  simp only [lenOne, view_bind, says_of (rdDict r) w d (ds.reads d w dw), End.next, view_pure, c.live]

/-- **`d[k] = v`**: the key that is there keeps its place and gets the value; a new one goes last. -/
theorem does_setitem (ds : Dicts r T Fit Easy D) (pk : plain k = true) (is : v ≠ .unbound) (fk : Fit k) (fv : Fit v) (short : l.length < 0x7FFC)
    (easy : ∀ x, look l k = some x → Easy x) :
    Does (Kept D l) (setitem (.dict r) k v) () (Kept D (put l k v)) := by
  refine ends_each (o := .ok ()) ?_
  rintro w ⟨d, dw, c, p, rfl⟩
  have small : d.vals.size < 0x10000 := by have := c.tight; have := c.live; omega
  have go : Does (D d) (dictSetH r (hashOf k) k v) () (Kept D (put (pairs d) k v)) := by
    unfold dictSetH
    refine does_bind (does_find ds p pk) ?_
    cases at_ : place d k with
    | none =>
      simp only
      refine does_bind (ds.room d small) fun u du => ?_
      have td := ds.right d u du
      obtain ⟨a, b⟩ := push_pairs d c (hashOf k) k v is
      have a := a.trans (put_new ((place_absent d k).1 at_)).symm
      exact ⟨_, view_lift _ _, _, ds.write d _ u du (ds.tables.push d k v td p pk at_ is fk fv small), b, a ▸ keyed_put p pk, a⟩
    | some i =>
      simp only
      obtain ⟨h, live, there_, -⟩ := place_there d k i at_
      have small' := index_small i (by omega)
      have at' : ∀ d' : Dict, d' = d → d'.valAt i.toUSize = d.vals[i]! := by
        rintro _ rfl; unfold Dict.valAt; rw [getElem!_pos _ i h]; simp [small'.2, h]
      obtain ⟨a, b⟩ := set_pairs d c k v i at_ is
      intro w1 d1
      have d2 := ds.has_keeps d i v w1 d1
      cases h1 : (hasAt r i v w1).val with
      | true =>
        -- this very value is there: nothing is written
        have same_ := ds.has d i v w1 d1 h h1
        have : ({ d with vals := d.vals.set! i v } : Dict) = d := by
          have : d.vals.set! i v = d.vals := by
            apply Array.ext (by simp)
            intro j _ hj
            rw [← getElem!_pos _ j, ← getElem!_pos d.vals j hj, set_get _ _ _ _ h]
            split
            · next e => rw [← e, same_]
            · rfl
          rw [this]
        rw [this] at a b
        exact ⟨_, by simp only [view_bind, says_of (hasAt r i v) w1 _ h1, End.next]; exact view_pure _ _, d, d2, c, p, a⟩
      | false =>
        have write (u : World) (du : D d u) : Kept D (put (pairs d) k v) (after (modDict r (·.setAt i v)) u) := by
          obtain ⟨eq, t⟩ := ds.tables.set d k v i (ds.right d u du) at_ is fv
          have := ds.write d (·.setAt i v) u du (by rw [eq]; exact t)
          simp only [eq] at this
          exact ⟨_, this, b, a ▸ keyed_put p pk, a⟩
        have last (o : Value) (eo : Easy o) (u : World) (du : D d u) : Kept D (put (pairs d) k v) (after (letEnd o) (after (modDict r (·.setAt i v)) u)) := by
          obtain ⟨d', dw', rest⟩ := write u du; exact ⟨d', ds.let_go d' o eo _ dw', rest⟩
        have d3 := ds.order_keeps d _ d2
        simp only [view_bind, says_of (hasAt r i v) w1 _ h1, End.next, Bool.not_false, ↓reduceIte]
        cases h2 : (orderly (after (hasAt r i v) w1)).val with
        | true =>
          simp only [view_bind, says_of orderly _ _ h2, End.next, ↓reduceIte, says_of (rdDict r) _ d (ds.reads d _ d3), view_pure, view_lift (letEnd _), view_lift (modDict r _), at' d rfl]
          exact ⟨_, rfl, last _ (easy _ there_) _ (ds.reads_keeps d _ d3)⟩
        | false =>
          simp only [view_bind, says_of orderly _ _ h2, End.next, Bool.false_eq_true, ↓reduceIte, view_pure, view_lift (letEnd _), view_lift (modDict r _)]
          exact ⟨_, rfl, last _ ds.easy _ d3⟩
  rintro _ rfl
  have eq : setitem (.dict r) k v = dictSetH r (hashOf k) k v := by
    unfold setitem dictSetR
    simp only
    split
    · cases pk
    · rw [hashV_eq k pk, pure_bind]
  rw [eq]
  exact go _ dw

/-- **`del d[k]`**: the key and its value go; the others keep theirs, in their order. -/
theorem does_delitem (ds : Dicts r T Fit Easy D) (pk : plain k = true) (there_ : look l k = some v) (easy : Easy v) :
    Does (Kept D l) (delitem (.dict r) k) () (Kept D (drop l k)) := by
  rintro w ⟨d, dw, c, p, rfl⟩
  have pl : place d k ≠ none := fun h => by rw [(place_absent d k).1 h] at there_; cases there_
  obtain ⟨i, at_⟩ := Option.ne_none_iff_exists'.1 pl
  obtain ⟨h, live, l1, -⟩ := place_there d k i at_
  obtain ⟨a, b⟩ := erase_pairs d c k i at_
  obtain ⟨t, run, dt⟩ := does_find ds p pk w dw
  rw [at_] at run
  have small := index_small i (Nat.lt_trans h (ds.tables.small d (ds.right d w dw)))
  have val : d.valAt i.toUSize = v := by
    unfold Dict.valAt; rw [l1, getElem!_pos d.vals i h] at there_; simpa [small.2, h] using there_
  have d2 := ds.reads_keeps d t dt
  have d3 := ds.write d (·.eraseAt i) _ d2 (ds.tables.erase d k i (ds.right d _ d2) at_)
  refine ⟨after (letEnd v) (after (modDict r (·.eraseAt i)) (after (rdDict r) t)), ?_, _, ds.let_go _ v easy _ d3, b, a ▸ keyed_drop k p, a⟩
  unfold delitem dictDel
  rw [hashV_eq k pk]
  simp only [view_bind, view_pure, run, End.next, says_of (rdDict r) t d (ds.reads d t dt), view_lift (modDict r _), view_lift (letEnd _), val]
/-- `del d[k]` for a key that is not there. -/
theorem raises_delitem {D' : Dict → World → Prop} (ds : Dicts r T Fit Easy D) (make : ∀ d, Leads (D d) (mkExc (excT "KeyError") #[k]) (D' d))
    (wait : ∀ d e, Carries (D' d) e) (taken : Waits) (pk : plain k = true) (new : k ∉ keys l) (w : World) (kw : Kept D l w) :
    Misses (delitem (.dict r) k) (Kept D' l) w := by
  have none_ := (look_none kw.keyed pk).2 new
  obtain ⟨d, dw, c, p, rfl⟩ := kw
  obtain ⟨t, one, dt⟩ := does_find ds p pk w dw
  rw [(place_absent d k).2 none_] at one
  obtain ⟨a, x, u, run, rest⟩ := misses make wait taken (α := Unit) t ⟨d, dt, c, p, rfl⟩
  refine ⟨a, x, u, ?_, rest⟩
  unfold delitem dictDel
  rw [hashV_eq k pk]
  simp only [view_bind, view_pure, one, End.next, run]

/-- **A key taken out, then written again, goes last**; between the two it is not there. -/
theorem does_again (ds : Dicts r T Fit Easy D) (pk : plain k = true) {x : Value} (there_ : look l k = some x) (easy : Easy x) (is : v ≠ .unbound) (fk : Fit k) (fv : Fit v)
    (short : l.length < 0x7FFC) (kl : Keyed l) : Does (Kept D l) (do delitem (.dict r) k; setitem (.dict r) k v) () (Kept D (drop l k ++ [(k, v)])) := by
  have gone : look (drop l k) k = none := by rw [look_drop kl pk pk, (same_iff pk pk).2 rfl]; rfl
  rw [← put_drop kl pk]
  refine does_bind (does_delitem ds pk there_ easy) (does_setitem ds pk is fk fv ?_ fun y h => by rw [gone] at h; cases h)
  have := drop_length (l := l) (k := k) (by rw [there_]; rfl)
  omega

-- ------------------------------------------------------------
-- The same, written in a program
-- ------------------------------------------------------------

variable {fr : Frame} {A B C E : World → Prop} {p : Nat} {oe ie : LeanPython.VM.E}
/-- `d[k]`: the dict, the key, then `getitem`; the value or the exception is its own. -/
theorem sub_eq (w w1 w2 : World) (one : view (quick evalB fr oe) w = .ok (.dict r) w1) (two : view (quick evalB fr ie) w1 = .ok k w2) :
    view (quick evalB fr (.sub p oe ie)) w = view (getitem (.dict r) k) (after (setPos p) w2) := by
  show view (evalB fr (.sub p oe ie)) w = _
  rw [evalB.eq_def]
  simp only [view_bind, one, two, End.next]
  split
  · split <;> simp only [view_bind, view_lift (setPos p), End.next]
  · simp only [view_bind, view_lift (setPos p), End.next]
theorem assign_sub_eq (w w1 w2 : World) (one : view (quick evalB fr oe) w = .ok (.dict r) w1) (two : view (quick evalB fr ie) w1 = .ok k w2) :
    view (assign fr (.sub p oe ie) v) w = view (setitem (.dict r) k v) (after (setPos p) w2) := by
  rw [assign.eq_def]
  simp only [view_bind, one, two, End.next, view_lift (setPos p)]
theorem del_sub_eq (w w1 w2 : World) (one : view (eval fr oe) w = .ok (.dict r) w1) (two : view (eval fr ie) w1 = .ok k w2) :
    view (delTarget fr (.sub p oe ie)) w = view (delitem (.dict r) k) (after (setPos p) w2) := by
  rw [delTarget.eq_def]
  simp only [view_bind, one, two, End.next, view_lift (setPos p)]
/-- `k in d`: the key first, then the dict. -/
theorem in_eq (w w1 w2 : World) (one : view (quick evalB fr ie) w = .ok k w1) (two : view (quick evalB fr oe) w1 = .ok (.dict r) w2) :
    view (quick evalB fr (.cmp p ie #[(.in_, oe)])) w = (view (contains (.dict r) k) (after (setPos p) w2)).next .err fun b t => .ok (.bool b) t := by
  show view (evalB fr (.cmp p ie #[(.in_, oe)])) w = _
  rw [evalB.eq_def]
  simp only [List.size_toArray, List.length_singleton, ↓reduceDIte]
  simp [view_bind, one, two, End.next, view_lift (setPos p), compareOp, view_pure, -bind_pure_comp]
end
end LeanPython.VM.Kernel
