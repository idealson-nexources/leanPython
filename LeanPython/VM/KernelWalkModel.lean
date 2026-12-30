/- The laws of the iterator of a dict (`Walk`) hold with those of `Ground`, on one machine and in the same worlds, and there is a world to begin with. After `KernelIter.lean` and `KernelMutate.lean`; nothing of the program imports this file.
`docs/kernel.md`. -/
import LeanPython.VM.KernelIter
import LeanPython.VM.KernelMutate
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
namespace Model

/-- **Where the iterator stands, in a cell of `Store`**: that machine has no cell for an iterator, so the three numbers are written as the items of a list that the stock tells; at its end it has none. So the laws of `Ground` already say that
what a body does elsewhere leaves the iterator where it stands. -/
def noted : Option Place → Array Value
  | some q => #[.int q.i, .int q.live, .int q.left]
  | none => #[]
def standing (kind : Nat) (r : U) (l : Array Value) : Iter := match l.toList with
  | [.int (.ofNat i), .int (.ofNat live), .int (.ofNat left)] => .dict kind r i live left
  | _ => .done
theorem standing_noted (kind : Nat) (r : U) (q : Place) : standing kind r (noted (some q)) = .dict kind r q.i q.live q.left := rfl
noncomputable def note (c : U) (q : Option Place) (w : Store) : Store := { w with lists := w.lists.at c (noted q) }
/-- The step in C, on the dict of `r` and the iterator of `c`. -/
noncomputable def walks (kind : Nat) (r c : U) (w : Store) : Value × Store := match standing kind r (w.lists c) with
  | .dict _ _ i live left => if (w.cells r).live = live ∧ 0 < left then match (w.cells r).first i with | some (j, e) => (itemOf kind e, note c (some ⟨j + 1, live, left - 1⟩) w) | none => (.unbound, w) else (.unbound, w)
  | _ => (.unbound, w)

theorem small_noted {X : Facts} {l d : U → Prop} (q : Option Place) : ∀ v ∈ noted q, X.quiet l d v := by
  intro v m
  cases q with
  | none => simp [noted] at m
  | some q => simp only [noted, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> exact .small rfl

/-- What `L` tells, and besides the dict of `r` and the place of the iterator. -/
noncomputable def At (X : Facts) (names : Nat → U) (L : Life) (r c : U) (d : Dict) (q : Option Place) (w : Store) : Prop := Tells X names ((L.cell r d).list c (noted q)) w

theorem at_noted {X : Facts} {names : Nat → U} {L : Life} {r c : U} {d : Dict} {q : Option Place} (q' : Option Place) {w : Store} (h : At X names L r c d q w) : At X names L r c d q' (note c q' w) := by
  have same : w.lists = L.lists.at c (noted q) := h.1.1.1
  refine ⟨⟨⟨?_, h.1.1.2⟩, h.1.2⟩, ?_⟩
  · show w.lists.at c _ = L.lists.at c _
    funext u
    by_cases e : u = c
    · rw [e, Heap.at_same, Heap.at_same]
    · rw [Heap.at_other _ _ e, Heap.at_other _ _ e, same, Heap.at_other _ _ e]
  · obtain ⟨p, il, id, ix, calm, rest⟩ := h.2
    refine ⟨p, il, id, ix, ⟨fun u hu x m => ?_, calm.dicts, calm.excs⟩, rest⟩
    dsimp only [note] at m
    by_cases e : u = c
    · rw [e, Heap.at_same] at m; exact small_noted q' x m
    · rw [Heap.at_other _ _ e] at m; exact calm.lists u hu x m

/-- **`Walk` holds in the worlds of `Ground`**: for every `L` that tells of the dict `r`, the machine is `running`, whose laws are `Model.ground`. -/
theorem walk_ground (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (L : Life) (r c : U) (kind : Nat) (small : kind < 3) (is : L.isDict r) :
    Any.Walk (running X names ve args).attending (walks kind r c) (fun w => (standing kind r (w.lists c), w)) (fun i => match i with | .dict _ _ i live left => note c (some ⟨i, live, left⟩) | _ => note c none) (fun w => (w.cells r, w)) r kind
      (At X names L r c) := by
  have lists {d q w} (h : At X names L r c d q w) : w.lists c = noted q := by rw [h.1.1.1]; exact Heap.at_same ..
  have dict {d q w} (h : At X names L r c d q w) : w.cells r = d := (h.1.1.2.1 r is).trans (under_same ..)
  exact {
    small
    quiet := fun d q w h => by have := h.1.1.2.2.2; show (w.alert || _) = false; rw [h.2.1.2.1]; exact decide_eq_false (by omega)
    quiet_keeps := fun _ _ _ h => h
    quick := fun d q w h => by
      simp only [walks, lists h, standing_noted, dict h]
      split
      · next go =>
        rcases first : d.first q.i with _ | ⟨j, e⟩
        · exact .inl ⟨rfl, h⟩
        · exact .inr ⟨j, e, go.1, go.2, rfl, rfl, at_noted _ h⟩
      · exact .inl ⟨rfl, h⟩
    stands := fun d q w h => by show standing kind r (w.lists c) = _; rw [lists h]; rfl
    stands_keeps := fun _ _ _ h => h
    reads := fun _ _ _ h => dict h
    reads_keeps := fun _ _ _ h => h
    moves := fun _ _ q' _ h => at_noted (some q') h
    finish := fun _ _ _ h => at_noted none h }

/-- **And there is a world to begin with**, for any dict whose keys and values are numbers, texts, constants: it holds that dict, the iterator stands at its start, 1023 objects can be made. -/
theorem walk_world (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) (d : Dict) (right : Right d) (vals : ∀ v ∈ d.vals, light v = true) (keys : ∀ k ∈ d.ks, light k = true) (kind : Nat)
    (small : kind < 3) :
    ∃ (m : Machine Store Frame U) (A : Life → Store → Prop) (step : Store → Value × Store) (get : Store → Iter × Store) (set : Iter → Store → Store) (read : Store → Dict × Store) (L : Life) (r c : U) (w : Store),
      (∃ k i learn share b T Easy, Any.Ground m k i learn share b X T Easy A) ∧
      Any.Walk m.attending step get set read r kind (fun d q => A ((L.cell r d).list c (noted q))) ∧ L.isDict r ∧ L.isList c ∧ L.left = 1023 ∧ A ((L.cell r d).list c (noted (some ⟨0, d.live, d.live⟩))) w := by
  have ne : names 1 ≠ names 0 := fun e => by have := apart _ _ e; omega
  let L : Life := { lists := fun _ => #[], cells := fun _ => .empty, isList := (· = names 1), isDict := (· = names 0), excs := fun _ => none, frames := fun _ => none, depth := 0, left := 1023 }
  refine ⟨_, _, _, _, _, _, L, names 0, names 1,
    { lists := Heap.at (fun _ => #[]) (names 1) (noted (some ⟨0, d.live, d.live⟩)), cells := under (fun _ => .empty) (names 0) d, held := fun _ => .none, vars := fun _ => Vars.of #[], made := 2, frames := 0, depth := 0, pending := .none, handled := .none, excs := fun _ => none, ticks := 0,
      alert := false }, ⟨_, _, _, _, _, _, _, ground names apart X ve args⟩, walk_ground names X ve args L (names 0) (names 1) kind small rfl, rfl, rfl, rfl, ?_⟩
  have name (u : U) (h : u = names 1 ∨ u = names 0) : ∃ i, i < 2 ∧ u = names i := h.elim (fun h => ⟨1, by omega, h⟩) fun h => ⟨0, by omega, h⟩
  refine ⟨⟨⟨rfl, fun _ _ => rfl, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h), fun u h => name u (h.imp id (·.elim id fun h => absurd rfl h)), fun u h => ?_, fun _ _ h => nomatch h⟩,
    ⟨rfl, rfl, rfl, .inl rfl⟩, (· = names 1), (· = names 0), fun _ => False, ⟨fun u h v m => ?_, fun u h v m => ?_, fun _ _ h => h.elim⟩, ⟨fun _ h => h, fun _ h => h, fun _ h => absurd rfl h⟩, fun u h => name u (h.imp id (·.elim id False.elim)),
    fun _ _ h => (nomatch h), fun _ h => h.elim, nofun, nofun, nofun⟩
  · obtain rfl : u = names 0 := h
    show X.good Right _ _ (under _ _ _ _)
    rw [under_same]; exact ⟨right, fun v m => .small (vals v m), keys⟩
  · obtain rfl : u = names 1 := h
    dsimp only at m; rw [Heap.at_same] at m; exact small_noted _ v m
  · obtain rfl : u = names 0 := h
    dsimp only at m; rw [under_same] at m; exact .small (m.elim (vals v) (right.2.2.2 v))
end Model
end LeanPython.VM.Kernel
