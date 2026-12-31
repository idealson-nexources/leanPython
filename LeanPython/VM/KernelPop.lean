/- `xs.pop()` and `xs.pop(i)`: the function that `Containers.lean` registers for the method, on a list: the item that it gives, the list after it, the two errors. The way from `xs.pop()` in a program to this function is in
`KernelMethod.lean`. After `KernelRanged.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelRanged
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open Lean Meta Elab Term in
/-- What is given to `regS` for the method `name` of `list`, taken from the compiled `Containers.lean`: the term that is registered, not a copy. The argument 2 is the signature, 3 the function. -/
def registeredArg (name : String) (i : Nat) : TermElabM Expr := do
  let env ← getEnv
  let some m := env.getModuleIdx? `LeanPython.VM.Containers | throwError "no module"
  for n in env.header.moduleData[m]!.constNames do
    let some v := (env.find? n).bind (·.value?) | continue
    let some e := v.find? fun e => e.isAppOfArity ``regS 5 && e.getArg! 0 == Lean.mkConst ``listT && e.getArg! 1 == mkStrLit name | continue
    let f := e.getArg! i
    if f.hasLooseBVars then throwError "not closed"
    return f
  throwError "not registered"
open Lean Elab Term in
local elab "registered " name:str i:num : term => registeredArg name.getString i.getNat

/-- `list.pop`: the list, and the index or `unbound`. -/
def listPop : Value → Array Value → M Value := registered "pop" 3
/-- Its signature: one argument at most, by position. -/
def popSig : String := registered "pop" 2
/-- What takes the item `k` out of a list of `n`: the last one leaves by `Array.pop`, another one by one move in C (`arrErase`). -/
def cutItem (r : U) (n k : Nat) : BaseIO Unit := (r.ref (Array Value)).modify fun l => if k + 1 == n then l.pop else arrErase l k

/-- The index that `pop` is given: none, which is -1, or an integer of 64 bits (beyond, an `OverflowError`; `__index__`: not here), or a bool. -/
inductive PopAt : Value → Int → Prop
  | last : PopAt .unbound (-1)
  | at_ {i : Int} : i ≤ 0x7FFFFFFFFFFFFFFF → -0x8000000000000000 ≤ i → PopAt (.int i) i
  | bool (b : Bool) : PopAt (.bool b) (if b then 1 else 0)

/-- `P l`: the list `r` holds `l`. The laws of a list that gets shorter. `Ends`: the items that may leave. The item is given to the caller, so nothing ends in `pop`; but a law speaks of the write alone, also where nobody else holds the item. -/
structure Pops (r : U) (Ends : Value → Prop) (P : Array Value → World → Prop) : Prop where
  holds : ∀ l w, P l w → (rdList r w).val = l
  holds_keeps : ∀ l, Keeps (P l) (rdList r)
  /-- `Cell.get`, another read than `rdList`: code in C may have changed the items in place, and `rdList` looks for that. `pop` does `rdList` first, then `get` twice. -/
  got : ∀ l w, P l w → ((r.ref (Array Value)).get (after (rdList r) w)).val = l ∧ ((r.ref (Array Value)).get (after (r.ref (Array Value)).get (after (rdList r) w))).val = l
  got_keeps : ∀ l, Keeps (P l) (r.ref (Array Value)).get
  last : ∀ (l : Array Value) w, 0 < l.size → Ends l[l.size - 1]! → P l w → P l.pop (after (cutItem r l.size (l.size - 1)) w)
  /-- What stood after the item is one place nearer: this is asked of `arrErase`, whose C the kernel does not see. -/
  mid : ∀ (l : Array Value) k w, k + 1 < l.size → Ends l[k]! → P l w → P (l.eraseIdxIfInBounds k) (after (cutItem r l.size k) w)

section
variable {r : U} {Ends : Value → Prop} {P : Array Value → World → Prop} {l : Array Value} {args : Array Value} {i : Int}
theorem Pops.cut (h : Pops r Ends P) {k : Nat} {w : World} (lt : k < l.size) (e : Ends l[k]!) (p : P l w) : P (l.eraseIdxIfInBounds k) (after (cutItem r l.size k) w) := by
  by_cases last : k + 1 < l.size
  · exact h.mid l k w last e p
  · have k' : k = l.size - 1 := by omega
    subst k'
    have : l.eraseIdxIfInBounds (l.size - 1) = l.pop := by
      rw [Array.eraseIdxIfInBounds, dite_eq_left_of_eq_true (by simpa using lt)]
      apply Array.ext
      · simp
      · intro j a b; rw [Array.getElem_eraseIdx]; simp at b; simp [b]
    rw [this]; exact h.last l w (by omega) e p

/-- What stands behind the two tests. -/
def popRest (r : U) (l : Array Value) (i : Int) : M Value := if l.size = 0 then raise "IndexError" "pop from empty list" else match spot i l.size with
  | none => raise "IndexError" "pop index out of range"
  | some k => do cutItem r l.size k; return l[k]!

/-- Until the two tests, the list is only read. -/
theorem pop_eq (h : Pops r Ends P) (at_ : PopAt args[0]! i) (w : World) (pw : P l w) : ∃ t, P l t ∧ view (listPop (.list r) args) w = view (popRest r l i) t := by
  have p1 := h.holds_keeps l w pw
  have p2 := h.got_keeps l _ p1
  obtain ⟨g1, g2⟩ := h.got l w pw
  have ref_ : view (lref (.list r)) w = .ok (r.ref (Array Value)) (after (rdList r) w) := by
    simp only [lref, Value.prim, view_bind, discard, view_pure]
    show ((view (liftM (rdList r) >>= fun _ => pure PUnit.unit : M PUnit) w).next End.err fun _ t => End.ok (r.ref (Array Value)) t) = _
    simp only [view_bind, view_lift (rdList r), End.next, view_pure]
  have got1 : view (liftM (r.ref (Array Value)).get : M (Array Value)) (after (rdList r) w) = .ok l _ := says_of _ _ l g1
  have got2 : view (liftM (r.ref (Array Value)).get : M (Array Value)) (after (r.ref (Array Value)).get (after (rdList r) w)) = .ok l _ := says_of _ _ l g2
  have num {n : Int} (a : n ≤ 0x7FFFFFFFFFFFFFFF) (b : -0x8000000000000000 ≤ n) : ¬(n > 0x7FFFFFFFFFFFFFFF ∨ n < -0x8000000000000000) := by omega
  have size_int (n : Int) (a : n ≤ 0x7FFFFFFFFFFFFFFF) (b : -0x8000000000000000 ≤ n) : view (ssize (.int n)) w = .ok n w := by
    simp [ssize, index, index?, Value.prim, view_pure, num a b, -bind_pure_comp]
  have size_bool (b : Bool) : view (ssize (.bool b)) w = .ok (if b then 1 else 0) w := by
    cases b <;> simp [ssize, index, index?, Value.prim, view_pure, -bind_pure_comp]
  generalize ha : args[0]! = a at at_
  have sz : a ≠ .unbound → view (ssize a) w = .ok i w := fun no => by
    cases at_ with
    | last => exact absurd rfl no
    | at_ x y => exact size_int _ x y
    | bool b => exact size_bool b
  by_cases empty : l.size = 0
  · refine ⟨_, p2, ?_⟩
    have e : (l.size == 0) = true := by simp [empty]
    unfold listPop popRest
    rw [ite_eq_left empty, raise_eq]
    cases at_
    all_goals first | (simp only [ha, ↓reduceIte, Bool.false_eq_true, view_bind, view_pure, End.next, ref_, got1, e, indexError, raise_eq]; done) | (have q := sz (fun e => by cases e); simp only [ha, ↓reduceIte, Bool.false_eq_true, view_bind, End.next, q, ref_, got1, e, indexError, raise_eq]; done)
  have e : (l.size == 0) = false := by simp [empty]
  cases place : spot i l.size with
  | none =>
    refine ⟨_, p2, ?_⟩
    have out : (decide ((if i < 0 then i + (l.size : Int) else i) < 0) || decide ((if i < 0 then i + (l.size : Int) else i) ≥ l.size)) = true := by
      simpa using spot_none place
    unfold listPop popRest
    rw [ite_eq_right empty, place, raise_eq]
    cases at_
    all_goals first | (simp only [ha, ↓reduceIte, Bool.false_eq_true, view_bind, view_pure, End.next, ref_, got1, e, out, indexError, raise_eq]; done) | (have q := sz (fun e => by cases e); simp only [ha, ↓reduceIte, Bool.false_eq_true, view_bind, End.next, q, ref_, got1, e, out, indexError, raise_eq]; done)
  | some k =>
    refine ⟨_, h.got_keeps l _ p2, ?_⟩
    obtain ⟨in_, is⟩ := spot_some place
    have out : (decide ((if i < 0 then i + (l.size : Int) else i) < 0) || decide ((if i < 0 then i + (l.size : Int) else i) ≥ l.size)) = false := by
      simpa using in_
    unfold listPop popRest
    rw [ite_eq_right empty, place]
    simp only [view_bind, view_lift (cutItem r l.size k), End.next, view_pure]
    cases at_
    all_goals first | (simp only [ha, ↓reduceIte, Bool.false_eq_true, view_bind, view_pure, End.next, ref_, got1, got2, e, out, is]; rfl; done) | (have q := sz (fun e => by cases e); simp only [ha, ↓reduceIte, Bool.false_eq_true, view_bind, view_pure, End.next, q, ref_, got1, got2, e, out, is]; rfl; done)

/-- **`xs.pop()` and `xs.pop(i)` where there is an item**: the call gives the very item that stood at the place `k`, the list has one item less, and those behind it are one place nearer. -/
theorem does_pop (h : Pops r Ends P) (at_ : PopAt args[0]! i) {k : Nat} (place : spot i l.size = some k) (e : Ends l[k]!) : Does (P l) (listPop (.list r) args) l[k]! (P (l.eraseIdxIfInBounds k)) := by
  intro w pw
  obtain ⟨t, pt, eq⟩ := pop_eq h at_ w pw
  have lt := spot_lt place
  refine ⟨_, ?_, h.cut lt e pt⟩
  rw [eq]; unfold popRest; rw [ite_eq_right (by omega), place]
  simp only [view_bind, view_lift (cutItem r l.size k), End.next, view_pure]
/-- **From an empty list**, whatever the index: this error, before the index is looked at. Nothing is written. -/
theorem out_pop_empty (h : Pops r Ends P) (at_ : PopAt args[0]! i) (empty : l.size = 0) (w : World) (pw : P l w) :
    ∃ t, P l t ∧ view (listPop (.list r) args) w = view (raise "IndexError" "pop from empty list" : M Value) t := by
  obtain ⟨t, pt, eq⟩ := pop_eq h at_ w pw
  exact ⟨t, pt, by rw [eq]; unfold popRest; rw [ite_eq_left empty]⟩
/-- **Out of the list.** Nothing is written. -/
theorem out_pop_far (h : Pops r Ends P) (at_ : PopAt args[0]! i) (some_ : l.size ≠ 0) (place : spot i l.size = none) (w : World) (pw : P l w) :
    ∃ t, P l t ∧ view (listPop (.list r) args) w = view (raise "IndexError" "pop index out of range" : M Value) t := by
  obtain ⟨t, pt, eq⟩ := pop_eq h at_ w pw
  exact ⟨t, pt, by rw [eq]; unfold popRest; rw [ite_eq_right some_, place]⟩
omit r Ends P args in
theorem pop_size (l : Array Value) {i : Int} {k : Nat} (place : spot i l.size = some k) : (l.eraseIdxIfInBounds k).size = l.size - 1 := by
  rw [Array.eraseIdxIfInBounds, dite_eq_left_of_eq_true (by simpa using spot_lt place)]; simp
end

-- ------------------------------------------------------------
-- The laws, beside those of `Ground`
-- ------------------------------------------------------------

/-- **The laws of a list that gets shorter**, besides `Any.Ground`: of a list that is told, where the item that leaves is of the values whose end runs no code. `get`: `Cell.get`; `cut`: `cutItem`. -/
structure Any.Cuts {W : Type} (m : Machine W Frame U) (get : U → Step W (Array Value)) (cut : U → Nat → Nat → W → W) (X : Facts) (A : Life → W → Prop) : Prop where
  last_ : ∀ (L : Life) r w, L.isList r → 0 < (L.lists r).size → X.quiet L.isList L.isDict (L.lists r)[(L.lists r).size - 1]! → A L w → A (L.list r (L.lists r).pop) (cut r (L.lists r).size ((L.lists r).size - 1) w)
  mid_ : ∀ (L : Life) r k w, L.isList r → k + 1 < (L.lists r).size → X.quiet L.isList L.isDict (L.lists r)[k]! → A L w → A (L.list r ((L.lists r).eraseIdxIfInBounds k)) (cut r (L.lists r).size k w)
/-- The laws, of the interpreter. -/
abbrev Cuts (X : Facts) (A : Life → World → Prop) : Prop := Any.Cuts python (fun r => act (r.ref (Array Value)).get) (fun r n k => after (cutItem r n k)) X A
/-- **No law: after `rdList`, `Cell.get` gives the same items**, once and again (`Cell.get_read`, `Cell.get_state`). -/
theorem got_items (r : U) (w : World) : ((r.ref (Array Value)).get (after (rdList r) w)).val = (rdList r w).val ∧ ((r.ref (Array Value)).get (after (r.ref (Array Value)).get (after (rdList r) w))).val = (rdList r w).val := by
  have one : ((r.ref (Array Value)).get (after (rdList r) w)).val = (rdList r w).val := Cell.get_read (r.ref (Array Value)) w
  exact ⟨one, by unfold after; rw [Cell.get_state]; exact one⟩

/-- The memory after the item `k` of the list `r` has left. -/
noncomputable def Stock.cut (s : Stock) (r : U) (k : Nat) : Stock := { s with lists := s.lists.at r ((s.lists r).eraseIdxIfInBounds k) }

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (H : Cuts X A) {s : Stock} {F : Frame → Option Vars} {d : Nat} {r : U} {args : Array Value} {i : Int}
include G H
theorem told_pops (is : s.isList r) : Pops r (X.quiet s.isList s.isDict) fun l => Any.Told A { s with lists := s.lists.at r l } F d where
  holds := fun l w ⟨c, a, _⟩ => (G.holds _ r w is a).trans (Heap.at_same ..)
  holds_keeps := fun l => Any.held_keeps (s := { s with lists := s.lists.at r l }) fun L => G.holds_keeps L r
  got := fun l w ⟨c, a, _⟩ => by have h : (rdList r w).val = l := (G.holds _ r w is a).trans (Heap.at_same ..); rw [(got_items r w).1, (got_items r w).2, h]; exact ⟨rfl, rfl⟩
  got_keeps := fun l => Any.held_keeps (s := { s with lists := s.lists.at r l }) fun L => G.read L _
  last := fun l w lt e ⟨c, a, o⟩ => by
    have same : (s.lists.at r l) r = l := Heap.at_same ..
    have := H.last_ (Stock.life { s with lists := s.lists.at r l } c F d) r w is (by show 0 < ((s.lists.at r l) r).size; rw [same]; exact lt) (by show X.quiet _ _ ((s.lists.at r l) r)[((s.lists.at r l) r).size - 1]!; rw [same]; exact e) a
    simp only [Life.list, same, Heap.at_at] at this
    exact ⟨c, this, o⟩
  mid := fun l k w lt e ⟨c, a, o⟩ => by
    have same : (s.lists.at r l) r = l := Heap.at_same ..
    have := H.mid_ (Stock.life { s with lists := s.lists.at r l } c F d) r k w is (by show k + 1 < ((s.lists.at r l) r).size; rw [same]; exact lt) (by show X.quiet _ _ ((s.lists.at r l) r)[k]!; rw [same]; exact e) a
    simp only [Life.list, same, Heap.at_at] at this
    exact ⟨c, this, o⟩
/-- **`pop` of a list that is told**: the item, and the memory where only this list is another. -/
theorem told_pop (is : s.isList r) (at_ : PopAt args[0]! i) {k : Nat} (place : spot i (s.lists r).size = some k) (e : X.quiet s.isList s.isDict (s.lists r)[k]!) :
    Does (Any.Told A s F d) (listPop (.list r) args) (s.lists r)[k]! (Any.Told A (s.cut r k) F d) := by
  have := does_pop (told_pops G H (F := F) (d := d) is) at_ place e
  rw [Heap.at_self] at this; exact this
/-- **From an empty list, or out of the list: a new `IndexError`**, and the memory is as it was. -/
theorem told_unpopped {ie : U} (error : excT "IndexError" = .cls ie) (more : 0 < s.left) (is : s.isList r) (at_ : PopAt args[0]! i) (place : spot i (s.lists r).size = none) :
    Raised (Any.Told A s F d) (listPop (.list r) args) fun e t =>
      Thrown (fun s => Any.Told A s F d) s ie #[mkText (if (s.lists r).size = 0 then "pop from empty list" else "pop index out of range")] e t := by
  have pops := told_pops G H (F := F) (d := d) is
  intro w hw
  have self : ({ s with lists := s.lists.at r (s.lists r) } : Stock) = s := by rw [Heap.at_self]
  have start : Any.Told A { s with lists := s.lists.at r (s.lists r) } F d w := by rw [self]; exact hw
  by_cases empty : (s.lists r).size = 0
  · obtain ⟨t, pt, eq⟩ := out_pop_empty pops at_ empty w start
    rw [self] at pt
    obtain ⟨u, run, new⟩ := told_throw G (α := Value) more ie (Any.one_fit (.small (light_text "pop from empty list"))) t pt
    rw [ite_eq_left empty]
    exact ⟨u, by rw [eq, raise, error]; exact run, new⟩
  · obtain ⟨t, pt, eq⟩ := out_pop_far pops at_ empty place w start
    rw [self] at pt
    obtain ⟨u, run, new⟩ := told_throw G (α := Value) more ie (Any.one_fit (.small (light_text "pop index out of range"))) t pt
    rw [ite_eq_right empty]
    exact ⟨u, by rw [eq, raise, error]; exact run, new⟩
end

namespace Model
/-- What takes an item out, in the machine `running`: if nobody else holds it, it ends. -/
noncomputable def cuts (X : Facts) (r : U) (n k : Nat) (w : Store) : Store :=
  { w.ends X (· = (w.lists r)[k]!) with lists := w.lists.at r (if k + 1 == n then (w.lists r).pop else (w.lists r).eraseIdxIfInBounds k) }
/-- **The laws of `Cuts` hold with those of `Ground`** (`Model.ground`, `Model.joint`): the same machine, the same worlds. -/
theorem shortens (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) : Any.Cuts (running X names ve args) (fun r w => (w.lists r, w)) (cuts X) X (Tells X names) := by
  have all (L : Life) (r : U) (n k : Nat) (w : Store) (l : Array Value) (is : L.isList r) (e : X.quiet L.isList L.isDict (L.lists r)[k]!) (h : Tells X names L w) (less : ∀ v ∈ l, v ∈ L.lists r)
      (same : (if k + 1 == n then (L.lists r).pop else (L.lists r).eraseIdxIfInBounds k) = l) : Tells X names (L.list r l) (cuts X r n k w) := by
    have lists : w.lists = L.lists := h.1.1.1
    have quiet : w.ends X (· = (w.lists r)[k]!) = w := h.2.alone (h.2.quiet (by rw [lists]; exact e))
    unfold cuts
    rw [quiet, lists, same]
    refine ⟨⟨⟨rfl, h.1.1.2⟩, h.1.2⟩, ?_⟩
    obtain ⟨p, il, id, ix, calm, ⟨a, b, c⟩, rest⟩ := h.2
    refine ⟨p, il, id, ix, ⟨fun u hu x m => ?_, calm.dicts, calm.excs⟩, ⟨a, b, c⟩, rest⟩
    dsimp only at m
    by_cases e : u = r
    · subst e; rw [Heap.at_same] at m; exact calm.lists u hu x (by rw [lists]; exact less x m)
    · rw [Heap.at_other _ _ e] at m; exact calm.lists u hu x (by rw [lists]; exact m)
  exact {
    last_ := fun L r w is lt e h => all L r _ _ w _ is e h (fun v m => by obtain ⟨i, _, rfl⟩ := Array.mem_iff_getElem.1 m; rw [Array.getElem_pop]; exact Array.getElem_mem _) (by rw [ite_eq_left (by simp; omega)])
    mid_ := fun L r k w is lt e h => all L r _ _ w _ is e h (fun v m => by
      rw [Array.eraseIdxIfInBounds] at m; split at m
      · exact Array.mem_of_mem_eraseIdx m
      · exact m) (by rw [ite_eq_right (by simp; omega)]) }
end Model
end LeanPython.VM.Kernel
