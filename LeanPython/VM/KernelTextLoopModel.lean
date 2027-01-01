/- The laws that `KernelTextLoop.lean` asks for do not contradict each other, nor those of `Ground`: one machine, the same worlds, and a world to begin with. And the two about functions that are no actions (`Digits`, `Backward`) are true of definitions
that say what the C is meant to do: so each could be had from a type, as `hasBytePrim` has its own. That the C does this is believed, not proved (`docs/text-loop.md`). Nothing of the program imports this file. -/
import LeanPython.VM.KernelTextLoop
import LeanPython.VM.KernelWalkModel
import LeanPython.VM.KernelRanged
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

-- ------------------------------------------------------------
-- The functions that are no actions: what they mean
-- ------------------------------------------------------------

/-- `Digits` and `Backward` of any functions. -/
def Any.Digits (read : String → Option Nat) : Prop := ∀ d : Char, d.isDigit = true → read (String.singleton d) = some (d.toNat - 48)
def Any.Backward (pick : ByteArray → Int → Int → Nat → ByteArray) (text : ByteArray → String) : Prop :=
  ∀ (s : String) (k : Nat), Ascii s.toList → Ref.Fits s → k < s.toList.length → text (pick s.toUTF8 k (-1) (k + 1)) = String.ofList (s.toList.take (k + 1)).reverse
theorem digits_iff : Digits ↔ Any.Digits plainNat? := Iff.rfl
theorem backward_iff : Backward ↔ Any.Backward pickBytes latin1 := Iff.rfl

namespace Meant
/-- What `plainNat?` means: the number that the digits write in base ten; none if there is no digit, or another character. -/
def number (s : String) : Option Nat := if s.toList ≠ [] ∧ s.toList.all Char.isDigit then some (s.toList.foldl (fun n d => n * 10 + (d.toNat - 48)) 0) else none
/-- What `pickBytes` means: `n` bytes, from `i`, `step` apart. -/
def pick (b : ByteArray) (i step : Int) (n : Nat) : ByteArray := ⟨((List.range n).map fun (k : Nat) => b.data[(i + step * k).toNat]!).toArray⟩
/-- What `latin1` means: each byte as the character of its number. -/
def text (b : ByteArray) : String := String.ofList (b.data.toList.map fun x => Char.ofNat x.toNat)
end Meant

theorem meant_digits : Any.Digits Meant.number := by
  intro d h
  simp [Meant.number, h]
theorem ascii_bytes {s : String} (h : Ascii s.toList) : s.toUTF8.data.toList = s.toList.map fun c => UInt8.ofNat c.toNat := by
  have go : ∀ l : List Char, Ascii l → l.utf8Encode.data.toList = l.map fun c => UInt8.ofNat c.toNat := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro h
      have one : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by rw [String.utf8EncodeChar_eq_singleton (h.size List.mem_cons_self)]; rfl
      have rest := ih fun c m => h c (List.mem_cons_of_mem _ m)
      rw [List.utf8Encode_cons, ByteArray.data_append, Array.toList_append, rest]
      simp [List.utf8Encode, one]
  show s.toByteArray.data.toList = _
  rw [← String.utf8Encode_toList]; exact go _ h
theorem meant_backward : Any.Backward Meant.pick Meant.text := by
  intro s k h _ lt
  have bytes := ascii_bytes h
  rw [Meant.text, Meant.pick]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i a b
    have i' : i < k + 1 := by simpa using a
    have at_ : ((k : Int) + -1 * (i : Int)).toNat = k - i := by omega
    have size : s.toUTF8.data.size = s.toList.length := by have := congrArg List.length bytes; simpa using this
    have byte : s.toUTF8.data[k - i]! = UInt8.ofNat (s.toList[k - i]'(by omega)).toNat := by
      rw [getElem!_pos _ _ (by rw [size]; omega), ← Array.getElem_toList]
      simp only [bytes, List.getElem_map]
    have small := h (s.toList[k - i]'(by omega)) (List.getElem_mem _)
    simp only [List.getElem_map, List.getElem_range, at_, byte, List.getElem_reverse, List.getElem_take, List.length_take]
    have place : min (k + 1) s.toList.length - 1 - i = k - i := by omega
    simp only [place]
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Char.ofNat_toNat]

-- ------------------------------------------------------------
-- The iterator, on any machine
-- ------------------------------------------------------------

/-- The fields of `Counted`, for any machine: `step` is `iterStep` of the cell of `enumerate`, `own` and `text` the reads of the two cells, `setOwn` and `setText` the writes, `lend` and `put` what is done to the cell with the tuple given last. -/
structure Any.Counted {W : Type} (attend low : W → Bool × W) (step : W → Value × W) (own text : W → Iter × W) (setOwn setText : Iter → W → W) (lend : W → (Array Value × Bool) × W) (put : Array Value → W → W)
    (i : U) (name : String) (last : Cell (Array Value)) (s : String) (P : Option Nat → Nat → W → Prop) : Prop where
  quiet : ∀ q n w, P q n w → (attend w).1 = false
  quiet_keeps : ∀ q n w, P q n w → P q n (attend w).2
  room : ∀ q n w, P q n w → (low w).1 = false
  room_keeps : ∀ q n w, P q n w → P q n (low w).2
  quick : ∀ k w, P (some k) k w → (step w).1 = .unbound ∧ P (some k) k (step w).2 ∨
    ∃ h : k < s.toList.length, (step w).1 = .tuple #[.int k, mkText (String.singleton s.toList[k])] ∧ P (some (k + 1)) (k + 1) (step w).2
  outer : ∀ q n w, P q n w → (own w).1 = .enum (.iter name i) n last
  inner : ∀ k n w, P (some k) n w → (text w).1 = .str s ⟨k⟩  -- one form: an iterator
  moves : ∀ k, k < s.toList.length → ∀ w, P (some k) k w → P (some (k + 1)) k (setText (.str s ⟨k + 1⟩) w)  -- one form: an iterator
  counts : ∀ k, k < s.toList.length → ∀ w, P (some (k + 1)) k w → P (some (k + 1)) (k + 1) (setOwn (.enum (.iter name i) (k + 1) last) w)
  finish : ∀ w, P (some s.toList.length) s.toList.length w → P none s.toList.length (setText .done w)
  lends : ∀ k, k < s.toList.length → ∀ w, P (some (k + 1)) (k + 1) w → P (some (k + 1)) (k + 1) (lend w).2
  puts : ∀ k (lt : k < s.toList.length) w, P (some (k + 1)) (k + 1) w → P (some (k + 1)) (k + 1) (put #[.int k, mkText (String.singleton s.toList[k])] w)
theorem counted_iff (c i : U) (name : String) (last : Cell (Array Value)) (s : String) (P : Option Nat → Nat → World → Prop) : Counted c i name last s P ↔
    Any.Counted (fun w => ((attending w).val, after attending w)) (fun w => ((stackLow w).val, after stackLow w)) (fun w => ((iterStep c w).val, after (iterStep c) w)) (fun w => (((c.ref Iter).get w).val, after (c.ref Iter).get w))
      (fun w => (((i.ref Iter).get w).val, after (i.ref Iter).get w)) (fun x => after ((c.ref Iter).set x)) (fun x => after ((i.ref Iter).set x)) (fun w => ((lend last 2 w).val, after (lend last 2) w)) (fun a => after (last.set a)) i name last s P :=
  ⟨fun h => ⟨h.quiet, h.quiet_keeps, h.room, h.room_keeps, h.quick, h.outer, h.inner, h.moves, h.counts, h.finish, h.lends, h.puts⟩,
   fun h => ⟨h.quiet, h.quiet_keeps, h.room, h.room_keeps, h.quick, h.outer, h.inner, h.moves, h.counts, h.finish, h.lends, h.puts⟩⟩

/-- The fields of `IntClass` that speak of a machine; the others speak of constants. -/
structure Any.IntClass {W : Type} (k : Shop W) (c : U) (cd : ClassData) (P : W → Prop) : Prop where
  cls : ∀ w, P w → (k.cls c w).1 = cd
  cls_keeps : Stays P (k.cls c).next
theorem int_iff (c : U) (cd : ClassData) (P : World → Prop) : IntClass c cd P ↔
    (intT = .cls c ∧ isCls (.cls c) strT = false ∧ isCls (.cls c) typeT = false ∧ isCls (.cls c) boolT = false ∧ cd.mcls = .unbound ∧ cd.native = false) ∧ Any.IntClass shop c cd P :=
  ⟨fun h => ⟨⟨h.is, h.noStr, h.noType, h.noBool, h.meta_, h.native⟩, h.cls, h.cls_keeps⟩, fun ⟨⟨a, b, c, d, e, f⟩, h⟩ => ⟨a, b, c, d, e, f, h.cls, h.cls_keeps⟩⟩

namespace Model
/-- **The two cells, as the items of two lists that the stock tells**, as in `KernelWalkModel.lean`: the number of turns, and the place in the text, or nothing at its end. So what `Ground` says of a body that writes elsewhere is said of them. -/
def spot : Option Nat → Array Value
  | some k => #[.int k]
  | none => #[]
def textAt (s : String) (l : Array Value) : Iter := match l.toList with | [.int (.ofNat k)] => .str s ⟨k⟩ | _ => .done  -- one form: an iterator
def turnAt (i : U) (name : String) (last : Cell (Array Value)) (l : Array Value) : Iter := match l.toList with | [.int n] => .enum (.iter name i) n last | _ => .done
noncomputable def pen (u : U) (a : Array Value) (w : Store) : Store := { w with lists := w.lists.at u a }
/-- The step in C: where a character stands, the number, the character, and both cells go on. -/
noncomputable def strides (c i : U) (s : String) (w : Store) : Value × Store := match (w.lists i).toList with
  | [.int (.ofNat k)] => if h : k < s.toList.length then (.tuple #[.int k, mkText (String.singleton s.toList[k])], pen c (spot (some (k + 1))) (pen i (spot (some (k + 1))) w)) else (.unbound, w)
  | _ => (.unbound, w)
/-- What `L` tells, and besides the two cells. -/
noncomputable def Turning (X : Facts) (names : Nat → U) (L : Life) (c i : U) (q : Option Nat) (n : Nat) (w : Store) : Prop := Tells X names ((L.list c (spot (some n))).list i (spot q)) w

theorem small_spot {X : Facts} {l d : U → Prop} (q : Option Nat) : ∀ v ∈ spot q, X.quiet l d v := by
  intro v m
  cases q with
  | none => simp [spot] at m
  | some k => simp only [spot, List.mem_toArray, List.mem_singleton] at m; subst m; exact .small rfl
/-- A list that is told has other items, all of them small: this is told then. -/
theorem told_pen {X : Facts} {names : Nat → U} {L : Life} {u : U} {a : Array Value} {w : Store} (b : Option Nat) (h : Tells X names (L.list u a) w) : Tells X names (L.list u (spot b)) (pen u (spot b) w) := by
  have same : w.lists = L.lists.at u a := h.1.1.1
  refine ⟨⟨⟨?_, h.1.1.2⟩, h.1.2⟩, ?_⟩
  · show w.lists.at u _ = L.lists.at u _
    rw [same, Heap.at_at]
  · obtain ⟨p, il, id, ix, calm, rest⟩ := h.2
    refine ⟨p, il, id, ix, ⟨fun v hv x m => ?_, calm.dicts, calm.excs⟩, rest⟩
    dsimp only [pen] at m
    by_cases e : v = u
    · rw [e, Heap.at_same] at m; exact small_spot b x m
    · rw [Heap.at_other _ _ e] at m; exact calm.lists v hv x m
theorem list_swap (L : Life) {c i : U} (ne : c ≠ i) (a b : Array Value) : (L.list c a).list i b = (L.list i b).list c a := by
  show ({ L with lists := (L.lists.at c a).at i b } : Life) = { L with lists := (L.lists.at i b).at c a }
  congr 1
  funext u
  by_cases e : u = c
  · subst e; rw [Heap.at_other _ _ ne, Heap.at_same, Heap.at_same]
  · by_cases f : u = i
    · subst f; rw [Heap.at_same, Heap.at_other _ _ e, Heap.at_same]
    · rw [Heap.at_other _ _ f, Heap.at_other _ _ e, Heap.at_other _ _ e, Heap.at_other _ _ f]

section
variable {X : Facts} {names : Nat → U} {L : Life} {c i : U} {q : Option Nat} {n : Nat} {w : Store}
theorem turning_text (q' : Option Nat) (h : Turning X names L c i q n w) : Turning X names L c i q' n (pen i (spot q') w) := told_pen q' h
theorem turning_count (ne : c ≠ i) (n' : Nat) (h : Turning X names L c i q n w) : Turning X names L c i q n' (pen c (spot (some n')) w) := by
  unfold Turning at *; rw [list_swap L ne] at *; exact told_pen (some n') h
theorem turning_i (h : Turning X names L c i q n w) : w.lists i = spot q := by rw [h.1.1.1]; exact Heap.at_same ..
theorem turning_c (ne : c ≠ i) (h : Turning X names L c i q n w) : w.lists c = spot (some n) := by
  rw [h.1.1.1]; show ((L.lists.at c _).at i _) c = _; rw [Heap.at_other _ _ ne, Heap.at_same]
end

/-- **`Counted` holds in the worlds of `Ground`**, for every `L`: the machine is `running`, whose laws are `Model.ground`. -/
theorem counted_ground (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (L : Life) (c i : U) (ne : c ≠ i) (name : String) (last : Cell (Array Value)) (s : String) :
    Any.Counted (running X names ve args).attending (running X names ve args).stackLow (strides c i s) (fun w => (turnAt i name last (w.lists c), w)) (fun w => (textAt s (w.lists i), w))
      (fun x => match x with | .enum _ (.ofNat n) _ => pen c (spot (some n)) | _ => id) (fun x => match x with | .str _ p => pen i (spot (some p.byteIdx)) | _ => pen i (spot none)) (fun w => ((#[.none, .none], true), w)) (fun _ => id)  -- one form: an iterator
      i name last s (Turning X names L c i) where
  quiet := fun q n w h => by have := h.1.1.2.2.2; show (w.alert || _) = false; rw [h.2.1.2.1]; exact decide_eq_false (by omega)
  quiet_keeps := fun _ _ _ h => h
  room := fun _ _ _ _ => rfl
  room_keeps := fun _ _ _ h => h
  quick := fun k w h => by
    have e : (w.lists i).toList = [.int (.ofNat k)] := by rw [turning_i h]; rfl
    unfold strides; rw [e]; simp only
    split
    · next lt => exact .inr ⟨lt, rfl, turning_count ne _ (turning_text _ h)⟩
    · exact .inl ⟨rfl, h⟩
  outer := fun q n w h => by show turnAt i name last (w.lists c) = _; rw [turning_c ne h]; rfl
  inner := fun k n w h => by show textAt s (w.lists i) = _; rw [turning_i h]; rfl
  moves := fun _ _ _ h => turning_text _ h
  counts := fun k _ _ h => turning_count ne (k + 1) h
  finish := fun _ h => turning_text _ h
  lends := fun _ _ _ h => h
  puts := fun _ _ _ h => h

/-- **And there is a world to begin with**, for any text: on one machine, the laws of `Ground`, those of `Counted`, those of the class `int` (the cell `names 2`, of which the facts tell nothing else), for the same `A`; the iterator stands at the first character,
no turn was given, 1023 objects can be made. -/
theorem counted_world (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) (none_ : X.classes (names 2) = none) (name : String) (last : Cell (Array Value)) (s : String) :
    ∃ (m : Machine Store Frame U) (k : Shop Store) (A : Life → Store → Prop) (step : Store → Value × Store) (own text : Store → Iter × Store) (setOwn setText : Iter → Store → Store) (lend : Store → (Array Value × Bool) × Store) (put : Array Value → Store → Store)
      (L : Life) (c i int : U) (cd : ClassData) (w : Store),
      (∃ i learn share b T Easy, Any.Ground m k i learn share b X T Easy A) ∧ cd.mcls = .unbound ∧ cd.native = false ∧
      (let P := fun q n => A ((L.list c (spot (some n))).list i (spot q))
       Any.Counted m.attending m.stackLow step own text setOwn setText lend put i name last s P ∧ (∀ q n, Any.IntClass k int cd (P q n)) ∧ L.isList c ∧ L.isList i ∧ L.left = 1023 ∧ P (some 0) 0 w) := by
  have ne : names 1 ≠ names 0 := fun e => by have := apart _ _ e; omega
  let L : Life := { lists := fun _ => #[], cells := fun _ => .empty, isList := fun u => u = names 1 ∨ u = names 0, isDict := fun _ => False, excs := fun _ => none, frames := fun _ => none, depth := 0, left := 1023 }
  let cd : ClassData := recorded (names 3) none
  have cls : (selling X names (names 2) cd (names 4) (names 5) 0).cls (names 2) = fun w => (cd, w) := by funext w; simp [selling]
  refine ⟨_, selling X names (names 2) cd (names 4) (names 5) 0, _, _, _, _, _, _, _, _, L, names 1, names 0, names 2, cd,
    { lists := Heap.at (Heap.at (fun _ => #[]) (names 1) (spot (some 0))) (names 0) (spot (some 0)), cells := fun _ => .empty, held := fun _ => .none, vars := fun _ => Vars.of #[], made := 2, frames := 0, depth := 0, pending := .none, handled := .none,
      excs := fun _ => none, ticks := 0, alert := false }, ⟨_, _, _, _, _, _, ground_selling names apart X ve args (names 2) cd (names 4) (names 5) 0 none_⟩, rfl, rfl, counted_ground names X ve args L (names 1) (names 0) ne name last s,
    fun q n => ⟨fun _ _ => by rw [cls], by rw [cls]; exact fun _ h => h⟩, .inl rfl, .inr rfl, rfl, ?_⟩
  have name_ (u : U) (h : u = names 1 ∨ u = names 0) : ∃ i, i < 2 ∧ u = names i := h.elim (fun h => ⟨1, by omega, h⟩) fun h => ⟨0, by omega, h⟩
  have quiet (u : U) (h : u = names 1 ∨ u = names 0) (v : Value) (m : v ∈ (Heap.at (Heap.at (fun _ => #[]) (names 1) (spot (some 0))) (names 0) (spot (some 0))) u) : X.quiet (fun u => u = names 1 ∨ u = names 0) (fun _ => False) v := by
    rcases h with rfl | rfl
    · rw [Heap.at_other _ _ ne, Heap.at_same] at m; exact small_spot _ v m
    · rw [Heap.at_same] at m; exact small_spot _ v m
  exact ⟨⟨⟨rfl, fun _ h => h.elim, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h), fun u h => name_ u (h.elim id (·.elim False.elim fun h => absurd rfl h)), fun _ h => h.elim, fun _ _ h => nomatch h⟩,
    ⟨rfl, rfl, rfl, .inl rfl⟩, (fun u => u = names 1 ∨ u = names 0), (fun _ => False), fun _ => False, ⟨quiet, fun _ h => h.elim, fun _ _ h => h.elim⟩, ⟨fun _ h => h, fun _ h => h, fun _ h => absurd rfl h⟩, fun u h => name_ u (h.elim id (·.elim False.elim False.elim)),
    fun _ _ h => (nomatch h), fun _ h => h.elim, nofun, nofun, nofun⟩
end Model
end LeanPython.VM.Kernel
