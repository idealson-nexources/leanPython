-- What functions written in C mean, said with lists: the reference of their types (`Fast.lean`), and of the tests (`LeanPythonTest/Texts.lean`). Nothing here runs in the interpreter.
set_option autoImplicit false

namespace LeanPython.VM.Ref

/-- Bytes that the first `i` characters take. -/
def offs (l : List Char) (i : Nat) : Nat := ((l.take i).map Char.utf8Size).sum
/-- The characters from `i` to `j`. -/
def part (s : String) (i j : Nat) : String := String.ofList ((s.toList.take j).drop i)
/-- `a` is the offset of the character `i` of `s`, or of its end. -/
def IsOffset (s : String) (i : Nat) (a : USize) : Prop := i ≤ s.toList.length ∧ a.toNat = offs s.toList i
/-- How many characters begin before the offset `a`. -/
def index : List Char → Nat → Nat
  | [], _ => 0
  | c :: l, a => if a = 0 then 0 else index l (a - c.utf8Size) + 1

theorem index_offs (l : List Char) (i : Nat) (h : i ≤ l.length) : index l (offs l i) = i := by
  induction l generalizing i with
  | nil => simp_all [index]
  | cons c l ih =>
    cases i with
    | zero => simp [index, offs]
    | succ i =>
      have hp := Char.utf8Size_pos c
      have e : offs (c :: l) (i + 1) = c.utf8Size + offs l i := by simp [offs]
      have ne : c.utf8Size + offs l i ≠ 0 := by omega
      rw [e, index, ite_eq_right ne, Nat.add_sub_cancel_left, ih i (by simpa using h)]

/-- What `textCut` gives, said with lists of characters. -/
def cut (s : String) (lo hi : USize) : String := part s (index s.toList lo.toNat) (index s.toList hi.toNat)
theorem cut_eq (s : String) (lo hi : USize) (i j : Nat) (a : IsOffset s i lo) (b : IsOffset s j hi) : cut s lo hi = part s i j := by
  rw [cut, a.2, b.2, index_offs _ _ a.1, index_offs _ _ b.1]

/-- The text has a size that a machine can have, with one byte after it. For Lean a text may be longer; one that is in memory is not (`docs/runtime.md`). -/
def Fits (s : String) : Prop := s.utf8ByteSize + 1 < USize.size
theorem Fits.lt {s : String} (f : Fits s) : s.utf8ByteSize < USize.size := Nat.lt_of_succ_lt f

theorem offs_all (l : List Char) (i : Nat) (h : l.length ≤ i) : offs l i = (l.map Char.utf8Size).sum := by rw [offs, List.take_of_length_le h]
theorem size_eq (s : String) : s.utf8ByteSize = (s.toList.map Char.utf8Size).sum := by
  have h : ∀ l : List Char, (String.ofList l).utf8ByteSize = (l.map Char.utf8Size).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      have e : String.ofList (c :: l) = String.singleton c ++ String.ofList l := by
        apply String.toList_inj.mp; simp
      rw [e, String.utf8ByteSize_append, String.utf8ByteSize_singleton, ih]; simp
  have := h s.toList
  rwa [String.ofList_toList] at this
theorem offs_mono (l : List Char) (i j : Nat) (h : i ≤ j) : offs l i ≤ offs l j := by
  induction l generalizing i j with
  | nil => simp [offs]
  | cons c l ih =>
    cases i with
    | zero => simp [offs]
    | succ i => cases j with
      | zero => omega
      | succ j => have := ih i j (by omega); simp only [offs, List.take_succ_cons, List.map_cons, List.sum_cons] at *; omega
theorem offs_le (s : String) (i : Nat) : offs s.toList i ≤ s.utf8ByteSize := by
  rw [size_eq, ← offs_all s.toList (max i s.toList.length) (by omega)]
  exact offs_mono _ _ _ (by omega)
theorem toNat_toUSize {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := by
  simpa using Nat.mod_eq_of_lt h
/-- The offset that the reference gives is the one of the character. -/
theorem isOffset {s : String} (f : Fits s) {i : Nat} (h : i ≤ s.toList.length) : IsOffset s i (offs s.toList i).toUSize :=
  ⟨h, toNat_toUSize (Nat.lt_of_le_of_lt (offs_le s i) f.lt)⟩
theorem isOffset_zero (s : String) : IsOffset s 0 0 := ⟨by omega, by simp [offs]⟩
theorem isOffset_end {s : String} (f : Fits s) : IsOffset s s.length s.utf8ByteSize.toUSize := by
  refine ⟨Nat.le_of_eq String.length_toList.symm, ?_⟩
  rw [toNat_toUSize f.lt, size_eq, offs_all _ _ (Nat.le_of_eq String.length_toList)]
/-- In a text that has as many bytes as characters, each character has one. -/
theorem offs_ascii (l : List Char) (h : (l.map Char.utf8Size).sum = l.length) (i : Nat) (hi : i ≤ l.length) : offs l i = i := by
  have ge : ∀ l : List Char, l.length ≤ (l.map Char.utf8Size).sum := by
    intro l; induction l with
    | nil => simp
    | cons c l ih => have := Char.utf8Size_pos c; simp; omega
  induction l generalizing i with
  | nil => simp at hi; simp [offs, hi]
  | cons c l ih =>
    have a := ge l; have b := Char.utf8Size_pos c
    simp at h
    cases i with
    | zero => simp [offs]
    | succ i =>
      have := ih (by omega) i (by simpa using hi)
      simp only [offs, List.take_succ_cons, List.map_cons, List.sum_cons] at *; omega
theorem isOffset_ascii {s : String} (f : Fits s) (h : s.length = s.utf8ByteSize) {i : Nat} (hi : i ≤ s.length) : IsOffset s i i.toUSize := by
  rw [← String.length_toList] at hi h
  have := hi; refine ⟨hi, ?_⟩
  unfold Fits at f
  rw [toNat_toUSize (by omega), offs_ascii _ (by rw [← size_eq, ← h]) _ hi]
theorem length_le (s : String) : s.length ≤ s.utf8ByteSize := by
  have ge : ∀ l : List Char, l.length ≤ (l.map Char.utf8Size).sum := by
    intro l; induction l with
    | nil => simp
    | cons c l ih => have := Char.utf8Size_pos c; simp; omega
  rw [size_eq, ← String.length_toList]; exact ge s.toList

/-- The characters from `i` to `j`. -/
def slice (s : String) (i j : Nat) : List Char := (s.toList.take j).drop i
/-- Does `p` stand at the character `i`, and end at `j` or before? -/
def begins (s p : String) (i j : Nat) : Bool := i ≤ j && p.toList.isPrefixOf (slice s i j)
/-- Does `p` end at the character `j`, and begin at `i` or after? -/
def ends (s p : String) (i j : Nat) : Bool := i ≤ j && p.toList.isSuffixOf (slice s i j)
/-- The first character from `i` on where `p` stands, that ends at `j` or before. -/
def find (s p : String) (i j : Nat) : Option Nat := (List.range (j + 1)).find? fun k => i ≤ k && begins s p k j
/-- The last one. -/
def rfind (s p : String) (i j : Nat) : Option Nat := (List.range (j + 1)).reverse.find? fun k => i ≤ k && begins s p k j

theorem find_le {s p : String} {i j k : Nat} (h : find s p i j = some k) : i ≤ k ∧ k ≤ j := by
  have a := List.find?_some h; have b := List.mem_of_find?_eq_some h
  simp at a b; omega
theorem rfind_le {s p : String} {i j k : Nat} (h : rfind s p i j = some k) : i ≤ k ∧ k ≤ j := by
  have a := List.find?_some h; have b := List.mem_of_find?_eq_some h
  simp at a b; omega

/-- What a search in bytes gives for the character that was found: its offset, or the largest number. -/
def Found (s : String) (k : Option Nat) (r : USize) : Prop := match k with
  | none => r = 0 - 1
  | some k => IsOffset s k r
theorem IsOffset.ne {s : String} (f : Fits s) {i : Nat} {a : USize} (h : IsOffset s i a) : a ≠ 0 - 1 := by
  intro e
  have l := offs_le s i
  have t : (0 - 1 : USize).toNat = USize.size - 1 := by
    rcases USize.size_eq with q | q <;> simp [q]
  rw [← h.2, e, t] at l
  unfold Fits at f; omega
theorem Found.cases {s : String} (f : Fits s) {k : Option Nat} {r : USize} (g : Found s k r) :
    (r = 0 - 1 ∧ k = none) ∨ ∃ i, k = some i ∧ IsOffset s i r ∧ r ≠ 0 - 1 := by
  cases k with
  | none => exact .inl ⟨g, rfl⟩
  | some k => exact .inr ⟨k, rfl, g, IsOffset.ne f g⟩
theorem IsOffset.idx {s : String} {i : Nat} {a : USize} (h : IsOffset s i a) : index s.toList a.toNat = i := by rw [h.2, index_offs _ _ h.1]
theorem IsOffset.le {s : String} {i j : Nat} {a b : USize} (h : IsOffset s i a) (g : IsOffset s j b) (l : b < a) : j < i := by
  apply Nat.lt_of_not_le; intro q
  have m := offs_mono s.toList i j q
  rw [← h.2, ← g.2] at m
  exact absurd l (USize.not_lt.mpr (USize.le_iff_toNat_le.mpr m))

/-- The places of `p` from the character `i` on, that end at `j` or before, each after the end of the one before it; at most `n` of them. -/
def places (s p : String) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, i, j => match find s p i j with
    | none => []
    | some k => k :: places s p n (k + p.length) j
/-- What stands between places of `m` characters: from `i` to the first, from the end of one to the next, and what is left up to `j`. -/
def between (s : String) (m j : Nat) : List Nat → Nat → List String
  | [], i => [part s i j]
  | k :: l, i => part s i k :: between s m j l (k + m)
/-- `s.count(p, i, j)` for a `p` that is not empty: `j - i + 1` places are more than there can be (`places_all`). -/
def occurrences (s p : String) (i j : Nat) : Nat := (places s p (j - i + 1) i j).length
/-- `s.split(p, n)` -/
def split (s p : String) (n : Nat) : List String := between s p.length s.length (places s p n 0 s.length) 0

theorem find_begins {s p : String} {i j k : Nat} (h : find s p i j = some k) : begins s p k j = true := by
  have a := List.find?_some h; simp at a; exact a.2
/-- Where `p` stands, it takes its characters and its bytes. -/
theorem begins_spec {s p : String} {k j : Nat} (h : begins s p k j = true) : k + p.length ≤ j ∧ p.toList = (s.toList.drop k).take p.length := by
  simp only [begins, slice, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at h
  have e := List.prefix_iff_eq_take.mp h.2
  have l := h.2.length_le
  rw [String.length_toList] at e l
  rw [List.drop_take] at e l
  rw [List.length_take] at l
  refine ⟨by omega, ?_⟩
  rw [e, List.take_take, Nat.min_eq_left (by omega)]
theorem offs_add (l : List Char) (k m : Nat) : offs l (k + m) = offs l k + ((l.drop k |>.take m).map Char.utf8Size).sum := by
  simp [offs, List.take_add]
theorem IsOffset.after {s p : String} (f : Fits s) {k j : Nat} {r : USize} (h : IsOffset s k r) (b : begins s p k j = true) (l : j ≤ s.length) :
    IsOffset s (k + p.length) (r + p.utf8ByteSize.toUSize) := by
  obtain ⟨le, e⟩ := begins_spec b
  have q : offs s.toList (k + p.length) = offs s.toList k + p.utf8ByteSize := by rw [offs_add, ← e, ← size_eq]
  have m := offs_le s (k + p.length)
  have g := f.lt
  refine ⟨by rw [String.length_toList]; omega, ?_⟩
  rw [USize.toNat_add, h.2, toNat_toUSize (by omega), q]
  exact Nat.mod_eq_of_lt (show _ < USize.size by omega)
/-- More than `j - i` places of what is not empty cannot be. -/
theorem places_all {s p : String} (ne : 0 < p.length) (j n m i : Nat) (h : j - i < n) (g : j - i < m) : places s p n i j = places s p m i j := by
  induction n generalizing m i with
  | zero => omega
  | succ n ih => cases m with
    | zero => omega
    | succ m =>
      simp only [places]
      cases w : find s p i j with
      | none => rfl
      | some k =>
        have a := find_le w; have b := (begins_spec (find_begins w)).1
        simp only [List.cons.injEq, true_and]; exact ih m _ (by omega) (by omega)

-- Witnesses: with these, what the types in `Fast.lean` say can be true.
def forth (s : String) (a n : USize) : USize := (offs s.toList (min (index s.toList a.toNat + n.toNat) s.length)).toUSize
theorem forth_ok {s : String} (f : Fits s) {i : Nat} {a : USize} (n : USize) (h : IsOffset s i a) : IsOffset s (min (i + n.toNat) s.length) (forth s a n) := by
  rw [forth, h.idx]; exact isOffset f (by rw [String.length_toList]; omega)
def back (s : String) (a n : USize) : USize := (offs s.toList (index s.toList a.toNat - n.toNat)).toUSize
theorem back_ok {s : String} (f : Fits s) {i : Nat} {a : USize} (n : USize) (h : IsOffset s i a) : IsOffset s (i - n.toNat) (back s a n) := by
  rw [back, h.idx]; exact isOffset f (by have := h.1; omega)
def count (s : String) (lo hi : USize) : USize := (index s.toList hi.toNat - index s.toList lo.toNat).toUSize
theorem count_ok {s : String} (f : Fits s) {i j : Nat} {a b : USize} (h : IsOffset s i a) (g : IsOffset s j b) : (count s a b).toNat = j - i := by
  rw [count, h.idx, g.idx]
  have := g.1; have := length_le s; have := f.lt
  rw [String.length_toList] at *
  exact toNat_toUSize (by omega)
def beginsAt (s p : String) (lo hi : USize) : Bool := lo ≤ hi && begins s p (index s.toList lo.toNat) (index s.toList hi.toNat)
theorem beginsAt_ok {s p : String} {i j : Nat} {a b : USize} (h : IsOffset s i a) (g : IsOffset s j b) : beginsAt s p a b = begins s p i j := by
  rw [beginsAt, h.idx, g.idx]
  by_cases l : a ≤ b
  · simp [l]
  · have := h.le g (USize.not_le.mp l); simp [l, begins]; omega
def endsAt (s p : String) (lo hi : USize) : Bool := lo ≤ hi && ends s p (index s.toList lo.toNat) (index s.toList hi.toNat)
theorem endsAt_ok {s p : String} {i j : Nat} {a b : USize} (h : IsOffset s i a) (g : IsOffset s j b) : endsAt s p a b = ends s p i j := by
  rw [endsAt, h.idx, g.idx]
  by_cases l : a ≤ b
  · simp [l]
  · have := h.le g (USize.not_le.mp l); simp [l, ends]; omega
/-- The offset of a character that was found. -/
def offer (s : String) (k : Option Nat) : USize := match k with | none => 0 - 1 | some k => (offs s.toList k).toUSize
theorem offer_ok {s : String} (f : Fits s) (k : Option Nat) (h : ∀ i, k = some i → i ≤ s.toList.length) : Found s k (offer s k) := by
  cases k with
  | none => rfl
  | some k => exact isOffset f (h k rfl)
def findAt (s p : String) (lo hi : USize) : USize := offer s (find s p (index s.toList lo.toNat) (index s.toList hi.toNat))
theorem findAt_ok {s p : String} (f : Fits s) {i j : Nat} {a b : USize} (h : IsOffset s i a) (g : IsOffset s j b) : Found s (find s p i j) (findAt s p a b) := by
  rw [findAt, h.idx, g.idx]; exact offer_ok f _ fun k e => Nat.le_trans (find_le e).2 g.1
def rfindAt (s p : String) (lo hi : USize) : USize := offer s (rfind s p (index s.toList lo.toNat) (index s.toList hi.toNat))
theorem rfindAt_ok {s p : String} (f : Fits s) {i j : Nat} {a b : USize} (h : IsOffset s i a) (g : IsOffset s j b) : Found s (rfind s p i j) (rfindAt s p a b) := by
  rw [rfindAt, h.idx, g.idx]; exact offer_ok f _ fun k e => Nat.le_trans (rfind_le e).2 g.1
-- A byte of the UTF-8 of a text
/-- `s`, `n` times: what `repText` gives. -/
def rep (s : String) (n : Nat) : String := String.ofList (List.replicate n s.toList).flatten
/-- Is the byte `b` in the UTF-8 of the text? -/
def hasByte (s : String) (b : UInt8) : Bool := s.toList.any fun c => (String.utf8EncodeChar c).contains b

/-- The byte F4 is in the characters from U+100000 on. -/
theorem hasByte_f4 {c : Char} (h : 0x100000 ≤ c.toNat) : (String.utf8EncodeChar c).contains 0xF4 = true := by
  have v : c.val.toNat < 0x110000 := by
    have := c.valid; simp only [UInt32.isValidChar, Nat.isValidChar] at this; omega
  have h' : 0x100000 ≤ c.val.toNat := h
  unfold String.utf8EncodeChar
  simp only []
  generalize c.val.toNat = n at *
  have e : n / 262144 % 8 = 4 := by omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e]
  rfl

theorem ofNat_beq {n : Nat} (h : 128 ≤ n) (g : n < 256) (b : UInt8) (l : b.toNat < 128) : (b == UInt8.ofNat n) = false := by
  rw [beq_eq_false_iff_ne]; intro e; subst e
  simp only [UInt8.toNat_ofNat'] at l; omega

/-- A byte under 128 is that character, and in no other. -/
theorem hasByte_ascii (c : Char) (b : UInt8) (l : b.toNat < 128) : (String.utf8EncodeChar c).contains b = (c.val.toNat == b.toNat) := by
  unfold String.utf8EncodeChar
  simp only []
  generalize c.val.toNat = n
  have N := fun n h g => ofNat_beq (n := n) h g b l
  by_cases h : n ≤ 127
  · rw [ite_eq_left h]
    simp only [List.contains_cons, List.contains_nil, Bool.or_false]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    constructor
    · intro e; rw [e, UInt8.toNat_ofNat']; omega
    · intro e; rw [e, UInt8.ofNat_toNat]
  · have t : (n == b.toNat) = false := by rw [beq_eq_false_iff_ne]; omega
    rw [ite_eq_right h, t]
    split
    · simp only [List.contains_cons, List.contains_nil, Bool.or_false, N (n / 64 % 32 + 192) (by omega) (by omega), N (n % 64 + 128) (by omega) (by omega)]
    · split
      · simp only [List.contains_cons, List.contains_nil, Bool.or_false, N (n / 4096 % 16 + 224) (by omega) (by omega), N (n / 64 % 64 + 128) (by omega) (by omega), N (n % 64 + 128) (by omega) (by omega)]
      · simp only [List.contains_cons, List.contains_nil, Bool.or_false, N (n / 262144 % 8 + 240) (by omega) (by omega), N (n / 4096 % 64 + 128) (by omega) (by omega), N (n / 64 % 64 + 128) (by omega) (by omega), N (n % 64 + 128) (by omega) (by omega)]

end LeanPython.VM.Ref
