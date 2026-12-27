/-
How a text of Python, a list of code points of which some may be surrogates, is written as a `String` of Lean, whose characters exclude them.

- A surrogate stands at a private character, U+D800 to U+DFFF at U+10F000 to U+10F7FF.
- A character of that block that the program really has, or U+10F800, is written as two: U+10F800, then itself.
- All other characters stand for themselves.

So each list of code points has one spelling (`points_spell`, `spell_inj`), and the spelling of two texts one after the other is that of both (`spell_append`): what
joins, compares or keeps texts needs to know nothing of this. What counts characters does, for one of them may take two: such a text is a `Value.wide`,
never a `Value.str`.
-/
set_option autoImplicit false

namespace LeanPython.VM

/-- Where U+D800 stands. -/
def surrBase : Nat := 0x10F000
/-- What comes before a character that is reserved, and stands for itself. -/
def escN : Nat := 0x10F800
def escC : Char := Char.ofNat 0x10F800

/-- The code point of a character that `escC` does not precede. -/
def ordC (c : Char) : Nat := let n := c.toNat; if surrBase ≤ n && n < escN then n - surrBase + 0xD800 else n
/-- The character that a surrogate stands at, or the character itself. -/
def chrN (n : Nat) : Char := if 0xD800 ≤ n && n < 0xE000 then Char.ofNat (n - 0xD800 + surrBase) else Char.ofNat n
def isSurr (c : Char) : Bool := surrBase ≤ c.toNat && c.toNat < escN
def isSurrN (n : Nat) : Bool := 0xD800 ≤ n && n < 0xE000
/-- Must this code point be written as two characters? -/
def reserved (n : Nat) : Bool := surrBase ≤ n && n ≤ escN

/-- `s` and one more code point. -/
def pushN (s : String) (n : Nat) : String := if reserved n then (s.push escC).push (Char.ofNat n) else s.push (chrN n)
/-- The text of one code point. -/
def strN (n : Nat) : String := pushN "" n
def spell (l : List Nat) : String := l.foldl pushN ""

/-- One character read: the code points so far, and whether the last character was `escC`. -/
def pointStep (st : Array Nat × Bool) (c : Char) : Array Nat × Bool :=
  if st.2 then (st.1.push c.toNat, false) else if c.toNat == escN then (st.1, true) else (st.1.push (ordC c), false)
/-- The code points of a text. -/
def points (s : String) : Array Nat := (s.foldl pointStep (#[], false)).1

/-- Is it a character that a `String` holds for a surrogate, or twice? -/
def isReserved (c : Char) : Bool := surrBase ≤ c.toNat && c.toNat ≤ escN
/-- The first `n` code points. -/
def cutP (s : String) (n : Nat) : String := spell ((points s).toList.take n)
/-- One text for each code point. -/
def units (s : String) : Array String := (points s).map strN
/-- The spelling of a text whose characters all stand for themselves. -/
def spellRaw (s : String) : String := s.foldl (fun o c => pushN o c.toNat) ""

/-- For what goes through a text character by character: each character written as two is put in the block that begins at `b`, which no text at hand uses. -/
def swapOut (b : Nat) (s : String) : String :=
  (s.foldl (fun (o, e) c => if e then (o.push (Char.ofNat (b + (c.toNat - surrBase))), false) else if c.toNat == escN then (o, true) else (o.push c, false)) ("", false)).1
/-- The way back. -/
def swapIn (b : Nat) (s : String) : String :=
  s.foldl (fun o c => if b ≤ c.toNat && c.toNat ≤ b + 0x800 then (o.push escC).push (Char.ofNat (c.toNat - b + surrBase)) else o.push c) ""
/-- Blocks of private characters, of the same sort for all that Python asks about a character. -/
def blocks : List Nat := (List.range 29).map fun k => 0x100000 + 0x801 * k
/-- A block that none of these texts uses. -/
def freeBlock (l : Array String) : Option Nat := blocks.find? fun b => l.all fun s => !s.any fun c => b ≤ c.toNat && c.toNat ≤ b + 0x800

/-! What is proved of these functions, which are those that run. -/

theorem ofNat_toNat {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp only [Char.ofNat, h, dite_true, Char.toNat, Char.ofNatAux]
  rfl

/-- A code point as Python has them. -/
def IsPoint (n : Nat) : Prop := n < 0x110000

theorem step_push (n : Nat) (h : IsPoint n) (a : Array Nat) :
    (pushN "" n).toList.foldl pointStep (a, false) = (a.push n, false) := by
  unfold IsPoint at h
  by_cases r : reserved n
  · have q : surrBase ≤ n ∧ n ≤ escN := by simpa [reserved] using r
    have v : n.isValidChar := by simp only [surrBase, escN] at q; simp only [Nat.isValidChar]; omega
    have e : escC.toNat = escN := ofNat_toNat (by simp only [Nat.isValidChar]; omega)
    simp [pushN, r, pointStep, e, ofNat_toNat v]
  · by_cases s : 0xD800 ≤ n ∧ n < 0xE000
    · have v : (n - 0xD800 + surrBase).isValidChar := by simp only [Nat.isValidChar, surrBase]; omega
      have c : chrN n = Char.ofNat (n - 0xD800 + surrBase) := by simp [chrN, s]
      have t : (chrN n).toNat = n - 0xD800 + surrBase := by rw [c, ofNat_toNat v]
      have o : ordC (chrN n) = n := by simp only [ordC, t, surrBase, escN, Bool.and_eq_true, decide_eq_true_eq]; split <;> omega
      have k : ¬ (n - 0xD800 + surrBase = escN) := by simp [surrBase, escN]; omega
      simp [pushN, r, pointStep, o, t, k]
    · have v : n.isValidChar := by simp only [Nat.isValidChar]; omega
      have c : chrN n = Char.ofNat n := by simp only [chrN, Bool.and_eq_true, decide_eq_true_eq, s, ite_false]
      have t : (chrN n).toNat = n := by rw [c, ofNat_toNat v]
      have q : ¬ (surrBase ≤ n ∧ n ≤ escN) := by simpa [reserved] using r
      have k : ¬ (n = escN) := by simp [surrBase, escN] at q ⊢; omega
      have o : ordC (chrN n) = n := by simp only [ordC, t, surrBase, escN, Bool.and_eq_true, decide_eq_true_eq]; simp only [surrBase, escN] at q; split <;> omega
      simp [pushN, r, pointStep, o, t, k]

theorem pushN_toList (s : String) (n : Nat) : (pushN s n).toList = s.toList ++ (pushN "" n).toList := by
  unfold pushN; split <;> simp

theorem foldl_pushN (l : List Nat) (s : String) : (l.foldl pushN s).toList = s.toList ++ (l.flatMap fun n => (pushN "" n).toList) := by
  induction l generalizing s with
  | nil => simp
  | cons n l ih => simp [ih, pushN_toList s n]

theorem spell_toList (l : List Nat) : (spell l).toList = l.flatMap fun n => (pushN "" n).toList := by simp [spell, foldl_pushN]

/-- The spelling of two texts one after the other is that of both. -/
theorem spell_append (a b : List Nat) : spell (a ++ b) = spell a ++ spell b := by
  apply String.toList_inj.mp; simp [spell_toList]

theorem steps (l : List Nat) (h : ∀ n ∈ l, IsPoint n) (a : Array Nat) :
    (l.flatMap fun n => (pushN "" n).toList).foldl pointStep (a, false) = (a ++ l.toArray, false) := by
  induction l generalizing a with
  | nil => simp
  | cons n l ih =>
    simp only [List.flatMap_cons, List.foldl_append]
    rw [step_push n (h n (by simp)), ih (fun m k => h m (by simp [k]))]
    simp

/-- Reading what was spelled gives it back. -/
theorem points_spell (l : List Nat) (h : ∀ n ∈ l, IsPoint n) : points (spell l) = l.toArray := by
  simp [points, String.foldl_eq_foldl_toList, spell_toList, steps l h]

/-- Two texts that are spelled alike are the same. -/
theorem spell_inj (a b : List Nat) (ha : ∀ n ∈ a, IsPoint n) (hb : ∀ n ∈ b, IsPoint n) (h : spell a = spell b) : a = b := by
  have := congrArg points h
  rw [points_spell a ha, points_spell b hb] at this
  simpa using this

-- Of a text where nothing is written as two characters, for what looks for the mark first (`Fast.lean`).
theorem any_list (s : String) (p : Char → Bool) : s.any p = s.toList.any p := by
  simp [String.any]
/-- Reading a text without `escC`: one code point for each character. -/
theorem foldl_points (l : List Char) (h : l.any (· == escC) = false) (a : Array Nat) : l.foldl pointStep (a, false) = (a ++ (l.map ordC).toArray, false) := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have ne : ¬ c.toNat = escN := by
      intro e; apply h.1; apply Char.toNat_inj.mp; rw [e]; exact (ofNat_toNat (n := 0x10F800) (by simp only [Nat.isValidChar]; omega)).symm
    simp only [List.foldl_cons, pointStep, Bool.false_eq_true, ite_false, beq_iff_eq, ne]
    rw [ih h.2]; simp
theorem points_plain (s : String) (h : s.any (· == escC) = false) : points s = (s.toList.map ordC).toArray := by
  rw [any_list] at h
  simp [points, String.foldl_eq_foldl_toList, foldl_points _ h]
/-- To add the code point of a character is to add the character. -/
theorem pushN_ordC (s : String) (c : Char) (h : c ≠ escC) : pushN s (ordC c) = s.push c := by
  have v := c.valid
  have n : c.toNat ≠ escN := fun e => h (by rw [escC, show (0x10F800 : Nat) = c.toNat from e.symm, Char.ofNat_toNat])
  have v : c.toNat.isValidChar := v
  simp only [Nat.isValidChar, escN] at v n
  have o : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  unfold pushN ordC chrN reserved surrBase escN
  by_cases k : 0x10F000 ≤ c.toNat ∧ c.toNat < 0x10F800
  · have r : ¬ (0x10F000 ≤ c.toNat - 0x10F000 + 0xD800) := by omega
    have a : 0xD800 ≤ c.toNat - 0x10F000 + 0xD800 ∧ c.toNat - 0x10F000 + 0xD800 < 0xE000 := by omega
    have b : c.toNat - 0x10F000 + 0xD800 - 0xD800 + 0x10F000 = c.toNat := by omega
    simp [k, r, a, b, o]
  · have r : ¬ (0x10F000 ≤ c.toNat ∧ c.toNat ≤ 0x10F800) := by omega
    have a : ¬ (0xD800 ≤ c.toNat ∧ c.toNat < 0xE000) := by omega
    simp [k, r, a, o]
/-- A text without a reserved character is its own spelling. -/
theorem spellRaw_plain (s : String) (h : s.any isReserved = false) : spellRaw s = s := by
  rw [any_list] at h
  apply String.toList_inj.mp
  rw [spellRaw, String.foldl_eq_foldl_toList]
  have : ∀ (l : List Char) (o : String), l.any isReserved = false → (l.foldl (fun o c => pushN o c.toNat) o).toList = o.toList ++ l := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro o h
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      have r : reserved c.toNat = false := h.1
      have v := c.valid
      have k : chrN c.toNat = c := by
        have : ¬ (0xD800 ≤ c.toNat ∧ c.toNat < 0xE000) := by
          have : c.toNat = c.val.toNat := rfl
          simp only [UInt32.isValidChar, Nat.isValidChar] at v; omega
        simp only [chrN, Bool.and_eq_true, decide_eq_true_eq, this, ite_false, Char.ofNat_toNat]
      rw [List.foldl_cons, ih _ h.2, pushN, r]; simp [k]
  simpa using this s.toList "" h

/-- Without a reserved character, the code points are the characters. -/
theorem points_raw (s : String) (h : s.any isReserved = false) : (points s).toList = s.toList.map Char.toNat := by
  rw [any_list] at h
  have n : ∀ c ∈ s.toList, ¬ (surrBase ≤ c.toNat ∧ c.toNat ≤ escN) := fun c m k =>
    List.any_eq_false.mp h c m (by simpa [isReserved] using k)
  have e : s.any (· == escC) = false := by
    rw [any_list, List.any_eq_false]
    intro c m k; rw [beq_iff_eq] at k; subst k; exact n _ m (by decide)
  rw [points_plain s e]
  apply List.map_congr_left
  intro c m
  have := n c m
  have : ¬ (surrBase ≤ c.toNat ∧ c.toNat < escN) := by omega
  simp [ordC, this]
/-- Texts as lists of characters are in the order of the lists of their numbers. -/
theorem lt_map (a b : List Char) : a < b ↔ a.map Char.toNat < b.map Char.toNat := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      simp only [List.map_cons, List.cons_lt_cons_iff, ih b, Char.toNat_inj]
      exact Iff.rfl

end LeanPython.VM
