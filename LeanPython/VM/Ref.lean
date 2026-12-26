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
end LeanPython.VM.Ref
