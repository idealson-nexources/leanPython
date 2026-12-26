/- A text cut at a character of ASCII, for the tables that are made from texts when the interpreter starts. -/
set_option autoImplicit false

namespace LeanPython.VM

private def byteAt (s : @& String) (i : Nat) : UInt8 := if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0
/-- What `s.splitOn` gives for the character `c`, below 128: such a byte is never a part of another character. Byte by byte from the end, so that the list is made in order. -/
def pieces (s : String) (c : UInt8) : List String := go s.utf8ByteSize s.utf8ByteSize []
where go : Nat → Nat → List String → List String
  | 0, e, out => String.Pos.Raw.extract s ⟨0⟩ ⟨e⟩ :: out
  | i + 1, e, out => if byteAt s i == c then go i i (String.Pos.Raw.extract s ⟨i + 1⟩ ⟨e⟩ :: out) else go i e out
/-- The text before the last `c`, if there is one. -/
def beforeLast (s : String) (c : UInt8) : Option String := go s.utf8ByteSize
where go : Nat → Option String
  | 0 => none
  | i + 1 => if byteAt s i == c then some (String.Pos.Raw.extract s ⟨0⟩ ⟨i⟩) else go i

end LeanPython.VM
