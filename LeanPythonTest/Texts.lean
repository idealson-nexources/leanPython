import LeanPython.VM.Fast
-- What C does with texts is what `VM/Ref.lean` says, which the types of `VM/Fast.lean` believe
set_option autoImplicit false
open LeanPython.VM

/-- Characters of 1, 2, 3 and 4 bytes, the first and the last of each length, and what begins as another one does. -/
def texts : List String :=
  let few := ['\x00', 'a', '\x7f', '\u0080', 'é', '\u07ff', '\u0800', '日', '\uffff', Char.ofNat 0x10000, '😀', Char.ofNat 0x10ffff]
  ["", "a", "é", "日", "😀", "abc", "\x00\x00", String.ofList few, String.ofList few.reverse]
    ++ few.map (fun c => String.ofList (List.replicate 9 c ++ ['x'] ++ List.replicate 8 c))
    ++ [String.ofList ((List.range 70).map fun i => few[i * i % 12]!)]

/-- `f` for each part of each text: the text, two numbers of characters, and their offsets. -/
def allParts (f : String → Nat → Nat → USize → USize → Bool) : Bool := texts.all fun s =>
  let n := s.toList.length
  let at_ := ((List.range (n + 1)).map fun i => (Ref.offs s.toList i).toUSize).toArray
  (List.range (n + 1)).all fun i => (List.range (n + 1 - i)).all fun d => f s i (i + d) at_[i]! at_[i + d]!

-- also the length that Lean keeps beside the text, which `==` does not look at
#guard allParts fun s i j a b => let r := textCut s a b (j - i).toUSize; r == Ref.part s i j && r.length == j - i
