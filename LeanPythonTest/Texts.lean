import LeanPython.VM.Text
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
#guard allParts fun s i j a b =>
  (charsIn s a b).toNat == j - i && charsForth s a (j - i).toUSize == b && charsForth s b 1000 == s.utf8ByteSize.toUSize
    && charsBack s b (j - i).toUSize == a && charsBack s a 1000 == 0
#guard texts.all fun s => let t := charPlaces s; (List.range s.length).all fun i => placeIn s t i.toUSize == (Ref.offs s.toList i).toUSize

/-- What to look for: parts of the texts, what begins or ends as one does, and nothing. -/
def pieces : List String := ["", "a", "x", "é", "日", "\x00", "éé", "日日日", "😀x", "xé", "aé日", String.ofList (List.replicate 7 '日'), String.ofList (List.replicate 9 'a'), "no"]
#guard pieces.all fun p => allParts fun s i j a b =>
  textBegins s p a b == Ref.begins s p i j && textEnds s p a b == Ref.ends s p i j && Ref.offer s (Ref.rfind s p i j) == textLast s p a b
#guard textBegins "abc" "" 2 1 == false && textEnds "abc" "" 2 1 == false

/-- A long `p` beside texts that differ from it by one character, at each place. -/
def long : String := "abcdéfgh日ijklmnopqrstuvwxyz"
def almost : List String := (List.range long.length).map fun i => String.ofList (long.toList.set i '!')
#guard almost.all fun t => [t ++ long, long ++ t, t ++ t, t].all fun s => let n := s.length; let e := s.utf8ByteSize.toUSize
  textBegins s long 0 e == Ref.begins s long 0 n && textEnds s long 0 e == Ref.ends s long 0 n && textLast s long 0 e == Ref.offer s (Ref.rfind s long 0 n)
/-- The functions that keep something between two calls, each asked more than once; the last text is long enough for a table. -/
def askedTwice : IO Unit := do
  let long := String.ofList ((List.range 700).map fun i => #['a', 'é', '日', '😀', 'b'][(i * i + i / 9) % 5]!)
  let same (what : String) (ok : Bool) : IO Unit := unless ok do throw (IO.userError what)
  for s in texts ++ [long] do
    let n := s.length
    let step := if n > 100 then 23 else 1
    for i in (List.range (n + 1)).filter (· % step == 0) do
      let a ← offsetOf s i
      same "offsetOf" (a.1 == (Ref.offs s.toList i).toUSize)
      for j in (List.range (n + 1)).filter (· % (step + 6) == 0) do
        same "strPart" ((← strPart s i j) == Ref.part s i j)
        if i ≤ j then same "offsetPast" ((← offsetPast s i a (j - i)).1 == (Ref.offs s.toList j).toUSize)
        let f ← spanFrom s i j
        let t ← spanTo s i j f
        let own := if n > 100 then [String.ofList ((s.toList.drop 300).take 12), String.ofList ((s.toList.drop 40).take 3)] else []
        for p in (if n > 100 then pieces.take 6 else pieces) ++ own do
          same "strFind" ((← strFind s p i j false) == Ref.find s p i j && (← strFind s p i j true) == Ref.rfind s p i j)
          unless p.isEmpty do same "count" ((← countIn s p i j).1 == Ref.occurrences s p i (min j s.length))
          same "begins, ends" (textBegins s p f.1 t.1 == Ref.begins s p i j && textEnds s p f.1 t.1 == Ref.ends s p i j)
#eval askedTwice
#eval show IO Unit from do
  for t in almost do for s in [t ++ long, long ++ t, t ++ t, t] do for r in [false, true] do
    unless (← strFind s long 0 s.length r) == (if r then Ref.rfind else Ref.find) s long 0 s.length do throw (IO.userError "a long text")

/-- `split` puts texts in values. -/
def textsOf (a : Array Value) : List String := a.toList.map fun | .str s => s | _ => "not a text"
def cutTexts : List String := texts ++ ["aaaaa", "a,b,,c,", ",", ",,", "é, 日, 😀, é", "aéaéaéa"]
#guard cutTexts.all fun s => (pieces.drop 1 ++ [",", ", ", "aa", "éa", s ++ "x", s]).all fun p => p.isEmpty || [0, 1, 2, 3, s.length + 1].all fun n =>
  let r := textsOf (strSplit s p n)
  r == Ref.split s p n && r.map (·.length) == (Ref.split s p n).map (·.length)
-- the reference itself, by hand
#guard Ref.split "a,b,,c" "," 9 == ["a", "b", "", "c"] && Ref.split "aaaaa" "aa" 9 == ["", "", "a"] && Ref.split "a,b,,c" "," 1 == ["a", "b,,c"] && Ref.occurrences "aaaaa" "aa" 0 5 == 2
#guard Ref.find "abab" "ab" 1 4 == some 2 && Ref.find "abab" "ab" 1 3 == none && Ref.rfind "abab" "ab" 0 4 == some 2 && Ref.rfind "abab" "" 0 3 == some 3

/-- Code points around surrogates, the block where they stand and the mark (`VM/Points.lean`). -/
def odd : List Nat := [0x41, 0xE9, 0xD7FF, 0xD800, 0xDC80, 0xDFFF, 0xE000, 0xF1800, 0x100000, surrBase - 1, surrBase, surrBase + 0x7FF, escN, escN + 1, 0x10FFFF]
def oddLists : List (List Nat) := [[]] ++ odd.map (fun a => [a]) ++ odd.flatMap (fun a => odd.map fun b => [a, b]) ++ [odd, odd.reverse]
-- the searches in C find the mark and the surrogates; each text has its form; way and back
#guard oddLists.all fun l => let s := spell l
  points s == l.toArray && lenP s == l.length && hasEsc s == s.toList.contains escC && hasEsc s == l.any reserved && hasSurr s == l.any (fun n => reserved n || isSurrN n)
    && (mkText s matches .wide _) == l.any reserved && (mkText s).text? == some s && (units s).toList == l.map strN
#guard oddLists.all fun l => l.any isSurrN || (let s := spell l; let raw := String.ofList (l.map Char.ofNat); rawOf s == raw && ofRaw raw == s)
#guard oddLists.all fun a => oddLists.all fun b => ltP (spell a) (spell b) == decide (a < b)
-- the byte asked for, each of the 256, in texts with characters of each length, and at each place of a long one

-- Made at random, from few characters so that they are found often: the same numbers at each run.
def drawn (seed : UInt64) (most : Nat) : String := Id.run do
  let few := #['a', 'a', 'b', 'é', 'è', '日', '😀', '\x00', Char.ofNat surrBase, escC]
  let mut x := seed * 0x9E3779B97F4A7C15 + 0x1234567
  let mut out := ""
  let next (x : UInt64) : UInt64 := let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)
  x := next x
  for _ in [0:(x >>> 20).toNat % (most + 1)] do
    x := next x
    out := out.push few[(x >>> 33).toNat % few.size]!
  return out
def repOk (s : String) (n : Nat) : Bool := let r := repText s n; r == Ref.rep s n && r.length == n * s.length && r.utf8ByteSize == n * s.utf8ByteSize && r ++ "é" == Ref.rep s n ++ "é"
#guard (texts ++ odd.map strN).all fun s => (List.range 9).all fun n => repOk s n
#guard (List.range 600).all fun k => repOk (drawn k.toUInt64 12) (k % 41)
-- `x in t`: C against the definition, which is lists of characters
def hasOk (s p : String) : Bool := hasText s p == (Ref.find s p 0 s.length).isSome
#guard (texts ++ odd.map strN).all fun s => (texts ++ odd.map strN).all fun p => hasOk s p && hasText (p ++ s ++ p) s && hasText s "" && !hasText "" (s ++ "a")
#guard (List.range 3000).all fun k => hasOk (drawn k.toUInt64 40) (drawn (k + 7000).toUInt64 (k % 5))
-- at the end, past it, and long ones that differ in one character
#guard (List.range 200).all fun k => let s := drawn k.toUInt64 40; let p := s ++ drawn (k + 900).toUInt64 30
  hasOk (s ++ p) p && hasOk p (p ++ "a") && hasOk (s ++ p ++ "b") (p ++ "a") && hasOk (s ++ "b" ++ p) ("a" ++ p) && !hasText p (p ++ "\x00")
#guard (texts ++ odd.map strN).all fun s => (List.range 256).all fun b => hasByteS s b.toUInt8 == Ref.hasByte s b.toUInt8
#guard (List.range 40).all fun i => (List.range (40 - i)).all fun j => let s := "".pushn 'a' i ++ strN 0xD800 ++ "".pushn 'b' j; hasByteS s 0xF4 && hasSurr s && !hasByteS s 0 && !hasByteS s 0xF5
-- the reserved characters give their place to a block that is free, and come back
#guard oddLists.all fun l => let s := spell l
  match freeBlock #[s] with | none => false | some b => let t := swapOut b s; !hasEsc t && t.length == l.length && swapIn b t == s
