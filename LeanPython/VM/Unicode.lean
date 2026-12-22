/- Unicode character database (15.0, the version of CPython 3.12), read from an embedded table. -/
import Std.Data.HashMap
set_option autoImplicit false

namespace LeanPython.VM.Uni

/-- `s.splitOn sep` for an ASCII character. -/
@[extern c inline "({ const char* p_ = lean_string_cstr(#1); const char* e_ = p_ + lean_string_size(#1) - 1; \
  lean_object* a_ = lean_mk_empty_array(); \
  for (;;) { \
    const char* q_ = (const char*)__builtin_memchr(p_, (int)#2, e_ - p_); \
    a_ = lean_array_push(a_, lean_mk_string_from_bytes(p_, (q_ ? q_ : e_) - p_)); \
    if (!q_) break; \
    p_ = q_ + 1; } \
  a_; })"]
opaque pieces (s : @& String) (sep : UInt8) : Array String
def split1 (s : String) (sep : Char) : List String := (pieces s sep.toNat.toUInt8).toList

/-- Written by `tools/unicode_tables.py`. -/
def raw : String := include_str "unicode.txt"

initialize sections : Thunk (Std.HashMap String String) ← pure <| Thunk.mk fun _ => Id.run do
  let mut m := {}
  let mut name := ""
  for l in split1 raw '\n' do
    if l.startsWith "@" && name.isEmpty then name := (l.drop 1).toString
    else if !name.isEmpty then
      m := m.insert name l
      name := ""
  return m
def section_ (n : String) : String := (sections.get)[n]?.getD ""

/-- Values on disjoint ranges of code points, in order. -/
structure Ranges where
  lo : Array Nat := #[]
  hi : Array Nat := #[]
  val : Array String := #[]
deriving Inhabited

def hexNat (s : String) : Nat := s.foldl (fun a c => a * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def parseRanges (s : String) : Ranges := Id.run do
  let mut r : Ranges := {}
  let mut prev := 0
  for e in split1 s ' ' do
    if e.isEmpty then continue
    let (k, v) := match split1 e ':' with
      | [k] => (k, "")
      | k :: v => (k, ":".intercalate v)
      | [] => ("", "")
    let (d, n) := match split1 k '+' with
      | [d, n] => (hexNat d, hexNat n)
      | _ => (hexNat k, 0)
    let a := prev + d
    prev := a + n
    r := { lo := r.lo.push a, hi := r.hi.push (a + n), val := r.val.push v }
  return r

/-- Index of the range holding `n`. -/
partial def Ranges.find (r : Ranges) (n : Nat) : Option Nat := go 0 r.lo.size
where go (a b : Nat) : Option Nat :=
  if a ≥ b then none else
  let m := (a + b) / 2
  if n < r.lo[m]! then go a m else if n > r.hi[m]! then go (m + 1) b else some m
def Ranges.has (r : Ranges) (n : Nat) : Bool := (r.find n).isSome
def Ranges.get? (r : Ranges) (n : Nat) : Option String := (r.find n).map (r.val[·]!)

def table (n : String) : Thunk Ranges := Thunk.mk fun _ => parseRanges (section_ n)

initialize tCategory : Thunk Ranges ← pure (table "category")
initialize tBidi : Thunk Ranges ← pure (table "bidi")
initialize tCombining : Thunk Ranges ← pure (table "combining")
initialize tMirrored : Thunk Ranges ← pure (table "mirrored")
initialize tWidth : Thunk Ranges ← pure (table "width")
initialize tDecimal : Thunk Ranges ← pure (table "decimal")
initialize tDigit : Thunk Ranges ← pure (table "digit")
initialize tNumeric : Thunk Ranges ← pure (table "numeric")
initialize tDecomp : Thunk Ranges ← pure (table "decomp")
initialize tIdStart : Thunk Ranges ← pure (table "idstart")
initialize tIdCont : Thunk Ranges ← pure (table "idcont")
initialize tAlpha : Thunk Ranges ← pure (table "isalpha")
initialize tIsDecimal : Thunk Ranges ← pure (table "isdecimal")
initialize tIsDigit : Thunk Ranges ← pure (table "isdigit")
initialize tIsNumeric : Thunk Ranges ← pure (table "isnumeric")
initialize tLowerP : Thunk Ranges ← pure (table "islower")
initialize tUpperP : Thunk Ranges ← pure (table "isupper")
initialize tTitleP : Thunk Ranges ← pure (table "istitle")
initialize tPrintable : Thunk Ranges ← pure (table "isprintable")
initialize tCased : Thunk Ranges ← pure (table "cased")
initialize tIgnorable : Thunk Ranges ← pure (table "ignorable")
initialize tUpper : Thunk Ranges ← pure (table "upper")
initialize tLower : Thunk Ranges ← pure (table "lower")
initialize tTitle : Thunk Ranges ← pure (table "title")
initialize tFold : Thunk Ranges ← pure (table "casefold")
initialize tSreLower : Thunk Ranges ← pure (table "sretolower")

def alpha (n : Nat) : Bool := tAlpha.get.has n
def decimalP (n : Nat) : Bool := tIsDecimal.get.has n
def digitP (n : Nat) : Bool := tIsDigit.get.has n
def numericP (n : Nat) : Bool := tIsNumeric.get.has n
def lowerP (n : Nat) : Bool := tLowerP.get.has n
/-- `istitle` marks characters that may start a word: upper and title case. -/
def upperP (n : Nat) : Bool := tUpperP.get.has n
def titleP (n : Nat) : Bool := tTitleP.get.has n && !upperP n
def printable (n : Nat) : Bool := tPrintable.get.has n
def alnum (n : Nat) : Bool := alpha n || decimalP n || digitP n || numericP n
def category (n : Nat) : String := (tCategory.get.get? n).getD "Cn"
def decimal? (n : Nat) : Option Nat := (tDecimal.get.get? n).bind (·.toNat?)

/-- Case mapping: a difference or a list of code points. -/
def mapCase (t : Ranges) (c : Char) : String :=
  match t.get? c.toNat with
  | none => String.singleton c
  | some v =>
    if v.startsWith "+" then String.singleton (Char.ofNat (c.toNat + (v.drop 1).toNat?.getD 0))
    else if v.startsWith "-" then String.singleton (Char.ofNat (c.toNat - (v.drop 1).toNat?.getD 0))
    else String.ofList ((split1 v ',').map fun h => Char.ofNat (hexNat h))
def sreLower (n : Nat) : Nat :=
  if n < 128 then (if 65 ≤ n && n ≤ 90 then n + 32 else n) else
  match tSreLower.get.get? n with
  | none => n
  | some v => if v.startsWith "-" then n - (v.drop 1).toNat?.getD 0 else n + (v.drop 1).toNat?.getD 0

-- ============================================================
-- Names
-- ============================================================

initialize words : Thunk (Array String) ← pure <| Thunk.mk fun _ => pieces (section_ "words") 32

def digits91 : String := "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ!#$%&()*+,-./:;<=>?[]^_{|}~"
initialize digitVals : Array Nat ← pure <| digits91.toList.zipIdx.foldl (fun a (c, i) => a.set! c.toNat i) (Array.replicate 128 0)

/-- Code points having a name, in order, with the text encoding their words. -/
initialize names : Thunk (Array Nat × Array String) ← pure <| Thunk.mk fun _ => Id.run do
  let mut cs := #[]
  let mut ns := #[]
  let mut next := 0
  for e in split1 (section_ "names") '\t' do
    match split1 e ' ' with
    | [d, n] =>
      let c := next + hexNat d
      next := c + 1
      cs := cs.push c
      ns := ns.push n
    | _ => pure ()
  return (cs, ns)

def expand (e : String) : String := Id.run do
  let ws := words.get
  let mut out := ""
  let mut v := 0
  for c in e.toList do
    let d := digitVals[c.toNat]!
    if d ≥ 44 then
      out := (if out.isEmpty then out else out.push ' ') ++ ws[v * 44 + (d - 44)]!
      v := 0
    else v := v * 44 + d
  return out

def hangulL : Array String := #["G", "GG", "N", "D", "DD", "R", "M", "B", "BB", "S", "SS", "", "J", "JJ", "C", "K", "T", "P", "H"]
def hangulV : Array String := #["A", "AE", "YA", "YAE", "EO", "E", "YEO", "YE", "O", "WA", "WAE", "OE", "YO", "U", "WEO", "WE", "WI", "YU", "EU", "YI", "I"]
def hangulT : Array String := #["", "G", "GG", "GS", "N", "NJ", "NH", "D", "L", "LG", "LM", "LB", "LS", "LT", "LP", "LH", "M", "B", "BS", "S", "SS", "NG", "J", "C", "K", "T", "P", "H"]
def isCjk (n : Nat) : Bool :=
  (0x3400 ≤ n && n ≤ 0x4DBF) || (0x4E00 ≤ n && n ≤ 0x9FFF) || (0x20000 ≤ n && n ≤ 0x2A6DF) || (0x2A700 ≤ n && n ≤ 0x2B739) || (0x2B740 ≤ n && n ≤ 0x2B81D) ||
  (0x2B820 ≤ n && n ≤ 0x2CEA1) || (0x2CEB0 ≤ n && n ≤ 0x2EBE0) || (0x30000 ≤ n && n ≤ 0x3134A) || (0x31350 ≤ n && n ≤ 0x323AF)
def hexUp (n w : Nat) : String := let s := (String.ofList (Nat.toDigits 16 n)).toUpper; "".pushn '0' (w - s.length) ++ s

partial def charName (n : Nat) : Option String :=
  if 0xAC00 ≤ n && n < 0xD7A4 then
    let s := n - 0xAC00
    some ("HANGUL SYLLABLE " ++ hangulL[s / 588]! ++ hangulV[s % 588 / 28]! ++ hangulT[s % 28]!)
  else if isCjk n then some ("CJK UNIFIED IDEOGRAPH-" ++ hexUp n 4)
  else
    let (cs, ns) := names.get
    go cs ns 0 cs.size
where go (cs : Array Nat) (ns : Array String) (a b : Nat) : Option String :=
  if a ≥ b then none else
  let m := (a + b) / 2
  if n < cs[m]! then go cs ns a m else if n > cs[m]! then go cs ns (m + 1) b else some (expand ns[m]!)

def mkByName (_ : Unit) : Std.HashMap String Nat := Id.run do
  let (cs, ns) := names.get
  let mut m := Std.HashMap.emptyWithCapacity 40000
  for i in [0:cs.size] do m := m.insert (expand ns[i]!) cs[i]!
  return m
initialize byName : Thunk (Std.HashMap String Nat) ← pure (Thunk.mk mkByName)
def pairs (sec : String) : Std.HashMap String String :=
  (split1 (section_ sec) '\t').foldl (fun m e => match split1 e '=' with
    | [cs, n] => m.insert n (String.ofList ((split1 cs ' ').map fun h => Char.ofNat (hexNat h)))
    | _ => m) {}
initialize aliases : Thunk (Std.HashMap String String) ← pure (Thunk.mk fun _ => pairs "aliases")
initialize sequences : Thunk (Std.HashMap String String) ← pure (Thunk.mk fun _ => pairs "sequences")

/-- Character with a name, not counting aliases. -/
def codeOfName (s : String) : Option Nat :=
  let s := s.toUpper
  if s.startsWith "CJK UNIFIED IDEOGRAPH-" then
    let h := (s.drop 22).toString
    if (h.length == 4 || h.length == 5) && h.all (fun c => c.isDigit || ('A' ≤ c && c ≤ 'F')) then
      let n := hexNat h.toLower
      if isCjk n then some n else none
    else none
  else if s.startsWith "HANGUL SYLLABLE " then
    let r := (s.drop 16).toString
    let best (t : Array String) (r : String) : Option (Nat × Nat) :=
      t.toList.zipIdx.foldl (fun b (x, i) => if r.startsWith x && (match b with | none => true | some (_, l) => x.length > l) then some (i, x.length) else b) none
    match best hangulL r with
    | none => none
    | some (l, k) =>
      let r := (r.drop k).toString
      match best hangulV r with
      | none => none
      | some (v, k) =>
        let r := (r.drop k).toString
        match best hangulT r with
        | some (t, k) => if k == r.length then some (0xAC00 + (l * 21 + v) * 28 + t) else none
        | none => none
  else byName.get[s]?
/-- Character or sequence with a name; `new` allows aliases, that version 3.2 did not have. -/
def lookup (s : String) (seqs : Bool) (new : Bool := true) : Option String :=
  match codeOfName s with
  | some n => some (String.singleton (Char.ofNat n))
  | none => if !new then none else match aliases.get[s.toUpper]? with
    | some r => some r
    | none => if seqs then sequences.get[s.toUpper]? else none

-- ============================================================
-- Normalization
-- ============================================================

def combining (n : Nat) : Nat := if n < 0x300 then 0 else ((tCombining.get.get? n).bind (·.toNat?)).getD 0

/-- Decomposition mapping: whether it is a compatibility one, and the characters. -/
initialize decompMap : Thunk (Std.HashMap Nat (Bool × Array Nat)) ← pure <| Thunk.mk fun _ => Id.run do
  let r := tDecomp.get
  let mut m : Std.HashMap Nat (Bool × Array Nat) := Std.HashMap.emptyWithCapacity 6000
  for i in [0:r.lo.size] do
    let v := r.val[i]!
    let parts := (split1 v.toLower ',')
    let compat := v.startsWith "<"
    let cs := ((if compat then parts.drop 1 else parts).map hexNat).toArray
    for c in [r.lo[i]!:r.hi[i]! + 1] do m := m.insert c (compat, cs)
  return m

partial def decompose (n : Nat) (compat : Bool) (out : Array Nat) : Array Nat :=
  if 0xAC00 ≤ n && n < 0xD7A4 then
    let s := n - 0xAC00
    let out := (out.push (0x1100 + s / 588)).push (0x1161 + s % 588 / 28)
    if s % 28 == 0 then out else out.push (0x11A7 + s % 28)
  else match decompMap.get[n]? with
    | some (k, cs) => if k && !compat then out.push n else cs.foldl (fun o c => decompose c compat o) out
    | none => out.push n

def excluded (n : Nat) : Bool :=
  let r (a b : Nat) := a ≤ n && n ≤ b
  r 0x958 0x95F || [0x9DC, 0x9DD, 0x9DF, 0xA33, 0xA36, 0xA59, 0xA5A, 0xA5B, 0xA5E, 0xB5C, 0xB5D, 0xF43, 0xF4D, 0xF52, 0xF57, 0xF5C, 0xF69, 0xFB1D, 0xFB1F, 0x2ADC,
    0x344, 0xF73, 0xF75, 0xF81].contains n || r 0xFB2A 0xFB4E || r 0x1D15E 0x1D164 || r 0x1D1BB 0x1D1C0

def mkCompMap (_ : Unit) : Std.HashMap (Nat × Nat) Nat :=
  decompMap.get.fold (fun m c (k, cs) => if !k && cs.size == 2 && !excluded c then m.insert (cs[0]!, cs[1]!) c else m) {}
initialize compMap : Thunk (Std.HashMap (Nat × Nat) Nat) ← pure (Thunk.mk mkCompMap)

def orderMarks (a : Array Nat) : Array Nat := Id.run do
  let mut a := a
  for i in [1:a.size] do
    let c := combining a[i]!
    if c != 0 then
      let x := a[i]!
      let mut j := i
      while j > 0 && combining a[j - 1]! > c do
        a := a.set! j a[j - 1]!
        j := j - 1
      a := a.set! j x
  return a

def composePair (a b : Nat) : Option Nat :=
  if 0x1100 ≤ a && a < 0x1113 && 0x1161 ≤ b && b < 0x1176 then some (0xAC00 + ((a - 0x1100) * 21 + (b - 0x1161)) * 28)
  else if 0xAC00 ≤ a && a < 0xD7A4 && (a - 0xAC00) % 28 == 0 && 0x11A7 < b && b < 0x11C3 then some (a + (b - 0x11A7))
  else compMap.get[(a, b)]?

def compose (a : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut starter : Option Nat := none
  let mut last := 0
  for c in a do
    let k := combining c
    if let some s := starter then
      if last == 0 && out.size == s + 1 || last != 0 && last < k then
        if let some x := composePair out[s]! c then
          out := out.set! s x
          continue
    out := out.push c
    if k == 0 then starter := some (out.size - 1); last := 0 else last := k
  return out

def normalize (compat comp : Bool) (cs : Array Nat) : Array Nat :=
  let d := orderMarks (cs.foldl (fun o c => decompose c compat o) #[])
  if comp then compose d else d

end LeanPython.VM.Uni
