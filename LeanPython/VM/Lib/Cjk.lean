/- East Asian codecs: `_multibytecodec` and `_codecs_cn`, `_codecs_hk`, `_codecs_iso2022`, `_codecs_jp`, `_codecs_kr`,
`_codecs_tw`. The tables come from CPython's (see `tools/cjk_tables.py`). -/
import LeanPython.VM.Builtins
import LeanPython.VM.Codec
import LeanPython.VM.Memview
import LeanPython.VM.Zlib
set_option autoImplicit false

namespace LeanPython.VM.Cjk

-- ============================================================
-- Tables
-- ============================================================

def rawText : String := include_str "../cjk.txt"

structure Tables where
  data : ByteArray
  /-- Where each table starts; the last entry is for the hints of Big5-HKSCS. -/
  base : Array Nat
  /-- First character and combining one, code. -/
  pairs : Array (Nat × Nat)
  /-- First and last character, first number. -/
  ranges : Array (Nat × Nat × Nat)

def unB64 (s : ByteArray) (start : Nat) : ByteArray := Id.run do
  let mut back : Array Nat := Array.replicate 256 64
  for i in [0:64] do back := back.set! b64chars[i]!.toNat i
  let mut o := ByteArray.emptyWithCapacity (s.size * 3 / 4)
  let mut acc := 0
  let mut bits := 0
  for i in [start:s.size] do
    let v := back[s[i]!.toNat]!
    if v == 64 then continue
    acc := (acc * 64 + v) % 0x1000000
    bits := bits + 6
    if bits ≥ 8 then
      bits := bits - 8
      o := o.push (acc >>> bits).toUInt8
  return o

def tables : Thunk Tables := Thunk.mk fun _ =>
  match rawText.splitOn "\n" with
  | [a, b, c, d] =>
    let nums (s : String) := ((s.splitOn " ").map (·.toNat!)).toArray
    let p := nums b
    let r := nums c
    { data := (Zlib.run { wrap := .raw, buf := unB64 d.toUTF8 0 } 0x7FFFFFFF).1.out, base := nums a,
      pairs := (Array.range (p.size / 2)).map fun i => (p[2 * i]!, p[2 * i + 1]!),
      ranges := (Array.range (r.size / 3)).map fun i => (r[3 * i]!, r[3 * i + 1]!, r[3 * i + 2]!) }
  | _ => ⟨.empty, #[], #[], #[]⟩

def none' : Nat := 0x100000000
def u16At (b : ByteArray) (i : Nat) : Nat := b[i]!.toNat + 256 * b[i + 1]!.toNat

/-- Value of a table at a row and a column; `none'` when there is none. -/
@[inline] def look (t : Nat) (bad : Nat) (hi lo : Nat) (wide : Bool := false) : Nat :=
  let T := tables.get
  let h := T.base[t]! + 8 * hi
  let b := T.data
  if hi > 255 || b[h + 6]! == 0 || lo < b[h + 4]!.toNat || lo > b[h + 5]!.toNat then none' else
  let off := u16At b h + 65536 * u16At b (h + 2) + lo - b[h + 4]!.toNat
  let d := T.base[t]! + 2048
  let v := if wide then u16At b (d + 4 * off) + 65536 * u16At b (d + 4 * off + 2) else u16At b (d + 2 * off)
  if v == bad then none' else v
def dec (t c1 c2 : Nat) : Nat := look t 0xFFFE c1 c2
def enc (t c : Nat) : Nat := look t 0xFFFF (c / 256) (c % 256)
/-- First table with a value. -/
def ok (n : Nat) : Bool := n != none'

def gb2312D := 0
def gbkextD := 1
def gbcommonE := 2
def gb18030extD := 3
def gb18030extE := 4
def ksx1001D := 5
def cp949E := 6
def cp949extD := 7
def big5D := 8
def big5E := 9
def cp950extD := 10
def cp950extE := 11
def hkscsD := 12
def hkscsBmpE := 13
def hkscsNonE := 14
def x0208D := 15
def x0212D := 16
def jisxE := 17
def x0213D1 := 18
def x0213D2 := 19
def x0213E := 20
def x0213emp1 := 21
def x0213emp2 := 22
def x0213empE := 23
def pairD := 24
def cp932extD := 25
def cp932extE := 26

-- ============================================================
-- Steps
-- ============================================================

/-- Eight bytes of state, the first one lowest. -/
abbrev St := Nat
def St.at (s : St) (i : Nat) : Nat := (s >>> (8 * i)) % 256
def St.put (s : St) (i v : Nat) : St := s - (s.at i <<< (8 * i)) + (v <<< (8 * i))

inductive R (α : Type) where
  /-- Units used, what they give, new state. -/
  | out (n : Nat) (x : α) (s : St)
  | bad (n : Nat)
  | few
  | wrong
abbrev DecF := ByteArray → Nat → St → R (List Nat)
abbrev EncF := Array Nat → Nat → Bool → St → R (List Nat)

structure Cdc where
  name : String
  dec : DecF
  enc : EncF
  init : St := 0
  /-- The encoder's first state. -/
  initE : St := init
  decReset : St → St := id
  /-- What closes the output, and the state then. -/
  encReset : St → List Nat × St := fun s => ([], s)

def c16 (v : Nat) : List Nat := [v / 256, v % 256]

/-- Decoder for text whose bytes below `0x80` are ASCII. -/
@[inline] def ascii (f : ByteArray → Nat → Nat → St → R (List Nat)) : DecF := fun b i s =>
  let c := b[i]!.toNat
  if c < 0x80 then .out 1 [c] s else f b i c s
/-- Two byte codes. -/
@[inline] def two (f : Nat → Nat → Nat) : DecF := ascii fun b i c s =>
  if i + 1 ≥ b.size then .few else
  let u := f c b[i + 1]!.toNat
  if ok u then .out 2 [u] s else .bad 1
@[inline] def asciiE (f : Array Nat → Nat → Nat → Bool → St → R (List Nat)) : EncF := fun a i fl s =>
  let c := a[i]!
  if c < 0x80 then .out 1 [c] s else f a i c fl s
/-- One character below `0x10000`, to a code. -/
@[inline] def oneE (f : Nat → Nat) (w : Nat → List Nat) : EncF := asciiE fun _ _ c _ s =>
  if c > 0xFFFF then .bad 1 else
  let v := f c
  if ok v then .out 1 (w v) s else .bad 1

def first (a b : Nat) : Nat := if ok a then a else b
def when (c : Bool) (v : Nat) : Nat := if c then v else none'

-- China

def gbkD (a b : Nat) : Nat :=
  if a == 0xa1 && b == 0xaa then 0x2014 else if a == 0xa8 && b == 0x44 then 0x2015 else if a == 0xa1 && b == 0xa4 then 0xb7 else
  let u := if a ≥ 0x80 && b ≥ 0x80 then dec gb2312D (a - 0x80) (b - 0x80) else none'
  if ok u then u else dec gbkextD a b
def gbkE (c : Nat) : Nat :=
  if c == 0x2014 then 0xa1aa else if c == 0x2015 then 0xa844 else if c == 0xb7 then 0xa1a4 else
  if c != 0x30fb then enc gbcommonE c else none'
def gbOut (v : Nat) : List Nat := [v / 256 ||| 0x80, if v ≥ 0x8000 then v % 256 else v % 256 ||| 0x80]
def low (v : Nat) : Nat := if v < 0x8000 then v else none'
def euc (v : Nat) : List Nat := [v / 256 ||| 0x80, v % 256 ||| 0x80]

def four (n first : Nat) : List Nat := [n / 12600 + first, n / 1260 % 10 + 0x30, n / 10 % 126 + 0x81, n % 10 + 0x30]

def gb18030D : DecF := ascii fun b i c s =>
  if i + 1 ≥ b.size then .few else
  let c2 := b[i + 1]!.toNat
  if 0x30 ≤ c2 && c2 ≤ 0x39 then
    if i + 3 ≥ b.size then .few else
    let c3 := b[i + 2]!.toNat
    let c4 := b[i + 3]!.toNat
    if c < 0x81 || c > 0xFE || c3 < 0x81 || c3 > 0xFE || c4 < 0x30 || c4 > 0x39 then .bad 1 else
    let low := (c3 - 0x81) * 10 + c4 - 0x30
    let c := c - 0x81
    if c < 4 then
      let n := (c * 10 + c2 - 0x30) * 1260 + low
      if n < 39420 then
        let rs := tables.get.ranges
        let k := Id.run do
          let mut k := 0
          while k + 1 < rs.size && n ≥ rs[k + 1]!.2.2 do k := k + 1
          return k
        let (a, _, base) := rs[k]!
        .out 4 [a + n - base] s
      else .bad 1
    else if c ≥ 15 then
      let n := 0x10000 + ((c - 15) * 10 + c2 - 0x30) * 1260 + low
      if n ≤ 0x10FFFF then .out 4 [n] s else .bad 1
    else .bad 1
  else
    let u := gbkD c c2
    let u := if ok u then u else dec gb18030extD c c2
    if ok u then .out 2 [u] s else .bad 1

def gb18030E : EncF := asciiE fun _ _ c _ s =>
  if c ≥ 0x10000 then .out 1 (four (c - 0x10000) 0x90) s else
  let v := gbkE c
  let v := if ok v then v else enc gb18030extE c
  if ok v then .out 1 (gbOut v) s else
  match tables.get.ranges.find? fun (a, e, _) => a != 0 && a ≤ c && c ≤ e with
  | some (a, _, base) => .out 1 (four (c - a + base) 0x81) s
  | none => .bad 1

def hzD : DecF := fun b i s =>
  let c := b[i]!.toNat
  let g := s.at 0
  if c == 0x7e then
    if i + 1 ≥ b.size then .few else
    match b[i + 1]!.toNat, g with
    | 0x7e, 0 => .out 2 [0x7e] s
    | 0x7b, 0 => .out 2 [] (s.put 0 1)
    | 10, 0 => .out 2 [] s
    | 0x7d, 1 => .out 2 [] (s.put 0 0)
    | _, _ => .bad 1
  else if c ≥ 0x80 then .bad 1
  else if g == 0 then .out 1 [c] s
  else if i + 1 ≥ b.size then .few else
    let u := dec gb2312D c b[i + 1]!.toNat
    if ok u then .out 2 [u] s else .bad 1
def hzE : EncF := fun a i _ s =>
  let c := a[i]!
  if c < 0x80 then .out 1 ((if s.at 0 != 0 then [0x7e, 0x7d] else []) ++ (if c == 0x7e then [c, c] else [c])) (s.put 0 0) else
  if c > 0xFFFF then .bad 1 else
  let v := low (enc gbcommonE c)
  if ok v then .out 1 ((if s.at 0 == 0 then [0x7e, 0x7b] else []) ++ c16 v) (s.put 0 1) else .bad 1

-- Korea

def choD : Array Nat := #[0, 1, 127, 2, 127, 127, 3, 4, 5, 127, 127, 127, 127, 127, 127, 127, 6, 7, 8, 127, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
def jongD : Array Nat := #[1, 2, 3, 4, 5, 6, 7, 127, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 127, 18, 19, 20, 21, 22, 127, 23, 24, 25, 26, 27]
def eucKrD : DecF := ascii fun b i c s =>
  if i + 1 ≥ b.size then .few else
  let at' (k : Nat) := b[i + k]!.toNat
  let c2 := at' 1
  if c == 0xa4 && c2 == 0xd4 then
    if i + 7 ≥ b.size then .few else
    if at' 2 != 0xa4 || at' 4 != 0xa4 || at' 6 != 0xa4 then .bad 1 else
    let cho := if at' 3 ≥ 0xa1 then choD[at' 3 - 0xa1]?.getD 127 else 127
    let jung := if 0xbf ≤ at' 5 && at' 5 ≤ 0xd3 then at' 5 - 0xbf else 127
    let jong := if at' 7 == 0xd4 then 0 else if at' 7 ≥ 0xa1 then jongD[at' 7 - 0xa1]?.getD 127 else 127
    if cho == 127 || jung == 127 || jong == 127 then .bad 1 else .out 8 [0xac00 + cho * 588 + jung * 28 + jong] s
  else
    let u := if c2 ≥ 0x80 then dec ksx1001D (c - 0x80) (c2 - 0x80) else none'
    if ok u then .out 2 [u] s else .bad 1
def index' (a : Array Nat) (v : Nat) : Nat := (a.findIdx? (· == v)).getD 0
def eucKrE : EncF := asciiE fun _ _ c _ s =>
  if c > 0xFFFF then .bad 1 else
  let v := enc cp949E c
  if !ok v then .bad 1 else
  if v < 0x8000 then .out 1 (euc v) s else
  let c := c - 0xac00
  .out 1 [0xa4, 0xd4, 0xa4, 0xa1 + index' choD (c / 588), 0xa4, 0xbf + c / 28 % 21, 0xa4, if c % 28 == 0 then 0xd4 else 0xa1 + index' jongD (c % 28)] s

def cp949D : DecF := two fun a b =>
  let u := if b ≥ 0x80 then dec ksx1001D (a - 0x80) (b - 0x80) else none'
  if ok u then u else dec cp949extD a b

/-- Johab letters: 254 stands for the filler, 255 for none. -/
def joCho : Array Nat := #[255, 253, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]
def joJung : Array Nat := #[255, 255, 253, 0, 1, 2, 3, 4, 255, 255, 5, 6, 7, 8, 9, 10, 255, 255, 11, 12, 13, 14, 15, 16, 255, 255, 17, 18, 19, 20, 255, 255]
def joJong : Array Nat := #[255, 253, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 255, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 255, 255]
def jaCho : Array Nat := #[0x31, 0x32, 0x34, 0x37, 0x38, 0x39, 0x41, 0x42, 0x43, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e]
def jaJong : Array Nat := #[0, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f, 0x40, 0x41, 0x42, 0x44, 0x45, 0x46, 0x47, 0x48, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e]
def jamo : Array Nat := #[
  0x8841, 0x8c41, 0x8444, 0x9041, 0x8446, 0x8447, 0x9441, 0x9841, 0x9c41, 0x844a, 0x844b, 0x844c, 0x844d, 0x844e, 0x844f, 0x8450,
  0xa041, 0xa441, 0xa841, 0x8454, 0xac41, 0xb041, 0xb441, 0xb841, 0xbc41, 0xc041, 0xc441, 0xc841, 0xcc41, 0xd041, 0x8461, 0x8481,
  0x84a1, 0x84c1, 0x84e1, 0x8541, 0x8561, 0x8581, 0x85a1, 0x85c1, 0x85e1, 0x8641, 0x8661, 0x8681, 0x86a1, 0x86c1, 0x86e1, 0x8741,
  0x8761, 0x8781, 0x87a1]
def johabD : DecF := two fun c c2 =>
  if c < 0xd8 then
    let cho := joCho[c / 4 % 32]!
    let jung := joJung[(c * 8 + c2 / 32) % 32]!
    let jong := joJong[c2 % 32]!
    if cho == 255 || jung == 255 || jong == 255 then none' else
    match cho == 253, jung == 253, jong == 253 with
    | true, true, true => 0x3000
    | true, true, false => 0x3100 + jaJong[jong]!
    | true, false, true => 0x314f + jung
    | false, true, true => 0x3100 + jaCho[cho]!
    | true, false, false | false, true, false => none'
    | false, false, _ => 0xac00 + cho * 588 + jung * 28 + (if jong == 253 then 0 else jong)
  else if c == 0xdf || c > 0xf9 || c2 < 0x31 || (c2 ≥ 0x80 && c2 < 0x91) || c2 % 128 == 0x7f || (c == 0xda && c2 ≥ 0xa1 && c2 ≤ 0xd3) then none'
  else if c < 0xd9 then none' else
    let t1 := if c < 0xe0 then 2 * (c - 0xd9) else 2 * c - 0x197
    let t2 := if c2 < 0x91 then c2 - 0x31 else c2 - 0x43
    dec ksx1001D (t1 + (if t2 < 0x5e then 0 else 1) + 0x21) ((if t2 < 0x5e then t2 else t2 - 0x5e) + 0x21)
def johabE (c : Nat) : Nat :=
  if 0xac00 ≤ c && c ≤ 0xd7a3 then
    let c := c - 0xac00
    0x8000 + (index' joCho (c / 588) <<< 10) + (index' joJung (c / 28 % 21) <<< 5) + (if c % 28 == 0 then 1 else index' joJong (c % 28))
  else if 0x3131 ≤ c && c ≤ 0x3163 then jamo[c - 0x3131]!
  else
    let v := enc cp949E c
    if !ok v then v else
    let c1 := v / 256
    let c2 := v % 256
    if ((0x21 ≤ c1 && c1 ≤ 0x2c) || (0x4a ≤ c1 && c1 ≤ 0x7d)) && 0x21 ≤ c2 && c2 ≤ 0x7e then
      let t1 := if c1 < 0x4a then c1 - 0x21 + 0x1b2 else c1 - 0x21 + 0x197
      let t2 := (if t1 % 2 == 1 then 0x5e else 0) + c2 - 0x21
      256 * (t1 / 2) + (if t2 < 0x4e then t2 + 0x31 else t2 + 0x43)
    else none'

-- Taiwan, Hong Kong

def hkD : DecF := ascii fun b i c s =>
  if i + 1 ≥ b.size then .few else
  let c2 := b[i + 1]!.toNat
  let u := if 0xc6 > c || c > 0xc8 || (c < 0xc7 && c2 < 0xa1) then dec big5D c c2 else none'
  if ok u then .out 2 [u] s else
  let u := dec hkscsD c c2
  if ok u then
    let p (a b : Nat) := (a - 0x87) * 191 + (b - 0x40)
    let k := p c c2
    let T := tables.get
    let h0 := T.base[T.base.size - 1]!
    let h1 := h0 + 2 + u16At T.data h0
    let h2 := h1 + 2 + u16At T.data h1
    let hint (h k : Nat) : R (List Nat) := .out 2 [if T.data[h + 2 + k / 8]!.toNat.testBit (k % 8) then u + 0x20000 else u] s
    if k ≤ p 0xa0 0xfe then hint h0 k
    else if p 0xc6 0xa1 ≤ k && k ≤ p 0xc8 0xfe then hint h1 (k - p 0xc6 0xa1)
    else if p 0xf9 0xd6 ≤ k && k ≤ p 0xfe 0xfe then hint h2 (k - p 0xf9 0xd6)
    else .wrong
  else match 256 * c + c2 with
    | 0x8862 => .out 2 [0xca, 0x304] s
    | 0x8864 => .out 2 [0xca, 0x30c] s
    | 0x88a3 => .out 2 [0xea, 0x304] s
    | 0x88a5 => .out 2 [0xea, 0x30c] s
    | _ => .bad 1
def hkE : EncF := asciiE fun a i c fl s =>
  if c < 0x10000 then
    let v := enc hkscsBmpE c
    if v == 0xFFFE then
      let c2 := a[i + 1]?.getD 0
      if i + 1 < a.size && (c == 0xca || c == 0xea) && (c2 == 0x304 || c2 == 0x30c) then
        .out 2 (c16 (if c == 0xca then (if c2 == 0x304 then 0x8862 else 0x8864) else if c2 == 0x304 then 0x88a3 else 0x88a5)) s
      else if i + 1 ≥ a.size && !fl then .few
      else .out 1 (c16 (if c == 0xca then 0x8866 else 0x88a7)) s
    else
      let v := if ok v then v else enc big5E c
      if ok v then .out 1 (c16 v) s else .bad 1
  else if c / 0x10000 == 2 then
    let v := enc hkscsNonE (c % 0x10000)
    if ok v then .out 1 (c16 v) s else .bad 1
  else .bad 1

-- Japan

/-- Shift JIS bytes to row and column, the row counted from 0. -/
def unshift (c c2 : Nat) : Option (Nat × Nat) :=
  if c2 < 0x40 || c2 == 0x7f || c2 > 0xfc then none else
  let c := if c < 0xe0 then c - 0x81 else c - 0xc1
  let c2 := if c2 < 0x80 then c2 - 0x40 else c2 - 0x41
  some (2 * c + (if c2 < 0x5e then 0 else 1), (if c2 < 0x5e then c2 else c2 - 0x5e) + 0x21)
/-- Row counted from 0, column. -/
def shift (r c : Nat) : List Nat :=
  let c2 := (if r % 2 == 1 then 0x5e else 0) + c - 0x21
  let c1 := r / 2
  [if c1 < 0x1f then c1 + 0x81 else c1 + 0xc1, if c2 < 0x3f then c2 + 0x40 else c2 + 0x41]

def cp932D : DecF := fun b i s =>
  let c := b[i]!.toNat
  let one (u : Nat) : R (List Nat) := .out 1 [u] s
  if c ≤ 0x80 then one c else if c == 0xa0 then one 0xf8f0 else if 0xa0 < c && c ≤ 0xdf then one (0xfec0 + c)
  else if c ≥ 0xfd then one (0xf8f1 - 0xfd + c)
  else if i + 1 ≥ b.size then .few else
  let c2 := b[i + 1]!.toNat
  let u := dec cp932extD c c2
  let u := if ok u then u else
    if (0x81 ≤ c && c ≤ 0x9f) || (0xe0 ≤ c && c ≤ 0xea) then
      match unshift c c2 with | some (r, k) => dec x0208D (r + 0x21) k | none => none'
    else if 0xf0 ≤ c && c ≤ 0xf9 && ((0x40 ≤ c2 && c2 ≤ 0x7e) || (0x80 ≤ c2 && c2 ≤ 0xfc)) then
      0xe000 + 188 * (c - 0xf0) + (if c2 < 0x80 then c2 - 0x40 else c2 - 0x41)
    else none'
  if ok u then .out 2 [u] s else .bad 1
def cp932E : EncF := fun a i _ s =>
  let c := a[i]!
  let one (u : Nat) : R (List Nat) := .out 1 [u] s
  if c ≤ 0x80 then one c else if 0xff61 ≤ c && c ≤ 0xff9f then one (c - 0xfec0)
  else if c == 0xf8f0 then one 0xa0 else if 0xf8f1 ≤ c && c ≤ 0xf8f3 then one (c - 0xf8f1 + 0xfd)
  else if c > 0xFFFF then .bad 1 else
  let v := enc cp932extE c
  if ok v then .out 1 (c16 v) s else
  let v := enc jisxE c
  if ok v then (if v ≥ 0x8000 then .bad 1 else .out 1 (shift (v / 256 - 0x21) (v % 256)) s)
  else if 0xe000 ≤ c && c < 0xe758 then
    let k := (c - 0xe000) % 188
    .out 1 [(c - 0xe000) / 188 + 0xf0, if k < 0x3f then k + 0x40 else k + 0x41] s
  else .bad 1

/-- Code of a character and the combining one after it (0 for none). -/
def pairOf (a b : Nat) : Nat := match tables.get.pairs.find? (·.1 == 65536 * a + b) with | some (_, v) => v | none => none'

def odd2000 : List Nat := [0x9B1C, 0x4FF1, 0x525D, 0x541E, 0x5653, 0x59F8, 0x5C5B, 0x5E77, 0x7626, 0x7E6B]
def bad2000 : List Nat := [0x2E21, 0x2F7E, 0x4F54, 0x4F7E, 0x7427, 0x7E7A, 0x7E7B, 0x7E7C, 0x7E7D, 0x7E7E]

/-- JIS X 0213: characters used and code, plane 2 having bit 15 set. -/
def x0213 (old : Bool) (a : Array Nat) (i : Nat) (fl : Bool) (other : Nat → Nat) : R Nat :=
  let c := a[i]!
  let one (v : Nat) : R Nat := if ok v then .out 1 v 0 else .bad 1
  if c ≤ 0xFFFF then
    if old && odd2000.contains c then .bad 1 else if old && c == 0x9B1D then one 0xfd3b else
    let v := enc x0213E c
    if v == 0xFFFE then
      if i + 1 ≥ a.size then (if fl then one (pairOf c 0) else .few) else
      let p := pairOf c a[i + 1]!
      if ok p then .out 2 p 0 else one (pairOf c 0)
    else if ok v then one v else one (other c)
  else if c / 0x10000 == 2 then
    if old && c == 0x20B9F then .bad 1 else one (enc x0213empE (c % 0x10000))
  else .bad 1

/-- Plane 1 of JIS X 0213. -/
def plane1 (old wide : Bool) (c c2 : Nat) : List Nat :=
  if old && bad2000.contains (256 * c + c2) then [] else
  if wide && c == 0x21 && c2 == 0x40 then [0xff3c] else if wide && c == 0x22 && c2 == 0x32 then [0xff5e] else
  let u := dec x0208D c c2
  if ok u then [u] else
  let u := dec x0213D1 c c2
  if ok u then [u] else
  let u := dec x0213emp1 c c2
  if ok u then [0x20000 + u] else
  let u := look pairD 0xFFFE c c2 true
  if ok u then [u / 65536, u % 65536] else []
def plane2 (old : Bool) (c c2 : Nat) : List Nat :=
  if old && c == 0x7d && c2 == 0x3b then [0x9B1D] else
  let u := dec x0213D2 c c2
  if ok u then [u] else
  let u := dec x0213emp2 c c2
  if ok u then [0x20000 + u] else []

/-- EUC with half-width katakana after `0x8e` and three byte codes after `0x8f`. -/
@[inline] def eucJ (p1 p2 : Nat → Nat → List Nat) (long : Nat → Bool := fun _ => false) : DecF := ascii fun b i c s =>
  let n := if c == 0x8f then 3 else 2
  let k := b[i + 1]?.getD 0 |>.toNat
  if i + n > b.size then .few else
  if c == 0x8e then (if 0xa1 ≤ k && k ≤ 0xdf then .out 2 [0xfec0 + k] s else .bad 1) else
  let l := if c == 0x8f then (if k < 0x80 || b[i + 2]! < 0x80 then [] else p2 (k - 0x80) (b[i + 2]!.toNat - 0x80))
    else if k < 0x80 then [] else p1 (c - 0x80) (k - 0x80)
  match l with | [] => if long (256 * c + k - 0x8080) then .bad 2 else .bad 1 | l => .out n l s
def eucOut (v : Nat) : List Nat := if v ≥ 0x8000 then [0x8f, v / 256, v % 256 ||| 0x80] else euc v
def kana (c : Nat) : Bool := 0xff61 ≤ c && c ≤ 0xff9f
def lone (u : Nat) : List Nat := if ok u then [u] else []

def eucJpD : DecF := eucJ (fun a b => if a == 0x21 && b == 0x40 then [0xff3c] else lone (dec x0208D a b)) fun a b => lone (dec x0212D a b)
def eucJpE : EncF := asciiE fun _ _ c _ s =>
  if c > 0xFFFF then .bad 1 else
  let v := enc jisxE c
  if ok v then .out 1 (eucOut v) s else
  if kana c then .out 1 [0x8e, c - 0xfec0] s else if c == 0xff3c then .out 1 [0xa1, 0xc0] s
  else if c == 0xa5 then .out 1 [0x5c] s else if c == 0x203e then .out 1 [0x7e] s else .bad 1

def euc2004D (old : Bool) : DecF := eucJ (plane1 old true) (fun a b =>
  match plane2 old a b with | [] => lone (dec x0212D a b) | l => l) fun v => old && bad2000.contains v
def euc2004E (old : Bool) : EncF := asciiE fun a i c fl s =>
  if kana c && !ok (enc x0213E c) && !ok (enc jisxE c) then .out 1 [0x8e, c - 0xfec0] s else
  match x0213 old a i fl (fun c =>
    let v := enc jisxE c
    if ok v then v else if c == 0xff3c then 0x2140 else if c == 0xff5e then 0x2232 else none') with
  | .out n v _ => .out n (eucOut v) s
  | .bad n => .bad n
  | .few => .few
  | .wrong => .wrong

def sjisD : DecF := fun b i s =>
  let c := b[i]!.toNat
  if c < 0x80 then .out 1 [c] s else if 0xa1 ≤ c && c ≤ 0xdf then .out 1 [0xfec0 + c] s else
  if (0x81 ≤ c && c ≤ 0x9f) || (0xe0 ≤ c && c ≤ 0xea) then
    if i + 1 ≥ b.size then .few else
    match unshift c b[i + 1]!.toNat with
    | some (r, k) =>
      let u := if r == 0 && k == 0x40 then 0xff3c else dec x0208D (r + 0x21) k
      if ok u then .out 2 [u] s else .bad 1
    | none => .bad 1
  else .bad 1
def sjisE : EncF := fun a i _ s =>
  let c := a[i]!
  let one (u : Nat) : R (List Nat) := .out 1 [u] s
  if c < 0x80 then one c else if c == 0xa5 then one 0x5c else if c == 0x203e then one 0x7e else if kana c then one (c - 0xfec0)
  else if c > 0xFFFF then .bad 1 else
  let v := enc jisxE c
  let v := if ok v then v else if c == 0xff3c then 0x2140 else none'
  if ok v && v < 0x8000 then .out 1 (shift (v / 256 - 0x21) (v % 256)) s else .bad 1

def x0201rE (c : Nat) : Nat :=
  if c < 0x80 && c != 0x5c && c != 0x7e then c else if c == 0xa5 then 0x5c else if c == 0x203e then 0x7e else none'
def x0201rD (c : Nat) : Nat := if c == 0x5c then 0xa5 else if c == 0x7e then 0x203e else if c < 0x80 then c else none'

def sjis2004D (old : Bool) : DecF := fun b i s =>
  let c := b[i]!.toNat
  if c < 0x80 then .out 1 [x0201rD c] s else if 0xa1 ≤ c && c ≤ 0xdf then .out 1 [0xfec0 + c] s else
  if (0x81 ≤ c && c ≤ 0x9f) || (0xe0 ≤ c && c ≤ 0xfc) then
    if i + 1 ≥ b.size then .few else
    match unshift c b[i + 1]!.toNat with
    | some (r, k) =>
      let l := if r < 0x5e then plane1 old false (r + 0x21) k else
        plane2 old (if r ≥ 0x67 then r + 7 else if r ≥ 0x63 || r == 0x5f then r - 0x37 else r - 0x3d) k
      match l with
      | [] => .bad (if old && r < 0x5e && bad2000.contains (256 * (r + 0x21) + k) then 2 else 1)
      | l => .out 2 l s
    | none => .bad 1
  else .bad 1
def sjis2004E (old : Bool) : EncF := fun a i fl s =>
  let c := a[i]!
  let v := x0201rE c
  if ok v then .out 1 [v] s else if kana c then .out 1 [c - 0xfec0] s else
  match x0213 old a i fl (fun c => low (enc jisxE c)) with
  | .out n v _ =>
    let c1 := v / 256
    let r := if c1 ≥ 0x80 then (if c1 ≥ 0xee then c1 - 0x87 else if c1 ≥ 0xac || c1 == 0xa8 then c1 - 0x49 else c1 - 0x43) else c1 - 0x21
    .out n (shift r (v % 256)) s
  | .bad n => .bad n
  | .few => .few
  | .wrong => .wrong

-- ============================================================
-- ISO 2022
-- ============================================================

/-- A character set that can be designated. -/
structure Desig where
  mark : Nat
  plane : Nat := 0
  width : Nat := 2
  dec : Nat → Nat → List Nat
  enc : Array Nat → Nat → Bool → R Nat

def simpleE (f : Nat → Nat) : Array Nat → Nat → Bool → R Nat := fun a i _ =>
  let v := if a[i]! < 0x10000 then f a[i]! else none'
  if ok v then .out 1 v 0 else .bad 1
def ksx (plane : Nat) : Desig := { mark := 0xC3, plane, dec := fun a b => lone (dec ksx1001D a b), enc := simpleE fun c => low (enc cp949E c) }
def j208 (mark : Nat) : Desig :=
  { mark, dec := fun a b => if a == 0x21 && b == 0x40 then [0xff3c] else lone (dec x0208D a b),
    enc := simpleE fun c => if c == 0xff3c then 0x2140 else low (enc jisxE c) }
def j212 : Desig :=
  { mark := 0xC4, dec := fun a b => lone (dec x0212D a b),
    enc := simpleE fun c => let v := enc jisxE c; if ok v && v ≥ 0x8000 then v - 0x8000 else none' }
def j201r : Desig := { mark := 0x4A, width := 1, dec := fun a _ => lone (x0201rD a), enc := simpleE x0201rE }
def j201k : Desig :=
  { mark := 0x49, width := 1, dec := fun a _ => if 0x21 ≤ a && a ≤ 0x5f then [0xff40 + a] else [], enc := simpleE fun c => if kana c then c - 0xff40 else none' }
def gb : Desig := { mark := 0xC1, dec := fun a b => lone (dec gb2312D a b), enc := simpleE fun c => low (enc gbcommonE c) }
def latin (mark : Nat) : Desig := { mark, plane := 2, width := 1, dec := fun _ _ => [], enc := simpleE fun _ => none' }
/-- Planes of JIS X 0213; `pairs`: only what takes two characters. -/
def j213 (old : Bool) (pairs : Bool) : Desig :=
  { mark := if old then 0xCF else 0xD1, dec := fun a b => plane1' a b, enc := fun a i fl =>
    match x0213 old a i fl (fun c => low (enc jisxE c)) with
    | .out n v s => if v ≥ 0x8000 || (pairs && n != 2) then .bad 1 else .out n v s
    | r => r }
where
  plane1' (a b : Nat) : List Nat :=
    if old && bad2000.contains (256 * a + b) then [] else if a == 0x21 && b == 0x40 then [0xff3c] else plane1 old false a b
def j213p2 (old : Bool) : Desig :=
  { mark := 0xD0, dec := plane2 old, enc := fun a i fl =>
    match x0213 old a i fl (fun c => low (enc jisxE c)) with
    | .out n v s => if v ≥ 0x8000 then .out n (v - 0x8000) s else .bad 1
    | r => r }

structure Iso where
  noShift : Bool := true
  useG2 : Bool := false
  ext : Bool := true
  sets : List Desig

def isoInit : St := 0x42 + 0x42 * 256 + 0x42 * 65536
def shifted (s : St) : Bool := s.at 4 % 2 == 1

def isoE (cf : Iso) : EncF := fun a i fl s => Id.run do
  let c := a[i]!
  if c < 0x80 then
    let p1 := if s.at 0 != 0x42 then [0x1b, 0x28, 0x42] else []
    let p2 := if shifted s then [0x0f] else []
    return .out 1 (p1 ++ p2 ++ [c]) ((s.put 0 0x42).put 4 (s.at 4 / 2 * 2))
  for d in cf.sets do
    match d.enc a i fl with
    | .out n v _ =>
      let m := d.mark % 128
      let mut o := []
      let mut s := s
      if d.plane == 0 then
        if shifted s then
          o := [0x0f]
          s := s.put 4 (s.at 4 / 2 * 2)
        if s.at 0 != d.mark then
          o := o ++ (if d.width == 1 then [0x1b, 0x28, m] else if d.mark == 0xC2 then [0x1b, 0x24, m] else [0x1b, 0x24, 0x28, m])
          s := s.put 0 d.mark
      else
        if s.at 1 != d.mark then
          o := if d.width == 1 then [0x1b, 0x29, m] else [0x1b, 0x24, 0x29, m]
          s := s.put 1 d.mark
        if !shifted s then
          o := o ++ [0x0e]
          s := s.put 4 (s.at 4 + 1)
      return .out n (o ++ (if d.width == 1 then [v] else c16 v)) s
    | .few => return .few
    | _ => pure ()
  return .bad 1
def isoReset (s : St) : List Nat × St :=
  ((if shifted s then [0x0f] else []) ++ (if s.at 0 != 0x42 then [0x1b, 0x28, 0x42] else []), (s.put 0 0x42).put 4 (s.at 4 / 2 * 2))

def escEnd (c : Nat) : Bool := (0x41 ≤ c && c ≤ 0x5a) || c == 0x40

/-- An escape sequence that designates a set. -/
def isoEsc (cf : Iso) (b : ByteArray) (i : Nat) (s : St) : R (List Nat) := Id.run do
  let left := b.size - i
  let at' (k : Nat) := b[i + k]!.toNat
  let mut k := 1
  let mut len := 0
  while k < 16 do
    if k ≥ left then return .few
    if escEnd (at' k) then
      len := k + 1
      break
    if cf.ext && k + 1 < left && at' k == 0x26 && at' (k + 1) == 0x40 then k := k + 2
    k := k + 1
  let (set, g) ← match len with
    | 0 => return .bad 1
    | 3 =>
      if at' 1 == 0x24 then pure (at' 2 + 128, 0)
      else if at' 1 == 0x28 then pure (at' 2, 0)
      else if at' 1 == 0x29 then pure (at' 2, 1)
      else if cf.useG2 && at' 1 == 0x2e then pure (at' 2, 2)
      else return .bad 3
    | 4 =>
      if at' 1 != 0x24 then return .bad 4
      if at' 2 == 0x28 then pure (at' 3 + 128, 0) else if at' 2 == 0x29 then pure (at' 3 + 128, 1) else return .bad 4
    | 6 => if cf.ext && at' 3 == 0x1b && at' 4 == 0x24 && at' 5 == 0x42 then pure (0xC2, 0) else return .bad 6
    | n => return .bad n
  if set != 0x42 && !(cf.sets.any (·.mark == set)) then return .bad len
  return .out len [] (s.put g set)

/-- A character of the set designated to G2. -/
def isoG2 (b : ByteArray) (i : Nat) (s : St) : R (List Nat) :=
  let c := b[i + 2]!.toNat
  match s.at 2 with
  | 0x41 => if c < 0x80 then .out 3 [c + 0x80] s else .bad 3
  | 0x46 =>
    let c := c ^^^ 0x80
    let r (u : Nat) : R (List Nat) := .out 3 [u] s
    if c < 0xa0 then r c else if c < 0xc0 && Nat.testBit 0x288f3bc9 (c - 0xa0) then r c
    else if 0xb4 ≤ c && c ≤ 0xfe && (c ≥ 0xd4 || Nat.testBit 0xbffffd77 (c - 0xb4)) then r (0x2d0 + c)
    else if c == 0xa1 then r 0x2018 else if c == 0xa2 then r 0x2019 else if c == 0xaf then r 0x2015 else .bad 3
  | 0x42 => if c ≥ 0x80 then .bad 3 else .out 3 [c] s
  | _ => .wrong

def isoD (cf : Iso) : DecF := fun b i s =>
  let c := b[i]!.toNat
  let f := s.at 4
  if f / 2 % 2 == 1 then .out 1 [c] (if escEnd c then s.put 4 (f - 2) else s) else
  let plain : R (List Nat) := .out 1 [c] s
  let c2 := b[i + 1]?.getD 0 |>.toNat
  if c == 0x1b then
    if i + 1 ≥ b.size then .few else
    if [0x28, 0x29, 0x24, 0x2e, 0x26].contains c2 then isoEsc cf b i s
    else if cf.useG2 && c2 == 0x4e then (if i + 2 ≥ b.size then .few else isoG2 b i s)
    else .out 1 [c] (s.put 4 (f + 2))
  else if c == 0x0f && !cf.noShift then .out 1 [] (s.put 4 (f / 2 * 2))
  else if c == 0x0e && !cf.noShift then .out 1 [] (s.put 4 (f / 2 * 2 + 1))
  else if c == 10 then .out 1 [c] (s.put 4 (f / 2 * 2))
  else if c < 0x20 then plain
  else if c ≥ 0x80 then .bad 1
  else
    let set := s.at (if f % 2 == 1 then 1 else 0)
    if set == 0x42 then plain else
    match cf.sets.find? (·.mark == set) with
    | none => .wrong
    | some d =>
      if i + d.width > b.size then .few else
      match d.dec c c2 with | [] => .bad d.width | l => .out d.width l s

def isoCodec (v : String) (cf : Iso) : Cdc :=
  { name := "iso2022_" ++ v, dec := isoD cf, enc := isoE cf, init := isoInit, initE := 0x4242, encReset := isoReset,
    decReset := fun s => (s.put 0 0x42).put 4 (s.at 4 / 2 * 2) }

def codecs : List (String × List Cdc) := [
  ("cn", [
    { name := "gb2312", dec := two fun a b => if b ≥ 0x80 then dec gb2312D (a - 0x80) (b - 0x80) else none', enc := oneE (fun c => low (enc gbcommonE c)) euc },
    { name := "gbk", dec := two gbkD, enc := oneE gbkE gbOut },
    { name := "gb18030", dec := gb18030D, enc := gb18030E },
    { name := "hz", dec := hzD, enc := hzE, decReset := fun s => s.put 0 0, encReset := fun s => if s.at 0 != 0 then ([0x7e, 0x7d], s.put 0 0) else ([], s) }]),
  ("hk", [{ name := "big5hkscs", dec := hkD, enc := hkE }]),
  ("iso2022", [
    isoCodec "kr" { noShift := false, ext := false, sets := [ksx 1] },
    isoCodec "jp" { sets := [j208 0xC2, j201r, j208 0xC0] },
    isoCodec "jp_1" { sets := [j208 0xC2, j212, j201r, j208 0xC0] },
    isoCodec "jp_2" { useG2 := true, sets := [j208 0xC2, j212, ksx 0, gb, j201r, j208 0xC0, latin 0x41, latin 0x46] },
    isoCodec "jp_2004" { sets := [j213 false true, j208 0xC2, j213 false false, j213p2 false] },
    isoCodec "jp_3" { sets := [j213 true true, j208 0xC2, j213 true false, j213p2 true] },
    isoCodec "jp_ext" { sets := [j208 0xC2, j212, j201r, j201k, j208 0xC0] }]),
  ("jp", [
    { name := "shift_jis", dec := sjisD, enc := sjisE },
    { name := "cp932", dec := cp932D, enc := cp932E },
    { name := "euc_jp", dec := eucJpD, enc := eucJpE },
    { name := "shift_jis_2004", dec := sjis2004D false, enc := sjis2004E false },
    { name := "euc_jis_2004", dec := euc2004D false, enc := euc2004E false },
    { name := "euc_jisx0213", dec := euc2004D true, enc := euc2004E true },
    { name := "shift_jisx0213", dec := sjis2004D true, enc := sjis2004E true }]),
  ("kr", [
    { name := "euc_kr", dec := eucKrD, enc := eucKrE },
    { name := "cp949", dec := cp949D, enc := oneE (enc cp949E) gbOut },
    { name := "johab", dec := johabD, enc := oneE johabE c16 }]),
  ("tw", [
    { name := "big5", dec := two (dec big5D), enc := oneE (enc big5E) c16 },
    { name := "cp950", dec := two fun a b => let u := dec cp950extD a b; if ok u then u else dec big5D a b,
      enc := oneE (fun c => let v := enc cp950extE c; if ok v then v else enc big5E c) c16 }])]

-- ============================================================
-- Whole texts
-- ============================================================

def illegal : String := "illegal multibyte sequence"
def incomplete : String := "incomplete multibyte sequence"

/-- Ask an error handler, looked for at each error: its answer and where to go on. -/
def askHandler (st : Cell ErrState) (enc : Bool) (errors name : String) (cs : Array Nat) (src : Value) (size s e : Nat) (why : String) : M (Value × Nat) := do
  let k := if enc then EKind.enc else EKind.dec
  if errors == "strict" then codecErr k name src s e why
  let f ← lookupHandler errors
  if let some h ← stdHandlerOf f then
    match ← stdHandler h k name cs (match src with | .bytes b => b | _ => .empty) s e with
    | some r => return r
    | none => refused k h name src s e why
  let (_, r) ← askErr st f k name src s e why
  let bad {α : Type} : M α := typeError s!"{if enc then "encoding" else "decoding"} error handler must return (str, int) tuple"
  let .tuple #[rep, pos] := r.prim | bad
  if !(rep.prim matches .str _ | .wide _) && !(enc && rep.prim matches .bytes _) then bad
  let .int p := pos.prim | bad
  let q := if p < 0 then p + size else p
  if q < 0 || q > size then indexError s!"position {p} from error handler out of bounds"
  return (rep.prim, q.toNat)

def push (out : ByteArray) (l : List Nat) : ByteArray := l.foldl (fun o u => o.push u.toUInt8) out

/-- Decode up to an incomplete sequence: the text, where it stops, the state. One function and not two that call each other: that is no loop for the
compiler, and took the stack of a thread. -/
partial def decodeAll (c : Cdc) (b : ByteArray) (s : St) (st : Cell ErrState) (errors : String) (final : Bool) (i : Nat := 0) (out : String := "") : M (String × Nat × St) := do
  if i ≥ b.size then return (out, i, s) else
  if out.utf8ByteSize > 0x40000 then textRoom out 0x100
  match c.dec b i s with
  | .out n l s => decodeAll c b s st errors final (i + n) (l.foldl pushN out)
  | .wrong => raise "RuntimeError" "internal codec error"
  | r =>
    let bad := match r with | .bad n => n | _ => 0
    if bad == 0 && !final then return (out, i, s)
    let n := if bad == 0 then b.size - i else bad
    let why := if bad == 0 then incomplete else illegal
    if errors == "ignore" then decodeAll c b s st errors final (i + n) out
    else if errors == "replace" then decodeAll c b s st errors final (i + n) (out.push (Char.ofNat 0xFFFD))
    else
      let (r, p) ← askHandler st false errors c.name #[] (.bytes b) b.size i (i + n) why
      decodeAll c b s st errors final p (match r with | .str r | .wide r => out ++ r | _ => out)

mutual
/-- Encode; unless `flush`, stop before a character that waits for the next one. -/
partial def encodeAll (c : Cdc) (text : String) (s : St) (st : Cell ErrState) (errors : String) (flush reset : Bool) : M (ByteArray × Nat × St) := do
  textOk text 12
  let (out, i, s) ← encodeFrom c text (pointsAt text) s st errors flush 0 .empty
  if !reset then return (out, i, s)
  let (l, s) := c.encReset s
  return (push out l, i, s)
partial def encodeFrom (c : Cdc) (text : String) (a : Array Nat) (s : St) (st : Cell ErrState) (errors : String) (flush : Bool) (i : Nat) (out : ByteArray) : M (ByteArray × Nat × St) := do
  if i ≥ a.size then return (out, i, s) else
  if out.size > 0x40000 then bytesRoom out 0x100
  match c.enc a i flush s with
  | .out n l s => encodeFrom c text a s st errors flush (i + n) (push out l)
  | .few => return (out, i, s)
  | .wrong => raise "RuntimeError" "internal codec error"
  | .bad n =>
    if errors == "ignore" then encodeFrom c text a s st errors flush (i + n) out
    else if errors == "replace" then
      match c.enc #[0x3f] 0 false s with
      | .out _ l s => encodeFrom c text a s st errors flush (i + n) (push out l)
      | _ => encodeFrom c text a s st errors flush (i + n) (out.push 0x3f)
    else
      let (r, p) ← askHandler st true errors c.name a (mkText text) a.size i (i + n) illegal
      match r with
      | .str r | .wide r =>
        let (o, _, s) ← encodeAll c r s st "strict" true false
        encodeFrom c text a s st errors flush p (out ++ o)
      | .bytes o => encodeFrom c text a s st errors flush p (out ++ o)
      | _ => encodeFrom c text a s st errors flush p out
end

-- ============================================================
-- Objects
-- ============================================================

instance : Nonempty Cdc := ⟨{ name := "", dec := fun _ _ _ => .few, enc := fun _ _ _ _ => .few }⟩

/-- State of an incremental codec or stream. -/
structure Inc where
  codec : Cdc
  s : St
  errors : String
  text : Option String := none
  bytes : ByteArray := .empty
  stream : Value := .none
instance : Nonempty Inc := ⟨{ codec := Classical.choice inferInstance, s := 0, errors := "" }⟩

initialize codecT : Value ← mkCls "_multibytecodec" "MultibyteCodec"
initialize regNoNew [codecT]
initialize encT : Value ← mkCls "_multibytecodec" "MultibyteIncrementalEncoder"
initialize decT : Value ← mkCls "_multibytecodec" "MultibyteIncrementalDecoder"
initialize readT : Value ← mkCls "_multibytecodec" "MultibyteStreamReader"
initialize writeT : Value ← mkCls "_multibytecodec" "MultibyteStreamWriter"

def errName (v : Value) (f : String) (nullable : Bool) : M String := do
  match v.prim with
  | .unbound => return "strict"
  | .none => if nullable then return "strict" else typeError s!"{f} must be str, not None"
  | .str s | .wide s => return s
  | _ => typeError s!"{f} must be str{if nullable then " or None" else ""}, not {← typeName v}"

def textOf (v : Value) (what : String) : M String := do
  match v.prim with
  | .str s | .wide s => return s
  | _ => match (← strV v) with | s => let _ := what; return s

def encInc (c : Cell Inc) (v : Value) (final : Bool) : M ByteArray := do
  let t ← textOf v "str"
  let x ← c.get
  let t := x.text.getD "" ++ t
  let (o, i, s) ← encodeAll x.codec t x.s (← mkCell {}) x.errors final final
  let rest := spell ((points t).toList.drop i)
  if lenP rest > 2 then raise "UnicodeError" "pending buffer overflow"
  c.set { x with s, text := if rest.isEmpty then none else some rest }
  return o

def decInc (c : Cell Inc) (b : ByteArray) (final : Bool) : M String := do
  let x ← c.get
  let b := if x.bytes.isEmpty then b else x.bytes ++ b
  let (o, i, s) ← decodeAll x.codec b x.s (← mkCell {}) x.errors final
  if b.size - i > 8 then raise "UnicodeError" "pending buffer overflow"
  c.set { x with s, bytes := b.extract i b.size }
  return o

def le (n k : Nat) : ByteArray := ⟨(Array.range k).map fun i => (n >>> (8 * i)).toUInt8⟩
def unle (b : ByteArray) : Nat := b.data.foldr (fun x n => n * 256 + x.toNat) 0
def stateInt (v : Value) (bytes : Nat) : M ByteArray := do
  let .int n := v.prim | typeError s!"argument must be int, not {← typeName v}"
  if n < 0 then raise "OverflowError" "can't convert negative int to unsigned"
  if n ≥ 256 ^ bytes then raise "OverflowError" "int too big to convert"
  return le n.toNat bytes

partial def readWith (c : Cell Inc) (method : String) (n : Int) : M String := do
  if n == 0 then return ""
  let mut out := ""
  let mut hint := n
  repeat
    let x ← c.get
    let r ← callMeth x.stream method (if hint < 0 then #[] else #[.int hint])
    let .bytes b := r.prim | typeError s!"stream function returned a non-bytes object ({← typeName r})"
    out := out ++ (← decInc c b (b.isEmpty || hint < 0))
    if hint < 0 || !out.isEmpty || (b.isEmpty && x.bytes.isEmpty) then break
    if b.isEmpty then break
    hint := 1
  return out

def init : BaseIO Unit := do
  let make (enc : Bool) (cls : Value) (name : String) (e stream : Value) : M Value := do
    let _ := name
    let errors ← errName e s!"{name}() argument {if stream matches .none then 1 else 2}" false
    let k ← getattr cls "codec"
    if !isCls (typeOf k) codecT then typeError "codec is unexpected type"
    let k ← (← payload Cdc k).get
    mkInst cls ({ codec := k, s := if enc then k.initE else k.init, errors, stream } : Inc)
  for t in [encT, decT, readT, writeT] do
    regGet t "errors" (fun v => return mkText (← (← payload Inc v).get).errors) (some fun v x => do
      if x matches .unbound then raise "AttributeError" "cannot delete attribute"
      let some s := x.prim.text? | typeError "errors must be a string"
      (← payload Inc v).modify ({ · with errors := s }))
    reg t "__init__" fun _ _ => return .none
  regNew encT "errors='strict'" (shown := "IncrementalEncoder") fun cls a => make true cls "IncrementalEncoder" a[0]! .none
  regNew decT "errors='strict'" (shown := "IncrementalDecoder") fun cls a => make false cls "IncrementalDecoder" a[0]! .none
  regNew readT "stream, errors='strict'" (shown := "StreamReader") fun cls a => make false cls "StreamReader" a[1]! a[0]!
  regNew writeT "stream, errors='strict'" (shown := "StreamWriter") fun cls a => make true cls "StreamWriter" a[1]! a[0]!
  for t in [readT, writeT] do regGet t "stream" (member := true) fun v => return (← (← payload Inc v).get).stream
  regS codecT "encode" "input, errors=None" fun v a => do
    let c ← (← payload Cdc v).get
    let e ← errName a[1]! "encode() argument 'errors'" true
    let t ← textOf a[0]! "unicode"
    let (o, _, _) ← encodeAll c t c.initE (← mkCell {}) e true true
    return .tuple #[.bytes o, .int (lenP t)]
  regS codecT "decode" "input, errors=None" fun v a => do
    let c ← (← payload Cdc v).get
    withBytes a[0]! fun b => do
      let e ← errName a[1]! "decode() argument 'errors'" true
      let (o, _, _) ← decodeAll c b c.init (← mkCell {}) e true
      return .tuple #[mkText o, .int b.size]
  regS encT "encode" "input, final=False" fun v a => do return .bytes (← encInc (← payload Inc v) a[0]! (← optBool a[1]! false))
  regS encT "getstate" "" fun v _ => do
    let x ← (← payload Inc v).get
    let t ← encUtf8 (x.text.getD "") "strict"
    return .int (unle (⟨#[t.size.toUInt8]⟩ ++ t ++ le x.s 8) : Nat)
  regS encT "setstate" "state, /" fun v a => do
    let b ← stateInt a[0]! 17
    let n := b[0]!.toNat
    if n > 8 then raise "UnicodeError" "pending buffer too large"
    let (t, _) ← decUtf8 (b.extract 1 (1 + n)) "strict"
    (← payload Inc v).modify ({ · with text := if t.isEmpty then none else some t, s := unle (b.extract (1 + n) (9 + n)) })
    return .none
  regS encT "reset" "" fun v _ => do
    (← payload Inc v).modify fun x => { x with text := none, s := (x.codec.encReset x.s).2 }
    return .none
  regS decT "decode" "input, final=False" fun v a => do
    withBytes a[0]! fun b => do return mkText (← decInc (← payload Inc v) b (← optBool a[1]! false))
  regS decT "getstate" "" fun v _ => do
    let x ← (← payload Inc v).get
    return .tuple #[.bytes x.bytes, .int x.s]
  regS decT "setstate" "state, /" fun v a => do
    let .tuple t := a[0]!.prim | typeError s!"setstate() argument must be tuple, not {← typeName a[0]!}"
    let (b, n) ← match t with
      | #[b, n] => match b.prim, n.prim with
        | .bytes b, .int _ => pure (b, n)
        | _, _ => typeError "setstate(): illegal state argument"
      | _ => typeError "setstate(): illegal state argument"
    let s ← stateInt n 8
    if b.size > 8 then raise "UnicodeError" "pending buffer too large"
    (← payload Inc v).modify ({ · with bytes := b, s := unle s })
    return .none
  let resetDec (v : Value) (_ : Array Value) : M Value := do
    (← payload Inc v).modify fun x => { x with bytes := .empty, s := x.codec.decReset x.s }
    return .none
  regS decT "reset" "" resetDec
  regS readT "reset" "" resetDec
  let size (v : Value) : M Int := do
    match v.prim with
    | .unbound | .none => return -1
    | .int _ => ssize v
    | _ => typeError "arg 1 must be an integer"
  regS readT "read" "sizeobj=None, /" fun v a => do return mkText (← readWith (← payload Inc v) "read" (← size a[0]!))
  regS readT "readline" "sizeobj=None, /" fun v a => do return mkText (← readWith (← payload Inc v) "readline" (← size a[0]!))
  regS readT "readlines" "sizehintobj=None, /" fun v a => do
    callMeth (mkText (← readWith (← payload Inc v) "read" (← size a[0]!))) "splitlines" #[.bool true]
  let write (v x : Value) : M Unit := do
    let c ← payload Inc v
    let b ← encInc c x false
    discard <| callMeth (← c.get).stream "write" #[.bytes b]
  regS writeT "write" "strobj, /" fun v a => do write v a[0]!; return .none
  regS writeT "writelines" "lines, /" fun v a => do
    if (← special a[0]! "__getitem__").isNone then typeError "arg must be a sequence object"
    let mut i := 0
    while i < ((← lenOpt a[0]!).getD 0) do
      write v (← getitem a[0]! (.int i))
      i := i + 1
    return .none
  regS writeT "reset" "" fun v _ => do
    let c ← payload Inc v
    let x ← c.get
    let some t := x.text | return .none
    c.set { x with text := none }
    let (o, _, s) ← encodeAll x.codec t x.s (← mkCell {}) x.errors true true
    c.modify ({ · with s })
    if !o.isEmpty then discard <| callMeth x.stream "write" #[.bytes o]
    return .none
  defMod "_multibytecodec" do
    return [("MultibyteIncrementalEncoder", encT), ("MultibyteIncrementalDecoder", decT), ("MultibyteStreamReader", readT), ("MultibyteStreamWriter", writeT),
      ← fnS "_multibytecodec" "__create_codec" "arg, /" fun _ => valueError "argument type invalid"]
  for (loc, cs) in codecs do
    let m := "_codecs_" ++ loc
    defMod m do
      return [← fnS m "getcodec" "encoding, /" fun a => do
        let some n := a[0]!.prim.text? | typeError "encoding name must be a string."
        match cs.find? (·.name == n) with
        | some c => mkInst codecT c
        | none => raise "LookupError" "no such codec is supported."]

initialize init

end LeanPython.VM.Cjk
