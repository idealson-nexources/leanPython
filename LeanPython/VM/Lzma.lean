/- LZMA, LZMA2 and the filters of xz: the layers below the containers. -/
import LeanPython.VM.Zlib
set_option autoImplicit false

namespace LeanPython.VM.Lzma

-- ============================================================
-- Options and layout of the probabilities
-- ============================================================

structure Opts where
  dict : Nat := 8388608
  lc : Nat := 3
  lp : Nat := 0
  pb : Nat := 2
  mode : Nat := 2
  nice : Nat := 64
  mf : Nat := 0x14
  depth : Nat := 0
  deriving Inhabited

/-- Options of a preset: a level from 0 to 9, and the bit 31 for "extreme". -/
def preset (n : Nat) : Option Opts :=
  let level := n % 2147483648
  if level > 9 then none else
    let dict := 1 <<< #[18, 20, 21, 22, 22, 23, 23, 24, 25, 26][level]!
    if n ≥ 2147483648 then some { dict, nice := if level == 3 || level == 5 then 192 else 273, depth := if level == 3 || level == 5 then 0 else 512 }
    else if level ≤ 3 then some { dict, mode := 1, mf := if level == 0 then 3 else 4, nice := if level ≤ 1 then 128 else 273, depth := #[4, 8, 24, 48][level]! }
    else some { dict, nice := if level == 4 then 16 else if level == 5 then 32 else 64 }

def Opts.propsByte (o : Opts) : UInt8 := ((o.pb * 5 + o.lp) * 9 + o.lc).toUInt8
def Opts.setProps (o : Opts) (b : Nat) : Option Opts :=
  let (lc, r) := (b % 9, b / 9)
  if b ≥ 225 || lc + r % 5 > 4 then none else some { o with lc, lp := r % 5, pb := r / 5 }

/-- Dictionary size of an LZMA2 property byte. -/
def dictOf (b : Nat) : Nat := if b == 40 then 0xFFFFFFFF else (2 ||| (b &&& 1)) <<< (b / 2 + 11)

/- Index 0 is not used: `bit` needs the index before. -/
@[inline] def isMatch : Nat := 1
@[inline] def isRep : Nat := 193
@[inline] def isRepG0 : Nat := 205
@[inline] def isRepG1 : Nat := 217
@[inline] def isRepG2 : Nat := 229
@[inline] def isRep0Long : Nat := 241
@[inline] def posSlot : Nat := 433
@[inline] def posSpecial : Nat := 689
@[inline] def alignP : Nat := 817
@[inline] def lenP : Nat := 833
@[inline] def repLenP : Nat := 1347
@[inline] def literalP : Nat := 1861
def Opts.probs (o : Opts) : Array UInt32 := Array.replicate (literalP + (0x300 <<< (o.lc + o.lp))) 1024

-- ============================================================
-- Range decoder
-- ============================================================

/-- Range decoder, with its last result. -/
structure Rc where
  probs : Array UInt32
  range : UInt32
  code : UInt32
  pos : Nat
  v : Nat
  deriving Inhabited

/-- Bytes past the end read as 0: the caller compares `pos` with the end afterwards. -/
@[inline] def byte (b : ByteArray) (i : Nat) : UInt32 := if h : i < b.size then b[i].toUInt32 else 0

partial def treeL (b : ByteArray) (probs : Array UInt32) (range code : UInt32) (pos base m lim : Nat) : Rc :=
  if m ≥ lim then ⟨probs, range, code, pos, m - lim⟩
  else if range < 0x1000000 then treeL b probs (range <<< 8) ((code <<< 8) ||| byte b pos) (pos + 1) base m lim
  else
    let i := base + m
    let p := probs[i]!
    let bound := (range >>> 11) * p
    if code < bound then treeL b (probs.set! i (p + ((2048 - p) >>> 5))) bound code pos base (m * 2) lim
    else treeL b (probs.set! i (p - (p >>> 5))) (range - bound) (code - bound) pos base (m * 2 + 1) lim
@[inline] def tree (b : ByteArray) (r : Rc) (base m lim : Nat) : Rc := match r with | ⟨probs, range, code, pos, _⟩ => treeL b probs range code pos base m lim
@[inline] def bit (b : ByteArray) (r : Rc) (i : Nat) : Rc := tree b r (i - 1) 1 2

/-- `n` bits, least significant first. -/
partial def revL (b : ByteArray) (probs : Array UInt32) (range code : UInt32) (pos base m k n v : Nat) : Rc :=
  if k == n then ⟨probs, range, code, pos, v⟩
  else if range < 0x1000000 then revL b probs (range <<< 8) ((code <<< 8) ||| byte b pos) (pos + 1) base m k n v
  else
    let i := base + m
    let p := probs[i]!
    let bound := (range >>> 11) * p
    if code < bound then revL b (probs.set! i (p + ((2048 - p) >>> 5))) bound code pos base (m * 2) (k + 1) n v
    else revL b (probs.set! i (p - (p >>> 5))) (range - bound) (code - bound) pos base (m * 2 + 1) (k + 1) n (v + (1 <<< k))

partial def directL (b : ByteArray) (probs : Array UInt32) (range code : UInt32) (pos n v : Nat) : Rc :=
  if n == 0 then ⟨probs, range, code, pos, v⟩
  else if range < 0x1000000 then directL b probs (range <<< 8) ((code <<< 8) ||| byte b pos) (pos + 1) n v
  else
    let r := range >>> 1
    if code < r then directL b probs r code pos (n - 1) (v * 2) else directL b probs r (code - r) pos (n - 1) (v * 2 + 1)

/-- Literal after a match: the byte at the last distance helps. -/
partial def matchedL (b : ByteArray) (probs : Array UInt32) (range code : UInt32) (pos base mb offs m : Nat) : Rc :=
  if m ≥ 256 then ⟨probs, range, code, pos, m - 256⟩
  else if range < 0x1000000 then matchedL b probs (range <<< 8) ((code <<< 8) ||| byte b pos) (pos + 1) base mb offs m
  else
    let mb := mb * 2
    let t := mb &&& offs
    let i := base + offs + t + m
    let p := probs[i]!
    let bound := (range >>> 11) * p
    if code < bound then matchedL b (probs.set! i (p + ((2048 - p) >>> 5))) bound code pos base mb (offs - t) (m * 2)
    else matchedL b (probs.set! i (p - (p >>> 5))) (range - bound) (code - bound) pos base mb t (m * 2 + 1)

def norm (b : ByteArray) (r : Rc) : Rc := if r.range < 0x1000000 then { r with range := r.range <<< 8, code := (r.code <<< 8) ||| byte b r.pos, pos := r.pos + 1 } else r

/-- LZMA decoder between two symbols, with the last one: `len = 0` for the literal `lit`; `lit = 256` for the end marker. -/
structure S where
  rc : Rc
  state : Nat := 0
  r0 : Nat := 0
  r1 : Nat := 0
  r2 : Nat := 0
  r3 : Nat := 0
  len : Nat := 0
  lit : Nat := 0
  deriving Inhabited

def lenOf (b : ByteArray) (r : Rc) (base ps : Nat) : Rc :=
  let r := bit b r base
  if r.v == 0 then tree b r (base + 2 + ps * 8) 1 8
  else
    let r := bit b r (base + 1)
    if r.v == 0 then
      let r := tree b r (base + 130 + ps * 8) 1 8
      { r with v := r.v + 8 }
    else
      let r := tree b r (base + 258) 1 256
      { r with v := r.v + 16 }

/-- One symbol. `out` holds the past, `total` the position it is at, modulo 16. -/
def sym (o : Opts) (b out : ByteArray) (start total : Nat) (s : S) : S :=
  match s with
  | ⟨rc, state, r0, r1, r2, r3, _, _⟩ =>
    let ps := total &&& ((1 <<< o.pb) - 1)
    let r := bit b rc (isMatch + state * 16 + ps)
    if r.v == 0 then
      let prev := if out.size == start then 0 else out[out.size - 1]!.toNat
      let base := literalP + 0x300 * (((total &&& ((1 <<< o.lp) - 1)) <<< o.lc) + (prev >>> (8 - o.lc)))
      let r := if state < 7 then tree b r base 1 256 else match r with
        | ⟨probs, range, code, pos, _⟩ => matchedL b probs range code pos base (if r0 < out.size then out[out.size - 1 - r0]!.toNat else 0) 0x100 1
      let v := r.v
      ⟨r, if state < 4 then 0 else if state < 10 then state - 3 else state - 6, r0, r1, r2, r3, 0, v⟩
    else
      let r := bit b r (isRep + state)
      if r.v == 0 then
        let r := lenOf b r lenP ps
        let len := r.v + 2
        let r := tree b r (posSlot + 64 * min r.v 3) 1 64
        let slot := r.v
        let state := if state < 7 then 7 else 10
        if slot < 4 then ⟨r, state, slot, r0, r1, r2, len, 0⟩
        else
          let n := slot / 2 - 1
          let d := (2 ||| (slot &&& 1)) <<< n
          if slot < 14 then
            let r := match r with | ⟨probs, range, code, pos, _⟩ => revL b probs range code pos (posSpecial + d - slot - 1 + 1) 1 0 n 0
            let v := r.v
            ⟨r, state, d + v, r0, r1, r2, len, 0⟩
          else
            let r := match r with | ⟨probs, range, code, pos, _⟩ => directL b probs range code pos (n - 4) 0
            let hi := r.v
            let r := match r with | ⟨probs, range, code, pos, _⟩ => revL b probs range code pos alignP 1 0 4 0
            let v := d + hi * 16 + r.v
            ⟨r, state, v, r0, r1, r2, len, if v == 0xFFFFFFFF then 256 else 0⟩
      else
        let r := bit b r (isRepG0 + state)
        if r.v == 0 then
          let r := bit b r (isRep0Long + state * 16 + ps)
          if r.v == 0 then ⟨r, if state < 7 then 9 else 11, r0, r1, r2, r3, 1, 0⟩
          else
            let r := lenOf b r repLenP ps
            let len := r.v + 2
            ⟨r, if state < 7 then 8 else 11, r0, r1, r2, r3, len, 0⟩
        else
          let r := bit b r (isRepG1 + state)
          let which := r.v
          let r := if which == 0 then r else bit b r (isRepG2 + state)
          let g2 := r.v
          let r := lenOf b r repLenP ps
          let len := r.v + 2
          let state := if state < 7 then 8 else 11
          if which == 0 then ⟨r, state, r1, r0, r2, r3, len, 0⟩
          else if g2 == 0 then ⟨r, state, r2, r0, r1, r3, len, 0⟩
          else ⟨r, state, r3, r0, r1, r2, len, 0⟩

partial def copyPast (out : ByteArray) (from_ n : Nat) : ByteArray := if n == 0 then out else copyPast (out.push out[from_]!) (from_ + 1) (n - 1)

inductive Stop where
  | input
  /-- Enough output. -/
  | room
  | finished
  | bad
  deriving Inhabited, BEq

/-- Symbols until `out` has `want` bytes, the end marker, or the end of the input at `limit`. A match beyond `most` is an error. -/
partial def codes (o : Opts) (b : ByteArray) (limit want most start off dict : Nat) (s : S) (out : ByteArray) : S × ByteArray × Stop :=
  -- the same four lines twice, and not a function for them: two that call each other are no loop for the compiler, and took the stack of a thread
  if out.size ≥ want then (s, out, .room)
  else if s.rc.pos + 20 ≤ limit then
    let s := sym o b out start (out.size + off) s
    if s.len == 0 then codes o b limit want most start off dict s (out.push s.lit.toUInt8)
    else if s.lit == 256 then (s, out, .finished)
    else if s.r0 ≥ min dict (out.size - start) || out.size + s.len > most then (s, out, .bad)
    else codes o b limit want most start off dict s (copyPast out (out.size - 1 - s.r0) s.len)
  else
    -- `s` is still there to start again with more input
    let t := sym o b out start (out.size + off) s
    if t.rc.pos > limit then (s, out, .input)
    else if t.len == 0 then codes o b limit want most start off dict t (out.push t.lit.toUInt8)
    else if t.lit == 256 then (t, out, .finished)
    else if t.r0 ≥ min dict (out.size - start) || out.size + t.len > most then (t, out, .bad)
    else codes o b limit want most start off dict t (copyPast out (out.size - 1 - t.r0) t.len)

-- ============================================================
-- LZMA and LZMA2 streams
-- ============================================================

inductive Phase where
  /-- Before the five bytes that start a range decoder. -/
  | init
  | codes
  /-- All output there: the coder must end. -/
  | last
  /-- LZMA2: before a control byte. -/
  | control
  /-- LZMA2: a chunk stored as it is. -/
  | copy
  | finished
  deriving Inhabited, BEq

structure Lz where
  two : Bool := false
  o : Opts := {}
  s : S := default
  phase : Phase := .init
  /-- Output, with enough of the past; from `taken` on it is new. -/
  out : ByteArray := .empty
  taken : Nat := 0
  /-- Start of the dictionary in `out`, and what to add to positions in `out`. -/
  start : Nat := 0
  off : Nat := 0
  /-- Size of `out` at the end of the data or chunk. -/
  most : Option Nat := none
  /-- LZMA2: end of the chunk in the input; what the next chunk has to reset. -/
  cend : Nat := 0
  needDict : Bool := true
  needProps : Bool := true
  deriving Inhabited

def Lz.fresh (z : Lz) : Lz := { z with s := { rc := ⟨z.o.probs, 0, 0, 0, 0⟩ } }

/-- `pos` is the position in the input; returns the next one. New output stops at `want` bytes or a little after. -/
partial def Lz.run (z : Lz) (b : ByteArray) (pos want : Nat) : Lz × Nat × Stop :=
  if z.out.size - z.taken ≥ want then (z, pos, .room) else
  match z.phase with
  | .finished => (z, pos, .finished)
  | .init =>
    if pos < b.size && b[pos]! != 0 then (z, pos, .bad) else
    if b.size < pos + 5 then (z, pos, .input) else
    if z.two && z.cend < pos + 5 then (z, pos, .bad) else
      let code := (byte b (pos + 1) <<< 24) ||| (byte b (pos + 2) <<< 16) ||| (byte b (pos + 3) <<< 8) ||| byte b (pos + 4)
      Lz.run { z with phase := .codes, s := { z.s with rc := { z.s.rc with range := 0xFFFFFFFF, code } } } b (pos + 5) want
  | .codes =>
    let limit := if z.two then min b.size z.cend else b.size
    let most := z.most.getD (2 ^ 63)
    let goal := min most (z.taken + want)
    let ⟨two, o, s, _, out, taken, start, off, most', cend, nd, np⟩ := z
    let dict := (max o.dict 4096 + 15) / 16 * 16
    let (s, out, st) := codes o b limit goal most start off dict { s with rc := { s.rc with pos } } out
    let pos := s.rc.pos
    let z : Lz := { two, o, s, phase := .codes, out, taken, start, off, most := most', cend, needDict := nd, needProps := np }
    match st with
    | .bad => (z, pos, .bad)
    | .input => if two && cend ≤ b.size then (z, pos, .bad) else (z, pos, .input)
    | .finished =>
      let r := norm b s.rc
      if two || r.code != 0 then (z, pos, .bad)
      else if r.pos > b.size then ({ z with phase := .last, most := some out.size }, pos, .input)
      else ({ z with phase := .finished }, r.pos, .finished)
    | .room => if out.size ≥ most then Lz.run { z with phase := .last } b pos want else (z, pos, .room)
  | .last =>
    let r := norm b { z.s.rc with pos }
    let limit := if z.two then min b.size z.cend else b.size
    if r.pos > limit then (z, pos, if z.two && z.cend ≤ b.size then .bad else .input)
    else if z.two then (if r.code != 0 || r.pos != z.cend then (z, pos, .bad) else Lz.run { z with phase := .control, most := none, s := { z.s with rc := r } } b r.pos want)
    else if r.code == 0 then ({ z with phase := .finished }, r.pos, .finished)
    else
      -- the size was known, but there may still be an end marker
      let t := sym z.o b z.out z.start (z.out.size + z.off) { z.s with rc := r }
      let e := norm b t.rc
      if e.pos > b.size then (z, pos, .input)
      else if t.lit == 256 && t.len != 0 && e.code == 0 then ({ z with phase := .finished }, e.pos, .finished)
      else (z, pos, .bad)
  | .control =>
    if pos ≥ b.size then (z, pos, .input) else
    let c := b[pos]!.toNat
    if c == 0 then ({ z with phase := .finished }, pos + 1, .finished)
    else if c > 2 && c < 128 then (z, pos, .bad)
    else
      let reset := c ≥ 0xE0 || c == 1
      if z.needDict && !reset then (z, pos, .bad) else
      let z := if reset then { z with needDict := false, needProps := true, start := z.out.size, off := (16 - z.out.size % 16) % 16 } else z
      let be (i : Nat) : Nat := (byte b (pos + i)).toNat * 256 + (byte b (pos + i + 1)).toNat
      if c < 128 then
        if b.size < pos + 3 then (z, pos, .input) else Lz.run { z with phase := .copy, most := some (z.out.size + be 1 + 1) } b (pos + 3) want
      else
        if z.needProps && c < 0xC0 then (z, pos, .bad) else
        let n := if c ≥ 0xC0 then 6 else 5
        if b.size < pos + n then (z, pos, .input) else
        match if c ≥ 0xC0 then z.o.setProps b[pos + 5]!.toNat else some z.o with
        | none => (z, pos, .bad)
        | some o =>
          let z := { z with o, needProps := false }
          let z := if c ≥ 0xA0 then z.fresh else z
          Lz.run { z with phase := .init, most := some (z.out.size + (c &&& 0x1F) * 65536 + be 1 + 1), cend := pos + n + be 3 + 1 } b (pos + n) want
  | .copy =>
    let n := min (b.size - pos) (z.most.getD 0 - z.out.size)
    let z := { z with out := b.copySlice pos z.out z.out.size n (exact := false) }
    if z.out.size == z.most.getD 0 then Lz.run { z with phase := .control, most := none } b (pos + n) want else (z, pos + n, .input)

/-- New output; what the dictionary no longer needs is dropped. -/
def Lz.take (z : Lz) : ByteArray × Lz :=
  let n := z.out.size
  let new := z.out.extract z.taken n
  let keep := max z.o.dict 4096 + 32
  if n > 2 * keep + 0x100000 then
    -- a multiple of 16 keeps the positions
    let k := (n - keep) / 16 * 16
    (new, { z with out := z.out.extract k n, taken := n - k, start := z.start - k, most := z.most.map (· - k) })
  else (new, { z with taken := n })

-- ============================================================
-- Filters
-- ============================================================

inductive Kind where | delta | x86 | powerpc | ia64 | arm | armthumb | sparc deriving Inhabited, BEq
structure Filter where
  kind : Kind
  encode : Bool := false
  /-- Distance of the delta filter. -/
  dist : Nat := 1
  /-- Position in the data, modulo 2^32. -/
  now : UInt32 := 0
  mask : UInt32 := 0
  prev : UInt32 := 0xFFFFFFFB
  /-- Past of the delta filter, or bytes that wait for the next ones. -/
  tail : ByteArray := .empty
  deriving Inhabited

@[inline] def u (b : ByteArray) (i : Nat) : UInt32 := b[i]!.toUInt32
@[inline] def rel (enc : Bool) (src pos : UInt32) : UInt32 := if enc then src + pos else src - pos

/-- Changes the branches of `b`; returns how many bytes are settled. -/
partial def branches (f : Filter) (b : ByteArray) : ByteArray × Nat × Filter :=
  match f.kind with
  | .delta => (b, b.size, f)
  | .powerpc => every 4 4 fun b i pos =>
      if u b i >>> 2 == 0x12 && u b (i + 3) &&& 3 == 1 then
        let d := rel f.encode (((u b i &&& 3) <<< 24) ||| (u b (i + 1) <<< 16) ||| (u b (i + 2) <<< 8) ||| (u b (i + 3) &&& 0xFC)) pos
        (((b.set! i (((d >>> 24) &&& 3) ||| 0x48).toUInt8).set! (i + 1) (d >>> 16).toUInt8).set! (i + 2) (d >>> 8).toUInt8).set! (i + 3) ((d &&& 0xFC) ||| 1).toUInt8
      else b
  | .arm => every 4 4 fun b i pos =>
      if u b (i + 3) == 0xEB then
        let d := rel f.encode (((u b (i + 2) <<< 16) ||| (u b (i + 1) <<< 8) ||| u b i) <<< 2) (pos + 8) >>> 2
        ((b.set! i d.toUInt8).set! (i + 1) (d >>> 8).toUInt8).set! (i + 2) (d >>> 16).toUInt8
      else b
  | .armthumb => thumb b 0
  | .sparc => every 4 4 fun b i pos =>
      if (u b i == 0x40 && u b (i + 1) &&& 0xC0 == 0) || (u b i == 0x7F && u b (i + 1) &&& 0xC0 == 0xC0) then
        let d := rel f.encode (((u b i <<< 24) ||| (u b (i + 1) <<< 16) ||| (u b (i + 2) <<< 8) ||| u b (i + 3)) <<< 2) pos >>> 2
        let d := ((((0 : UInt32) - ((d >>> 22) &&& 1)) <<< 22) &&& 0x3FFFFFFF) ||| (d &&& 0x3FFFFF) ||| 0x40000000
        (((b.set! i (d >>> 24).toUInt8).set! (i + 1) (d >>> 16).toUInt8).set! (i + 2) (d >>> 8).toUInt8).set! (i + 3) d.toUInt8
      else b
  | .ia64 => every 16 16 fun b i pos => Id.run do
      let m := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 6, 6, 0, 0, 7, 7, 4, 4, 0, 0, 4, 4, 0, 0][(u b i &&& 0x1F).toNat]!
      let mut b := b
      for slot in [0:3] do
        if (m >>> slot) &&& 1 == 1 then
          let at' := 5 + 41 * slot
          let (p, r) := (i + at' / 8, at' % 8)
          let word := (List.range 6).foldl (fun a j => a + (b[p + j]!.toNat <<< (8 * j))) 0
          let n := word >>> r
          if (n >>> 37) &&& 0xF == 5 && (n >>> 9) &&& 7 == 0 then
            let src := (((n >>> 13) &&& 0xFFFFF) ||| (((n >>> 36) &&& 1) <<< 20)).toUInt32 <<< 4
            let d := (rel f.encode src pos >>> 4).toNat
            let n := (n - (n &&& (0x8FFFFF <<< 13))) ||| ((d &&& 0xFFFFF) <<< 13) ||| ((d &&& 0x100000) <<< 16)
            let word := (word &&& ((1 <<< r) - 1)) ||| (n <<< r)
            for j in [0:6] do b := b.set! (p + j) (word >>> (8 * j)).toUInt8
      return b
  | .x86 => if b.size < 5 then (b, 0, f) else x86 b 0 f.mask (if f.now - f.prev > 5 then f.now - 5 else f.prev)
where
  every (size step : Nat) (g : ByteArray → Nat → UInt32 → ByteArray) (i : Nat := 0) (b : ByteArray := b) : ByteArray × Nat × Filter :=
    if i + size > b.size then (b, i, f) else every size step g (i + step) (g b i (f.now + i.toUInt32))
  thumb (b : ByteArray) (i : Nat) : ByteArray × Nat × Filter :=
    if i + 4 > b.size then (b, i, f)
    else if u b (i + 1) &&& 0xF8 == 0xF0 && u b (i + 3) &&& 0xF8 == 0xF8 then
      let d := rel f.encode ((((u b (i + 1) &&& 7) <<< 19) ||| (u b i <<< 11) ||| ((u b (i + 3) &&& 7) <<< 8) ||| u b (i + 2)) <<< 1) (f.now + i.toUInt32 + 4) >>> 1
      thumb ((((b.set! (i + 1) (((d >>> 19) &&& 7) ||| 0xF0).toUInt8).set! i (d >>> 11).toUInt8).set! (i + 3) (((d >>> 8) &&& 7) ||| 0xF8).toUInt8).set! (i + 2) d.toUInt8) (i + 4)
    else thumb b (i + 2)
  ends (x : UInt32) : Bool := x == 0 || x == 0xFF
  x86 (b : ByteArray) (i : Nat) (mask prev : UInt32) : ByteArray × Nat × Filter :=
    if i + 5 > b.size then (b, i, { f with mask, prev })
    else if u b i &&& 0xFE != 0xE8 then x86 b (i + 1) mask prev
    else
      let here := f.now + i.toUInt32
      let gap := here - prev
      let mask := if gap > 5 then 0 else (List.range gap.toNat).foldl (fun (m : UInt32) _ => (m &&& 0x77) <<< 1) mask
      let top := u b (i + 4)
      if ends top && #[true, true, true, false, true, false, false, false][((mask >>> 1) &&& 7).toNat]! && mask >>> 1 < 0x10 then
        let src := u b (i + 1) ||| (u b (i + 2) <<< 8) ||| (u b (i + 3) <<< 16) ||| (top <<< 24)
        let d := dest src (here + 5) mask
        x86 ((((b.set! (i + 1) d.toUInt8).set! (i + 2) (d >>> 8).toUInt8).set! (i + 3) (d >>> 16).toUInt8).set! (i + 4) ((0 : UInt8) - ((d >>> 24) &&& 1).toUInt8)) (i + 5) 0 here
      else x86 b (i + 1) (mask ||| 1 ||| (if ends top then 0x10 else 0)) here
  dest (src pos mask : UInt32) : UInt32 :=
    let d := rel f.encode src pos
    if mask == 0 then d else
      let k := (#[0, 1, 2, 2, 3, 3, 3, 3] : Array UInt32)[(mask >>> 1).toNat]!
      if ends ((d >>> (24 - k * 8)) &&& 0xFF) then dest (d ^^^ (((1 : UInt32) <<< (32 - k * 8)) - 1)) pos mask else d

partial def Filter.run (f : Filter) (b : ByteArray) (last : Bool) : ByteArray × Filter :=
  if f.kind == .delta then
    let past := if f.tail.isEmpty then ByteArray.mk (Array.replicate f.dist 0) else f.tail
    if f.encode then
      let all := past ++ b
      (diff all f.dist (.emptyWithCapacity b.size) , { f with tail := all.extract (all.size - f.dist) all.size })
    else
      let all := sum past b 0 f.dist
      (all.extract f.dist all.size, { f with tail := all.extract (all.size - f.dist) all.size })
  else
    let (b, n, f) := branches f (f.tail ++ b)
    if last then (b, f) else (b.extract 0 n, { f with now := f.now + n.toUInt32, tail := b.extract n b.size })
where
  diff (all : ByteArray) (i : Nat) (out : ByteArray) : ByteArray := if i ≥ all.size then out else diff all (i + 1) (out.push (all[i]! - all[i - f.dist]!))
  sum (all b : ByteArray) (i d : Nat) : ByteArray := if i ≥ b.size then all else sum (all.push (b[i]! + all[all.size - d]!)) b (i + 1) d

def filterAll (fs : Array Filter) (b : ByteArray) (last : Bool) : ByteArray × Array Filter := Id.run do
  let mut b := b
  let mut r := #[]
  for f in fs do
    let (b', f') := f.run b last
    b := b'
    r := r.push f'
  return (b, r)

-- ============================================================
-- Range encoder
-- ============================================================

structure Re where
  probs : Array UInt32
  low : UInt64 := 0
  range : UInt32 := 0xFFFFFFFF
  cache : UInt8 := 0
  size : Nat := 1
  out : ByteArray := .empty
  deriving Inhabited

partial def pushN (b : ByteArray) (x : UInt8) (n : Nat) : ByteArray := if n == 0 then b else pushN (b.push x) x (n - 1)
def Re.shift (e : Re) : Re :=
  let ⟨probs, low, range, cache, size, out⟩ := e
  let next := (low &&& 0x00FFFFFF) <<< 8
  if low < 0xFF000000 || low > 0xFFFFFFFF then
    let carry := (low >>> 32).toUInt8
    ⟨probs, next, range, (low >>> 24).toUInt8, 1, pushN (out.push (cache + carry)) (0xFF + carry) (size - 1)⟩
  else ⟨probs, next, range, cache, size + 1, out⟩
@[inline] def Re.norm (e : Re) : Re := if e.range < 0x1000000 then ({ e with range := e.range <<< 8 }).shift else e
def Re.bit (e : Re) (i : Nat) (v : Bool) : Re :=
  let ⟨probs, low, range, cache, size, out⟩ := e.norm
  let p := probs[i]!
  let bound := (range >>> 11) * p
  if v then ⟨probs.set! i (p - (p >>> 5)), low + bound.toUInt64, range - bound, cache, size, out⟩
  else ⟨probs.set! i (p + ((2048 - p) >>> 5)), low, bound, cache, size, out⟩
partial def Re.tree (e : Re) (base m n v : Nat) : Re :=
  if n == 0 then e else
    let b := v.testBit (n - 1)
    (e.bit (base + m) b).tree base (m * 2 + (if b then 1 else 0)) (n - 1) v
partial def Re.rev (e : Re) (base m n v : Nat) : Re := if n == 0 then e else (e.bit (base + m) (v % 2 == 1)).rev base (m * 2 + v % 2) (n - 1) (v / 2)
partial def Re.direct (e : Re) (n v : Nat) : Re :=
  if n == 0 then e else
    let e := e.norm
    let r := e.range >>> 1
    ({ e with range := r, low := if v.testBit (n - 1) then e.low + r.toUInt64 else e.low } : Re).direct (n - 1) v
partial def Re.matched (e : Re) (base mb offs m n v : Nat) : Re :=
  if n == 0 then e else
    let mb := mb * 2
    let t := mb &&& offs
    let b := v.testBit (n - 1)
    (e.bit (base + offs + t + m) b).matched base mb (if b then t else offs - t) (m * 2 + (if b then 1 else 0)) (n - 1) v
def Re.flush (e : Re) : Re := e.norm.shift.shift.shift.shift.shift
def Re.len (e : Re) (base ps n : Nat) : Re :=
  if n < 8 then (e.bit base false).tree (base + 2 + ps * 8) 1 3 n
  else if n < 16 then ((e.bit base true).bit (base + 1) false).tree (base + 130 + ps * 8) 1 3 (n - 8)
  else ((e.bit base true).bit (base + 1) true).tree (base + 258) 1 8 (n - 16)

def slotOf (d : Nat) : Nat := if d < 4 then d else let n := Nat.log2 d; 2 * n + ((d >>> (n - 1)) &&& 1)

-- ============================================================
-- LZMA encoder
-- ============================================================

/-- Encoder. Positions count from the start of the data; `buf`, `son` and `reps` are about what follows `base`. The parsing is
that of the fast mode of liblzma, for every preset, with hash chains. -/
structure Enc where
  o : Opts
  re : Re
  state : Nat := 0
  reps : Array Nat := #[0, 0, 0, 0]
  buf : ByteArray := .empty
  base : Nat := 0
  /-- Next position to look for matches at, and how many before it are not encoded yet. -/
  pos : Nat := 0
  ahead : Nat := 0
  /-- Positions are kept plus one; 0 is none. -/
  h2 : Array Nat := #[]
  h3 : Array Nat := #[]
  h4 : Array Nat := #[]
  son : Array Nat := #[]
  /-- Matches at the last position: lengths and distances. -/
  found : Array (Nat × Nat) := #[]
  best : Nat := 0
  deriving Inhabited

def Opts.depthOf (o : Opts) : Nat := if o.depth != 0 then min o.depth 200 else if o.mf ≥ 0x10 then 16 + o.nice / 4 else 4 + o.nice / 4

@[specialize] partial def same (b : ByteArray) (i j n max : Nat) : Nat := if n < max && b[i + n]! == b[j + n]! then same b i j (n + 1) max else n

/-- Matches along the chain. -/
partial def chain (b : ByteArray) (son : Array Nat) (base cur dict lim : Nat) (depth best : Nat) (m : Nat) (r : Array (Nat × Nat)) : Array (Nat × Nat) :=
  if depth == 0 || m ≤ base || cur + base + 1 - m ≥ dict then r else
    let p := m - 1 - base
    let next := son[p]!
    if b[p + best]! == b[cur + best]! && b[p]! == b[cur]! then
      let n := same b p cur 1 lim
      if n > best then
        let r := r.push (n, cur - p - 1)
        if n == lim then r else chain b son base cur dict lim (depth - 1) n next r
      else chain b son base cur dict lim (depth - 1) best next r
    else chain b son base cur dict lim (depth - 1) best next r

/-- Enters the current position in the tables; returns where its hashes were seen before. -/
@[inline] def Enc.enter (e : Enc) (cur : Nat) : (Nat × Nat × Nat) × Enc :=
  let t := Zlib.crcTab[e.buf[cur]!.toNat]! ^^^ u e.buf (cur + 1)
  let x := t ^^^ (u e.buf (cur + 2) <<< 8)
  let i2 := (t &&& 1023).toNat
  let i3 := (x &&& 0xFFFF).toNat
  let i4 := (x ^^^ (Zlib.crcTab[e.buf[cur + 3]!.toNat]! <<< 5)).toNat &&& (e.h4.size - 1)
  let p := e.pos + 1
  let a := e.h2[i2]!
  let b := e.h3[i3]!
  let c := e.h4[i4]!
  ((a, b, c), { e with h2 := e.h2.set! i2 p, h3 := e.h3.set! i3 p, h4 := e.h4.set! i4 p, son := e.son.push c, pos := p, ahead := e.ahead + 1 })

/-- Looks for matches at the next position. -/
def Enc.find (e : Enc) : Enc := Id.run do
  let cur := e.pos - e.base
  let avail := e.buf.size - cur
  if avail < 4 then return { e with pos := e.pos + 1, ahead := e.ahead + 1, son := e.son.push 0, found := #[], best := 0 }
  let lim := min avail e.o.nice
  let dict := e.o.dict + 1
  let ((a, b, c), e) := e.enter cur
  let base := e.base
  let mut r := #[]
  let mut best := 1
  let mut from_ := a
  let near (m : Nat) : Bool := m > base && cur + base + 1 - m < dict && e.buf[m - 1 - base]! == e.buf[cur]!
  if near a then
    best := 2
    r := r.push (2, cur + base - a)
  if a != b && near b then
    best := 3
    r := r.push (3, cur + base - b)
    from_ := b
  if !r.isEmpty then
    best := same e.buf (from_ - 1 - base) cur best lim
    r := r.set! (r.size - 1) (best, r[r.size - 1]!.2)
  if best < lim || r.isEmpty then r := chain e.buf e.son base cur dict lim e.o.depthOf (max best 3) c r
  let top := match r.back? with
    | some (n, d) => if n == e.o.nice then same e.buf (cur - d - 1) cur n (min avail 273) else n
    | none => 0
  return { e with found := r, best := top }

partial def Enc.skip (e : Enc) (n : Nat) : Enc :=
  if n == 0 then e else
    let cur := e.pos - e.base
    if e.buf.size - cur < 4 then Enc.skip { e with pos := e.pos + 1, ahead := e.ahead + 1, son := e.son.push 0 } (n - 1) else (e.enter cur).2.skip (n - 1)

@[inline] def far (small big : Nat) : Bool := small < big >>> 7

/-- Longest match at a repeated distance, or the first that is long enough: which, and its length. -/
def bestRep (e : Enc) (cur avail : Nat) : Nat × Nat := Id.run do
  let mut len := 0
  let mut rep := 0
  for i in [0:4] do
    let d := e.reps[i]!
    if d < cur then
      let n := same e.buf (cur - d - 1) cur 0 avail
      if n ≥ e.o.nice then return (i, n)
      if n ≥ 2 && n > len then
        rep := i
        len := n
  return (rep, len)

/-- What to encode next: (distance + 4, or the number of a repeated distance, or none for a literal) and a length. -/
def Enc.choose (e : Enc) : (Option Nat × Nat) × Enc := Id.run do
  let mut e := if e.ahead == 0 then e.find else e
  let cur := e.pos - e.base - 1
  let avail := min (e.buf.size - cur) 273
  if avail < 2 then return ((none, 1), e)
  let (rep, repLen) := bestRep e cur avail
  -- decided before the call: `e` must not be shared when the tables change
  if repLen ≥ e.o.nice then return ((some rep, repLen), e.skip (repLen - 1))
  let mut len := e.best
  let ms := e.found
  if len ≥ e.o.nice then
    let d := ms[ms.size - 1]!.2
    return ((some (d + 4), len), e.skip (len - 1))
  let mut main := 0
  if len ≥ 2 then
    let mut k := ms.size - 1
    main := ms[k]!.2
    while k > 0 && len == ms[k - 1]!.1 + 1 && far ms[k - 1]!.2 main do
      k := k - 1
      len := ms[k]!.1
      main := ms[k]!.2
    if len == 2 && main ≥ 0x80 then len := 1
  if repLen ≥ 2 && (repLen + 1 ≥ len || (repLen + 2 ≥ len && main > 512) || (repLen + 3 ≥ len && main > 32768)) then
    return ((some rep, repLen), e.skip (repLen - 1))
  if len < 2 || avail ≤ 2 then return ((none, 1), e)
  e := e.find
  if e.best ≥ 2 then
    let d := e.found[e.found.size - 1]!.2
    let n := e.best
    if (n ≥ len && d < main) || (n == len + 1 && !far main d) || n > len + 1 || (n + 1 ≥ len && len ≥ 3 && far d main) then return ((none, 1), e)
  let c := cur + 1
  let lim := max 2 (len - 1)
  let rs := e.reps
  if [0, 1, 2, 3].any fun i => rs[i]! < c && c + lim ≤ e.buf.size && same e.buf (c - rs[i]! - 1) c 0 lim == lim then return ((none, 1), e)
  return ((some (main + 4), len), e.skip (len - 2))

/-- Encodes the symbol chosen for the first position not encoded yet. -/
def Enc.emit (e : Enc) (what : Option Nat) (len : Nat) : Enc :=
  let at' := e.pos - e.ahead
  let cur := at' - e.base
  let o := e.o
  let ps := at' &&& ((1 <<< o.pb) - 1)
  let ⟨_, re, state, reps, buf, base, pos, ahead, h2, h3, h4, son, found, best⟩ := e
  let r0 := reps[0]!
  match what with
  | none =>
    let c := buf[cur]!.toNat
    let prev := if cur == 0 then 0 else buf[cur - 1]!.toNat
    let lit := literalP + 0x300 * (((at' &&& ((1 <<< o.lp) - 1)) <<< o.lc) + (prev >>> (8 - o.lc)))
    let re := re.bit (isMatch + state * 16 + ps) false
    let re := if state < 7 then re.tree lit 1 8 c else re.matched lit buf[cur - 1 - r0]!.toNat 0x100 1 8 c
    ⟨o, re, if state < 4 then 0 else if state < 10 then state - 3 else state - 6, reps, buf, base, pos, ahead - 1, h2, h3, h4, son, found, best⟩
  | some k =>
    let re := re.bit (isMatch + state * 16 + ps) true
    if k ≥ 4 then
      let d := k - 4
      let re := ((re.bit (isRep + state) false).len lenP ps (len - 2))
      let slot := slotOf d
      let re := re.tree (posSlot + 64 * min (len - 2) 3) 1 6 slot
      let re := if slot < 4 then re else
        let n := slot / 2 - 1
        let b := (2 ||| (slot &&& 1)) <<< n
        if slot < 14 then re.rev (posSpecial + b - slot) 1 n (d - b) else (re.direct (n - 4) ((d - b) >>> 4)).rev alignP 1 4 (d &&& 15)
      ⟨o, re, if state < 7 then 7 else 10, #[d, r0, reps[1]!, reps[2]!], buf, base, pos, ahead - len, h2, h3, h4, son, found, best⟩
    else
      let re := re.bit (isRep + state) true
      let re := if k == 0 then (re.bit (isRepG0 + state) false).bit (isRep0Long + state * 16 + ps) (len != 1)
        else
          let re := re.bit (isRepG0 + state) true
          if k == 1 then re.bit (isRepG1 + state) false else (re.bit (isRepG1 + state) true).bit (isRepG2 + state) (k == 3)
      let reps := if k == 0 then reps else if k == 1 then #[reps[1]!, r0, reps[2]!, reps[3]!] else if k == 2 then #[reps[2]!, r0, reps[1]!, reps[3]!]
        else #[reps[3]!, r0, reps[1]!, reps[2]!]
      let re := if len == 1 then re else re.len repLenP ps (len - 2)
      ⟨o, re, if len == 1 then (if state < 7 then 9 else 11) else if state < 7 then 8 else 11, reps, buf, base, pos, ahead - len, h2, h3, h4, son, found, best⟩

/-- Encodes up to position `stop`, or until there are about 60 KiB of output when `chunk`. -/
partial def Enc.go (e : Enc) (stop : Nat) (chunk : Bool) : Enc :=
  if e.pos - e.ahead ≥ stop || (chunk && e.re.out.size + e.re.size + 4 > 65536 - 4097) then e
  else if e.pos == 0 then ((e.skip 1).emit none 1).go stop chunk
  else
    let ((w, n), e) := e.choose
    (e.emit w n).go stop chunk

/-- Look-ahead that a decision may need. -/
def look : Nat := 4097 + 273

/-- More data. The tables are made when the first is encoded. -/
def Enc.feed (e : Enc) (b : ByteArray) : Enc := { e with buf := if e.buf.isEmpty then b else e.buf ++ b }
def Enc.tables (e : Enc) : Enc :=
  if !e.h2.isEmpty then e else
    let full := 1 <<< (Nat.log2 (max (e.o.dict - 1) 1))
    let full := max 65536 (if full > 16777216 then full / 2 else full)
    let small := 1 <<< (Nat.log2 (max e.buf.size 1024) + 1)
    { e with h2 := Array.replicate 1024 0, h3 := Array.replicate 65536 0, h4 := Array.replicate (min full small) 0 }
/-- Forgets data that no match can reach any more. -/
def Enc.trim (e : Enc) : Enc :=
  let old := e.pos - e.base
  if old > 2 * e.o.dict + 0x400000 then
    let k := old - e.o.dict - 4096
    { e with buf := e.buf.extract k e.buf.size, son := e.son.extract k e.son.size, base := e.base + k }
  else e
def Enc.left (e : Enc) : Nat := e.buf.size - (e.pos - e.ahead - e.base)

/-- LZMA2 chunks: what is left to reset before the next one. -/
structure Two where
  dict : Bool := true
  props : Bool := true
  state : Bool := true
  deriving Inhabited

partial def chunks (e : Enc) (t : Two) (out : ByteArray) (last : Bool) : Enc × Two × ByteArray :=
  let left := e.left
  if left == 0 || (!last && left < 0x200000 + look) then (e, t, out) else
    let from_ := e.pos - e.ahead
    let e := e.trim
    let e := if t.state then { e with re := { probs := e.o.probs }, state := 0, reps := #[0, 0, 0, 0] } else { e with re := { probs := e.re.probs } }
    let e := e.go (min (from_ + left) (from_ + 0x200000 - 273)) true
    let e := { e with re := e.re.flush }
    let n := e.pos - e.ahead - from_
    let c := e.re.out.size
    if c ≥ n then
      let i := from_ - e.base
      let n := n + e.ahead
      let out := ((out.push (if t.dict then 1 else 2)).push ((n - 1) >>> 8).toUInt8).push (n - 1).toUInt8
      chunks { e with ahead := 0 } { dict := false, props := t.props, state := true } (out ++ e.buf.extract i (i + n)) last
    else
      let ctl := (if t.props then (if t.dict then 0xE0 else 0xC0) else if t.state then 0xA0 else 0x80) + ((n - 1) >>> 16)
      let out := ((((out.push ctl.toUInt8).push ((n - 1) >>> 8).toUInt8).push (n - 1).toUInt8).push ((c - 1) >>> 8).toUInt8).push (c - 1).toUInt8
      let out := if t.props then out.push e.o.propsByte else out
      chunks e { dict := false, props := false, state := false } (out ++ e.re.out) last

/-- An LZMA stream with its end marker. -/
def stream (e : Enc) (last : Bool) : Enc × ByteArray :=
  let left := e.left
  let e := if last || left > 65536 + look then e.tables.trim.go (e.pos - e.ahead + left - (if last then 0 else look)) false else e
  let e := if last then
      let at' := e.pos - e.ahead
      let ps := at' &&& ((1 <<< e.o.pb) - 1)
      let re := ((e.re.bit (isMatch + e.state * 16 + ps) true).bit (isRep + e.state) false).len lenP ps 0
      { e with re := ((((re.tree posSlot 1 6 63).direct 26 0x3FFFFFF).rev alignP 1 4 15)).flush }
    else e
  let out := e.re.out
  ({ e with re := { e.re with out := .empty } }, out)

end LeanPython.VM.Lzma
