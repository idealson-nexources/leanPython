/- LZMA, LZMA2 and the filters of xz: the layers below the containers. -/
import LeanPython.VM.Zlib
set_option autoImplicit false

namespace LeanPython.VM.Lzma
open Zlib (inside sameU byteU get32 set32 getU setU)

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

/-- What the normal mode keeps between two symbols, after `lzma_encoder_optimum_normal.c`. -/
structure Normal where
  /-- 16 numbers for each position of the plan: price, where it comes from, what is encoded there (`literal`, the number of a repeated distance, or a
  distance + 4), flags (1: a literal comes before; 2: and another match before it), that other match (from, what), state, 4 repeated distances. -/
  opt : Array UInt32 := #[]
  /-- 16 × 272 prices of the lengths of matches, the same for the repeated ones, 4 × 64 of the slots of distances, 4 × 128 of the small distances, 16 of
  the last bits. -/
  prices : Array UInt32 := #[]
  /-- For each table of lengths, how many are encoded before its prices are made again. -/
  counts : Array Nat := #[]
  dists : Nat := 0
  aligns : Nat := 0
  /-- Where the plan ends, and what is next in it. -/
  stop : Nat := 0
  next : Nat := 0
  deriving Inhabited

/-- A match in one number: the length (273 at most) above the distance (less than 2^32); on a machine of 64 bits it takes no memory of its own. -/
@[inline] def pair (n d : Nat) : Nat := n * 0x100000000 + d
@[inline] def lenIn (m : Nat) : Nat := m >>> 32
@[inline] def distIn (m : Nat) : Nat := m &&& 0xFFFFFFFF

/-- Encoder, after liblzma 5.4. Positions count from the start of the data; `buf`, `son` and `reps` are about what follows `base`. -/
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
  /-- The table of the longest hashes, in pages of 64 made when they are written to: where each page starts in `h4`, plus one. -/
  pages : Array Nat := #[]
  h4 : Array Nat := #[]
  /-- The position before in the same chain, or the two sons in the tree. -/
  son : Array Nat := #[]
  /-- Matches at the last position, each a `pair`. -/
  found : Array Nat := #[]
  best : Nat := 0
  nm : Normal := {}
  deriving Inhabited

def Opts.depthOf (o : Opts) : Nat := if o.depth != 0 then o.depth else if o.mf ≥ 0x10 then 16 + o.nice / 2 else 4 + o.nice / 4

@[inline] def same (b : ByteArray) (i j n max : Nat) : Nat := (sameU b (i + n).toUSize (j + n).toUSize n.toUSize max.toUSize).toNat

/-- Matches along the chain. -/
partial def chain (b : ByteArray) (son : Array Nat) (base cur dict lim : Nat) (depth best : Nat) (m : Nat) (r : Array Nat) : Array Nat :=
  if depth == 0 || m ≤ base || cur + base + 1 - m ≥ dict then r else
    let p := m - 1 - base
    let next := son[p]!
    if b[p + best]! == b[cur + best]! && b[p]! == b[cur]! then
      let n := same b p cur 1 lim
      if n > best then
        let r := r.push (pair n (cur - p - 1))
        if n == lim then r else chain b son base cur dict lim (depth - 1) n next r
      else chain b son base cur dict lim (depth - 1) best next r
    else chain b son base cur dict lim (depth - 1) best next r

/-- Matches in the binary tree, longer than `best`; the current position becomes its root. `p0` and `p1` are the places in `son` that wait for the next
greater and smaller string, `n0` and `n1` what these have in common with the current one. -/
partial def binTree (b : @& ByteArray) (son : Array Nat) (base cur dict lim : USize) (depth best m p0 p1 n0 n1 : USize) (r : Array Nat) :
    Array Nat × Array Nat :=
  if depth == 0 || m ≤ base || cur + base + 1 - m ≥ dict then (setU (setU son p0 0) p1 0, r) else
    let p := m - 1 - base
    let n := min n0 n1
    let n := if byteU b (p + n) == byteU b (cur + n) then sameU b (p + n + 1) (cur + n + 1) (n + 1) lim else n
    let r := if n > best then r.push (pair n.toNat (cur - p - 1).toNat) else r
    let best := if n > best then n else best
    if n == lim then
      let x := getU son (2 * p)
      let y := getU son (2 * p + 1)
      (setU (setU son p1 x) p0 y, r)
    else if byteU b (p + n) < byteU b (cur + n) then
      let next := getU son (2 * p + 1)
      binTree b (setU son p1 m) base cur dict lim (depth - 1) best next p0 (2 * p + 1) n0 n r
    else
      let next := getU son (2 * p)
      binTree b (setU son p0 m) base cur dict lim (depth - 1) best next (2 * p) p1 n n1 r

-- The three hashes of the bytes from `cur` on: of 2, of 3, and of as many as the kind of finder says.
def crc32s : Array UInt32 := Zlib.crcTab
@[inline] def hash2 (b : @& ByteArray) (cur : USize) : UInt32 := get32 crc32s (byteU b cur).toUSize ^^^ (byteU b (cur + 1)).toUInt32
@[inline] def hash3 (b : @& ByteArray) (cur : USize) (t : UInt32) : UInt32 := t ^^^ ((byteU b (cur + 2)).toUInt32 <<< 8)
@[inline] def hashAll (b : @& ByteArray) (cur : USize) (x : UInt32) (kind : Nat) (mask : USize) : USize :=
  (if kind == 2 then (byteU b cur).toUInt32 ||| ((byteU b (cur + 1)).toUInt32 <<< 8) else if kind == 3 then x else x ^^^ (get32 crc32s (byteU b (cur + 3)).toUSize <<< 5)).toUSize &&& mask
/-- With a page for the hash `i` in the table of the longest hashes. -/
@[noinline] def Enc.page (e : Enc) (i : USize) : Enc := { e with pages := setU e.pages (i >>> 6) (e.h4.size.toUSize + 1), h4 := e.h4 ++ Array.replicate 64 0 }
/-- Was the place `m` there, within the dictionary, with the same first byte as `cur`? -/
@[inline] def near (b : @& ByteArray) (base cur dict m : USize) : Bool := m > base && cur + base + 1 - m < dict && byteU b (m - 1 - base) == byteU b cur

-- What `Enc.write` calls once it has taken the encoder apart. These are functions, not branches there: Lean then puts the encoder together again in the same
-- memory; with a branch between the two it counts, copies and frees sixteen fields for each byte.
@[noinline] def setAt (a : Array Nat) (i v : USize) (really : Bool) : Array Nat := if really then setU a i v else a
def noMatch : Array Nat := #[]
/-- The place `cur` enters its chain or its tree. -/
@[noinline] def link (tree : Bool) (buf : @& ByteArray) (son : Array Nat) (base cur dict lim depth least c : USize) (r : Array Nat) : Array Nat × Array Nat :=
  if tree then binTree buf ((son.push 0).push 0) base cur dict lim depth least c (2 * cur + 1) (2 * cur) 0 0 r
  else
    let son := son.push c.toNat
    if least < lim then (son, chain buf son base.toNat cur.toNat dict.toNat lim.toNat depth.toNat least.toNat c.toNat r) else (son, r)
/-- The length of the last match, the longest; one as long as is asked for may go on. -/
@[noinline] def topOf (buf : @& ByteArray) (r : @& Array Nat) (cur nice avail : USize) : Nat :=
  if h : 0 < r.size then
    let m := r[r.size - 1]
    let n := lenIn m
    if n == nice.toNat then (sameU buf (cur - (distIn m).toUSize - 1 + nice) (cur + nice) nice (min avail 273)).toNat else n
  else 0
/-- The matches that the tables of 2 and of 3 bytes give, at `a` and `b`. -/
@[noinline] def shorts (buf : @& ByteArray) (base cur dict lim a b : USize) : Array Nat :=
  let na := near buf base cur dict a
  let nb := a != b && near buf base cur dict b
  let r := Array.mkEmpty 8
  if na || nb then
    let from_ := if nb then b else a
    let best := sameU buf (from_ - base) (cur + 1) 1 lim
    let r := if na then r.push (pair (if nb then 2 else best.toNat) (cur + base - a).toNat) else r
    if nb then r.push (pair best.toNat (cur + base - b).toNat) else r
  else r

@[noinline] def Enc.pass (e : Enc) : Enc := { e with pos := e.pos + 1, ahead := e.ahead + 1, found := noMatch, best := 0 }
/-- Writes the next position, `cur` in the data, at its places `i2`, `i3` and `j` in the tables of hashes, and in its chain or its tree. -/
@[noinline] def Enc.write (e : Enc) (cur avail i2 i3 j c least : USize) (r : Array Nat) : Enc :=
  let ⟨o, re, state, reps, buf, base, pos, ahead, h2, h3, pages, h4, son, _, _, nm⟩ := e
  let p := (pos + 1).toUSize
  let nice := o.nice.toUSize
  let h2 := setAt h2 i2 p (o.mf &&& 15 != 2)
  let h3 := setAt h3 i3 p (o.mf &&& 15 == 4)
  let h4 := setAt h4 j p true
  let (son, r) := link (o.mf ≥ 0x10) buf son base.toUSize cur (o.dict + 1).toUSize (min avail nice) o.depthOf.toUSize least c r
  let top := topOf buf r cur nice avail
  ⟨o, re, state, reps, buf, base, pos + 1, ahead + 1, h2, h3, pages, h4, son, r, top, nm⟩

/-- Enters the next position in the tables of hashes, and in its chain or its tree. Matches are looked for if `look`. Too near the end nothing is entered, nor looked for. -/
partial def Enc.enter (e : Enc) (look : Bool) : Enc :=
  let cur := (e.pos - e.base).toUSize
  let avail := e.buf.size.toUSize - cur
  let kind := e.o.mf &&& 15
  if avail < kind.toUSize then e.pass else
  let t := hash2 e.buf cur
  let x := hash3 e.buf cur t
  let i := hashAll e.buf cur x kind (e.pages.size.toUSize * 64 - 1)
  let s := getU e.pages (i >>> 6)
  if s == 0 then (e.page i).enter look else
  let base := e.base.toUSize
  let i2 := (t &&& 1023).toUSize
  let i3 := (x &&& 0xFFFF).toUSize
  let j := s - 1 + (i &&& 63)
  let c := getU e.h4 j
  let lim := min avail e.o.nice.toUSize
  let dict := (e.o.dict + 1).toUSize
  let r := if look then shorts e.buf base cur dict lim (if kind == 2 then 0 else getU e.h2 i2) (if kind == 4 then getU e.h3 i3 else 0) else noMatch
  -- without a look, only a match of the whole length would be longer
  let least := if look then max (if h : 0 < r.size then (lenIn r[r.size - 1]).toUSize else 1) (kind.toUSize - 1) else lim
  e.write cur avail i2 i3 j c least r
/-- Looks for matches at the next position. -/
def Enc.find (e : Enc) : Enc := e.enter true

partial def Enc.skip (e : Enc) (n : Nat) : Enc := if n == 0 then e else (e.enter false).skip (n - 1)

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
def Enc.quick (e : Enc) : (Option Nat × Nat) × Enc := Id.run do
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
    let d := distIn ms[ms.size - 1]!
    return ((some (d + 4), len), e.skip (len - 1))
  let mut main := 0
  if len ≥ 2 then
    let mut k := ms.size - 1
    main := distIn ms[k]!
    while k > 0 && len == lenIn ms[k - 1]! + 1 && far (distIn ms[k - 1]!) main do
      k := k - 1
      len := lenIn ms[k]!
      main := distIn ms[k]!
    if len == 2 && main ≥ 0x80 then len := 1
  if repLen ≥ 2 && (repLen + 1 ≥ len || (repLen + 2 ≥ len && main > 512) || (repLen + 3 ≥ len && main > 32768)) then
    return ((some rep, repLen), e.skip (repLen - 1))
  if len < 2 || avail ≤ 2 then return ((none, 1), e)
  e := e.find
  if e.best ≥ 2 then
    let d := distIn e.found[e.found.size - 1]!
    let n := e.best
    if (n ≥ len && d < main) || (n == len + 1 && !far main d) || n > len + 1 || (n + 1 ≥ len && len ≥ 3 && far d main) then return ((none, 1), e)
  let c := cur + 1
  let lim := max 2 (len - 1)
  let rs := e.reps
  if [0, 1, 2, 3].any fun i => rs[i]! < c && c + lim ≤ e.buf.size && same e.buf (c - rs[i]! - 1) c 0 lim == lim then return ((none, 1), e)
  return ((some (main + 4), len), e.skip (len - 2))

-- ============================================================
-- Normal mode: the cheapest way through what was read, by the prices of the bits (in sixteenths of a bit)
-- ============================================================

/-- Price of a bit whose probability to be 0 is `16 i + 8` in 2048. -/
def bitPrices : ByteArray := ⟨(Array.range 128).map fun i =>
  let (_, n) := (List.range 4).foldl (fun (w, n) _ => halve (w * w) (n * 2)) (16 * i + 8, 0)
  (11 * 16 - 15 - n).toUInt8⟩
where halve (w n : Nat) : Nat × Nat := if w < 65536 then (w, n) else let k := Nat.log2 w - 15; (w >>> k, n + k)
@[inline] def price0 (p : UInt32) : UInt32 := bitPrices[(p >>> 4).toNat]!.toUInt32
@[inline] def price1 (p : UInt32) : UInt32 := bitPrices[((p ^^^ 2047) >>> 4).toNat]!.toUInt32
@[inline] def priceB (p : UInt32) (b : Bool) : UInt32 := if b then price1 p else price0 p
/-- Price of `s` in a tree: a number with a bit more, above its first. -/
partial def treeP (probs : @& Array UInt32) (base s : USize) (r : UInt32) : UInt32 :=
  if s ≤ 1 then r else treeP probs base (s >>> 1) (r + priceB (get32 probs (base + (s >>> 1))) (s &&& 1 == 1))
@[inline] def treePrice (probs : @& Array UInt32) (base s : Nat) (r : UInt32) : UInt32 := treeP probs base.toUSize s.toUSize r
partial def revPrice (probs : Array UInt32) (base m n v : Nat) (r : UInt32) : UInt32 :=
  if n == 0 then r else revPrice probs base (m * 2 + v % 2) (n - 1) (v / 2) (r + priceB probs[base + m]! (v % 2 == 1))
partial def matchedP (probs : @& Array UInt32) (base mb offs s : USize) (r : UInt32) : UInt32 :=
  if s ≥ 65536 then r else
    let mb := mb <<< 1
    let t := mb &&& offs
    let b := s &&& 0x80 != 0
    matchedP probs base mb (if b then t else offs - t) (s <<< 1) (r + priceB (get32 probs (base + offs + t + (s >>> 8))) b)
@[inline] def matchedPrice (probs : @& Array UInt32) (base mb offs s : Nat) (r : UInt32) : UInt32 := matchedP probs base.toUSize mb.toUSize offs.toUSize s.toUSize r

def literal : UInt32 := 0xFFFFFFFF
def dear : UInt32 := 0x40000000
@[inline] def repPrices : Nat := 4352
@[inline] def slotPrices : Nat := 8704
@[inline] def distPrices : Nat := 8960
@[inline] def alignPrices : Nat := 9472

/-- Prices of the lengths for one alignment: `i` is the next length, less 2, and `n` how many there are. -/
partial def lenPrices (probs : Array UInt32) (base ps to n i : Nat) (r : Array UInt32) : Array UInt32 :=
  if i ≥ n then r else
    let p :=
      if i < 8 then price0 probs[base]! + treePrice probs (base + 2 + ps * 8) (8 + i) 0
      else if i < 16 then price1 probs[base]! + price0 probs[base + 1]! + treePrice probs (base + 130 + ps * 8) i 0
      else price1 probs[base]! + price1 probs[base + 1]! + treePrice probs (base + 258) (256 + i - 16) 0
    lenPrices probs base ps to n (i + 1) (r.set! (to + i) p)

/-- One more length encoded, in the table of the matches (0) or of the repeated ones (1). -/
def Normal.sent (nm : Normal) (probs : Array UInt32) (nice which ps : Nat) : Normal :=
  if nm.counts.isEmpty then nm else
    let ⟨opt, prices, counts, dists, aligns, stop, next⟩ := nm
    let i := which * 16 + ps
    let n := counts[i]!
    if n > 1 then ⟨opt, prices, counts.set! i (n - 1), dists, aligns, stop, next⟩
    else ⟨opt, lenPrices probs (if which == 0 then lenP else repLenP) ps (i * 272) (nice - 1) 0 prices, counts.set! i (nice - 1), dists, aligns, stop, next⟩

/-- Everything as at the start of the data, but what was read. -/
def Enc.reset (e : Enc) : Enc := Id.run do
  let e := { e with re := { probs := e.o.probs }, state := 0, reps := #[0, 0, 0, 0] }
  if e.o.mode != 2 then return e
  let mut p := if e.nm.prices.isEmpty then Array.replicate 9488 0 else e.nm.prices
  for ps in [0:1 <<< e.o.pb] do
    p := lenPrices e.re.probs lenP ps (ps * 272) (e.o.nice - 1) 0 p
    p := lenPrices e.re.probs repLenP ps (repPrices + ps * 272) (e.o.nice - 1) 0 p
  let opt := if e.nm.opt.isEmpty then Array.replicate (16 * 4097) 0 else e.nm.opt
  return { e with nm := { opt, prices := p, counts := Array.replicate 32 (e.o.nice - 1), dists := 1 <<< 30, aligns := 1 <<< 30 } }

/-- The prices of the distances, when enough were encoded since they were made. -/
def Enc.reprice (e : Enc) : Enc := Id.run do
  if e.nm.dists < 128 && e.nm.aligns < 16 then return e
  let ⟨o, re, state, reps, buf, base, pos, ahead, h2, h3, pages, h4, son, found, best, nm⟩ := e
  let ⟨opt, prices, counts, dists, aligns, stop, next⟩ := nm
  let probs := re.probs
  let mut p := prices
  if dists ≥ 128 then
    let slots := 2 * (Nat.log2 (o.dict - 1) + 1)
    for s in [0:4] do
      for i in [0:slots] do
        let x := treePrice probs (posSlot + 64 * s) (64 + i) 0
        p := p.set! (slotPrices + 64 * s + i) (if i < 14 then x else x + ((i / 2 - 5) * 16).toUInt32)
      for i in [0:4] do p := p.set! (distPrices + 128 * s + i) p[slotPrices + 64 * s + i]!
    for i in [4:128] do
      let slot := slotOf i
      let n := slot / 2 - 1
      let b := (2 ||| (slot &&& 1)) <<< n
      let x := revPrice probs (posSpecial + b - slot) 1 n (i - b) 0
      for s in [0:4] do p := p.set! (distPrices + 128 * s + i) (x + p[slotPrices + 64 * s + slot]!)
  if aligns ≥ 16 then
    for i in [0:16] do p := p.set! (alignPrices + i) (revPrice probs alignP 1 4 i 0)
  return ⟨o, re, state, reps, buf, base, pos, ahead, h2, h3, pages, h4, son, found, best,
    ⟨opt, p, counts, if dists ≥ 128 then 0 else dists, if aligns ≥ 16 then 0 else aligns, stop, next⟩⟩

/-- What a plan reads. -/
structure Plan where
  probs : Array UInt32
  prices : Array UInt32
  buf : ByteArray
  o : Opts
  psMask : Nat

@[inline] def afterLit (s : Nat) : Nat := if s < 4 then 0 else if s < 10 then s - 3 else s - 6
@[inline] def afterMatch (s : Nat) : Nat := if s < 7 then 7 else 10
@[inline] def afterRep (s : Nat) : Nat := if s < 7 then 8 else 11
@[inline] def afterShort (s : Nat) : Nat := if s < 7 then 9 else 11
namespace Plan
@[inline] def bit (x : @& Plan) (i : Nat) : UInt32 := x.probs[i]!
@[inline] def isM (_ : @& Plan) (s ps : Nat) : Nat := isMatch + s * 16 + ps
/-- Price of the literal at `c` in the data; `mb` is the byte that the last distance gives, compared when `cmp`. -/
def lit (x : @& Plan) (position c : Nat) (cmp : Bool) (mb : UInt8) : UInt32 :=
  let v := x.buf[c]!.toNat
  let prev := if c == 0 then 0 else x.buf[c - 1]!.toNat
  let base := literalP + 0x300 * (((position &&& ((1 <<< x.o.lp) - 1)) <<< x.o.lc) + (prev >>> (8 - x.o.lc)))
  if cmp then matchedPrice x.probs base mb.toNat 0x100 (256 + v) 0 else treePrice x.probs base (256 + v) 0
@[inline] def repLen (x : @& Plan) (n ps : Nat) : UInt32 := x.prices[repPrices + 272 * ps + n - 2]!
/-- Price of the choice of a repeated distance, without the length. -/
def rep (x : @& Plan) (k s ps : Nat) : UInt32 :=
  if k == 0 then price0 (x.bit (isRepG0 + s)) + price1 (x.bit (isRep0Long + s * 16 + ps))
  else if k == 1 then price1 (x.bit (isRepG0 + s)) + price0 (x.bit (isRepG1 + s))
  else price1 (x.bit (isRepG0 + s)) + price1 (x.bit (isRepG1 + s)) + priceB (x.bit (isRepG2 + s)) (k == 3)
@[inline] def short (x : @& Plan) (s ps : Nat) : UInt32 := price0 (x.bit (isRepG0 + s)) + price0 (x.bit (isRep0Long + s * 16 + ps))
/-- `slotOf` for the numbers below 8192; a greater one has the slot of its high bits, further on. -/
def slots : ByteArray := ⟨(Array.range 8192).map fun d => (slotOf d).toUInt8⟩
@[inline] def slotU (d : USize) : USize :=
  if d < 0x2000 then (byteU slots d).toUSize else if d < 0x2000000 then (byteU slots (d >>> 12)).toUSize + 24 else (byteU slots (d >>> 24)).toUSize + 48
/-- Price of the distance `d` for `n` bytes; `lens` is where the prices of lengths begin for this position. -/
@[inline] def distU (prices : @& Array UInt32) (d n lens : USize) : UInt32 :=
  let s := if n < 5 then n - 2 else 3
  (if d < 128 then get32 prices (distPrices.toUSize + 128 * s + d) else get32 prices (slotPrices.toUSize + 64 * s + slotU d) + get32 prices (alignPrices.toUSize + (d &&& 15))) +
    get32 prices (lens + n - 2)

@[inline] def putU (opt : Array UInt32) (i : USize) (price : UInt32) (from_ : UInt32) (what flags : UInt32) : Array UInt32 :=
  set32 (set32 (set32 (set32 opt i price) (i + 1) from_) (i + 2) what) (i + 3) flags
@[inline] def put (opt : Array UInt32) (i : Nat) (price : UInt32) (from_ : Nat) (what flags : UInt32) : Array UInt32 := putU opt (16 * i).toUSize price from_.toUInt32 what flags
/-- Positions that were not reached yet cost more than anything. -/
partial def widen (opt : Array UInt32) (stop n : Nat) : Array UInt32 := if stop ≥ n then opt else widen (opt.set! (16 * (stop + 1)) dear) (stop + 1) n
/-- A repeated distance (`k`) for the lengths `n`, …, 2. -/
partial def repsU (prices : @& Array UInt32) (opt : Array UInt32) (lens at_ n : USize) (cur k price : UInt32) : Array UInt32 :=
  if n < 2 then opt else
    let p := price + get32 prices (lens + n - 2)
    let i := at_ + 16 * n
    repsU prices (if p < get32 opt i then putU opt i p cur k 0 else opt) lens at_ (n - 1) cur k price
@[inline] def reps (x : @& Plan) (opt : Array UInt32) (cur n k ps : Nat) (price : UInt32) : Array UInt32 :=
  repsU x.prices opt (repPrices + 272 * ps).toUSize (16 * cur).toUSize n.toUSize cur.toUInt32 k.toUInt32 price

/-- A match (`what`) of `n` bytes at distance `d` from `cur`, then a literal, then the same distance again. `c` is where `cur` is in the data; `state` is the
one after the match, `price` that of all until its end. -/
def three (x : @& Plan) (opt : Array UInt32) (stop c position cur n d state : Nat) (price what : UInt32) (avail : Nat) : Array UInt32 × Nat :=
  let m := same x.buf c (c - d - 1) (n + 1) (min avail (n + 1 + x.o.nice)) - (n + 1)
  if avail ≤ n + 1 || m < 2 then (opt, stop) else
    let ps := (position + n) &&& x.psMask
    let price := price + price0 (x.bit (x.isM state ps)) + x.lit (position + n) (c + n) true x.buf[c + n - d - 1]!
    let state := afterLit state
    let ps := (position + n + 1) &&& x.psMask
    let price := price + price1 (x.bit (x.isM state ps)) + price1 (x.bit (isRep + state)) + x.repLen m ps + x.rep 0 state ps
    let to := cur + n + 1 + m
    let opt := widen opt stop to
    let opt := if price < opt[16 * to]! then ((put opt to price (cur + n + 1) 0 3).set! (16 * to + 4) cur.toUInt32).set! (16 * to + 5) what else opt
    (opt, max stop to)

/-- One match, `d` far, for the lengths from `n` to `len`. -/
partial def lengths (prices : @& Array UInt32) (opt : Array UInt32) (lens at_ d n len : USize) (cur what price : UInt32) : Array UInt32 :=
  if n > len then opt else
    let p := price + distU prices d n lens
    let i := at_ + 16 * n
    lengths prices (if p < get32 opt i then putU opt i p cur what 0 else opt) lens at_ d (n + 1) len cur what price
/-- The matches that were found, for the lengths `n`, …; `i` is the first match that is long enough. In a plan (`more`) each match is also tried with `three`. -/
partial def matches' (x : @& Plan) (found : @& Array Nat) (opt : Array UInt32) (stop c position cur n i lim state : Nat) (price : UInt32) (avail : Nat) (more : Bool) :
    Array UInt32 × Nat :=
  if h : i < found.size then
    let d := distIn found[i]
    let len := min (lenIn found[i]) lim
    if n > len then matches' x found opt stop c position cur n (i + 1) lim state price avail more else
      let what := (d + 4).toUInt32
      let lens := (272 * (position &&& x.psMask)).toUSize
      let opt := lengths x.prices opt lens (16 * cur).toUSize d.toUSize n.toUSize len.toUSize cur.toUInt32 what price
      let (opt, stop) := if more then x.three opt stop c position cur len d (afterMatch state) (price + distU x.prices d.toUSize len.toUSize lens) what avail else (opt, stop)
      if len ≥ lim then (opt, stop) else matches' x found opt stop c position cur (len + 1) (i + 1) lim state price avail more
  else (opt, stop)

/-- State and repeated distances at `cur`, from the way that leads there. -/
def arrive (opt : Array UInt32) (cur : Nat) : Array UInt32 :=
  let cur := cur.toUSize
  let flags := g opt cur 3
  let prev := (g opt cur 1).toUSize
  let two := flags == 3
  let (prev, state) :=
    if flags &&& 1 == 1 then
      (prev - 1, lit (if two then (let s := g opt (g opt cur 4).toUSize 6; if g opt cur 5 < 4 then rep s else match_ s) else g opt (prev - 1) 6))
    else (prev, g opt prev 6)
  if prev == cur - 1 then
    let state := if g opt cur 2 == 0 then (if state < 7 then 9 else 11) else lit state
    -- the repeated distances are those of the position before
    set opt cur state (g opt prev 7) (g opt prev 8) (g opt prev 9) (g opt prev 10)
  else
    let (prev, what, state) := if two then ((g opt cur 4).toUSize, g opt cur 5, rep state) else (let w := g opt cur 2; (prev, w, if w < 4 then rep state else match_ state))
    let (a, b, c, d) := (g opt prev 7, g opt prev 8, g opt prev 9, g opt prev 10)
    if what ≥ 4 then set opt cur state (what - 4) a b c
    else if what == 0 then set opt cur state a b c d
    else if what == 1 then set opt cur state b a c d
    else if what == 2 then set opt cur state c a b d
    else set opt cur state d a b c
where
  @[inline] g (opt : @& Array UInt32) (i k : USize) : UInt32 := get32 opt (16 * i + k)
  @[inline] lit (s : UInt32) : UInt32 := if s < 4 then 0 else if s < 10 then s - 3 else s - 6
  @[inline] match_ (s : UInt32) : UInt32 := if s < 7 then 7 else 10
  @[inline] rep (s : UInt32) : UInt32 := if s < 7 then 8 else 11
  @[inline] set (opt : Array UInt32) (cur : USize) (s a b c d : UInt32) : Array UInt32 :=
    let i := 16 * cur
    set32 (set32 (set32 (set32 (set32 opt (i + 6) s) (i + 7) a) (i + 8) b) (i + 9) c) (i + 10) d

/-- The four repeated distances from `cur`; returns also the first length that is worth a try with another distance. -/
partial def allReps (x : @& Plan) (opt : Array UInt32) (stop c position cur k start state : Nat) (price : UInt32) (avail : Nat) : Array UInt32 × Nat × Nat :=
  if k ≥ 4 then (opt, stop, start) else
    let d := opt[16 * cur + 7 + k]!.toNat
    let n := if d < c && byteU x.buf c.toUSize == byteU x.buf (c - d - 1).toUSize then same x.buf c (c - d - 1) 1 (min avail x.o.nice) else 0
    if n < 2 then allReps x opt stop c position cur (k + 1) start state price avail else
      let ps := position &&& x.psMask
      let opt := widen opt stop (cur + n)
      let stop := max stop (cur + n)
      let p := price + x.rep k state ps
      let opt := x.reps opt cur n k ps p
      let (opt, stop) := x.three opt stop c position cur n d (afterRep state) (p + x.repLen n ps) k.toUInt32 avail
      allReps x opt stop c position cur (k + 1) (if k == 0 then n + 1 else start) state price avail

/-- All that can follow position `cur` of the plan. -/
def step (x : @& Plan) (opt : Array UInt32) (found : @& Array Nat) (best stop c position cur avail : Nat) : Array UInt32 × Nat :=
  let opt := arrive opt cur
  let state := opt[16 * cur + 6]!.toNat
  let d := opt[16 * cur + 7]!.toNat
  let price := opt[16 * cur]!
  let ps := position &&& x.psMask
  let byte := x.buf[c]!
  let mb := x.buf[c - d - 1]!
  let litPrice := price + price0 (x.bit (x.isM state ps)) + x.lit position c (state ≥ 7) mb
  let lit := litPrice < opt[16 * (cur + 1)]!
  let opt := if lit then put opt (cur + 1) litPrice cur literal 0 else opt
  let price := price + price1 (x.bit (x.isM state ps))
  let repPrice := price + price1 (x.bit (isRep + state))
  let shortPrice := repPrice + x.short state ps
  let short := mb == byte && !(opt[16 * (cur + 1) + 1]!.toNat < cur && opt[16 * (cur + 1) + 2]! == 0) && shortPrice ≤ opt[16 * (cur + 1)]!
  let opt := if short then put opt (cur + 1) shortPrice cur 0 0 else opt
  if avail < 2 then (opt, stop) else
    let (opt, stop) := if lit || short || mb == byte then (opt, stop) else afterLiteral opt d state litPrice
    let (opt, stop, start) := x.allReps opt stop c position cur 0 2 state repPrice avail
    let lim := min best (min avail x.o.nice)
    if lim < start then (opt, stop) else
      x.matches' found (widen opt stop (cur + lim)) (max stop (cur + lim)) c position cur start 0 lim state (price + price0 (x.bit (isRep + state))) avail true
where
  /-- A literal, then the last distance again. -/
  @[inline] afterLiteral (opt : Array UInt32) (d state : Nat) (price : UInt32) : Array UInt32 × Nat :=
    let n := same x.buf c (c - d - 1) 1 (min avail (x.o.nice + 1)) - 1
    if n < 2 then (opt, stop) else
      let state := afterLit state
      let ps := (position + 1) &&& x.psMask
      let price := price + price1 (x.bit (x.isM state ps)) + price1 (x.bit (isRep + state)) + x.repLen n ps + x.rep 0 state ps
      let to := cur + 1 + n
      let opt := widen opt stop to
      (if price < opt[16 * to]! then put opt to price (cur + 1) 0 1 else opt, max stop to)

/-- One position after the other, until all ways meet or a match is long enough to be taken as it is. -/
partial def walk (x : @& Plan) (e : Enc) (opt : Array UInt32) (stop position cur : Nat) : Enc × Array UInt32 × Nat :=
  if cur ≥ stop then (e, opt, cur) else
    let e := e.find
    if e.best ≥ x.o.nice then (e, opt, cur) else
      let c := e.pos - e.base - 1
      let (opt, stop) := x.step opt e.found e.best stop c (position + cur) cur (min (e.buf.size - c) (4095 - cur))
      walk x e opt stop position (cur + 1)

/-- Turns the way round: each position of it says what comes next. -/
partial def back (opt : Array UInt32) (cur pos : Nat) (what : UInt32) : Array UInt32 :=
  let flags := opt[16 * cur + 3]!
  let opt := if flags &&& 1 == 0 then opt else
    let opt := ((opt.set! (16 * pos + 2) literal).set! (16 * pos + 3) 0).set! (16 * pos + 1) (pos - 1).toUInt32
    if flags &&& 2 == 0 then opt else
      let from_ := opt[16 * cur + 4]!
      let w := opt[16 * cur + 5]!
      ((opt.set! (16 * (pos - 1) + 3) 0).set! (16 * (pos - 1) + 1) from_).set! (16 * (pos - 1) + 2) w
  let next := opt[16 * pos + 1]!.toNat
  let what' := opt[16 * pos + 2]!
  let opt := (opt.set! (16 * pos + 2) what).set! (16 * pos + 1) cur.toUInt32
  if pos == 0 then opt else back opt pos next what'
end Plan

/-- What to encode next, in the normal mode. -/
def Enc.optimum (e : Enc) : (Option Nat × Nat) × Enc := Id.run do
  if e.nm.stop != e.nm.next then
    let i := e.nm.next
    let to := e.nm.opt[16 * i + 1]!.toNat
    return ((name e.nm.opt[16 * i + 2]!, to - i), { e with nm := { e.nm with next := to } })
  let e := if e.ahead == 0 then e.reprice.find else e
  let c := e.pos - e.base - 1
  let position := e.pos - e.ahead
  let nice := e.o.nice
  let avail := min (e.buf.size - c) 273
  if avail < 2 then return ((none, 1), e)
  let len (k : Nat) : Nat :=
    let d := e.reps[k]!
    let n := if d < c then same e.buf c (c - d - 1) 0 avail else 0
    if n < 2 then 0 else n
  let ls := #[len 0, len 1, len 2, len 3]
  let k := if ls[1]! > ls[0]! then 1 else 0
  let k := if ls[2]! > ls[k]! then 2 else k
  let k := if ls[3]! > ls[k]! then 3 else k
  let rep := ls[k]!
  if rep ≥ nice then return ((some k, rep), e.skip (rep - 1))
  let main := e.best
  if main ≥ nice then
    let d := distIn e.found[e.found.size - 1]!
    return ((some (d + 4), main), e.skip (main - 1))
  let byte := e.buf[c]!
  let d := e.reps[0]!
  let mb := e.buf[c - d - 1]!
  if main < 2 && byte != mb && rep < 2 then return ((none, 1), e)
  let ⟨o, re, state, dists, buf, base, pos, ahead, h2, h3, pages, h4, son, found, best, nm⟩ := e
  let ⟨opt, prices, counts, nd, na, _, _⟩ := nm
  let x : Plan := { probs := re.probs, prices, buf, o, psMask := (1 <<< o.pb) - 1 }
  let ps := position &&& x.psMask
  let mut opt := opt.set! 6 state.toUInt32
  opt := Plan.put opt 1 (price0 (x.bit (x.isM state ps)) + x.lit position c (state ≥ 7) mb) 0 literal 0
  let price := price1 (x.bit (x.isM state ps))
  let repPrice := price + price1 (x.bit (isRep + state))
  if mb == byte then
    let p := repPrice + x.short state ps
    if p < opt[16]! then opt := Plan.put opt 1 p 0 0 0
  let stop := max main rep
  if stop < 2 then
    let w := name opt[18]!
    return ((w, 1), ⟨o, re, state, dists, buf, base, pos, ahead, h2, h3, pages, h4, son, found, best, ⟨opt, prices, counts, nd, na, 0, 0⟩⟩)
  for i in [0:4] do opt := opt.set! (7 + i) dists[i]!.toUInt32
  opt := Plan.widen opt 1 stop
  for i in [0:4] do
    if ls[i]! ≥ 2 then opt := x.reps opt 0 ls[i]! i ps (repPrice + x.rep i state ps)
  let from_ := if ls[0]! ≥ 2 then ls[0]! + 1 else 2
  if from_ ≤ main then opt := (x.matches' found opt stop c position 0 from_ 0 main state (price + price0 (x.bit (isRep + state))) avail false).1
  let e : Enc := ⟨o, re, state, dists, buf, base, pos, ahead, h2, h3, pages, h4, son, found, best, ⟨#[], prices, counts, nd, na, 0, 0⟩⟩
  let (e, opt', cur) := x.walk e opt stop position 1
  opt := Plan.back opt' cur opt'[16 * cur + 1]!.toNat opt'[16 * cur + 2]!
  let to := opt[1]!.toNat
  return ((name opt[2]!, to), { e with nm := { e.nm with opt, stop := cur, next := to } })
where @[inline] name (w : UInt32) : Option Nat := if w == literal then none else some w.toNat

@[inline] def Enc.choose (e : Enc) : (Option Nat × Nat) × Enc := if e.o.mode == 2 then e.optimum else e.quick

/-- Encodes the symbol chosen for the first position not encoded yet. -/
def Enc.emit (e : Enc) (what : Option Nat) (len : Nat) : Enc :=
  let at' := e.pos - e.ahead
  let cur := at' - e.base
  let o := e.o
  let ps := at' &&& ((1 <<< o.pb) - 1)
  let ⟨_, re, state, reps, buf, base, pos, ahead, h2, h3, pages, h4, son, found, best, nm⟩ := e
  let r0 := reps[0]!
  match what with
  | none =>
    let c := buf[cur]!.toNat
    let prev := if cur == 0 then 0 else buf[cur - 1]!.toNat
    let lit := literalP + 0x300 * (((at' &&& ((1 <<< o.lp) - 1)) <<< o.lc) + (prev >>> (8 - o.lc)))
    let re := re.bit (isMatch + state * 16 + ps) false
    let re := if state < 7 then re.tree lit 1 8 c else re.matched lit buf[cur - 1 - r0]!.toNat 0x100 1 8 c
    ⟨o, re, if state < 4 then 0 else if state < 10 then state - 3 else state - 6, reps, buf, base, pos, ahead - 1, h2, h3, pages, h4, son, found, best, nm⟩
  | some k =>
    -- the prices see the probabilities from before this symbol
    let nm := if len == 1 then nm else nm.sent re.probs o.nice (if k ≥ 4 then 0 else 1) ps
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
      let nm := { nm with dists := nm.dists + 1, aligns := if slot < 14 then nm.aligns else nm.aligns + 1 }
      ⟨o, re, if state < 7 then 7 else 10, #[d, r0, reps[1]!, reps[2]!], buf, base, pos, ahead - len, h2, h3, pages, h4, son, found, best, nm⟩
    else
      let re := re.bit (isRep + state) true
      let re := if k == 0 then (re.bit (isRepG0 + state) false).bit (isRep0Long + state * 16 + ps) (len != 1)
        else
          let re := re.bit (isRepG0 + state) true
          if k == 1 then re.bit (isRepG1 + state) false else (re.bit (isRepG1 + state) true).bit (isRepG2 + state) (k == 3)
      let reps := if k == 0 then reps else if k == 1 then #[reps[1]!, r0, reps[2]!, reps[3]!] else if k == 2 then #[reps[2]!, r0, reps[1]!, reps[3]!]
        else #[reps[3]!, r0, reps[1]!, reps[2]!]
      let re := if len == 1 then re else re.len repLenP ps (len - 2)
      ⟨o, re, if len == 1 then (if state < 7 then 9 else 11) else if state < 7 then 8 else 11, reps, buf, base, pos, ahead - len, h2, h3, pages, h4, son, found, best, nm⟩

/-- Encodes up to position `stop`, or until there are about 60 KiB of output when `chunk`. -/
partial def Enc.go (e : Enc) (stop : Nat) (chunk : Bool) : Enc :=
  if e.pos - e.ahead ≥ stop || (chunk && e.re.out.size + e.re.size + 4 ≥ 65536 - 4097) then e
  else if e.pos == 0 then ((e.skip 1).emit none 1).go stop chunk
  else
    let ((w, n), e) := e.choose
    (e.emit w n).go stop chunk

/-- Look-ahead that a decision may need. -/
def look : Nat := 4097 + 273

/-- More data. The tables are made when the first is encoded. -/
def Enc.feed (e : Enc) (b : ByteArray) : Enc := { e with buf := if e.buf.isEmpty then b else e.buf ++ b }
def Enc.tables (e : Enc) : Enc :=
  if !e.pages.isEmpty then e else
    let kind := e.o.mf &&& 15
    let full := max 65536 (1 <<< Nat.log2 (max (e.o.dict - 1) 1))
    let full := if kind == 2 then 65536 else if full > 16777216 then (if kind == 3 then 16777216 else full / 2) else full
    { e.reset with h2 := Array.replicate 1024 0, h3 := if kind == 4 then Array.replicate 65536 0 else #[], pages := Array.replicate (full / 64) 0 }
/-- Forgets data that no match can reach any more. -/
def Enc.trim (e : Enc) : Enc :=
  let old := e.pos - e.base
  if old > e.o.dict + e.o.dict / 2 + 0x400000 then
    let k := old - e.o.dict - 8192
    let w := if e.o.mf ≥ 0x10 then 2 else 1
    { e with buf := e.buf.extract k e.buf.size, son := e.son.extract (w * k) e.son.size, base := e.base + k }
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
    let e := if t.state then e.reset else { e with re := { probs := e.re.probs } }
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
