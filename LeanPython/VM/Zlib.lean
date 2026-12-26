/- DEFLATE (RFC 1951) with the zlib (RFC 1950) and gzip (RFC 1952) containers, in both directions and piece by piece. -/
set_option autoImplicit false

namespace LeanPython.VM.Zlib

def lenBase : Array Nat := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def lenExtra : Array Nat := #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
def distBase : Array Nat := #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]
def distExtra : Array Nat := #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]
def codeOrder : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

-- the sums of 5552 bytes fit in 32 bits
@[extern c inline "({ const uint8_t* p_ = lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#1); uint32_t a_ = #2 & 0xFFFF, b_ = #2 >> 16; \
  while (n_) { size_t k_ = n_ < 5552 ? n_ : 5552; n_ -= k_; while (k_--) { a_ += *p_++; b_ += a_; } a_ %= 65521; b_ %= 65521; } b_ << 16 | a_; })"]
private opaque adlerPrim (s : @& ByteArray) (v : UInt32) : UInt32
@[noinline] def adler32 (s : @& ByteArray) (v : UInt32) : UInt32 := adlerPrim s v

theorem inside {n : Nat} {i : USize} (h : i < n.toUSize) : i.toNat < n := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (Nat.mod_le ..)
-- Reads and writes with places that are machine words, tried against the size like the others: 0 outside, and nothing written.
@[inline] def byteU (b : @& ByteArray) (i : USize) : UInt8 := if h : i < b.size.toUSize then b.uget i (inside h) else 0
@[inline] def get32 (a : @& Array UInt32) (i : USize) : UInt32 := if h : i < a.size.toUSize then a.uget i (inside h) else 0
@[inline] def getU (a : @& Array Nat) (i : USize) : USize := if h : i < a.size.toUSize then (a.uget i (inside h)).toUSize else 0
@[inline] def set32 (a : Array UInt32) (i : USize) (v : UInt32) : Array UInt32 := if h : i < a.size.toUSize then a.uset i v (inside h) else a
@[inline] def setU (a : Array Nat) (i v : USize) : Array Nat := if h : i < a.size.toUSize then a.uset i v.toNat (inside h) else a
/-- Eight bytes from `i` on are in the text if `i` is below this. -/
@[inline] def wordsEnd (n : Nat) : { l : USize // ∀ i : USize, i < l → ∀ k : USize, k < 8 → (i + k).toNat < n } :=
  if h : n.toUSize < 8 then ⟨0, fun i hi => absurd hi (by simp)⟩ else ⟨n.toUSize - 7, fun i hi k hk => by
    have a : n.toUSize.toNat ≤ n := Nat.mod_le ..
    have b := USize.toNat_lt n.toUSize
    have e : (8 : USize).toNat = 8 := by simp
    have f : (7 : USize).toNat = 7 := by simp
    have c : 8 ≤ n.toUSize.toNat := by have := USize.le_iff_toNat_le.mp (USize.not_lt.mp h); omega
    have d := USize.toNat_sub_of_le n.toUSize 7 (USize.le_iff_toNat_le.mpr (by omega))
    have g := USize.lt_iff_toNat_lt.mp hi
    have m := USize.lt_iff_toNat_lt.mp hk
    rw [USize.toNat_add]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)⟩
private theorem small {k : USize} (h : k.toNat < (8 : USize).toNat) : k < 8 := USize.lt_iff_toNat_lt.mpr h
/-- The eight bytes from `i` on, in one number: clang makes one read of it. -/
@[inline] def word (b : @& ByteArray) (i : USize) (h : ∀ k : USize, k < 8 → (i + k).toNat < b.size) : UInt64 :=
  let at_ (k : USize) (hk : k < 8) : UInt64 := (b.uget (i + k) (h k hk)).toUInt64
  at_ 0 (small (by simp)) ||| (at_ 1 (small (by simp)) <<< 8) ||| (at_ 2 (small (by simp)) <<< 16) ||| (at_ 3 (small (by simp)) <<< 24) ||| (at_ 4 (small (by simp)) <<< 32) |||
    (at_ 5 (small (by simp)) <<< 40) ||| (at_ 6 (small (by simp)) <<< 48) ||| (at_ 7 (small (by simp)) <<< 56)
partial def sameBytes (b : @& ByteArray) (i j n max : USize) : USize :=
  if n < max then
    if hi : i < b.size.toUSize then
      if hj : j < b.size.toUSize then if b.uget i (inside hi) == b.uget j (inside hj) then sameBytes b (i + 1) (j + 1) (n + 1) max else n
      else n
    else n
  else n
partial def sameWords (b : @& ByteArray) (i j n max : USize) : USize :=
  let ⟨l, hl⟩ := wordsEnd b.size
  if n + 8 ≤ max then
    if hi : i < l then
      if hj : j < l then if word b i (hl i hi) == word b j (hl j hj) then sameWords b (i + 8) (j + 8) (n + 8) max else sameBytes b i j n max
      else sameBytes b i j n max
    else sameBytes b i j n max
  else sameBytes b i j n max
/-- How far the bytes at `i` and `j` are the same, from `n` to `max`; `i` and `j` come with `n` added. -/
@[inline] def sameU (b : @& ByteArray) (i j n max : USize) : USize := sameWords b i j n max

def crcTab : Array UInt32 := (Array.range 256).map fun n =>
  (List.range 8).foldl (fun (c : UInt32) _ => if c &&& 1 == 1 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1) n.toUInt32
@[extern c inline "({ static uint32_t t_[8][256]; static _Atomic int made_; const uint8_t* p_ = lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#1); uint32_t c_ = ~#2; \
  if (!made_) { for (uint32_t i_ = 0; i_ < 256; i_++) { uint32_t x_ = i_; for (int k_ = 0; k_ < 8; k_++) x_ = x_ & 1 ? 0xEDB88320u ^ (x_ >> 1) : x_ >> 1; t_[0][i_] = x_; } \
  for (int j_ = 1; j_ < 8; j_++) for (int i_ = 0; i_ < 256; i_++) t_[j_][i_] = t_[0][t_[j_ - 1][i_] & 255] ^ (t_[j_ - 1][i_] >> 8); made_ = 1; } \
  for (; n_ >= 8; n_ -= 8, p_ += 8) { uint32_t a_, b_; __builtin_memcpy(&a_, p_, 4); __builtin_memcpy(&b_, p_ + 4, 4); a_ ^= c_; \
  c_ = t_[7][a_ & 255] ^ t_[6][a_ >> 8 & 255] ^ t_[5][a_ >> 16 & 255] ^ t_[4][a_ >> 24] ^ t_[3][b_ & 255] ^ t_[2][b_ >> 8 & 255] ^ t_[1][b_ >> 16 & 255] ^ t_[0][b_ >> 24]; } \
  while (n_--) c_ = t_[0][(c_ ^ *p_++) & 255] ^ (c_ >> 8); ~c_; })"]
private opaque crcPrim (s : @& ByteArray) (v : UInt32) : UInt32
/-- Eight bytes at a time, with as many tables. -/
@[noinline] def crc32 (s : @& ByteArray) (v : UInt32) : UInt32 := crcPrim s v

/-- `n` bits of `v`, reversed. -/
def rev (v n : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [0:n] do if (v >>> i) &&& 1 == 1 then r := r + (1 <<< (n - 1 - i))
  return r

/-- Canonical codes (bit-reversed) for code lengths. -/
def canon (lens : Array Nat) : Array Nat := Id.run do
  let mut count := Array.replicate 17 0
  for l in lens do if l > 0 then count := count.modify l (· + 1)
  let mut nxt := Array.replicate 17 0
  let mut c := 0
  for i in [1:16] do
    c := (c + count[i - 1]!) * 2
    nxt := nxt.set! i c
  let mut r := Array.mkEmpty lens.size
  for l in lens do
    if l == 0 then r := r.push 0
    else
      r := r.push (rev nxt[l]! l)
      nxt := nxt.modify l (· + 1)
  return r

-- ============================================================
-- Decoding
-- ============================================================

/-- Decoding table indexed by the next `bits` bits: symbol * 16 + length; 0 when no code matches. -/
structure Huff where
  bits : Nat
  tab : Array Nat
  deriving Inhabited

/-- Unused share of the code space: negative when there are too many codes. -/
def slack (lens : Array Nat) : Int := Id.run do
  let mut left : Int := 1 <<< 15
  for l in lens do if l > 0 then left := left - (1 <<< (15 - l))
  return left

def Huff.of (lens : Array Nat) : Huff := Id.run do
  let bits := max 1 (lens.foldl max 0)
  let cs := canon lens
  let mut tab := Array.replicate (1 <<< bits) 0
  for s in [0:lens.size] do
    let l := lens[s]!
    if l > 0 then
      let mut i := cs[s]!
      while i < tab.size do
        tab := tab.set! i (s * 16 + l)
        i := i + (1 <<< l)
  return { bits, tab }

def fixedLens : Array Nat := (Array.range 288).map fun i => if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8
-- made when they are first used
def fixedLit : Thunk Huff := Thunk.mk fun _ => .of fixedLens
def fixedDist : Thunk Huff := Thunk.mk fun _ => .of (Array.replicate 32 5)

inductive Wrap where | raw | zlib | gzip | auto deriving Inhabited, BEq
inductive Phase where
  | head | dict | block
  | stored (n : Nat)
  | codes (lit dist : Huff)
  | tail | done
  deriving Inhabited

/-- Decoder: input not used yet, output (the last 32 KiB are always kept) and where it stands. -/
structure Inf where
  wrap : Wrap
  /-- Largest window size (log 2) accepted; 0 takes the one of the stream. -/
  wbits : Nat := 15
  buf : ByteArray := ByteArray.empty
  /-- Bit position in `buf`. -/
  pos : Nat := 0
  out : ByteArray := ByteArray.empty
  /-- Start of the output that was not handed out. -/
  taken : Nat := 0
  phase : Phase := .head
  last : Bool := false
  check : UInt32 := 0
  total : Nat := 0
  dictId : UInt32 := 0
  deriving Inhabited

@[extern c inline "({ const uint8_t* p_ = lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#1), i_ = #2 >> 3; uint64_t v_ = 0; \
  if (i_ + 8 <= n_) __builtin_memcpy(&v_, p_ + i_, 8); else for (int k_ = 0; i_ < n_ && k_ < 64; i_++, k_ += 8) v_ |= (uint64_t)p_[i_] << k_; (uint32_t)(v_ >> (#2 & 7)); })"]
private opaque peekPrim (s : @& ByteArray) (p : USize) : UInt32
/-- At least 25 bits from position `p`; zeros after the end. -/
@[inline] def peek (s : ByteArray) (p : Nat) : Nat := (peekPrim s p.toUSize).toNat

inductive Stop where | short | full | eob | bad (m : String)
instance : Inhabited Stop := ⟨.short⟩

@[extern c inline "({ lean_object* o_ = #1; size_t b_ = #2, n_ = #3; lean_sarray_object* a_ = (lean_sarray_object*)o_; \
  if (lean_is_exclusive(o_) && a_->m_size + n_ <= a_->m_capacity) { uint8_t* d_ = a_->m_data + a_->m_size; const uint8_t* s_ = d_ - b_; a_->m_size += n_; while (n_--) *d_++ = *s_++; } \
  else while (n_--) o_ = lean_byte_array_push(o_, lean_sarray_cptr(o_)[lean_sarray_size(o_) - b_]); o_; })"]
private opaque copyBackPrim (out : ByteArray) (back n : USize) : ByteArray
/-- Add `n` bytes that begin `back` bytes before the end; `0 < back ≤ out.size`, and they may overlap the new ones. -/
@[noinline] def copyBack (out : ByteArray) (back n : Nat) : ByteArray := copyBackPrim out back.toUSize n.toUSize

/-- Symbols of a block, until its end, the end of the input or `limit` bytes of output. -/
partial def codesLoop (s : ByteArray) (lit dist : Huff) (stop limit pos : Nat) (out : ByteArray) : Nat × ByteArray × Stop :=
  if out.size ≥ limit then (pos, out, .full) else
  let b := peek s pos
  let e := lit.tab[b &&& ((1 <<< lit.bits) - 1)]!
  if e == 0 then (pos, out, if pos + lit.bits > stop then .short else .bad "invalid literal/length code") else
  let p := pos + (e &&& 15)
  if p > stop then (pos, out, .short) else
  let sy := e >>> 4
  if sy < 256 then codesLoop s lit dist stop limit p (out.push sy.toUInt8)
  else if sy == 256 then (p, out, .eob)
  else if sy > 285 then (pos, out, .bad "invalid literal/length code") else
  let ex := lenExtra[sy - 257]!
  let len := lenBase[sy - 257]! + (peek s p &&& ((1 <<< ex) - 1))
  let p := p + ex
  let e := dist.tab[peek s p &&& ((1 <<< dist.bits) - 1)]!
  if e == 0 then (pos, out, if p + dist.bits > stop then .short else .bad "invalid distance code") else
  let p := p + (e &&& 15)
  let sy := e >>> 4
  if sy > 29 then (pos, out, if p > stop then .short else .bad "invalid distance code") else
  let ex := distExtra[sy]!
  let back := distBase[sy]! + (peek s p &&& ((1 <<< ex) - 1))
  let p := p + ex
  if p > stop then (pos, out, .short) else
  if back > out.size then (pos, out, .bad "invalid distance too far back") else
  codesLoop s lit dist stop limit p (copyBack out back len)

abbrev D := StateT Inf (Except Stop)

def need (n : Nat) : D Nat := do
  let s ← get
  if s.pos + n > s.buf.size * 8 then throw .short
  let mut v := 0
  let mut p := s.pos
  let mut k := 0
  while k < n do
    let m := min 16 (n - k)
    v := v + ((peek s.buf p &&& ((1 <<< m) - 1)) <<< k)
    p := p + m
    k := k + m
  set { s with pos := p }
  return v

def readLens (h : Huff) (n : Nat) : D (Array Nat) := do
  let mut acc := Array.mkEmpty n
  while acc.size < n do
    let s ← get
    let e := h.tab[peek s.buf s.pos &&& ((1 <<< h.bits) - 1)]!
    if e == 0 then throw (if s.pos + h.bits > s.buf.size * 8 then .short else .bad "invalid code lengths set")
    discard <| need (e &&& 15)
    let sy := e >>> 4
    if sy < 16 then acc := acc.push sy
    else
      let (v, k) ← if sy == 16 then do
          if acc.isEmpty then throw (.bad "invalid bit length repeat")
          pure (acc.back!, 3 + (← need 2))
        else if sy == 17 then pure (0, 3 + (← need 3))
        else pure (0, 11 + (← need 7))
      if acc.size + k > n then throw (.bad "invalid bit length repeat")
      acc := acc ++ Array.replicate k v
  return acc

def u32be (v : Nat) : UInt32 := ((v &&& 0xFF) <<< 24 ||| (v &&& 0xFF00) <<< 8 ||| (v >>> 8) &&& 0xFF00 ||| (v >>> 24) &&& 0xFF).toUInt32

partial def cstr : D Unit := do if (← need 8) != 0 then cstr

/-- One step; it either completes or leaves the state alone. -/
def step (limit : Nat) : D Unit := do
  let s ← get
  match s.phase with
  | .done | .dict => pure ()
  | .head =>
    if s.wrap == .raw then modify ({ · with phase := .block }); return
    let b0 ← need 8
    let b1 ← need 8
    if b0 == 0x1F && b1 == 0x8B && (s.wrap == .gzip || s.wrap == .auto) then
      if (← need 8) != 8 then throw (.bad "unknown compression method")
      let f ← need 8
      if f &&& 0xE0 != 0 then throw (.bad "unknown header flags set")
      discard <| need 48
      if f &&& 4 != 0 then
        let n ← need 16
        discard <| need (8 * n)
      if f &&& 8 != 0 then cstr
      if f &&& 16 != 0 then cstr
      if f &&& 2 != 0 then
        let t ← get
        if (← need 16) != (crc32 (t.buf.extract 0 (t.pos / 8)) 0).toNat &&& 0xFFFF then throw (.bad "header crc mismatch")
      modify ({ · with wrap := .gzip, phase := .block, check := 0 })
    else
      if s.wrap == .gzip || (b0 * 256 + b1) % 31 != 0 then throw (.bad "incorrect header check")
      if b0 &&& 15 != 8 then throw (.bad "unknown compression method")
      if (b0 >>> 4) + 8 > (if s.wbits == 0 then 15 else s.wbits) then throw (.bad "invalid window size")
      if b1 &&& 32 != 0 then
        let d ← need 32
        modify ({ · with wrap := .zlib, phase := .dict, dictId := u32be d, check := 1 })
      else modify ({ · with wrap := .zlib, phase := .block, check := 1 })
  | .block =>
    if s.last then
      modify fun s => { s with pos := (s.pos + 7) / 8 * 8, phase := .tail }
      return
    let last := (← need 1) == 1
    match ← need 2 with
    | 0 =>
      modify fun s => { s with pos := (s.pos + 7) / 8 * 8 }
      let n ← need 16
      if (← need 16) != 0xFFFF - n then throw (.bad "invalid stored block lengths")
      modify ({ · with phase := .stored n, last })
    | 1 => modify ({ · with phase := .codes fixedLit.get fixedDist.get, last })
    | 2 =>
      let nl := (← need 5) + 257
      let nd := (← need 5) + 1
      let nc := (← need 4) + 4
      if nl > 286 || nd > 30 then throw (.bad "too many length or distance symbols")
      let mut cl := Array.replicate 19 0
      for i in [0:nc] do cl := cl.set! codeOrder[i]! (← need 3)
      if slack cl != 0 then throw (.bad "invalid code lengths set")
      let all ← readLens (.of cl) (nl + nd)
      let ll := all.extract 0 nl
      let dl := all.extract nl all.size
      if ll[256]! == 0 then throw (.bad "invalid code -- missing end-of-block")
      let one (a : Array Nat) := (a.filter (· != 0)).size ≤ 1 && a.all (· ≤ 1)
      if slack ll < 0 || (slack ll > 0 && !one ll) then throw (.bad "invalid literal/lengths set")
      if slack dl < 0 || (slack dl > 0 && !one dl) then throw (.bad "invalid distances set")
      modify ({ · with phase := .codes (.of ll) (.of dl), last })
    | _ => throw (.bad "invalid block type")
  | .stored n =>
    if n == 0 then modify ({ · with phase := .block }); return
    let i := s.pos / 8
    let k := min n (min (s.buf.size - i) (limit - s.out.size))
    if k == 0 then throw (if s.buf.size ≤ i then .short else .full)
    modify fun s => { s with out := s.out ++ s.buf.extract i (i + k), pos := s.pos + 8 * k, phase := .stored (n - k) }
  | .codes _ _ => pure ()
  | .tail =>
    match s.wrap with
    | .zlib => if u32be (← need 32) != s.check then throw (.bad "incorrect data check")
    | .gzip =>
      if (← need 32) != s.check.toNat then throw (.bad "incorrect data check")
      if (← need 32) != s.total % 2 ^ 32 then throw (.bad "incorrect length check")
    | _ => pure ()
    modify ({ · with phase := .done })

/-- Account for output from position `a`. -/
def note (s : Inf) (a : Nat) : Inf :=
  if s.out.size == a then s else
  let b := s.out.extract a s.out.size
  { s with total := s.total + b.size, check := match s.wrap with | .zlib => adler32 b s.check | .gzip => crc32 b s.check | _ => s.check }

/-- Decode until the end of the stream, of the input, or until `want` bytes are ready. With `ahead`, the last of these is only there to see the end of the
stream: it is not taken from a stored block, for the input would then be used up before the output is. -/
partial def run (s : Inf) (want : Nat) (ahead := false) : Inf × Stop := Id.run do
  let mut s := s
  if s.taken > 0x20000 then
    let drop := min s.taken (s.out.size - 0x8000)
    s := { s with out := s.out.extract drop s.out.size, taken := s.taken - drop }
  let limit := s.taken + want
  repeat do
    match s.phase with
    | .done => return (s, .eob)
    | .dict => return (s, .eob)
    | .codes l d =>
      let a := s.out.size
      let out := s.out
      s := { s with out := ByteArray.empty }
      let (pos, out, st) := codesLoop s.buf l d (s.buf.size * 8) limit s.pos out
      s := note { s with pos, out } a
      match st with
      | .eob => s := { s with phase := .block }
      | st => return (s, st)
    | _ =>
      let a := s.out.size
      let stored := s.phase matches .stored (_ + 1)
      match step (if ahead && stored then limit - 1 else limit) s with
      | .ok ((), t) => s := note t a
      | .error e => return (s, e)
  return (s, .eob)

-- ============================================================
-- Encoding
-- ============================================================

/-- Output of bits, least significant first; less than a byte waits in `acc`. -/
structure Bits where
  out : ByteArray := ByteArray.empty
  acc : UInt64 := 0
  n : Nat := 0
  deriving Inhabited

partial def Bits.drain (out : ByteArray) (acc : UInt64) (n : Nat) : Bits :=
  if n < 8 then { out, acc, n } else Bits.drain (out.push acc.toUInt8) (acc >>> 8) (n - 8)
def Bits.put (w : Bits) (v n : Nat) : Bits :=
  let { out, acc, n := k } := w
  Bits.drain out (acc ||| (v.toUInt64 <<< k.toUInt64)) (k + n)
def Bits.align (w : Bits) : Bits := if w.n == 0 then w else w.put 0 (8 - w.n)

/-! What follows gives the bytes that zlib gives: `deflate.c` and `trees.c` of zlib 1.3, with the names of their functions. The choices that show in the output are kept,
also the odd ones: the text at the start of the window is never matched, and what the window forgets depends on when it slides. -/

def slot (base : Array Nat) (v : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := base.size
  while lo + 1 < hi do
    let m := (lo + hi) / 2
    if base[m]! ≤ v then lo := m else hi := m
  return lo
def lenSlot : Array Nat := (Array.range 259).map fun l => if l == 258 then 28 else slot lenBase (max l 3)
/-- Slots of the distances below 257, then of the others by 128. -/
def distTab : Array Nat := (Array.range 256).map (fun d => slot distBase (d + 1)) ++ (Array.range 256).map fun d => slot distBase (d * 128 + 1)
@[inline] def distSlot (dist : Nat) : Nat := if dist ≤ 256 then distTab[dist - 1]! else distTab[256 + (dist - 1) / 128]!

/-- A Huffman tree: the code lengths, the last code that has one, and the bits that the codes take with (`stat`: those of the fixed code) their extra bits. -/
structure Tree where
  len : Array Nat
  top : Nat
  opt : Nat
  stat : Nat

/-- `pqdownheap`: `heap` is counted from 1, a node is lighter if its weight is, or its depth when the weights are the same. -/
partial def sift (freq depth heap : Array Nat) (n v k : Nat) : Array Nat :=
  let smaller (a b : Nat) : Bool := let fa := freq[a]!; let fb := freq[b]!; fa < fb || (fa == fb && depth[a]! ≤ depth[b]!)
  let j := 2 * k
  if j > n then heap.set! k v else
  let j := if j < n && smaller heap[j + 1]! heap[j]! then j + 1 else j
  let c := heap[j]!
  if smaller v c then heap.set! k v else sift freq depth (heap.set! k c) n v j

/-- `build_tree` and `gen_bitlen`. -/
def buildTree (weights extra fixed : Array Nat) (base limit : Nat) : Tree := Id.run do
  let elems := weights.size
  let mut freq := weights
  let mut depth := Array.replicate elems 0
  let mut heap := #[0]
  for i in [0:elems] do if freq[i]! != 0 then heap := heap.push i
  let mut top := if heap.size == 1 then 0 else heap.back! + 1
  -- at least two codes, whatever the text is
  let mut forced := 0
  while heap.size < 3 do
    let node := if top < 3 then top else 0
    if top < 3 then top := top + 1
    heap := heap.push node
    freq := freq.set! node 1
    forced := forced + 1
  let mut n := heap.size - 1
  for i in [0:n / 2] do
    let k := n / 2 - i
    heap := sift freq depth heap n heap[k]! k
  let mut order := Array.mkEmpty (2 * elems)
  let mut dad := Array.replicate (2 * elems) 0
  repeat
    let a := heap[1]!
    let v := heap[n]!
    n := n - 1
    heap := sift freq depth heap n v 1
    let b := heap[1]!
    order := (order.push a).push b
    let node := freq.size
    freq := freq.push (freq[a]! + freq[b]!)
    depth := depth.push (max depth[a]! depth[b]! + 1)
    dad := (dad.set! a node).set! b node
    heap := sift freq depth heap n node 1
    if n < 2 then break
  let mut count := Array.replicate 17 0
  let mut len := Array.replicate freq.size 0
  let mut over := 0
  for i in [0:order.size] do
    let m := order[order.size - 1 - i]!
    let l := len[dad[m]!]! + 1
    if l > limit then over := over + 1
    let l := min l limit
    len := len.set! m l
    if m < elems then count := count.modify l (· + 1)
  if over > 0 then
    while over > 0 do
      let mut b := limit - 1
      while count[b]! == 0 do b := b - 1
      count := ((count.modify b (· - 1)).modify (b + 1) (· + 2)).modify limit (· - 1)
      over := over - 2
    let mut h := 0
    for i in [0:limit] do
      let b := limit - i
      for _ in [0:count[b]!] do
        while order[h]! ≥ elems do h := h + 1
        len := len.set! order[h]! b
        h := h + 1
  let mut opt := 0
  let mut stat := 0
  for i in [0:top] do
    let f := weights[i]!
    -- what was given a code for nothing costs only its length, less one, which is nothing
    if f != 0 then
      let x := if i ≥ base then extra[i - base]! else 0
      opt := opt + f * (len[i]! + x)
      stat := stat + f * (fixed.getD i 0 + x)
    else if freq[i]! != 0 then opt := opt + len[i]! - 1
  return { len := len.extract 0 elems, top, opt, stat }

/-- `scan_tree` and `send_tree`: the lengths below `top` as codes of the third tree, each with its extra bits. -/
def runLens (a : Array Nat) (top : Nat) (r : Array (Nat × Nat × Nat)) : Array (Nat × Nat × Nat) := Id.run do
  let mut r := r
  let mut prev := 16
  let mut next := a[0]!
  let mut n := 0
  let mut (most, least) := if next == 0 then (138, 3) else (7, 4)
  for i in [0:top] do
    let cur := next
    next := if i + 1 < top then a[i + 1]! else 0xFFFF
    n := n + 1
    if n < most && cur == next then continue
    if n < least then for _ in [0:n] do r := r.push (cur, 0, 0)
    else if cur != 0 then
      if cur != prev then
        r := r.push (cur, 0, 0)
        n := n - 1
      r := r.push (16, n - 3, 2)
    else if n ≤ 10 then r := r.push (17, n - 3, 3)
    else r := r.push (18, n - 11, 7)
    n := 0
    prev := cur
    (most, least) := if next == 0 then (138, 3) else if cur == next then (6, 3) else (7, 4)
  return r

/-- `_tr_stored_block`. -/
def putStored (w : Bits) (s : ByteArray) (last : Bool) : Bits :=
  let w := ((w.put (if last then 1 else 0) 3).align.put s.size 16).put (0xFFFF - s.size) 16
  { w with out := w.out ++ s }

/-- `compress_block`. A code is given as `bits * 16 + length`, and a symbol as `distance * 256 + (length - 3)`, or a byte. -/
partial def putSyms (syms lit dist : Array Nat) (i : Nat) (out : ByteArray) (acc : UInt64) (n : Nat) : Bits :=
  if n ≥ 8 then putSyms syms lit dist i (out.push acc.toUInt8) (acc >>> 8) (n - 8) else
  if h : i < syms.size then
    let t := syms[i]
    if t < 256 then
      let c := lit[t]!
      putSyms syms lit dist (i + 1) out (acc ||| ((c >>> 4).toUInt64 <<< n.toUInt64)) (n + (c &&& 15))
    else
      let len := (t &&& 255) + 3
      let d := t >>> 8
      let l := lenSlot[len]!
      let c := lit[257 + l]!
      let acc := acc ||| (((c >>> 4).toUInt64 ||| ((len - lenBase[l]!).toUInt64 <<< (c &&& 15).toUInt64)) <<< n.toUInt64)
      let n := n + (c &&& 15) + lenExtra[l]!
      let l := distSlot d
      let c := dist[l]!
      let acc := acc ||| (((c >>> 4).toUInt64 ||| ((d - distBase[l]!).toUInt64 <<< (c &&& 15).toUInt64)) <<< n.toUInt64)
      putSyms syms lit dist (i + 1) out acc (n + (c &&& 15) + distExtra[l]!)
  else { out, acc, n }

partial def countSyms (syms lf df : Array Nat) (i : Nat) : Array Nat × Array Nat :=
  if h : i < syms.size then
    let t := syms[i]
    if t < 256 then countSyms syms (lf.modify t (· + 1)) df (i + 1)
    else countSyms syms (lf.modify (257 + lenSlot[(t &&& 255) + 3]!) (· + 1)) (df.modify (distSlot (t >>> 8)) (· + 1)) (i + 1)
  else (lf, df)

def codesOf (lens : Array Nat) : Array Nat := (canon lens).zipWith (fun c l => c * 16 + l) lens
def fixedDists : Array Nat := Array.replicate 30 5
def fixedCodes : Thunk (Array Nat × Array Nat) := Thunk.mk fun _ => (codesOf fixedLens, codesOf fixedDists)

/-- `_tr_flush_block`: one block with the cheapest encoding. `text`: what it says, if the window still has it. -/
def putBlock (w : Bits) (syms : Array Nat) (size : Nat) (text : Option ByteArray) (last fixedOnly : Bool) : Bits := Id.run do
  let (lf, df) := countSyms syms ((Array.replicate 286 0).set! 256 1) (Array.replicate 30 0) 0
  let lt := buildTree lf lenExtra fixedLens 257 15
  let dt := buildTree df distExtra fixedDists 0 15
  let rl := runLens dt.len dt.top (runLens lt.len lt.top #[])
  let bt := buildTree (rl.foldl (fun (a : Array Nat) (s, _) => a.modify s (· + 1)) (Array.replicate 19 0)) #[2, 3, 7] #[] 16 7
  let mut nc := 19
  while nc > 4 && bt.len[codeOrder[nc - 1]!]! == 0 do nc := nc - 1
  let stat := (lt.stat + dt.stat + 10) / 8
  let dyn := (lt.opt + dt.opt + bt.opt + 3 * nc + 14 + 10) / 8
  let best := if stat ≤ dyn || fixedOnly then stat else dyn
  if size + 4 ≤ best then if let some t := text then return putStored w t last
  let fin := if last then 1 else 0
  if stat == best then
    let { out, acc, n } := w.put (2 + fin) 3
    return (putSyms syms fixedCodes.get.1 fixedCodes.get.2 0 out acc n).put 0 7
  let mut w := (((w.put (4 + fin) 3).put (lt.top - 257) 5).put (dt.top - 1) 5).put (nc - 4) 4
  for i in [0:nc] do w := w.put bt.len[codeOrder[i]!]! 3
  let cc := codesOf bt.len
  for (s, v, b) in rl do w := (w.put (cc[s]! >>> 4) bt.len[s]!).put v b
  let lc := codesOf lt.len
  let { out, acc, n } := w
  return (putSyms syms lc (codesOf dt.len) 0 out acc n).put (lc[256]! >>> 4) lt.len[256]!

/-- How many bytes from `a` and from `b` are the same, 258 at most. -/
@[inline] def matchLenU (s : @& ByteArray) (a b : USize) : USize := sameU s a b 0 258
@[noinline] def matchLen (s : @& ByteArray) (a b : Nat) : Nat := (matchLenU s a.toUSize b.toUSize).toNat

/-- What does not change while a text is searched. -/
structure Search where
  wsize : Nat
  shift : Nat
  hmask : Nat
  /-- `good_length`, `max_lazy`, `nice_length`, `max_chain`. -/
  good : Nat
  lazy : Nat
  nice : Nat
  chain : Nat
  /-- Short matches are not wanted. -/
  filtered : Bool
  /-- As many symbols make a block. -/
  most : Nat
  deriving Inhabited

/-- `longest_match`, from the place `c`: `length * 65536 + place`. The window ends with the text, so nothing is matched after it. -/
partial def longestU (win : @& ByteArray) (prev : @& Array Nat) (mask limit nice i c k best at_ : USize) : USize :=
  if i + best ≥ win.size.toUSize then best * 65536 + at_ else
  let l := if byteU win (c + best) == byteU win (i + best) then matchLenU win c i else 0
  if l > best && l ≥ nice then l * 65536 + c else
  let at_ := if l > best then c else at_
  let best := if l > best then l else best
  let c := getU prev (c &&& mask)
  if c ≤ limit || k ≤ 1 then best * 65536 + at_ else longestU win prev mask limit nice i c (k - 1) best at_
@[inline] def longest (win : @& ByteArray) (prev : @& Array Nat) (mask limit nice i c k best at_ : Nat) : Nat :=
  (longestU win prev mask.toUSize limit.toUSize nice.toUSize i.toUSize c.toUSize k.toUSize best.toUSize at_.toUSize).toNat

/-- The places that begin with the same three bytes: the last one in `head`, the one before in `prev`, which grows up to the size of the window. -/
@[inline] def setPrev (prev : Array Nat) (k v : Nat) : Array Nat :=
  if k < prev.size then prev.set! k v else if k == prev.size then prev.push v else (prev ++ Array.replicate (k - prev.size) 0).push v

/-- Remember the places from `i` to `stop`. -/
partial def insertU (win : @& ByteArray) (shift hmask mask : USize) (head prev : Array Nat) (h i stop : USize) : Array Nat × Array Nat × Nat :=
  if i ≥ stop then (head, prev, h.toNat) else
  let h := ((h <<< shift) ^^^ (byteU win (i + 2)).toUSize) &&& hmask
  let p := getU head h
  let k := i &&& mask
  insertU win shift hmask mask (setU head h i) (if k < prev.size.toUSize then setU prev k p else setPrev prev k.toNat p.toNat) h (i + 1) stop
@[inline] def insert (c : Search) (win : @& ByteArray) (head prev : Array Nat) (h i stop : Nat) : Array Nat × Array Nat × Nat :=
  insertU win c.shift.toUSize c.hmask.toUSize (c.wsize - 1).toUSize head prev h.toUSize i.toUSize stop.toUSize

/-- The places once the window has moved by `w`: those that went out of it are 0. -/
partial def slideU (w : USize) (a : Array Nat) (i : USize) : Array Nat :=
  if i < a.size.toUSize then
    let m := getU a i
    slideU w (setU a i (if m ≥ w then m - w else 0)) (i + 1)
  else a

/-- Why a search stopped: more text is wanted, or a block is full; then, with `lit`, its last symbol is the byte before the place, which is still to be passed. -/
structure Found where
  head : Array Nat
  prev : Array Nat
  syms : Array Nat
  h : Nat
  i : Nat
  /-- The match at the place before (`deflate_slow`), and if there is a place before that has no symbol. -/
  len : Nat := 2
  start : Nat := 0
  avail : Bool := false
  full : Bool := false
  lit : Bool := false
  deriving Inhabited

/-- `deflate_fast`, as long as `need` bytes are ahead. -/
partial def fast (c : Search) (win : ByteArray) (need : Nat) (head prev syms : Array Nat) (h i : Nat) : Found :=
  if syms.size ≥ c.most then { head, prev, syms, h, i, full := true } else
  let ahead := win.size - i
  if ahead < need then { head, prev, syms, h, i } else
  if ahead < 3 then fast c win need head prev (syms.push (win.get! i).toNat) h (i + 1) else
  let h := ((h <<< c.shift) ^^^ (win.get! (i + 2)).toNat) &&& c.hmask
  let p := head[h]!
  let head := head.set! h i
  let prev := setPrev prev (i &&& (c.wsize - 1)) p
  let far := c.wsize - 262
  let m := if p != 0 && i - p ≤ far then longest win prev (c.wsize - 1) (i - far) (min c.nice ahead) i p c.chain 2 0 else 0
  let len := m >>> 16
  if len < 3 then fast c win need head prev (syms.push (win.get! i).toNat) h (i + 1) else
  let syms := syms.push ((i - (m &&& 65535)) * 256 + (len - 3))
  let j := i + len
  if len ≤ c.lazy && ahead - len ≥ 3 then
    let (head, prev, h) := insert c win head prev h (i + 1) j
    fast c win need head prev syms h j
  else
    let at_ (k : Nat) : Nat := if k < win.size then (win.get! k).toNat else 0
    fast c win need head prev syms (((at_ j <<< c.shift) ^^^ at_ (j + 1)) &&& c.hmask) j

/-- `deflate_slow`: a match is taken if there is none better at the next place. -/
partial def slow (c : Search) (win : ByteArray) (need : Nat) (head prev syms : Array Nat) (h i len start : Nat) (avail : Bool) : Found :=
  let ahead := win.size - i
  if ahead < need then { head, prev, syms, h, i, len, start, avail } else
  let h := if ahead ≥ 3 then ((h <<< c.shift) ^^^ (win.get! (i + 2)).toNat) &&& c.hmask else h
  let p := if ahead ≥ 3 then head[h]! else 0
  let head := if ahead ≥ 3 then head.set! h i else head
  let prev := if ahead ≥ 3 then setPrev prev (i &&& (c.wsize - 1)) p else prev
  let far := c.wsize - 262
  let m := if p != 0 && len < c.lazy && i - p ≤ far then
      longest win prev (c.wsize - 1) (i - far) (min c.nice ahead) i p (if len ≥ c.good then c.chain / 4 else c.chain) len start
    else 2 * 65536 + start
  let new := min (m >>> 16) ahead
  let place := m &&& 65535
  let new := if new ≤ 5 && (c.filtered || (new == 3 && i - place > 4096)) then 2 else new
  if len ≥ 3 && new ≤ len then
    let syms := syms.push ((i - 1 - start) * 256 + (len - 3))
    let j := i + len - 1
    let (head, prev, h) := insert c win head prev h (i + 1) (min j (win.size - 2))
    if syms.size ≥ c.most then { head, prev, syms, h, i := j, start := place, full := true }
    else slow c win need head prev syms h j 2 place false
  else if avail then
    let syms := syms.push (win.get! (i - 1)).toNat
    if syms.size ≥ c.most then { head, prev, syms, h, i, len := new, start := place, avail, full := true, lit := true }
    else slow c win need head prev syms h (i + 1) new place true
  else slow c win need head prev syms h (i + 1) new place true

/-- `deflate_rle`: only matches of the byte before. -/
partial def runs (win : ByteArray) (most need : Nat) (syms : Array Nat) (i : Nat) : Array Nat × Nat :=
  let ahead := win.size - i
  if syms.size ≥ most || ahead < need then (syms, i) else
  let n := if ahead ≥ 3 && i > 0 then matchLen win (i - 1) i else 0
  if n ≥ 3 then runs win most need (syms.push (256 + (n - 3))) (i + n) else runs win most need (syms.push (win.get! i).toNat) (i + 1)

/-- `deflate_huff`: no matches. -/
partial def bytesOnly (win : ByteArray) (most : Nat) (syms : Array Nat) (i : Nat) : Array Nat × Nat :=
  if syms.size ≥ most || i ≥ win.size then (syms, i) else bytesOnly win most (syms.push (win.get! i).toNat) (i + 1)

/-- Compression state (`deflate_state` and `z_stream`). The window ends with the text that was read: `lookahead` is `win.size - i`. -/
structure Def where
  wrap : Wrap
  wbits : Nat
  level : Nat
  strategy : Nat := 0
  mem : Nat := 8
  /-- The system, in the header of gzip. -/
  os : Nat := 3
  win : ByteArray := ByteArray.empty
  head : Array Nat := #[]
  prev : Array Nat := #[]
  syms : Array Nat := #[]
  h : Nat := 0
  /-- `strstart`, and `block_start`, which is out of the window when it is negative. -/
  i : Nat := 0
  block : Int := 0
  /-- As many places before `i` are not yet in `head`. -/
  late : Nat := 0
  len : Nat := 2
  start : Nat := 0
  avail : Bool := false
  bits : Bits := {}
  /-- Input, and how much of it was read. -/
  src : ByteArray := ByteArray.empty
  read : Nat := 0
  out : ByteArray := ByteArray.empty
  /-- Room for output, and how many blocks of it the caller gave: what is written depends on it, a little. -/
  room : Nat := 0
  blocks : Nat := 0
  lastFlush : Int := -2
  check : UInt32 := 1
  total : Nat := 0
  started : Bool := false
  dict : Option UInt32 := none
  /-- `FINISH_STATE`; then, with the bytes after the last block, the end. -/
  closed : Bool := false
  finished : Bool := false
  deriving Inhabited

def Def.wsize (d : Def) : Nat := 1 <<< d.wbits
def Def.search (d : Def) : Search :=
  let (good, lazy, nice, chain) := #[(0, 0, 0, 0), (4, 4, 8, 4), (4, 5, 16, 8), (4, 6, 32, 32), (4, 4, 16, 16), (8, 16, 32, 32), (8, 16, 128, 128),
    (8, 32, 128, 256), (32, 128, 258, 1024), (32, 258, 258, 4096)][d.level]!
  { wsize := d.wsize, shift := (d.mem + 9) / 3, hmask := (1 <<< (d.mem + 7)) - 1, good, lazy, nice, chain, filtered := d.strategy == 1, most := (1 <<< (d.mem + 6)) - 1 }
def Def.waiting (d : Def) : Nat := d.src.size - d.read
def Def.noPlaces (d : Def) : Def := { d with head := Array.replicate (1 <<< (d.mem + 7)) 0, prev := #[] }

/-- `flush_pending`. -/
def Def.pour (d : Def) : Def :=
  let { out := p, acc, n } := d.bits
  let d := { d with bits := {} }
  if p.size ≤ d.room then
    let k := p.size
    let out := d.out
    let d := { d with out := ByteArray.empty }
    { d with out := out ++ p, room := d.room - k, bits := { acc, n } }
  else { d with out := d.out ++ p.extract 0 d.room, room := 0, bits := { out := p.extract d.room p.size, acc, n } }

/-- `fill_window`. -/
partial def Def.fill (d : Def) : Def :=
  let w := d.wsize
  let more := 2 * w - d.win.size
  let (d, more) := if d.i < 2 * w - 262 then (d, more) else
    let slide (a : Array Nat) : Array Nat := slideU w.toUSize a 0
    let { win, head, prev, .. } := d
    let d := { d with win := ByteArray.empty, head := #[], prev := #[] }
    ({ d with win := win.extract w win.size, head := slide head, prev := slide prev, start := d.start - w, i := d.i - w, block := d.block - w, late := min d.late (d.i - w) }, more + w)
  if d.waiting == 0 then d else
  let k := min more d.waiting
  let win := d.win
  let d := { d with win := ByteArray.empty }
  let d := { d with win := win ++ d.src.extract d.read (d.read + k), read := d.read + k }
  let d := if d.win.size - d.i + d.late < 3 then d else
    let c := d.search
    let s := d.i - d.late
    let h := (((d.win.get! s).toNat <<< c.shift) ^^^ (d.win.get! (s + 1)).toNat) &&& c.hmask
    let stop := min d.i (d.win.size - 2)
    let { head, prev, .. } := d
    let d := { d with head := #[], prev := #[] }
    let (head, prev, h) := insert c d.win head prev h s stop
    { d with head, prev, h, late := d.i - stop }
  if d.win.size - d.i < 262 && d.waiting > 0 then d.fill else d

/-- `FLUSH_BLOCK_ONLY`. -/
def Def.flushBlock (d : Def) (last : Bool) : Def :=
  let text := if d.block ≥ 0 then some (d.win.extract d.block.toNat d.i) else none
  let { bits, syms, .. } := d
  let d := { d with bits := {}, syms := #[] }
  Def.pour { d with bits := putBlock bits syms (d.i - d.block).toNat text last (d.strategy == 4), block := d.i }

inductive State | needMore | blockDone | finishStarted | finishDone
  deriving BEq, Inhabited

/-- `deflate_fast`, `deflate_slow`, `deflate_rle` and `deflate_huff` around their searches. -/
partial def Def.compress (d : Def) (flush : Nat) : Def × State :=
  let ahead := d.win.size - d.i
  let few := if d.strategy == 2 then 1 else if d.strategy == 3 then 259 else 262
  let d := if ahead < few then d.fill else d
  let ahead := d.win.size - d.i
  if ahead < few && flush == 0 then (d, .needMore) else
  if ahead == 0 then
    let d := if d.avail then { d with syms := d.syms.push (d.win.get! (d.i - 1)).toNat, avail := false } else d
    let d := { d with late := if d.strategy == 2 || d.strategy == 3 then 0 else min d.i 2 }
    if flush == 4 then
      let d := d.flushBlock true
      (d, if d.room == 0 then .finishStarted else .finishDone)
    else if d.syms.size > 0 then
      let d := d.flushBlock false
      (d, if d.room == 0 then .needMore else .blockDone)
    else (d, .blockDone)
  else
    let c := d.search
    -- at the end of the text too, the window slides as soon as it can
    let need := if ahead ≥ few then few else if d.i + ahead < 2 * d.wsize - 262 then 1 else ahead
    let { head, prev, syms, .. } := d
    let d := { d with head := #[], prev := #[], syms := #[] }
    let r : Found := if d.strategy == 2 then let (syms, i) := bytesOnly d.win c.most syms d.i; { head, prev, syms, h := d.h, i, full := syms.size ≥ c.most }
      else if d.strategy == 3 then let (syms, i) := runs d.win c.most need syms d.i; { head, prev, syms, h := d.h, i, full := syms.size ≥ c.most }
      else if d.level < 4 then fast c d.win need head prev syms d.h d.i
      else slow c d.win need head prev syms d.h d.i d.len d.start d.avail
    let d := { d with head := r.head, prev := r.prev, syms := r.syms, h := r.h, i := r.i, len := r.len, start := r.start, avail := r.avail }
    if !r.full then d.compress flush else
    let d := d.flushBlock false
    let d := if r.lit then { d with i := d.i + 1 } else d
    if d.room == 0 then (d, .needMore) else d.compress flush

/-- `deflate_stored`. -/
def Def.store (d : Def) (flush : Nat) : Def × State := Id.run do
  let mut d := d
  let w := d.wsize
  let pend := 1 <<< (d.mem + 8)
  let least := min (pend - 5) w
  let before := d.read
  let mut last := false
  repeat
    let headSize := (d.bits.n + 42) / 8
    if d.room < headSize then break
    let left := d.i - d.block.toNat
    let all := left + d.waiting
    let len := min (min 65535 all) (d.room - headSize)
    if len < least && ((len == 0 && flush != 4) || flush == 0 || len != all) then break
    last := flush == 4 && len == all
    let bits := d.bits
    d := { d with bits := {} }
    let bits := ((bits.put (if last then 1 else 0) 3).align.put len 16).put (0xFFFF - len) 16
    d := Def.pour { d with bits }
    let k := min left len
    let out := d.out
    d := { d with out := ByteArray.empty }
    d := { d with out := (out ++ d.win.extract d.block.toNat (d.block.toNat + k)) ++ d.src.extract d.read (d.read + (len - k)),
                  block := d.block + k, read := d.read + (len - k), room := d.room - len }
    if last then break
  let used := d.read - before
  if used > 0 then
    if used ≥ w then d := { d with win := d.src.extract (d.read - w) d.read, i := w }
    else
      let win := if 2 * w - d.i ≤ used then d.win.extract w d.win.size else d.win
      d := { d with win := win ++ d.src.extract before d.read, i := win.size + used }
    d := { d with block := d.i }
  if last then return (d, .finishDone)
  if flush != 0 && flush != 4 && d.waiting == 0 && d.block == d.i then return (d, .blockDone)
  let mut have_ := 2 * w - d.i
  if d.waiting > have_ && d.block ≥ w then
    d := { d with win := d.win.extract w d.win.size, i := d.i - w, block := d.block - w }
    have_ := have_ + w
  let k := min have_ d.waiting
  d := { d with win := d.win ++ d.src.extract d.read (d.read + k), read := d.read + k, i := d.i + k }
  let most := min (pend - (d.bits.n + 42) / 8) 65535
  let left := d.i - d.block.toNat
  if left ≥ min most w || ((left > 0 || flush == 4) && flush != 0 && d.waiting == 0 && left ≤ most) then
    let len := min left most
    last := flush == 4 && d.waiting == 0 && len == left
    d := Def.pour { d with bits := putStored d.bits (d.win.extract d.block.toNat (d.block.toNat + len)) last, block := d.block + len }
  return (d, if last then .finishStarted else .needMore)

def beBytes (v : UInt32) : ByteArray := ⟨#[(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8]⟩
def leBytes (v : UInt32) : ByteArray := ⟨#[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]⟩

def Def.header (d : Def) : Def := Id.run do
  if d.started then return d
  let d := { d with started := true }
  let raw (b : ByteArray) : Def := { d with bits := { d.bits with out := d.bits.out ++ b } }
  match d.wrap with
  | .zlib =>
    let lv := if d.strategy ≥ 2 || d.level < 2 then 0 else if d.level < 6 then 1 else if d.level == 6 then 2 else 3
    let a := (8 + (d.wbits - 8) * 16) * 256 + lv * 64 + (if d.dict.isSome then 32 else 0)
    let a := a + (31 - a % 31)
    return raw (⟨#[(a / 256).toUInt8, (a % 256).toUInt8]⟩ ++ (match d.dict with | some i => beBytes i | none => ByteArray.empty))
  | .gzip => return raw ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, if d.level == 9 then 2 else if d.strategy ≥ 2 || d.level < 2 then 4 else 0, d.os.toUInt8]⟩
  | _ => return d

/-- `deflate`, with the flush modes of zlib: 0 none, 1 partial, 2 sync, 3 full, 4 finish, 5 block. -/
def Def.deflate (d : Def) (flush : Nat) : Def := Id.run do
  let rank (f : Int) : Int := f * 2 - (if f > 4 then 9 else 0)
  let old := d.lastFlush
  let mut d := { d with lastFlush := flush }
  if d.bits.out.size > 0 then
    d := d.pour
    if d.room == 0 then return { d with lastFlush := -1 }
  else if d.waiting == 0 && rank flush ≤ rank old && flush != 4 then return d
  if !d.started then
    d := d.header.pour
    if d.bits.out.size > 0 then return { d with lastFlush := -1 }
  if d.waiting > 0 || d.i < d.win.size || (flush != 0 && !d.closed) then
    let (e, st) := if d.level == 0 then d.store flush else d.compress flush
    d := e
    if st == .finishStarted || st == .finishDone then d := { d with closed := true }
    if st == .needMore || st == .finishStarted then return if d.room == 0 then { d with lastFlush := -1 } else d
    if st == .blockDone then
      let bits := d.bits
      d := { d with bits := {} }
      if flush == 1 then d := { d with bits := (bits.put 2 3).put 0 7 }
      else if flush == 5 then d := { d with bits }
      else
        d := { d with bits := putStored bits ByteArray.empty false }
        if flush == 3 then
          if d.level > 0 then d := d.noPlaces
          if d.i == d.win.size then d := { d with win := ByteArray.empty, i := 0, block := 0, late := 0 }
      d := d.pour
      if d.room == 0 then return { d with lastFlush := -1 }
  if flush != 4 || d.finished then return d
  let tail := match d.wrap with
    | .zlib => beBytes d.check
    | .gzip => leBytes d.check ++ leBytes d.total.toUInt32
    | _ => ByteArray.empty
  return Def.pour { d with bits := { d.bits.align with out := d.bits.align.out ++ tail }, finished := true }

/-- What `zlibmodule.c` does around `deflate`: a new buffer, of the sizes of `pycore_blocks_output_buffer.h`, as long as the last one was filled. -/
partial def Def.run (d : Def) (flush : Nat) : Def :=
  let d := if d.room > 0 then d else
    let k := #[32, 64, 256, 1024, 4096, 8192, 16384, 16384, 32768, 32768, 32768, 32768, 65536, 65536, 131072, 131072].getD d.blocks 262144
    { d with room := k * 1024, blocks := d.blocks + 1 }
  let d := d.deflate flush
  if d.room == 0 then d.run flush else d

def Def.give (d : Def) (b : ByteArray) : Def :=
  { d with src := b, read := 0, total := d.total + b.size, check := match d.wrap with | .zlib => adler32 b d.check | .gzip => crc32 b d.check | _ => d.check }

/-- Take the output; the next call begins with a buffer of its own. -/
def Def.take (d : Def) : ByteArray × Def :=
  let out := d.out
  (out, { d with out := ByteArray.empty, room := 0, blocks := 0, src := ByteArray.empty, read := 0 })

def Def.add (d : Def) (b : ByteArray) : Def := (d.give b).run 0
def Def.flush (d : Def) (mode : Nat) : Def := if mode == 0 || d.finished then d else d.run mode
/-- `zlib.compress`: all the text at once, with the order to finish. -/
def Def.whole (d : Def) (b : ByteArray) : ByteArray := ((d.give b).run 4).out

/-- `deflateInit2`, and `deflateSetDictionary` if there is a dictionary. -/
def Def.new (wrap : Wrap) (wbits level strategy mem os : Nat) (zdict : ByteArray) : Def :=
  let d : Def := { wrap, wbits := max wbits 9, level, strategy, mem, os, check := if wrap == .gzip then 0 else 1 }
  let d := if level == 0 then d else d.noPlaces
  if zdict.isEmpty then d else
  let win := zdict.extract (zdict.size - min zdict.size d.wsize) zdict.size
  let id := if wrap == .zlib then some (adler32 zdict 1) else none
  let n := win.size
  if level == 0 then { d with win, i := n, block := n, dict := id } else
  let c := d.search
  let { head, prev, .. } := d
  let d := { d with head := #[], prev := #[] }
  let at_ (k : Nat) : Nat := if k < n then (win.get! k).toNat else 0
  let (head, prev, h) := insert c win head prev (((at_ 0 <<< c.shift) ^^^ at_ 1) &&& c.hmask) 0 (n - 2)
  { d with win, head, prev, h, i := n, block := n, late := min n 2, dict := id }

end LeanPython.VM.Zlib
