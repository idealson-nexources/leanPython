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
def fixedLit : Huff := .of fixedLens
def fixedDist : Huff := .of (Array.replicate 32 5)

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
    | 1 => modify ({ · with phase := .codes fixedLit fixedDist, last })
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
    | .stored (_ + 1) => if ahead && s.out.size + 1 ≥ limit then return (s, .full)
      let a := s.out.size
      match step (if ahead then limit - 1 else limit) s with
      | .ok ((), t) => s := note t a
      | .error e => return (s, e)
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
      match step limit s with
      | .ok ((), t) => s := note t a
      | .error e => return (s, e)
  return (s, .eob)

-- ============================================================
-- Encoding
-- ============================================================

/-- Output of bits, least significant first. -/
structure Bits where
  out : ByteArray := ByteArray.empty
  acc : UInt64 := 0
  n : Nat := 0
  deriving Inhabited

def Bits.put (w : Bits) (v n : Nat) : Bits := Id.run do
  let mut { out, acc, n := k } := w
  acc := acc ||| (v.toUInt64 <<< k.toUInt64)
  k := k + n
  while k ≥ 8 do
    out := out.push acc.toUInt8
    acc := acc >>> 8
    k := k - 8
  return { out, acc, n := k }
def Bits.align (w : Bits) : Bits := if w.n == 0 then w else w.put 0 (8 - w.n)

/-- Code lengths of a Huffman code for the frequencies, no longer than `limit`. -/
partial def huffLens (freq : Array Nat) (limit : Nat) : Array Nat := Id.run do
  let used := (Array.range freq.size).filter (freq[·]! > 0)
  if used.size ≤ 1 then return (Array.range freq.size).map fun i => if used.contains i then 1 else 0
  -- two queues: leaves by weight, then inner nodes in order of creation
  let leaves := used.qsort fun a b => freq[a]! < freq[b]! || (freq[a]! == freq[b]! && a < b)
  let n := leaves.size
  let mut w := leaves.map (freq[·]!)
  let mut parent := Array.replicate (2 * n) 0
  let mut i := 0
  let mut j := n
  while w.size < 2 * n - 1 do
    let mut s := 0
    for _ in [0:2] do
      let leaf := i < n && (j ≥ w.size || w[i]! ≤ w[j]!)
      let k := if leaf then i else j
      if leaf then i := i + 1 else j := j + 1
      s := s + w[k]!
      parent := parent.set! k w.size
    w := w.push s
  let mut depth := Array.replicate (2 * n) 0
  let mut out := Array.replicate freq.size 0
  let mut top := 0
  for r in [1:2 * n - 1] do
    let k := 2 * n - 2 - r
    depth := depth.set! k (depth[parent[k]!]! + 1)
    if k < n then
      out := out.set! leaves[k]! depth[k]!
      top := max top depth[k]!
  if top > limit then return huffLens (freq.map fun f => if f == 0 then 0 else f / 2 + 1) limit
  return out

def slot (base : Array Nat) (v : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := base.size
  while lo + 1 < hi do
    let m := (lo + hi) / 2
    if base[m]! ≤ v then lo := m else hi := m
  return lo
def lenSlot : Array Nat := (Array.range 259).map fun l => if l == 258 then 28 else slot lenBase (max l 3)

/-- Compression state: text from the start of the window, and how much of it was written. -/
structure Def where
  wrap : Wrap
  wbits : Nat
  level : Nat
  strategy : Nat := 0
  buf : ByteArray := ByteArray.empty
  done : Nat := 0
  bits : Bits := {}
  check : UInt32 := 1
  total : Nat := 0
  started : Bool := false
  dict : Option UInt32 := none
  finished : Bool := false
  deriving Inhabited

@[extern c inline "({ const uint8_t* p_ = lean_sarray_cptr(#1); size_t e_ = lean_sarray_size(#1) - #3, n_ = 0; if (e_ > 258) e_ = 258; \
  for (; n_ + 8 <= e_; n_ += 8) { uint64_t a_, b_; __builtin_memcpy(&a_, p_ + #2 + n_, 8); __builtin_memcpy(&b_, p_ + #3 + n_, 8); if (a_ != b_) break; } \
  while (n_ < e_ && p_[#2 + n_] == p_[#3 + n_]) n_++; n_; })"]
private opaque matchLenPrim (s : @& ByteArray) (a b : USize) : USize
/-- How many bytes from `a` and from `b` are the same, 258 at most; `a < b ≤ s.size`. -/
@[noinline] def matchLen (s : @& ByteArray) (a b : Nat) : Nat := (matchLenPrim s a.toUSize b.toUSize).toNat

/-- The longest match for the text at `i` among the places in the chain that begins with `c`, as `len * 65536 + distance`. -/
partial def longest (s : ByteArray) (prev : Array Nat) (window i c k best dist : Nat) : Nat :=
  if c == 0 || k == 0 || i - (c - 1) > window then best * 65536 + dist else
  let q := c - 1
  if best < 3 || (i + best < s.size && s.get! (q + best) == s.get! (i + best)) then
    let l := matchLen s q i
    if l > best then
      if l ≥ 258 then l * 65536 + (i - q) else longest s prev window i prev[q]! (k - 1) l (i - q)
    else longest s prev window i prev[q]! (k - 1) best dist
  else longest s prev window i prev[q]! (k - 1) best dist

@[extern c inline "({ const uint8_t* p_ = lean_sarray_cptr(#1) + #2; (size_t)((p_[0] << 10 ^ p_[1] << 5 ^ p_[2]) & 32767); })"]
private opaque hash3 (s : @& ByteArray) (i : USize) : USize
/-- Remember the places from `i` to `stop`, which begin no token. -/
partial def pass (s : ByteArray) (head prev : Array Nat) (i stop : Nat) : Array Nat × Array Nat :=
  if i ≥ stop then (head, prev) else
  let h := (hash3 s i.toUSize).toNat
  let c := head[h]!
  pass s (head.set! h (i + 1)) (prev.set! i c) (i + 1) stop

/-- `pend`, `pendD`: the match found at `i - 1`; no token begins before `skip`. -/
partial def tokens (s : ByteArray) (window chain : Nat) (lazy : Bool) (head prev toks : Array Nat) (i pend pendD skip : Nat) : Array Nat :=
  if i ≥ s.size then if pend > 0 then toks.push (pend * 65536 + pendD) else toks else
  if i < skip then
    let (head, prev) := pass s head prev i (min skip (s.size - 2))
    tokens s window chain lazy head prev toks skip pend pendD skip
  else
    -- one function and not two that call each other: that is no loop for the compiler, and took the stack of a thread
    let (head, prev, m) := if i + 2 < s.size then
        let h := (hash3 s i.toUSize).toNat
        let c := head[h]!
        let m := if chain > 0 then longest s prev window i c chain 0 0 else 0
        (head.set! h (i + 1), prev.set! i c, m)
      else (head, prev, 0)
    let best := m >>> 16
    let dist := m &&& 65535
    let best := if best < 3 || (best == 3 && dist > 4096) then 0 else best
    if pend > 0 then
      if best > pend then tokens s window chain lazy head prev (toks.push (s.get! (i - 1)).toNat) (i + 1) best dist skip
      else tokens s window chain lazy head prev (toks.push (pend * 65536 + pendD)) (i + 1) 0 pendD (i - 1 + pend)
    else if best > 0 then
      if lazy && best < 32 then tokens s window chain lazy head prev toks (i + 1) best dist skip
      else tokens s window chain lazy head prev (toks.push (best * 65536 + dist)) (i + 1) pend pendD (i + best)
    else tokens s window chain lazy head prev (toks.push (s.get! i).toNat) (i + 1) pend pendD skip

/-- Tokens (`len * 65536 + distance`, or a byte) for the text from `start`. -/
def lz77 (s : ByteArray) (start window chain : Nat) (lazy : Bool) : Array Nat :=
  tokens s window chain lazy (Array.replicate 32768 0) (Array.replicate s.size 0) (Array.mkEmpty (s.size - start)) (start - min start window) 0 0 start

def runLens (a : Array Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut r := #[]
  let mut i := 0
  while i < a.size do
    let v := a[i]!
    let mut n := 1
    while i + n < a.size && a[i + n]! == v do n := n + 1
    i := i + n
    if v == 0 then
      while n ≥ 11 do
        let k := min n 138
        r := r.push (18, k - 11, 7)
        n := n - k
      if n ≥ 3 then
        r := r.push (17, n - 3, 3)
        n := 0
    else
      r := r.push (v, 0, 0)
      n := n - 1
      while n ≥ 3 do
        let k := min n 6
        r := r.push (16, k - 3, 2)
        n := n - k
    for _ in [0:n] do r := r.push (v, 0, 0)
  return r

def putStored (w : Bits) (s : ByteArray) (last : Bool) : Bits := Id.run do
  let mut w := w
  let mut i := 0
  repeat do
    let k := min 65535 (s.size - i)
    let fin := i + k ≥ s.size
    w := ((w.put (if last && fin then 1 else 0) 3).align.put k 16).put (0xFFFF - k) 16
    w := { w with out := w.out ++ s.extract i (i + k) }
    i := i + k
    if fin then break
  return w

/-- One block with the cheapest encoding. -/
def putBlock (w : Bits) (toks : Array Nat) (text : ByteArray) (last fixedOnly : Bool) : Bits := Id.run do
  let mut lf := Array.replicate 286 0
  let mut df := Array.replicate 30 0
  let mut extra := 0
  for t in toks do
    if t < 256 then lf := lf.modify t (· + 1)
    else
      let l := lenSlot[t / 65536]!
      let d := slot distBase (t % 65536)
      lf := lf.modify (257 + l) (· + 1)
      df := df.modify d (· + 1)
      extra := extra + lenExtra[l]! + distExtra[d]!
  lf := lf.set! 256 1
  let cost (f l : Array Nat) := (Array.range f.size).foldl (fun a i => a + f[i]! * l[i]!) 0
  let ll := huffLens lf 15
  let dl := huffLens df 15
  let trim (a : Array Nat) (lo : Nat) : Array Nat := Id.run do
    let mut n := a.size
    while n > lo && a[n - 1]! == 0 do n := n - 1
    return a.extract 0 n
  let llT := trim ll 257
  let dlT := trim dl 1
  let rl := runLens (llT ++ dlT)
  let cf := rl.foldl (fun (a : Array Nat) (s, _) => a.modify s (· + 1)) (Array.replicate 19 0)
  let cl0 := huffLens cf 7
  -- a code of one symbol is not complete, so another symbol is given a code
  let cl := if (cl0.filter (· != 0)).size == 1 then cl0.set! (if cl0[0]! == 0 then 0 else 1) 1 else cl0
  let cc := canon cl
  let mut nc := 19
  while nc > 4 && cl[codeOrder[nc - 1]!]! == 0 do nc := nc - 1
  let dyn := 3 + 14 + 3 * nc + rl.foldl (fun a (s, _, b) => a + cl[s]! + b) 0 + cost lf ll + cost df dl + extra
  let fixL := fixedLens
  let fix := 3 + cost lf fixL + 5 * df.foldl (· + ·) 0 + extra
  if text.size * 8 + 40 * (text.size / 65535 + 1) < min dyn fix && !fixedOnly then return putStored w text last
  let mut w := w
  let mut lens := (fixL, Array.replicate 30 5)
  if fix ≤ dyn || fixedOnly then w := w.put (2 + (if last then 1 else 0)) 3
  else
    w := (((w.put (4 + (if last then 1 else 0)) 3).put (llT.size - 257) 5).put (dlT.size - 1) 5).put (nc - 4) 4
    for i in [0:nc] do w := w.put cl[codeOrder[i]!]! 3
    for (s, v, b) in rl do w := (w.put cc[s]! cl[s]!).put v b
    lens := (ll, dl)
  let lc := canon lens.1
  let dc := canon lens.2
  for t in toks do
    if t < 256 then w := w.put lc[t]! lens.1[t]!
    else
      let l := lenSlot[t / 65536]!
      let d := slot distBase (t % 65536)
      w := (w.put lc[257 + l]! lens.1[257 + l]!).put (t / 65536 - lenBase[l]!) lenExtra[l]!
      w := (w.put dc[d]! lens.2[d]!).put (t % 65536 - distBase[d]!) distExtra[d]!
  return w.put lc[256]! lens.1[256]!

/-- Take the finished bytes. -/
def Def.take (d : Def) : ByteArray × Def := (d.bits.out, { d with bits := { d.bits with out := ByteArray.empty } })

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
  | .gzip => return raw ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, if d.level == 9 then 2 else if d.level == 1 then 4 else 0, 3]⟩
  | _ => return d

/-- Write the text waiting in the buffer. -/
def Def.emit (d : Def) (last : Bool) : Def := Id.run do
  let mut d := d.header
  if d.done < d.buf.size || last then
    let text := d.buf.extract d.done d.buf.size
    let w := d.bits
    d := { d with bits := {} }
    if d.level == 0 then d := { d with bits := putStored w text last }
    else
      let chain := if d.strategy == 2 then 0 else #[0, 4, 5, 8, 16, 32, 128, 256, 1024, 4096].getD d.level 128
      let window := if d.strategy == 3 then 1 else (1 <<< d.wbits) - 262
      let toks := lz77 d.buf d.done window chain (d.level ≥ 4)
      d := { d with bits := putBlock w toks text last (d.strategy == 4) }
    let keep := min d.buf.size 32768
    d := { d with buf := d.buf.extract (d.buf.size - keep) d.buf.size, done := keep }
  return d

def Def.add (d : Def) (b : ByteArray) : Def := Id.run do
  let mut d := { d.header with total := d.total + b.size, check := match d.wrap with | .zlib => adler32 b d.check | .gzip => crc32 b d.check | _ => d.check }
  let mut i := 0
  while i < b.size do
    let k := min (b.size - i) (65536 - min 65535 (d.buf.size - d.done))
    d := { d with buf := d.buf ++ b.extract i (i + k) }
    i := i + k
    if d.buf.size - d.done ≥ 65536 then d := d.emit false
  return d

/-- Flush modes of zlib: 1 partial, 2 sync, 3 full, 4 finish, 5 block. -/
def Def.flush (d : Def) (mode : Nat) : Def := Id.run do
  if mode == 0 then return d
  if mode == 4 then
    if d.finished then return d
    let d := d.emit true
    let b := d.bits.align
    let tail := match d.wrap with
      | .zlib => beBytes d.check
      | .gzip => leBytes d.check ++ leBytes d.total.toUInt32
      | _ => ByteArray.empty
    return { d with bits := { b with out := b.out ++ tail }, finished := true }
  let d := d.emit false
  if mode == 5 then return d
  if mode == 1 then return { d with bits := (d.bits.put 2 3).put 0 7 }
  let d := { d with bits := putStored d.bits ByteArray.empty false }
  if mode == 3 then return { d with buf := ByteArray.empty, done := 0 }
  return d

end LeanPython.VM.Zlib
