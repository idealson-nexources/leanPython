/- DEFLATE (RFC 1951): a full decoder, and an encoder that uses LZ77 matches with the fixed Huffman code. -/
set_option autoImplicit false

namespace LeanPython.VM.Zlib

def lenBase : Array Nat := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def lenExtra : Array Nat := #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
def distBase : Array Nat := #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]
def distExtra : Array Nat := #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]
def codeOrder : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

/-- Canonical code: how many codes have each length, and the symbols in code order. -/
structure Huff where
  count : Array Nat
  syms : Array Nat
deriving Inhabited

def Huff.of (lens : Array Nat) : Huff := Id.run do
  let mut count := Array.replicate 16 0
  for l in lens do count := count.modify l (· + 1)
  count := count.set! 0 0
  let mut offs := Array.replicate 17 0
  for i in [1:16] do offs := offs.set! (i + 1) (offs[i]! + count[i]!)
  let mut syms := Array.replicate lens.size 0
  for h : i in [0:lens.size] do
    let l := lens[i]!
    if l != 0 then
      syms := syms.set! offs[l]! i
      offs := offs.modify l (· + 1)
  return { count, syms }

def fixedLens : Array Nat := (Array.range 288).map fun i => if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8
def fixedLit : Huff := .of fixedLens
def fixedDist : Huff := .of (Array.replicate 30 5)

/-- Failure: the input ended early, or it is not a valid stream. -/
inductive Err where
  | short | bad (msg : String)

structure In where
  s : ByteArray
  pos : Nat  -- in bits

abbrev R := StateT In (Except Err)

@[inline] def bit : R Nat := fun st =>
  let i := st.pos / 8
  if h : i < st.s.size then .ok (((st.s[i] >>> (st.pos % 8).toUInt8) &&& 1).toNat, { st with pos := st.pos + 1 }) else .error .short

def bits (n : Nat) : R Nat := do
  let mut r := 0
  for i in [0:n] do r := r + (← bit) <<< i
  return r

def sym (h : Huff) : R Nat := do
  let mut code := 0
  let mut first := 0
  let mut idx := 0
  for l in [1:16] do
    code := code + (← bit)
    let c := h.count[l]!
    if code < first + c then return h.syms[idx + (code - first)]!
    idx := idx + c
    first := (first + c) * 2
    code := code * 2
  throw (.bad "invalid code")

partial def codes (lit dist : Huff) (limit : Nat) (out : ByteArray) : R ByteArray := do
  let s ← sym lit
  if s < 256 then codes lit dist limit (out.push s.toUInt8)
  else if s == 256 then return out
  else
    if s > 285 then throw (.bad "invalid literal/length code")
    let len := lenBase[s - 257]! + (← bits lenExtra[s - 257]!)
    let d ← sym dist
    if d > 29 then throw (.bad "invalid distance code")
    let back := distBase[d]! + (← bits distExtra[d]!)
    if back > out.size then throw (.bad "invalid distance too far back")
    let mut o := out
    for _ in [0:len] do o := o.push o[o.size - back]!
    codes lit dist limit o

partial def lengths (h : Huff) (n : Nat) (acc : Array Nat) : R (Array Nat) := do
  if acc.size ≥ n then
    if acc.size > n then throw (.bad "invalid bit length repeat")
    return acc
  match ← sym h with
  | 16 =>
    let some p := acc.back? | throw (.bad "invalid bit length repeat")
    lengths h n (acc ++ Array.replicate (3 + (← bits 2)) p)
  | 17 => lengths h n (acc ++ Array.replicate (3 + (← bits 3)) 0)
  | 18 => lengths h n (acc ++ Array.replicate (11 + (← bits 7)) 0)
  | l => lengths h n (acc.push l)

partial def blocks (out : ByteArray) : R ByteArray := do
  let last ← bits 1
  let out ← match ← bits 2 with
    | 0 =>
      modify fun st => { st with pos := (st.pos + 7) / 8 * 8 }
      let n ← bits 16
      if n + (← bits 16) != 0xFFFF then throw (.bad "invalid stored block lengths")
      let st ← get
      if st.pos / 8 + n > st.s.size then throw .short
      set { st with pos := st.pos + 8 * n }
      pure (out ++ st.s.extract (st.pos / 8) (st.pos / 8 + n))
    | 1 => codes fixedLit fixedDist 0 out
    | 2 =>
      let nl := 257 + (← bits 5)
      let nd := 1 + (← bits 5)
      let nc := 4 + (← bits 4)
      if nl > 286 || nd > 30 then throw (.bad "too many length or distance symbols")
      let mut cl := Array.replicate 19 0
      for i in [0:nc] do cl := cl.set! codeOrder[i]! (← bits 3)
      let ls ← lengths (.of cl) (nl + nd) #[]
      if ls[256]! == 0 then throw (.bad "invalid code -- missing end-of-block")
      codes (.of (ls.extract 0 nl)) (.of (ls.extract nl (nl + nd))) 0 out
    | _ => throw (.bad "invalid block type")
  if last == 1 then return out else blocks out

/-- Decompress from byte `start`; also returns the position of the first unused byte. -/
def inflate (s : ByteArray) (start : Nat) : Except Err (ByteArray × Nat) := do
  let (o, st) ← (blocks .empty).run { s, pos := 8 * start }
  return (o, (st.pos + 7) / 8)

structure Out where
  b : ByteArray := .empty
  acc : UInt64 := 0
  n : UInt64 := 0
deriving Inhabited

@[inline] partial def Out.put (o : Out) (v k : Nat) : Out :=
  flush o.b (o.acc ||| (v.toUInt64 <<< o.n)) (o.n + k.toUInt64)
where
  flush (b : ByteArray) (acc n : UInt64) : Out :=
    if n ≥ 8 then flush (b.push acc.toUInt8) (acc >>> 8) (n - 8) else { b, acc, n }

def rev (v n : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [0:n] do r := r * 2 + (v >>> i) % 2
  return r

/-- Fixed code words, already bit-reversed, with their lengths. -/
def litCode : Array (Nat × Nat) := (Array.range 288).map fun i =>
  if i < 144 then (rev (0x30 + i) 8, 8) else if i < 256 then (rev (0x190 + i - 144) 9, 9)
  else if i < 280 then (rev (i - 256) 7, 7) else (rev (0xC0 + i - 280) 8, 8)
def distCode : Array Nat := (Array.range 30).map (rev · 5)

def slot (base : Array Nat) (v : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := base.size
  while hi - lo > 1 do
    let mid := (lo + hi) / 2
    if base[mid]! ≤ v then lo := mid else hi := mid
  return lo

partial def matchLen (s : ByteArray) (a b n : Nat) : Nat :=
  if n < 258 && b + n < s.size && s[a + n]! == s[b + n]! then matchLen s a b (n + 1) else n

def deflate (s : ByteArray) (level : Nat) : ByteArray := Id.run do
  if level == 0 then
    let mut o := ByteArray.empty
    let mut i := 0
    repeat
      let n := min 65535 (s.size - i)
      o := o.push (if i + n == s.size then 1 else 0)
      for x in [n, 65535 - n] do o := (o.push x.toUInt8).push (x / 256).toUInt8
      o := o ++ s.extract i (i + n)
      i := i + n
      if i ≥ s.size then break
    return o
  let tries := if level < 4 then 8 else if level < 8 then 32 else 128
  let hash (i : Nat) : Nat := (((s[i]!.toUInt32 <<< 10) ^^^ (s[i + 1]!.toUInt32 <<< 5) ^^^ s[i + 2]!.toUInt32) &&& 0x7FFF).toNat
  let mut head : Array Nat := Array.replicate 32768 0  -- position + 1
  let mut prev : Array Nat := Array.replicate 32768 0
  let mut o := (({} : Out).put 1 1).put 1 2
  let mut i := 0
  while i < s.size do
    let mut best := 0
    let mut dist := 0
    if i + 2 < s.size then
      let mut c := head[hash i]!
      let mut k := tries
      while c != 0 && k > 0 && i - (c - 1) ≤ 32768 do
        let n := matchLen s (c - 1) i 0
        if n > best then
          best := n
          dist := i - (c - 1)
        let c' := prev[(c - 1) % 32768]!
        c := if c' < c then c' else 0
        k := if n == 258 then 0 else k - 1
    let step := if best ≥ 3 then best else 1
    if best ≥ 3 then
      let l := slot lenBase best
      let (w, n) := litCode[257 + l]!
      o := (o.put w n).put (best - lenBase[l]!) lenExtra[l]!
      let d := slot distBase dist
      o := (o.put distCode[d]! 5).put (dist - distBase[d]!) distExtra[d]!
    else
      let (w, n) := litCode[s[i]!.toNat]!
      o := o.put w n
    for j in [i:i + step] do
      if j + 2 < s.size then
        let h := hash j
        prev := prev.set! (j % 32768) head[h]!
        head := head.set! h (j + 1)
    i := i + step
  o := o.put 0 7  -- end of block
  return if o.n > 0 then o.b.push o.acc.toUInt8 else o.b

def adler32 (s : ByteArray) (v : UInt32) : UInt32 :=
  let (a, b) := s.foldl (fun (a, b) x => let a := (a + x.toUInt32) % 65521; (a, (b + a) % 65521)) (v &&& 0xFFFF, v >>> 16)
  b <<< 16 ||| a

end LeanPython.VM.Zlib
