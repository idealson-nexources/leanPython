/- Cryptographic hashes over `ByteArray`: MD5, SHA-1, SHA-2, SHA-3/SHAKE and legacy Keccak.
Round constants are derived from their mathematical definitions. -/
set_option autoImplicit false

namespace LeanPython.VM.Hash

/-- Largest `r` with `r ^ k ≤ n`. -/
def iroot (k n : Nat) : Nat := Id.run do
  let mut r := 0
  for i in (List.range (n.log2 / k + 1)).reverse do
    if (r + 2 ^ i) ^ k ≤ n then r := r + 2 ^ i
  return r

def primes (n : Nat) : List Nat :=
  ((List.range 420).filter fun p => p ≥ 2 && (List.range p).all fun d => d < 2 || d * d > p || p % d != 0).take n

def k256 : Array UInt32 := ((primes 64).map fun p => (iroot 3 (p <<< 96)).toUInt32).toArray
def h256 : Array UInt32 := ((primes 8).map fun p => (iroot 2 (p <<< 64)).toUInt32).toArray
def k512 : Array UInt64 := ((primes 80).map fun p => (iroot 3 (p <<< 192)).toUInt64).toArray
def h512 : Array UInt64 := ((primes 8).map fun p => (iroot 2 (p <<< 128)).toUInt64).toArray
def h384 : Array UInt64 := (((primes 16).drop 8).map fun p => (iroot 2 (p <<< 128)).toUInt64).toArray
/-- SHA-224 starts from the second halves of SHA-384's initial words. -/
def h224 : Array UInt32 := h384.map (·.toUInt32)
def kMd5 : Array UInt32 := (Array.range 64).map fun i => (((i + 1).toFloat.sin.abs) * 4294967296.0).floor.toUInt64.toUInt32

/-- Merkle–Damgård padding: 0x80, zeros, message length in bits. -/
def pad (m : ByteArray) (block lenBytes : Nat) (big : Bool) : ByteArray := Id.run do
  let mut b := m.push 0x80
  while b.size % block != block - lenBytes do b := b.push 0
  let bits := m.size * 8
  for i in [0:lenBytes] do
    let k := if big then lenBytes - 1 - i else i
    b := b.push (bits >>> (8 * k)).toUInt8
  return b

@[inline] def be32 (b : ByteArray) (i : Nat) : UInt32 :=
  ((b.get! i).toUInt32 <<< 24) ||| ((b.get! (i+1)).toUInt32 <<< 16) ||| ((b.get! (i+2)).toUInt32 <<< 8) ||| (b.get! (i+3)).toUInt32
@[inline] def rr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
@[inline] def rl (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))
@[inline] def rr6 (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))
@[inline] def rl6 (x n : UInt64) : UInt64 := if n == 0 then x else (x <<< n) ||| (x >>> (64 - n))

def out32 (h : Array UInt32) (big : Bool) (n : Nat) : ByteArray :=
  (h.foldl (fun (b : ByteArray) x => (if big then [24, 16, 8, 0] else [0, 8, 16, 24] : List UInt32).foldl (fun b (s : UInt32) => b.push (x >>> s).toUInt8) b) ByteArray.empty).extract 0 n
def out64 (h : Array UInt64) (n : Nat) : ByteArray :=
  (h.foldl (fun (b : ByteArray) x => ([56, 48, 40, 32, 24, 16, 8, 0] : List UInt64).foldl (fun b (s : UInt64) => b.push (x >>> s).toUInt8) b) ByteArray.empty).extract 0 n

def sha2_32 (iv : Array UInt32) (n : Nat) (m : ByteArray) : ByteArray := Id.run do
  let p := pad m 64 8 true
  let ks := k256
  let mut hs := iv
  for blk in [0:p.size / 64] do
    let mut w : Array UInt32 := Array.mkEmpty 64
    for i in [0:16] do w := w.push (be32 p (blk * 64 + i * 4))
    for i in [16:64] do
      let x := w[i-15]!
      let y := w[i-2]!
      w := w.push (w[i-16]! + (rr x 7 ^^^ rr x 18 ^^^ (x >>> 3)) + w[i-7]! + (rr y 17 ^^^ rr y 19 ^^^ (y >>> 10)))
    let mut a := hs[0]!; let mut b := hs[1]!; let mut c := hs[2]!; let mut d := hs[3]!
    let mut e := hs[4]!; let mut f := hs[5]!; let mut g := hs[6]!; let mut h := hs[7]!
    for i in [0:64] do
      let t1 := h + (rr e 6 ^^^ rr e 11 ^^^ rr e 25) + ((e &&& f) ^^^ ((~~~e) &&& g)) + ks[i]! + w[i]!
      let t2 := (rr a 2 ^^^ rr a 13 ^^^ rr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
      h := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
    hs := #[hs[0]! + a, hs[1]! + b, hs[2]! + c, hs[3]! + d, hs[4]! + e, hs[5]! + f, hs[6]! + g, hs[7]! + h]
  return out32 hs true n

def sha2_64 (iv : Array UInt64) (n : Nat) (m : ByteArray) : ByteArray := Id.run do
  let p := pad m 128 16 true
  let ks := k512
  let mut hs := iv
  for blk in [0:p.size / 128] do
    let mut w : Array UInt64 := Array.mkEmpty 80
    for i in [0:16] do
      let o := blk * 128 + i * 8
      w := w.push (((be32 p o).toUInt64 <<< 32) ||| (be32 p (o + 4)).toUInt64)
    for i in [16:80] do
      let x := w[i-15]!
      let y := w[i-2]!
      w := w.push (w[i-16]! + (rr6 x 1 ^^^ rr6 x 8 ^^^ (x >>> 7)) + w[i-7]! + (rr6 y 19 ^^^ rr6 y 61 ^^^ (y >>> 6)))
    let mut a := hs[0]!; let mut b := hs[1]!; let mut c := hs[2]!; let mut d := hs[3]!
    let mut e := hs[4]!; let mut f := hs[5]!; let mut g := hs[6]!; let mut h := hs[7]!
    for i in [0:80] do
      let t1 := h + (rr6 e 14 ^^^ rr6 e 18 ^^^ rr6 e 41) + ((e &&& f) ^^^ ((~~~e) &&& g)) + ks[i]! + w[i]!
      let t2 := (rr6 a 28 ^^^ rr6 a 34 ^^^ rr6 a 39) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
      h := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
    hs := #[hs[0]! + a, hs[1]! + b, hs[2]! + c, hs[3]! + d, hs[4]! + e, hs[5]! + f, hs[6]! + g, hs[7]! + h]
  return out64 hs n

def sha1 (m : ByteArray) : ByteArray := Id.run do
  let p := pad m 64 8 true
  let mut hs : Array UInt32 := #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]
  for blk in [0:p.size / 64] do
    let mut w : Array UInt32 := Array.mkEmpty 80
    for i in [0:16] do w := w.push (be32 p (blk * 64 + i * 4))
    for i in [16:80] do w := w.push (rl (w[i-3]! ^^^ w[i-8]! ^^^ w[i-14]! ^^^ w[i-16]!) 1)
    let mut a := hs[0]!; let mut b := hs[1]!; let mut c := hs[2]!; let mut d := hs[3]!; let mut e := hs[4]!
    for i in [0:80] do
      let (f, k) : UInt32 × UInt32 :=
        if i < 20 then ((b &&& c) ||| ((~~~b) &&& d), 0x5A827999)
        else if i < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
        else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC)
        else (b ^^^ c ^^^ d, 0xCA62C1D6)
      let t := rl a 5 + f + e + k + w[i]!
      e := d; d := c; c := rl b 30; b := a; a := t
    hs := #[hs[0]! + a, hs[1]! + b, hs[2]! + c, hs[3]! + d, hs[4]! + e]
  return out32 hs true 20

def md5 (m : ByteArray) : ByteArray := Id.run do
  let p := pad m 64 8 false
  let ks := kMd5
  let s : Array UInt32 := #[7, 12, 17, 22, 5, 9, 14, 20, 4, 11, 16, 23, 6, 10, 15, 21]
  let mut hs : Array UInt32 := #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476]
  for blk in [0:p.size / 64] do
    let w := (Array.range 16).map fun i =>
      let o := blk * 64 + i * 4
      (p.get! o).toUInt32 ||| ((p.get! (o+1)).toUInt32 <<< 8) ||| ((p.get! (o+2)).toUInt32 <<< 16) ||| ((p.get! (o+3)).toUInt32 <<< 24)
    let mut a := hs[0]!; let mut b := hs[1]!; let mut c := hs[2]!; let mut d := hs[3]!
    for i in [0:64] do
      let (f, g) : UInt32 × Nat :=
        if i < 16 then ((b &&& c) ||| ((~~~b) &&& d), i)
        else if i < 32 then ((d &&& b) ||| ((~~~d) &&& c), (5 * i + 1) % 16)
        else if i < 48 then (b ^^^ c ^^^ d, (3 * i + 5) % 16)
        else (c ^^^ (b ||| (~~~d)), (7 * i) % 16)
      let t := a + f + ks[i]! + w[g]!
      a := d; d := c; c := b
      b := b + rl t s[(i / 16) * 4 + i % 4]!
    hs := #[hs[0]! + a, hs[1]! + b, hs[2]! + c, hs[3]! + d]
  return out32 hs false 16

/-- Keccak-f[1600] round constants, from the degree-8 LFSR. -/
def keccakRC : Array UInt64 := Id.run do
  let mut r := 1
  let mut out := #[]
  for _ in [0:24] do
    let mut c : UInt64 := 0
    for j in [0:7] do
      if r % 2 == 1 then c := c ^^^ ((1 : UInt64) <<< (2 ^ j - 1 : Nat).toUInt64)
      r := r * 2
      if r ≥ 256 then r := (r ^^^ 0x71) % 256
    out := out.push c
  return out

/-- For each lane in ρ/π order: destination index and rotation. -/
def keccakPath : Array (Nat × UInt64) := Id.run do
  let mut x := 1
  let mut y := 0
  let mut out := #[]
  for t in [0:24] do
    let (nx, ny) := (y, (2 * x + 3 * y) % 5)
    out := out.push (nx + 5 * ny, ((t + 1) * (t + 2) / 2 % 64).toUInt64)
    x := nx; y := ny
  return out

def keccakF (rc : Array UInt64) (path : Array (Nat × UInt64)) (a : Array UInt64) : Array UInt64 := Id.run do
  let mut a := a
  for r in [0:24] do
    let mut c : Array UInt64 := Array.mkEmpty 5
    for x in [0:5] do c := c.push (a[x]! ^^^ a[x+5]! ^^^ a[x+10]! ^^^ a[x+15]! ^^^ a[x+20]!)
    for x in [0:5] do
      let d := c[(x+4)%5]! ^^^ rl6 c[(x+1)%5]! 1
      for y in [0:5] do a := a.set! (x + 5*y) (a[x + 5*y]! ^^^ d)
    let mut cur := a[1]!
    for (dst, rot) in path do
      let t := a[dst]!
      a := a.set! dst (rl6 cur rot)
      cur := t
    for y in [0:5] do
      let r0 := a[5*y]!; let r1 := a[5*y+1]!; let r2 := a[5*y+2]!; let r3 := a[5*y+3]!; let r4 := a[5*y+4]!
      a := a.set! (5*y) (r0 ^^^ ((~~~r1) &&& r2))
      a := a.set! (5*y+1) (r1 ^^^ ((~~~r2) &&& r3))
      a := a.set! (5*y+2) (r2 ^^^ ((~~~r3) &&& r4))
      a := a.set! (5*y+3) (r3 ^^^ ((~~~r4) &&& r0))
      a := a.set! (5*y+4) (r4 ^^^ ((~~~r0) &&& r1))
    a := a.set! 0 (a[0]! ^^^ rc[r]!)
  return a

/-- Sponge with the given rate, domain-separation byte and output length. -/
def keccak (rate : Nat) (dom : UInt8) (n : Nat) (m : ByteArray) : ByteArray := Id.run do
  let rc := keccakRC
  let path := keccakPath
  let mut p := m.push dom
  while p.size % rate != 0 do p := p.push 0
  p := p.set! (p.size - 1) (p.get! (p.size - 1) ||| 0x80)
  let mut a : Array UInt64 := Array.replicate 25 0
  for blk in [0:p.size / rate] do
    for i in [0:rate / 8] do
      let mut x : UInt64 := 0
      for k in [0:8] do x := x ||| ((p.get! (blk * rate + i * 8 + k)).toUInt64 <<< (8 * k).toUInt64)
      a := a.set! i (a[i]! ^^^ x)
    a := keccakF rc path a
  let mut out := ByteArray.empty
  while out.size < n do
    if out.size > 0 then a := keccakF rc path a
    for i in [0:rate / 8] do
      for k in [0:8] do out := out.push (a[i]! >>> (8 * k).toUInt64).toUInt8
  return out.extract 0 n

def blakeSigma : Array (Array Nat) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], #[14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3], #[11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4],
  #[7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8], #[9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13], #[2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9],
  #[12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11], #[13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10], #[6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5],
  #[10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0]]

def word (m : ByteArray) (i bytes : Nat) : UInt64 := Id.run do
  let mut r : UInt64 := 0
  for j in [0:bytes] do r := r ||| ((m.data[i + j]?.getD 0).toUInt64 <<< (8 * j).toUInt64)
  return r

/-- BLAKE2 of `m` (already prefixed with the padded key): `wide` picks BLAKE2b, `param` is the parameter block. -/
def blake2 (wide : Bool) (param m : ByteArray) (lastNode : Bool) : ByteArray := Id.run do
  let w := if wide then 8 else 4
  let bs := 16 * w
  let mask : UInt64 := if wide then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF
  let rot (x n : UInt64) : UInt64 := (x >>> n ||| x <<< ((8 * w).toUInt64 - n)) &&& mask
  let iv := if wide then h512 else h256.map (·.toUInt64)
  let (r1, r2, r3, r4) : UInt64 × UInt64 × UInt64 × UInt64 := if wide then (32, 24, 16, 63) else (16, 12, 8, 7)
  let mut h := (Array.range 8).map fun i => iv[i]! ^^^ word param (i * w) w
  let n := if m.size == 0 then 1 else (m.size + bs - 1) / bs
  for b in [0:n] do
    let last := b + 1 == n
    let t := if last then m.size else (b + 1) * bs
    let x := (Array.range 16).map fun i => word m (b * bs + i * w) w
    let mut v := h ++ iv
    v := v.modify 12 (· ^^^ (t.toUInt64 &&& mask))
    v := v.modify 13 (· ^^^ (if wide then (0 : UInt64) else t.toUInt64 >>> 32))
    if last then
      v := v.modify 14 (· ^^^ mask)
      if lastNode then v := v.modify 15 (· ^^^ mask)
    for r in [0:if wide then 12 else 10] do
      let s := blakeSigma[r % 10]!
      for (i, a, b, c, d) in [(0,0,4,8,12),(1,1,5,9,13),(2,2,6,10,14),(3,3,7,11,15),(4,0,5,10,15),(5,1,6,11,12),(6,2,7,8,13),(7,3,4,9,14)] do
        let mut va := (v[a]! + v[b]! + x[s[2 * i]!]!) &&& mask
        let mut vd := rot (v[d]! ^^^ va) r1
        let mut vc := (v[c]! + vd) &&& mask
        let mut vb := rot (v[b]! ^^^ vc) r2
        va := (va + vb + x[s[2 * i + 1]!]!) &&& mask
        vd := rot (vd ^^^ va) r3
        vc := (vc + vd) &&& mask
        vb := rot (vb ^^^ vc) r4
        v := (((v.set! a va).set! b vb).set! c vc).set! d vd
    h := (Array.range 8).map fun i => h[i]! ^^^ v[i]! ^^^ v[i + 8]!
  let mut out := ByteArray.empty
  for x in h do for j in [0:w] do out := out.push (x >>> (8 * j).toUInt64).toUInt8
  return out.extract 0 (param.data[0]!).toNat

/-- Salsa20/8 core on 16 words. -/
def salsa8 (b : Array UInt32) : Array UInt32 := Id.run do
  let mut x := b
  let rot (v n : UInt32) : UInt32 := v <<< n ||| v >>> (32 - n)
  for _ in [0:4] do
    for (a, b, c, d) in [(0,4,8,12),(5,9,13,1),(10,14,2,6),(15,3,7,11),(0,1,2,3),(5,6,7,4),(10,11,8,9),(15,12,13,14)] do
      x := x.set! b (x[b]! ^^^ rot (x[a]! + x[d]!) 7)
      x := x.set! c (x[c]! ^^^ rot (x[b]! + x[a]!) 9)
      x := x.set! d (x[d]! ^^^ rot (x[c]! + x[b]!) 13)
      x := x.set! a (x[a]! ^^^ rot (x[d]! + x[c]!) 18)
  return x.zipWith (· + ·) b

def blockMix (r : Nat) (b : Array UInt32) : Array UInt32 := Id.run do
  let mut x := b.extract (b.size - 16) b.size
  let mut even := Array.mkEmpty b.size
  let mut odd := Array.mkEmpty (b.size / 2)
  for i in [0:2 * r] do
    x := salsa8 (x.zipWith (· ^^^ ·) (b.extract (16 * i) (16 * i + 16)))
    if i % 2 == 0 then even := even ++ x else odd := odd ++ x
  return even ++ odd

/-- The memory-hard step of scrypt on one 128·r byte block. -/
def roMix (block : ByteArray) (n r : Nat) : ByteArray := Id.run do
  let mut x := (Array.range (32 * r)).map fun i => (word block (4 * i) 4).toUInt32
  let mut v := Array.mkEmpty n
  for _ in [0:n] do
    v := v.push x
    x := blockMix r x
  for _ in [0:n] do
    let j := x[(2 * r - 1) * 16]!.toNat % n
    x := blockMix r (x.zipWith (· ^^^ ·) v[j]!)
  return out32 x false (128 * r)

/-- Digest by algorithm name; `n` is the output size of the SHAKE functions. -/
def digest (alg : String) (n : Nat) (m : ByteArray) : Option ByteArray :=
  match alg with
  | "md5" => some (md5 m)
  | "sha1" => some (sha1 m)
  | "sha224" => some (sha2_32 h224 28 m)
  | "sha256" => some (sha2_32 h256 32 m)
  | "sha384" => some (sha2_64 h384 48 m)
  | "sha512" => some (sha2_64 h512 64 m)
  | "sha3_224" => some (keccak 144 6 28 m)
  | "sha3_256" => some (keccak 136 6 32 m)
  | "sha3_384" => some (keccak 104 6 48 m)
  | "sha3_512" => some (keccak 72 6 64 m)
  | "keccak_256" => some (keccak 136 1 32 m)
  | "keccak_512" => some (keccak 72 1 64 m)
  | "shake_128" => some (keccak 168 0x1F n m)
  | "shake_256" => some (keccak 136 0x1F n m)
  | _ => none

end LeanPython.VM.Hash
