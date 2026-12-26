/- Cryptographic hashes: MD5, SHA-1, SHA-2, SHA-3/SHAKE, legacy Keccak and BLAKE2, fed piece by piece.
Round constants are checked against their mathematical definitions. The rounds pass their words as arguments,
which the compiler keeps in registers. -/
set_option autoImplicit false

namespace LeanPython.VM.Hash

/-- Largest `r` with `r ^ k ≤ n`, by Newton's method from above. -/
def iroot (k n : Nat) : Nat := go n (2 ^ (n.log2 / k + 1))
where
  go : Nat → Nat → Nat
    | 0, r => r
    | fuel + 1, r =>
      let s := ((k - 1) * r + n / r ^ (k - 1)) / k
      if s < r then go fuel s else r

/-- The first 80 prime numbers. All are below 420, so that a number that none of these eight divides is one. -/
def primes80 (_ : Unit) : List Nat := (List.range 420).filter fun p => p ≥ 2 && [2, 3, 5, 7, 11, 13, 17, 19].all fun d => d * d > p || p % d != 0
def primes (n : Nat) : List Nat := (primes80 ()).take n
#guard (primes80 ()).length ≥ 80 && (primes80 ()).all fun p => (List.range p).all fun d => d < 2 || p % d != 0

-- Written out, since the interpreter would find the roots again at each start; the compiler checks that they are what they are said to be.
def k256 : Array UInt32 := #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
#guard k256 == ((primes 64).map fun p => (iroot 3 (p <<< 96)).toUInt32).toArray
def h256 : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
#guard h256 == ((primes 8).map fun p => (iroot 2 (p <<< 64)).toUInt32).toArray
def k512 : Array UInt64 := #[0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b,
  0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2, 0x72be5d74f27b896f, 0x80deb1fe3b1696b1,
  0x9bdc06a725c71235, 0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65, 0x2de92c6f592b0275,
  0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5, 0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed,
  0x53380d139d95b3df, 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b, 0xa2bfe8a14cf10364, 0xa81a664bbc423001,
  0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8, 0x19a4c116b8d2d0c8,
  0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec, 0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915,
  0xc67178f2e372532b, 0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6,
  0x113f9804bef90dae, 0x1b710b35131c471b, 0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c, 0x4cc5d4becb3e42b6,
  0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]
#guard k512 == ((primes 80).map fun p => (iroot 3 (p <<< 192)).toUInt64).toArray
def h512 : Array UInt64 := #[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]
#guard h512 == ((primes 8).map fun p => (iroot 2 (p <<< 128)).toUInt64).toArray
def h384 : Array UInt64 := #[0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939, 0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4]
#guard h384 == (((primes 16).drop 8).map fun p => (iroot 2 (p <<< 128)).toUInt64).toArray
/-- SHA-224 starts from the second halves of SHA-384's initial words. -/
def h224 : Array UInt32 := h384.map (·.toUInt32)
def kMd5 : Array UInt32 := (Array.range 64).map fun i => (((i + 1).toFloat.sin.abs) * 4294967296.0).floor.toUInt64.toUInt32

def bytes32 (xs : Array UInt32) : ByteArray := xs.foldl (fun b x => (([0, 8, 16, 24] : List UInt32).foldl (fun b s => b.push (x >>> s).toUInt8) b)) ByteArray.empty
def bytes64 (xs : Array UInt64) : ByteArray := xs.foldl (fun b x => (([0, 8, 16, 24, 32, 40, 48, 56] : List UInt64).foldl (fun b s => b.push (x >>> s).toUInt8) b)) ByteArray.empty

/-- Little-endian words of a byte array, at a byte offset that the caller keeps within bounds. -/
@[extern c inline "(lean_sarray_cptr(#1)[#2])"]
opaque ld8 (b : @& ByteArray) (i : USize) : UInt8
@[extern c inline "({ uint32_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + #2, 4); v_; })"]
opaque ld32 (b : @& ByteArray) (i : USize) : UInt32
@[extern c inline "({ uint64_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + #2, 8); v_; })"]
opaque ld64 (b : @& ByteArray) (i : USize) : UInt64
@[extern c inline "__builtin_bswap32(#1)"] opaque swap32 (x : UInt32) : UInt32
@[extern c inline "__builtin_bswap64(#1)"] opaque swap64 (x : UInt64) : UInt64

@[inline] def rr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
@[inline] def rl (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))
@[inline] def rr6 (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))
@[inline] def rl6 (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

/-- Chaining values of 32 bits (some unused by MD5 and SHA-1) and of 64 bits. -/
structure S32 where
  (a b c d e f g h : UInt32)
  deriving Inhabited
structure S64 where
  (a b c d e f g h : UInt64)
  deriving Inhabited
/-- State of Keccak. -/
structure S25 where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : UInt64)
  deriving Inhabited

def S32.of (x : Array UInt32) : S32 := ⟨x[0]!, x[1]!, x[2]!, x[3]!, x[4]?.getD 0, x[5]?.getD 0, x[6]?.getD 0, x[7]?.getD 0⟩
def S64.of (x : Array UInt64) : S64 := ⟨x[0]!, x[1]!, x[2]!, x[3]!, x[4]!, x[5]!, x[6]!, x[7]!⟩
def S32.toArray (s : S32) : Array UInt32 := #[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]
def S64.toArray (s : S64) : Array UInt64 := #[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

def k256b : ByteArray := bytes32 k256
def k512b : ByteArray := bytes64 k512
def kMd5b : ByteArray := bytes32 kMd5

/-- Rounds `t`… of SHA-256: working variables, then the next sixteen words of the schedule. -/
partial def sha256Rounds (t : USize) (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : S32 :=
  if t == 64 then ⟨a, b, c, d, e, f, g, h⟩
  else
    let t1 := h + (rr e 6 ^^^ rr e 11 ^^^ rr e 25) + ((e &&& f) ^^^ ((~~~e) &&& g)) + ld32 k256b (t * 4) + w0
    let t2 := (rr a 2 ^^^ rr a 13 ^^^ rr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    let w := w0 + (rr w1 7 ^^^ rr w1 18 ^^^ (w1 >>> 3)) + w9 + (rr w14 17 ^^^ rr w14 19 ^^^ (w14 >>> 10))
    sha256Rounds (t + 1) (t1 + t2) a b c (d + t1) e f g w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w

partial def sha256Blocks (p : ByteArray) (i n : USize) (s : S32) : S32 :=
  if n == 0 then s
  else
    let r := sha256Rounds 0 s.a s.b s.c s.d s.e s.f s.g s.h
      (swap32 (ld32 p (i + 0))) (swap32 (ld32 p (i + 4))) (swap32 (ld32 p (i + 8))) (swap32 (ld32 p (i + 12))) (swap32 (ld32 p (i + 16))) (swap32 (ld32 p (i + 20))) (swap32 (ld32 p (i + 24))) (swap32 (ld32 p (i + 28))) (swap32 (ld32 p (i + 32))) (swap32 (ld32 p (i + 36))) (swap32 (ld32 p (i + 40))) (swap32 (ld32 p (i + 44))) (swap32 (ld32 p (i + 48))) (swap32 (ld32 p (i + 52))) (swap32 (ld32 p (i + 56))) (swap32 (ld32 p (i + 60)))
    sha256Blocks p (i + 64) (n - 1) ⟨s.a + r.a, s.b + r.b, s.c + r.c, s.d + r.d, s.e + r.e, s.f + r.f, s.g + r.g, s.h + r.h⟩

/-- Rounds `t`… of SHA-512: working variables, then the next sixteen words of the schedule. -/
partial def sha512Rounds (t : USize) (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : S64 :=
  if t == 80 then ⟨a, b, c, d, e, f, g, h⟩
  else
    let t1 := h + (rr6 e 14 ^^^ rr6 e 18 ^^^ rr6 e 41) + ((e &&& f) ^^^ ((~~~e) &&& g)) + ld64 k512b (t * 8) + w0
    let t2 := (rr6 a 28 ^^^ rr6 a 34 ^^^ rr6 a 39) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    let w := w0 + (rr6 w1 1 ^^^ rr6 w1 8 ^^^ (w1 >>> 7)) + w9 + (rr6 w14 19 ^^^ rr6 w14 61 ^^^ (w14 >>> 6))
    sha512Rounds (t + 1) (t1 + t2) a b c (d + t1) e f g w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w

partial def sha512Blocks (p : ByteArray) (i n : USize) (s : S64) : S64 :=
  if n == 0 then s
  else
    let r := sha512Rounds 0 s.a s.b s.c s.d s.e s.f s.g s.h
      (swap64 (ld64 p (i + 0))) (swap64 (ld64 p (i + 8))) (swap64 (ld64 p (i + 16))) (swap64 (ld64 p (i + 24))) (swap64 (ld64 p (i + 32))) (swap64 (ld64 p (i + 40))) (swap64 (ld64 p (i + 48))) (swap64 (ld64 p (i + 56))) (swap64 (ld64 p (i + 64))) (swap64 (ld64 p (i + 72))) (swap64 (ld64 p (i + 80))) (swap64 (ld64 p (i + 88))) (swap64 (ld64 p (i + 96))) (swap64 (ld64 p (i + 104))) (swap64 (ld64 p (i + 112))) (swap64 (ld64 p (i + 120)))
    sha512Blocks p (i + 128) (n - 1) ⟨s.a + r.a, s.b + r.b, s.c + r.c, s.d + r.d, s.e + r.e, s.f + r.f, s.g + r.g, s.h + r.h⟩

partial def sha1Rounds (t : USize) (a b c d e w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : S32 :=
  if t == 80 then ⟨a, b, c, d, e, 0, 0, 0⟩
  else
    let f := if t < 20 then ((b &&& c) ||| ((~~~b) &&& d)) + 0x5A827999
      else if t < 40 then (b ^^^ c ^^^ d) + 0x6ED9EBA1
      else if t < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d)) + 0x8F1BBCDC
      else (b ^^^ c ^^^ d) + 0xCA62C1D6
    sha1Rounds (t + 1) (rl a 5 + f + e + w0) a (rl b 30) c d w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 (rl (w13 ^^^ w8 ^^^ w2 ^^^ w0) 1)

partial def sha1Blocks (p : ByteArray) (i n : USize) (s : S32) : S32 :=
  if n == 0 then s
  else
    let r := sha1Rounds 0 s.a s.b s.c s.d s.e
      (swap32 (ld32 p (i + 0))) (swap32 (ld32 p (i + 4))) (swap32 (ld32 p (i + 8))) (swap32 (ld32 p (i + 12))) (swap32 (ld32 p (i + 16))) (swap32 (ld32 p (i + 20))) (swap32 (ld32 p (i + 24))) (swap32 (ld32 p (i + 28))) (swap32 (ld32 p (i + 32))) (swap32 (ld32 p (i + 36))) (swap32 (ld32 p (i + 40))) (swap32 (ld32 p (i + 44))) (swap32 (ld32 p (i + 48))) (swap32 (ld32 p (i + 52))) (swap32 (ld32 p (i + 56))) (swap32 (ld32 p (i + 60)))
    sha1Blocks p (i + 64) (n - 1) ⟨s.a + r.a, s.b + r.b, s.c + r.c, s.d + r.d, s.e + r.e, 0, 0, 0⟩

partial def md5Rounds (p : ByteArray) (i t : USize) (a b c d : UInt32) : S32 :=
  if t == 64 then ⟨a, b, c, d, 0, 0, 0, 0⟩
  else
    let k := ld32 kMd5b (t * 4) + a
    let r := t &&& 3
    if t < 16 then
      let x := k + ((b &&& c) ||| ((~~~b) &&& d)) + ld32 p (i + 4 * t)
      md5Rounds p i (t + 1) d (b + rl x (if r == 0 then 7 else if r == 1 then 12 else if r == 2 then 17 else 22)) b c
    else if t < 32 then
      let x := k + ((d &&& b) ||| ((~~~d) &&& c)) + ld32 p (i + 4 * ((5 * t + 1) &&& 15))
      md5Rounds p i (t + 1) d (b + rl x (if r == 0 then 5 else if r == 1 then 9 else if r == 2 then 14 else 20)) b c
    else if t < 48 then
      let x := k + (b ^^^ c ^^^ d) + ld32 p (i + 4 * ((3 * t + 5) &&& 15))
      md5Rounds p i (t + 1) d (b + rl x (if r == 0 then 4 else if r == 1 then 11 else if r == 2 then 16 else 23)) b c
    else
      let x := k + (c ^^^ (b ||| (~~~d))) + ld32 p (i + 4 * ((7 * t) &&& 15))
      md5Rounds p i (t + 1) d (b + rl x (if r == 0 then 6 else if r == 1 then 10 else if r == 2 then 15 else 21)) b c

partial def md5Blocks (p : ByteArray) (i n : USize) (s : S32) : S32 :=
  if n == 0 then s
  else
    let r := md5Rounds p i 0 s.a s.b s.c s.d
    md5Blocks p (i + 64) (n - 1) ⟨s.a + r.a, s.b + r.b, s.c + r.c, s.d + r.d, 0, 0, 0, 0⟩

/-- The word and the rotation of each of the 80 steps of RIPEMD-160, for its two lines. -/
def ripeR : ByteArray := ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8, 3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12, 1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2, 4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]⟩
def ripeR' : ByteArray := ⟨#[5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12, 6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2, 15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13, 8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14, 12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]⟩
def ripeS : ByteArray := ⟨#[11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8, 7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12, 11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5, 11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12, 9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]⟩
def ripeS' : ByteArray := ⟨#[8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6, 9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11, 9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5, 15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8, 8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]⟩
/-- The five functions of RIPEMD-160; the second line takes them backwards. -/
@[inline] def ripeF (k : USize) (x y z : UInt32) : UInt32 :=
  if k == 0 then x ^^^ y ^^^ z else if k == 1 then (x &&& y) ||| ((~~~x) &&& z) else if k == 2 then (x ||| (~~~y)) ^^^ z
  else if k == 3 then (x &&& z) ||| (y &&& (~~~z)) else x ^^^ (y ||| (~~~z))
partial def ripeLine (p : ByteArray) (i t : USize) (second : Bool) (a b c d e : UInt32) : S32 :=
  if t == 80 then ⟨a, b, c, d, e, 0, 0, 0⟩
  else
    let k := t / 16
    let add : UInt32 := if second then (if k == 0 then 0x50A28BE6 else if k == 1 then 0x5C4DD124 else if k == 2 then 0x6D703EF3 else if k == 3 then 0x7A6D76E9 else 0)
      else (if k == 0 then 0 else if k == 1 then 0x5A827999 else if k == 2 then 0x6ED9EBA1 else if k == 3 then 0x8F1BBCDC else 0xA953FD4E)
    let w := ld32 p (i + 4 * (ld8 (if second then ripeR' else ripeR) t).toUSize)
    let x := rl (a + ripeF (if second then 4 - k else k) b c d + w + add) (ld8 (if second then ripeS' else ripeS) t).toUInt32 + e
    ripeLine p i (t + 1) second e x b (rl c 10) d
partial def ripeBlocks (p : ByteArray) (i n : USize) (s : S32) : S32 :=
  if n == 0 then s
  else
    let r := ripeLine p i 0 false s.a s.b s.c s.d s.e
    let q := ripeLine p i 0 true s.a s.b s.c s.d s.e
    ripeBlocks p (i + 64) (n - 1) ⟨s.b + r.c + q.d, s.c + r.d + q.e, s.d + r.e + q.a, s.e + r.a + q.b, s.a + r.b + q.c, 0, 0, 0⟩

/-- Rounds `t`… of SM3: working variables, then the next sixteen words of the schedule. -/
partial def sm3Rounds (t : UInt32) (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : S32 :=
  if t == 64 then ⟨a, b, c, d, e, f, g, h⟩
  else
    let k : UInt32 := if t < 16 then 0x79CC4519 else 0x7A879D8A
    let m := t &&& 31
    let k := if m == 0 then k else rl k m
    let a12 := rl a 12
    let ss1 := rl (a12 + e + k) 7
    let ss2 := ss1 ^^^ a12
    let t1 := (if t < 16 then a ^^^ b ^^^ c else (a &&& b) ||| (a &&& c) ||| (b &&& c)) + d + ss2 + (w0 ^^^ w4)
    let t2 := (if t < 16 then e ^^^ f ^^^ g else (e &&& f) ||| ((~~~e) &&& g)) + h + ss1 + w0
    let x := w0 ^^^ w7 ^^^ rl w13 15
    let w := x ^^^ rl x 15 ^^^ rl x 23 ^^^ rl w3 7 ^^^ w10
    sm3Rounds (t + 1) t1 a (rl b 9) c (t2 ^^^ rl t2 9 ^^^ rl t2 17) e (rl f 19) g w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w
partial def sm3Blocks (p : ByteArray) (i n : USize) (s : S32) : S32 :=
  if n == 0 then s
  else
    let r := sm3Rounds 0 s.a s.b s.c s.d s.e s.f s.g s.h
      (swap32 (ld32 p (i + 0))) (swap32 (ld32 p (i + 4))) (swap32 (ld32 p (i + 8))) (swap32 (ld32 p (i + 12))) (swap32 (ld32 p (i + 16))) (swap32 (ld32 p (i + 20))) (swap32 (ld32 p (i + 24))) (swap32 (ld32 p (i + 28))) (swap32 (ld32 p (i + 32))) (swap32 (ld32 p (i + 36))) (swap32 (ld32 p (i + 40))) (swap32 (ld32 p (i + 44))) (swap32 (ld32 p (i + 48))) (swap32 (ld32 p (i + 52))) (swap32 (ld32 p (i + 56))) (swap32 (ld32 p (i + 60)))
    sm3Blocks p (i + 64) (n - 1) ⟨s.a ^^^ r.a, s.b ^^^ r.b, s.c ^^^ r.c, s.d ^^^ r.d, s.e ^^^ r.e, s.f ^^^ r.f, s.g ^^^ r.g, s.h ^^^ r.h⟩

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

def keccakRCb : ByteArray := bytes64 keccakRC

/-- Keccak-f[1600]. -/
partial def keccakF (r : USize) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : UInt64) : S25 :=
  if r == 24 then ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩
  else
    let c0 := a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20
    let c1 := a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21
    let c2 := a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22
    let c3 := a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23
    let c4 := a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24
    let d0 := c4 ^^^ rl6 c1 1
    let d1 := c0 ^^^ rl6 c2 1
    let d2 := c1 ^^^ rl6 c3 1
    let d3 := c2 ^^^ rl6 c4 1
    let d4 := c3 ^^^ rl6 c0 1
    let b0 := (a0 ^^^ d0)
    let b1 := rl6 (a6 ^^^ d1) 44
    let b2 := rl6 (a12 ^^^ d2) 43
    let b3 := rl6 (a18 ^^^ d3) 21
    let b4 := rl6 (a24 ^^^ d4) 14
    let b5 := rl6 (a3 ^^^ d3) 28
    let b6 := rl6 (a9 ^^^ d4) 20
    let b7 := rl6 (a10 ^^^ d0) 3
    let b8 := rl6 (a16 ^^^ d1) 45
    let b9 := rl6 (a22 ^^^ d2) 61
    let b10 := rl6 (a1 ^^^ d1) 1
    let b11 := rl6 (a7 ^^^ d2) 6
    let b12 := rl6 (a13 ^^^ d3) 25
    let b13 := rl6 (a19 ^^^ d4) 8
    let b14 := rl6 (a20 ^^^ d0) 18
    let b15 := rl6 (a4 ^^^ d4) 27
    let b16 := rl6 (a5 ^^^ d0) 36
    let b17 := rl6 (a11 ^^^ d1) 10
    let b18 := rl6 (a17 ^^^ d2) 15
    let b19 := rl6 (a23 ^^^ d3) 56
    let b20 := rl6 (a2 ^^^ d2) 62
    let b21 := rl6 (a8 ^^^ d3) 55
    let b22 := rl6 (a14 ^^^ d4) 39
    let b23 := rl6 (a15 ^^^ d0) 41
    let b24 := rl6 (a21 ^^^ d1) 2
    keccakF (r + 1) (b0 ^^^ ((~~~b1) &&& b2) ^^^ ld64 keccakRCb (r * 8)) (b1 ^^^ ((~~~b2) &&& b3)) (b2 ^^^ ((~~~b3) &&& b4)) (b3 ^^^ ((~~~b4) &&& b0)) (b4 ^^^ ((~~~b0) &&& b1))
      (b5 ^^^ ((~~~b6) &&& b7)) (b6 ^^^ ((~~~b7) &&& b8)) (b7 ^^^ ((~~~b8) &&& b9)) (b8 ^^^ ((~~~b9) &&& b5)) (b9 ^^^ ((~~~b5) &&& b6))
      (b10 ^^^ ((~~~b11) &&& b12)) (b11 ^^^ ((~~~b12) &&& b13)) (b12 ^^^ ((~~~b13) &&& b14)) (b13 ^^^ ((~~~b14) &&& b10)) (b14 ^^^ ((~~~b10) &&& b11))
      (b15 ^^^ ((~~~b16) &&& b17)) (b16 ^^^ ((~~~b17) &&& b18)) (b17 ^^^ ((~~~b18) &&& b19)) (b18 ^^^ ((~~~b19) &&& b15)) (b19 ^^^ ((~~~b15) &&& b16))
      (b20 ^^^ ((~~~b21) &&& b22)) (b21 ^^^ ((~~~b22) &&& b23)) (b22 ^^^ ((~~~b23) &&& b24)) (b23 ^^^ ((~~~b24) &&& b20)) (b24 ^^^ ((~~~b20) &&& b21))
@[inline] def S25.permute (s : S25) : S25 := keccakF 0 s.a0 s.a1 s.a2 s.a3 s.a4 s.a5 s.a6 s.a7 s.a8 s.a9 s.a10 s.a11 s.a12 s.a13 s.a14 s.a15 s.a16 s.a17 s.a18 s.a19 s.a20 s.a21 s.a22 s.a23 s.a24

/-- Absorb blocks of `rate` bytes. -/
partial def keccakBlocks (rate : USize) (p : ByteArray) (i n : USize) (s : S25) : S25 :=
  if n == 0 then s
  else
    let x (k : USize) : UInt64 := if k * 8 < rate then ld64 p (i + k * 8) else 0
    keccakBlocks rate p (i + rate) (n - 1) (keccakF 0 (s.a0 ^^^ x 0) (s.a1 ^^^ x 1) (s.a2 ^^^ x 2) (s.a3 ^^^ x 3) (s.a4 ^^^ x 4) (s.a5 ^^^ x 5) (s.a6 ^^^ x 6) (s.a7 ^^^ x 7) (s.a8 ^^^ x 8) (s.a9 ^^^ x 9) (s.a10 ^^^ x 10) (s.a11 ^^^ x 11) (s.a12 ^^^ x 12) (s.a13 ^^^ x 13) (s.a14 ^^^ x 14) (s.a15 ^^^ x 15) (s.a16 ^^^ x 16) (s.a17 ^^^ x 17) (s.a18 ^^^ x 18) (s.a19 ^^^ x 19) (s.a20 ^^^ x 20) (s.a21 ^^^ x 21) (s.a22 ^^^ x 22) (s.a23 ^^^ x 23) (s.a24 ^^^ x 24))

def S25.toArray (s : S25) : Array UInt64 := #[s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7, s.a8, s.a9, s.a10, s.a11, s.a12, s.a13, s.a14, s.a15, s.a16, s.a17, s.a18, s.a19, s.a20, s.a21, s.a22, s.a23, s.a24]

def blakeSigma : Array (Array Nat) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], #[14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3], #[11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4],
  #[7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8], #[9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13], #[2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9],
  #[12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11], #[13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10], #[6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5],
  #[10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0]]

/-- Byte offsets of the message words, round after round. -/
def sigma32 : ByteArray := ⟨((Array.range 10).flatMap fun r => blakeSigma[r]!).map fun x => (x * 4).toUInt8⟩
def sigma64 : ByteArray := ⟨((Array.range 12).flatMap fun r => blakeSigma[r % 10]!).map fun x => (x * 8).toUInt8⟩

def iv32 : S32 := S32.of h256
def iv64 : S64 := S64.of h512

partial def blake2sRounds (p : ByteArray) (i r : USize) (s : S32) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : UInt32) : S32 :=
  if r == 160 then ⟨s.a ^^^ v0 ^^^ v8, s.b ^^^ v1 ^^^ v9, s.c ^^^ v2 ^^^ v10, s.d ^^^ v3 ^^^ v11, s.e ^^^ v4 ^^^ v12, s.f ^^^ v5 ^^^ v13, s.g ^^^ v6 ^^^ v14, s.h ^^^ v7 ^^^ v15⟩
  else
    let x (k : USize) : UInt32 := ld32 p (i + (ld8 sigma32 (r + k)).toUSize)
    let v0 := v0 + v4 + x 0
    let v12 := rr (v12 ^^^ v0) 16
    let v8 := v8 + v12
    let v4 := rr (v4 ^^^ v8) 12
    let v0 := v0 + v4 + x 1
    let v12 := rr (v12 ^^^ v0) 8
    let v8 := v8 + v12
    let v4 := rr (v4 ^^^ v8) 7
    let v1 := v1 + v5 + x 2
    let v13 := rr (v13 ^^^ v1) 16
    let v9 := v9 + v13
    let v5 := rr (v5 ^^^ v9) 12
    let v1 := v1 + v5 + x 3
    let v13 := rr (v13 ^^^ v1) 8
    let v9 := v9 + v13
    let v5 := rr (v5 ^^^ v9) 7
    let v2 := v2 + v6 + x 4
    let v14 := rr (v14 ^^^ v2) 16
    let v10 := v10 + v14
    let v6 := rr (v6 ^^^ v10) 12
    let v2 := v2 + v6 + x 5
    let v14 := rr (v14 ^^^ v2) 8
    let v10 := v10 + v14
    let v6 := rr (v6 ^^^ v10) 7
    let v3 := v3 + v7 + x 6
    let v15 := rr (v15 ^^^ v3) 16
    let v11 := v11 + v15
    let v7 := rr (v7 ^^^ v11) 12
    let v3 := v3 + v7 + x 7
    let v15 := rr (v15 ^^^ v3) 8
    let v11 := v11 + v15
    let v7 := rr (v7 ^^^ v11) 7
    let v0 := v0 + v5 + x 8
    let v15 := rr (v15 ^^^ v0) 16
    let v10 := v10 + v15
    let v5 := rr (v5 ^^^ v10) 12
    let v0 := v0 + v5 + x 9
    let v15 := rr (v15 ^^^ v0) 8
    let v10 := v10 + v15
    let v5 := rr (v5 ^^^ v10) 7
    let v1 := v1 + v6 + x 10
    let v12 := rr (v12 ^^^ v1) 16
    let v11 := v11 + v12
    let v6 := rr (v6 ^^^ v11) 12
    let v1 := v1 + v6 + x 11
    let v12 := rr (v12 ^^^ v1) 8
    let v11 := v11 + v12
    let v6 := rr (v6 ^^^ v11) 7
    let v2 := v2 + v7 + x 12
    let v13 := rr (v13 ^^^ v2) 16
    let v8 := v8 + v13
    let v7 := rr (v7 ^^^ v8) 12
    let v2 := v2 + v7 + x 13
    let v13 := rr (v13 ^^^ v2) 8
    let v8 := v8 + v13
    let v7 := rr (v7 ^^^ v8) 7
    let v3 := v3 + v4 + x 14
    let v14 := rr (v14 ^^^ v3) 16
    let v9 := v9 + v14
    let v4 := rr (v4 ^^^ v9) 12
    let v3 := v3 + v4 + x 15
    let v14 := rr (v14 ^^^ v3) 8
    let v9 := v9 + v14
    let v4 := rr (v4 ^^^ v9) 7
    blake2sRounds p i (r + 16) s v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

/-- Compress one block; `t` counts the bytes up to its end, `f0` and `f1` mark the last block and the last node. -/
def blake2sBlock (p : ByteArray) (i : USize) (t : Nat) (f0 f1 : UInt32) (s : S32) : S32 :=
  let v := iv32
  blake2sRounds p i 0 s s.a s.b s.c s.d s.e s.f s.g s.h v.a v.b v.c v.d (v.e ^^^ t.toUInt32) (v.f ^^^ (t >>> 32).toUInt32) (v.g ^^^ f0) (v.h ^^^ f1)

partial def blake2sBlocks (p : ByteArray) (i n : USize) (t : Nat) (s : S32) : S32 :=
  if n == 0 then s else blake2sBlocks p (i + 64) (n - 1) (t + 64) (blake2sBlock p i (t + 64) 0 0 s)

partial def blake2bRounds (p : ByteArray) (i r : USize) (s : S64) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : UInt64) : S64 :=
  if r == 192 then ⟨s.a ^^^ v0 ^^^ v8, s.b ^^^ v1 ^^^ v9, s.c ^^^ v2 ^^^ v10, s.d ^^^ v3 ^^^ v11, s.e ^^^ v4 ^^^ v12, s.f ^^^ v5 ^^^ v13, s.g ^^^ v6 ^^^ v14, s.h ^^^ v7 ^^^ v15⟩
  else
    let x (k : USize) : UInt64 := ld64 p (i + (ld8 sigma64 (r + k)).toUSize)
    let v0 := v0 + v4 + x 0
    let v12 := rr6 (v12 ^^^ v0) 32
    let v8 := v8 + v12
    let v4 := rr6 (v4 ^^^ v8) 24
    let v0 := v0 + v4 + x 1
    let v12 := rr6 (v12 ^^^ v0) 16
    let v8 := v8 + v12
    let v4 := rr6 (v4 ^^^ v8) 63
    let v1 := v1 + v5 + x 2
    let v13 := rr6 (v13 ^^^ v1) 32
    let v9 := v9 + v13
    let v5 := rr6 (v5 ^^^ v9) 24
    let v1 := v1 + v5 + x 3
    let v13 := rr6 (v13 ^^^ v1) 16
    let v9 := v9 + v13
    let v5 := rr6 (v5 ^^^ v9) 63
    let v2 := v2 + v6 + x 4
    let v14 := rr6 (v14 ^^^ v2) 32
    let v10 := v10 + v14
    let v6 := rr6 (v6 ^^^ v10) 24
    let v2 := v2 + v6 + x 5
    let v14 := rr6 (v14 ^^^ v2) 16
    let v10 := v10 + v14
    let v6 := rr6 (v6 ^^^ v10) 63
    let v3 := v3 + v7 + x 6
    let v15 := rr6 (v15 ^^^ v3) 32
    let v11 := v11 + v15
    let v7 := rr6 (v7 ^^^ v11) 24
    let v3 := v3 + v7 + x 7
    let v15 := rr6 (v15 ^^^ v3) 16
    let v11 := v11 + v15
    let v7 := rr6 (v7 ^^^ v11) 63
    let v0 := v0 + v5 + x 8
    let v15 := rr6 (v15 ^^^ v0) 32
    let v10 := v10 + v15
    let v5 := rr6 (v5 ^^^ v10) 24
    let v0 := v0 + v5 + x 9
    let v15 := rr6 (v15 ^^^ v0) 16
    let v10 := v10 + v15
    let v5 := rr6 (v5 ^^^ v10) 63
    let v1 := v1 + v6 + x 10
    let v12 := rr6 (v12 ^^^ v1) 32
    let v11 := v11 + v12
    let v6 := rr6 (v6 ^^^ v11) 24
    let v1 := v1 + v6 + x 11
    let v12 := rr6 (v12 ^^^ v1) 16
    let v11 := v11 + v12
    let v6 := rr6 (v6 ^^^ v11) 63
    let v2 := v2 + v7 + x 12
    let v13 := rr6 (v13 ^^^ v2) 32
    let v8 := v8 + v13
    let v7 := rr6 (v7 ^^^ v8) 24
    let v2 := v2 + v7 + x 13
    let v13 := rr6 (v13 ^^^ v2) 16
    let v8 := v8 + v13
    let v7 := rr6 (v7 ^^^ v8) 63
    let v3 := v3 + v4 + x 14
    let v14 := rr6 (v14 ^^^ v3) 32
    let v9 := v9 + v14
    let v4 := rr6 (v4 ^^^ v9) 24
    let v3 := v3 + v4 + x 15
    let v14 := rr6 (v14 ^^^ v3) 16
    let v9 := v9 + v14
    let v4 := rr6 (v4 ^^^ v9) 63
    blake2bRounds p i (r + 16) s v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

/-- Compress one block; `t` counts the bytes up to its end, `f0` and `f1` mark the last block and the last node. -/
def blake2bBlock (p : ByteArray) (i : USize) (t : Nat) (f0 f1 : UInt64) (s : S64) : S64 :=
  let v := iv64
  blake2bRounds p i 0 s s.a s.b s.c s.d s.e s.f s.g s.h v.a v.b v.c v.d (v.e ^^^ t.toUInt64) (v.f ^^^ (t >>> 64).toUInt64) (v.g ^^^ f0) (v.h ^^^ f1)

partial def blake2bBlocks (p : ByteArray) (i n : USize) (t : Nat) (s : S64) : S64 :=
  if n == 0 then s else blake2bBlocks p (i + 128) (n - 1) (t + 128) (blake2bBlock p i (t + 128) 0 0 s)

def word (m : ByteArray) (i bytes : Nat) : UInt64 := Id.run do
  let mut r : UInt64 := 0
  for j in [0:bytes] do r := r ||| ((m.data[i + j]?.getD 0).toUInt64 <<< (8 * j).toUInt64)
  return r

/-- Chaining value of a hash under way. -/
inductive Chain where
  | w32 (s : S32) | w64 (s : S64) | sponge (s : S25)
  /-- MD5 and SHA-1 of one text, which the first versions of TLS sign. -/
  | both (s t : S32)
  deriving Inhabited

inductive Kind where
  | md5 | sha1 | sha256 | sha512 | keccak | blake2s | blake2b | ripemd | sm3 | md5sha1
  deriving Inhabited, BEq

/-- A hash under way: what is left of the text is shorter than a block (BLAKE2 keeps a whole last block). -/
structure Ctx where
  kind : Kind := .md5
  /-- Bytes in a block, in the digest (0 for SHAKE), and the byte that ends the text of a sponge. -/
  block : Nat := 64
  size : Nat := 0
  dom : UInt8 := 0
  lastNode : Bool := false
  chain : Chain := .w32 default
  tail : ByteArray := ByteArray.empty
  len : Nat := 0
  deriving Inhabited

/-- Run `n` blocks of `p` from byte `i`. -/
def Ctx.blocks (c : Ctx) (p : ByteArray) (i n : Nat) : Ctx :=
  let iu := i.toUSize
  let nu := n.toUSize
  let chain := match c.kind, c.chain with
    | .md5, .w32 s => .w32 (md5Blocks p iu nu s)
    | .sha1, .w32 s => .w32 (sha1Blocks p iu nu s)
    | .sha256, .w32 s => .w32 (sha256Blocks p iu nu s)
    | .ripemd, .w32 s => .w32 (ripeBlocks p iu nu s)
    | .sm3, .w32 s => .w32 (sm3Blocks p iu nu s)
    | .md5sha1, .both s t => .both (md5Blocks p iu nu s) (sha1Blocks p iu nu t)
    | .sha512, .w64 s => .w64 (sha512Blocks p iu nu s)
    | .keccak, .sponge s => .sponge (keccakBlocks c.block.toUSize p iu nu s)
    | .blake2s, .w32 s => .w32 (blake2sBlocks p iu nu c.len s)
    | .blake2b, .w64 s => .w64 (blake2bBlocks p iu nu c.len s)
    | _, x => x
  { c with chain, len := c.len + n * c.block }

/-- Add text. `len` counts the bytes of the blocks already run. -/
def Ctx.update (c : Ctx) (m : ByteArray) : Ctx :=
  -- BLAKE2 treats its last block apart, so a full block waits for what follows
  let keep := if c.kind == .blake2s || c.kind == .blake2b then 1 else 0
  if c.tail.size + m.size < c.block + keep then { c with tail := c.tail ++ m }
  else
    let used := if c.tail.isEmpty then 0 else c.block - c.tail.size
    let c := if c.tail.isEmpty then c else
      let b := c.tail ++ m.extract 0 used
      { c with tail := ByteArray.empty }.blocks b 0 1
    let n := (m.size - used - keep) / c.block
    let c := if m.size - used < keep then c else c.blocks m used n
    let done := if m.size - used < keep then used else used + n * c.block
    { c with tail := m.extract done m.size }

/-- The digest; SHAKE gives `n` bytes. -/
partial def Ctx.digest (c : Ctx) (n : Nat := 0) : ByteArray :=
  let total := c.len + c.tail.size
  let zeros (k : Nat) : ByteArray := ⟨Array.replicate k 0⟩
  match c.kind with
  | .blake2s | .blake2b =>
    let p := c.tail ++ zeros (c.block - c.tail.size)
    match c.chain with
    | .w32 s => (bytes32 (blake2sBlock p 0 total 0xFFFFFFFF (if c.lastNode then 0xFFFFFFFF else 0) s).toArray).extract 0 c.size
    | .w64 s => (bytes64 (blake2bBlock p 0 total 0xFFFFFFFFFFFFFFFF (if c.lastNode then 0xFFFFFFFFFFFFFFFF else 0) s).toArray).extract 0 c.size
    | _ => ByteArray.empty
  | .keccak =>
    let p := c.tail.push c.dom ++ zeros (c.block - c.tail.size - 1)
    let p := p.set! (c.block - 1) (p.get! (c.block - 1) ||| 0x80)
    let n := if c.size == 0 then n else c.size
    match (c.blocks p 0 1).chain with
    | .sponge s => squeeze s n ByteArray.empty
    | _ => ByteArray.empty
  | .md5sha1 => match c.chain with
    | .both s t => { c with kind := .md5, size := 16, chain := .w32 s }.digest ++ { c with kind := .sha1, size := 20, chain := .w32 t }.digest
    | _ => ByteArray.empty
  | _ =>
    let lenBytes := c.block / 8
    let big := !(c.kind == .md5 || c.kind == .ripemd)
    let fill := (2 * c.block - c.tail.size - 1 - lenBytes) % c.block
    let bits := total * 8
    let p := (List.range lenBytes).foldl (fun b i => b.push (bits >>> (8 * (if big then lenBytes - 1 - i else i))).toUInt8) (c.tail.push 0x80 ++ zeros fill)
    match (c.blocks p 0 (p.size / c.block)).chain with
    | .w32 s => (bytes32 (if big then s.toArray.map swap32 else s.toArray)).extract 0 c.size
    | .w64 s => (bytes64 (s.toArray.map swap64)).extract 0 c.size
    | _ => ByteArray.empty
where
  squeeze (s : S25) (n : Nat) (out : ByteArray) : ByteArray :=
    let out := out ++ (bytes64 s.toArray).extract 0 c.block
    if out.size ≥ n then out.extract 0 n else squeeze s.permute n out

/-- BLAKE2 from its parameter block; the padded key, if any, is the start of the text. -/
def blake2Init (wide : Bool) (param : ByteArray) (lastNode : Bool) : Ctx :=
  let size := (param.data[0]?.getD 0).toNat
  if wide then
    { kind := .blake2b, block := 128, size, lastNode, chain := .w64 (.of ((Array.range 8).map fun i => h512[i]! ^^^ word param (i * 8) 8)) }
  else
    { kind := .blake2s, block := 64, size, lastNode, chain := .w32 (.of ((Array.range 8).map fun i => h256[i]! ^^^ (word param (i * 4) 4).toUInt32)) }

/-- SHA-512/t starts from the digest of its name by SHA-512 with other initial words (FIPS 180-4, 5.3.6). -/
def sha512t (t : Nat) : Ctx :=
  let first : Ctx := { kind := .sha512, block := 128, size := 64, chain := .w64 (.of (h512.map (· ^^^ 0xA5A5A5A5A5A5A5A5))) }
  let d := (first.update s!"SHA-512/{t}".toUTF8).digest
  { kind := .sha512, block := 128, size := t / 8, chain := .w64 (.of ((Array.range 8).map fun i => swap64 (word d (i * 8) 8))) }

/-- Start of a hash by algorithm name. -/
def init? (alg : String) : Option Ctx :=
  let sp (block : Nat) (dom : UInt8) (size : Nat) : Option Ctx := some { kind := .keccak, block, size, dom, chain := .sponge default }
  let plain (n : Nat) : ByteArray := ⟨#[n.toUInt8, 0, 1, 1] ++ Array.replicate (n - 4) 0⟩
  match alg with
  | "md5" => some { kind := .md5, size := 16, chain := .w32 (.of #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476]) }
  | "sha1" => some { kind := .sha1, size := 20, chain := .w32 (.of #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]) }
  | "sha224" => some { kind := .sha256, size := 28, chain := .w32 (.of h224) }
  | "sha256" => some { kind := .sha256, size := 32, chain := .w32 iv32 }
  | "sha384" => some { kind := .sha512, block := 128, size := 48, chain := .w64 (.of h384) }
  | "sha512" => some { kind := .sha512, block := 128, size := 64, chain := .w64 iv64 }
  | "sha512_224" => some (sha512t 224) | "sha512_256" => some (sha512t 256)
  | "ripemd160" => some { kind := .ripemd, size := 20, chain := .w32 (.of #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]) }
  | "sm3" => some { kind := .sm3, size := 32, chain := .w32 (.of #[0x7380166F, 0x4914B2B9, 0x172442D7, 0xDA8A0600, 0xA96F30BC, 0x163138AA, 0xE38DEE4D, 0xB0FB0E4E]) }
  | "md5-sha1" => some { kind := .md5sha1, size := 36, chain := .both (.of #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476]) (.of #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]) }
  | "sha3_224" => sp 144 6 28 | "sha3_256" => sp 136 6 32 | "sha3_384" => sp 104 6 48 | "sha3_512" => sp 72 6 64
  | "keccak_256" => sp 136 1 32 | "keccak_512" => sp 72 1 64
  | "shake_128" => sp 168 0x1F 0 | "shake_256" => sp 136 0x1F 0
  | "blake2b" => some (blake2Init true (plain 64) false)
  | "blake2s" => some (blake2Init false (plain 32) false)
  | _ => none

/-- Digest by algorithm name; `n` is the output size of the SHAKE functions. -/
def digest (alg : String) (n : Nat) (m : ByteArray) : Option ByteArray := (init? alg).map fun c => (c.update m).digest n
def blake2 (wide : Bool) (param m : ByteArray) (lastNode : Bool) : ByteArray := ((blake2Init wide param lastNode).update m).digest

/-- HMAC: the hash of the text under way, and the one that will take its digest. -/
structure Mac where
  inner : Ctx
  outer : Ctx
  deriving Inhabited
def Mac.init (c : Ctx) (key : ByteArray) : Mac :=
  let k := if key.size > c.block then (c.update key).digest else key
  let k := k ++ ⟨Array.replicate (c.block - k.size) 0⟩
  let x (b : UInt8) : ByteArray := ⟨k.data.map (· ^^^ b)⟩
  { inner := c.update (x 0x36), outer := c.update (x 0x5C) }
def Mac.update (m : Mac) (b : ByteArray) : Mac := { m with inner := m.inner.update b }
def Mac.digest (m : Mac) : ByteArray := (m.outer.update m.inner.digest).digest

def pbkdf2 (c : Ctx) (pw salt : ByteArray) (rounds len : Nat) : ByteArray := Id.run do
  let m := Mac.init c pw
  let mut out := ByteArray.empty
  let mut i := 1
  while out.size < len do
    let mut u := (m.update (salt ++ ⟨#[(i >>> 24).toUInt8, (i >>> 16).toUInt8, (i >>> 8).toUInt8, i.toUInt8]⟩)).digest
    let mut t := u
    for _ in [1:rounds] do
      u := (m.update u).digest
      let v := u
      t := ⟨t.data.mapIdx fun j x => x ^^^ v[j]!⟩
    out := out ++ t
    i := i + 1
  return out.extract 0 len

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
  return bytes32 x

end LeanPython.VM.Hash
