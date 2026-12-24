/- Decimal arithmetic of the General Decimal Arithmetic Specification, following libmpdec. -/
import LeanPython.VM.NumFmt
set_option autoImplicit false

namespace LeanPython.VM.Dec

inductive Kind where | fin | inf | qnan | snan
  deriving BEq, Inhabited

/-- `(-1)^neg * c * 10^e`; `n` is the number of digits of `c`, 1 for zero, 0 for a NaN without payload. -/
structure Num where
  kind : Kind := .fin
  neg : Bool := false
  c : Nat := 0
  n : Nat := 1
  e : Int := 0
  deriving Inhabited

/-- Rounding modes, in the order of libmpdec. -/
inductive Rnd where | up | down | ceiling | floor | halfUp | halfDown | halfEven | r05up
  deriving BEq, Inhabited

structure Ctx where
  prec : Nat := 28
  emax : Int := 999999
  emin : Int := -999999
  round : Rnd := .halfEven
  clamp : Bool := false
  traps : UInt32 := 0
  status : UInt32 := 0
  caps : Bool := true
  deriving Inhabited
instance : Nonempty Ctx := ⟨{}⟩

def Clamped : UInt32 := 1
def ConvSyntax : UInt32 := 2
def DivZero : UInt32 := 4
def DivImpossible : UInt32 := 8
def DivUndefined : UInt32 := 0x10
def Inexact : UInt32 := 0x40
def InvContext : UInt32 := 0x80
def Invalid : UInt32 := 0x100
def Malloc : UInt32 := 0x200
def FloatOp : UInt32 := 0x400
def Overflow : UInt32 := 0x800
def Rounded : UInt32 := 0x1000
def Subnormal : UInt32 := 0x2000
def Underflow : UInt32 := 0x4000
def IeeeInvalid : UInt32 := 0x3BA
def Errors : UInt32 := IeeeInvalid ||| DivZero

def maxPrec : Nat := 999999999999999999
def maxEmax : Int := 999999999999999999
def minEmin : Int := -999999999999999999
def minEtiny : Int := -1999999999999999997
def maxCtx : Ctx := { prec := maxPrec, emax := maxEmax, emin := minEmin }
/-- Largest number of digits that is worth computing. -/
def tooBig : Nat := 2000000000

/-- Computations record their conditions. -/
abbrev S := StateM UInt32
@[inline] def flag (f : UInt32) : S Unit := modify (· ||| f)

def pows : Array Nat := Id.run do
  let mut a := #[]
  let mut p := 1
  for _ in [0:320] do
    a := a.push p
    p := p * 10
  return a
def p10 (k : Nat) : Nat := if h : k < pows.size then pows[k] else 10 ^ k
/-- Number of digits, 1 for zero. -/
def nd (c : Nat) : Nat :=
  if c < 10 then 1 else
    let bits := Nat.log2 c + 1
    -- the shorter constant keeps the product within a word
    let t := if bits < 10000 then bits * 301029995663 / 1000000000000 else bits * 30102999566398119 / 100000000000000000
    if p10 t ≤ c then t + 1 else t

def mk (neg : Bool) (c : Nat) (e : Int) : Num := { neg, c, n := nd c, e }
def nan : Num := { kind := .qnan, n := 0 }
def inf (neg : Bool) : Num := { kind := .inf, neg }
def one : Num := mk false 1 0
def ofInt (n : Int) : Num := mk (n < 0) n.natAbs 0
def err (f : UInt32) : S Num := do flag f; return nan

namespace Num
variable (a : Num)
@[inline] def isFin : Bool := a.kind == .fin
@[inline] def isInf : Bool := a.kind == .inf
@[inline] def isNan : Bool := a.kind == .qnan || a.kind == .snan
@[inline] def isSnan : Bool := a.kind == .snan
@[inline] def isZero : Bool := a.kind == .fin && a.c == 0
/-- Exponent of the first digit. -/
@[inline] def adj : Int := a.e + a.n - 1
def isInt : Bool := a.isFin && (a.c == 0 || a.e ≥ 0 || (-a.e < a.n && a.c % p10 (-a.e).toNat == 0))
/-- Value of an integer. -/
def natVal : Nat := if a.c == 0 then 0 else if a.e ≥ 0 then a.c * p10 a.e.toNat else a.c / p10 (-a.e).toNat
def isOdd : Bool := a.isInt && a.c != 0 && a.e ≤ 0 && (a.c / p10 (-a.e).toNat) % 2 == 1
def withNeg (s : Bool) : Num := { a with neg := s }
end Num

def Ctx.etiny (x : Ctx) : Int := x.emin - x.prec + 1
def Ctx.etop (x : Ctx) : Int := x.emax - x.prec + 1

-- ============================================================
-- Rounding
-- ============================================================

-- numbers of Lean that are not small objects are `mpz_t`s of GMP: after the 8 bytes of the header, an `int` of allocation, the number of words
-- as an `int`, and the address of the words, the least significant one first
/-- Is `c` a number of 2 to 8 words (or one that is no small object), and `p` one with no more words than `c`? -/
@[extern c inline "({ int n_ = lean_is_scalar(#1) ? 0 : ((int*)#1)[3], k_ = lean_is_scalar(#2) ? (lean_unbox(#2) != 0 ? 1 : 9) : ((int*)#2)[3]; n_ > 0 && n_ <= 8 && k_ <= n_; })"]
private opaque wordsPrim (c p : @& Nat) : Bool
/-- `c / p`, and how the rest compares with half of `p`: 0 for no rest, 1 less, 5 equal, 6 more. For numbers with `wordsPrim`. -/
@[extern c inline "({ extern void __gmpn_tdiv_qr(uint64_t*, uint64_t*, long, const uint64_t*, long, const uint64_t*, long); extern lean_object* lean_alloc_mpz(void*); \
  uint64_t q_[9], r_[8], s_; lean_object* c_ = #1; lean_object* p_ = #2; long n_ = ((int*)c_)[3], k_ = 1, m_; const uint64_t* d_ = &s_; \
  if (lean_is_scalar(p_)) s_ = lean_unbox(p_); else { k_ = ((int*)p_)[3]; d_ = *(const uint64_t**)((char*)p_ + 16); } \
  __gmpn_tdiv_qr(q_, r_, 0, *(const uint64_t**)((char*)c_ + 16), n_, d_, k_); \
  int z_ = 0; long i_ = k_; while (i_ > 0 && r_[i_ - 1] == 0) i_--; \
  if (i_ > 0) { z_ = 5; if (r_[k_ - 1] >> 63) z_ = 6; else for (i_ = k_ - 1; i_ >= 0; i_--) { uint64_t t_ = r_[i_] << 1 | (i_ > 0 ? r_[i_ - 1] >> 63 : 0); if (t_ != d_[i_]) { z_ = t_ > d_[i_] ? 6 : 1; break; } } } \
  m_ = n_ - k_ + 1; while (m_ > 0 && q_[m_ - 1] == 0) m_--; \
  lean_object* o_ = lean_alloc_ctor(0, 2, 0); \
  if (m_ == 0) lean_ctor_set(o_, 0, lean_box(0)); else if (m_ == 1) lean_ctor_set(o_, 0, lean_uint64_to_nat(q_[0])); \
  else { struct { int a, n; const uint64_t* d; } v_ = { (int)m_, (int)m_, q_ }; lean_ctor_set(o_, 0, lean_alloc_mpz(&v_)); } \
  lean_ctor_set(o_, 1, lean_box(z_)); o_; })"]
private opaque divPrim (c p : @& Nat) : Nat × Nat
@[noinline] private def divWords (c p : @& Nat) : Option (Nat × Nat) := if wordsPrim c p then some (divPrim c p) else none

/-- Drop the last `s` digits; the second result is 0 if they were zeros, below 5, 5 or above 5 according to the rest. -/
def shr (c n s : Nat) : Nat × Nat :=
  if s == 0 || c == 0 then (c, 0)
  else if s > n then (0, 1)
  else
    let p := p10 s
    if let some r := divWords c p then r else
    let q := c / p
    let r := c - q * p
    (q, if r == 0 then 0 else if 2 * r < p then 1 else if 2 * r == p then 5 else 6)
def incr (r : Rnd) (neg : Bool) (c rnd : Nat) : Bool :=
  match r with
  | .down => false
  | .halfUp => rnd ≥ 5
  | .halfEven => rnd > 5 || (rnd == 5 && c % 2 == 1)
  | .halfDown => rnd > 5
  | .up => rnd != 0
  | .ceiling => rnd != 0 && !neg
  | .floor => rnd != 0 && neg
  | .r05up => rnd != 0 && c % 5 == 0

def checkExp (a : Num) (x : Ctx) : S Num := do
  let adj := a.adj
  if adj > x.emax then
    if a.c == 0 then
      flag Clamped
      return { a with e := if x.clamp then x.etop else x.emax }
    flag (Overflow ||| Inexact ||| Rounded)
    let toInf := match x.round with
      | .down | .r05up => false
      | .ceiling => !a.neg
      | .floor => a.neg
      | _ => true
    if toInf then return inf a.neg
    if x.prec > tooBig then return ← err Malloc
    return { a with c := p10 x.prec - 1, n := x.prec, e := x.etop }
  if x.clamp && a.e > x.etop then
    let k := (a.e - x.etop).toNat
    flag Clamped
    if a.c == 0 then return { a with e := x.etop }
    if k > tooBig then return ← err Malloc
    if adj < x.emin then flag Subnormal
    return { a with c := a.c * p10 k, n := a.n + k, e := x.etop }
  if adj < x.emin then
    let et := x.etiny
    if a.c == 0 then
      if a.e < et then
        flag Clamped
        return { a with e := et }
      return a
    flag Subnormal
    if a.e < et then
      let (q, r) := shr a.c a.n (et - a.e).toNat
      let q := if incr x.round a.neg q r then q + 1 else q
      flag Rounded
      if r != 0 then flag (Inexact ||| Underflow)
      if q == 0 then flag Clamped
      return mk a.neg q et
  return a

def fixNan (a : Num) (x : Ctx) : Num :=
  let p := if x.clamp then x.prec - 1 else x.prec
  if a.n > p then
    let c := a.c % p10 p
    { a with c, n := if c == 0 then 0 else nd c }
  else a

/-- Round to the precision and the exponent range of the context. -/
def fix (a : Num) (x : Ctx) : S Num := do
  if a.kind != .fin then return if a.isNan then fixNan a x else a
  let a ← if a.adj > x.emax || a.adj < x.emin || (x.clamp && a.e > x.etop) then checkExp a x else pure a
  if a.kind != .fin || a.n ≤ x.prec then return a
  let s := a.n - x.prec
  let (q, r) := shr a.c a.n s
  flag (if r != 0 then Rounded ||| Inexact else Rounded)
  let b : Num := { a with c := q, n := x.prec, e := a.e + s }
  if incr x.round a.neg q r then
    if q + 1 == p10 x.prec then checkExp { b with c := p10 (x.prec - 1), e := b.e + 1 } x
    else return { b with c := q + 1 }
  else return b

-- ============================================================
-- NaN and comparison
-- ============================================================

/-- Result of an operation with a NaN. -/
def nans (l : List Num) (x : Ctx) : S Num := do
  let a := (l.find? (·.isSnan)).getD ((l.find? (·.isNan)).getD nan)
  if a.isSnan then flag Invalid
  return fixNan { a with kind := .qnan } x

def cmpI (a b : Int) : Int := if a < b then -1 else if a == b then 0 else 1
/-- Comparison of absolute values. -/
def cmpAbs (a b : Num) : Int :=
  if a.isInf then (if b.isInf then 0 else 1)
  else if b.isInf then -1
  else if a.c == 0 then (if b.c == 0 then 0 else -1)
  else if b.c == 0 then 1
  else if a.adj != b.adj then cmpI a.adj b.adj
  else if a.e ≥ b.e then cmpI (a.c * p10 (a.e - b.e).toNat) b.c else cmpI a.c (b.c * p10 (b.e - a.e).toNat)
def cmp (a b : Num) : Int :=
  if a.isZero && b.isZero then 0
  else if a.isZero then (if b.neg then 1 else -1)
  else if b.isZero then (if a.neg then -1 else 1)
  else if a.neg != b.neg then (if a.neg then -1 else 1)
  else if a.neg then cmpAbs b a else cmpAbs a b
/-- Order of the representations of the same number. -/
def cmpSame (a b : Num) : Int :=
  if a.neg != b.neg then (if a.neg then -1 else 1)
  else let c := if a.isInf then 0 else cmpI a.e b.e; if a.neg then -c else c
def cmpTotal (a b : Num) : Int :=
  if a.neg != b.neg then (if a.neg then -1 else 1)
  else
    let rank (a : Num) : Int := if a.isSnan then 1 else if a.isNan then 2 else 0
    let c := if a.isNan || b.isNan then (if rank a != rank b then cmpI (rank a) (rank b) else cmpI a.c b.c) else
      let c := cmpAbs a b
      if c == 0 && !a.isInf then cmpI a.e b.e else c
    if a.neg then -c else c
def compare (sig : Bool) (a b : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then
    if sig then flag Invalid
    return ← nans [a, b] x
  return ofInt (cmp a b)

-- ============================================================
-- Arithmetic
-- ============================================================

/-- Sum before rounding. -/
def addRaw (a b : Num) (x : Ctx) : Num := Id.run do
  let (big, small) := if a.e ≥ b.e then (a, b) else (b, a)
  let mut small := small
  if big.e != small.e && big.c != 0 then
    let e := if big.n > x.prec then big.e - 1 else big.e + big.n - x.prec - 2
    if small.adj < e then small := { small with c := if small.c == 0 then 0 else 1, n := 1, e }
  let c := if big.c == 0 then 0 else if big.e == small.e then big.c else big.c * p10 (big.e - small.e).toNat
  let mix := a.neg != b.neg
  if !mix then return mk a.neg (c + small.c) small.e
  if c == small.c then return mk (x.round == .floor) 0 small.e
  return if c > small.c then mk big.neg (c - small.c) small.e else mk small.neg (small.c - c) small.e
def add (a b : Num) (x : Ctx) : S Num := do
  if a.isFin && b.isFin then return ← fix (addRaw a b x) x
  if a.isNan || b.isNan then return ← nans [a, b] x
  if a.isInf && b.isInf && a.neg != b.neg then return ← err Invalid
  return if a.isInf then a else b
def negate (a : Num) : Num := { a with neg := !a.neg }
def sub (a b : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then nans [a, b] x else add a (negate b) x
def mulRaw (a b : Num) (x : Ctx) : S Num := do
  let s := a.neg != b.neg
  if a.isFin && b.isFin then return mk s (a.c * b.c) (a.e + b.e)
  if a.isNan || b.isNan then return ← nans [a, b] x
  if a.isZero || b.isZero then return ← err Invalid
  return inf s
def mul (a b : Num) (x : Ctx) : S Num := do fix (← mulRaw a b x) x
def fma (a b c : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then
    if c.isSnan && !a.isSnan && !b.isSnan then return ← nans [c] x
    return ← nans [a, b, c] x
  if ((a.isZero && b.isInf) || (a.isInf && b.isZero)) then return ← err Invalid
  add (← mulRaw a b x) c x

/-- Trailing zeros, at most `m`. -/
partial def trail (c m : Nat) : Nat :=
  if c == 0 then 0 else go c m 0 (Nat.log2 (m + 1))
where
  go (c m k lvl : Nat) : Nat :=
    let s := 1 <<< lvl
    if s ≤ m && c % p10 s == 0 then go (c / p10 s) (m - s) (k + s) lvl
    else if lvl == 0 then k else go c m k (lvl - 1)

def divRaw (a b : Num) (x : Ctx) : S Num := do
  let s := a.neg != b.neg
  let shift : Int := (b.n : Int) - a.n + x.prec + 1
  if shift > tooBig then return ← err Malloc
  let ideal := a.e - b.e
  let (n, d) := if shift ≥ 0 then (a.c * p10 shift.toNat, b.c) else (a.c, b.c * p10 (-shift).toNat)
  let q := n / d
  let e := ideal - shift
  if q * d != n then return ← fix (mk s (if q % 5 == 0 then q + 1 else q) e) x
  let k := if shift > 0 then trail q shift.toNat else 0
  fix (mk s (q / p10 k) (e + k)) x
def div (a b : Num) (x : Ctx) : S Num := do
  let s := a.neg != b.neg
  if a.isNan || b.isNan then return ← nans [a, b] x
  if a.isInf then return ← if b.isInf then err Invalid else pure (inf s)
  if b.isInf then
    flag Clamped
    return mk s 0 x.etiny
  if b.c == 0 then
    if a.c == 0 then return ← err DivUndefined
    flag DivZero
    return inf s
  if a.c == 0 then return ← fix (mk s 0 (a.e - b.e)) x
  let (q, st) := divRaw a b x 0
  if st &&& Malloc != 0 then
    -- with an enormous precision, only an exact quotient can be given
    let (q, st) := divRaw a b { x with prec := 4 * max a.n b.n } 0
    if st &&& Inexact == 0 then
      flag st
      return q
    return ← err Malloc
  flag st
  return q

/-- Integer quotient and remainder. -/
def divmodRaw (a b : Num) (x : Ctx) : S (Num × Num) := do
  let s := a.neg != b.neg
  let ideal := min a.e b.e
  if a.c == 0 then return (mk s 0 0, { a with e := ideal })
  let d := a.adj - b.adj
  let up (c : Num) : Nat := c.c * p10 (c.e - ideal).toNat
  if d < 0 then
    if a.e - ideal > tooBig then return (← err Malloc, nan)
    return (mk s 0 0, if a.e > b.e then mk a.neg (up a) ideal else a)
  if d > x.prec || (a.e - b.e).natAbs > tooBig then return (← err DivImpossible, nan)
  let n := up a
  let m := up b
  let q := mk s (n / m) 0
  if q.n > x.prec then return (← err DivImpossible, nan)
  return (q, mk a.neg (n % m) ideal)
def rem (a b : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then return ← nans [a, b] x
  if a.isInf then return ← err Invalid
  if b.isInf then return ← fix a x
  if b.c == 0 then return ← err (if a.c == 0 then DivUndefined else Invalid)
  fix (← divmodRaw a b x).2 x
def divint (a b : Num) (x : Ctx) : S Num := do
  let s := a.neg != b.neg
  if a.isNan || b.isNan then return ← nans [a, b] x
  if a.isInf then return ← if b.isInf then err Invalid else pure (inf s)
  if b.isInf then return mk s 0 0
  if b.c == 0 then
    if a.c == 0 then return ← err DivUndefined
    flag DivZero
    return inf s
  fix (← divmodRaw a b x).1 x
def divmod (a b : Num) (x : Ctx) : S (Num × Num) := do
  let s := a.neg != b.neg
  if a.isNan || b.isNan then let r ← nans [a, b] x; return (r, r)
  if a.isInf then
    flag Invalid
    return (if b.isInf then nan else inf s, nan)
  if b.isInf then return (mk s 0 0, ← fix a x)
  if b.c == 0 then
    if a.c == 0 then
      flag DivUndefined
      return (nan, nan)
    flag (DivZero ||| Invalid)
    return (inf s, nan)
  let (q, r) ← divmodRaw a b x
  return (← fix q x, ← fix r x)
def remNear (a b : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then return ← nans [a, b] x
  if a.isInf then return ← err Invalid
  if b.isInf then return ← fix a x
  if b.c == 0 then return ← err (if a.c == 0 then DivUndefined else Invalid)
  let (q, r) ← divmodRaw a b x
  if r.isNan then return r
  if r.c != 0 && (b.adj - r.adj).natAbs ≤ 1 then
    let r' := addRaw r (if a.neg == b.neg then negate b else b) maxCtx
    let c := cmpAbs r' r
    if c < 0 || (c == 0 && q.c % 2 == 1) then
      if q.n == x.prec && q.c == p10 x.prec - 1 then return ← err DivImpossible
      return ← fix r' x
  fix r x

def unary (f : Num → Num) (a : Num) (x : Ctx) : S Num := do
  if a.isNan then nans [a] x else fix (f a) x
/-- `+a`: zero loses its sign except when rounding down. -/
def plus (a : Num) (x : Ctx) : S Num := unary (fun a => if a.isZero then a.withNeg (a.neg && x.round == .floor) else a) a x
def minus (a : Num) (x : Ctx) : S Num := unary (fun a => if a.isZero then a.withNeg (!a.neg && x.round == .floor) else negate a) a x
def abs (a : Num) (x : Ctx) : S Num := if a.neg then minus a x else plus a x

def maxMin (mag isMax : Bool) (a b : Num) (x : Ctx) : S Num := do
  if a.kind == .qnan && !b.isNan then return ← fix b x
  if b.kind == .qnan && !a.isNan then return ← fix a x
  if a.isNan || b.isNan then return ← nans [a, b] x
  let c := if mag then cmpAbs a b else 0
  let c := if c == 0 then cmp a b else c
  let c := if c == 0 then cmpSame a b else c
  fix (if (c < 0) == isMax then b else a) x

def reduce (a : Num) (x : Ctx) : S Num := do
  if a.isNan then return ← nans [a] x
  if a.isInf then return a
  let r ← fix a x
  if r.kind != .fin then return r
  if r.c == 0 then return mk r.neg 0 0
  let m := (if x.clamp then x.etop else x.emax) - r.e
  let k := trail r.c (min r.n m.toNat)
  return mk r.neg (r.c / p10 k) (r.e + k)

/-- Give the exponent `e`, rounding; no limit is checked. -/
def rescale (a : Num) (e : Int) (r : Rnd) : Num × Nat :=
  if a.c == 0 then ({ a with e }, 0)
  else if a.e ≥ e then (mk a.neg (a.c * p10 (a.e - e).toNat) e, 0)
  else
    let (q, d) := shr a.c a.n (e - a.e).toNat
    (mk a.neg (if incr r a.neg q d then q + 1 else q) e, d)
def quantize (a b : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then return ← nans [a, b] x
  if a.isInf && b.isInf then return a
  if a.isInf || b.isInf then return ← err Invalid
  if b.e > x.emax || b.e < x.etiny then return ← err Invalid
  if a.c == 0 then return ← fix (mk a.neg 0 b.e) x
  if a.n + (a.e - b.e) > x.prec then return ← err Invalid
  if a.e - b.e > tooBig then return ← err Malloc
  let (r, d) := rescale a b.e x.round
  if r.n > x.prec || r.adj > x.emax || r.adj < x.etiny then return ← err Invalid
  if a.e < b.e then flag (if d != 0 then Rounded ||| Inexact else Rounded)
  fix r x
def toInt (exact : Bool) (a : Num) (x : Ctx) : S Num := do
  if a.isNan then return ← nans [a] x
  if a.isInf || a.e ≥ 0 then return a
  if a.c == 0 then return mk a.neg 0 0
  let (r, d) := rescale a 0 x.round
  if exact then flag (if d != 0 then Rounded ||| Inexact else Rounded)
  return r

def nextMinus (a : Num) (x : Ctx) : S Num := do
  if a.isNan then return ← nans [a] x
  if a.isInf then
    if a.neg then return a
    if x.prec > tooBig then return ← err Malloc
    return { c := p10 x.prec - 1, n := x.prec, e := x.etop }
  let w := { x with round := .floor }
  let (r, st) := fix a w 0
  if st &&& (Inexact ||| Errors) != 0 then
    flag (st &&& Errors)
    return r
  let (r, st) := sub a (mk false 1 (x.etiny - 1)) w 0
  flag (st &&& Errors)
  return r
def nextPlus (a : Num) (x : Ctx) : S Num := do
  if a.isNan then return ← nans [a] x
  return negate (← nextMinus (negate a) x)
def nextToward (a b : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then return ← nans [a, b] x
  let c := cmp a b
  if c == 0 then return a.withNeg b.neg
  let r ← if c < 0 then nextPlus a x else nextMinus a x
  if r.isInf then flag (Overflow ||| Rounded ||| Inexact)
  else if r.isFin && r.adj < x.emin then
    flag (Underflow ||| Subnormal ||| Rounded ||| Inexact)
    if r.c == 0 then flag Clamped
  return r
def logb (a : Num) (x : Ctx) : S Num := do
  if a.isNan then return ← nans [a] x
  if a.isInf then return inf false
  if a.c == 0 then
    flag DivZero
    return inf true
  fix (ofInt a.adj) x

/-- The operand of `shift`, `rotate` and `scaleb`, checked against a limit. -/
def smallInt (b : Num) (lim : Nat) : Option Int :=
  if b.e != 0 || !b.isFin || b.c > lim then none else some (if b.neg then -(b.c : Int) else b.c)
def shift (a b : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then return ← nans [a, b] x
  let some k := smallInt b x.prec | err Invalid
  if a.isInf then return a
  if k > tooBig then return ← err Malloc
  let cap (c n : Nat) : Nat := if n > x.prec then c % p10 x.prec else c
  return mk a.neg (if k ≥ 0 then cap (a.c * p10 k.toNat) (a.n + k.toNat) else (shr (cap a.c a.n) (min a.n x.prec) (-k).toNat).1) a.e
def rotate (a b : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then return ← nans [a, b] x
  let some k := smallInt b x.prec | err Invalid
  if a.isInf then return a
  if x.prec > tooBig then return ← err Malloc
  let l := if k ≥ 0 then k.toNat else x.prec - k.natAbs
  let c := a.c % p10 x.prec
  return mk a.neg (c * p10 l % p10 x.prec + c / p10 (x.prec - l)) a.e
def scaleb (a b : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then return ← nans [a, b] x
  let some k := smallInt b (2 * (x.emax + x.prec)).toNat | err Invalid
  if a.isInf then return a
  fix { a with e := a.e + k } x

/-- Digits, all 0 or 1, of an operand of the logical operations; the first digit is the last one of the number. -/
def bits? (a : Num) : Option (List Char) :=
  if !a.isFin || a.neg || a.e != 0 then none
  else
    let s := (natText a.c).toList
    if s.all fun c => c == '0' || c == '1' then some s.reverse else none
def ofBits (l : List Bool) (x : Ctx) : Num := mk false (natOfDigits 10 (((l.take x.prec).reverse.map fun b => if b then 1 else 0).toArray)) 0
def logical (f : Bool → Bool → Bool) (a b : Num) (x : Ctx) : S Num := do
  let some p := bits? a | err Invalid
  let some q := bits? b | err Invalid
  let n := max p.length q.length
  let ext (l : List Char) : List Bool := (l ++ List.replicate (n - l.length) '0').map (· == '1')
  return ofBits (List.zipWith f (ext p) (ext q)) x
def invert (a : Num) (x : Ctx) : S Num := do
  let some p := bits? a | err Invalid
  if x.prec > tooBig then return ← err Malloc
  return ofBits ((p ++ List.replicate (x.prec - p.length) '0').map (· != '1')) x

-- ============================================================
-- Square root, exponential, logarithms, power
-- ============================================================

partial def isqrt (n : Nat) : Nat :=
  if n < 2 then n else go (1 <<< ((Nat.log2 n) / 2 + 1))
where go (x : Nat) : Nat := let y := (x + n / x) / 2; if y ≥ x then x else go y

def sqrt (a : Num) (x : Ctx) : S Num := do
  if a.isNan then return ← nans [a] x
  if a.isInf then return ← if a.neg then err Invalid else pure a
  let ideal := a.e / 2
  if a.c == 0 then return ← fix (mk a.neg 0 ideal) x
  if a.neg then return ← err Invalid
  let x' := { x with round := .halfEven }
  let run (prec : Nat) : S Num := do
    let p := prec + 1
    let (c, l) := if a.e % 2 == 1 then (a.c * 10, a.n / 2 + 1) else (a.c, (a.n + 1) / 2)
    let sh : Int := (p : Int) - l
    if sh > tooBig then return ← err Malloc
    let (c, exact) := if sh ≥ 0 then (c * p10 (2 * sh.toNat), true) else
      let d := p10 (2 * (-sh).toNat); (c / d, c % d == 0)
    let n := isqrt c
    if exact && n * n == c then
      return ← fix (mk false (if sh ≥ 0 then n / p10 sh.toNat else n * p10 (-sh).toNat) ideal) { x' with prec }
    fix (mk false (if n % 5 == 0 then n + 1 else n) (ideal - sh)) { x' with prec }
  let (r, st) := run x.prec 0
  if st &&& Malloc != 0 then
    let (r, st) := run a.n 0
    if st &&& Inexact == 0 then return r
    return ← err Malloc
  flag st
  return r

def divNear (a : Int) (b : Nat) : Int :=
  let q := a / (b : Int)
  let r := a % (b : Int)
  if 2 * r + q % 2 > b then q + 1 else q
def rshNear (a : Int) (k : Nat) : Int := divNear a (1 <<< k)
partial def sqrtNear (n a : Nat) : Nat :=
  let rec go (a b : Int) : Int := if a == b then a else go (let q := -(-(n : Int)).fdiv a; (a + q) >>> (1 : Nat)) a
  (go a 0).toNat
/-- `M * log(x / M)`. -/
partial def ilog (x M : Nat) : Int := Id.run do
  let l := 8
  let mut y : Int := (x : Int) - M
  let mut r := 0
  while (if r ≤ l then y.natAbs <<< (l - r) else y.natAbs >>> (r - l)) ≥ M do
    y := divNear (((M : Int) * y) * 2) (M + sqrtNear (M * (M + rshNear y r).toNat) M)
    r := r + 1
  let t := (10 * nd M + 3 * l - 1) / (3 * l)
  let ys := rshNear y r
  let mut w := divNear M t
  for i in [1:t] do w := divNear M (t - i) - divNear (ys * w) M
  return divNear (w * y) M

initialize ln10 : IO.Ref (Nat × Nat) ← IO.mkRef (47, 23025850929940456840179914546843642076011014886)
/-- `log(10) * 10^p`, truncated. -/
partial def ln10Of (p : Nat) : Nat := Id.run do
  let mut extra := 3
  repeat
    let M := p10 (p + extra + 2)
    let d := (divNear (ilog (10 * M) M) 100).toNat
    if d % p10 extra != 0 then return d / p10 extra
    extra := extra + 3
  return 0
unsafe def log10DigitsImpl (p : Nat) : Nat :=
  match unsafeIO (α := Nat) do
    let (n, d) ← ln10.get
    if p < n then return d / p10 (n - 1 - p)
    let d := ln10Of p
    ln10.set (p + 1, d)
    return d with
  | .ok d => d
  | .error _ => ln10Of p
@[implemented_by log10DigitsImpl] def log10Digits (p : Nat) : Nat := ln10Of p

def iexp (x M : Nat) : Nat := Id.run do
  let l := 8
  let v := (x <<< l) / M
  let r := if v == 0 then 0 else Nat.log2 v + 1
  let t := (10 * nd M + 3 * l - 1) / (3 * l)
  let mut y := divNear x t
  let ms := M <<< r
  for i in [1:t] do y := divNear ((x : Int) * (ms + y)) (ms * (t - i))
  for k in [0:r] do
    let ms := M <<< (r - 1 - k + 2)
    y := divNear (y * (y + ms)) ms
  return (M + y).toNat
/-- `exp(c * 10^e)` with `p` digits or so: coefficient and exponent. -/
def dexp (c e : Int) (p : Nat) : Nat × Int :=
  let p := p + 2
  let extra := (max 0 (e + nd c.natAbs - 1)).toNat
  let q := p + extra
  let s := e + q
  let cs : Int := if s ≥ 0 then c * p10 s.toNat else c / (p10 (-s).toNat : Int)
  let lg : Int := log10Digits q
  let quot := cs / lg
  let rm := divNear (cs % lg) (p10 extra)
  ((divNear (iexp rm.toNat (p10 p)) 1000).toNat, quot - p + 3)
def dlog (c : Nat) (e p : Int) : Int :=
  let p := p + 2
  let l := nd c
  let f := e + l - (if e + l ≥ 1 then 1 else 0)
  let d := if p > 0 then
      let k := e + p - f
      let c : Int := if k ≥ 0 then c * p10 k.toNat else divNear c (p10 (-k).toNat)
      ilog c.toNat (p10 p.toNat)
    else 0
  let t := if f == 0 then 0 else
    let extra := nd f.natAbs - 1
    if p + extra ≥ 0 then divNear (f * log10Digits (p + extra).toNat) (p10 extra) else 0
  divNear (t + d) 100
def dlog10 (c : Nat) (e p : Int) : Int :=
  let p := p + 2
  let l := nd c
  let f := e + l - (if e + l ≥ 1 then 1 else 0)
  if p > 0 then
    let M := p10 p.toNat
    let k := e + p - f
    let c : Int := if k ≥ 0 then c * p10 k.toNat else divNear c (p10 (-k).toNat)
    let d := divNear (ilog c.toNat M * M) (log10Digits p.toNat)
    divNear (f * M + d) 100
  else divNear (divNear f (p10 (-p).toNat)) 100

/-- Whether the digits after the `p` first ones settle the rounding. -/
def settled (c p : Nat) : Bool := nd c > p + 1 && c % (5 * p10 (nd c - p - 1)) != 0

partial def exp (a : Num) (x : Ctx) : S Num := do
  if a.isNan then return ← nans [a] x
  if a.isInf then return if a.neg then mk false 0 0 else a
  if a.c == 0 then return one
  let p := x.prec
  let adj := a.adj
  if p > tooBig then return ← err Malloc
  let r ← if !a.neg && adj > nd ((x.emax + 1) * 3).natAbs then pure (mk false 1 (x.emax + 1))
    else if a.neg && adj > nd ((-x.etiny + 1) * 3).natAbs then pure (mk false 1 (x.etiny - 1))
    else if !a.neg && adj < -p then pure (mk false (p10 p + 1) (-p))
    else if a.neg && adj < -p - 1 then pure (mk false (p10 (p + 1) - 1) (-p - 1))
    else
      let c : Int := if a.neg then -(a.c : Int) else a.c
      let rec go (extra : Nat) : Num := let (c', e) := dexp c a.e (p + extra); if settled c' p then mk false c' e else go (extra + 3)
      pure (go 3)
  fix r { x with round := .halfEven }

def lnBound (a : Num) : Int :=
  let adj := a.adj
  if adj ≥ 1 then nd (adj * 23 / 10).toNat - 1
  else if adj ≤ -2 then nd ((-1 - adj) * 23 / 10).toNat - 1
  else
    let o := p10 (-a.e).toNat
    if adj == 0 then nd (a.c - o) - nd a.c - 1 else a.e + nd (o - a.c) - 1
/-- Logarithm of a positive number other than 1. -/
partial def lnWith (f : Nat → Int → Int → Int) (slack : Int) (a : Num) (x : Ctx) : S Num := do
  if x.prec > tooBig then return ← err Malloc
  let rec go (places : Int) : Num :=
    let c := f a.c a.e places
    if settled c.natAbs x.prec then mk (c < 0) c.natAbs (-places) else go (places + 3)
  fix (go (x.prec - lnBound a + slack)) { x with round := .halfEven }
def ln (a : Num) (x : Ctx) : S Num := do
  if a.isNan then return ← nans [a] x
  if a.isZero then return inf true
  if a.neg then return ← err Invalid
  if a.isInf then return a
  if cmp a one == 0 then return mk false 0 0
  lnWith dlog 2 a x
def log10 (a : Num) (x : Ctx) : S Num := do
  if a.isNan then return ← nans [a] x
  if a.isZero then return inf true
  if a.neg then return ← err Invalid
  if a.isInf then return a
  if a.c == p10 (a.n - 1) then return ← fix (ofInt a.adj) { x with round := .halfEven }
  lnWith dlog10 3 a x

/-- Power with an integer exponent. -/
def powInt (a b : Num) (s : Bool) (x : Ctx) : S Num := do
  let w := { x with prec := (x.prec + b.n + b.e + 2 + (if b.neg then 1 else 0)).toNat, round := .halfEven, clamp := false }
  let n := b.natVal
  let base ← if b.neg then div one a w else pure a
  let mut r := base
  for i in [0:Nat.log2 n] do
    r ← mul r r w
    if n >>> (Nat.log2 n - 1 - i) % 2 == 1 then r ← mul r base w
    if r.kind != .fin || (r.c == 0 && (← get) &&& Clamped != 0) then break
  r := r.withNeg s
  if r.isInf then r := mk s 1 (x.emax + 1)
  fix r x
def pow (a b : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan then return ← nans [a, b] x
  let isInt := b.isInt
  let s := a.neg && b.isOdd
  if a.isZero then
    if b.isZero then return ← err Invalid
    return if b.neg then inf s else mk s 0 0
  if a.neg && (!isInt || b.isInf) then return ← err Invalid
  let ones : S Num := do
    if x.prec > tooBig then return ← err Malloc
    return mk s (p10 (x.prec - 1)) (1 - x.prec)
  if b.isInf then
    let c := cmp a one
    if c == 0 then
      flag (Inexact ||| Rounded)
      return ← ones
    return if (c < 0) != b.neg then mk s 0 0 else inf s
  if a.isInf then return if b.isZero then mk s 1 0 else if b.neg then mk s 0 0 else inf s
  if b.isZero then return mk s 1 0
  if cmpAbs a one == 0 then
    if isInt then
      if b.neg then return mk s 1 0
      let k := b.natVal * (-a.e).toNat
      if k > x.prec - 1 then
        flag Rounded
        return ← ones
      return mk s (p10 k) (-k)
    flag (Inexact ||| Rounded)
    return ← ones
  -- certain overflow and underflow
  let ta := a.adj
  let zeta : Int := if ta > 0 then nd ta.toNat - 1 else if ta < -1 then nd (ta + 1).natAbs - 1 else
    let d := (addRaw (a.withNeg false) (negate one) maxCtx).adj
    if ta == 0 then d - 2 else d - 1
  let up := (ta < 0) == b.neg
  if (nd (if up then x.emax else x.etiny).natAbs : Int) < zeta + b.adj then
    return ← fix (mk s 1 (if up then 2 * maxEmax else x.etiny - 1)) x
  if isInt then return ← powInt a b s x
  if x.prec > tooBig then return ← err Malloc
  let w := { maxCtx with prec := max a.n x.prec + 23 }
  let (r, st) := (do exp (← mul (← ln a w) b w) w : S Num) 0
  flag (st &&& Errors ||| Inexact ||| Rounded)
  let r ← if r.isFin && cmp r one == 0 then ones else if r.isInf then pure (mk false 1 (2 * maxEmax)) else pure r
  fix r x

partial def modPow (b e m : Nat) : Nat := go (b % m) e (1 % m)
where go (b e r : Nat) : Nat := if e == 0 then r else go (b * b % m) (e / 2) (if e % 2 == 1 then r * b % m else r)
def powmod (a b m : Num) (x : Ctx) : S Num := do
  if a.isNan || b.isNan || m.isNan then return ← nans [a, b, m] x
  if !a.isInt || !b.isInt || !m.isInt || m.c == 0 || m.n + m.e > x.prec then return ← err Invalid
  let s := a.neg && b.isOdd
  if m.e > tooBig then return ← err Malloc
  let mv := m.natVal
  if b.c == 0 then
    if a.c == 0 then return ← err Invalid
    return mk s (if mv == 1 then 0 else 1) 0
  if b.neg then return ← err Invalid
  if a.c == 0 then return mk s 0 0
  let v := if a.e ≥ 0 then a.c % mv * modPow 10 a.e.toNat mv % mv else a.natVal % mv
  -- the exponent is applied digit by digit when it ends with many zeros
  let mut v := v
  let mut bn : Num := b
  if b.e > 0 then
    if b.e > 100000000 then return ← err Malloc
    for _ in [0:b.e.toNat] do v := modPow v 10 mv
    bn := { b with e := 0 }
  return mk s (modPow v bn.natVal mv) 0

-- ============================================================
-- Text
-- ============================================================

/-- `caps`: letter of the exponent; `eng`: multiples of three. -/
def toText (a : Num) (caps : Bool := true) (eng : Bool := false) : String :=
  let sg := if a.neg then "-" else ""
  match a.kind with
  | .inf => sg ++ "Infinity"
  | .qnan => sg ++ "NaN" ++ (if a.n == 0 then "" else natText a.c)
  | .snan => sg ++ "sNaN" ++ (if a.n == 0 then "" else natText a.c)
  | .fin =>
    let left := a.e + a.n
    let dot := if a.e ≤ 0 && left > -6 then left else if !eng then 1 else if a.c == 0 then (left + 1) % 3 - 1 else (left - 1) % 3 + 1
    sg ++ point (natText a.c) a.n dot ++ (if left == dot then "" else (if caps then "E" else "e") ++ (if left > dot then "+" else "") ++ toString (left - dot))
where
  point (s : String) (n : Nat) (dot : Int) : String :=
    if dot ≤ 0 then "0." ++ rep '0' (-dot).toNat ++ s
    else if dot ≥ n then s ++ rep '0' (dot - n).toNat
    else let k := dot.toNat; let l := s.toList; String.ofList (l.take k) ++ "." ++ String.ofList (l.drop k)

/-- Number written in ASCII; `none` for a wrong syntax. -/
def ofText? (s : String) : Option Num := do
  let l := s.toList
  let (neg, l) := match l with | '-' :: r => (true, r) | '+' :: r => (false, r) | _ => (false, l)
  let low (n : Nat) : String := (String.ofList (l.take n)).toLower
  let pay (kind : Kind) (l : List Char) : Option Num := do
    if !l.all Char.isDigit then none
    let l := l.dropWhile (· == '0')
    return { kind, neg, c := num l, n := l.length }
  if low 3 == "nan" then return ← pay .qnan (l.drop 3)
  if low 4 == "snan" then return ← pay .snan (l.drop 4)
  if low 3 == "inf" then
    let r := (String.ofList (l.drop 3)).toLower
    if r == "" || r == "inity" then return inf neg else none
  let (ip, r) := l.span Char.isDigit
  let (fp, r) := match r with | '.' :: r => r.span Char.isDigit | _ => ([], r)
  if ip.isEmpty && fp.isEmpty then none
  let e ← match r with
    | [] => some (0 : Int)
    | c :: r =>
      if c != 'e' && c != 'E' then none
      let (en, r) := match r with | '-' :: r => (true, r) | '+' :: r => (false, r) | _ => (false, r)
      if r.isEmpty || !r.all Char.isDigit then none
      let n : Int := num r
      some (if en then -n else n)
  -- exponents out of reach are cut as in libmpdec
  let lim : Int := 9223372036854775807
  let e := max (-lim) (min lim e)
  let e := max (1 - lim) (min (2 * maxEmax + 1) (e - fp.length))
  let c := num (ip ++ fp)
  return mk neg c e
where
  num (l : List Char) : Nat :=
    if l.length < 19 then (l.foldl (fun (r : UInt64) c => r * 10 + (c.toNat - 48).toUInt64) 0).toNat
    else natOfDigits 10 ((l.map fun c => c.toNat - 48).toArray)
def ofStr (s : String) (x : Ctx) : S Num := do
  let some a := ofText? s | err ConvSyntax
  if a.isNan && a.n > (if x.clamp then x.prec - 1 else x.prec) then return ← err ConvSyntax
  fix a x

def className (a : Num) (x : Ctx) : String :=
  match a.kind with
  | .snan => "sNaN"
  | .qnan => "NaN"
  | .inf => if a.neg then "-Infinity" else "+Infinity"
  | .fin => (if a.neg then "-" else "+") ++ (if a.c == 0 then "Zero" else if a.adj < x.emin then "Subnormal" else "Normal")

/-- Hash of a number that is not a NaN, as for the other numbers. -/
def hash (a : Num) : Int :=
  let p := 2305843009213693951
  let h : Int := if a.isInf then 314159 else (a.c % p * modPow (if a.e ≥ 0 then 10 else 2075258708292324556) a.e.natAbs p % p : Nat)
  let h := if a.neg then -h else h
  if h == -1 then -2 else h

-- ============================================================
-- Format
-- ============================================================

structure Spec where
  fill : Char := ' '
  align : Char := '>'
  zero : Bool := false
  sign : Char := '-'
  width : Nat := 0
  dot : String := ""
  sep : String := ""
  grouping : List Nat := []
  prec : Option Nat := none
  type : Char := 'G'
  locale : Bool := false

def parseSpec? (s : String) (caps : Bool) : Option Spec := do
  let isAl (c : Char) : Bool := c == '<' || c == '>' || c == '=' || c == '^'
  let mut sp : Spec := { type := if caps then 'G' else 'g' }
  let mut l := s.toList
  let mut al := false
  match l with
  | f :: a :: r => if isAl a then sp := { sp with fill := f, align := a }; al := true; l := r
  | _ => pure ()
  if !al then
    if let a :: r := l then if isAl a then sp := { sp with align := a }; al := true; l := r
  if let c :: r := l then if c == '+' || c == '-' || c == ' ' then sp := { sp with sign := c }; l := r
  if let '0' :: r := l then
    if al then none
    sp := { sp with zero := true, fill := '0' }
    l := r
  let num (l : List Char) : Option (Nat × List Char) := do
    let (d, r) := l.span Char.isDigit
    let n := natOfDigits 10 ((d.map fun c => c.toNat - 48).toArray)
    if n > 9223372036854775807 then none else some (n, r)
  if let c :: _ := l then
    if c.isDigit then
      if c == '0' then none
      let (n, r) ← num l
      sp := { sp with width := n }
      l := r
  if let ',' :: r := l then
    sp := { sp with dot := ".", sep := ",", grouping := [3, 3] }
    l := r
  if let '.' :: r := l then
    if !(r.head?.any Char.isDigit) then none
    let (n, r) ← num r
    sp := { sp with prec := some n }
    l := r
  match l with
  | [] => some sp
  | [c] =>
    if "EeFfGg%".toList.contains c then some { sp with type := c }
    else if c == 'n' || c == 'N' then
      if sp.sep != "" then none
      some { sp with type := if c == 'N' then 'G' else 'g', locale := true }
    else none
  | _ => none

/-- Integer digits with separators, padded with zeros to `width` characters. -/
def group (sp : Spec) (ip tail : String) (signs : Nat) : String := Id.run do
  let mut out : List Char := (if tail.isEmpty then "" else tail).toList
  let mut src := ip.toList.reverse
  let mut g := sp.grouping
  let size := g.headD 0
  let mut take := size
  let mut len := out.length
  let mut pad := false
  repeat
    let cur := g.headD 0
    if cur == 0 || cur == 127 || take > src.length then take := src.length
    out := (src.take take).foldl (fun o c => c :: o) out
    len := len + take
    src := src.drop take
    if src.isEmpty then
      if sp.zero && len + signs < sp.width then
        src := List.replicate (sp.width - (len + signs)) '0'
        take := cur - take
        pad := true
        continue
      break
    if sp.sep != "" then
      if pad && src.length > 1 then src := src.drop 1
      out := sp.sep.toList ++ out
      len := len + sp.sep.length
    if g.length > 1 && g[1]! != 0 then g := g.drop 1
    take := g.headD 0
  return String.ofList out

/-- `none` when the result would exceed the limits. -/
def format (a : Num) (sp : Spec) (x : Ctx) : Option String := do
  if sp.width > maxPrec then none
  let up := sp.type.isUpper
  let ty := sp.type.toLower
  let mut sp := sp
  let mut a := a
  let mut body := ""
  let sg := if a.neg then "-" else if sp.sign == ' ' then " " else if sp.sign == '+' then "+" else ""
  if a.kind != .fin then
    if sp.zero then sp := { sp with zero := false, fill := ' ', align := '>' }
    body := toText (a.withNeg false) ++ (if ty == '%' then "%" else "")
  else
    if ty == '%' then a := { a with e := a.e + 2 }
    let round (a : Num) (p : Nat) : Num :=
      if a.n ≤ p then a else
        let (r, _) := rescale a (a.e + (a.n - p : Nat)) x.round
        if r.n > p then mk r.neg (r.c / 10) (r.e + 1) else r
    let fixed := ty == 'f' || ty == '%'
    let mut dot : Int := 1
    if let some p := sp.prec then
      if p > maxPrec then none
      if ty == 'g' then a := round a (max p 1)
      else if ty == 'e' then
        if a.c == 0 then dot := 1 - p else a := round a (p + 1)
        if a.n < p + 1 && a.c != 0 then a := { a with c := a.c * p10 (p + 1 - a.n), n := p + 1, e := a.e - (p + 1 - a.n : Nat) }
      else
        if a.c != 0 && a.n + a.e + p > tooBig then none
        a := (rescale a (-p) x.round).1
    if fixed && a.c == 0 && a.e > 0 then a := { a with e := 0 }
    let left := a.e + a.n
    let s := natText a.c
    if fixed then
      if left > tooBig then none
      body := toText.point s a.n left ++ (if ty == '%' then "%" else "")
    else
      if ty == 'g' then dot := if a.e ≤ 0 && left > -6 then left else 1
      body := toText.point s a.n dot
      if ty == 'e' || left != dot then
        body := body ++ (if up then "E" else "e") ++ (if left ≥ dot then "+" else "") ++ toString (left - dot)
    if sp.dot != "" then
      let l := body.toList
      let (ip, r) := l.span Char.isDigit
      let tail := match r with | '.' :: r => sp.dot ++ String.ofList r | _ => String.ofList r
      if r.head? == some '.' || (sp.sep != "" && !sp.grouping.isEmpty) then body := group sp (String.ofList ip) tail sg.length
  let n := body.length + sg.length
  if sp.width ≤ n then return sg ++ body
  let k := sp.width - n
  if sp.zero || sp.align == '=' then return sg ++ rep sp.fill k ++ body
  match sp.align with
  | '<' => return sg ++ body ++ rep sp.fill k
  | '^' => return rep sp.fill (k / 2) ++ sg ++ body ++ rep sp.fill (k - k / 2)
  | _ => return rep sp.fill k ++ sg ++ body

end LeanPython.VM.Dec
