/- Exact conversions between numbers and text, using arbitrary-precision integers. -/
import LeanPython.VM.Value
import LeanPython.VM.Unicode
set_option autoImplicit false

namespace LeanPython.VM

/-- `a <<< n`. The runtime of Lean ends the process where `n` does not fit in 32 bits. -/
def shlN (a n : Nat) : Nat := if n ≤ 0xFFFFFFFF then a <<< n else shlN a (n - 0xFFFFFFFF) <<< 0xFFFFFFFF
termination_by n
theorem shlN_eq (a n : Nat) : shlN a n = a <<< n := by
  fun_induction shlN a n with
  | case1 => rfl
  | case2 n h ih => rw [ih, ← Nat.shiftLeft_add]; exact congrArg (a <<< ·) (by omega)
/-- `a >>> n`, the same way. -/
def shrN (a n : Nat) : Nat := if n ≤ 0xFFFFFFFF then a >>> n else shrN (a >>> 0xFFFFFFFF) (n - 0xFFFFFFFF)
termination_by n
theorem shrN_eq (a n : Nat) : shrN a n = a >>> n := by
  fun_induction shrN a n with
  | case1 => rfl
  | case2 a n h ih => rw [ih, ← Nat.shiftRight_add]; exact congrArg (a >>> ·) (by omega)
/-- `a ^ n`, the same way: by halves until `n` fits. -/
def powN (a n : Nat) : Nat := if n ≤ 0xFFFFFFFF then a ^ n else let h := powN a (n / 2); if n % 2 = 0 then h * h else h * h * a
termination_by n
theorem powN_eq (a n : Nat) : powN a n = a ^ n := by
  fun_induction powN a n with
  | case1 => rfl
  | case2 n h h' e ih => show powN a (n / 2) * powN a (n / 2) = _; rw [ih, ← Nat.pow_add]; congr 1; omega
  | case3 n h h' e ih => show powN a (n / 2) * powN a (n / 2) * a = _; rw [ih, ← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega

/-- `10 ^ (2 ^ k)`, from the largest power not above the square root of `n` down to `10 ^ 16`. -/
partial def tenPowers (n : Nat) : List Nat := go (10 ^ 16) []
where
  go (p : Nat) (acc : List Nat) : List Nat := if p > n then acc else go (p * p) (p :: acc)

/-- Text of a number below `10 ^ 16`, with leading zeros. -/
def digits16 (n : Nat) : String := let t := toString n.toUInt64; "0000000000000000".toRawSubstring.take (16 - t.utf8ByteSize) |>.toString |> (· ++ t)

/-- Decimal text, by halves for big numbers. -/
partial def natText (n : Nat) : String :=
  if n < 0x10000000000000000 then toString n.toUInt64 else
  let rec full (n : Nat) (ps : List Nat) (out : String) : String :=
    match ps with
    | [] => out ++ digits16 n
    | p :: ps => full (n % p) ps (full (n / p) ps out)
  let rec top (n : Nat) (ps : List Nat) : String :=
    match ps with
    | [] => toString n.toUInt64
    | p :: ps => if n < p then top n ps else full (n % p) ps (top (n / p) ps)
  top n (tenPowers n)
def intStr (n : Int) : String := if n < 0 then "-" ++ natText n.natAbs else natText n.natAbs

def natDigits (n : Nat) : Nat := (natText n).utf8ByteSize

/-- `num/den` rounded half-to-even. -/
def divRound (num den : Nat) : Nat :=
  let q := num / den
  let r := num % den
  if 2 * r > den || (2 * r == den && q % 2 == 1) then q + 1 else q

/-- Numerator and denominator of |f|. -/
def floatRatio (f : Float) : Nat × Nat :=
  let (_, m, e) := floatParts f
  if e ≥ 0 then (m <<< e.toNat, 1) else (m, 1 <<< (-e).toNat)

/-- Decimal exponent `e` with 10^e ≤ num/den < 10^(e+1), for num > 0. -/
def decExp (num den : Nat) : Int := Id.run do
  let mut e : Int := (natDigits num : Int) - natDigits den
  let ge (e : Int) : Bool := if e ≥ 0 then num ≥ den * 10 ^ e.toNat else num * 10 ^ (-e).toNat ≥ den
  while !ge e do e := e - 1
  while ge (e + 1) do e := e + 1
  return e

/-- `n` significant digits of num/den and the decimal exponent of the first one. -/
def sigDigits (num den n : Nat) : Nat × Int :=
  if num == 0 then (0, 0) else
  let e := decExp num den
  let s : Int := (n : Int) - 1 - e
  let q := if s ≥ 0 then divRound (num * 10 ^ s.toNat) den else divRound num (den * 10 ^ (-s).toNat)
  if q ≥ 10 ^ n then (q / 10, e + 1) else (q, e)

/-- Correctly rounded `num/den` as a float. -/
def ratToFloat (neg : Bool) (num den : Nat) : Float :=
  if num == 0 then (if neg then -0.0 else 0.0) else Id.run do
  -- a conversion or a division of numbers that floats hold exactly is rounded correctly
  if den == 1 && num < 0x10000000000000000 then
    let f := (UInt64.ofNat num).toFloat
    return if neg then -f else f
  if num < 0x20000000000000 && den < 0x20000000000000 then
    let f := (UInt64.ofNat num).toFloat / (UInt64.ofNat den).toFloat
    return if neg then -f else f
  let sign : UInt64 := if neg then 0x8000000000000000 else 0
  let mut e : Int := (Nat.log2 num : Int) - Nat.log2 den - 52
  let scaled (e : Int) : Nat × Nat := if e ≥ 0 then (num, shlN den e.toNat) else (shlN num (-e).toNat, den)
  let (n, d) := scaled e
  if n / d < 0x10000000000000 then e := e - 1
  if e < -1074 then e := -1074
  let (n, d) := scaled e
  let mut m := divRound n d
  if m ≥ 0x20000000000000 then
    m := m / 2
    e := e + 1
  if m < 0x10000000000000 then return Float.ofBits (sign ||| UInt64.ofNat m)
  let be := e + 1075
  if be ≥ 0x7FF then return Float.ofBits (sign ||| 0x7FF0000000000000)
  return Float.ofBits (sign ||| (UInt64.ofNat be.toNat <<< 52) ||| UInt64.ofNat (m &&& 0xFFFFFFFFFFFFF))

def intToFloat (n : Int) : Float := ratToFloat (n < 0) n.natAbs 1

/-- The C library prints and reads numbers exactly; its "C" locale is asked for, whatever `setlocale` has chosen. -/
@[extern c inline "({ extern int snprintf(char*, size_t, const char*, ...); extern double strtod_l(const char*, char**, void*); extern void* newlocale(int, const char*, void*); \
  static void* loc_; if (!loc_) loc_ = newlocale(0x1fbf, \"C\", (void*)0); double f_ = #1; char b_[48], t_[48]; uint64_t q_ = 0, w_; __builtin_memcpy(&w_, &f_, 8); int two_ = !(w_ << 12); /* the floats below a power of two are nearer than those above */  long e_ = 0; unsigned n_ = 0; \
  for (int p_ = f_ < 1e-290 ? 1 : 15; p_ <= 17; p_++) { snprintf(b_, 48, \"%.*e\", p_ - 1, f_); int i_ = 0, j_ = 0; q_ = 0; n_ = p_; \
    for (; b_[i_] && b_[i_] != 'e'; i_++) { if (b_[i_] >= '0' && b_[i_] <= '9') { q_ = q_ * 10 + (b_[i_] - '0'); t_[j_++] = b_[i_]; } else if (j_ == 1 && t_[j_ - 1] != '.') t_[j_++] = '.'; } \
    int k_ = i_; while ((t_[j_++] = b_[k_++])) {} e_ = 0; int g_ = b_[i_ + 1] == '-'; for (k_ = i_ + 2; b_[k_]; k_++) e_ = e_ * 10 + (b_[k_] - '0'); if (g_) e_ = -e_; \
    if (strtod_l(t_, (char**)0, loc_) == f_) break; \
    if (two_) { snprintf(t_, 48, \"%llue%ld\", (unsigned long long)q_ + 1, e_ - p_ + 1); if (strtod_l(t_, (char**)0, loc_) == f_) { q_++; uint64_t l_ = 1; for (int g2_ = 0; g2_ < p_; g2_++) l_ *= 10; if (q_ == l_) { q_ /= 10; e_++; } break; } } } \
  while (n_ > 1 && q_ % 10 == 0) { q_ /= 10; n_--; } \
  lean_object* r_ = lean_alloc_ctor(0, 2, 0); lean_object* s_ = lean_alloc_ctor(0, 2, 0); lean_ctor_set(s_, 0, lean_unsigned_to_nat(n_)); lean_ctor_set(s_, 1, lean_int64_to_int(e_)); \
  lean_ctor_set(r_, 0, lean_uint64_to_nat(q_)); lean_ctor_set(r_, 1, s_); r_; })"]
private opaque shortestPrim (f : Float) : Nat × Nat × Int
/-- Shortest digits that read back as `f` (f finite, positive): digits, how many, exponent of the first. -/
@[noinline] def shortest (f : Float) : Nat × Nat × Int := shortestPrim f

def rep (c : Char) (n : Nat) : String := repText (String.singleton c) n

/-- Fixed-point text of the integer `q` with `dec` decimals. -/
def withPoint (q dec : Nat) : String :=
  let s := toString q
  let s := if s.length ≤ dec then rep '0' (dec + 1 - s.length) ++ s else s
  if dec == 0 then s else
  let k := s.length - dec
  (s.take k).toString ++ "." ++ (s.drop k).toString

def expText (e : Int) : String :=
  (if e < 0 then "e-" else "e+") ++ (if e.natAbs < 10 then "0" else "") ++ toString e.natAbs

def digitsExp (q n : Nat) (e : Int) : String := withPoint q (n - 1) ++ expText e

/-- Sign bit, that of NaNs included (which `Float.toBits` hides). -/
@[extern c inline "(__builtin_signbit(#1) != 0)"] opaque isNegF (f : Float) : Bool

def floatRepr (f : Float) : String :=
  if f.isNaN then "nan" else if f.isInf then (if f > 0 then "inf" else "-inf") else
  let sgn := if isNegF f then "-" else ""
  if f == 0 then sgn ++ "0.0" else
  let (q, n, e) := shortest f.abs
  sgn ++ (if e ≥ 16 || e < -4 then digitsExp q n e
  else if e ≥ (n : Int) - 1 then natText (q * 10 ^ (e.toNat + 1 - n)) ++ ".0"
  else withPoint q ((n : Int) - 1 - e).toNat)

@[extern c inline "({ extern int snprintf(char*, size_t, const char*, ...); extern void* newlocale(int, const char*, void*); extern void* uselocale(void*); \
  static void* loc_; if (!loc_) loc_ = newlocale(0x1fbf, \"C\", (void*)0); char b_[512]; char m_[8] = \"%.*f\"; m_[3] = (char)#2; void* o_ = uselocale(loc_); snprintf(b_, 512, m_, (int)#3, #1); uselocale(o_); lean_mk_string(b_); })"]
private opaque printfPrim (f : Float) (ty : UInt8) (prec : UInt32) : String
/-- `%g` without the zeros after the point that the C library of macOS leaves when a half is rounded to them: `1.50e+03` for `%.3g` of 1505. -/
def noZeros (t : String) : String :=
  match t.splitOn "e" with
  | [m, e] => if m.contains '.' then ((m.dropEndWhile (· == '0')).dropEndWhile (· == '.')).toString ++ "e" ++ e else t
  | _ => t

/-- `%.{prec}{ty}` of the C library, exact, for a finite float and at most 100 decimals. -/
@[noinline] def printf (f : Float) (ty : UInt8) (prec : UInt32) : String :=
  let t := printfPrim f ty prec
  if System.Platform.isOSX && ty == 'g'.val.toUInt8 then noZeros t else t

/-- Digits of `f` in the manner of C Python's `format_float_short`: negative?, then the text without sign.
`ty` is one of `e`, `f`, `g`, `r`. -/
def fmtShort (f : Float) (ty : Char) (prec : Nat) (alt addDot : Bool := false) : String × Bool :=
  if f.isNaN then ("nan", false) else if f.isInf then ("inf", false) else
  if !alt && !addDot && prec ≤ 100 && (ty == 'f' || ty == 'e' || ty == 'g') then
    let t := printf f.abs ty.val.toUInt8 prec.toUInt32
    (t, f == 0 || (ty == 'f' && f.abs < 1 && t.all fun (c : Char) => c == '0' || c == '.')) else
  let (num, den) := floatRatio f
  -- no double has more digits
  let most := min prec 1100
  let (digits, decpt) : String × Int :=
    if num == 0 then ("0", 1) else
    match ty with
    | 'r' => let (q, _, e) := shortest f.abs; (toString q, e + 1)
    | 'f' =>
      let q := divRound (num * 10 ^ most) den
      if q == 0 then ("", -prec) else let t := toString q; (t, (t.length : Int) - most)
    | 'e' => let (q, e) := sigDigits num den (most + 1); (toString q, e + 1)
    | _ => let (q, e) := sigDigits num den (max most 1); (toString q, e + 1)
  let digits := String.ofList (digits.toList.reverse.dropWhile (· == '0')).reverse
  let isZero := digits.isEmpty
  let prec : Int := if ty == 'g' then max prec 1 else prec
  let len : Int := digits.length
  let (useExp, vend) : Bool × Int := match ty with
    | 'e' => (true, prec + 1)
    | 'f' => (false, decpt + prec)
    | 'g' => (decpt ≤ -4 || decpt > prec - (if addDot then 1 else 0), if alt then prec else len)
    | _ => (decpt ≤ -4 || decpt > 16, len)
  let ex := decpt - 1
  let decpt := if useExp then 1 else decpt
  let vstart : Int := if decpt ≤ 0 then decpt - 1 else 0
  let vend := if !useExp && addDot then max vend (decpt + 1) else max vend decpt
  -- the virtual digits from vstart to vend, with the point at decpt
  let lead := rep '0' (-vstart).toNat
  let ds := lead ++ digits ++ rep '0' (vend - max len 0).toNat
  let k := (decpt - vstart).toNat
  let ip := (ds.take k).toString
  let fp := ((ds.drop k).toString.take (vend - decpt).toNat).toString
  (ip ++ (if fp.isEmpty then (if alt then "." else "") else "." ++ fp) ++ (if useExp then expText ex else ""), isZero)

/-- Unsigned body of `%.{prec}{ty}` for `ty` in `f`, `e`, `g`. -/
def fmtFloatBody (f : Float) (ty : Char) (prec : Nat) (alt : Bool) : String := (fmtShort f ty prec alt).1

def digitChar (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
/-- Digits of `n` in base `b`, by halves for big numbers. -/
partial def natBase (n b : Nat) : String :=
  if b == 16 then let s := hexStr (putNat n (n.log2 / 8 + 1) true .empty); if n.log2 % 8 < 4 then String.Pos.Raw.extract s ⟨1⟩ ⟨s.utf8ByteSize⟩ else s else
  if b == 10 then natText n else
  let small (n : Nat) := String.ofList (Nat.toDigits b n)
  if n.log2 < 512 then small n else
  let bits := if b == 16 then 4 else if b == 8 then 3 else if b == 2 then 1 else 0
  -- exactly 2^k digits
  let rec go (n k : Nat) : String :=
    if k ≤ 5 then let t := small n; "".pushn '0' (2 ^ k - t.length) ++ t
    else if bits > 0 then let h := bits * 2 ^ (k - 1); go (shrN n h) (k - 1) ++ go (n % shlN 1 h) (k - 1)
    else let p := b ^ (2 ^ (k - 1)); go (n / p) (k - 1) ++ go (n % p) (k - 1)
  let k := (n.log2 / (if bits > 0 then bits else b.log2) + 1).log2 + 1
  ((go n k).dropWhile (· == '0')).toString

def digitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 55) else none

def isSpace (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13) || (28 ≤ c.toNat && c.toNat ≤ 31) || c.toNat == 0x85 || c.toNat == 0xA0
  || (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) || c.toNat == 0x1680 || c.toNat == 0x202F || c.toNat == 0x205F || c.toNat == 0x2028 || c.toNat == 0x2029 || c.toNat == 0x3000

def stripBy (p : Char → Bool) (s : String) : String :=
  String.ofList ((s.toList.dropWhile p).reverse.dropWhile p).reverse

/-- Value of digits in base `b`, by halves when there are many. -/
partial def natOfDigits (b : Nat) (a : Array Nat) : Nat :=
  let rec go (lo hi : Nat) : Nat × Nat :=
    if hi - lo ≤ 32 then Id.run do
      let mut n := 0
      let mut p := 1
      for i in [lo:hi] do
        n := n * b + a.getD i 0
        p := p * b
      return (n, p)
    else
      let m := (lo + hi) / 2
      let (x, p) := go lo m
      let (y, q) := go m hi
      (x * q + y, p * q)
  (go 0 a.size).1

/-- ASCII form of a decimal digit of any script. -/
def asciiDigit (c : Char) : Char :=
  if c.toNat < 128 then c else match Uni.decimal? c.toNat with | some d => Char.ofNat (48 + d) | none => c

/-- Sign, base and digits of `int(s, base)`; base 0 follows literal prefixes. -/
def intDigits? (s : String) (base : Nat) : Option (Bool × Nat × Array Nat) := do
  let l := (stripBy isSpace s).toList
  let (neg, l) := match l with | '-' :: r => (true, r) | '+' :: r => (false, r) | _ => (false, l)
  let pre (b : Nat) (r : List Char) := if base == 0 || base == b then some (b, r) else none
  let (b, r) := (match l with
    | '0' :: c :: r => match c.toLower with
      | 'x' => pre 16 r | 'o' => pre 8 r | 'b' => pre 2 r | _ => none
    | _ => none).getD (0, l)
  let r := if b == 0 then r else match r with | '_' :: r => r | r => r
  let b' := if b == 0 then (if base == 0 then 10 else base) else b
  if r.isEmpty then none
  let rec go : List Char → Array Nat → Bool → Option (Array Nat)
    | [], acc, ok => if ok then some acc else none
    | '_' :: r, acc, ok => if ok then go r acc false else none
    | c :: r, acc, _ => do let d ← digitVal (asciiDigit c); if d < b' then go r (acc.push d) true else none
  let ds ← go r #[] false
  -- base 0 refuses leading zeros, as in source code
  if base == 0 && b == 0 && ds.size > 1 && ds[0]! == 0 && ds.any (· != 0) then none
  return (neg, b', ds)

/-- Python's `int(s, base)`; base 0 follows literal prefixes. -/
def parseInt? (s : String) (base : Nat) : Option Int := do
  if base == 10 then if let some n := plainNat? s then return n
  let (neg, b, ds) ← intDigits? s base
  let n := natOfDigits b ds
  return if neg then -(n : Int) else n

/-- The positive NaN. -/
def nanF : Float := let x := Float.ofBits 0x7FF8000000000000; if isNegF x then -x else x

/-- Decimal number at the start of `l` with the rest of the text (no spaces, no underscores). -/
def floatPrefix (l : List Char) : Option (Float × List Char) := do
  let (neg, l) := match l with | '-' :: r => (true, r) | '+' :: r => (false, r) | _ => (false, l)
  let word (w : String) : Option (List Char) :=
    if (l.take w.length).map Char.toLower == w.toList then some (l.drop w.length) else none
  if let some r := (word "infinity").orElse fun _ => word "inf" then return (if neg then -(1.0 / 0.0) else 1.0 / 0.0, r)
  if let some r := word "nan" then return (if neg then -nanF else nanF, r)
  let digs (l : List Char) := l.span Char.isDigit
  let (ip, r) := digs l
  let (fp, r) := match r with | '.' :: r => digs r | _ => ([], r)
  if ip.isEmpty && fp.isEmpty then none
  let (ex, r) : Int × List Char := match r with
    | c :: q =>
      if c == 'e' || c == 'E' then
        let (sg, q) := match q with | '-' :: q => (true, q) | '+' :: q => (false, q) | _ => (false, q)
        let (d, q) := digs q
        if d.isEmpty then (0, r) else
        let n : Int := natOfDigits 10 (d.toArray.map fun c => c.toNat - 48)
        (if sg then -n else n, q)
      else (0, r)
    | _ => (0, r)
  let m := natOfDigits 10 ((ip ++ fp).toArray.map fun c => c.toNat - 48)
  let e : Int := ex - fp.length
  let sg (f : Float) := if neg then -f else f
  if m == 0 then return (sg 0.0, r)
  let nd : Int := natDigits m
  if e + nd > 400 then return (sg (1.0 / 0.0), r)
  if e + nd < -400 then return (sg 0.0, r)
  return (if e ≥ 0 then ratToFloat neg (m * 10 ^ e.toNat) 1 else ratToFloat neg m (10 ^ (-e).toNat), r)

/-- Value of a text made of digits, `.`, `e` and signs alone; NaN for any other. -/
@[extern c inline "({ extern double strtod_l(const char*, char**, void*); extern void* newlocale(int, const char*, void*); static void* loc_; if (!loc_) loc_ = newlocale(0x1fbf, \"C\", (void*)0); \
  const char* c_ = lean_string_cstr(#1); size_t n_ = lean_string_size(#1) - 1, i_ = 0; \
  while (i_ < n_ && ((c_[i_] >= '0' && c_[i_] <= '9') || c_[i_] == '.' || c_[i_] == 'e' || c_[i_] == 'E' || c_[i_] == '+' || c_[i_] == '-')) i_++; \
  double r_ = __builtin_nan(\"\"); if (n_ && i_ == n_) { char* e_; double x_ = strtod_l(c_, &e_, loc_); if (e_ == c_ + n_) r_ = x_; } r_; })"]
opaque plainFloat (s : @& String) : Float

/-- Underscores only stand between digits; the text without them. -/
def dropUnderscores (l : List Char) : Option (List Char) :=
  let rec go (prev : Char) : List Char → List Char → Option (List Char)
    | [], acc => if prev == '_' then none else some acc.reverse
    | '_' :: r, acc => if prev.isDigit then go '_' r acc else none
    | c :: r, acc => if prev == '_' && !c.isDigit then none else go c r (c :: acc)
  if l.contains '_' then go ' ' l [] else some l

def parseFloat? (s : String) : Option Float := do
  let f := plainFloat s
  if !f.isNaN then return f
  let l ← dropUnderscores ((stripBy isSpace s).toList.map asciiDigit)
  match ← floatPrefix l with
  | (f, []) => some f
  | _ => none

-- ============================================================
-- Format mini-language
-- ============================================================

structure Spec where
  fill : Char := ' '
  align : Option Char := none
  sign : Option Char := none
  /-- `z`: no negative zero. -/
  noNeg : Bool := false
  alt : Bool := false
  width : Nat := 0
  sep : Option Char := none
  /-- Digits between two separators. -/
  grp : Nat := 3
  prec : Option Nat := none
  ty : Option Char := none

/-- Format specification for a value of type `tn`, aligned like `dflt` by default. -/
def parseSpec (s tn : String) (dflt : Char) : Except String Spec := do
  let isA (c : Char) := c == '<' || c == '>' || c == '=' || c == '^'
  let num (l : List Char) : Except String (Option Nat × List Char) := do
    let (d, r) := l.span fun c => (asciiDigit c).isDigit
    if d.isEmpty then return (none, r)
    let n := natOfDigits 10 (d.toArray.map fun c => (asciiDigit c).toNat - 48)
    if n > 0x7FFFFFFFFFFFFFFF then throw "Too many decimal digits in format string"
    return (some n, r)
  let mut sp : Spec := {}
  let mut l := s.toList
  let mut filled := false
  match l with
  | f :: a :: r => if isA a then sp := { sp with fill := f, align := some a }; l := r; filled := true
                   else if isA f then sp := { sp with align := some f }; l := a :: r
  | [a] => if isA a then sp := { sp with align := some a }; l := []
  | _ => pure ()
  if let c :: r := l then if c == '+' || c == '-' || c == ' ' then sp := { sp with sign := some c }; l := r
  if let 'z' :: r := l then sp := { sp with noNeg := true }; l := r
  if let '#' :: r := l then sp := { sp with alt := true }; l := r
  if !filled then if let '0' :: r := l then
    sp := { sp with fill := '0' }
    if sp.align.isNone && dflt == '>' then sp := { sp with align := some '=' }
    l := r
  let (w, r) ← num l
  sp := { sp with width := w.getD 0 }
  l := r
  let both := "Cannot specify both ',' and '_'."
  if let ',' :: r := l then sp := { sp with sep := some ',' }; l := r
  if let '_' :: r := l then
    if sp.sep.isSome then throw both
    sp := { sp with sep := some '_' }
    l := r
  if l.head? == some ',' && sp.sep == some '_' then throw both
  if let '.' :: r := l then
    let (p, r) ← num r
    if p.isNone then throw "Format specifier missing precision"
    sp := { sp with prec := p }
    l := r
  match l with
  | [] => pure ()
  | [t] => sp := { sp with ty := some t }
  | _ => throw s!"Invalid format specifier '{s}' for object of type '{tn}'"
  if let some c := sp.sep then
    -- texts, which stand on the left, have a type of their own
    match sp.ty <|> (if dflt == '<' then some 's' else none) with
    | none => pure ()
    | some t =>
      if "defgEG%F".contains t then pure ()
      else if "boxX".contains t && c == '_' then sp := { sp with grp := 4 }
      else if t.toNat > 32 && t.toNat < 128 then throw s!"Cannot specify '{c}' with '{t}'."
      else throw s!"Cannot specify '{c}' with '\\x{natBase t.toNat 16}'."
  return sp

def unknownCode (t : Char) (tn : String) : String :=
  if t.toNat > 32 && t.toNat < 128 then s!"Unknown format code '{t}' for object of type '{tn}'"
  else s!"Unknown format code '\\x{natBase t.toNat 16}' for object of type '{tn}'"

def groupBy (c : Char) (n : Nat) (s : String) : String :=
  let k := s.length
  (s.foldl (fun (out, i) x => ((if i > 0 && (k - i) % n == 0 then out.push c else out).push x, i + 1)) ("", 0)).1

def padTo (sp : Spec) (dflt : Char) (pre body : String) : String :=
  let n := pre.length + body.length
  if n ≥ sp.width then pre ++ body else
  let k := sp.width - n
  match sp.align.getD dflt with
  | '<' => pre ++ body ++ rep sp.fill k
  | '^' => rep sp.fill (k / 2) ++ pre ++ body ++ rep sp.fill (k - k / 2)
  | '=' => pre ++ rep sp.fill k ++ body
  | _ => rep sp.fill k ++ pre ++ body

def signOf (sp : Spec) (neg : Bool) : String :=
  if neg then "-" else match sp.sign with | some '+' => "+" | some ' ' => " " | _ => ""

/-- Pad a number whose digit groups must extend through `0`-padding. -/
def padNum (sp : Spec) (pre ip tail : String) : String :=
  let ip' := match sp.sep with
    | some c =>
      let ip := if sp.fill == '0' && sp.align == some '=' then Id.run do
          -- as many digits as the separators leave room for
          let room := sp.width - pre.length - tail.length
          let k := room - room / (sp.grp + 1)
          let k := if room % (sp.grp + 1) == 0 then k + 1 else k
          return rep '0' (k - ip.length) ++ ip
        else ip
      groupBy c sp.grp ip
    | none => ip
  padTo sp '>' pre (ip' ++ tail)

/-- What `setlocale` chose for numbers: the decimal point, what stands between groups of digits, and their sizes (`lconv.grouping`). -/
structure NumLocale where
  point : String := "."
  sep : String := ""
  sizes : List Nat := []

/-- Digits in the groups of a locale, with zeros up to `width` characters: `_PyUnicode_InsertThousandsGrouping`. -/
def groupLocale (l : NumLocale) (digits : String) (width : Int) : String := Id.run do
  let mut left := digits.toList.reverse
  let mut width := width
  let mut sizes := l.sizes
  -- the last size goes on; 127 (`CHAR_MAX`) ends the groups
  let mut last := 0
  let mut out : List Char := []
  let mut first := true
  repeat
    let size := match sizes with | s :: _ => if s ≥ 127 then 0 else s | [] => last
    let all := (max (max (left.length : Int) width) 1).toNat
    let n := if size == 0 then all else min size all
    if !first then out := l.sep.toList ++ out
    out := List.replicate (n - left.length) '0' ++ (left.take n).foldl (fun o c => c :: o) out
    left := left.drop n
    width := width - n
    if size == 0 || left.isEmpty && width ≤ 0 then break
    width := width - l.sep.length
    first := false
    last := size
    sizes := sizes.tail
  return String.ofList out

/-- A number of type `n` in a locale: its sign, and its text with a point. -/
def padLocale (l : NumLocale) (sp : Spec) (pre body : String) : String :=
  let ip := (body.takeWhile Char.isDigit).toString
  let tail := (body.drop ip.length).toString
  let tail := if tail.startsWith "." then l.point ++ (tail.drop 1).toString else tail
  -- infinities and nans have no digit to group
  if ip.isEmpty then padTo sp '>' pre body else
  let zeros := sp.fill == '0' && sp.align == some '='
  padTo sp '>' pre (groupLocale l ip (if zeros then (sp.width : Int) - pre.length - tail.length else 0) ++ tail)

/-- Text of a float without sign nor padding, and whether to show a minus. -/
def floatText (sp : Spec) (f : Float) (addDot : Bool) (tn : String) : Except String (String × Bool) := do
  -- as `PyOS_double_to_string`
  if sp.prec.getD 0 > 0x7FFFFFFF - 1024 && (sp.ty.all fun c => "eEfFgGn%".contains c) then throw "precision too big"
  let neg := isNegF f && !f.isNaN
  let r (f : Float) (ty : Char) (dp : Nat) (dot : Bool := false) : String × Bool :=
    let (t, z) := fmtShort f ty (sp.prec.getD dp) sp.alt dot
    (t, neg && !(z && sp.noNeg))
  match sp.ty with
  | none => return if sp.prec.isNone then r f 'r' 0 addDot else r f 'g' 0 addDot
  | some 'f' => return r f 'f' 6
  | some 'F' => let (t, n) := r f 'f' 6; return (t.toUpper, n)
  | some 'e' => return r f 'e' 6
  | some 'E' => let (t, n) := r f 'e' 6; return (t.toUpper, n)
  | some 'g' | some 'n' => return r f 'g' 6
  | some 'G' => let (t, n) := r f 'g' 6; return (t.toUpper, n)
  | some '%' => let (t, n) := r (f * 100) 'f' 6; return (t ++ "%", n)
  | some c => throw (unknownCode c tn)

def fmtFloat (sp : Spec) (f : Float) (tn : String := "float") (l : NumLocale := {}) : Except String String := do
  if sp.ty == some '%' && tn == "complex" then throw (unknownCode '%' tn)
  let (body, neg) ← floatText sp f true tn
  if sp.ty == some 'n' then return padLocale l sp (signOf sp neg) body
  let ip := (body.takeWhile Char.isDigit).toString
  -- infinities and nans have no digit to group
  if ip.isEmpty then return padTo sp '>' (signOf sp neg) body
  return padNum sp (signOf sp neg) ip (body.drop ip.length).toString

def fmtInt (sp : Spec) (n : Int) (tn : String := "int") (l : NumLocale := {}) : Except String String := do
  if let some c := sp.ty then
    if "eEfFgG%".contains c then
      let f := intToFloat n
      if f.isInf then throw "\x00int too large to convert to float"
      return ← fmtFloat sp f
    if !"dnbcoxX".contains c then throw (unknownCode c tn)
  if sp.prec.isSome then throw "Precision not allowed in integer format specifier"
  if sp.noNeg then throw "Negative zero coercion (z) not allowed in integer format specifier"
  let a := n.natAbs
  if sp.ty == some 'n' then return padLocale l sp (signOf sp (n < 0)) (natText a)
  let (pre, body) ← match sp.ty with
    | none | some 'd' => pure ("", natText a)
    | some 'x' => pure ("0x", natBase a 16)
    | some 'X' => pure ("0X", (natBase a 16).toUpper)
    | some 'o' => pure ("0o", natBase a 8)
    | some 'b' => pure ("0b", natBase a 2)
    | _ =>
      if sp.sign.isSome then throw "Sign not allowed with integer format specifier 'c'"
      if sp.alt then throw "Alternate form (#) not allowed with integer format specifier 'c'"
      if n < 0 || n > 0x10FFFF then throw "\x00%c arg not in range(0x110000)"
      return padTo sp '>' "" (chrText a)
  return padNum sp (signOf sp (n < 0) ++ if sp.alt then pre else "") body ""
where
  chrText (n : Nat) : String := strN n

def fmtStr (sp : Spec) (s : String) (tn : String := "str") : Except String String := do
  match sp.ty with
  | none | some 's' => pure ()
  | some c => throw (unknownCode c tn)
  match sp.sign with
  | some ' ' => throw "Space not allowed in string format specifier"
  | some _ => throw "Sign not allowed in string format specifier"
  | none => pure ()
  if sp.noNeg then throw "Negative zero coercion (z) not allowed in string format specifier"
  if sp.alt then throw "Alternate form (#) not allowed in string format specifier"
  if sp.align == some '=' then throw "'=' alignment not allowed in string format specifier"
  -- the text itself when it is neither cut nor filled
  let t := match sp.prec with | some p => if p ≥ s.length then s else (s.take p).toString | none => s
  return if sp.width ≤ t.length then t else padTo sp '<' "" t

def fmtComplex (sp : Spec) (a b : Float) (l : NumLocale := {}) : Except String String := do
  if sp.fill == '0' then throw "Zero padding is not allowed in complex format specifier"
  if sp.align == some '=' then throw "'=' alignment flag is not allowed in complex format specifier"
  if sp.ty == some '%' then throw (unknownCode '%' "complex")
  let skipRe := sp.ty.isNone && a == 0 && !isNegF a
  let num (sp' : Spec) (f : Float) : Except String String := do
    let (t, n) ← floatText sp' f false "complex"
    if sp.ty == some 'n' then return padLocale l { sp' with width := 0 } (signOf sp' n) t
    let ip := (t.takeWhile Char.isDigit).toString
    return signOf sp' n ++ (match sp.sep with | some c => groupBy c 3 ip | none => ip) ++ (t.drop ip.length).toString
  let im ← num (if skipRe then sp else { sp with sign := some '+' }) b
  let re ← if skipRe then pure "" else num sp a
  let body := re ++ im ++ "j"
  return padTo sp '>' "" (if sp.ty.isNone && !skipRe then s!"({body})" else body)

-- ============================================================
-- repr of text
-- ============================================================

def hexPad (n w : Nat) : String := let s := natBase n 16; rep '0' (w - s.length) ++ s

def isPrintable (c : Char) : Bool :=
  let n := c.toNat
  if n < 127 then n ≥ 32 else Uni.printable n && !isReserved c

def escChar (q : Char) (ascii : Bool) (c : Char) : String :=
  if c == q || c == '\\' then "\\" ++ c.toString
  else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
  -- how lone surrogates are kept (see `surrBase`)
  else if isSurr c then "\\u" ++ hexPad (ordC c) 4
  else if isPrintable c && !(ascii && c.toNat > 126) then c.toString
  else if c.toNat < 256 then "\\x" ++ hexPad c.toNat 2
  else if c.toNat < 65536 then "\\u" ++ hexPad c.toNat 4 else "\\U" ++ hexPad c.toNat 8

def strRepr (s : String) (ascii : Bool := false) : String :=
  let q := if s.contains '\'' && !s.contains '"' then '"' else '\''
  if hasEsc s then (points s).foldl (fun acc n => acc ++ if reserved n then "\\U" ++ hexPad n 8 else escChar q ascii (chrN n)) q.toString |>.push q else
  s.foldl (fun acc c => acc ++ escChar q ascii c) q.toString |>.push q

/-- About how many bytes `repr` makes of a text, given as UTF-8, or of bytes. -/
def escapedSize (b : ByteArray) (bytes : Bool := false) : Nat :=
  b.foldl (fun n x => n + (if x < 32 || x == 127 || (bytes && x > 126) then 4 else if x == 39 || x == 92 then 2 else 1)) 3

/-- The same for a text that has other characters than ASCII, some of which are printed as they are. -/
def shownSize (s : String) : Nat :=
  s.foldl (fun n c => n + if isPrintable c then c.utf8Size + 1 else if c.toNat < 256 then 4 else if c.toNat < 65536 then 6 else 10) 3

def bytesRepr (b : ByteArray) : String :=
  let has (n : UInt8) := b.foldl (fun h x => h || x == n) false
  let q := if has 39 && !has 34 then '"' else '\''
  b.foldl (fun acc x =>
    let c := Char.ofNat x.toNat
    acc ++ (if x.toNat > 126 then "\\x" ++ hexPad x.toNat 2 else escChar q true c)) ("b" ++ q.toString) |>.push q

def complexRepr (re im : Float) : String :=
  let t (f : Float) := let r := floatRepr f; if r.endsWith ".0" then (r.dropEnd 2).toString else r
  if re == 0 && !isNegF re then t im ++ "j"
  else "(" ++ t re ++ (if isNegF im && !im.isNaN then "" else "+") ++ t im ++ "j)"

end LeanPython.VM
