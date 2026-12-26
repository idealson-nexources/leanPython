/- `math` and `cmath`. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Mod
import LeanPython.VM.Ffi
import LeanPython.VM.Hash
set_option autoImplicit false

namespace LeanPython.VM.MathMod

def inf : Float := 1.0 / 0.0
def nan : Float := Float.ofBits 0x7FF8000000000000
def pi : Float := 3.141592653589793
def ln2 : Float := 0.6931471805599453
def copysign (x y : Float) : Float := if isNegF y then -x.abs else x.abs
def domain {α : Type} : M α := valueError "math domain error"
def range {α : Type} : M α := raise "OverflowError" "math range error"

/-- `(m, e)` with `f = m * 2 ** e` and `0.5 ≤ |m| < 1`. -/
def frexp (f : Float) : Float × Int :=
  if f == 0 || f.isNaN || f.isInf then (f, 0) else
  let (neg, m, e) := floatParts f
  let b := m.log2 + 1
  (ratToFloat neg m (1 <<< b), e + b)

/-- Exact sum of `m * 2 ** e`, as such a pair. -/
def exactSum (ps : Array (Int × Int)) : Int × Int :=
  let e := ps.foldl (fun a (m, e) => if m == 0 then a else min a e) 0
  (ps.foldl (fun a (m, x) => if m == 0 then a else a + m * ((1 <<< (x - e).toNat : Nat) : Int)) 0, e)
def signed (f : Float) : Int × Int := let (n, m, e) := floatParts f; (if n then -(m : Int) else m, e)
def toF (p : Int × Int) : Float :=
  if p.2 ≥ 0 then ratToFloat (p.1 < 0) (p.1.natAbs <<< p.2.toNat) 1 else ratToFloat (p.1 < 0) p.1.natAbs (1 <<< (-p.2).toNat)

/-- Integer square root: each step doubles the number of correct bits (as in CPython). -/
partial def isqrtN (n : Nat) : Nat :=
  if n < 0x10000000000000 then n.toFloat.sqrt.toUInt64.toNat else
  let c := n.log2 / 2
  let rec go (d : Nat) : Nat :=
    -- `a` approximates the root of `n >>> 2 * (c - d)`
    if d ≤ 25 then (n >>> (2 * (c - d))).toFloat.sqrt.toUInt64.toNat else
    let e := (d + 1) / 2
    let a := go e
    (a <<< (d - e - 1)) + (n >>> (2 * c - e - d + 1)) / a
  let a := go c
  if a * a > n then a - 1 else a

/-- Correctly rounded square root of the sum of the squares of finite numbers. -/
def norm (xs : Array Float) : Float :=
  if xs.any Float.isInf then inf else if xs.any Float.isNaN then nan else
  let (s, e) := exactSum (xs.map fun x => let (m, e) := signed x; (m * m, 2 * e))
  let s := s.toNat
  if s == 0 then 0 else
  -- at least 64 bits of root, the last one set when it is not exact
  let sh := if s.log2 < 130 then 130 - s.log2 else 0
  let sh := if (e - sh) % 2 == 0 then sh else sh + 1
  let s' := s <<< sh
  let r := isqrtN s'
  let r := if r * r == s' then 2 * r else 2 * r + 1
  toF ((r : Int), (e - sh) / 2 - 1)

def natOf (v : Value) (msg : String) : M Nat := do
  let k ← index v
  if k < 0 then valueError msg
  return k.toNat

/-- Product of `lo … hi - 1`, by halves. -/
partial def prodRange (lo hi : Nat) : Nat :=
  if hi ≤ lo then 1 else if hi - lo < 8 then (List.range (hi - lo)).foldl (fun a i => a * (lo + i)) 1
  else let m := (lo + hi) / 2; prodRange lo m * prodRange m hi

def logOf (f : Float → Float) (v : Value) : M Float := do
  match (← if (v.prim matches .int _ | .bool _) then pure (some (← index v)) else pure none) with
  | some n =>
    if n ≤ 0 then domain
    let x := intToFloat n
    if x.isInf then
      let b := n.toNat.log2 + 1
      return f (ratToFloat false n.toNat (1 <<< b)) + f 2 * b.toFloat
    return f x
  | none =>
    let x ← toFloat v
    if x.isNaN then return x
    if x ≤ 0 then domain
    return f x

def powF (x y : Float) : M Float := do
  if x.isNaN then return if y == 0 then 1 else x
  if y.isNaN then return if x == 1 then 1 else y
  if x.isInf then
    let odd := !y.isInf && fmodPy y.abs 2 == 1
    if y > 0 then return if odd then x else x.abs
    if y == 0 then return 1
    return if odd then copysign 0 x else 0
  if y.isInf then
    if x.abs == 1 then return 1
    if y > 0 && x.abs > 1 then return y
    if y < 0 && x.abs < 1 then return -y
    return 0
  let r := Float.pow x y
  if r.isNaN then domain
  if r.isInf then if x == 0 then domain else range
  return r

def fmodC (x y : Float) : Float := let r := fmodPy x.abs y.abs; if isNegF x then -r else r

def remainder (x y : Float) : M Float := do
  if x.isFinite && y.isFinite then
    if y == 0 then domain
    let ax := x.abs
    let ay := y.abs
    let m := fmodPy ax ay
    let c := ay - m
    let r := if m < c then m else if m > c then -c else m - 2 * fmodPy (0.5 * (ax - m)) ay
    return if isNegF x then -r else r
  if x.isNaN then return x
  if y.isNaN then return y
  if x.isInf then domain
  return x

/-- Shewchuk's exact sum: `p` holds non-overlapping partial sums in increasing order. -/
def fsum (xs : Array Float) : M Float := do
  let mut p : FloatArray := .empty
  let mut n := 0
  let mut special : Float := 0
  let mut infs : Float := 0
  for x0 in xs do
    let mut x := x0
    let mut i := 0
    for j in [0:n] do
      let mut y := p.get! j
      if x.abs < y.abs then (x, y) := (y, x)
      let hi := x + y
      let lo := y - (hi - x)
      if lo != 0 then
        p := p.set! i lo
        i := i + 1
      x := hi
    n := i
    if x == 0 then pure ()
    else if x.isFinite then
      p := if n < p.size then p.set! n x else p.push x
      n := n + 1
    else
      if x0.isFinite then raise "OverflowError" "intermediate overflow in fsum"
      if x0.isInf then infs := infs + x0
      special := special + x0
      n := 0
  if special != 0 then
    if infs.isNaN then valueError "-inf + inf in fsum"
    return special
  if n == 0 then return 0
  n := n - 1
  let mut hi := p.get! n
  let mut lo : Float := 0
  while n > 0 do
    let x := hi
    n := n - 1
    let y := p.get! n
    hi := x + y
    lo := y - (hi - x)
    if lo != 0 then break
  -- half-even rounding across several partial sums
  if n > 0 && ((lo < 0 && p.get! (n - 1) < 0) || (lo > 0 && p.get! (n - 1) > 0)) then
    let y := lo * 2
    let x := hi + y
    if y == x - hi then hi := x
  return hi

/-- `x * y` and what its rounding loses. -/
def dlMul (x y : Float) : Float × Float :=
  let z := x * y
  let fair (a : Float) : Bool := let a := a.abs; 1e-140 < a && a < 1e140
  if fair x && fair y then
    let split (x : Float) : Float × Float := let t := x * 134217729.0; let hi := t - (t - x); (hi, x - hi)
    let (xh, xl) := split x
    let (yh, yl) := split y
    let q := xh * yl + xl * yh
    let p := xh * yh
    let z := p + q
    (z, p - z + q + xl * yl)
  else if x == 0 || y == 0 then (z, 0) else if !z.isFinite then (z, nan) else
    -- as `fma(x, y, -z)`
    let (m1, e1) := signed x
    let (m2, e2) := signed y
    let (m, e) := signed z
    (z, toF (exactSum #[(m1 * m2, e1 + e2), (-m, e)]))
/-- Sum of floats with a precision about three times that of a float: high part, low part, rest. -/
structure Run where
  hi : Float := 0
  lo : Float := 0
  tiny : Float := 0
  any : Bool := false
def Run.add (r : Run) (x y : Float) : Run :=
  let sum (a b : Float) : Float × Float := let x := a + b; let z := x - a; (x, (a - (x - z)) + (b - z))
  let (ph, pl) := dlMul x y
  let (sh, sl) := sum r.hi ph
  let (r1h, r1l) := sum r.lo pl
  let (r2h, r2l) := sum r1h sl
  { hi := sh, lo := r2h, tiny := r.tiny + r1l + r2l, any := true }
def Run.total (r : Run) : Float :=
  let x := r.lo + r.hi
  let z := x - r.lo
  r.tiny + ((r.lo - (x - z)) + (r.hi - z)) + x

partial def sumprod (p q : Value) : M Value := do
  let pi ← getIter p
  let qi ← getIter q
  let mut total : Value := .int 0
  let mut run : Run := {}
  let mut flt := true
  let mut ints := true
  let small (n : Int) : Bool := -0x8000000000000000 ≤ n && n < 0x8000000000000000
  let fl (v : Value) : Option Float := match v with
    | .float x => some x
    | .int n => let x := intToFloat n; if x.isInf then none else some x
    | .bool b => some (if b then 1 else 0)
    | _ => none
  repeat
    let a ← next? pi
    let b ← next? qi
    if a.isSome != b.isSome then valueError "Inputs are not the same length"
    if let (some x, some y) := (a, b) then
      if ints then
        if let (.int u, .int w) := (x, y) then
          if small u && small w && small (u * w) then
            total ← binop .add total (.int (u * w))
            continue
        ints := false
      if flt && ((x matches .float _) || (y matches .float _)) then
        if let (some u, some w) := (fl x, fl y) then
          let r := run.add u w
          if r.hi.isFinite then
            run := r
            continue
      if flt then
        flt := false
        if run.any then total ← binop .add total (.float run.total)
        run := {}
      total ← binop .add total (← binop .mult x y)
    else
      if run.any then total ← binop .add total (.float run.total)
      break
  return total

-- `m_tgamma` and `m_lgamma` of `mathmodule.c`: CPython has its own, and does not ask the library of the system
def lanczosNum : List Float := [23531376880.410759688572007674451636754734846804940, 42919803642.649098768957899047001988850926355848959,
  35711959237.355668049440185451547166705960488635843, 17921034426.037209699919755754458931112671403265390,
  6039542586.3520280050642916443072979210699388420708, 1439720407.3117216736632230727949123939715485786372,
  248874557.86205415651146038641322942321632125127801, 31426415.585400194380614231628318205362874684987640,
  2876370.6289353724412254090516208496135991145378768, 186056.26539522349504029498971604569928220784236328,
  8071.6720023658162106380029022722506138218516325024, 210.82427775157934587250973392071336271166969580291,
  2.5066282746310002701649081771338373386264310793408]
def lanczosDen : List Float := [0, 39916800, 120543840, 150917976, 105258076, 45995730, 13339535, 2637558, 357423, 32670, 1925, 66, 1]
def lanczosSum (x : Float) : Float :=
  if x < 5 then lanczosNum.foldr (fun c a => a * x + c) 0 / lanczosDen.foldr (fun c a => a * x + c) 0
  else lanczosNum.foldl (fun a c => a / x + c) 0 / lanczosDen.foldl (fun a c => a / x + c) 0
def lanczosG : Float := 6.024680040776729583740234375
def lanczosGHalf : Float := 5.524680040776729583740234375
/-- `sin (pi * x)` for a finite `x`. -/
def sinPi (x : Float) : Float :=
  let a := x.abs
  let y := a - 2 * (a / 2).floor
  let r := match (2 * y).round.toUInt64.toNat with
    | 0 => (pi * y).sin
    | 1 => (pi * (y - 0.5)).cos
    | 2 => (pi * (1 - y)).sin
    | 3 => -(pi * (y - 1.5)).cos
    | _ => (pi * (y - 2)).sin
  if x < 0 then -r else r
/-- For a finite `x` that is not a pole. -/
def gamma (x : Float) : Float :=
  let a := x.abs
  if a < 1e-20 then 1 / x
  else if a > 200 then if x < 0 then 0 / sinPi x else 1 / 0
  else
    let y := a + lanczosGHalf
    let z := if a > lanczosGHalf then (y - a) - lanczosGHalf else (y - lanczosGHalf) - a
    let z := z * lanczosG / y
    if x < 0 then
      let r := -pi / sinPi a / a * y.exp / lanczosSum a
      let r := r - z * r
      if a < 140 then r / y.pow (a - 0.5) else
        let s := y.pow (a / 2 - 0.25)
        r / s / s
    else
      let r := lanczosSum a / y.exp
      let r := r + z * r
      if a < 140 then r * y.pow (a - 0.5) else
        let s := y.pow (a / 2 - 0.25)
        r * s * s
/-- For a finite `x` that is neither a pole, 1 nor 2. -/
def lgamma (x : Float) : Float :=
  let a := x.abs
  if a < 1e-20 then -a.log else
  let r := (lanczosSum a).log - lanczosG
  let r := r + (a - 0.5) * ((a + lanczosG - 0.5).log - 1)
  if x < 0 then 1.144729885849400174143427351353058711647 - (sinPi a).abs.log - a.log - r else r

def initMath : BaseIO Unit := do
  let f1 (n : String) (f : Float → BaseIO Float) (over : Bool := false) : BaseIO (String × Value) := fnS "math" n "x, /" fun a => do
    let x ← toFloat a[0]!
    let r ← f x
    if r.isNaN && !x.isNaN then domain
    if r.isInf && x.isFinite then if over then range else domain
    return .float r
  let p (f : Float → Float) (x : Float) : BaseIO Float := return f x
  let lib (n : String) (x : Float) : BaseIO Float := Ffi.math2 n x
  let round (n sp : String) (f : Float → Float) := fnS "math" n "x, /" fun a => do
    match a[0]! with
    | .float x => return .int (← floatToInt (f x))
    | v => match ← special v sp with
      | some g =>
        let v' ← oneMore v
        let r ← call g #[v]
        held v'
        return r
      | none =>
        if n == "trunc" then typeError s!"type {← typeName v} doesn't define __trunc__ method"
        return .int (← floatToInt (f (← toFloat v)))
  let varFold (n : String) (f : Array Value → M Value) := do
    let v ← fnV n fun a kw => do
      if !kw.isEmpty then typeError s!"math.{n}() takes no keyword arguments"
      f a
    pure (n, v)
  defMod "math" do return [("pi", .float pi), ("e", .float 2.718281828459045), ("tau", .float 6.283185307179586), ("inf", .float inf), ("nan", .float nan),
    ← f1 "sqrt" (p Float.sqrt), ← f1 "cbrt" (p Float.cbrt), ← f1 "exp" (p Float.exp) true, ← f1 "exp2" (p Float.exp2) true,
    ← f1 "expm1" (lib "expm1") true, ← f1 "log1p" (fun x => if x == 0 then pure x else lib "log1p" x), ← f1 "sin" (p Float.sin), ← f1 "cos" (p Float.cos),
    ← f1 "tan" (p Float.tan), ← f1 "asin" (p Float.asin), ← f1 "acos" (p Float.acos), ← f1 "atan" (p Float.atan), ← f1 "sinh" (p Float.sinh) true,
    ← f1 "cosh" (p Float.cosh) true, ← f1 "tanh" (p Float.tanh), ← f1 "asinh" (p Float.asinh), ← f1 "acosh" (p Float.acosh), ← f1 "atanh" (p Float.atanh),
    ← f1 "fabs" (p Float.abs), ← f1 "erf" (lib "erf"), ← f1 "erfc" (lib "erfc"),
    ← fnS "math" "gamma" "x, /" fun a => do
      let x ← toFloat a[0]!
      if x.isNaN || x == inf then return .float x
      if x.isInf || x == 0 || (x < 0 && x == x.floor) then domain
      -- exact for small integers
      if x == x.floor && x ≤ 23 then return .float (intToFloat (prodRange 1 x.toUInt64.toNat))
      let r := gamma x
      if r.isInf then range
      return .float r,
    ← fnS "math" "lgamma" "x, /" fun a => do
      let x ← toFloat a[0]!
      if x.isNaN then return .float x
      if x.isInf then return .float inf
      if x == x.floor && x ≤ 2 then if x ≤ 0 then domain else return .float 0
      let r := lgamma x
      if r.isInf then range
      return .float r,
    ← fnS "math" "degrees" "x, /" fun a => return .float ((← toFloat a[0]!) * (180 / pi)),
    ← fnS "math" "radians" "x, /" fun a => return .float ((← toFloat a[0]!) * (pi / 180)),
    ← round "floor" "__floor__" Float.floor, ← round "ceil" "__ceil__" Float.ceil, ← round "trunc" "__trunc__" fun x => if x < 0 then x.ceil else x.floor,
    ← nat "log" 1 2 fun a => do
      let x ← logOf Float.log a[0]!
      match a[1]? with
      | none => return .float x
      | some b => binop .div (.float x) (.float (← logOf Float.log b)),
    ← fnS "math" "log2" "x, /" fun a => return .float (← logOf Float.log2 a[0]!),
    ← fnS "math" "log10" "x, /" fun a => return .float (← logOf Float.log10 a[0]!),
    ← fnS "math" "pow" "x, y, /" fun a => return .float (← powF (← toFloat a[0]!) (← toFloat a[1]!)),
    ← fnS "math" "atan2" "y, x, /" fun a => return .float (Float.atan2 (← toFloat a[0]!) (← toFloat a[1]!)),
    ← fnS "math" "copysign" "x, y, /" fun a => return .float (copysign (← toFloat a[0]!) (← toFloat a[1]!)),
    ← fnS "math" "fmod" "x, y, /" fun a => do
      let x ← toFloat a[0]!
      let y ← toFloat a[1]!
      if x.isNaN || y.isNaN then return .float (x + y)
      if x.isInf || y == 0 then domain
      if y.isInf then return .float x
      return .float (fmodC x y),
    ← fnS "math" "remainder" "x, y, /" fun a => return .float (← remainder (← toFloat a[0]!) (← toFloat a[1]!)),
    ← fnS "math" "modf" "x, /" fun a => do
      let x ← toFloat a[0]!
      if x.isInf then return .tuple #[.float (copysign 0 x), .float x]
      if x.isNaN then return .tuple #[.float x, .float x]
      let t := if x < 0 then x.ceil else x.floor
      return .tuple #[.float (copysign (x - t) x), .float t],
    ← fnS "math" "frexp" "x, /" fun a => do let (m, e) := frexp (← toFloat a[0]!); return .tuple #[.float m, .int e],
    ← fnS "math" "ldexp" "x, i, /" fun a => do
      let x ← toFloat a[0]!
      if !(a[1]!.prim matches .int _ | .bool _) then typeError "Expected an int as second argument to ldexp."
      let n ← index a[1]!
      let r := if x == 0 || !x.isFinite then x else ldexp x n
      if r.isInf && !x.isInf then range
      return .float r,
    ← fnS "math" "isnan" "x, /" fun a => return .bool (← toFloat a[0]!).isNaN,
    ← fnS "math" "isinf" "x, /" fun a => return .bool (← toFloat a[0]!).isInf,
    ← fnS "math" "isfinite" "x, /" fun a => return .bool (← toFloat a[0]!).isFinite,
    ← fnS "math" "isclose" "a, b, *, rel_tol=1e-09, abs_tol=0.0" fun a => do
      let x ← toFloat a[0]!
      let y ← toFloat a[1]!
      let rt ← if a[2]! matches .unbound then pure 1e-9 else toFloat a[2]!
      let at_ ← if a[3]! matches .unbound then pure 0 else toFloat a[3]!
      if rt < 0 || at_ < 0 then valueError "tolerances must be non-negative"
      if x == y then return .bool true
      if x.isInf || y.isInf then return .bool false
      let d := (y - x).abs
      return .bool (d ≤ (rt * y).abs || d ≤ (rt * x).abs || d ≤ at_),
    ← varFold "gcd" fun a => do
      -- the number itself where CPython gives it: the only one, or a long one that divides the others
      let mut (r, g) := (Value.int 0, 0)
      for x in a do
        let v ← if x matches .int _ then pure x else do pure (.int (← index x))
        let .int n := v | break
        let k := Nat.gcd g n.natAbs
        if n ≥ 0 && k == n.natAbs && (a.size == 1 || k ≥ 0x1000000000000000) then r := v
        else if k != g || k < 0x1000000000000000 then r := .int k
        g := k
      return r,
    ← varFold "lcm" fun a => do
      if h : a.size = 1 then if let .int n := a[0] then if n ≥ 0 then return a[0]
      return .int (← a.foldlM (fun g x => return Nat.lcm g (← index x).natAbs) 1),
    ← fnS "math" "isqrt" "n, /" fun a => return .int (isqrtN (← natOf a[0]! "isqrt() argument must be nonnegative")),
    ← fnS "math" "factorial" "n, /" fun a => do
      let n ← natOf a[0]! "factorial() not defined for negative values"
      if n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "factorial() argument should not exceed 9223372036854775807"
      return .int (prodRange 1 (n + 1)),
    ← fnS "math" "comb" "n, k, /" fun a => do
      let n ← index a[0]!
      let k ← index a[1]!
      if n < 0 then valueError "n must be a non-negative integer"
      if k < 0 then valueError "k must be a non-negative integer"
      if k > n then return .int 0
      let k := min k (n - k)
      if k > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "min(n - k, k) must not exceed 9223372036854775807"
      return .int (prodRange (n - k + 1).toNat (n + 1).toNat / prodRange 1 (k + 1).toNat),
    ← fnS "math" "perm" "n, k=None, /" fun a => do
      if a[1]! matches .unbound | .none then
        return .int (prodRange 1 ((← natOf a[0]! "factorial() not defined for negative values") + 1))
      let n ← index a[0]!
      let k ← index a[1]!
      if n < 0 then valueError "n must be a non-negative integer"
      if k < 0 then valueError "k must be a non-negative integer"
      if k > n then return .int 0
      if k > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "k must not exceed 9223372036854775807"
      return .int (prodRange (n - k + 1).toNat (n + 1).toNat),
    ← varFold "hypot" fun a => return .float (norm (← a.mapM toFloat)),
    ← fnS "math" "dist" "p, q, /" fun a => do
      let items (v : Value) : M (Array Value) := do if let .tuple xs := v.prim then return xs else toArr v
      let p ← items a[0]!
      let q ← items a[1]!
      if p.size != q.size then valueError "both points must have the same number of dimensions"
      let mut ds := #[]
      for h : i in [0:p.size] do ds := ds.push ((← toFloat p[i]) - (← toFloat q[i]!))
      return .float (norm ds),
    ← fnS "math" "fsum" "seq, /" fun a => do
      let it ← getIter a[0]!
      let mut xs := #[]
      repeat
        let some x ← next? it | break
        xs := xs.push (← toFloat x)
      return .float (← fsum xs),
    ← fnS "math" "sumprod" "p, q, /" fun a => sumprod a[0]! a[1]!,
    ← fnS "math" "prod" "iterable, /, *, start=1" fun a => do
      let mut r : Value := if a[1]! matches .unbound then .int 1 else a[1]!
      let it ← getIter a[0]!
      repeat
        let some x ← next? it | break
        r ← binop .mult r x
      return r,
    ← fnS "math" "nextafter" "x, y, /, *, steps=None" fun a => do
      let x ← toFloat a[0]!
      let y ← toFloat a[1]!
      let n ← if a[2]! matches .unbound | .none then pure 1 else
        let k ← index a[2]!
        if k < 0 then valueError "steps must be a non-negative integer"
        pure (min k.toNat (2 ^ 64 - 1))
      if n == 0 then return .float x
      if x.isNaN then return .float x
      if x == y then return .float y
      if y.isNaN then return .float y
      if x == y then return .float y
      -- order the numbers as integers
      let key (f : Float) : Int := let b := f.toBits; if b ≥ 0x8000000000000000 then -((b &&& 0x7FFFFFFFFFFFFFFF).toNat : Int) else b.toNat
      let kx := key x
      let ky := key y
      let r := if ky > kx then min ky (kx + n) else max ky (kx - n)
      if r == ky && (r != 0 || !(a[2]! matches .unbound | .none)) then return .float y
      return .float (Float.ofBits (if r < 0 || (r == 0 && (kx < 0 || (kx == 0 && x.toBits != 0))) then 0x8000000000000000 ||| r.natAbs.toUInt64 else r.natAbs.toUInt64)),
    ← fnS "math" "ulp" "x, /" fun a => do
      let x := (← toFloat a[0]!).abs
      if !x.isFinite then return .float x
      let y := Float.ofBits (x.toBits + 1)
      return .float (if y.isInf then x - Float.ofBits (x.toBits - 1) else y - x)]

-- ============================================================
-- cmath
-- ============================================================

structure C where
  re : Float
  im : Float
  deriving Inhabited
/-- Result and error: 1 domain, 2 range. -/
abbrev CR := C × Nat

/-- Results for special arguments: rows for the real part, columns for the imaginary part, each in the order -inf, -1, -0, 0, 1, inf, nan. -/
def specialTab (f : String) : String := match f with
  | "acos" => "t i p i p i p -i p -i t -i n i h i n n n n n n n n h -i n n h i n n h z h -z n n h -i h n h i n n h z h -z n n h -i h n h i n n n n n n n n h -i n n q i z i z i z -i z -i q -i n i n i n n n n n n n n n -i n n"
  | "acosh" => "i -t i -p i -p i p i p i t i n i -h n n n n n n n n i h n n i -h n n z -h z h n n i h n n i -h n n z -h z h n n i h n n i -h n n n n n n n n i h n n i -q i -z i -z i z i z i q i n i n n n n n n n n n i n n n"
  | "asinh" => "-i -q -i -z -i -z -i z -i z -i q -i n -i -h n n n n n n n n -i h n n -i -h n n -z -z -z z n n -i h n n i -h n n z -z z z n n i h n n i -h n n n n n n n n i h n n i -q i -z i -z i z i z i q i n i n n n n -z n z n n i n n n"
  | "atanh" => "-z -h -z -h -z -h -z h -z h -z h -z n -z -h n n n n n n n n -z h n n -z -h n n -z -z -z z n n -z h -z n z -h n n z -z z z n n z h z n z -h n n n n n n n n z h n n z -h z -h z -h z h z h z h z n z -h n n n n n n n n z h n n"
  | "cosh" => "i n n n i z i -z n n i n i n n n n n n n n n n n n n n n n z n n o z o -z n n n z n z n z n n o -z o z n n n z n z n n n n n n n n n n n n n n i n n n i -z i z n n i n i n n n n n n z n z n n n n n n"
  | "exp" => "z z n n z -z z z n n z z z z n n n n n n n n n n n n n n n n n n o -z o z n n n n n n n n n n o -z o z n n n n n n n n n n n n n n n n n n n n i n n n i -z i z n n i n i n n n n n n -z n z n n n n n n"
  | "log" => "i -t i -p i -p i p i p i t i n i -h n n n n n n n n i h n n i -h n n -i -p -i p n n i h n n i -h n n -i -z -i z n n i h n n i -h n n n n n n n n i h n n i -q i -z i -z i z i z i q i n i n n n n n n n n n i n n n"
  | "sinh" => "i n n n -i -z -i z n n i n i n n n n n n n n n n n n n n n z n n n -z -z -z z n n z n z n z n n n z -z z z n n z n z n n n n n n n n n n n n n n n i n n n i -z i z n n i n i n n n n n n -z n z n n n n n n"
  | "sqrt" => "i -i z -i z -i z i z i i i n i i -i n n n n n n n n i i n n i -i n n z -z z z n n i i n n i -i n n z -z z z n n i i n n i -i n n n n n n n n i i n n i -i i -z i -z i z i z i i i n i -i n n n n n n n n i i n n"
  | "tanh" => "-o z n n -o -z -o z n n -o z -o z n n n n n n n n n n n n n n n n n n -z -z -z z n n n n n n n n n n z -z z z n n n n n n n n n n n n n n n n n n n n o z n n o -z o z n n o z o z n n n n n -z n z n n n n n n"
  | "rect" => "i n n n -i z -i -z n n i n i n n n n n n n n n n n n n n n z z n n -z z -z -z n n z z z z z z n n z -z z z n n z z z z n n n n n n n n n n n n n n i n n n i -z i z n n i n i n n n n n n z n z n n n n n n"
  | _ => ""

def specialKind (d : Float) : Nat :=
  if d.isNaN then 6 else if d.isInf then (if d > 0 then 5 else 0) else if d == 0 then (if isNegF d then 2 else 3) else if d > 0 then 4 else 1
/-- Made when it is first used. -/
def tables : Thunk (Std.HashMap String (Array C)) := Thunk.mk fun _ => Id.run do
  let mut m : Std.HashMap String (Array C) := {}
  let num (s : String) : Float :=
    let v := match s.back with | 'i' => inf | 'n' => nan | 'z' => 0.0 | 'p' => pi | 'h' => 0.5 * pi | 'q' => 0.25 * pi | 't' => 0.75 * pi | _ => 1.0
    if s.startsWith "-" then -v else v
  for f in ["acos", "acosh", "asinh", "atanh", "cosh", "exp", "log", "sinh", "sqrt", "tanh", "rect"] do
    let ns := (pieces (specialTab f) 32).toArray.map num
    m := m.insert f ((Array.range 49).map fun i => ⟨ns[2 * i]!, ns[2 * i + 1]!⟩)
  return m
def look (f : String) (z : C) : C := (tables.get[f]?.getD #[])[specialKind z.re * 7 + specialKind z.im]!
def C.finite (z : C) : Bool := z.re.isFinite && z.im.isFinite
def C.neg (z : C) : C := ⟨-z.re, -z.im⟩
/-- `i * z` and `-i * z`. -/
def C.turn (z : C) : C := ⟨-z.im, z.re⟩
def C.back (z : C) : C := ⟨z.im, -z.re⟩
def big : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF / 4
def dblMin : Float := Float.ofBits 0x0010000000000000
def logBig : Float := big.log
def euler : Float := 2.718281828459045
def hypot2 (a b : Float) : BaseIO Float := Ffi.math2 "hypot" a b
def large (z : C) : Bool := z.re.abs > big || z.im.abs > big
def C.quot (a b : C) : Option C :=
  if b.re.abs ≥ b.im.abs then
    if b.re.abs == 0 then none else
    let r := b.im / b.re
    let d := b.re + b.im * r
    some ⟨(a.re + a.im * r) / d, (a.im - a.re * r) / d⟩
  else if b.im.abs ≥ b.re.abs then
    let r := b.re / b.im
    let d := b.re * r + b.im
    some ⟨(a.re * r + a.im) / d, (a.im * r - a.re) / d⟩
  else some ⟨nan, nan⟩

def csqrt (z : C) : BaseIO C := do
  if !z.finite then return look "sqrt" z
  if z.re == 0 && z.im == 0 then return ⟨0, z.im⟩
  let ax := z.re.abs
  let ay := z.im.abs
  let s ← if ax < dblMin && ay < dblMin then
      let ax := ax.scaleB 53
      pure ((ax + (← hypot2 ax (ay.scaleB 53))).sqrt.scaleB (-27))
    else
      let ax := ax / 8
      pure (2 * (ax + (← hypot2 ax (ay / 8))).sqrt)
  let d := ay / (2 * s)
  return if z.re ≥ 0 then ⟨s, copysign d z.im⟩ else ⟨d, copysign s z.im⟩
def cacos (z : C) : BaseIO C := do
  if !z.finite then return look "acos" z
  if large z then
    let l := (← hypot2 (z.re / 2) (z.im / 2)).log + ln2 * 2
    return ⟨Float.atan2 z.im.abs z.re, if z.re < 0 then -(copysign l z.im) else copysign l (-z.im)⟩
  let s1 ← csqrt ⟨1 - z.re, -z.im⟩
  let s2 ← csqrt ⟨1 + z.re, z.im⟩
  return ⟨2 * Float.atan2 s1.re s2.re, (s2.re * s1.im - s2.im * s1.re).asinh⟩
def cacosh (z : C) : BaseIO C := do
  if !z.finite then return look "acosh" z
  if large z then return ⟨(← hypot2 (z.re / 2) (z.im / 2)).log + ln2 * 2, Float.atan2 z.im z.re⟩
  let s1 ← csqrt ⟨z.re - 1, z.im⟩
  let s2 ← csqrt ⟨z.re + 1, z.im⟩
  return ⟨(s1.re * s2.re + s1.im * s2.im).asinh, 2 * Float.atan2 s1.im s2.re⟩
def casinh (z : C) : BaseIO C := do
  if !z.finite then return look "asinh" z
  if large z then
    let l := (← hypot2 (z.re / 2) (z.im / 2)).log + ln2 * 2
    return ⟨if z.im ≥ 0 then copysign l z.re else -(copysign l (-z.re)), Float.atan2 z.im z.re.abs⟩
  let s1 ← csqrt ⟨1 + z.im, -z.re⟩
  let s2 ← csqrt ⟨1 - z.im, z.re⟩
  return ⟨(s1.re * s2.im - s2.re * s1.im).asinh, Float.atan2 z.im (s1.re * s2.re - s1.im * s2.im)⟩
partial def catanh (z : C) : BaseIO CR := do
  if !z.finite then return (look "atanh" z, 0)
  if z.re < 0 || (z.re == 0 && isNegF z.re && false) then let (r, e) ← catanh z.neg; return (r.neg, e)
  let ay := z.im.abs
  let sb := big.sqrt
  let sm := dblMin.sqrt
  if z.re > sb || ay > sb then
    let h ← hypot2 (z.re / 2) (z.im / 2)
    return (⟨z.re / 4 / h / h, -(copysign (pi / 2) (-z.im))⟩, 0)
  if z.re == 1 && ay < sm then
    if ay == 0 then return (⟨inf, z.im⟩, 1)
    return (⟨-((ay.sqrt / (← hypot2 ay 2).sqrt).log), copysign (Float.atan2 2 (-ay) / 2) z.im⟩, 0)
  let q := 4 * z.re / ((1 - z.re) * (1 - z.re) + ay * ay)
  let l ← if q == 0 then pure q else Ffi.math2 "log1p" q
  return (⟨l / 4, -(Float.atan2 (-2 * z.im) ((1 - z.re) * (1 + z.re) - ay * ay)) / 2⟩, 0)
def over (r : C) : CR := (r, if r.re.isInf || r.im.isInf then 2 else 0)
def mixed (z : C) : Bool := z.re.isInf && z.im.isFinite && z.im != 0
def ccosh (z : C) : CR :=
  if !z.finite then
    let r := if mixed z then
        let i := copysign inf z.im.sin
        ⟨copysign inf z.im.cos, if z.re > 0 then i else -i⟩
      else look "cosh" z
    (r, if z.im.isInf && !z.re.isNaN then 1 else 0)
  else if z.re.abs > logBig then
    let x := z.re - copysign 1 z.re
    over ⟨z.im.cos * x.cosh * euler, z.im.sin * x.sinh * euler⟩
  else over ⟨z.im.cos * z.re.cosh, z.im.sin * z.re.sinh⟩
def csinh (z : C) : CR :=
  if !z.finite then
    let r := if mixed z then
        let r := copysign inf z.im.cos
        ⟨if z.re > 0 then r else -r, copysign inf z.im.sin⟩
      else look "sinh" z
    (r, if z.im.isInf && !z.re.isNaN then 1 else 0)
  else if z.re.abs > logBig then
    let x := z.re - copysign 1 z.re
    over ⟨z.im.cos * x.sinh * euler, z.im.sin * x.cosh * euler⟩
  else over ⟨z.im.cos * z.re.sinh, z.im.sin * z.re.cosh⟩
def cexp (z : C) : CR :=
  if !z.finite then
    let r := if mixed z then
        let m := if z.re > 0 then inf else 0
        ⟨copysign m z.im.cos, copysign m z.im.sin⟩
      else look "exp" z
    (r, if z.im.isInf && (z.re.isFinite || z.re == inf) then 1 else 0)
  else if z.re > logBig then
    let l := (z.re - 1).exp
    over ⟨l * z.im.cos * euler, l * z.im.sin * euler⟩
  else let l := z.re.exp; over ⟨l * z.im.cos, l * z.im.sin⟩
def ctanh (z : C) : CR :=
  if !z.finite then
    let r := if mixed z then ⟨if z.re > 0 then 1 else -1, copysign 0 (2 * z.im.sin * z.im.cos)⟩ else look "tanh" z
    (r, if z.im.isInf && z.re.isFinite then 1 else 0)
  else if z.re.abs > logBig then (⟨copysign 1 z.re, 4 * z.im.sin * z.im.cos * (-2 * z.re.abs).exp⟩, 0)
  else
    let tx := z.re.tanh
    let ty := z.im.tan
    let cx := 1 / z.re.cosh
    let t := tx * ty
    let d := 1 + t * t
    (⟨tx * (1 + ty * ty) / d, ((ty / d) * cx) * cx⟩, 0)
def clog (z : C) : BaseIO CR := do
  if !z.finite then return (look "log" z, 0)
  let ax := z.re.abs
  let ay := z.im.abs
  let im := Float.atan2 z.im z.re
  if ax > big || ay > big then return (⟨(← hypot2 (ax / 2) (ay / 2)).log + ln2, im⟩, 0)
  if ax < dblMin && ay < dblMin then
    if ax > 0 || ay > 0 then return (⟨(← hypot2 (ax.scaleB 53) (ay.scaleB 53)).log - 53 * ln2, im⟩, 0)
    return (⟨-inf, im⟩, 1)
  let h ← hypot2 ax ay
  if 0.71 ≤ h && h ≤ 1.73 then
    let am := if ax > ay then ax else ay
    let an := if ax > ay then ay else ax
    let q := (am - 1) * (am + 1) + an * an
    return (⟨(← if q == 0 then pure q else Ffi.math2 "log1p" q) / 2, im⟩, 0)
  return (⟨h.log, im⟩, 0)
def carg (z : C) : Float :=
  if z.re.isNaN || z.im.isNaN then nan
  else if z.im.isInf then
    if z.re.isInf then copysign ((if isNegF z.re then 0.75 else 0.25) * pi) z.im else copysign (0.5 * pi) z.im
  else if z.re.isInf || z.im == 0 then copysign (if isNegF z.re then pi else 0) z.im
  else Float.atan2 z.im z.re

def toC (v : Value) : M C := do
  match v.prim with
  | .complex a b => return ⟨a, b⟩
  | _ => match ← special v "__complex__" with
    | some f => match (← call f #[v]).prim with
      | .complex a b => return ⟨a, b⟩
      | r => typeError s!"{← typeName v}.__complex__() should return a complex number, not {← typeName r}"
    | none => return ⟨← toFloat v, 0⟩
def errOf (e : Nat) : M Unit := do if e == 1 then domain else if e == 2 then range

def initCmath : BaseIO Unit := do
  let f (n : String) (g : C → BaseIO CR) := fnS "cmath" n "z, /" fun a => do
    let (r, e) ← g (← toC a[0]!)
    errOf e
    return .complex r.re r.im
  let ok (g : C → BaseIO C) (z : C) : BaseIO CR := return (← g z, 0)
  let test (n : String) (g : Float → Bool) (all : Bool) := fnS "cmath" n "z, /" fun a => do
    let z ← toC a[0]!
    return .bool (if all then g z.re && g z.im else g z.re || g z.im)
  defMod "cmath" do return [("pi", .float pi), ("e", .float euler), ("tau", .float 6.283185307179586), ("inf", .float inf), ("nan", .float nan),
    ("infj", .complex 0 inf), ("nanj", .complex 0 nan),
    ← f "sqrt" (ok csqrt), ← f "acos" (ok cacos), ← f "acosh" (ok cacosh), ← f "asinh" (ok casinh),
    ← f "asin" (ok fun z => return (← casinh z.turn).back), ← f "atanh" catanh,
    ← f "atan" (fun z => do let (r, e) ← catanh z.turn; return (r.back, e)), ← f "cosh" (fun z => return ccosh z), ← f "cos" (fun z => return ccosh z.turn),
    ← f "sinh" (fun z => return csinh z), ← f "sin" (fun z => do let (r, e) := csinh z.turn; return (r.back, e)), ← f "exp" (fun z => return cexp z),
    ← f "tanh" (fun z => return ctanh z), ← f "tan" (fun z => do let (r, e) := ctanh z.turn; return (r.back, e)),
    ← f "log10" (fun z => do let (r, e) ← clog z; return (⟨r.re / 2.302585092994046, r.im / 2.302585092994046⟩, e)),
    ← fnS "cmath" "log" "z, base=None, /" fun a => do
      let (r, e) ← clog (← toC a[0]!)
      if a[1]! matches .unbound then
        errOf e
        return .complex r.re r.im
      let (b, e2) ← clog (← toC a[1]!)
      -- as in C, the second logarithm decides
      match r.quot b with
      | none => domain
      | some q =>
        errOf e2
        return .complex q.re q.im,
    ← fnS "cmath" "phase" "z, /" fun a => return .float (carg (← toC a[0]!)),
    ← fnS "cmath" "polar" "z, /" fun a => do
      let z ← toC a[0]!
      let r ← hypot2 z.re z.im
      if r.isInf && z.finite then range
      return .tuple #[.float r, .float (carg z)],
    ← fnS "cmath" "rect" "r, phi, /" fun a => do
      let r ← toFloat a[0]!
      let phi ← toFloat a[1]!
      let mk (z : C) : Value := .complex z.re z.im
      if !r.isFinite || !phi.isFinite then
        if r != 0 && !r.isNaN && phi.isInf then domain
        if r.isInf && phi.isFinite && phi != 0 then
          let z : C := ⟨copysign inf phi.cos, copysign inf phi.sin⟩
          return mk (if r > 0 then z else z.neg)
        return mk (look "rect" ⟨r, phi⟩)
      if phi == 0 then return .complex r (r * phi)
      return .complex (r * phi.cos) (r * phi.sin),
    ← test "isfinite" Float.isFinite true, ← test "isnan" Float.isNaN false, ← test "isinf" Float.isInf false,
    ← fnS "cmath" "isclose" "a, b, *, rel_tol=1e-09, abs_tol=0.0" fun a => do
      let x ← toC a[0]!
      let y ← toC a[1]!
      let rt ← if a[2]! matches .unbound then pure 1e-9 else toFloat a[2]!
      let at_ ← if a[3]! matches .unbound then pure 0 else toFloat a[3]!
      if rt < 0 || at_ < 0 then valueError "tolerances must be non-negative"
      if x.re == y.re && x.im == y.im then return .bool true
      if [x.re, x.im, y.re, y.im].any Float.isInf then return .bool false
      let d ← hypot2 (x.re - y.re) (x.im - y.im)
      return .bool (d ≤ rt * (← hypot2 y.re y.im) || d ≤ rt * (← hypot2 x.re x.im) || d ≤ at_)]

initialize initMath
initialize initCmath

end LeanPython.VM.MathMod
