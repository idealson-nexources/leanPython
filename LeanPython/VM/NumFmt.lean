/- Exact conversions between numbers and text, using arbitrary-precision integers. -/
import LeanPython.VM.Value
set_option autoImplicit false

namespace LeanPython.VM

def natDigits (n : Nat) : Nat := (toString n).length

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
  let sign : UInt64 := if neg then 0x8000000000000000 else 0
  let mut e : Int := (Nat.log2 num : Int) - Nat.log2 den - 52
  let scaled (e : Int) : Nat × Nat := if e ≥ 0 then (num, den <<< e.toNat) else (num <<< (-e).toNat, den)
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

/-- Shortest digits that read back as `f` (f finite, positive). -/
def shortest (f : Float) : Nat × Nat × Int := Id.run do
  let (num, den) := floatRatio f
  for n in (if f < 1e-290 then List.range' 1 17 else [15, 16, 17]) do
    let (q, e) := sigDigits num den n
    let s := e - n + 1
    let back := if s ≥ 0 then ratToFloat false (q * 10 ^ s.toNat) 1 else ratToFloat false q (10 ^ (-s).toNat)
    if back.toBits == f.toBits then
      let mut q := q
      let mut n := n
      while n > 1 && q % 10 == 0 do
        q := q / 10
        n := n - 1
      return (q, n, e)
  return (0, 1, 0)

def rep (c : Char) (n : Nat) : String := "".pushn c n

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

def isNegF (f : Float) : Bool := f.toBits >>> 63 == 1

def floatRepr (f : Float) : String :=
  if f.isNaN then "nan" else if f.isInf then (if f > 0 then "inf" else "-inf") else
  let sgn := if isNegF f then "-" else ""
  if f == 0 then sgn ++ "0.0" else
  let (q, n, e) := shortest f.abs
  sgn ++ (if e ≥ 16 || e < -4 then digitsExp q n e
  else if e ≥ (n : Int) - 1 then toString (q * 10 ^ (e.toNat + 1 - n)) ++ ".0"
  else withPoint q ((n : Int) - 1 - e).toNat)

/-- Unsigned body of `%.{prec}{ty}` for `ty` in `f`, `e`, `g`. -/
def fmtFloatBody (f : Float) (ty : Char) (prec : Nat) (alt : Bool) : String :=
  if f.isNaN then "nan" else if f.isInf then "inf" else
  let (num, den) := floatRatio f
  match ty with
  | 'f' => withPoint (divRound (num * 10 ^ prec) den) prec
  | 'e' => let (q, e) := sigDigits num den (prec + 1); digitsExp q (prec + 1) e
  | _ =>
    let p := max prec 1
    let (q, e) := sigDigits num den p
    let strip (s : String) : String :=
      if alt || !s.contains '.' then s else
      let l := s.toList.reverse.dropWhile (· == '0')
      String.ofList ((if l.head? == some '.' then l.tail else l).reverse)
    if e < -4 || e ≥ p then strip (withPoint q (p - 1)) ++ expText e
    else strip (withPoint q ((p : Int) - 1 - e).toNat)

def digitChar (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
def natBase (n b : Nat) : String := String.ofList (Nat.toDigits b n)

def digitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 55) else none

def isSpace (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13) || (28 ≤ c.toNat && c.toNat ≤ 31) || c.toNat == 0x85 || c.toNat == 0xA0
  || (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) || c.toNat == 0x2028 || c.toNat == 0x2029 || c.toNat == 0x3000

def stripBy (p : Char → Bool) (s : String) : String :=
  String.ofList ((s.toList.dropWhile p).reverse.dropWhile p).reverse

/-- Python's `int(s, base)`; base 0 follows literal prefixes. -/
def parseInt? (s : String) (base : Nat) : Option Int := do
  let l := (stripBy isSpace s).toList
  let (neg, l) := match l with | '-' :: r => (true, r) | '+' :: r => (false, r) | _ => (false, l)
  let pre (b : Nat) (r : List Char) := if base == 0 || base == b then some (b, r) else none
  let (b, l) := (match l with
    | '0' :: c :: r => match c.toLower with
      | 'x' => pre 16 r | 'o' => pre 8 r | 'b' => pre 2 r | _ => none
    | _ => none).getD (if base == 0 then 10 else base, l)
  let l := match l with | '_' :: r => if b != 10 then r else l | _ => l
  if l.isEmpty then none
  let rec go : List Char → Nat → Bool → Option Nat
    | [], acc, ok => if ok then some acc else none
    | '_' :: r, acc, ok => if ok then go r acc false else none
    | c :: r, acc, _ => do let d ← digitVal c; if d < b then go r (acc * b + d) true else none
  let n ← go l 0 false
  return if neg then -(n : Int) else n

def parseFloat? (s : String) : Option Float := do
  let l := (stripBy isSpace s).toList
  let (neg, l) := match l with | '-' :: r => (true, r) | '+' :: r => (false, r) | _ => (false, l)
  let low := (String.ofList l).toLower
  let sg (f : Float) := if neg then -f else f
  if low == "inf" || low == "infinity" then return sg (1.0 / 0.0)
  if low == "nan" then return 0.0 / 0.0
  let digs (l : List Char) := l.span fun c => c.isDigit || c == '_'
  let (ip, r) := digs l
  let (fp, r) := match r with | '.' :: r => digs r | _ => ([], r)
  let ip := ip.filter (· != '_')
  let fp := fp.filter (· != '_')
  if ip.isEmpty && fp.isEmpty then none
  let ex ← match r with
    | [] => some 0
    | c :: r => if c == 'e' || c == 'E' then parseInt? (String.ofList r) 10 else none
  let m := (ip ++ fp).foldl (fun a c => a * 10 + (c.toNat - 48)) 0
  let e : Int := ex - fp.length
  if m == 0 then return sg 0.0
  if e + natDigits m > 400 then return sg (1.0 / 0.0)
  if e + natDigits m < -400 then return sg 0.0
  return if e ≥ 0 then ratToFloat neg (m * 10 ^ e.toNat) 1 else ratToFloat neg m (10 ^ (-e).toNat)

-- ============================================================
-- Format mini-language
-- ============================================================

structure Spec where
  fill : Char := ' '
  align : Option Char := none
  sign : Char := '-'
  alt : Bool := false
  width : Nat := 0
  sep : Option Char := none
  prec : Option Nat := none
  ty : Option Char := none

def parseSpec (s : String) : Option Spec := do
  let isA (c : Char) := c == '<' || c == '>' || c == '=' || c == '^'
  let num (l : List Char) : Option Nat × List Char :=
    let (d, r) := l.span Char.isDigit
    (if d.isEmpty then none else (String.ofList d).toNat?, r)
  let mut sp : Spec := {}
  let mut l := s.toList
  match l with
  | f :: a :: r => if isA a then sp := { sp with fill := f, align := some a }; l := r
                   else if isA f then sp := { sp with align := some f }; l := a :: r
  | [a] => if isA a then sp := { sp with align := some a }; l := []
  | _ => pure ()
  if let c :: r := l then if c == '+' || c == '-' || c == ' ' then sp := { sp with sign := c }; l := r
  if let 'z' :: r := l then l := r
  if let '#' :: r := l then sp := { sp with alt := true }; l := r
  if let '0' :: r := l then
    if sp.align.isNone then sp := { sp with fill := '0', align := some '=' }
    l := r
  let (w, r) := num l
  sp := { sp with width := w.getD 0 }
  l := r
  if let c :: r := l then if c == ',' || c == '_' then sp := { sp with sep := some c }; l := r
  if let '.' :: r := l then
    let (p, r) := num r
    if p.isNone then none
    sp := { sp with prec := p }
    l := r
  match l with
  | [] => return sp
  | [t] => return { sp with ty := some t }
  | _ => none

def groupBy (c : Char) (n : Nat) (s : String) : String :=
  let l := s.toList
  let k := l.length
  String.ofList ((l.zipIdx.map fun (x, i) => if i > 0 && (k - i) % n == 0 then [c, x] else [x]).flatten)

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
  if neg then "-" else if sp.sign == '-' then "" else sp.sign.toString

/-- Pad a number whose digit groups must extend through `0`-padding. -/
def padNum (sp : Spec) (pre ip tail : String) (grp : Nat) : String :=
  let ip' := match sp.sep with
    | some c =>
      let ip := if sp.fill == '0' && sp.align == some '=' then Id.run do
          let mut ip := ip
          while (groupBy c grp ("0" ++ ip)).length + pre.length + tail.length ≤ sp.width do ip := "0" ++ ip
          return ip
        else ip
      groupBy c grp ip
    | none => ip
  padTo sp '>' pre (ip' ++ tail)

def fmtFloat (sp : Spec) (f : Float) : Except String String := do
  let ty := sp.ty
  let neg := isNegF f && !f.isNaN
  let body ← match ty with
    | some 'f' | some 'F' => pure (fmtFloatBody f 'f' (sp.prec.getD 6) sp.alt)
    | some 'e' => pure (fmtFloatBody f 'e' (sp.prec.getD 6) sp.alt)
    | some 'E' => pure (fmtFloatBody f 'e' (sp.prec.getD 6) sp.alt).toUpper
    | some 'g' | some 'n' => pure (fmtFloatBody f 'g' (sp.prec.getD 6) sp.alt)
    | some 'G' => pure (fmtFloatBody f 'g' (sp.prec.getD 6) sp.alt).toUpper
    | some '%' => pure ((if f.isNaN || f.isInf then fmtFloatBody f 'f' 0 false else
        let (n, d) := floatRatio f
        let p := sp.prec.getD 6
        withPoint (divRound (n * 10 ^ (p + 2)) d) p) ++ "%")
    | none => pure <| match sp.prec with
      | none => let r := floatRepr f; if neg then (r.drop 1).toString else r
      | some p =>
        let r := fmtFloatBody f 'g' p false
        if r.any (fun c => c == '.' || c == 'e' || c == 'n') then r else
        if natDigits (floatRatio f |> fun (n, d) => n / d) ≥ max p 1 && r.length ≥ p then
          (let (q, e) := sigDigits (floatRatio f).1 (floatRatio f).2 (max p 1); if p ≤ 1 then toString q ++ expText e else r)
        else r ++ ".0"
    | some c => throw s!"Unknown format code '{c}' for object of type 'float'"
  let ip := (body.takeWhile Char.isDigit).toString
  return padNum sp (signOf sp neg) ip (body.drop ip.length).toString 3

def fmtInt (sp : Spec) (n : Int) : Except String String := do
  match sp.ty with
  | some c =>
    if "eEfFgG%".contains c then return ← fmtFloat sp (intToFloat n)
  | none => pure ()
  if sp.prec.isSome then throw "Precision not allowed in integer format specifier"
  let a := n.natAbs
  let (pre, body, g) ← match sp.ty with
    | none | some 'd' | some 'n' => pure ("", toString a, 3)
    | some 'x' => pure ("0x", natBase a 16, 4)
    | some 'X' => pure ("0X", (natBase a 16).toUpper, 4)
    | some 'o' => pure ("0o", natBase a 8, 4)
    | some 'b' => pure ("0b", natBase a 2, 4)
    | some 'c' => return padTo sp '<' "" (Char.ofNat a).toString
    | some c => throw s!"Unknown format code '{c}' for object of type 'int'"
  return padNum sp (signOf sp (n < 0) ++ if sp.alt then pre else "") body "" g

def fmtStr (sp : Spec) (s : String) : Except String String := do
  match sp.ty with
  | none | some 's' => pure ()
  | some c => throw s!"Unknown format code '{c}' for object of type 'str'"
  if sp.align == some '=' && sp.fill != '0' then throw "'=' alignment not allowed in string format specifier"
  let sp := if sp.align == some '=' then { sp with align := some '<' } else sp
  return padTo sp '<' "" (match sp.prec with | some p => (s.take p).toString | none => s)

-- ============================================================
-- repr of text
-- ============================================================

def hexPad (n w : Nat) : String := let s := natBase n 16; rep '0' (w - s.length) ++ s

def isPrintable (c : Char) : Bool :=
  let n := c.toNat
  !(n < 32 || n == 127 || (128 ≤ n && n ≤ 0xA0) || n == 0xAD || (0x2000 ≤ n && n ≤ 0x200F)
    || (0x2028 ≤ n && n ≤ 0x202F) || (0x205F ≤ n && n ≤ 0x206F) || n == 0x3000 || n == 0xFEFF || (0xE000 ≤ n && n ≤ 0xF8FF))

def escChar (q : Char) (ascii : Bool) (c : Char) : String :=
  if c == q || c == '\\' then "\\" ++ c.toString
  else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
  else if isPrintable c && !(ascii && c.toNat > 126) then c.toString
  else if c.toNat < 256 then "\\x" ++ hexPad c.toNat 2
  else if c.toNat < 65536 then "\\u" ++ hexPad c.toNat 4 else "\\U" ++ hexPad c.toNat 8

def strRepr (s : String) (ascii : Bool := false) : String :=
  let q := if s.contains '\'' && !s.contains '"' then '"' else '\''
  s.foldl (fun acc c => acc ++ escChar q ascii c) q.toString |>.push q

def bytesRepr (b : ByteArray) : String :=
  let has (n : UInt8) := b.data.contains n
  let q := if has 39 && !has 34 then '"' else '\''
  b.data.foldl (fun acc x =>
    let c := Char.ofNat x.toNat
    acc ++ (if x.toNat > 126 then "\\x" ++ hexPad x.toNat 2 else escChar q true c)) ("b" ++ q.toString) |>.push q

def complexRepr (re im : Float) : String :=
  let t (f : Float) := let r := floatRepr f; if r.endsWith ".0" then (r.dropEnd 2).toString else r
  if re == 0 && !isNegF re then t im ++ "j"
  else "(" ++ t re ++ (if isNegF im then "" else "+") ++ t im ++ "j)"

end LeanPython.VM
