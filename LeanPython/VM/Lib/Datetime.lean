/- `_datetime`: a port of CPython's `_datetimemodule.c`. -/
import LeanPython.VM.Lib.Time
set_option autoImplicit false

namespace LeanPython.VM.DtMod
open Ffi
open LeanPython.AST (BinOp CmpOp)

-- ============================================================
-- Calendar
-- ============================================================

def isLeap (y : Int) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
def monthDays (y m : Int) : Int := if m == 2 then (if isLeap y then 29 else 28) else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31
def beforeMonth (y m : Int) : Int :=
  (#[0, 0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334] : Array Int)[m.toNat]! + (if m > 2 && isLeap y then 1 else 0)
def beforeYear (y : Int) : Int := let y := y - 1; y * 365 + y / 4 - y / 100 + y / 400
def toOrd (y m d : Int) : Int := beforeYear y + beforeMonth y m + d
def maxOrd : Int := 3652059
def ofOrd (n : Int) : Int × Int × Int :=
  let n := n - 1
  let n400 := n / 146097
  let n := n % 146097
  let n100 := n / 36524
  let n := n % 36524
  let n4 := n / 1461
  let n := n % 1461
  let n1 := n / 365
  let n := n % 365
  let y := n400 * 400 + 1 + n100 * 100 + n4 * 4 + n1
  if n1 == 4 || n100 == 4 then (y - 1, 12, 31) else
    let m := (n + 50) / 32
    let before := beforeMonth y m
    let (m, before) := if before > n then (m - 1, before - monthDays y (m - 1)) else (m, before)
    (y, m, n - before + 1)
def weekday (y m d : Int) : Int := (toOrd y m d + 6) % 7
def isoMonday (y : Int) : Int :=
  let first := toOrd y 1 1
  let wd := (first + 6) % 7
  let monday := first - wd
  if wd > 3 then monday + 7 else monday
inductive IsoErr where | year | week | day
def isoToYmd (y w d : Int) : Except IsoErr (Int × Int × Int) := do
  if y < 1 || y > 9999 then throw .year
  if w ≤ 0 || w ≥ 53 then
    let wd := weekday y 1 1
    if !(w == 53 && (wd == 3 || (wd == 2 && isLeap y))) then throw .week
  if d ≤ 0 || d ≥ 8 then throw .day
  return ofOrd (isoMonday y + (w - 1) * 7 + d - 1)

def pad (n : Nat) (x : Int) : String := let s := toString x; String.ofList (List.replicate (n - s.length) '0') ++ s

-- ============================================================
-- Values
-- ============================================================

structure TD where
  d : Int := 0
  s : Int := 0
  us : Int := 0
  deriving BEq, Inhabited
def TD.total (x : TD) : Int := (x.d * 86400 + x.s) * 1000000 + x.us

/-- `date`, `datetime` and `time`. -/
structure DT where
  y : Int := 1900
  mo : Int := 1
  d : Int := 1
  h : Int := 0
  mi : Int := 0
  s : Int := 0
  us : Int := 0
  fold : Bool := false
  tz : Value := .none
instance : Nonempty DT := ⟨{}⟩

structure Zone where
  offset : Value
  name : Option String
instance : Nonempty Zone := ⟨⟨.none, none⟩⟩

initialize deltaT : Value ← mkCls "datetime" "timedelta"
initialize dateT : Value ← mkCls "datetime" "date"
initialize dtT : Value ← mkCls "datetime" "datetime" dateT
initialize timeT : Value ← mkCls "datetime" "time"
initialize tzT : Value ← mkCls "datetime" "tzinfo"
initialize zoneT : Value ← mkCls "datetime" "timezone" tzT (final := true)
initialize isoT : Value ← mkCls "datetime" "IsoCalendarDate" tupleT (final := true)
initialize utcC : Cell Value ← mkCell .none
initialize epochC : Cell Value ← mkCell .none

def isA (v t : Value) : BaseIO Bool := do
  match v with
  | .obj c _ _ => if isCls c t then return true else isSubclassRaw c t
  | _ => return false
/-- `tp_name`: with the module for built-in types only. -/
def tpName (t : Value) : BaseIO String := do
  match t with
  | .cls r => if (← rdCls r).builtin then qualName t else return (← rdCls r).name
  | _ => return "?"
def nameOf (v : Value) : BaseIO String := do tpName (← typeOfM v)

def cellOf {α : Type} [Nonempty α] (v : Value) : M α := do
  match v with
  | .obj _ _ (.opq u) => (u.ref α).get
  | _ => match v.prim with | .opq u => (u.ref α).get | _ => typeError "invalid internal state"
def td (v : Value) : M TD := cellOf v
def dt (v : Value) : M DT := cellOf v

def rangeDays (d : Int) : M Unit := do
  if d.natAbs > 999999999 then raise "OverflowError" s!"days={d}; must have magnitude <= 999999999"
def newDelta (x : TD) (cls : Value := deltaT) : M Value := do rangeDays x.d; mkInst cls x
/-- Like `new_delta` with normalisation. -/
def mkDelta (d s us : Int) (cls : Value := deltaT) : M Value := do
  let s := s + us / 1000000
  newDelta { d := d + s / 86400, s := s % 86400, us := us % 1000000 } cls
def ofUs (n : Int) (cls : Value := deltaT) : M Value := do
  let s := n / 1000000
  let d := s / 86400
  if d > 0x7FFFFFFF || d < -0x80000000 then raise "OverflowError" "Python int too large to convert to C int"
  newDelta { d, s := s % 86400, us := n % 1000000 } cls

def checkDate (y m d : Int) : M Unit := do
  if y < 1 || y > 9999 then valueError s!"year {y} is out of range"
  if m < 1 || m > 12 then valueError "month must be in 1..12"
  if d < 1 || d > monthDays y m then valueError "day is out of range for month"
def checkTime (h m s us : Int) (fold : Int := 0) : M Unit := do
  if h < 0 || h > 23 then valueError "hour must be in 0..23"
  if m < 0 || m > 59 then valueError "minute must be in 0..59"
  if s < 0 || s > 59 then valueError "second must be in 0..59"
  if us < 0 || us > 999999 then valueError "microsecond must be in 0..999999"
  if fold != 0 && fold != 1 then valueError "fold must be either 0 or 1"
def checkTz (v : Value) : M Unit := do
  if !(v matches .none) && !(← isA v tzT) then typeError s!"tzinfo argument must be None or of a tzinfo subclass, not type '{← nameOf v}'"

def newDate (y m d : Int) (cls : Value := dateT) : M Value := do
  checkDate y m d
  mkInst cls ({ y, mo := m, d } : DT)
def newDt (x : DT) (cls : Value := dtT) : M Value := do
  checkDate x.y x.mo x.d
  checkTime x.h x.mi x.s x.us
  checkTz x.tz
  mkInst cls x
def newTime (x : DT) (cls : Value := timeT) : M Value := do
  checkTime x.h x.mi x.s x.us
  checkTz x.tz
  mkInst cls { x with y := 1900, mo := 1, d := 1 }
def foldKw (f : Bool) : Kw := if f then #[("fold", .int 1)] else #[]
/-- Through the constructor of subclasses. -/
def dtOf (cls : Value) (x : DT) : M Value := do
  if isCls cls dtT then newDt x cls
  else callKw cls #[.int x.y, .int x.mo, .int x.d, .int x.h, .int x.mi, .int x.s, .int x.us, x.tz] (foldKw x.fold)
def dateOf (cls : Value) (y m d : Int) : M Value := do
  if isCls cls dateT then newDate y m d
  else if isCls cls dtT then newDt { y, mo := m, d }
  else call cls #[.int y, .int m, .int d]
def timeOf (cls : Value) (x : DT) : M Value := do
  if isCls cls timeT then newTime x else callKw cls #[.int x.h, .int x.mi, .int x.s, .int x.us, x.tz] (foldKw x.fold)

def normDate (y m d : Int) : M (Int × Int × Int) := do
  if d ≥ 1 && d ≤ monthDays y m then return (y, m, d)
  let n := toOrd y m 1 + d - 1
  if n < 1 || n > maxOrd then raise "OverflowError" "date value out of range"
  return ofOrd n
/-- `x + f * t`. -/
def addDelta (x : DT) (t : TD) (f : Int) : M DT := do
  let us := x.us + t.us * f
  let s := x.s + t.s * f + us / 1000000
  let mi := x.mi + s / 60
  let h := x.h + mi / 60
  let (y, mo, d) ← normDate x.y x.mo (x.d + t.d * f + h / 24)
  return { x with y, mo, d, h := h % 24, mi := mi % 60, s := s % 60, us := us % 1000000, fold := false }
def dtAdd (v : Value) (t : TD) (f : Int) : M Value := do dtOf (typeOf v) (← addDelta (← dt v) t f)

-- ============================================================
-- Time zones
-- ============================================================

def outOfDay (x : TD) : Bool := (x.d == -1 && x.s == 0 && x.us < 1) || x.d < -1 || x.d ≥ 1
def mkZone (offset : Value) (name : Option String) : BaseIO Value := mkInst0 zoneT ({ offset, name } : Zone)
def newZone (offset : Value) (name : Option String) : M Value := do
  let x ← td offset
  if name.isNone && x == {} then return ← utcC.get
  if outOfDay x then valueError s!"offset must be a timedelta strictly between -timedelta(hours=24) and timedelta(hours=24), not {← reprV offset}."
  mkZone offset name

def tzCall (tz : Value) (name : String) (arg : Value) : M Value := do
  if tz matches .none then return .none
  let o ← callMeth tz name #[arg]
  if o matches .none then return o
  if !(← isA o deltaT) then typeError s!"tzinfo.{name}() must return None or timedelta, not '{← nameOf o}'"
  if outOfDay (← td o) then valueError "offset must be a timedelta strictly between -timedelta(hours=24) and timedelta(hours=24)."
  return o
def tzName (tz arg : Value) : M Value := do
  if tz matches .none then return .none
  let r ← callMeth tz "tzname" #[arg]
  if r matches .none then return r
  if !(r.prim matches .str _ | .wide _) then typeError s!"tzinfo.tzname() must return None or a string, not '{← nameOf r}'"
  return r
def utcoffset (v : Value) : M Value := do tzCall (← dt v).tz "utcoffset" v

/-- Hours, minutes, seconds of an offset, with its sign. -/
def signedText (x : TD) (sep : String) : String :=
  let n := x.total
  let (sign, n) := if n < 0 then ("-", -n) else ("+", n)
  let us := n % 1000000
  let s := n / 1000000
  let base := s!"{sign}{pad 2 (s / 3600)}{sep}{pad 2 (s / 60 % 60)}"
  if us != 0 then s!"{base}{sep}{pad 2 (s % 60)}.{pad 6 us}" else if s % 60 != 0 then s!"{base}{sep}{pad 2 (s % 60)}" else base
def offsetText (tz arg : Value) (sep : String) : M String := do
  match ← tzCall tz "utcoffset" arg with
  | .none => return ""
  | o => return signedText (← td o) sep

def checkArg (v : Value) (meth : String) : M Unit := do
  if !(v matches .none) && !(← isA v dtT) then typeError s!"{meth}(dt) argument must be a datetime instance or None, not {← nameOf v}"

-- ============================================================
-- The local time zone
-- ============================================================

/-- Fields of `struct tm`, starting with the seconds. -/
def tm (fn : String) (t : Int) : M ByteArray := do
  if t.natAbs ≥ 1 <<< 63 then raise "OverflowError" "timestamp out of range for platform time_t"
  LeanPython.VM.brokenDown fn t
def tmDt (b : ByteArray) : DT :=
  let i (k : Nat) : Int := i32 b (4 * k)
  { y := i 5 + 1900, mo := i 4 + 1, d := i 3, h := i 2, mi := i 1, s := i 0 }
def epochSec : Int := 719163 * 86400
def seconds (x : DT) : M Int := do
  if x.y < 1 || x.y > 9999 then valueError s!"year {x.y} is out of range"
  return ((toOrd x.y x.mo x.d * 24 + x.h) * 60 + x.mi) * 60 + x.s
def localSec (u : Int) : M Int := do seconds (tmDt (← tm "localtime_r" (u - epochSec)))
def dayS : Int := 86400
def localToSeconds (x : DT) (fold : Bool) : M Int := do
  let t ← seconds x
  let a := (← localSec t) - t
  let u1 := t - a
  let t1 ← localSec u1
  let mut b := t1 - u1
  if t1 == t then
    let u2 := if fold then u1 + dayS else u1 - dayS
    b := (← localSec u2) - u2
    if a == b then return u1
  let u2 := t - b
  if (← localSec u2) == t then return u2
  if t1 == t then return u1
  return if fold then min u1 u2 else max u1 u2
def zoneAt (t : Int) : M Value := do
  let b ← tm "localtime_r" t
  newZone (← mkDelta 0 (i64 b 40) 0) (some (fsDecode (← cstrAt (u64 b 48).toUSize)))
def zoneOfUtc (x : DT) : M Value := do zoneAt ((← seconds x) - epochSec)
def zoneOfLocal (x : DT) : M Value := do
  let a ← localToSeconds x x.fold
  let b ← localToSeconds x !x.fold
  zoneAt ((if b != a && decide (b > a) == x.fold then b else a) - epochSec)

def fromTm (cls : Value) (loc : Bool) (t us : Int) (tz : Value) : M Value := do
  let x := tmDt (← tm (if loc then "localtime_r" else "gmtime_r") t)
  let mut x := { x with s := min 59 x.s, us, tz }
  if loc && (tz matches .none) then
    let r ← seconds x
    let tr := r - (← localSec (epochSec + t - dayS)) - dayS
    if tr < 0 then if (← localSec (epochSec + t + tr)) == r then x := { x with fold := true }
  dtOf cls x
def roundEven (x : Float) : Float :=
  let r := x.round
  if (x - r).abs == 0.5 then 2.0 * (x / 2.0).round else r
def timeval (v : Value) : M (Int × Int) := do
  match v.prim with
  | .float f =>
    if f.isNaN then valueError "Invalid value NaN (not a number)"
    let whole := if f < 0 then f.ceil else f.floor
    let us := if f.isInf then 0 else roundEven ((f - whole) * 1e6)
    let (whole, us) := if us ≥ 1e6 then (whole + 1, us - 1e6) else if us < 0 then (whole - 1, us + 1e6) else (whole, us)
    if whole.abs ≥ 9.223372036854775808e18 then raise "OverflowError" "timestamp out of range for platform time_t"
    return (whole.toInt64.toInt, us.toInt64.toInt)
  | _ =>
    let n ← index v
    if n ≥ 1 <<< 63 || n < -(1 <<< 63) then raise "OverflowError" "timestamp out of range for platform time_t"
    return (n, 0)
def fromStamp (cls : Value) (loc : Bool) (v tz : Value) : M Value := do let (t, us) ← timeval v; fromTm cls loc t us tz
def now (cls : Value) (loc : Bool) (tz : Value) : M Value := do
  let n ← LeanPython.VM.clockNs 0
  fromTm cls loc (n / 1000000000) (n % 1000000000 / 1000) tz

-- ============================================================
-- ISO 8601
-- ============================================================

/-- Bytes of a text, with zeros after the end. -/
abbrev Txt := ByteArray
def at! (b : Txt) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0
def isDig (c : UInt8) : Bool := c ≥ 48 && c ≤ 57
def digits (b : Txt) (i n : Nat) : Option Int := Id.run do
  let mut r : Int := 0
  for k in [i:i + n] do
    let c := at! b k
    if !isDig c then return none
    r := r * 10 + (c.toNat - 48 : Nat)
  return some r
def parseDate (b : Txt) (len : Nat) : Option (Int × Int × Int) := do
  let y ← digits b 0 4
  let sep := at! b 4 == 45
  let p := if sep then 5 else 4
  if at! b p == 87 then
    let w ← digits b (p + 1) 2
    let p := p + 3
    let d ← if p < len then
        if sep && at! b p != 45 then none
        else digits b (if sep then p + 1 else p) 1
      else some 1
    match isoToYmd y w d with | .ok r => some r | .error _ => none
  else
    let m ← digits b p 2
    let p := p + 2
    if sep && at! b p != 45 then none
    let d ← digits b (if sep then p + 1 else p) 2
    return (y, m, d)
/-- `HH[:MM[:SS[.ffffff]]]` in the bytes from `i` to `e`; also tells whether something follows. -/
def parseHms (b : Txt) (i e : Nat) : Option (Int × Int × Int × Int × Bool) := Id.run do
  let mut p := i
  let mut v : Array Int := #[0, 0, 0]
  let mut sep := true
  let mut frac := false
  for k in [0:3] do
    let some x := digits b p 2 | return none
    v := v.set! k x
    p := p + 2
    let c := at! b p
    p := p + 1
    if k == 0 then sep := c == 58
    if p ≥ e then return some (v[0]!, v[1]!, v[2]!, 0, c != 0)
    else if sep && c == 58 then
      if k == 2 then frac := true
      continue
    else if c == 46 || c == 44 then frac := true; break
    else if !sep then p := p - 1
    else return none
  let _ := frac
  let n := min 6 (e - p)
  let some us := digits b p n | return none
  p := p + n
  while isDig (at! b p) do p := p + 1
  return some (v[0]!, v[1]!, v[2]!, us * 10 ^ (6 - n), at! b p != 0)
/-- Time of day, with the seconds and microseconds of the offset if there is one. -/
def parseTime (b : Txt) : Option (DT × Option (Int × Int)) := do
  let n := b.size
  let mut z := 0
  repeat
    let c := at! b z
    if c == 90 || c == 43 || c == 45 then break
    z := z + 1
    if z ≥ n then break
  let (h, mi, s, us, rest) ← parseHms b 0 z
  let x : DT := { h, mi, s, us }
  if z ≥ n then
    if rest then none else return (x, none)
  if at! b z == 90 then
    if at! b (z + 1) != 0 then none else return (x, some (0, 0))
  let sign : Int := if at! b z == 45 then -1 else 1
  let (h, mi, s, us, rest) ← parseHms b (z + 1) n
  if rest then none
  return (x, some (sign * (h * 3600 + mi * 60 + s), sign * us))
def zoneFor (o : Option (Int × Int)) : M Value := do
  match o with
  | none => return .none
  | some (0, _) => utcC.get
  | some (s, us) => newZone (← mkDelta 0 s us) none
def badIso {α : Type} (v : Value) : M α := do valueError s!"Invalid isoformat string: {← reprV v}"
def isoArg (v : Value) : M String := do
  match v.prim with | .str s | .wide s => return s | _ => typeError "fromisoformat: argument must be str"

/-- Where the date ends. -/
def sepAt (b : Txt) : Nat := Id.run do
  let n := b.size
  if n == 7 then return 7
  if at! b 4 == 45 then
    if at! b 5 == 87 then
      if n < 8 then return n + 1
      if n > 8 && at! b 8 == 45 then
        if n == 9 then return n + 1
        return if n > 10 && isDig (at! b 10) then 8 else 10
      return 8
    return 10
  if at! b 4 == 87 then
    let mut i := 7
    while i < n && isDig (at! b i) do i := i + 1
    if i < 9 then return i
    return if i % 2 == 0 then 7 else 8
  return 8

def dtFromIso (cls v : Value) : M Value := do
  let s ← isoArg v
  if lenP s < 7 then badIso v
  let mut s := s
  if hasSurr s then
    let cs := points s
    for p in [7, 8, 10] do
      if let some n := cs[p]? then if isSurrN n || reserved n then s := spell (cs.set! p 84).toList; break
    if hasSurr s then if (points s).any isSurrN then badIso v
  let b := s.toUTF8
  let p := sepAt b
  if p > b.size then badIso v
  let some (y, mo, d) := parseDate b p | badIso v
  let mut x : DT := {}
  let mut o := none
  if b.size > p then
    let c := at! b p
    let k := if c &&& 0x80 == 0 then 1 else match c &&& 0xF0 with | 0xE0 => 3 | 0xF0 => 4 | _ => 2
    let some (t, off) := parseTime (b.extract (p + k) b.size) | badIso v
    x := t
    o := off
  dtOf cls { x with y, mo, d, tz := ← zoneFor o }

-- ============================================================
-- Text
-- ============================================================

def dayNames : Array String := #["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]
def monNames : Array String := #["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
def ctime (x : DT) : String :=
  let d := toString x.d
  s!"{dayNames[(weekday x.y x.mo x.d).toNat]!} {monNames[(x.mo - 1).toNat]!} {if d.length < 2 then " " ++ d else d} {pad 2 x.h}:{pad 2 x.mi}:{pad 2 x.s} {pad 4 x.y}"
def dateText (x : DT) : String := s!"{pad 4 x.y}-{pad 2 x.mo}-{pad 2 x.d}"
def clockText (x : DT) (spec : Value) (nth : Nat) : M String := do
  let sp ← match spec.prim with
    | .str s | .wide s => pure s
    | _ => if spec matches .unbound then pure "auto" else typeError s!"isoformat() argument {nth} must be str, not {← nameOf spec}"
  let base := s!"{pad 2 x.h}:{pad 2 x.mi}:{pad 2 x.s}"
  match if sp == "auto" then (if x.us == 0 then "seconds" else "microseconds") else sp with
  | "hours" => return pad 2 x.h
  | "minutes" => return s!"{pad 2 x.h}:{pad 2 x.mi}"
  | "seconds" => return base
  | "milliseconds" => return s!"{base}.{pad 3 (x.us / 1000)}"
  | "microseconds" => return s!"{base}.{pad 6 x.us}"
  | _ => valueError "Unknown timespec value"

def strArg' (v : Value) (fn : String) : M String := do
  match v.prim with | .str s | .wide s => return s | _ => typeError s!"{fn}() argument 1 must be str, not {← nameOf v}"

/-- `strftime`, after replacing the directives that only this module knows. -/
def strftime (v : Value) (x : DT) (fmt : String) (tuple arg : Value) : M Value := do
  let _ := v
  let mut out := ""
  let mut cs := fmt.toList
  repeat
    match cs with
    | [] => break
    | '%' :: 'z' :: r => out := out ++ (← offsetText x.tz arg ""); cs := r
    | '%' :: ':' :: 'z' :: r => out := out ++ (← offsetText x.tz arg ":"); cs := r
    | '%' :: 'Z' :: r =>
      match ← tzName x.tz arg with
      | .none => pure ()
      | n =>
        let some n := ((← callMeth n "replace" #[.lit "%", .lit "%%"]).prim).text? | typeError "tzname.replace() did not return a string"
        out := out ++ n
      cs := r
    | '%' :: 'f' :: r => out := out ++ pad 6 x.us; cs := r
    | '%' :: ch :: r => out := (out.push '%').push ch; cs := r
    | ch :: r => out := out.push ch; cs := r
  call (← getattr (← importModule "time") "strftime") #[mkText out, tuple]

def timeTuple (x : DT) (dst : Int) : M Value := do
  call (← getattr (← importModule "time") "struct_time") #[.tuple (#[x.y, x.mo, x.d, x.h, x.mi, x.s, weekday x.y x.mo x.d, beforeMonth x.y x.mo + x.d, dst].map Value.int)]

-- ============================================================
-- Comparison and hashing
-- ============================================================

def ord (op : CmpOp) (c : Ordering) : Value := .bool (match op with
  | .eq => c == .eq | .notEq => c != .eq | .lt => c == .lt | .ltE => c != .gt | .gt => c == .gt | _ => c != .lt)
def cmpI (a b : Int) : Ordering := if a < b then .lt else if a == b then .eq else .gt
def cmpDt (a b : DT) : Ordering :=
  (cmpI a.y b.y).then <| (cmpI a.mo b.mo).then <| (cmpI a.d b.d).then <| (cmpI a.h b.h).then <| (cmpI a.mi b.mi).then <| (cmpI a.s b.s).then (cmpI a.us b.us)
def ops : List (String × CmpOp) := [("__eq__", .eq), ("__ne__", .notEq), ("__lt__", .lt), ("__le__", .ltE), ("__gt__", .gt), ("__ge__", .gtE)]
def isEqOp (op : CmpOp) : Bool := op == .eq || op == .notEq
def sameOffset (a b : Value) : M Bool := do
  if (← a.is b) then return true
  if (a matches .none) || (b matches .none) then return false
  return (← td a) == (← td b)

def data (x : DT) (time : Bool) : ByteArray :=
  let b (n : Int) : UInt8 := n.toNat.toUInt8
  let t : ByteArray := ⟨#[b x.h, b x.mi, b x.s, b (x.us / 65536), b (x.us / 256 % 256), b (x.us % 256)]⟩
  let d : ByteArray := ⟨#[b (x.y / 256), b (x.y % 256), b x.mo, b x.d]⟩
  if time then t else d ++ t
def ofData (b : ByteArray) (time : Bool) : DT :=
  let g (i : Nat) : Int := (at! b i).toNat
  if time then { h := g 0 % 128, mi := g 1, s := g 2, us := (g 3 * 256 + g 4) * 256 + g 5, fold := g 0 ≥ 128 }
  else { y := g 0 * 256 + g 1, mo := g 2 % 128, d := g 3, h := g 4, mi := g 5, s := g 6, us := (g 7 * 256 + g 8) * 256 + g 9, fold := g 2 ≥ 128 }
def orHigh (b : ByteArray) (i : Nat) : ByteArray := b.set! i (at! b i ||| 0x80)
def state (x : DT) (time : Bool) (proto : Int) : Value :=
  let b := data x time
  let b := if proto > 3 && x.fold then orHigh b (if time then 0 else 2) else b
  .tuple (if x.tz matches .none then #[.bytes b] else #[.bytes b, x.tz])

def flipOffset (v : Value) : M Value := do let x ← dt v; utcoffset (← newDt { x with fold := !x.fold } (typeOf v))
/-- Inter-zone comparison is never equal in a repeated or skipped hour. -/
def pep495 (a b oa ob : Value) : M Bool := do
  if !(← sameOffset (← flipOffset a) oa) then return true
  return !(← sameOffset (← flipOffset b) ob)

def dtSub (a b : Value) : M Value := do
  let x ← dt a
  let y ← dt b
  let mut off : Int := 0
  if !(← x.tz.is y.tz) then
    let o1 ← utcoffset a
    let o2 ← utcoffset b
    if (o1 matches .none) != (o2 matches .none) then typeError "can't subtract offset-naive and offset-aware datetimes"
    if !(o1 matches .none) then off := (← td o1).total - (← td o2).total
  let n := ((toOrd x.y x.mo x.d - toOrd y.y y.mo y.d) * 86400 + (x.h - y.h) * 3600 + (x.mi - y.mi) * 60 + (x.s - y.s)) * 1000000 + (x.us - y.us)
  ofUs (n - off)
def dtCmp (op : CmpOp) (a b : Value) : M Value := do
  if !(← isA b dtT) then
    if ← isA b dateT then
      if op == .eq then return .bool false
      if op == .notEq then return .bool true
      typeError s!"can't compare {← nameOf a} to {← nameOf b}"
    return .notImpl
  let x ← dt a
  let y ← dt b
  if (← x.tz.is y.tz) then return ord op (cmpDt x y)
  let o1 ← utcoffset a
  let o2 ← utcoffset b
  let settle (c : Ordering) : M Value := do
    if isEqOp op && c == .eq then if ← pep495 a b o1 o2 then return ord op .gt
    return ord op c
  if ← sameOffset o1 o2 then settle (cmpDt x y)
  else if !(o1 matches .none) && !(o2 matches .none) then settle (cmpI (← td (← dtSub a b)).total 0)
  else if op == .eq then return .bool false
  else if op == .notEq then return .bool true
  else typeError "can't compare offset-naive and offset-aware datetimes"
def timeUs (x : DT) : Int := ((x.h * 60 + x.mi) * 60 + x.s) * 1000000 + x.us
def timeCmp (op : CmpOp) (a b : Value) : M Value := do
  if !(← isA b timeT) then return .notImpl
  let x ← dt a
  let y ← dt b
  if (← x.tz.is y.tz) then return ord op (cmpDt x y)
  let o1 ← tzCall x.tz "utcoffset" .none
  let o2 ← tzCall y.tz "utcoffset" .none
  if ← sameOffset o1 o2 then return ord op (cmpDt x y)
  if !(o1 matches .none) && !(o2 matches .none) then
    -- whole seconds first, as the offsets may have a fraction
    let sec (x : DT) (o : TD) : Int := timeUs x / 1000000 - o.d * 86400 - o.s
    return ord op ((cmpI (sec x (← td o1)) (sec y (← td o2))).then (cmpI x.us y.us))
  if op == .eq then return .bool false
  if op == .notEq then return .bool true
  typeError "can't compare offset-naive and offset-aware times"

def hashInt' (h : UInt64) : Value := .int h.toInt64.toInt
def deltaHash (x : TD) : M UInt64 := hashV (.tuple #[.int x.d, .int x.s, .int x.us])
def usTd (n : Int) : TD := { d := n / 86400000000, s := n / 1000000 % 86400, us := n % 1000000 }

-- ============================================================
-- timedelta arithmetic
-- ============================================================

/-- `a / b` rounded to the nearest, halves to the even one. -/
def divNearest (a b : Int) : M Int := do
  if b == 0 then raise "ZeroDivisionError" "integer division or modulo by zero"
  let (a, b) := if b < 0 then (-a, -b) else (a, b)
  let q := a / b
  let r := a % b
  return if 2 * r > b || (2 * r == b && q % 2 != 0) then q + 1 else q
def ratio (f : Float) (v : Value := .none) : M (Int × Int) := do
  if v matches .obj .. then
    -- a subclass may have its own method
    let r ← callMeth v "as_integer_ratio" #[]
    let .tuple t := r.prim | typeError s!"unexpected return type from as_integer_ratio(): expected tuple, got '{← nameOf r}'"
    if t.size != 2 then valueError "as_integer_ratio() must return a 2-tuple"
    return (← index t[0]!, ← index t[1]!)
  if f.isNaN then valueError "cannot convert NaN to integer ratio"
  if f.isInf then raise "OverflowError" "cannot convert Infinity to integer ratio"
  let (n, d) := floatRatio f
  let g := Nat.gcd n d
  return (if f < 0 then -((n / g : Nat) : Int) else (n / g : Nat), (d / g : Nat))
def trunc (f : Float) : Float := if f < 0 then f.ceil else f.floor
def intOfFloat (f : Float) : M Int := do
  if f.isNaN then valueError "cannot convert float NaN to integer"
  if f.isInf then raise "OverflowError" "cannot convert float infinity to integer"
  return (← ratio f).1

def deltaNew (cls : Value) (a : Array Value) : M Value := do
  let mut n : Int := 0
  let mut left : Float := 0
  for (i, tag, k) in [(2, "microseconds", (1 : Int)), (3, "milliseconds", 1000), (1, "seconds", 1000000), (4, "minutes", 60000000),
      (5, "hours", 3600000000), (0, "days", 86400000000), (6, "weeks", 604800000000)] do
    let v := a[i]!
    if v matches .unbound then continue
    match v.prim with
    | .int x => n := n + x * k
    | .bool x => if x then n := n + k
    | .float f =>
      let w := trunc f
      n := n + (← intOfFloat w) * k
      let fr := f - w
      if fr != 0 then
        let p := Float.ofInt k * fr
        let w := trunc p
        n := n + (← intOfFloat w)
        left := left + (p - w)
    | _ => typeError s!"unsupported type for timedelta {tag} component: {← nameOf v}"
  if left != 0 then
    let mut w := left.round
    if (w - left).abs == 0.5 then
      let odd : Float := if n % 2 != 0 then 1 else 0
      w := 2.0 * ((left + odd) * 0.5).round - odd
    n := n + (← intOfFloat w)
  ofUs n cls

def initDelta : BaseIO Unit := do
  let t := deltaT
  let names := "days=, seconds=, microseconds=, milliseconds=, minutes=, hours=, weeks="
  let sig := parseSig names
  regStatic t "__new__" fun a kw => do
    let some cls := a[0]? | typeError "timedelta.__new__(): not enough arguments"
    deltaNew cls (← bindSig "__new__" "__new__" sig (a.extract 1 a.size) kw)
  let field (n : String) (f : TD → Int) : BaseIO Unit := regGet t n (fun v => do return .int (f (← td v))) none true
  field "days" (·.d)
  field "seconds" (·.s)
  field "microseconds" (·.us)
  for (n, op) in ops do
    reg t n fun a _ => do
      if !(← isA a[1]! deltaT) then return .notImpl
      return ord op (cmpI (← td a[0]!).total (← td a[1]!).total)
  reg t "__hash__" fun a _ => do return hashInt' (← deltaHash (← td a[0]!))
  let both (n : String) (f : Int → Int → M Value) (rev : Bool := false) : BaseIO Unit := reg t n fun a _ => do
    if !(← isA a[1]! deltaT) then return .notImpl
    let x := (← td a[0]!).total
    let y := (← td a[1]!).total
    if rev then f y x else f x y
  both "__add__" fun x y => ofUs (x + y)
  both "__radd__" (fun x y => ofUs (x + y)) true
  both "__sub__" fun x y => ofUs (x - y)
  both "__rsub__" (fun x y => ofUs (x - y)) true
  let modu (x y : Int) : M Value := do
    if y == 0 then raise "ZeroDivisionError" "integer modulo by zero"
    ofUs (x.fmod y)
  both "__mod__" modu
  both "__rmod__" modu true
  let dm (x y : Int) : M Value := do
    if y == 0 then raise "ZeroDivisionError" "integer division or modulo by zero"
    return .tuple #[.int (x.fdiv y), ← ofUs (x.fmod y)]
  both "__divmod__" dm
  both "__rdivmod__" dm true
  for n in ["__mul__", "__rmul__"] do
    reg t n fun a _ => do
      let x := (← td a[0]!).total
      match a[1]!.prim with
      | .int k => ofUs (x * k)
      | .bool k => ofUs (if k then x else 0)
      | .float f => do
        let (p, q) ← ratio f a[1]!
        ofUs (← divNearest (x * p) q)
      | _ => return .notImpl
  reg t "__floordiv__" fun a _ => do
    let x := (← td a[0]!).total
    if ← isA a[1]! deltaT then return ← binop .floorDiv (.int x) (.int (← td a[1]!).total)
    match a[1]!.prim with
    | .int _ | .bool _ => ofUs (← index (← binop .floorDiv (.int x) (.int (← index a[1]!))))
    | _ => return .notImpl
  reg t "__truediv__" fun a _ => do
    let x := (← td a[0]!).total
    if ← isA a[1]! deltaT then return ← binop .div (.int x) (.int (← td a[1]!).total)
    match a[1]!.prim with
    | .int _ | .bool _ => ofUs (← divNearest x (← index a[1]!))
    | .float f => do
      let (p, q) ← ratio f a[1]!
      ofUs (← divNearest (x * q) p)
    | _ => return .notImpl
  for n in ["__rfloordiv__", "__rtruediv__"] do reg t n fun _ _ => return .notImpl
  let neg (x : TD) : M Value := mkDelta (-x.d) (-x.s) (-x.us)
  reg t "__neg__" fun a _ => do neg (← td a[0]!)
  reg t "__pos__" fun a _ => do newDelta (← td a[0]!)
  reg t "__abs__" fun a _ => do let x ← td a[0]!; if x.d < 0 then neg x else newDelta x
  reg t "__bool__" fun a _ => do return .bool ((← td a[0]!) != {})
  reg t "__repr__" fun a _ => do
    let x ← td a[0]!
    let parts := [("days", x.d), ("seconds", x.s), ("microseconds", x.us)].filterMap fun (n, k) => if k != 0 then some s!"{n}={k}" else none
    return mkText s!"{← nameOf a[0]!}({if parts.isEmpty then "0" else ", ".intercalate parts})"
  reg t "__str__" fun a _ => do
    let x ← td a[0]!
    let days := if x.d == 0 then "" else s!"{x.d} day{if x.d.natAbs == 1 then "" else "s"}, "
    return mkText s!"{days}{x.s / 3600}:{pad 2 (x.s / 60 % 60)}:{pad 2 (x.s % 60)}{if x.us != 0 then "." ++ pad 6 x.us else ""}"
  regS t "total_seconds" "" fun v _ => do binop .div (.int (← td v).total) (.int 1000000)
  regS t "__reduce__" "" fun v _ => do
    let x ← td v
    return .tuple #[typeOf v, .tuple #[.int x.d, .int x.s, .int x.us]]

-- ============================================================
-- date
-- ============================================================

/-- State kept by `pickle`, given as bytes or as text decoded from latin-1. -/
def pickled? (v : Value) (size : Nat) (sane : ByteArray → Bool) (what : String) : M (Option ByteArray) := do
  match v.prim with
  | .bytes b => return if b.size == size && sane b then some b else none
  | .str s | .wide s =>
    if lenP s != size then return none
    let cs := (points s).toList
    if !sane ⟨(cs.map fun n => if n > 255 then (if what == "a time" then 24 else 0) else n.toUInt8).toArray⟩ then return none
    if cs.any (· > 255) then
      valueError s!"Failed to encode latin1 string when unpickling {what} object. pickle.load(data, encoding='latin1') is assumed."
    return some ⟨(cs.map (·.toUInt8)).toArray⟩
  | _ => return none
def saneMonth (b : ByteArray) : Bool := let m := (at! b 2).toNat % 128; 1 ≤ m && m ≤ 12
def intOr (v : Value) (d : Int) : M Int := do if v matches .unbound then return d else cInt v

def initDate : BaseIO Unit := do
  let t := dateT
  let sig := parseSig "year:i, month:i, day:i"
  regStatic t "__new__" fun a kw => do
    let some cls := a[0]? | typeError "date.__new__(): not enough arguments"
    let a := a.extract 1 a.size
    if a.size == 1 then
      if let some b ← pickled? a[0]! 4 (fun b => 1 ≤ at! b 2 && at! b 2 ≤ 12) "a date" then return ← mkInst cls { ofData b false with fold := false, h := 0 }
    let a ← bindSig "function" "function" sig a kw
    newDate (← cInt a[0]!) (← cInt a[1]!) (← cInt a[2]!) cls
  let field (t : Value) (n : String) (f : DT → Int) : BaseIO Unit := regGet t n fun v => do return .int (f (← dt v))
  field t "year" (·.y)
  field t "month" (·.mo)
  field t "day" (·.d)
  for (n, op) in ops do
    reg t n fun a _ => do
      if !(← isA a[1]! dateT) then return .notImpl
      let k (x : DT) : DT := { y := x.y, mo := x.mo, d := x.d }
      return ord op (cmpDt (k (← dt a[0]!)) (k (← dt a[1]!)))
  reg t "__hash__" fun a _ => do return hashInt' (hashBytes ((data (← dt a[0]!) false).extract 0 4))
  let add (v o : Value) (f : Int) : M Value := do
    let x ← dt v
    let (y, m, d) ← normDate x.y x.mo (x.d + f * (← td o).d)
    dateOf (typeOf v) y m d
  for n in ["__add__", "__radd__"] do
    reg t n fun a _ => do
      if (← isA a[0]! dtT) || (← isA a[1]! dtT) || !(← isA a[1]! deltaT) then return .notImpl
      add a[0]! a[1]! 1
  let sub (a b : Value) : M Value := do
    if (← isA a dtT) || (← isA b dtT) || !(← isA a dateT) then return .notImpl
    if ← isA b dateT then
      let x ← dt a
      let y ← dt b
      return ← newDelta { d := toOrd x.y x.mo x.d - toOrd y.y y.mo y.d }
    if ← isA b deltaT then return ← add a b (-1)
    return .notImpl
  reg t "__sub__" fun a _ => sub a[0]! a[1]!
  reg t "__rsub__" fun a _ => sub a[1]! a[0]!
  reg t "__repr__" fun a _ => do let x ← dt a[0]!; return mkText s!"{← nameOf a[0]!}({x.y}, {x.mo}, {x.d})"
  reg t "__str__" fun a _ => callMeth a[0]! "isoformat" #[]
  regSClass t "fromtimestamp" "timestamp, /" fun cls a => do
    let n ← match a[0]!.prim with
      | .float f => do
        if f.isNaN then valueError "Invalid value NaN (not a number)"
        if f.abs ≥ 9.3e18 then raise "OverflowError" "timestamp out of range for platform time_t"
        intOfFloat f.floor
      | _ => index a[0]!
    let x := tmDt (← tm "localtime_r" n)
    dateOf cls x.y x.mo x.d
  regSClass t "today" "" fun cls _ => do callMeth cls "fromtimestamp" #[← call (← getattr (← importModule "time") "time") #[]]
  regSClass t "fromordinal" "ordinal, /" fun cls a => do
    let n ← cInt a[0]!
    if n < 1 then valueError "ordinal must be >= 1"
    let (y, m, d) := ofOrd n
    dateOf cls y m d
  regSClass t "fromisoformat" "string, /" fun cls a => do
    let b := (← isoArg a[0]!).toUTF8
    if b.size != 7 && b.size != 8 && b.size != 10 then badIso a[0]!
    let some (y, m, d) := parseDate b b.size | badIso a[0]!
    dateOf cls y m d
  regSClass t "fromisocalendar" "year:i, week:i, day:i" fun cls a => do
    let g (v : Value) : M Int := do try cInt v catch e => if ← isExc e "OverflowError" then valueError "ISO calendar component out of range" else throw e
    let y ← g a[0]!
    let w ← g a[1]!
    let d ← g a[2]!
    match isoToYmd y w d with
    | .ok (y, m, d) => dateOf cls y m d
    | .error .year => valueError s!"Year is out of range: {y}"
    | .error .week => valueError s!"Invalid week: {w}"
    | .error .day => valueError s!"Invalid day: {d} (range is [1, 7])"
  regS t "ctime" "" fun v _ => do return mkText (ctime (← dt v))
  regS t "strftime" "format" fun v a => do
    let f ← strArg' a[0]! "strftime"
    strftime v (← dt v) f (← callMeth v "timetuple" #[]) v
  regS t "__format__" "format, /" fun v a => do
    let f ← strArg' a[0]! "__format__"
    if f.isEmpty then return mkText (← strV v)
    callMeth v "strftime" #[a[0]!]
  regS t "timetuple" "" fun v _ => do timeTuple (← dt v) (-1)
  regS t "isocalendar" "" fun v _ => do
    let x ← dt v
    let today := toOrd x.y x.mo x.d
    let mut y := x.y
    let mut monday := isoMonday y
    if today < monday then
      y := y - 1
      monday := isoMonday y
    let mut w := (today - monday) / 7
    if w ≥ 52 && today ≥ isoMonday (y + 1) then
      y := y + 1
      w := 0
    newObj isoT (.tuple #[.int y, .int (w + 1), .int ((today - monday) % 7 + 1)])
  regS t "isoformat" "" fun v _ => do return mkText (dateText (← dt v))
  regS t "isoweekday" "" fun v _ => do let x ← dt v; return .int (weekday x.y x.mo x.d + 1)
  regS t "weekday" "" fun v _ => do let x ← dt v; return .int (weekday x.y x.mo x.d)
  regS t "toordinal" "" fun v _ => do let x ← dt v; return .int (toOrd x.y x.mo x.d)
  regS t "replace" "year:i=, month:i=, day:i=" fun v a => do
    let x ← dt v
    dateOf (typeOf v) (← intOr a[0]! x.y) (← intOr a[1]! x.mo) (← intOr a[2]! x.d)
  regS t "__reduce__" "" fun v _ => do return .tuple #[typeOf v, .tuple #[.bytes ((data (← dt v) false).extract 0 4)]]
  -- result of `isocalendar`
  regS isoT "__reduce__" "" fun v _ => do return .tuple #[tupleT, .tuple #[.tuple (← toArr v)]]
  regNew isoT "year, week, weekday" fun _ a => do
    newObj isoT (.tuple (← a.mapM fun x => do return .int (← cInt x)))
  for (n, i) in [("year", 0), ("week", 1), ("weekday", 2)] do regGet isoT n fun v => do getitem v (.int (i : Nat))
  reg isoT "__repr__" fun a _ => do
    let x ← (← toArr a[0]!).mapM strV
    return mkText s!"{← nameOf a[0]!}(year={x[0]!}, week={x[1]!}, weekday={x[2]!})"

-- ============================================================
-- tzinfo and timezone
-- ============================================================

def initZones : BaseIO Unit := do
  let t := tzT
  regStatic t "__new__" fun a _ => do
    let some cls := a[0]? | typeError "tzinfo.__new__(): not enough arguments"
    newObj cls .unbound
  for n in ["tzname", "utcoffset", "dst"] do
    regS t n "dt, /" fun _ _ => raise "NotImplementedError" s!"a tzinfo subclass must implement {n}()"
  regS t "fromutc" "dt, /" fun v a => do
    let d := a[0]!
    if !(← isA d dtT) then typeError "fromutc: argument must be a datetime"
    let x ← dt d
    if !(← x.tz.is v) then valueError "fromutc: dt.tzinfo is not self"
    let off ← utcoffset d
    if off matches .none then valueError "fromutc: non-None utcoffset() result required"
    let dst ← tzCall x.tz "dst" d
    if dst matches .none then valueError "fromutc: non-None dst() result required"
    let r ← dtAdd d (usTd ((← td off).total - (← td dst).total)) 1
    let dst ← tzCall x.tz "dst" r
    if dst matches .none then valueError "fromutc: tz.dst() gave inconsistent results; cannot convert"
    let s ← td dst
    if s == {} then return r
    dtAdd r s 1
  regS t "__reduce__" "" fun v _ => do
    let args ← match ← tryAttr v "__getinitargs__" with | some f => call f #[] | none => pure (.tuple #[])
    return .tuple #[typeOf v, args, ← callMeth v "__getstate__" #[]]
  let t := zoneT
  let zone (v : Value) : M Zone := cellOf v
  regNew t "offset, name=" fun _ a => do
    if !(← isA a[0]! deltaT) then typeError s!"timezone() argument 1 must be datetime.timedelta, not {← nameOf a[0]!}"
    let n ← match a[1]!.prim with
      | .str s | .wide s => pure (some s)
      | _ => if a[1]! matches .unbound then pure none else typeError s!"timezone() argument 2 must be str, not {← nameOf a[1]!}"
    newZone a[0]! n
  for (n, op) in ops do
    reg t n fun a _ => do
      if !isEqOp op || !(← isA a[1]! zoneT) then return .notImpl
      return ord op (cmpI (← td (← zone a[0]!).offset).total (← td (← zone a[1]!).offset).total)
  reg t "__hash__" fun a _ => do return hashInt' (← deltaHash (← td (← zone a[0]!).offset))
  reg t "__repr__" fun a _ => do
    let n ← nameOf a[0]!
    if (← a[0]!.is (← utcC.get)) then return mkText (n ++ ".utc")
    let z ← zone a[0]!
    match z.name with
    | none => return mkText s!"{n}({← reprV z.offset})"
    | some s => return mkText s!"{n}({← reprV z.offset}, {← reprV (mkText s)})"
  let text (v : Value) : M Value := do
    let z ← zone v
    if let some s := z.name then return mkText s
    let x ← td z.offset
    return mkText (if x == {} then "UTC" else "UTC" ++ signedText x ":")
  reg t "__str__" fun a _ => text a[0]!
  regS t "tzname" "dt, /" fun v a => do checkArg a[0]! "tzname"; text v
  regS t "utcoffset" "dt, /" fun v a => do checkArg a[0]! "utcoffset"; return (← zone v).offset
  regS t "dst" "dt, /" fun _ a => do checkArg a[0]! "dst"; return .none
  regS t "fromutc" "dt, /" fun v a => do
    if !(← isA a[0]! dtT) then typeError "fromutc: argument must be a datetime"
    if !(← (← dt a[0]!).tz.is v) then valueError "fromutc: dt.tzinfo is not self"
    dtAdd a[0]! (← td (← zone v).offset) 1
  regS t "__getinitargs__" "" fun v _ => do
    let z ← zone v
    return .tuple (match z.name with | none => #[z.offset] | some s => #[z.offset, mkText s])

-- ============================================================
-- time and datetime
-- ============================================================

def foldArg (v : Value) (d : Bool) : M Bool := do
  if v matches .unbound then return d
  let n ← cInt v
  if n != 0 && n != 1 then valueError "fold must be either 0 or 1"
  return n == 1
/-- Fields given to a constructor; the fold is looked at last. -/
def withFold (v : Value) (mk : Bool → M Value) : M Value := do
  if v matches .unbound then return ← mk false
  let n ← cInt v
  let r ← mk (n == 1)
  if n != 0 && n != 1 then valueError "fold must be either 0 or 1"
  return r
def reprTail (x : DT) : M (Array String) := do
  return (if x.fold then #["fold=1"] else #[]) ++ (← if x.tz matches .none then pure #[] else do pure #[s!"tzinfo={← reprV x.tz}"])

def initTime : BaseIO Unit := do
  let t := timeT
  let sig := parseSig "hour:i=, minute:i=, second:i=, microsecond:i=, tzinfo=, *, fold:i="
  regStatic t "__new__" fun a kw => do
    let some cls := a[0]? | typeError "time.__new__(): not enough arguments"
    let a := a.extract 1 a.size
    if a.size == 1 || a.size == 2 then
      if let some b ← pickled? a[0]! 6 (fun b => (at! b 0).toNat % 128 < 24) "a time" then
        let tz := (a[1]?).getD .none
        if !(tz matches .none) && !(← isA tz tzT) then typeError "bad tzinfo state arg"
        return ← mkInst cls { ofData b true with tz }
    let a ← bindSig "function" "function" sig a kw
    let x : DT := { h := ← intOr a[0]! 0, mi := ← intOr a[1]! 0, s := ← intOr a[2]! 0, us := ← intOr a[3]! 0, tz := dUnb a[4]! .none }
    withFold a[5]! fun fold => newTime { x with fold } cls
  for t in [timeT, dtT] do
    let field (n : String) (f : DT → Value) : BaseIO Unit := regGet t n fun v => do return f (← dt v)
    field "hour" (.int ·.h)
    field "minute" (.int ·.mi)
    field "second" (.int ·.s)
    field "microsecond" (.int ·.us)
    field "tzinfo" (·.tz)
    field "fold" fun x => .int (if x.fold then 1 else 0)
    let time := isCls t timeT
    let arg (v : Value) : Value := if time then .none else v
    regS t "utcoffset" "" fun v _ => do tzCall (← dt v).tz "utcoffset" (arg v)
    regS t "dst" "" fun v _ => do tzCall (← dt v).tz "dst" (arg v)
    regS t "tzname" "" fun v _ => do tzName (← dt v).tz (arg v)
    regS t "__reduce_ex__" "protocol, /" fun v a => do return .tuple #[typeOf v, state (← dt v) time (← cInt a[0]!)]
    regS t "__reduce__" "" fun v _ => do return .tuple #[typeOf v, state (← dt v) time 2]
    reg t "__hash__" fun a _ => do
      let x ← dt a[0]!
      let v ← if x.fold then mkInst (typeOf a[0]!) { x with fold := false } else pure a[0]!
      match ← tzCall x.tz "utcoffset" (arg v) with
      | .none => return hashInt' (hashBytes (data x time))
      | o => return hashInt' (← deltaHash (usTd ((if time then 0 else toOrd x.y x.mo x.d * 86400000000) + timeUs x - (← td o).total)))
  for (n, op) in ops do reg t n fun a _ => timeCmp op a[0]! a[1]!
  reg t "__repr__" fun a _ => do
    let x ← dt a[0]!
    let base := if x.us != 0 then #[x.h, x.mi, x.s, x.us] else if x.s != 0 then #[x.h, x.mi, x.s] else #[x.h, x.mi]
    let tail := (← reprTail x).reverse
    return mkText s!"{← nameOf a[0]!}({", ".intercalate (base.map toString ++ tail).toList})"
  reg t "__str__" fun a _ => callMeth a[0]! "isoformat" #[]
  regS t "isoformat" "timespec=" fun v a => do
    let x ← dt v
    return mkText ((← clockText x a[0]! 1) ++ (← offsetText x.tz .none ":"))
  regS t "strftime" "format" fun v a => do
    let f ← strArg' a[0]! "strftime"
    let x ← dt v
    strftime v x f (.tuple (#[1900, 1, 1, x.h, x.mi, x.s, 0, 1, -1].map Value.int)) .none
  regS t "__format__" "format, /" fun v a => do
    let f ← strArg' a[0]! "__format__"
    if f.isEmpty then return mkText (← strV v)
    callMeth v "strftime" #[a[0]!]
  regS t "replace" "hour:i=, minute:i=, second:i=, microsecond:i=, tzinfo=, *, fold:i=" fun v a => do
    let x ← dt v
    timeOf (typeOf v) { x with h := ← intOr a[0]! x.h, mi := ← intOr a[1]! x.mi, s := ← intOr a[2]! x.s, us := ← intOr a[3]! x.us, tz := dUnb a[4]! x.tz, fold := ← foldArg a[5]! x.fold }
  regSClass t "fromisoformat" "string, /" fun cls a => do
    let b := (← isoArg a[0]!).toUTF8
    let b := if at! b 0 == 84 then b.extract 1 b.size else b
    let some (x, o) := parseTime b | badIso a[0]!
    timeOf cls { x with tz := ← zoneFor o }

def initDatetime : BaseIO Unit := do
  let t := dtT
  let names := "year:i, month:i, day:i, hour:i=, minute:i=, second:i=, microsecond:i=, tzinfo=, *, fold:i="
  let sig := parseSig names
  regStatic t "__new__" fun a kw => do
    let some cls := a[0]? | typeError "datetime.__new__(): not enough arguments"
    let a := a.extract 1 a.size
    if a.size == 1 || a.size == 2 then
      if let some b ← pickled? a[0]! 10 saneMonth "a datetime" then
        let tz := (a[1]?).getD .none
        if !(tz matches .none) && !(← isA tz tzT) then typeError "bad tzinfo state arg"
        return ← mkInst cls { ofData b false with tz }
    let a ← bindSig "function" "function" sig a kw
    let x : DT := {
      y := ← cInt a[0]!, mo := ← cInt a[1]!, d := ← cInt a[2]!, h := ← intOr a[3]! 0, mi := ← intOr a[4]! 0, s := ← intOr a[5]! 0, us := ← intOr a[6]! 0
      tz := dUnb a[7]! .none }
    withFold a[8]! fun fold => newDt { x with fold } cls
  for (n, op) in ops do reg t n fun a _ => dtCmp op a[0]! a[1]!
  let add (a b : Value) : M Value := do if ← isA b deltaT then dtAdd a (← td b) 1 else return .notImpl
  reg t "__add__" fun a _ => add a[0]! a[1]!
  reg t "__radd__" fun a _ => add a[0]! a[1]!
  let sub (a b : Value) : M Value := do
    if !(← isA a dtT) then return .notImpl
    if ← isA b dtT then return ← dtSub a b
    if ← isA b deltaT then return ← dtAdd a (← td b) (-1)
    return .notImpl
  reg t "__sub__" fun a _ => sub a[0]! a[1]!
  reg t "__rsub__" fun a _ => sub a[1]! a[0]!
  reg t "__repr__" fun a _ => do
    let x ← dt a[0]!
    let base := #[x.y, x.mo, x.d, x.h, x.mi] ++ (if x.us != 0 then #[x.s, x.us] else if x.s != 0 then #[x.s] else #[])
    return mkText s!"{← nameOf a[0]!}({", ".intercalate (base.map toString ++ (← reprTail x)).toList})"
  reg t "__str__" fun a _ => callMeth a[0]! "isoformat" #[.lit " "]
  regS t "isoformat" "sep=, timespec=" fun v a => do
    let sep ← match a[0]!.prim with
      | .str s | .wide s => match (points s).toList with | [ch] => pure ch | _ => typeError s!"isoformat() argument 1 must be a unicode character, not {← nameOf a[0]!}"
      | _ => if a[0]! matches .unbound then pure 84 else typeError s!"isoformat() argument 1 must be a unicode character, not {← nameOf a[0]!}"
    let x ← dt v
    return mkText (pushN (dateText x) sep ++ (← clockText x a[1]! 2) ++ (← offsetText x.tz v ":"))
  regSClass t "now" "tz=" fun cls a => do
    let tz := dUnb a[0]! .none
    checkTz tz
    let r ← now cls (tz matches .none) tz
    if tz matches .none then return r else callMeth tz "fromutc" #[r]
  regSClass t "utcnow" "" fun cls _ => do
    issue "DeprecationWarning" "datetime.datetime.utcnow() is deprecated and scheduled for removal in a future version. Use timezone-aware objects to represent datetimes in UTC: datetime.datetime.now(datetime.UTC)."
    now cls false .none
  regSClass t "fromtimestamp" "timestamp, tz=" fun cls a => do
    let tz := dUnb a[1]! .none
    checkTz tz
    let r ← fromStamp cls (tz matches .none) a[0]! tz
    if tz matches .none then return r else callMeth tz "fromutc" #[r]
  regSClass t "utcfromtimestamp" "timestamp, /" fun cls a => do
    issue "DeprecationWarning" "datetime.datetime.utcfromtimestamp() is deprecated and scheduled for removal in a future version. Use timezone-aware objects to represent datetimes in UTC: datetime.datetime.fromtimestamp(timestamp, datetime.UTC)."
    fromStamp cls false a[0]! .none
  regSClass t "strptime" "date_string, format, /" fun cls a => do
    for h : i in [0:a.size] do
      if !(a[i].prim matches .str _ | .wide _) then typeError s!"strptime() argument {i + 1} must be str, not {← nameOf a[i]}"
    callMeth (← importModule "_strptime") "_strptime_datetime" #[cls, a[0]!, a[1]!]
  regSClass t "combine" "date=, time=, tzinfo=" fun cls a => do
    -- one after the other, as `PyArg_ParseTupleAndKeywords` does
    if a[0]! matches .unbound then typeError "combine() missing required argument 'date' (pos 1)"
    if !(← isA a[0]! dateT) then typeError s!"combine() argument 1 must be datetime.date, not {← nameOf a[0]!}"
    if a[1]! matches .unbound then typeError "combine() missing required argument 'time' (pos 2)"
    if !(← isA a[1]! timeT) then typeError s!"combine() argument 2 must be datetime.time, not {← nameOf a[1]!}"
    let d ← dt a[0]!
    let x ← dt a[1]!
    dtOf cls { x with y := d.y, mo := d.mo, d := d.d, tz := dUnb a[2]! x.tz }
  regSClass t "fromisoformat" "string, /" fun cls a => dtFromIso cls a[0]!
  regS t "ctime" "" fun v _ => do return mkText (ctime (← dt v))
  regS t "date" "" fun v _ => do let x ← dt v; newDate x.y x.mo x.d
  regS t "time" "" fun v _ => do newTime { ← dt v with tz := .none }
  regS t "timetz" "" fun v _ => do newTime (← dt v)
  regS t "timetuple" "" fun v _ => do
    let x ← dt v
    let dst ← match ← tzCall x.tz "dst" v with
      | .none => pure (-1)
      | o => (do return if (← td o) == {} then 0 else 1)
    timeTuple x dst
  regS t "utctimetuple" "" fun v _ => do
    match ← utcoffset v with
    | .none => timeTuple (← dt v) 0
    | o => timeTuple (← dt (← dtAdd v (← td o) (-1))) 0
  regS t "timestamp" "" fun v _ => do
    let x ← dt v
    if x.tz matches .none then
      let s ← localToSeconds x x.fold
      return .float (Float.ofInt (s - epochSec) + Float.ofInt x.us / 1e6)
    binop .div (.int (← td (← dtSub v (← epochC.get))).total) (.int 1000000)
  regS t "replace" "year=, month=, day=, hour=, minute=, second=, microsecond=, tzinfo=, *, fold=" fun v a => do
    let x ← dt v
    dtOf (typeOf v) {
      y := ← intOr a[0]! x.y, mo := ← intOr a[1]! x.mo, d := ← intOr a[2]! x.d, h := ← intOr a[3]! x.h, mi := ← intOr a[4]! x.mi
      s := ← intOr a[5]! x.s, us := ← intOr a[6]! x.us, tz := dUnb a[7]! x.tz, fold := ← foldArg a[8]! x.fold }
  regS t "astimezone" "tz=" fun v a => do
    let tz := dUnb a[0]! .none
    checkTz tz
    let x ← dt v
    let mut own := x.tz
    if own matches .none then own ← zoneOfLocal x
    if (← own.is tz) then return v
    let mut off ← tzCall own "utcoffset" v
    if off matches .none then
      own ← zoneOfLocal x
      if (← own.is tz) then return v
      off ← tzCall own "utcoffset" v
    let r ← dtAdd v (← td off) (-1)
    let u ← dt r
    let tz ← if tz matches .none then zoneOfUtc u else pure tz
    let r ← if u.tz matches .none then newDt { u with tz } (typeOf r) else do
      (← payload DT r).set { u with tz }
      pure r
    callMeth tz "fromutc" #[r]

initialize do
  initDelta
  initDate
  initZones
  initTime
  initDatetime
  let delta (d s us : Int) : BaseIO Value := mkInst0 deltaT ({ d, s, us } : TD)
  regV deltaT "resolution" (← delta 0 0 1)
  regV deltaT "min" (← delta (-999999999) 0 0)
  regV deltaT "max" (← delta 999999999 86399 999999)
  let day (cls : Value) (x : DT) : BaseIO Value := mkInst0 cls x
  let top : DT := { y := 9999, mo := 12, d := 31, h := 23, mi := 59, s := 59, us := 999999 }
  regV dateT "min" (← day dateT { y := 1 })
  regV dateT "max" (← day dateT { y := 9999, mo := 12, d := 31 })
  regV dateT "resolution" (← delta 1 0 0)
  regV timeT "min" (← day timeT {})
  regV timeT "max" (← day timeT { top with y := 1900, mo := 1, d := 1 })
  regV timeT "resolution" (← delta 0 0 1)
  regV dtT "min" (← day dtT { y := 1 })
  regV dtT "max" (← day dtT top)
  regV dtT "resolution" (← delta 0 0 1)
  let utc ← mkZone (← delta 0 0 0) none
  utcC.set utc
  regV zoneT "utc" utc
  regV zoneT "min" (← mkZone (← delta (-1) 60 0) none)
  regV zoneT "max" (← mkZone (← delta 0 86340 0) none)
  epochC.set (← day dtT { y := 1970, tz := utc })
  defMod "_datetime" do
    return [("date", dateT), ("datetime", dtT), ("time", timeT), ("timedelta", deltaT), ("tzinfo", tzT), ("timezone", zoneT),
      ("MINYEAR", .int 1), ("MAXYEAR", .int 9999), ("UTC", utc), ("__doc__", .lit "Fast implementation of the datetime type.")]

end LeanPython.VM.DtMod
