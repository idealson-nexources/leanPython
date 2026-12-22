/- C API: times given as objects, and their rounding (`Python/pytime.c`). -/
import LeanPython.VM.Capi.Args
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (toI usz)

/-- `n / d` rounded: 0 down, 1 up, 2 to the nearest, ties to even, 3 away from zero. -/
def roundDiv (n : Int) (d : Nat) (round : UInt32) : Int :=
  let q := n.fdiv d
  let r := n.fmod d
  if r == 0 then q else match round with
    | 0 => q
    | 1 => q + 1
    | 2 => if 2 * r > d || (2 * r == d && q % 2 != 0) then q + 1 else q
    | _ => if n > 0 then q + 1 else q
/-- A double rounded to an integer in the same way. -/
def roundD (x : Float) (round : UInt32) : Float := match round with
  | 0 => x.floor
  | 1 => x.ceil
  | 2 =>
    let r := x.round
    if (x - r).abs == 0.5 then 2.0 * (x / 2.0).round else r
  | _ => if x ≥ 0.0 then x.ceil else x.floor

private def tooLarge {α : Type} : M α := overflow "timestamp too large to convert to C _PyTime_t"
private def notTimeT {α : Type} : M α := overflow "timestamp out of range for platform time_t"
private def checkNan (x : Float) : M Unit := do if x.isNaN then valueError "Invalid value NaN (not a number)"
private def fits (n : Int) : Bool := -(2 ^ 63) ≤ n && n < 2 ^ 63

/-- Seconds, and the rest in units of `1 / denom`. -/
def timeParts (o : USize) (denom : Nat) (round : UInt32) : M (Int × Int) := do
  let v ← fromC o
  match v.prim with
  | .float x =>
    checkNan x
    let whole := if x ≥ 0.0 then x.floor else x.ceil
    let mut rest := roundD ((x - whole) * denom.toFloat) round
    let mut whole := whole
    if rest ≥ denom.toFloat then rest := rest - denom.toFloat; whole := whole + 1.0
    else if rest < 0.0 then rest := rest + denom.toFloat; whole := whole - 1.0
    if !(-9223372036854775808.0 ≤ whole && whole < 9223372036854775808.0) then notTimeT
    return (whole.toInt64.toInt, rest.toInt64.toInt)
  | _ =>
    let n ← index v
    if !fits n then notTimeT
    return (n, 0)
@[export PyLean_PyTime_ObjectToTime_t] def timeObjectSec (o sec : USize) (round : UInt32) : BaseIO USize := int0 do
  let v ← fromC o
  match v.prim with
  | .float x =>
    checkNan x
    let r := roundD x round
    if !(-9223372036854775808.0 ≤ r && r < 9223372036854775808.0) then notTimeT
    poke sec (usz r.toInt64.toInt)
  | _ => poke sec (usz (← timeParts o 1 round).1)
def timeInto (o a b : USize) (denom : Nat) (round : UInt32) : BaseIO USize := int0 do
  let (s, r) ← timeParts o denom round
  poke a (usz s)
  poke b (usz r)
@[export PyLean_PyTime_ObjectToTimespec] def timeObjectSpec (o sec ns : USize) (round : UInt32) : BaseIO USize := timeInto o sec ns 1000000000 round
@[export PyLean_PyTime_ObjectToTimeval] def timeObjectVal (o sec us : USize) (round : UInt32) : BaseIO USize := timeInto o sec us 1000000 round

/-- Nanoseconds of an object that counts units of `unit` nanoseconds. -/
def timeFrom (t o : USize) (unit : Nat) (round : UInt32) : BaseIO USize := int0 do
  let v ← fromC o
  match v.prim with
  | .float x =>
    checkNan x
    let r := roundD (x * unit.toFloat) round
    if !(-9223372036854775808.0 ≤ r && r < 9223372036854775808.0) then tooLarge
    poke t (usz r.toInt64.toInt)
  | _ =>
    let n := (← index v) * unit
    if !fits n then tooLarge
    poke t (usz n)
@[export PyLean_PyTime_FromSecondsObject] def timeFromSecObject (t o : USize) (round : UInt32) : BaseIO USize := timeFrom t o 1000000000 round
@[export PyLean_PyTime_FromMillisecondsObject] def timeFromMsObject (t o : USize) (round : UInt32) : BaseIO USize := timeFrom t o 1000000 round
@[export PyLean_PyTime_FromNanosecondsObject] def timeFromNsObject (t o : USize) : BaseIO USize := int0 do
  let v ← fromC o
  let .int n := v.prim | typeError s!"expect int, got {← typeName v}"
  if !fits n then tooLarge
  poke t (usz n)

/-- Into a `struct timeval` or `timespec`: every time fits. -/
private def split (t out : USize) (unit per : Nat) (round : UInt32) : BaseIO Unit := do
  let n := roundDiv (toI t) unit round
  poke out (usz (n.fdiv per))
  poke (out + 8) (usz (n.fmod per))
@[export PyLean_PyTime_AsTimeval] def timeAsVal (t tv : USize) (round : UInt32) : BaseIO USize := do split t tv 1000 1000000 round; return 0
@[export PyLean_PyTime_AsTimeval_clamp] def timeAsValClamp (t tv : USize) (round : UInt32) : BaseIO Unit := split t tv 1000 1000000 round
@[export PyLean_PyTime_AsTimespec] def timeAsSpec (t ts : USize) : BaseIO USize := do split t ts 1 1000000000 0; return 0
@[export PyLean_PyTime_AsTimespec_clamp] def timeAsSpecClamp (t ts : USize) : BaseIO Unit := split t ts 1 1000000000 0
@[export PyLean_PyTime_AsTimevalTime_t] def timeAsValT (t sec us : USize) (round : UInt32) : BaseIO USize := do
  let n := roundDiv (toI t) 1000 round
  poke sec (usz (n.fdiv 1000000))
  poke us (usz (n.fmod 1000000))
  return 0
private def joinTime (t : USize) (n : Int) : BaseIO USize := int0 do
  if !fits n then tooLarge
  poke t (usz n)
@[export PyLean_PyTime_FromTimespec] def timeFromSpec (t ts : USize) : BaseIO USize := do
  joinTime t (toI (← Ffi.peek ts) * 1000000000 + toI (← Ffi.peek (ts + 8)))
@[export PyLean_PyTime_FromTimeval] def timeFromVal (t tv : USize) : BaseIO USize := do
  joinTime t (toI (← Ffi.peek tv) * 1000000000 + toI (← Ffi.peek (tv + 8)) * 1000)

underscored timeNames "_PyTime_ObjectToTime_t _PyTime_ObjectToTimespec _PyTime_ObjectToTimeval _PyTime_FromSecondsObject _PyTime_FromMillisecondsObject _PyTime_FromNanosecondsObject _PyTime_AsTimeval _PyTime_AsTimeval_clamp _PyTime_AsTimespec _PyTime_AsTimespec_clamp _PyTime_AsTimevalTime_t _PyTime_FromTimespec _PyTime_FromTimeval"

end LeanPython.VM.Capi
