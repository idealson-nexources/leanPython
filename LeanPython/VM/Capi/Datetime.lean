/- C API: `datetime.h`, the capsule `datetime.datetime_CAPI`. -/
import LeanPython.VM.Capi.Abstract
import LeanPython.VM.Capi.Capsule
import LeanPython.VM.Lib.Datetime
import LeanPython.VM.Lib.Struct
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek poke32 poke8)
open LeanPython.VM.DtMod

private def i32 (n : UInt32) : Int := n.toInt32.toInt
private def tzOf (p : USize) : M Value := do if p == 0 then return .none else fromC p

@[export PyLean_date_new] def dateNew (y m d : UInt32) (ty : USize) : BaseIO USize := obj do newDate (i32 y) (i32 m) (i32 d) (← clsOf ty)
def dtMake (y mo d h mi s us : UInt32) (tz : USize) (fold : UInt32) (ty : USize) : M Value := do
  if fold > 1 then valueError "fold must be either 0 or 1"
  newDt { y := i32 y, mo := i32 mo, d := i32 d, h := i32 h, mi := i32 mi, s := i32 s, us := i32 us, tz := ← tzOf tz, fold := fold == 1 } (← clsOf ty)
@[export PyLean_datetime_new] def datetimeNew (y mo d h mi s us : UInt32) (tz ty : USize) : BaseIO USize := obj (dtMake y mo d h mi s us tz 0 ty)
@[export PyLean_datetime_new_fold] def datetimeNewFold (y mo d h mi s us : UInt32) (tz : USize) (fold : UInt32) (ty : USize) : BaseIO USize :=
  obj (dtMake y mo d h mi s us tz fold ty)
def timeMake (h mi s us : UInt32) (tz : USize) (fold : UInt32) (ty : USize) : M Value := do
  if fold > 1 then valueError "fold must be either 0 or 1"
  newTime { h := i32 h, mi := i32 mi, s := i32 s, us := i32 us, tz := ← tzOf tz, fold := fold == 1 } (← clsOf ty)
@[export PyLean_time_new] def timeNew (h mi s us : UInt32) (tz ty : USize) : BaseIO USize := obj (timeMake h mi s us tz 0 ty)
@[export PyLean_time_new_fold] def timeNewFold (h mi s us : UInt32) (tz : USize) (fold : UInt32) (ty : USize) : BaseIO USize := obj (timeMake h mi s us tz fold ty)
@[export PyLean_delta_new] def deltaNewC (d s us normalize : UInt32) (ty : USize) : BaseIO USize := obj do
  let c ← clsOf ty
  if normalize != 0 then mkDelta (i32 d) (i32 s) (i32 us) c else newDelta { d := i32 d, s := i32 s, us := i32 us } c
@[export PyLean_timezone_new] def timezoneNew (offset name : USize) : BaseIO USize := obj do
  let o ← fromC offset
  if !(← isA o deltaT) then badCall
  newZone o (← if name == 0 then pure none else match (← fromC name).prim with | .str s => pure (some s) | _ => badCall)
@[export PyLean_datetime_stamp] def datetimeStamp (cls args kw : USize) : BaseIO USize := obj do
  let k ← kwDict kw
  callKw (← getattr (← fromC cls) "fromtimestamp") (← toArr (← fromC args)) k
@[export PyLean_date_stamp] def dateStamp (cls args : USize) : BaseIO USize := obj do
  call (← getattr (← fromC cls) "fromtimestamp") (← toArr (← fromC args))

-- Blocks: what the macros read
def hashcodeAt : USize := 16
def tzFlagAt : USize := 24
def dataStart : USize := 25
/-- Fields of a `date`, a `datetime` or a `time` (`kind` 0, 1, 2). -/
def fillDate (kind : Nat) (x : DT) (p : USize) : BaseIO Unit := do
  poke (p + hashcodeAt) (0 - 1)
  let b := data x (kind == 2)
  putBytes (p + dataStart) (if kind == 0 then b.extract 0 4 else b)
  if kind != 0 then
    let fold := if kind == 1 then dataStart + 10 else dataStart + 6
    poke8 (p + fold) (if x.fold then 1 else 0)
    if !(x.tz matches .none) then
      poke8 (p + tzFlagAt) 1
      poke (p + fold + (if kind == 1 then 5 else 1)) (← toC x.tz)

/-- 0 date, 1 datetime, 2 time, 3 timedelta. -/
def kindOf (v : Value) : BaseIO (Option Nat) := do
  if ← isA v dtT then return some 1
  if ← isA v dateT then return some 0
  if ← isA v timeT then return some 2
  if ← isA v deltaT then return some 3
  return none

initialize
  let old ← moreFill.get
  moreFill.set fun v pay p => do
    match pay with
    | .opq u =>
      match ← kindOf v with
      | some 3 =>
        let x ← (u.ref TD).get
        poke (p + hashcodeAt) (0 - 1)
        poke32 (p + 24) (Ffi.usz x.d).toUInt32
        poke32 (p + 28) (Ffi.usz x.s).toUInt32
        poke32 (p + 32) (Ffi.usz x.us).toUInt32
      | some k => fillDate k (← (u.ref DT).get) p
      | none =>
        if ← isA v structT then
          let f ← (u.ref SFmt).get
          poke (p + 16) f.size.toUSize
          poke (p + 24) f.len.toUSize
        else old v pay p
    | _ => old v pay p
  let old ← moreFree.get
  moreFree.set fun v p => do
    match v.prim with
    | .opq _ =>
      match ← kindOf v with
      | some 1 => decRef? (← peek (p + dataStart + 15))
      | some 2 => decRef? (← peek (p + dataStart + 7))
      | some _ => pure ()
      | none => old v p
    | _ => old v p

initialize startHooks.modify (·.push do
  let t ← calloc 120
  let put (i : USize) (v : USize) : BaseIO Unit := poke (t + i * 8) v
  for (c, i) in [dateT, dtT, timeT, deltaT, tzT].zipIdx do put i.toUSize (← typeC c)
  put 5 (← toC (← utcC.get))
  for (s, i) in ["PyLean_date_new", "PyLean_datetime_new", "PyLean_time_new", "PyLean_delta_new", "PyLean_timezone_new", "PyLean_datetime_stamp",
      "PyLean_date_stamp", "PyLean_datetime_new_fold", "PyLean_time_new_fold"].zipIdx do put (i.toUSize + 6) (← symAddr s)
  let v ← takeC (← newCapsule t (← cdup "datetime.datetime_CAPI") 0)
  DtMod.capsule.set v
  -- modules made later have it from the start
  for m in ["_datetime", "datetime"] do
    if let some (.module d) := (← rdDict sysModules).getStr? m then modDict d (·.setStr "datetime_CAPI" v))

end LeanPython.VM.Capi
