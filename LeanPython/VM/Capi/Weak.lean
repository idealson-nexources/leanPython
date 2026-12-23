/- C API: weak references (`weakrefobject.h`).

A weak reference to an object of C is known by its attributes, which the object holds from then on (`pinAttrs`).
The field `wr_object` that `PyWeakref_GET_OBJECT` reads leads to objects of C only: for a value of Lean, whose block may go
and come back at another address, it is `None`; `PyWeakref_GetObject` is right for all. -/
import LeanPython.VM.Capi.Mem
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek)

def wrObject : USize := 16
def wrCallback : USize := 24
/-- With the attributes of the object behind, see `weakAttrs`. -/
def wrSize : USize := 72

/-- Before a weak reference to an object of C is made: its attributes will last as long as it. -/
def pinAttrs (p : USize) (attrs : U) : BaseIO Unit := do
  let ty ← tyOf p
  -- `tp_dealloc` calls `PyObject_ClearWeakRefs` when it finds a list
  let at_ ← weakListAt p
  if at_ != 0 then if (← peek at_) == 0 then
    let q ← calloc wrSize
    poke q immortal
    poke (q + 8) (← symAddr "_PyWeakref_RefType")
    poke (q + wrObject) p
    poke at_ q
    if (← peek (ty + Off.ty.tp_dictoffset)) == 0 then poke (q + 64) (← ownU attrs)
initialize weakNative.set fun v => do
  let p ← nativeOf v
  if p != 0 then if let .obj _ d _ := v then pinAttrs p d
  return p
initialize weakTarget.set fun p => do
  match ← (fromC p).toBaseIO with
  | .ok v => return some v
  | .error _ => return none

@[export PyObject_ClearWeakRefs] def clearWeakRefs (p : USize) : BaseIO Unit := do
  let at_ ← weakListAt p
  let ty ← tyOf p
  let w ← match ← weakAttrs p ty with | 0 => pure 0 | q => peek q
  if at_ != 0 then
    let q ← peek at_
    poke at_ 0
    cfree q
  let old ← getErr
  let off ← peek (ty + Off.ty.tp_dictoffset)
  let attrs : Option U ← if (← flagsOf ty) &&& fAttrs != 0 then do
      let x ← peek (extraAt p)
      if x == 0 then pure none else some <$> getU x
    else if off == 0 then do
      if w == 0 then pure none else some <$> getU w
    else do
      let d ← peek (p + (← dictAt p ty off))
      if d == 0 then pure none else match ← (fromC d).toBaseIO with
        | .ok (.dict u) => pure (some u)
        | _ => pure none
  if let some u := attrs then
    -- emptied by the collector, which has seen to the weak references
    if (← peek (u.raw + 8)) == 1 then (u.ref Dict).set Dict.empty
    if let some g := (← rdDict u).guard then
      let k := g.key
      -- the dictionary may outlive the object: another object would need another key
      modDict u ({ · with guard := none })
      if (← weakTab.get).contains k then
        deadKeys.modify fun a => if a.contains k then a else a.push k
        runPending
  dropWord w
  if let some e := old then setErr e

def orNone (p : USize) : M Value := do if p == 0 then return .none else fromC p
@[export PyWeakref_NewRef] def weakrefNew (p cb : USize) : BaseIO USize := obj do
  call (← getattr (← importModule "weakref") "ref") #[← fromC p, ← orNone cb]
@[export PyWeakref_NewProxy] def weakrefNewProxy (p cb : USize) : BaseIO USize := obj do
  call (← getattr (← importModule "weakref") "proxy") #[← fromC p, ← orNone cb]

def weakData (p : USize) : M WeakData := do
  if p != 0 then if let .weak r := (← fromC p).prim then return ← (r.ref WeakData).get
  raise "SystemError" "bad argument to internal function"
@[export PyWeakref_GetObject] def weakrefGetObject (p : USize) : BaseIO USize := api 0 do
  match ← weakGet (← weakData p) with
  | none => return noneC
  | some v =>
    let n ← nativeOf v
    if n != 0 then return n
    borrow v
@[export PyLean_PyWeakref_ClearRef] def weakrefClear (p : USize) : BaseIO Unit := do
  discard <| (do
    if let .weak r := (← fromC p).prim then
      let key := (← (r.ref WeakData).get).key
      weakTab.modify fun t => t.modify key (·.filter (·.raw != r.raw))
      (r.ref WeakData).modify ({ · with alive := false, cls := .none, prim := .unbound, callback := .none, native := 0 }) : M Unit).toBaseIO
/-- `head` is what stands at `tp_weaklistoffset`. -/
@[export PyLean_PyWeakref_GetWeakrefCount] def weakrefCount (head : USize) : BaseIO USize := do
  if head == 0 then return 0
  let act : M USize := do
    let .int n ← call (← getattr (← importModule "_weakref") "getweakrefcount") #[← fromC (← peek (head + wrObject))] | return 0
    return n.toNat.toUSize
  return match ← act.toBaseIO with | .ok n => n | .error _ => 0
@[export PyType_SUPPORTS_WEAKREFS] def supportsWeakrefs (ty : USize) : BaseIO UInt32 :=
  return if (← peek (ty + Off.ty.tp_weaklistoffset)) != 0 then 1 else 0
@[export PyObject_GET_WEAKREFS_LISTPTR] def weakrefsListPtr (p : USize) : BaseIO USize := weakListAt p

initialize
  let old ← moreFill.get
  moreFill.set fun v pay p => do
    match pay with
    | .weak r =>
      let d ← (r.ref WeakData).get
      poke (p + wrObject) (if d.alive && d.native != 0 then d.native else noneC)
      if !(d.callback matches .none) then poke (p + wrCallback) (← toC d.callback)
      poke (p + 32) (0 - 1)
    | _ => old v pay p
  let old ← moreFree.get
  moreFree.set fun v p => do
    if v.prim matches .weak _ then decRef? (← peek (p + wrCallback)) else old v p

underscored weakNames "_PyWeakref_ClearRef _PyWeakref_GetWeakrefCount"

end LeanPython.VM.Capi
