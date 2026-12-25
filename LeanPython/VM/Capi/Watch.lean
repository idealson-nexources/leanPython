/- Version tags of types and `PyType_AddWatcher` and its like (`Objects/typeobject.c`); `PyUnstable_Exc_PrepReraiseStar`;
map of generated code for `perf` (`Python/sysmodule.c`). -/
import LeanPython.VM.Capi.TypeApi
import LeanPython.VM.Eval
import LeanPython.VM.Bytecode.Spec
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8)
open Off

private abbrev tpWatched : USize := 408
private def fValidTag : USize := 0x80000

initialize typeWatchers : Cell (Array USize) ← mkCell (Array.replicate 8 0)
initialize perInterp typeWatchers (Array.replicate 8 0)
initialize lastTag : Cell UInt32 ← mkCell 0xFFFF
initialize fixedTag : Cell UInt32 ← mkCell 0

/-- Types that are watched and have no tag since they changed: whoever looks something up in them gives them one. -/
initialize untold : Cell (Array USize) ← mkCell #[]

/-- The end of `PyType_Modified`: the tags of the type and its subclasses are void, and those who watch them are told.
They are told once until the next search in the type, which gives it a tag again (`sought`). -/
partial def touched (r : U) : BaseIO Unit := do
  for s in ← subclassesOf r do if let .cls s := s then touched s
  if (← rdCls r).vtag != 0 then modCls r ({ · with vtag := 0 })
  let t ← mirrorGet r.raw
  if t == 0 then return
  if (← peek (t + ty.tp_flags)) &&& fValidTag == 0 then return
  let bits ← peek8 (t + tpWatched)
  if bits != 0 then
    -- what is remembered of the classes counts no more: the next search shows
    untold.modify (·.push t)
    clsGrew
    askSought true
    for i in [0:8] do
      if (bits >>> i.toUInt8) &&& 1 == 1 then
        let f := (← typeWatchers.get)[i]!
        if f != 0 then if let .error e ← (do discard <| status (← callC f t) : M Unit).toBaseIO then (← unraisableHook.get) e "Exception ignored in: " (.cls r)
  poke (t + ty.tp_flags) ((← peek (t + ty.tp_flags)) &&& ~~~fValidTag)
  poke32 (t + ty.tp_version_tag) 0

def follow : BaseIO Unit := do if (← classTouched.get).isNone then classTouched.set (some touched)

/-- The next version, for a class that can change or not (`NEXT_GLOBAL_VERSION_TAG`); `none` when all were given. -/
def nextTag (fixed : Bool) : BaseIO (Option UInt32) := do
  if fixed then
    let n := (← fixedTag.get) + 1
    if n > 0xFFFF then return none
    fixedTag.set n
    return some n
  let n := (← lastTag.get) + 1
  if n == 0 then return none
  lastTag.set n
  return some n

/-- `assign_version_tag` -/
partial def assignTag (t : USize) : BaseIO Bool := do
  if (← peek (t + ty.tp_flags)) &&& fValidTag != 0 then return true
  if (← peek (t + ty.tp_flags)) &&& 0x1000 == 0 then return false
  follow
  let some n ← nextTag ((← peek (t + ty.tp_flags)) &&& 0x100 != 0) | return false
  poke32 (t + ty.tp_version_tag) n
  let .ok c ← (clsOf t).toBaseIO | return false
  if let .cls r := c then
    for b in (← rdCls r).bases do if !(← assignTag (← typeC b)) then return false
  poke (t + ty.tp_flags) ((← peek (t + ty.tp_flags)) ||| fValidTag)
  return true
initialize classSought.set fun c => do
  for k in (← rdCls c).mro do
    if let .cls r := k then
      let t ← mirrorGet r.raw
      if t != 0 && (← untold.get).contains t then
        untold.modify (·.filter (· != t))
        discard <| assignTag t
  if (← untold.get).isEmpty then askSought false
/-- The version of a class, given if it has none; 0 if it cannot have one. A class that C code does not see gets no block for it: that would
keep the class for ever. -/
partial def tagOf (c : Value) : BaseIO Nat := do
  let .cls r := c | return 0
  let t ← mirrorGet r.raw
  if t != 0 then
    if !(← assignTag t) then return 0
    return (← peek32 (t + ty.tp_version_tag)).toNat
  let d ← rdCls r
  if d.vtag != 0 then return d.vtag
  follow
  let some n ← nextTag (d.builtin && !d.openT) | return 0
  for b in d.bases do if (← tagOf b) == 0 then return 0
  modCls r ({ · with vtag := n.toNat })
  return n.toNat
initialize Bytecode.Spec.typeTag.set tagOf
@[export PyUnstable_Type_AssignVersionTag] def typeAssignTag (t : USize) : BaseIO USize := return ofBool (← assignTag t)

@[export PyType_AddWatcher] def typeAddWatcher (f : USize) : BaseIO USize := leaf (0 - 1) do
  let ws ← typeWatchers.get
  let some i := ws.findIdx? (· == 0) | raise "RuntimeError" "no more type watcher IDs available"
  typeWatchers.set (ws.set! i f)
  return i.toUSize
/-- `validate_watcher_id` -/
def watcherId (id : UInt32) : M Nat := do
  if id ≥ 8 then raise "ValueError" s!"Invalid type watcher ID {id.toInt32.toInt}"
  if (← typeWatchers.get)[id.toNat]! == 0 then raise "ValueError" s!"No type watcher set for ID {id}"
  return id.toNat
@[export PyType_ClearWatcher] def typeClearWatcher (id : UInt32) : BaseIO USize := leaf (0 - 1) do
  let i ← watcherId id
  typeWatchers.modify (·.set! i 0)
  return 0
def watchBits (id : UInt32) (t : USize) (f : UInt8 → UInt8 → UInt8) : M USize := do
  if (← flagsOf (← tyOf t)) &&& fType == 0 then raise "ValueError" "Cannot watch non-type"
  let i ← watcherId id
  follow
  poke8 (t + tpWatched) (f (← peek8 (t + tpWatched)) (1 <<< i.toUInt8))
  return 0
@[export PyType_Watch] def typeWatch (id : UInt32) (t : USize) : BaseIO USize := leaf (0 - 1) do
  let r ← watchBits id t (· ||| ·)
  discard <| assignTag t
  return r
@[export PyType_Unwatch] def typeUnwatch (id : UInt32) (t : USize) : BaseIO USize := leaf (0 - 1) do watchBits id t fun a b => a &&& ~~~b

@[export PyUnstable_Exc_PrepReraiseStar] def prepReraiseStar (orig excs : USize) : BaseIO USize := obj do
  let o ← if orig == 0 then pure Value.none else fromC orig
  let .exc d := o.prim | typeError "orig must be an exception instance"
  let l ← if excs == 0 then pure Value.none else fromC excs
  let .list l := l.prim | typeError "excs must be a list of exception instances"
  let xs ← rdList l
  for x in xs, i in [0:xs.size] do if !(x.prim matches .exc _ | .none) then typeError s!"item {i} of excs is not an exception"
  if (← rdExc d).tb matches .none | .unbound then raise "ValueError" "orig must be a raised exception"
  return (← finishStar o .none (xs.filter fun x => !(x matches .none))).getD .none

/-- Descriptor of `/tmp/perf-PID.map`, or -1. -/
initialize perfMap : Cell Int ← mkCell (-1)
def perfOpen : M USize := do
  let fd ← Ffi.c "open" #[.b (s!"/tmp/perf-{← Ffi.c "getpid" #[]}.map\x00").toUTF8, .i (Ffi.plat 0xA0441 0x1000309), .i 0o600]
  if fd == -1 then return 0xFFFFFFFF
  perfMap.set fd
  return 0
@[export PyUnstable_PerfMapState_Init] def perfMapInit : BaseIO USize := leaf 0xFFFFFFFF perfOpen
@[export PyUnstable_WritePerfMapEntry] def perfMapWrite (addr : USize) (size : UInt32) (name : USize) : BaseIO USize := leaf 0xFFFFFFFF do
  if (← perfMap.get) == -1 then
    let r ← perfOpen
    if r != 0 then return r
  let hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
  let line := s!"{hex addr.toNat} {hex size.toNat} ".toUTF8 ++ (← getBytes name (← strlen name)) ++ "\n".toUTF8
  discard <| Ffi.c "write" #[.i (← perfMap.get), .b line, .i line.size]
  return 0
@[export PyUnstable_PerfMapState_Fini] def perfMapFini : BaseIO Unit := do
  discard <| leaf 0 do
    if (← perfMap.get) != -1 then discard <| Ffi.c "close" #[.i (← perfMap.get)]
    perfMap.set (-1)
    return 0

end LeanPython.VM.Capi
