/- Watchers of dicts, functions and code objects: `PyDict_AddWatcher`, `PyFunction_AddWatcher`, `PyCode_AddWatcher` and their like (`Objects/dictobject.c`,
`funcobject.c`, `codeobject.c`). -/
import LeanPython.VM.Capi.Frame
import LeanPython.VM.Lib.Sysmods
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek poke)

/-- Callbacks of `PyDict_AddWatcher`, `PyFunction_AddWatcher` and `PyCode_AddWatcher`. -/
initialize dictWatchers : Cell (Array USize) ← mkCell (Array.replicate 8 0)
initialize funcWatchers : Cell (Array USize) ← mkCell (Array.replicate 8 0)
initialize codeWatchers : Cell (Array USize) ← mkCell (Array.replicate 8 0)
initialize perInterp dictWatchers (Array.replicate 8 0)
initialize perInterp funcWatchers (Array.replicate 8 0)
initialize perInterp codeWatchers (Array.replicate 8 0)

inductive Kind where | dict | func | code
deriving BEq

-- ============================================================
-- The end of an object
-- ============================================================

/-- What C code is told of when it ends. Nothing is left of it then: something else stands for it, with its block, so that the address is the one that C
knows, its `id`, and its name. -/
structure Seen where
  kind : Kind
  /-- Key of its block. -/
  key : USize
  id : Nat
  name : String := ""
  file : String := ""
  line : Int := 0
  /-- Watchers of a dict, one bit for each; those of functions and code objects are told of all of them. -/
  bits : USize := 0
  /-- The cell of the items of a dict. -/
  cell : USize := 0
  /-- Its block, once out of the table of blocks. -/
  block : USize := 0
  /-- The weak reference that tells its end. -/
  ref : Value := .none
instance : Inhabited Seen := ⟨{ kind := .dict, key := 0, id := 0 }⟩
/-- By the numbers of their guards, which no two objects share. -/
initialize seen : Cell (Std.HashMap USize Seen) ← mkCell {}
/-- The last one whose cell was at an address. -/
initialize seenAt : Cell (Std.HashMap USize USize) ← mkCell {}
def cellOf (key : USize) : USize := key &&& ~~~7

/-- Does the object of this key live? -/
def lives (key : USize) : BaseIO Bool := do if ← inHeap (cellOf key) then ownsSleeper (cellOf key) else return false
/-- The sleeping block that an object left is kept for it, if there is one. -/
def claim (k : USize) : BaseIO Unit := do
  let some s := (← seen.get)[k]? | return
  if s.block != 0 then return
  let p ← mirrorAt s.key
  if p == 0 then return
  if !(← asleep p) || (← lives s.key) then return
  discard <| table 0 2 s.key 0
  seen.modify (·.insert k { s with block := p })
initialize lastHolder.set fun p => do
  if (← seenAt.get).isEmpty then return false
  let key ← peek (keyAt p)
  let some k := (← seenAt.get)[cellOf key]? | return false
  let some s := (← seen.get)[k]? | return false
  if s.key != key || s.block != 0 then return false
  seen.modify (·.insert k { s with block := p })
  return true

/-- Call the watchers of `fs` among `bits`; what they raise is shown with the text. -/
def tellAll (fs : Cell (Array USize)) (bits : USize) (text : M String) (act : USize → M USize) : BaseIO Unit := do
  for i in [0:8] do
    if (bits >>> i.toUSize) &&& 1 == 1 then
      let f := (← fs.get)[i]!
      if f != 0 then
        if let .error e ← (do discard <| status (← act f) : M Unit).toBaseIO then
          (← unraisableHook.get) e "" (← match ← text.toBaseIO with | .ok s => pure (.str s) | .error _ => pure .none)
/-- Give values to C for the time of `act`; 0 stands for `.unbound`. -/
def lent (vs : Array Value) (act : Array USize → BaseIO Unit) : BaseIO Unit := do
  let at_ ← curPos.get
  let ps ← vs.mapM toC
  act ps
  for p in ps do decRef? p
  curPos.set at_

/-- What stands for an object that ended. -/
def standIn (s : Seen) : M Value := do
  if s.kind == .dict then return ← mkDict Dict.empty
  let made ← codeWatch.modifyGet fun f => (f, none)
  let c ← (emptyCode s.file s.name s.line).toBaseIO
  codeWatch.set made
  let c ← match c with | .ok c => pure c | .error e => throw e
  if s.kind == .code then return c
  let none_ ← mkU Dict.empty
  return .func (← mkU ({ code := ← codeOf c, defaults := #[], caps := #[], globals := none_, attrs := ← mkU Dict.empty, name := s.name, qual := s.name, builtins := none_ } : FuncData))
/-- The object with this guard has ended. -/
def ended (k : USize) : M Unit := do
  claim k
  let some s := (← seen.get)[k]? | return
  seen.modify (·.erase k)
  if (← seenAt.get)[cellOf s.key]? == some k then seenAt.modify (·.erase (cellOf s.key))
  if s.kind == .dict then if (← watched.get)[s.cell]? == some k then watched.modify (·.erase s.cell)
  let v ← standIn s
  if s.block != 0 then
    let key ← keyOf v
    poke (keyAt s.block) key
    mirrorSet key s.block
    markCell (cellOf key) 4 0
  formerId.set (idOf v, s.id)
  let place := "0x" ++ hexPad s.id 12
  lent #[v] fun p => match s.kind with
    | .dict => tellAll dictWatchers s.bits (return s!"PyDict_EVENT_DEALLOCATED watcher callback for <dict at {place}>") fun f => callC f 5 p[0]!
    | .func => tellAll funcWatchers 255 (return s!"PyFunction_EVENT_DESTROY watcher callback for <function {s.name} at {place}>") fun f => callC f 1 p[0]!
    | .code =>
      tellAll codeWatchers 255 (return s!"PY_CODE_EVENT_DESTROY watcher callback for <code object {s.name} at {place}, file \"{s.file}\", line {s.line}>") fun f =>
        callC f 1 p[0]!
  formerId.set (0, 0)

/-- Follow an object until it ends; the number of its guard. -/
def attach (kind : Kind) (v : Value) (s : Seen) : M USize := do
  -- the guard of a dict stands with its items, as that of a module
  let own := match kind, v.prim with | .dict, .dict r => Value.module r | _, _ => v
  let k ← guardKey own true
  if (← seen.get).contains k then return k
  let key ← keyOf v
  -- one that ended without having been told of may have been there
  if let some old := (← seenAt.get)[cellOf key]? then claim old
  let ref ← mkWeak weakT own (← fnV "ended" fun _ _ => do ended k; return .none) 3
  seen.modify (·.insert k { s with kind, key, id := idOf v, ref })
  seenAt.modify (·.insert (cellOf key) k)
  return k
def attachFunc (v : Value) : M Unit := do
  if let .func r := v then discard <| attach .func v { (default : Seen) with name := (← rdFunc r).qual }
def attachCode (v : Value) : M Unit := do
  let i := (← codeOf v).info
  discard <| attach .code v { (default : Seen) with name := i.qual, file := i.file, line := i.first }
def detach (p : Seen → Bool) : BaseIO Unit := do
  let gone := (← seen.get).toArray.filter (p ·.2)
  for (k, s) in gone do
    seen.modify (·.erase k)
    if (← seenAt.get)[cellOf s.key]? == some k then seenAt.modify (·.erase (cellOf s.key))
    if s.block != 0 then endSleeper s.block

-- ============================================================
-- Changes of dicts
-- ============================================================

/- CPython tells before each change. Here the marks of a cell tell that its dict is about to change; the change itself is known at the next statement, or
when the running function of C or of Lean has returned. The watchers are called then, for each change, while the dict has what it had before it. -/

structure Old where
  cell : U
  was : Dict
instance : Nonempty Old := ⟨⟨Classical.ofNonempty, .empty⟩⟩
/-- What the watched dicts had before their changes that nobody was told of. -/
initialize olds : Cell (Array Old) ← mkCell #[]
/-- A dict was cleared (`.unbound`), or got all that `src` had: before, after. -/
structure Whole where
  cell : USize
  src : Value
  was : Dict
  after : Dict
instance : Nonempty Whole := ⟨⟨0, .none, .empty, .empty⟩⟩
initialize wholes : Cell (Array Whole) ← mkCell #[]
initialize perInterp olds #[]
initialize perInterp wholes #[]
/-- Dict whose watchers are being called. -/
initialize telling : Cell USize ← mkCell 0

/-- This cell is about to change. -/
def before (r : USize) : BaseIO Unit := do
  if (← watched.get).isEmpty then return
  if !(← watched.get).contains r then return
  markCell r 0 3
  -- not in the middle of a change
  if (← peek (r + 8)) &&& 1 == 0 && r != (← telling.get) then if !((← olds.get).any (·.cell.raw == r)) then
    let u ← revive r
    let was ← rdDict u
    olds.modify (·.push ⟨u, was⟩)
    alert
  -- `ma_version_tag`: the number that it had is void
  goneTags.modify (·.filter (·.1 != r))
  markCell r 3 0
initialize do
  let look ← lentIn.get
  lentIn.set fun r => do
    look r
    if r &&& 1 == 1 then before (r &&& ~~~1) else remark r
  let look ← lentOut.get
  lentOut.set fun r => do
    look r
    before r
def whole (r : U) (src : Value) : BaseIO Unit := do
  if (← watched.get).contains r.raw then
    before r.raw
    let was ← rdDict r
    let after ← match src.prim with | .dict s => Dict.copy <$> rdDict s | _ => pure Dict.empty
    wholes.modify (·.push ⟨r.raw, src, was, after⟩)
    markCell r.raw 3 0

/-- Tell the changes that make `b` of `a`, which the dict of this cell has. -/
def tellDiff (r : U) (tell : UInt32 → Value → Value → BaseIO Unit) (a b : Dict) : M Unit := do
  let gone (e : Entry) : Bool := e.k matches .unbound
  let there (d : Dict) (k : Value) : Nat := (d.entries.findIdx? (sameObj ·.k k)).getD 0
  let mut j := 0
  -- entries stay in the order in which they came
  for e in a.entries do
    if gone e then continue
    while j < b.entries.size && gone b.entries[j]! do j := j + 1
    let same := j < b.entries.size && sameObj b.entries[j]!.k e.k
    if same then
      let v := b.entries[j]!.v
      j := j + 1
      if !(sameObj v e.v || v.is e.v) then
        tell 1 e.k v
        modDict r fun d => d.setAt (there d e.k) v
    else
      tell 2 e.k .unbound
      modDict r fun d => d.eraseAt (there d e.k)
  for e in b.entries.extract j b.entries.size do
    if !gone e then
      tell 0 e.k e.v
      modDict r fun d => d.push e.h e.k e.v
def eventName (n : UInt32) : String := #["ADDED", "MODIFIED", "DELETED", "CLONED", "CLEARED"][n.toNat]!
def tellOld (o : Old) (ws : Array Whole) : M Unit := do
  let some k := (← watched.get)[o.cell.raw]? | return
  let some s := (← seen.get)[k]? | return
  -- it lives: what took the guard from it did not mean its end
  if (← rdDict o.cell).guard.isNone then modDict o.cell ({ · with guard := o.was.guard })
  let now ← rdDict o.cell
  let v := Value.dict o.cell
  let tell (event : UInt32) (key new : Value) : BaseIO Unit := lent #[v, key, new] fun p =>
    tellAll dictWatchers s.bits (return s!"PyDict_EVENT_{eventName event} watcher callback for <dict at {addrText v}>") fun f => callC f event.toUSize p[0]! p[1]! p[2]!
  let before ← telling.modifyGet fun t => (t, o.cell.raw)
  let r ← (do
    let mut a := o.was
    modDict o.cell fun _ => a
    for w in ws do
      if w.cell == o.cell.raw then
        tellDiff o.cell tell a w.was
        modDict o.cell fun _ => w.was
        tell (if w.src matches .unbound then 4 else 3) w.src .unbound
        a := w.after
        modDict o.cell fun _ => w.after
    tellDiff o.cell tell a now : M Unit).toBaseIO
  modDict o.cell fun _ => now
  telling.set before
  if let .error e := r then throw e
def tellOlds : M Unit := do
  repeat
    let os ← olds.modifyGet fun a => (a, #[])
    if os.isEmpty then break
    let ws ← wholes.modifyGet fun a => (a, #[])
    for o in os do tellOld o ws
initialize attendHook.modify fun old => do
  if (← olds.get).size > 0 then tellOlds
  old

-- ============================================================
-- Functions of C
-- ============================================================

def addWatcher (what : String) (fs : Cell (Array USize)) (f : USize) : M USize := do
  let some i := (← fs.get).findIdx? (· == 0) | raise "RuntimeError" s!"no more {what} watcher IDs available"
  fs.modify (·.set! i f)
  return i.toUSize
def watcherAt (what bad unset : String) (fs : Cell (Array USize)) (id : UInt32) : M Nat := do
  if id ≥ 8 then raise "ValueError" s!"{bad} {what} watcher ID {id.toInt32.toInt}"
  if (← fs.get)[id.toNat]! == 0 then raise "ValueError" s!"{unset} {what} watcher set for ID {id}"
  return id.toNat
def dictWatcher (id : UInt32) : M Nat := watcherAt "dict" "Invalid" "No" dictWatchers id
def noneLeft (fs : Cell (Array USize)) : BaseIO Bool := return (← fs.get).all (· == 0)

@[export PyDict_AddWatcher] def dictAddWatcher (f : USize) : BaseIO USize := leaf (0 - 1) do
  let i ← addWatcher "dict" dictWatchers f
  dictWatch.set (some whole)
  return i
@[export PyDict_ClearWatcher] def dictClearWatcher (id : UInt32) : BaseIO USize := int0 do
  -- what it is still to be told
  tellOlds
  let i ← dictWatcher id
  dictWatchers.modify (·.set! i 0)
  if ← noneLeft dictWatchers then dictWatch.set none
def watchedDict (id : UInt32) (o : USize) : M (Value × U × USize) := do
  let v ← fromC o
  let .dict r := v.prim | raise "ValueError" "Cannot watch non-dictionary"
  return (v, r, 1 <<< (← dictWatcher id).toUSize)
@[export PyDict_Watch] def dictWatchC (id : UInt32) (o : USize) : BaseIO USize := int0 do
  let (v, r, bit) ← watchedDict id o
  let k ← attach .dict v { (default : Seen) with cell := r.raw }
  seen.modify (·.modify k fun s => { s with bits := s.bits ||| bit })
  watched.modify (·.insert r.raw k)
  markCell r.raw 3 0
@[export PyDict_Unwatch] def dictUnwatchC (id : UInt32) (o : USize) : BaseIO USize := int0 do
  let (_, r, bit) ← watchedDict id o
  tellOlds
  if let some k := (← watched.get)[r.raw]? then
    seen.modify (·.modify k fun s => { s with bits := s.bits &&& ~~~bit })
    if ((← seen.get)[k]?.map (·.bits)).getD 0 == 0 then
      watched.modify (·.erase r.raw)
      detach fun s => s.kind == .dict && s.cell == r.raw

/-- Call `f` for the objects of this kind that modules and frames lead to. -/
def onLive (f : Value → M Unit) : M Unit := do for v in ← liveObjects do f v

@[export PyFunction_AddWatcher] def functionAddWatcher (f : USize) : BaseIO USize := leaf (0 - 1) do
  let i ← addWatcher "func" funcWatchers f
  if (← funcWatch.get).isNone then
    onLive attachFunc
    funcWatch.set <| some fun event f x => do
      if event == 0 then discard <| (attachFunc f).toBaseIO
      let what := #["CREATE", "DESTROY", "MODIFY_CODE", "MODIFY_DEFAULTS", "MODIFY_KWDEFAULTS"][event.toNat]!
      lent #[f, x] fun p => tellAll funcWatchers 255 (return s!"PyFunction_EVENT_{what} watcher callback for {← reprV f}") fun g => callC g event.toUSize p[0]! p[1]!
  return i
@[export PyFunction_ClearWatcher] def functionClearWatcher (id : UInt32) : BaseIO USize := int0 do
  let i ← watcherAt "func" "invalid" "no" funcWatchers id
  funcWatchers.modify (·.set! i 0)
  if ← noneLeft funcWatchers then
    funcWatch.set none
    detach (·.kind == .func)
@[export PyCode_AddWatcher] def codeAddWatcher (f : USize) : BaseIO USize := leaf (0 - 1) do
  let i ← addWatcher "code" codeWatchers f
  if (← codeWatch.get).isNone then
    onLive fun v => do if let .obj _ _ (.opq _) := v then if isCls (typeOf v) codeT then attachCode v
    codeWatch.set <| some fun c => do
      discard <| (attachCode c).toBaseIO
      lent #[c] fun p => tellAll codeWatchers 255 (return s!"PY_CODE_EVENT_CREATE watcher callback for {← reprV c}") fun g => callC g 0 p[0]!
  return i
@[export PyCode_ClearWatcher] def codeClearWatcher (id : UInt32) : BaseIO USize := int0 do
  let i ← watcherAt "code" "Invalid" "No" codeWatchers id
  codeWatchers.modify (·.set! i 0)
  if ← noneLeft codeWatchers then
    codeWatch.set none
    detach (·.kind == .code)

end LeanPython.VM.Capi
