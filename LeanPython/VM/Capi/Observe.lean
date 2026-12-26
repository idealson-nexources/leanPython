/- Watchers of dicts, functions and code objects: `PyDict_AddWatcher`, `PyFunction_AddWatcher`, `PyCode_AddWatcher` and their like (`Objects/dictobject.c`,
`funcobject.c`, `codeobject.c`). -/
import LeanPython.VM.Watched
import LeanPython.VM.Capi.Dict
import LeanPython.VM.Capi.Frame
import LeanPython.VM.Lib.Sysmods
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek)

/-- The functions of C that `PyDict_AddWatcher`, `PyFunction_AddWatcher` and `PyCode_AddWatcher` got, 0 for a free number. -/
initialize dictWatchers : Cell (Array USize) ← mkCell (Array.replicate 8 0)
initialize funcWatchers : Cell (Array USize) ← mkCell (Array.replicate 8 0)
initialize codeWatchers : Cell (Array USize) ← mkCell (Array.replicate 8 0)
initialize perInterp dictWatchers (Array.replicate 8 0)
initialize perInterp funcWatchers (Array.replicate 8 0)
initialize perInterp codeWatchers (Array.replicate 8 0)

inductive Kind where | dict | func | code
deriving BEq

-- ============================================================
-- Calls
-- ============================================================

/-- Run `act` without telling of the code objects that it makes: they are ours, as those from which the fields of a block come. -/
def unwatched {α : Type} (act : BaseIO α) : BaseIO α := do
  let was ← codeWatch.modifyGet fun f => (f, none)
  let r ← act
  codeWatch.set was
  return r

/-- Call those of the watchers `fs` that `bits` has with `act`. What they raise is only shown, with this text; an exception that was set stays set. -/
def tellAll (fs : Cell (Array USize)) (bits : USize) (text : M String) (act : USize → M USize) : BaseIO Unit := do
  let old ← getErr
  for i in [0:8] do
    if (bits >>> i.toUSize) &&& 1 == 1 then
      let f := (← fs.get)[i]!
      if f != 0 then
        if let .error e ← (do discard <| status (← act f) : M Unit).toBaseIO then
          let what ← match ← text.toBaseIO with | .ok s => pure (Value.str s) | .error _ => pure .none
          (← unraisableHook.get) e "Exception ignored in: " what
  if let some e := old then setErr e
/-- Give values to C for the time of `act`; `unbound` is NULL. -/
def lent (vs : Array Value) (act : Array USize → BaseIO Unit) : BaseIO Unit := do
  let at_ ← curPos.get
  let ps ← unwatched (vs.mapM toC)
  act ps
  for p in ps do decRef? p
  curPos.set at_

-- ============================================================
-- The end of an object
-- ============================================================

/- What C is told of when it ends. Nothing tells the end of an object at once: a weak reference does before the next statement, and nothing is left of the
object then. Another one stands for it, which has its name, its `id` and its block, so that C code finds the address that it knows. -/
structure Seen where
  kind : Kind
  /-- Key of its block. -/
  key : USize := 0
  id : Nat := 0
  name : String := ""
  file : String := ""
  line : Int := 0
  /-- The watchers of a dict, and the cell that has its items. -/
  bits : USize := 0
  cell : USize := 0
  /-- Its block, once it has ended and the block is out of the table. -/
  block : USize := 0
  /-- The weak reference that tells its end. -/
  ref : Value := .none
instance : Inhabited Seen := ⟨{ kind := .func }⟩
/-- By the numbers of their guards, which no two objects share. -/
initialize followed : Cell (Std.HashMap USize Seen) ← mkCell {}
/-- The last one whose block had a key. -/
initialize followedBy : Cell (Std.HashMap USize USize) ← mkCell {}
/-- The dict whose items are in the cell at an address. -/
initialize dictsBy : Cell (Std.HashMap USize USize) ← mkCell {}

/-- Is this block one of such an object? -/
def ofKind (k : Kind) (p : USize) : BaseIO Bool := do
  let ty ← tyOf p
  match k with
  | .dict => return (← flagsOf ty) &&& fDict != 0
  | .func => return ty == (← symAddr "PyFunction_Type")
  | .code => return ty == (← symAddr "PyCode_Type")

/-- The block of an object that ended is kept until its end was told. It sleeps, and is out of the table. -/
def holdBlock (k p : USize) : BaseIO Unit := do
  poke (keyAt p) 0
  numAsleep.modify (· - 1)
  followed.modify (·.modify k ({ · with block := p }))
/-- Keep the block that this object left: it ended, and something else may have come to its place. -/
def claim (k : USize) : BaseIO Unit := do
  let some s := (← followed.get)[k]? | return
  if s.block != 0 then return
  let p ← mirrorAt s.key
  if p == 0 then return
  if !(← asleep p) then return
  if !(← ofKind s.kind p) then return
  -- What has the place of a function or of a code object, and a block with the same key, got that one after `holds` was asked for this one. The attributes
  -- of an object, whose own block has another key, are a dict that may have taken this block as it was (`blockFor`).
  if s.kind == .dict then if ← stillThere s.key then return
  discard <| table 0 2 s.key 0
  holdBlock k p
def holds (p : USize) : BaseIO Bool := do
  let key ← peek (keyAt p)
  let some k := (← followedBy.get)[key]? | return false
  let some s := (← followed.get)[k]? | return false
  if s.block != 0 then return false
  if !(← ofKind s.kind p) then return false
  holdBlock k p
  return true

def forget (k : USize) (s : Seen) : BaseIO Unit := do
  followed.modify (·.erase k)
  if (← followedBy.get)[s.key]? == some k then followedBy.modify (·.erase s.key)
  if (← dictsBy.get)[s.cell]? == some k then dictsBy.modify (·.erase s.cell)
/-- Do not follow these objects of the running interpreter any more. -/
def detach (p : Seen → Bool) : BaseIO Unit := do
  let here ← place.get
  for (k, s) in (← followed.get).toArray do
    if k &&& placeBits == here && p s then
      forget k s
      if s.block != 0 then
        numAsleep.modify (· + 1)
        endSleeper s.block

/-- What stands for an object that ended. -/
def standIn (s : Seen) : M Value := do
  if s.kind == .dict then return ← mkDict Dict.empty
  let c ← match ← unwatched (emptyCode s.file s.name s.line).toBaseIO with | .ok c => pure c | .error e => throw e
  if s.kind == .code then return c
  let none_ ← mkU Dict.empty
  return .func (← mkU ({ code := ← codeOf c, defaults := #[], caps := #[], globals := none_, attrs := ← mkU Dict.empty, name := s.name, qual := s.name, builtins := none_ } : FuncData))
/-- The block that another object left becomes that of `v`, asleep. -/
def adopt (v : Value) (p : USize) : BaseIO Unit := do
  let key ← keyOf v
  poke (keyAt p) key
  mirrorSet key p
  markCell (key &&& ~~~7) 4 0
  numAsleep.modify (· + 1)
/-- Run `act` while `id(v)` is `n`. Only the function `id` is changed, for that time: it costs nothing to those who never watched anything. -/
def withId (v : Value) (n : Nat) (act : BaseIO Unit) : BaseIO Unit := do
  let some (.bi _ _ r) := (← rdDict builtinsD).getStr? "id" | act
  let usual := (← rdFn r).fn
  (r.ref NFn).modify ({ · with fn := fun a kw => do
    if ← if h : a.size = 1 ∧ kw.isEmpty then a[0].is v else pure false then
      audit "builtins.id" #[.int n]
      return .int n
    usual a kw })
  act
  (r.ref NFn).modify ({ · with fn := usual })

/-- What has the guard of an object. -/
def ownerOf (v : Value) : Value := match v with | .dict r => .module r | v => v
/-- An object that the collector found to be garbage is still whole when its weak references are told (`intact`). -/
def whole (k : USize) (s : Seen) : M (Option Value) := do
  if s.block != 0 || (← followedBy.get)[s.key]? != some k then return none
  let p ← mirrorAt s.key
  if p == 0 then return none
  if !(← ofKind s.kind p) then return none
  if ← asleep p then
    -- otherwise the cell is gone, or is one of something else, which may not have the type of this one
    if !(← intact.get).contains k then return none
    if !(← stillThere s.key) then return none
  let v ← fromC p
  return if (← guardKey (ownerOf v) true) == k then some v else none

def dictName (event : Nat) (at_ : Nat) : String :=
  let what := #["ADDED", "MODIFIED", "DELETED", "CLONED", "CLEARED", "DEALLOCATED"][event]!
  s!"PyDict_EVENT_{what} watcher callback for <dict at 0x{hexPad at_ 1}>"
def tellEnd (s : Seen) (v : Value) : BaseIO Unit := do
  let place := "0x" ++ hexPad s.id 1
  lent #[v] fun p => match s.kind with
    | .dict => tellAll dictWatchers s.bits (return dictName 5 s.id) fun f => callC f 5 p[0]! 0 0
    | .func => tellAll funcWatchers 255 (return s!"PyFunction_EVENT_DESTROY watcher callback for <function {s.name} at {place}>") fun f => callC f 1 p[0]! 0
    | .code =>
      tellAll codeWatchers 255 (return s!"PY_CODE_EVENT_DESTROY watcher callback for <code object {s.name} at {place}, file \"{s.file}\", line {s.line}>") fun f =>
        callC f 1 p[0]!
/-- The object with this guard has ended. -/
def ended (k : USize) : M Unit := do
  if !(← intact.get).contains k then claim k
  let some s := (← followed.get)[k]? | return
  let was ← whole k s
  forget k s
  if let some v := was then
    if let .dict r := v.prim then markCell r.raw 0 128
    return ← tellEnd s v
  let v ← standIn s
  if s.block != 0 then adopt v s.block
  withId v s.id (tellEnd s v)

/-- Follow an object until it ends; the number of its guard. -/
def attach (v : Value) (s : Seen) : M USize := do
  let own := ownerOf v
  let k ← guardKey own true
  if (← followed.get).contains k then return k
  if (← lastHolder.get).isNone then lastHolder.set (some holds)
  let key ← keyOf v
  -- one that ended without having been told of may have been there
  if let some old := (← followedBy.get)[key]? then claim old
  -- or one whose end was told, and whose block still sleeps: `holds` would take it for the block of `v`, once that one is made
  let p ← mirrorAt key
  if p != 0 then if ← asleep p then if !(← stillThere key) then
    discard <| table 0 2 key 0
    endSleeper p
  let ref ← mkWeak weakT own (← fnV "ended" fun _ _ => do ended k; return .none) 3 true
  followed.modify (·.insert k { s with key, id := ← pyId v, ref })
  followedBy.modify (·.insert key k)
  return k
def attachFunc (v : Value) : M Unit := do
  if let .func r := v then discard <| attach v { kind := .func, name := (← rdFunc r).qual }
def attachCode (v : Value) : M Unit := do
  if let .obj c _ (.opq _) := v then if isCls c codeT then
    let i := (← codeOf v).info
    discard <| attach v { kind := .code, name := i.name, file := i.file, line := i.line }

-- ============================================================
-- Changes of a dict
-- ============================================================

@[extern c inline "({ lean_object* o_ = (lean_object*)#1; lean_inc(o_); o_; })"] private opaque contentAt (a : USize) : BaseIO Dict
/-- The address of a dict, with the reference to it. -/
@[extern c inline "((size_t)#1)"] private opaque giveDict (d : Dict) : BaseIO USize
@[extern c inline "({ lean_dec((lean_object*)#1); lean_box(0); })"] private opaque dropDict (a : USize) : BaseIO Unit
@[extern c inline "((uint8_t)(#1 == #2))"] private opaque sameEntry (a b : @& Entry) : BaseIO Bool

/-- Is this the content at the address? It lives up to this question, so that no later one can have come to its place. -/
@[extern c inline "((uint8_t)((size_t)#1 == #2))"] private opaque isAt (d : @& Dict) (a : USize) : Bool

/-- What makes `new` of `old`: the numbers of `PyDict_WatchEvent` for a key that is added (0), gets another value (1), is deleted (2). Only the end of the entries
is not in the order of the others after one change; `move_to_end` changes nothing. -/
def changes (old new : Array Entry) : BaseIO (Array (Nat × Entry)) := do
  let mut out := #[]
  let mut j := 0
  for e in old do
    if e.k matches .unbound then continue
    while j < new.size && new[j]!.k matches .unbound do j := j + 1
    if j < new.size then
      let f := new[j]!
      if ← sameEntry e f then
        j := j + 1
        continue
      if e.h == f.h && (← e.k.is f.k) then
        if !(← e.v.is f.v) then out := out.push (1, f)
        j := j + 1
        continue
    out := out.push (2, e)
  let gone := out.size
  for f in new.extract j new.size do
    if f.k matches .unbound then continue
    let mut at_ := none
    for h : i in [0:min gone out.size] do
      let (n, e) := out[i]!
      if n == 2 && e.h == f.h then if ← e.k.is f.k then at_ := some i; break
    match at_ with
    | some i => out := out.set! i (if (← out[i]!.2.v.is f.v) then 3 else 1, f)
    | none => out := out.push (0, f)
  return out.filter (·.1 != 3)

/-- The content that was taken out of a watched cell, and the address of the cell. It is still there when its watchers are called. -/
initialize taken : Cell (USize × Option Dict) ← mkCell (0, none)
/-- The cell of a dict whose next change was told by `tellWhole`. -/
initialize toldOf : Cell USize ← mkCell 0

def watchersOf (cell : USize) : BaseIO (Option (USize × Seen)) := do
  let some k := (← dictsBy.get)[cell]? | return none
  return ((← followed.get)[k]?.filter (·.bits != 0)).map (k, ·)
/-- Tell the watchers of a dict what will happen to it. -/
def tellChange (s : Seen) (event : Nat) (k v : Value) : BaseIO Unit := do
  let r ← getU s.cell
  -- an instance of a class derived from `dict`
  let d ← match s.ref.prim with
    | .weak w => if s.key == s.cell then pure none else weakGet (← (w.ref WeakData).get)
    | _ => pure none
  let d := d.getD (.dict r)
  lent #[d, k, v] fun p => tellAll dictWatchers s.bits (return dictName event s.id) fun f => callC f event.toUSize p[0]! p[1]! p[2]!
def tellWhole (r : U) (from_ : Value) : BaseIO Unit := do
  let some (_, s) ← watchersOf r.raw | return
  tellChange s (if from_ matches .unbound then 4 else 3) from_ .unbound
  if (← watchersOf r.raw).isSome then toldOf.set r.raw

def takeWatched (r : USize) : BaseIO Unit := do
  if (← watchersOf r).isNone then return
  let a ← peek (r + 8)
  if a &&& 1 == 0 then taken.set (r, some (← contentAt a))
/-- Something writes the dict in the cell `r`: call its watchers while it has what it had. What they write there stays: the change is made again on that. -/
def setWatched (r new : USize) : BaseIO USize := do
  let (cell, kept) ← taken.modifyGet fun t => (t, (0, none))
  if (← toldOf.get) == r then
    toldOf.set 0
    return new
  let some (k, s) ← watchersOf r | return new
  let now ← peek (r + 8)
  let old ← if now &&& 1 == 0 then contentAt now else match kept with
    | some d => if cell == r then pure d else return new
    | none => return new
  -- another one, at the place of a dict whose end was never told
  if s.key == s.cell && old.guard.all (·.key != k) then return new
  let next ← contentAt new
  -- its object got another `__dict__`, and nothing else has this one (`giveDict` in `Objects.lean`)
  let ends := old.fwd.isNone && next.fwd.isSome && old.live > 0 && next.live == 0
  -- as `insertdict` does: another object than the one that is there. `is` says which these are: here two equal numbers or texts are one object.
  let what ← if ends then pure #[] else if next.live == 0 && old.live > 1 then pure #[(4, default)] else changes old.entries next.entries
  if what.isEmpty && !ends then return new
  -- no reference that the collector has not seen: the cell had it before
  if now &&& 1 != 0 then poke (r + 8) (← giveDict old)
  if ends then
    markCell r 0 128
    detach fun x => x.cell == r && x.kind == .dict
    tellChange s 5 .unbound .unbound
    return new
  for (event, e) in what do tellChange s event e.k (if event == 2 then .unbound else e.v)
  let left ← peek (r + 8)
  if isAt old left then return new
  let mut d ← contentAt left
  for (event, e) in what do
    if event == 4 then d := next
    else match ← (d.find e.h e.k eqv).toBaseIO with
      | .ok (some i) => d := if event == 2 then d.eraseAt i else d.setAt i e.v
      | .ok none => if event != 2 then d := d.push e.h e.k e.v
      | .error _ => pure ()
  dropDict new
  giveDict d

-- ============================================================
-- Functions of C
-- ============================================================

def addWatcher (what : String) (fs : Cell (Array USize)) (f : USize) : M USize := do
  let some i := (← fs.get).findIdx? (· == 0) | raise "RuntimeError" s!"no more {what} watcher IDs available"
  fs.modify (·.set! i f)
  return i.toUSize
/-- `validate_watcher_id` -/
def watcherAt (what bad unset : String) (fs : Cell (Array USize)) (id : UInt32) : M Nat := do
  if id ≥ 8 then raise "ValueError" s!"{bad} {what} watcher ID {id.toInt32.toInt}"
  if (← fs.get)[id.toNat]! == 0 then raise "ValueError" s!"{unset} {what} watcher set for ID {id}"
  return id.toNat
def noneLeft (fs : Cell (Array USize)) : BaseIO Bool := return (← fs.get).all (· == 0)

@[export PyFunction_AddWatcher] def functionAddWatcher (f : USize) : BaseIO USize := api (0 - 1) do
  let i ← addWatcher "func" funcWatchers f
  if (← funcWatch.get).isNone then
    -- those that were made before end too
    for v in ← liveObjects do attachFunc v
    funcWatch.set <| some fun event f x => do
      if event == 0 then discard <| (attachFunc f).toBaseIO
      let what := #["CREATE", "DESTROY", "MODIFY_CODE", "MODIFY_DEFAULTS", "MODIFY_KWDEFAULTS"][event]!
      lent #[f, x] fun p => tellAll funcWatchers 255 (return s!"PyFunction_EVENT_{what} watcher callback for {← reprV f}") fun g => callC g event.toUSize p[0]! p[1]!
  return i
@[export PyFunction_ClearWatcher] def functionClearWatcher (id : UInt32) : BaseIO USize := int0 do
  let i ← watcherAt "func" "invalid" "no" funcWatchers id
  funcWatchers.modify (·.set! i 0)
  if ← noneLeft funcWatchers then
    funcWatch.set none
    detach (·.kind == .func)
@[export PyCode_AddWatcher] def codeAddWatcher (f : USize) : BaseIO USize := api (0 - 1) do
  let i ← addWatcher "code" codeWatchers f
  if (← codeWatch.get).isNone then
    for v in ← liveObjects do attachCode v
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

@[export PyDict_AddWatcher] def dictAddWatcher (f : USize) : BaseIO USize := api (0 - 1) do
  let i ← addWatcher "dict" dictWatchers f
  dictWatch.set (some tellWhole)
  watchTake.set takeWatched
  watchSet.set setWatched
  return i
/-- The dicts keep the number: they are told to the next watcher that gets it. -/
@[export PyDict_ClearWatcher] def dictClearWatcher (id : UInt32) : BaseIO USize := int0 do
  let i ← watcherAt "dict" "Invalid" "No" dictWatchers id
  dictWatchers.modify (·.set! i 0)
  if ← noneLeft dictWatchers then dictWatch.set none
def watchedDict (id : UInt32) (o : USize) : M (Nat × Value × U) := do
  if !(← hasFlag o fDict) then raise "ValueError" "Cannot watch non-dictionary"
  let i ← watcherAt "dict" "Invalid" "No" dictWatchers id
  return (i, ← fromC o, ← dictOf o)
@[export PyDict_Watch] def dictWatchC (id : UInt32) (o : USize) : BaseIO USize := int0 do
  let (i, v, r) ← watchedDict id o
  let k ← attach v { kind := .dict, cell := r.raw }
  followed.modify (·.modify k fun s => { s with bits := s.bits ||| (1 <<< i.toUSize) })
  dictsBy.modify (·.insert r.raw k)
  markCell r.raw 128 0
@[export PyDict_Unwatch] def dictUnwatch (id : UInt32) (o : USize) : BaseIO USize := int0 do
  let (i, _, r) ← watchedDict id o
  let some k := (← dictsBy.get)[r.raw]? | return
  let some s := (← followed.get)[k]? | return
  let bits := s.bits &&& ~~~(1 <<< i.toUSize)
  if bits == 0 then
    markCell r.raw 0 128
    forget k s
  else followed.modify (·.insert k { s with bits })

end LeanPython.VM.Capi
