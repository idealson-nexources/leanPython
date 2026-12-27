/- `_xxsubinterpreters`, `_xxinterpchannels`: interpreters made and used from Python, and the queues between them. -/
import LeanPython.VM.Capi.Run
import LeanPython.VM.Capi.Module
import LeanPython.VM.Capi.Abstract
import LeanPython.VM.Capi.Frame
import LeanPython.VM.Mod
import LeanPython.VM.Bytecode.TestApi
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek)
open LeanPython.AST (CmpOp)

-- ============================================================
-- Values handed from one interpreter to another
-- ============================================================

/-- A value without any object of the interpreter it comes from: `make` gives it in the one that runs. -/
structure Xid where
  interp : Nat
  make : M Value
instance : Nonempty Xid := ⟨⟨0, pure .none⟩⟩

/-- Classes whose instances may be handed over, besides `None`, `int`, `bytes` and `str`. -/
initialize shareable : Cell (Array (Value × (Value → M (M Value)))) ← mkCell #[]

/-- Classes whose data C code gives, with the function that does, and how many times each was registered. -/
initialize cShareable : Cell (Array (Value × USize × Nat)) ← mkCell #[]
/-- What C code was given for a value handed over by Lean, by the number written in `data`. -/
initialize crossed : Cell (Std.HashMap USize Xid) ← mkCell {}
initialize nextCrossed : Cell USize ← mkCell 1

/-- The same bytes, elsewhere. -/
private def copyOf (b : ByteArray) : ByteArray := (ByteArray.emptyWithCapacity b.size).append b

-- `_PyCrossInterpreterData`: `data`, `obj`, `interp`, `new_object`, `free`
@[export PyLean_PyCrossInterpreterData_Init] def crossInit (d interp shared o new : USize) : BaseIO Unit := do
  poke d shared
  if o != 0 then incRef o
  poke (d + 8) o
  let i ← if interp == 0 then pure ((0 : USize) - 1) else (·.id.toUSize) <$> interpAt interp
  poke (d + 16) i
  poke (d + 24) new
  poke (d + 32) 0
@[export PyLean_PyCrossInterpreterData_InitWithSize] def crossInitSize (d interp size o new : USize) : BaseIO USize := do
  crossInit d interp 0 o new
  poke d (← calloc size)
  poke (d + 32) (← symAddr "PyMem_RawFree")
  return 0
@[export PyLean_PyCrossInterpreterData_Clear] def crossClear (_interp d : USize) : BaseIO Unit := do
  let p ← peek d
  if (← peek (d + 24)) == (← symAddr "PyLean_crossed") then crossed.modify (·.erase p)
  let free ← peek (d + 32)
  poke d 0
  if p != 0 && free != 0 then discard <| (callC free p).toBaseIO
  let o ← peek (d + 8)
  poke (d + 8) 0
  decRef? o
@[export PyLean_PyCrossInterpreterData_Release] def crossRelease (d : USize) : BaseIO USize := do
  let i := (← peek (d + 16)).toNat
  if !(← interps.get).any (·.id == i) then
    discard <| (raise "RuntimeError" s!"unrecognized interpreter ID {i}" : M Unit) |> int0
    return (0 : USize) - 1
  -- what it holds goes at once: memory and counts are common to all interpreters
  crossClear 0 d
  return 0
@[export PyLean_PyCrossInterpreterData_ReleaseAndRawFree] def crossReleaseFree (d : USize) : BaseIO USize := do
  let r ← crossRelease d
  cfree d
  return r
@[export PyLean_PyCrossInterpreterData_NewObject] def crossObject (d : USize) : BaseIO USize := do
  match ← (callC (← peek (d + 24)) d).toBaseIO with
  | .ok p => return p
  | .error e => leaf 0 (throw e)
@[export PyLean_crossed] def crossedObject (d : USize) : BaseIO USize := obj do
  let some x := (← crossed.get)[← peek d]? | raise "SystemError" "no value to hand over"
  x.make

private def getterOf (v : Value) : BaseIO USize := do
  let c ← typeOfM v
  return (((← cShareable.get).find? (isCls c ·.1)).map (·.2.1)).getD 0
@[export PyLean_PyCrossInterpreterData_RegisterClass] def crossRegister (c f : USize) : BaseIO USize := int0 do
  let v ← fromC c
  if !(v matches .cls _) then valueError "only classes may be registered"
  if f == 0 then valueError "missing 'getdata' func"
  if (← cShareable.get).any (isCls v ·.1) then cShareable.modify (·.map fun (k, g, n) => (k, g, if isCls v k then n + 1 else n))
  else cShareable.modify (·.push (v, f, 1))
@[export PyLean_PyCrossInterpreterData_UnregisterClass] def crossUnregister (c : USize) : BaseIO USize := leaf 0 do
  let v ← fromC c
  if !(← cShareable.get).any (isCls v ·.1) then return 0
  cShareable.modify fun a => (a.map fun (k, g, n) => (k, g, if isCls v k then n - 1 else n)).filter (·.2.2 > 0)
  return 1

/-- Data of an instance of a class of C. -/
private def crossByC (f : USize) (v : Value) (d : USize) : M Unit := do
  poke (d + 16) ((0 : USize) - 1)
  let o ← toC v
  let r ← tryCatch (callC f (← tstate.get) o d) fun e => do decRef o; throw e
  decRef o
  if r.toUInt32 != 0 then raise "SystemError" "the data of an object could not be read, without an exception"
  poke (d + 16) (← curInterp.get).id.toUSize
  if (← peek (d + 24)) == 0 then
    crossClear 0 d
    raise "SystemError" "missing new_object func"

def canShare (v : Value) : BaseIO Bool := do
  match v with
  | .none | .int _ | .bytes _ | .str _ | .wide _ => return true
  | _ =>
    let c ← typeOfM v
    return (← shareable.get).any (isCls c ·.1) || (← getterOf v) != 0

def share (v : Value) : M Xid := do
  let interp := (← curInterp.get).id
  match v with
  | .none | .str _ | .wide _ => return { interp, make := pure v }
  | .bytes b => return { interp, make := do return .bytes (copyOf b) }
  | .int n =>
    if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "try sending as bytes"
    return { interp, make := pure v }
  | _ =>
    let c ← typeOfM v
    for (t, f) in ← shareable.get do if isCls c t then return { interp, make := ← f v }
    let f ← getterOf v
    if f != 0 then
      let d ← calloc 40
      crossByC f v d
      -- it is received once
      return { interp, make := do
        let r ← (callC (← peek (d + 24)) d).toBaseIO
        crossClear 0 d
        cfree d
        match r with | .ok p => takeC p | .error e => throw e }
    valueError s!"{← strV v} does not support cross-interpreter data"

@[export PyLean_PyObject_CheckCrossInterpreterData] def crossCheck (o : USize) : BaseIO USize := int0 do
  let v ← fromC o
  if !(← canShare v) then valueError s!"{← strV v} does not support cross-interpreter data"
@[export PyLean_PyCrossInterpreterData_Lookup] def crossLookup (o : USize) : BaseIO USize := leaf 0 do
  let v ← fromC o
  let f ← getterOf v
  if f != 0 then return f
  if ← canShare v then symAddr "PyLean_crossGet" else return 0
@[export PyLean_PyObject_GetCrossInterpreterData] def crossData (o d : USize) : BaseIO USize := int0 do
  let v ← fromC o
  for i in [0:5] do poke (d + 8 * i.toUSize) 0
  poke (d + 16) ((0 : USize) - 1)
  let f ← getterOf v
  if f != 0 then return ← crossByC f v d
  let x ← share v
  let n ← nextCrossed.modifyGet fun n => (n, n + 1)
  crossed.modify (·.insert n x)
  crossInit d (← peek ((← tstate.get) + Off.ts.interp)) n 0 (← symAddr "PyLean_crossed")
@[export PyLean_crossGet] def crossGet (_t o d : USize) : BaseIO USize := crossData o d

-- ============================================================
-- Interpreters by number
-- ============================================================

/-- Has `v` a number in it (`PyNumber_Check`)? -/
private def isNumber (v : Value) : M Bool := do
  if v.prim matches .int _ | .bool _ | .float _ | .complex .. then return true
  return (← has v "__index__") || (← has v "__int__") || (← has v "__float__")

/-- An index, or an instance of `t`, whose payload starts with its number. -/
private def numberOf (what : String) (own : Value → M (Option Nat)) (v : Value) : M Nat := do
  if let some n ← own v then return n
  if !(← has v "__index__") && !(v matches .int _ | .bool _) then
    typeError s!"{what} ID must be an int, not {String.ofList ((← tpName (← typeOfM v)).toList.take 100)}"
  let n ← index v
  if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "int too big to convert"
  if n < 0 then valueError s!"{what} ID must be a non-negative int, got {← reprV v}"
  return n.toNat

private def hashNum (n : Int) : Int := n % 0x1FFFFFFFFFFFFFFF

initialize interpIdT : Value ← mkCls "builtins" "InterpreterID"

private def idIn (v : Value) : M (Option Nat) := do
  if ← isInstance v interpIdT then return some (← (← payload Nat v).get)
  return none
def interpNumber (v : Value) : M Nat := numberOf "interpreter" idIn v
def findInterp? (id : Nat) : BaseIO (Option Interp) := return (← interps.get).find? (·.id == id)
def findInterp (id : Nat) : M Interp := do
  match ← findInterp? id with
  | some i => return i
  | none => raise "RuntimeError" s!"unrecognized interpreter ID {id}"
private def change (id : Nat) (f : Interp → Interp) : BaseIO Unit := interps.modify (·.map fun i => if i.id == id then f i else i)

/-- The state that an interpreter had first. -/
def firstState (p : USize) : BaseIO USize := do
  let mut last := 0
  let mut t ← interpThreads p
  while t != 0 do
    last := t
    t ← threadStateNextOf t p
  return last

/-- One `InterpreterID` more. -/
private def hold (id : Nat) : BaseIO Unit := change id fun i => { i with holders := i.holders + 1 }
/-- One less; the interpreter made for the last one ends with it. -/
private def unhold (id : Nat) : M Unit := do
  let some i ← findInterp? id | return
  change id ({ · with holders := i.holders - 1 })
  if i.holders == 1 && i.needsHolder && i.id != (← curInterp.get).id && !i.running then
    let old ← threadStateSwap (← firstState i.ptr)
    endInterpreter (← tstate.get)
    discard <| threadStateSwap old

def newInterpId (id : Nat) (cls : Value := interpIdT) (force := false) : M Value := do
  if (← findInterp? id).isSome then hold id
  else if !force then discard <| findInterp id
  mkInst cls id

/-- Is the interpreter busy with its `__main__`? The main one always is. -/
private def busy (i : Interp) : Bool := i.running || i.id == 0

/-- `str(type(e))` and `str(e)`. -/
private def tellExc (e : Value) : M (String × String) := return (← strV (← typeOfM e), ← strV e)

initialize runFailed : Value ← mkExcClass "RunFailedError" "_xxsubinterpreters" (excT "RuntimeError")

/-- Run a text in the `__main__` of an interpreter; what is wrong if an exception comes out. -/
private def runIn (i : Interp) (code : ByteArray) (ns : Array (String × Xid)) : M (Option (Option (String × String))) := do
  let here := i.id == (← curInterp.get).id
  if busy i then raise "RuntimeError" "interpreter already running"
  change i.id ({ · with running := true })
  let old ← if here then pure 0 else threadStateSwap (← firstState i.ptr)
  let r ← (do
    let some (.module d) := (← rdDict sysModules).getStr? "__main__" | raise "RuntimeError" "interpreter has no __main__ module"
    for (k, x) in ns do
      let v ← x.make
      modDict d (·.setStr k v)
    let c ← compileC code (.str "<string>") 257 0 0xFFFFFFFF
    discard <| call (← getattr (.module builtinsD) "eval") #[c, .dict d, .dict d] : M Unit).toBaseIO
  let out ← match r with
    | .ok _ => pure none
    | .error e => match ← (tellExc e).toBaseIO with
      | .ok t => pure (some (some t))
      | .error _ =>
        IO.eprint "RunFailedError: script raised an uncaught exception (unable to format exception message)" |>.toBaseIO |> discard
        pure (some none)
  runPending
  change i.id ({ · with running := false })
  if !here then discard <| threadStateSwap old
  return out

private def initInterps : BaseIO Unit := do
  let t := interpIdT
  openCls t
  regNew t "id, *, force=False" fun c a => do
    start
    newInterpId (← interpNumber a[0]!) c (← optBool a[1]! false)
  regEnd t fun v => do unhold (← (← payload Nat v).get); return .none
  let num (v : Value) : M Int := return (← (← payload Nat v).get)
  regS t "__repr__" "" fun v _ => return mkText s!"{← shortName v}({← num v})"
  regS t "__str__" "" fun v _ => return mkText s!"{← num v}"
  regS t "__int__" "" fun v _ => return .int (← num v)
  regS t "__index__" "" fun v _ => return .int (← num v)
  regS t "__hash__" "" fun v _ => return .int (hashNum (← num v))
  for (name, op) in [("__eq__", CmpOp.eq), ("__ne__", .notEq)] do
    regS t name "value, /" fun v a => do
      let n ← num v
      if let some m ← idIn a[0]! then return .bool ((n == m) == (op == .eq))
      if ← isNumber a[0]! then compareOp op (.int n) a[0]! else return .notImpl
  if let .cls r := t then modCls r ({ · with hasDel := true, openT := false })

initialize initInterps

initialize defMod "_xxsubinterpreters" do
  let m := "_xxsubinterpreters"
  return [
    ("RunFailedError", runFailed), ("InterpreterID", interpIdT),
    ← fnS m "create" "*, isolated=1" fun a => do
      start
      let isolated := (← optInt a[0]! 1) != 0
      let old ← tstate.get
      let r ← createInterp (if isolated then 0x500 else 0x18C20) isolated
      match r with
      | .error msg =>
        let e ← mkExc (excT "ValueError") #[mkText s!"Py_NewInterpreterFromConfig: {msg}"]
        let x ← mkExc (excT "RuntimeError") #[.str "interpreter creation failed"]
        setContext x e
        throw x
      | .ok t =>
        let id := (← interpAt (← peek (t + Off.ts.interp))).id
        discard <| threadStateSwap old
        let v ← newInterpId id
        change id ({ · with needsHolder := true })
        return v,
    ← fnS m "destroy" "id" fun a => do
      start
      let i ← findInterp (← interpNumber a[0]!)
      if i.id == (← curInterp.get).id then raise "RuntimeError" "cannot destroy the current interpreter"
      if busy i then raise "RuntimeError" "interpreter running"
      let old ← threadStateSwap (← firstState i.ptr)
      endInterpreter (← tstate.get)
      discard <| threadStateSwap old
      return .none,
    ← fnS m "list_all" "" fun _ => do
      start
      mkList (← (← interps.get).mapM (newInterpId ·.id)),
    ← fnS m "get_current" "" fun _ => do start; newInterpId (← curInterp.get).id,
    ← fnS m "get_main" "" fun _ => do start; newInterpId 0,
    ← fnS m "is_running" "id" fun a => do start; return .bool (busy (← findInterp (← interpNumber a[0]!))),
    ← fnS m "run_string" "id, script, shared=None" fun a => do
      start
      let some code := a[1]!.prim.text? | typeError s!"run_string() argument 2 must be str, not {← shortName a[1]!}"
      let i ← findInterp (← interpNumber a[0]!)
      if code.contains '\x00' then valueError "source code string cannot contain null bytes"
      let .bytes code ← callMeth (mkText code) "encode" #[] | return .none
      let mut ns := #[]
      match a[2]!.prim with
      | .none | .unbound => pure ()
      | .dict d =>
        for (k, v) in (← rdDict d).items do
          let some k := k.prim.text? | typeError "bad argument type for built-in operation"
          ns := ns.push (k, ← share v)
      | _ => raise "SystemError" "bad argument to internal function"
      match ← runIn i code ns with
      | none => return .none
      | some none => outOfMemory
      | some (some (name, msg)) => throw (← call runFailed #[mkText s!"{name}: {msg}"]),
    ← fnS m "is_shareable" "obj" fun a => return .bool (← canShare a[0]!)]

-- ============================================================
-- Channels
-- ============================================================

/-- One end of a channel: the interpreters that used it, with whether it is still open for them, and how many have it open. -/
structure ChanEnd where
  users : Array (Nat × Bool) := #[]
  opened : Int := 0
structure Chan where
  opened : Bool := true
  /-- The end that sends is closed, the rest will be once the queue is empty. -/
  closing : Bool := false
  queue : Array Xid := #[]
  send : ChanEnd := {}
  recv : ChanEnd := {}
instance : Nonempty Chan := ⟨{}⟩
/-- A channel, `none` once closed, and how many `ChannelID` name it. -/
structure ChanRef where
  id : Nat
  chan : Option Chan := some {}
  holders : Int := 0
/-- All channels of the process, latest first; no Python object is in them. -/
initialize channels : Cell (Array ChanRef) ← mkCell #[]
initialize nextChannel : Cell Nat ← mkCell 0

initialize chanError : Value ← mkExcClass "ChannelError" "_xxinterpchannels" (excT "RuntimeError")
initialize chanNotFound : Value ← mkExcClass "ChannelNotFoundError" "_xxinterpchannels" chanError
initialize chanClosed : Value ← mkExcClass "ChannelClosedError" "_xxinterpchannels" chanError
initialize chanEmpty : Value ← mkExcClass "ChannelEmptyError" "_xxinterpchannels" chanError
initialize chanNotEmpty : Value ← mkExcClass "ChannelNotEmptyError" "_xxinterpchannels" chanError
private def failC {α : Type} (c : Value) (msg : String) : M α := do throw (← call c #[mkText msg])
private def notFound {α : Type} (id : Nat) : M α := failC chanNotFound s!"channel {id} not found"
private def isClosed {α : Type} (id : Nat) : M α := failC chanClosed s!"channel {id} is closed"

private def refOf (id : Nat) : M ChanRef := do
  match (← channels.get).find? (·.id == id) with
  | some r => return r
  | none => notFound id
private def putChan (id : Nat) (c : Option Chan) : BaseIO Unit := channels.modify (·.map fun r => if r.id == id then { r with chan := c } else r)
/-- The channel, which must be open. -/
private def chanOf (id : Nat) : M Chan := do
  match (← refOf id).chan with
  | some c => if c.opened then return c else isClosed id
  | none => isClosed id

/-- The end as used by an interpreter; `none` if it closed it. -/
private def ChanEnd.use (e : ChanEnd) (i : Nat) : Option ChanEnd :=
  match e.users.find? (·.1 == i) with
  | some (_, true) => some e
  | some _ => none
  | none => some { users := e.users.push (i, true), opened := e.opened + 1 }
private def ChanEnd.shut (e : ChanEnd) (i : Nat) (add : Bool) : ChanEnd :=
  if e.users.any (·.1 == i) then { users := e.users.map fun u => if u.1 == i then (i, false) else u, opened := e.opened - 1 }
  else if add then { e with users := e.users.push (i, false) }
  else e
private def ChanEnd.shutAll (e : ChanEnd) : ChanEnd := { users := e.users.map fun u => (u.1, false), opened := e.opened - e.users.size }
private def Chan.stillOpen (c : Chan) : Bool := c.send.opened != 0 || c.recv.opened != 0 || (c.send.users.isEmpty && c.recv.users.isEmpty)

/-- Identifier of a channel: its number, the end it stands for (1 to send, -1 to receive, 0 for both), and whether what is received
from it is an object of the module `interpreters`. -/
structure ChanId where
  id : Nat
  side : Int
  resolve : Bool
instance : Nonempty ChanId := ⟨⟨0, 0, false⟩⟩
initialize chanIdT : Value ← mkCls "_xxinterpchannels" "ChannelID"

private def newChanId (x : ChanId) (force := false) : M Value := do
  if (← channels.get).any (·.id == x.id) then channels.modify (·.map fun r => if r.id == x.id then { r with holders := r.holders + 1 } else r)
  else if !force then notFound x.id
  mkInst chanIdT x
private def chanNumber (v : Value) : M Nat :=
  numberOf "channel" (fun v => do if ← isInstance v chanIdT then return some (← (← payload ChanId v).get).id else return none) v

private def initChanId : BaseIO Unit := do
  let t := chanIdT
  let get (v : Value) : M ChanId := do (← payload ChanId v).get
  regNoNew [t]
  regEnd t fun v => do
    let id := (← get v).id
    if let some r := (← channels.get).find? (·.id == id) then
      if r.holders == 1 then channels.modify (·.filter (·.id != id))
      else channels.modify (·.map fun r => if r.id == id then { r with holders := r.holders - 1 } else r)
    return .none
  regS t "__repr__" "" fun v _ => do
    let x ← get v
    return mkText s!"{← shortName v}({x.id}{if x.side == 1 then ", send=True" else if x.side == -1 then ", recv=True" else ""})"
  regS t "__str__" "" fun v _ => return mkText s!"{(← get v).id}"
  regS t "__int__" "" fun v _ => return .int (← get v).id
  regS t "__index__" "" fun v _ => return .int (← get v).id
  regS t "__hash__" "" fun v _ => return .int (hashNum (← get v).id)
  for (name, op) in [("__eq__", CmpOp.eq), ("__ne__", .notEq)] do
    regS t name "value, /" fun v a => do
      let x ← get v
      if ← isInstance a[0]! chanIdT then
        let y ← get a[0]!
        return .bool ((x.id == y.id && x.side == y.side) == (op == .eq))
      if ← isNumber a[0]! then compareOp op (.int x.id) a[0]! else return .notImpl
  regGet t "end" fun v => do
    let x ← get v
    return mkText (if x.side == 1 then "send" else if x.side == -1 then "recv" else "both")
  for (name, side) in [("send", (1 : Int)), ("recv", -1)] do
    regGet t name fun v => do newChanId { ← get v with side } true
  if let .cls r := t then modCls r ({ · with hasDel := true })
  shareable.modify (·.push (t, fun v => do
    let x ← get v
    return do
      let id ← newChanId { x with resolve := false }
      if x.side == 0 || !x.resolve then return id
      -- an end of a channel as the high-level module has it, or the identifier
      match ← (do
        let m ← try (← importHook.get) "interpreters" catch _ => (← importHook.get) "test.support.interpreters"
        call (← getattr m (if x.side == -1 then "RecvChannel" else "SendChannel")) #[id] : M Value).toBaseIO with
      | .ok c => return c
      | .error _ => return id))
initialize initChanId

/-- An interpreter ends: what it sent and nobody received goes with it. -/
initialize interpEnd.modify (·.push fun i => channels.modify (·.map fun r => { r with chan := r.chan.map fun c =>
  let c := { c with queue := c.queue.filter (·.interp != i), send := c.send.shut i false, recv := c.recv.shut i false }
  { c with opened := c.stillOpen } }))

initialize defMod "_xxinterpchannels" do
  let m := "_xxinterpchannels"
  let me : BaseIO Nat := return (← curInterp.get).id
  return [
    ("ChannelError", chanError), ("ChannelNotFoundError", chanNotFound), ("ChannelClosedError", chanClosed),
    ("ChannelEmptyError", chanEmpty), ("ChannelNotEmptyError", chanNotEmpty), ("ChannelID", chanIdT),
    ← fnS m "create" "" fun _ => do
      let id ← nextChannel.modifyGet fun n => (n, n + 1)
      channels.modify (#[{ id }] ++ ·)
      newChanId ⟨id, 0, false⟩,
    ← fnS m "destroy" "cid" fun a => do
      let id ← chanNumber a[0]!
      discard <| refOf id
      channels.modify (·.filter (·.id != id))
      return .none,
    ← fnS m "list_all" "" fun _ => do mkList (← (← channels.get).mapM fun r => newChanId ⟨r.id, 0, false⟩),
    ← fnS m "list_interpreters" "cid, *, send" fun a => do
      start
      let id ← chanNumber a[0]!
      let send ← truthy a[1]!
      let c ← chanOf id
      if send && c.closing then isClosed id
      let users := (if send then c.send else c.recv).users
      let mut out := #[]
      for i in ← interps.get do if users.any (· == (i.id, true)) then out := out.push (← newInterpId i.id)
      mkList out,
    ← fnS m "send" "cid, obj" fun a => do
      let id ← chanNumber a[0]!
      if (← chanOf id).closing then isClosed id
      let x ← share a[1]!
      -- the channel as it is now: C code may have given the data
      let c ← chanOf id
      let some send := c.send.use (← me) | failC chanClosed s!"channel {id} is already closed"
      putChan id (some { c with send, queue := c.queue.push x })
      return .none,
    ← fnS m "recv" "cid, default=<unrepresentable>" fun a => do
      let id ← chanNumber a[0]!
      let c ← chanOf id
      let some recv := c.recv.use (← me) | failC chanClosed s!"channel {id} is already closed"
      let c := { c with recv }
      match c.queue[0]? with
      | some x =>
        let queue := c.queue.extract 1 c.queue.size
        putChan id (if queue.isEmpty && c.closing then none else some { c with queue })
        x.make
      | none =>
        putChan id (if c.closing then none else some c)
        if a[1]! matches .unbound then failC chanEmpty s!"channel {id} is empty" else return a[1]!,
    ← fnS m "close" "cid, *, send=False, recv=False, force=False" fun a => do
      let id ← chanNumber a[0]!
      let side := (if ← optBool a[1]! false then 1 else 0) - (if ← optBool a[2]! false then (1 : Int) else 0)
      let force ← optBool a[3]! false
      let some c := (← refOf id).chan | isClosed id
      if !force && side == 1 && c.closing then isClosed id
      if !c.opened then isClosed id
      if !force && !c.queue.isEmpty then
        if side != 1 then failC chanNotEmpty s!"channel {id} may not be closed if not empty (try force=True)"
        putChan id (some { c with closing := true })
      else putChan id none
      return .none,
    ← fnS m "release" "cid, *, send=False, recv=False, force=False" fun a => do
      let id ← chanNumber a[0]!
      let (s, r) := (← optBool a[1]! false, ← optBool a[2]! false)
      let c ← chanOf id
      let i ← me
      let c := if s || !r then { c with send := c.send.shut i true } else c
      let c := if r || !s then { c with recv := c.recv.shut i true } else c
      -- both ends given say the same as none
      putChan id (some { c with opened := c.stillOpen })
      return .none,
    ← fnS m "_channel_id" "id, *, send=None, recv=None, force=False, _resolve=False" fun a => do
      let id ← chanNumber a[0]!
      let flag (v : Value) : M Int := do if v matches .unbound then return -1 else if ← truthy v then return 1 else return 0
      let (s, r) := (← flag a[1]!, ← flag a[2]!)
      if s == 0 && r == 0 then valueError "'send' and 'recv' cannot both be False"
      newChanId ⟨id, if s == 1 then (if r == 1 then 0 else 1) else if r == 1 then -1 else 0, ← optBool a[4]! false⟩ (← optBool a[3]! false)]

/-- An interpreter ends: its modules made in one step, and the copies of their namespaces whoever loaded them last
(`_PyImport_ClearModulesByIndex`). -/
initialize interpEnd.modify (·.push fun _ => do
  let mods := (← stateMods.get).toList
  stateMods.set {}
  for (_, p) in mods do
    if ← isModule p then
      let d ← peek (p + modDefAt)
      if d != 0 then
        let copy ← peek (d + Off.mdef.m_copy)
        poke (d + Off.mdef.m_copy) 0
        decRef? copy
    decRef p)

/-- `_PyImport_ClearExtension`: a module made in one step is forgotten. -/
def clearExtension (n f : String) : M Unit := do
  let some d := (← single.get)[(n, f)]? | return
  poke (d + Off.mdef.m_init) 0
  let copy ← peek (d + Off.mdef.m_copy)
  poke (d + Off.mdef.m_copy) 0
  decRef? copy
  if (← stateMods.get).contains (← peek (d + Off.mdef.m_index)) then discard <| stateRemove d
  single.modify (·.erase (n, f))

-- ============================================================
-- What `_testinternalcapi` looks at
-- ============================================================

/-- The list that gets the names of the functions whose frames are evaluated. -/
initialize evalRecords : Cell Value ← mkCell .none
initialize perInterp evalRecords .none
/-- `record_eval`, called as any evaluator written in C is. -/
@[export PyLean_test_record_eval] def recordEval (ts f : USize) (exc : UInt32) : BaseIO USize := do
  let bad ← int0 do
    if let .func r ← fromC (← peek (f + Off.iframe.f_funcobj)) then discard <| callMeth (← evalRecords.get) "append" #[mkText (← rdFunc r).name]
  if bad != 0 then return 0
  evalFrameDefault ts f exc
@[extern c inline "({ extern size_t PyLean_test_record_eval(size_t, size_t, uint32_t); (size_t)PyLean_test_record_eval; })"] private opaque recordEvalAt (u : Unit) : USize
/-- `_PyInterpreterState_SetEvalFrameFunc` on the interpreter that runs. -/
def evalWith (f : USize) : M Value := do
  start
  setEvalFrameFunc (← peek ((← tstate.get) + Off.ts.interp)) f
  return .none

initialize Bytecode.moreTests.modify fun old => do return (← old) ++ [
  ← fnS "_testinternalcapi" "pending_identify" "interpid, /" fun a => do
    let n ← interpNumber a[0]!
    if !(← interps.get).any (·.id == n) then raise "RuntimeError" s!"unrecognized interpreter ID {n}"
    let seen ← mkCell (none : Option Nat)
    let put : M Bool := Bytecode.addCall n (do seen.set (some (← curInterp.get).id))
    let pause : M Unit := do discard <| call (← getattr (← importModule "time") "sleep") #[.float 0.0005]
    while !(← put) do pause
    repeat
      if let some i := ← seen.get then return .int i
      pause
    return .none,
  ← fnS "_testinternalcapi" "set_eval_frame_record" "list, /" fun a => do
    if !(a[0]!.prim matches .list _) then typeError "argument must be a list"
    evalRecords.set a[0]!
    evalWith (recordEvalAt ()),
  ← fnS "_testinternalcapi" "set_eval_frame_default" "" fun _ => evalWith 0,
  ← fnS "_testinternalcapi" "clear_extension" "name, filename, /" fun a => do
    let (some n, some f) := (a[0]!.prim.text?, a[1]!.prim.text?) | typeError "clear_extension() takes a name and a file"
    clearExtension n f
    return .none]

end LeanPython.VM.Capi
