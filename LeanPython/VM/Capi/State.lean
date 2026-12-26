/- C API: threads and their states, the lock of the interpreter, locks and thread-local storage of `pythread.h`, pending calls
(`Python/pystate.c`, `Python/ceval_gil.c`, `Python/thread.c`).

The functions that may be called without the lock, or by a thread that Lean does not know, are made of C calls alone:
a thread is made known to Lean by `PyGILState_Ensure`. -/
import LeanPython.VM.Capi.Errors
import LeanPython.VM.Lib.Thread
import LeanPython.VM.Lib.Sysmods
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32)

-- ============================================================
-- What each thread has of its own
-- ============================================================

@[extern c inline "({ static __thread size_t v_[2]; if (#1) v_[#2] = #3; v_[#2]; })"] private opaque ownPrim' (set : UInt8) (i v : USize) : BaseIO USize
@[noinline] private def ownSlot (set : UInt8) (i v : USize) : BaseIO USize := ownPrim' set i v
/-- `PyThreadState` of this thread, whether it has the lock or not; 0 if it has none. -/
def myState : BaseIO USize := ownSlot 0 0 0
def setMyState (t : USize) : BaseIO Unit := discard <| ownSlot 1 0 t
/-- The state whose frames and exceptions this thread has: C may give several states to one thread. -/
def loaded : BaseIO USize := ownSlot 0 1 0
def setLoaded (t : USize) : BaseIO Unit := discard <| ownSlot 1 1 t
@[extern c inline "({ static size_t cur_; if (#1) __atomic_store_n(&cur_, #2, __ATOMIC_RELAXED); __atomic_load_n(&cur_, __ATOMIC_RELAXED); })"] private opaque curPrim (set : UInt8) (v : USize) : BaseIO USize
@[noinline] private def curSlot (set : UInt8) (v : USize) : BaseIO USize := curPrim set v
/-- The current state, for threads that may not have the lock, which must not touch the cell. -/
def rawState : BaseIO USize := curSlot 0 0
/-- A sub-interpreter, or the main one. All of them share the lock; `sys`, `builtins` and what else is kept in global cells
holds the values of the one that runs, `saved` puts those of this one back. -/
structure Interp where
  ptr : USize
  id : Nat
  dict : USize := 0
  saved : Array (BaseIO Unit) := #[]
  /-- What its `sys.modules`, `sys` and `builtins` hold while it does not run, for the collector (`worlds`). -/
  world : Option U := none
  /-- How many `InterpreterID` name it, and whether it ends with the last one; whether its `__main__` is running a text (`_xxsubinterpreters`). -/
  holders : Nat := 0
  needsHolder : Bool := false
  running : Bool := false
instance : Inhabited Interp := ⟨{ ptr := 0, id := 0 }⟩
/-- All interpreters, the main one first. -/
initialize interps : Cell (Array Interp) ← mkCell #[]
/-- The one whose values stand in the cells. -/
initialize inside : Cell USize ← mkCell 0
/-- What a new interpreter is, at its first turn. -/
initialize born : Cell InterpInfo ← mkCell {}
/-- The number of an interpreter in keys and owners (`placeBits`). -/
def placeOf (id : Nat) : USize := if id == 0 then 0 else (((id - 1) % 0xFFFF + 1).toUSize) <<< 48
/-- Put the values of an interpreter in place of those of the one that ran, or new ones if it has none yet. Only cells are read and written:
no Python code runs, nothing can fail, and no object ends, for each value that goes was kept just before. -/
@[noinline] def enterInterp (p : USize) : BaseIO Unit := do
  let old ← inside.get
  inside.set p
  swapPatched
  let parts ← (← interpParts.get).mapM (·.keep)
  -- not one that has just ended
  if let some i := (← interps.get).find? (·.ptr == old) then
    let w ← match i.world with
      | some w => pure w
      | none => do
        let w ← mkU ((Dict.empty, Dict.empty, Dict.empty) : Dict × Dict × Dict)
        (← theWorlds).modify (·.push w)
        pure w
    (w.ref (Dict × Dict × Dict)).set (← rdDict sysModules, ← rdDict sysD, ← rdDict builtinsD)
    interps.modify (·.map fun i => if i.ptr == old then { i with saved := parts, world := some w } else i)
  let next := (← interps.get).find? (·.ptr == p)
  let back := next.map (·.saved) |>.getD #[]
  if let some w := next.bind (·.world) then (w.ref (Dict × Dict × Dict)).set (Dict.empty, Dict.empty, Dict.empty)
  interps.modify (·.map fun i => if i.ptr == p then { i with saved := #[] } else i)
  if back.isEmpty then
    for part in ← interpParts.get do part.renew
    curInterp.set (← born.get)
  for f in back do f
  swapPatched
  changePlace
  -- the tools that watch are those of the interpreter
  tracing.set false
  startTracing
  attention.set true
where
  /-- What ended waits for the interpreter that made it, and what waited for this one is dealt with next. What is left of one that is over goes. -/
  changePlace : BaseIO Unit := do
    let out ← place.get
    let here := placeOf (← curInterp.get).id
    let objs ← deadObjs.modifyGet fun a => (a, #[])
    let keys ← deadKeys.modifyGet fun a => (a, #[])
    place.set here
    let keys := (← awayKeys.modifyGet fun a => (a, #[])) ++ keys
    let objs := (← awayObjs.modifyGet fun a => (a, #[])) ++ objs.map fun o => (out, o.ref)
    let known := (← interps.get).map (placeOf ·.id)
    for (p, u) in objs do
      if p == here then deadObjs.modify (·.push ⟨u, ⟨()⟩⟩)
      else if known.contains p then awayObjs.modify (·.push (p, u))
    for k in keys do
      let p := k &&& placeBits
      if p == here then deadKeys.modify (·.push k)
      else if known.contains p then awayKeys.modify (·.push k)
      else
        for w in (← weakTab.get)[k]?.getD #[] do
          (w.ref WeakData).modify ({ · with alive := false, cls := .none, prim := .unbound, callback := .none, called := false })
        weakTab.modify (·.erase k)
def setState (t : USize) : BaseIO Unit := do
  discard <| curSlot 1 t
  tstate.set t
  if t != 0 then
    let i ← peek (t + Off.ts.interp)
    if i != (← inside.get) then enterInterp i
    if (← curInterp.get).id != 0 then Ffi.inMain.set false
    else Ffi.inMain.set ((← curThread.get) == (← mainThread.get))
  stackOf t
  ctxP.set (← if t == 0 then pure 0 else peek (t + Off.ts.context))
  ctxSeen.set 0
  -- the exception that is handled goes with the state
  handledP.set (← if t == 0 then pure 0 else handledAt)

@[extern c inline "({ extern unsigned long pthread_self(void); (size_t)pthread_self(); })"] opaque self_ (u : UInt8) : BaseIO USize
@[extern c inline "({\n%:ifdef __APPLE__\nuint64_t t_ = 0; extern int pthread_threadid_np(void*, uint64_t*); pthread_threadid_np(0, &t_); (size_t)t_;\n%:else\n extern long syscall(long, ...); (size_t)syscall(186); \n%:endif\n})"] private opaque tid_ (u : UInt8) : BaseIO USize
/-- Bytes of stack that this thread has. -/
@[extern c inline "({\n%:ifdef __APPLE__\nextern unsigned long pthread_self(void); extern size_t pthread_get_stacksize_np(unsigned long); pthread_get_stacksize_np(pthread_self());\n%:else\n char at_[64]; size_t n_ = 0; void* p_; extern int pthread_getattr_np(unsigned long, void*); extern int pthread_attr_getstack(void*, void**, size_t*); extern int pthread_attr_destroy(void*); \
  extern unsigned long pthread_self(void); if (pthread_getattr_np(pthread_self(), at_) == 0) { pthread_attr_getstack(at_, &p_, &n_); pthread_attr_destroy(at_); } n_; \n%:endif\n})"]
private opaque stackRoom (u : UInt8) : BaseIO USize

-- ============================================================
-- States
-- ============================================================

/-- First of the states, latest first. -/
initialize states' : Cell USize ← mkCell 0
initialize stateCount : Cell USize ← mkCell 1

/-- A state for this thread, which it does not have yet. -/
def newState (interp : USize) : BaseIO USize := do
  let t ← calloc tsSize
  let id := (← stateCount.get) + 1
  stateCount.set id
  poke (t + Off.ts.interp) interp
  poke32 (t + Off.ts.py_recursion_limit) (← recLimit.get).toUInt32
  poke32 (t + Off.ts.py_recursion_remaining) (← recLimit.get).toUInt32
  poke32 (t + Off.ts.c_recursion_remaining) 10000
  poke (t + Off.ts.cframe) (t + Off.ts.root_cframe)
  poke (t + Off.ts.exc_info) (t + Off.ts.exc_state)
  poke (t + Off.ts.id) id
  let h ← states'.get
  poke (t + Off.ts.next) h
  if h != 0 then poke (h + Off.ts.prev) t
  states'.set t
  return t
/-- Give the lock if this thread has just taken it. The result passes through here to be a mere word before that: it may come out of a cell in a box. -/
@[noinline] private def leaveWith (mine r : USize) : BaseIO USize := do
  if mine != 0 then discard <| Ffi.gilOp 2
  return r
/-- For what C code may ask without the lock: with it all the same, unless this takes a second, for whoever has it may wait for this thread. -/
@[always_inline, inline] private def anyhow (act : Unit → BaseIO USize) : BaseIO USize := do
  let mine ← Ffi.gilOp 10 1000000000
  leaveWith mine (← act ())
/-- Attach a state to this thread. -/
def bindState (t : USize) : BaseIO Unit := do
  poke (t + Off.ts.thread_id) (← self_ 0)
  poke (t + Off.ts.native_thread_id) (← tid_ 0)
  setMyState t
initialize mainInterp : Cell USize ← mkCell 0

/-- Frames and exceptions of the states that share their thread with the one in use. -/
initialize stash : Cell (Std.HashMap USize TState) ← mkCell {}
/-- Use the frames and exceptions of a state, once this thread has the lock. -/
def load (t : USize) : BaseIO Unit := do
  let was ← loaded
  if was == t then return
  if was != 0 then
    let s ← snapshot
    stash.modify (·.insert was s)
  match (← stash.get)[t]? with
  | some s =>
    stash.modify (·.erase t)
    restore s
  | none => restore { ctx := ← mkInst0 contextT ({} : Ctx) }
  setLoaded t

/-- This thread has just taken the lock: its state is the current one. -/
def entered : BaseIO Unit := do
  let mut t ← myState
  if t == 0 then
    let me ← curThread.get
    let id := (← bornIn.get)[me]?.getD 0
    bornIn.modify (·.erase me)
    t ← newState (((← interps.get).find? (·.id == id)).map (·.ptr) |>.getD (← mainInterp.get))
    bindState t
    setLoaded t
    poke32 (t + Off.ts.gilstate_counter) 1
  setState t

/-- Exceptions sent to a thread, by interpreter and thread. -/
initialize asyncExcs : Cell (Std.HashMap (USize × USize) Value) ← mkCell {}
/-- Release what a state holds. -/
def clearState (t : USize) : BaseIO Unit := do
  if !(← asyncExcs.get).isEmpty then
    let k := (← peek (t + Off.ts.interp), ← peek (t + Off.ts.thread_id))
    asyncExcs.modify (·.erase k)
  for o in [Off.ts.dict, Off.ts.current_exception, Off.ts.async_exc, Off.ts.exc_state, Off.ts.context] do
    let p ← peek (t + o)
    poke (t + o) 0
    decRef? p
def freeState (t : USize) : BaseIO Unit := do
  let there ← stash.modifyGet fun m => (m[t]?, m.erase t)
  if (← loaded) == t then
    setLoaded 0
    dropSentinel (← sentinel.modifyGet fun l => (l, .none))
  if let some s := there then dropSentinel s.sentinel
  let prev ← peek (t + Off.ts.prev)
  let next ← peek (t + Off.ts.next)
  if prev == 0 then states'.set next else poke (prev + Off.ts.next) next
  if next != 0 then poke (next + Off.ts.prev) prev
  let c ← peek (t + Off.ts.datastack_chunk)
  if c != 0 then cfree c
  cfree t

/-- Called at the start of the C API, by the thread that has the lock. -/
def startStates : BaseIO Unit := do
  let t ← tstate.get
  mainInterp.set (← peek (t + Off.ts.interp))
  states'.set t
  interps.set #[{ ptr := ← mainInterp.get, id := 0 }]
  inside.set (← mainInterp.get)
  setMyState t
  setLoaded t
  setState t
  extLoaded.set true
  threadSwitch.set entered
  threadEnd.set do
    let t ← myState
    if t != 0 then
      clearState t
      setMyState 0
      setState 0
      freeState t
initialize startHooks.modify (·.push startStates)

/-- Give the lock; the state that was current. -/
def release : BaseIO USize := do
  -- a number, not the object in `tstate`, which would be dropped after the turn
  let t ← rawState
  -- other threads see the lists as C left them
  discard <| syncIn.toBaseIO
  setState 0
  gilRelease
  return t
/-- Take the lock again. -/
def acquire (t : USize) : BaseIO Unit := do
  let err ← errnoGet
  setMyState t
  gilAcquire
  load t
  setState t
  syncOut
  errnoPut err

@[noinline] def fatal (f msg : String) : BaseIO Unit := do
  (← fatalReport.get) s!"{f}: {msg}"
private def needState (t : USize) (f : String) : BaseIO Unit := do
  if t == 0 then fatal f "the function must be called with the GIL held, after Python initialization and before Python finalization, but the GIL is released (the current Python thread state is NULL)"

@[export PyEval_SaveThread] def evalSaveThread : BaseIO USize := do
  needState (← tstate.get) "PyEval_SaveThread"
  release
@[export PyEval_RestoreThread] def evalRestoreThread (t : USize) : BaseIO Unit := acquire t
@[export PyEval_AcquireThread] def evalAcquireThread (t : USize) : BaseIO Unit := acquire t
@[export PyEval_ReleaseThread] def evalReleaseThread (_t : USize) : BaseIO Unit := discard release
@[export PyEval_AcquireLock] def evalAcquireLock : BaseIO Unit := do acquire (← myState)
@[export PyEval_ReleaseLock] def evalReleaseLock : BaseIO Unit := discard release
@[export PyEval_InitThreads] def evalInitThreads : BaseIO Unit := pure ()
@[export PyEval_ThreadsInitialized] def evalThreadsInitialized : BaseIO UInt32 := do if ← unstarted then return 0 else return 1

/-- Does this thread have the lock? Only the holder can find its own state there; but a function of C that Lean calls after giving the lock
(`Ffi.blocking`) leaves the state in its place, hence the look at `holder`, which every way of giving it empties. -/
private def holding : BaseIO Bool := do
  let t ← myState
  return t != 0 && (← rawState) == t && (← Ffi.holder.get) == (← self_ 0).toNat
/-- The state of this thread, 0 if it does not have the lock: `tstate` is then the one of another. -/
def current : BaseIO USize := do if ← holding then tstate.get else return 0
-- before the start nothing is checked, and the answer is yes
@[export PyGILState_Check] def gilStateCheck : BaseIO UInt32 := do if ← unstarted then return 1 else return if ← holding then 1 else 0
@[export PyGILState_GetThisThreadState] def gilStateThis : BaseIO USize := myState

/-- First call of a thread of C, now known to Lean. -/
@[noinline] private def newcomer : BaseIO Unit := do
  -- its state is made as soon as it has the lock (`entered`)
  gilAcquire
  threaded.set true
  alert
  let small := ((← stackRoom 0) / 0x4000).toNat
  let limit ← recLimit.get
  restore { ctx := ← mkInst0 contextT ({} : Ctx), depth := if small < limit then limit - small else 0 }
  syncOut
@[noinline] private def again (t : USize) : BaseIO Unit := do
  if !(← holding) then acquire t
  poke32 (t + Off.ts.gilstate_counter) ((← peek32 (t + Off.ts.gilstate_counter)) + 1)
@[export PyGILState_Ensure] def gilStateEnsure : BaseIO UInt32 := do
  let err ← errnoGet
  let had ← holding
  let t ← myState
  if t == 0 then newcomer else again t
  errnoPut err
  return if had then 0 else 1
@[export PyGILState_Release] def gilStateRelease (old : UInt32) : BaseIO Unit := do
  let t ← myState
  if t == 0 then fatal "PyGILState_Release" "auto-releasing thread-state, but no thread-state for this thread"
  let n := (← peek32 (t + Off.ts.gilstate_counter)) - 1
  poke32 (t + Off.ts.gilstate_counter) n
  if n == 0 then
    -- finalizers may ask for the lock and give it back meanwhile
    poke32 (t + Off.ts.gilstate_counter) 1
    clearState t
    let me ← ident
    locForget (· == me)
    curExc.set .none
    runPending
    dropSentinel (← sentinel.modifyGet fun l => (l, .none))
    discard <| syncIn.toBaseIO
    restore {}
    setState 0
    setMyState 0
    freeState t
    giveTurn (leaves := true)
  else if old == 1 then discard release

@[export PyThreadState_Get] def threadStateGet : BaseIO USize := do
  let t ← tstate.get
  needState t "PyThreadState_Get"
  return t
@[export PyLean_PyThreadState_UncheckedGet] def threadStateUnchecked : BaseIO USize := do if ← unstarted then return 0 else current
@[export PyThreadState_Swap] def threadStateSwap (new : USize) : BaseIO USize := do
  let old ← current
  if new == old then return old
  if new == 0 then discard release
  else if old == 0 then acquire new
  else
    discard <| syncIn.toBaseIO
    setMyState new
    load new
    setState new
    syncOut
  return old
@[export PyThreadState_New] def threadStateNew (interp : USize) : BaseIO USize := anyhow fun _ => newState interp
@[export PyLean_PyThreadState_Prealloc] def threadStatePrealloc (interp : USize) : BaseIO USize := anyhow fun _ => newState interp
@[export PyThreadState_Clear] def threadStateClear (t : USize) : BaseIO Unit := clearState t
@[export PyThreadState_Delete] def threadStateDelete (t : USize) : BaseIO Unit := do
  if (← myState) == t then setMyState 0
  discard <| anyhow fun _ => do freeState t; return 0
@[export PyThreadState_DeleteCurrent] def threadStateDeleteCurrent : BaseIO Unit := do
  let t ← tstate.get
  setState 0
  setMyState 0
  freeState t
  restore {}
  giveTurn (leaves := (← ident) != (← mainThread.get))
/-- The state of an interpreter that follows in the list. -/
def threadStateNextOf (t i : USize) : BaseIO USize := do
  let mut n ← peek (t + Off.ts.next)
  while n != 0 do
    if (← peek (n + Off.ts.interp)) == i then break
    n ← peek (n + Off.ts.next)
  return n
@[export PyThreadState_Next] def threadStateNext (t : USize) : BaseIO USize := anyhow fun _ => do threadStateNextOf t (← peek (t + Off.ts.interp))
@[export PyThreadState_GetInterpreter] def threadStateInterp (t : USize) : BaseIO USize := peek (t + Off.ts.interp)
@[export PyThreadState_GetID] def threadStateId (t : USize) : BaseIO USize := peek (t + Off.ts.id)
@[export PyLean_PyThreadState_GetDict] def threadStateDictOf (t : USize) : BaseIO USize := do
  if t == 0 then return 0
  if (← peek (t + Off.ts.dict)) == 0 then poke (t + Off.ts.dict) (← toC (← mkDict Dict.empty))
  peek (t + Off.ts.dict)
@[export PyThreadState_GetDict] def threadStateDict : BaseIO USize := do threadStateDictOf (← tstate.get)
@[export PyThreadState_EnterTracing] def threadStateEnterTracing (t : USize) : BaseIO Unit := do
  poke32 (t + Off.ts.tracing) ((← peek32 (t + Off.ts.tracing)) + 1)
  untraced.modify (· + 1)
  tracing.set false
@[export PyThreadState_LeaveTracing] def threadStateLeaveTracing (t : USize) : BaseIO Unit := do
  let n := (← peek32 (t + Off.ts.tracing)) - 1
  poke32 (t + Off.ts.tracing) n
  untraced.set n.toNat
  if n == 0 then startTracing

@[export PyInterpreterState_Get] def interpGet : BaseIO USize := do
  let t ← tstate.get
  needState t "PyInterpreterState_Get"
  peek (t + Off.ts.interp)
@[export PyInterpreterState_Main] def interpMain : BaseIO USize := do if ← unstarted then return 0 else anyhow fun _ => mainInterp.get
@[export PyInterpreterState_Head] def interpHead : BaseIO USize := do if ← unstarted then return 0 else anyhow fun _ => return ((← interps.get).back?.map (·.ptr)).getD 0
@[export PyInterpreterState_Next] def interpNext (i : USize) : BaseIO USize := anyhow fun _ => do
  let all ← interps.get
  let some k := all.findIdx? (·.ptr == i) | return 0
  return if k == 0 then 0 else all[k - 1]!.ptr
/-- What is known of an interpreter. -/
def interpAt (p : USize) : BaseIO Interp := return ((← interps.get).find? (·.ptr == p)).getD { ptr := p, id := 0 }
@[export PyLean_PyGILState_GetInterpreterStateUnsafe] def interpUnsafe : BaseIO USize := interpMain
@[export PyInterpreterState_GetID] def interpId (i : USize) : BaseIO USize := anyhow fun _ => return (← interpAt i).id.toUSize
@[export PyInterpreterState_ThreadHead] def interpThreads (i : USize) : BaseIO USize := anyhow fun _ => do
  let t ← states'.get
  if t == 0 then return 0
  if (← peek (t + Off.ts.interp)) == i then return t
  threadStateNextOf t i
@[export PyInterpreterState_GetDict] def interpGetDict (p : USize) : BaseIO USize := do
  let i ← interpAt p
  if i.dict != 0 then return i.dict
  let d ← toC (← mkDict Dict.empty)
  interps.modify (·.map fun i => if i.ptr == p then { i with dict := d } else i)
  return d
/-- Fill and empty the interpreter that is current (set by `Interpreter/Core.lean`). -/
initialize interpStart : Cell (M Unit) ← mkCell (raise "RuntimeError" "the interpreter was not started")
initialize interpStop : Cell (M Unit) ← mkCell (pure ())
initialize interpCount : Cell Nat ← mkCell 0
/-- What to do when the interpreter that has this number ends. -/
initialize interpEnd : Cell (Array (Nat → BaseIO Unit)) ← mkCell #[]
/-- A new interpreter and its first state, which becomes the current one; the error if it cannot be made. -/
def createInterp (flags : Nat) (ownGil : Bool) : BaseIO (Except String USize) := do
  let old ← current
  if old == 0 then
    gilAcquire
    syncOut
  else if let .error e ← (audit "cpython.PyInterpreterState_New" #[]).toBaseIO then return .error (← said e)
  let id ← interpCount.modifyGet fun n => (n + 1, n + 1)
  let p ← calloc interpRoom
  interps.modify (·.push { ptr := p, id })
  let t ← newState p
  bindState t
  load t
  born.set { id, flags, ownGil }
  setState t
  let r ← (← interpStart.get).toBaseIO
  match r with
  | .ok _ => syncOut; return .ok t
  | .error e =>
    let msg ← said e
    dropInterp t
    if old != 0 then acquire old
    return .error msg
where
  said (e : Value) : BaseIO String := do match ← (strV e).toBaseIO with | .ok s => return s | .error _ => return "the interpreter could not start"
  /-- Forget a state and its interpreter, and give the lock. -/
  dropInterp (t : USize) : BaseIO Unit := do
    let p ← peek (t + Off.ts.interp)
    for u in [sysModules, sysD, builtinsD] do modDict u fun _ => Dict.empty
    runPending
    discard <| collect 2 false
    clearState t
    let dict := (← interpAt p).dict
    decRef? dict
    discard <| syncIn.toBaseIO
    setState 0
    setMyState 0
    freeState t
    if let some w := (← interpAt p).world then (← theWorlds).modify (·.filter (·.addr != w.addr))
    interps.modify (·.filter (·.ptr != p))
    cfree p
    restore {}
    gilRelease
@[export Py_EndInterpreter] def endInterpreter (t : USize) : BaseIO Unit := do
  if t != (← tstate.get) then fatal "Py_EndInterpreter" "thread is not current"
  if (← curFrame.get).isSome then fatal "Py_EndInterpreter" "thread still has a frame"
  let p ← peek (t + Off.ts.interp)
  if p == (← mainInterp.get) then fatal "Py_EndInterpreter" "this is the main interpreter"
  discard <| syncIn.toBaseIO
  if let some f := (← rdDict sysModules).getStr? "threading" then
    match ← (do discard <| callMeth f "_shutdown" #[]).toBaseIO with | _ => pure ()
  runPending
  match ← runExitFns.toBaseIO with | _ => pure ()
  if (← interpThreads p) != t || (← threadStateNextOf t p) != 0 then fatal "Py_EndInterpreter" "not the last thread"
  match ← (← interpStop.get).toBaseIO with | _ => pure ()
  let id := (← curInterp.get).id
  for f in ← interpEnd.get do f id
  createInterp.dropInterp t
@[export PyInterpreterState_New] def interpNew : BaseIO USize := leaf 0 do raise "NotImplementedError" "PyInterpreterState_New: use Py_NewInterpreter()"
@[export PyLean_PyInterpreterState_GetMainModule] def interpMainModule (_i : USize) : BaseIO USize := obj do
  match (← rdDict sysModules).getStr? "__main__" with
  | some m => return m
  | none => raise "RuntimeError" "interpreter has no __main__ module"
-- an interpreter is made and ended whole, by `Py_NewInterpreter` and `Py_EndInterpreter`
@[export PyInterpreterState_Clear] def interpClear (_i : USize) : BaseIO Unit := fatal "PyInterpreterState_Clear" "use Py_EndInterpreter()"
@[export PyInterpreterState_Delete] def interpDelete (_i : USize) : BaseIO Unit := fatal "PyInterpreterState_Delete" "use Py_EndInterpreter()"
@[export PyLean_PyThreadState_Init] def threadStateInit (_t : USize) : BaseIO Unit := fatal "_PyThreadState_Init" "_PyThreadState_Init() is for internal use only"
/-- `Py_RTFLAGS_...` that the interpreter has. -/
@[export PyLean_PyInterpreterState_HasFeature] def interpHasFeature (_i f : USize) : BaseIO UInt32 := do
  let have_ := (← curInterp.get).flags.toUSize
  return if f != 0 && (have_ &&& f) == f then 1 else 0

-- ============================================================
-- Exceptions sent to a thread, calls asked for by C
-- ============================================================

/-- Only a thread of this interpreter is found. -/
@[export PyThreadState_SetAsyncExc] def setAsyncExc (id e : USize) : BaseIO UInt32 := do
  let here ← inside.get
  -- a thread that did not have its turn since the C API started has no state yet
  let no := (← curInterp.get).id
  let mut known := (← curThread.get) == id.toNat || ((← VM.states.get)[id.toNat]?).any (·.interp == no)
  let mut t ← interpThreads here
  while t != 0 do
    if (← peek (t + Off.ts.thread_id)) == id then known := true
    t ← threadStateNextOf t here
  if !known then return 0
  if e == 0 then asyncExcs.modify (·.erase (here, id))
  else match ← (fromC e).toBaseIO with
    | .ok v => asyncExcs.modify (·.insert (here, id) v); alert
    | .error e => setErr e
  return 1

/-- Calls waiting: a ring written by any thread, or by a signal handler. Operations: 0 how many, 1 put, 2 function of the first, 3 its argument, 4 drop it, 5 a new lock (in a
new process, whose other threads are gone). -/
@[extern c inline "({ static size_t f_[32], a_[32]; static unsigned r_, w_; static char l_; size_t x_ = 0; if (#1 == 5) __atomic_clear(&l_, __ATOMIC_RELEASE); while (__atomic_test_and_set(&l_, __ATOMIC_ACQUIRE)) ; \
  if (#1 == 0) x_ = w_ - r_; else if (#1 == 1) { if (w_ - r_ < 31) { f_[w_ % 32] = #2; a_[w_ % 32] = #3; w_++; x_ = 1; } } else if (#1 == 2) x_ = f_[r_ % 32]; else if (#1 == 3) x_ = a_[r_ % 32]; else if (#1 == 4) r_++; \
  __atomic_clear(&l_, __ATOMIC_RELEASE); x_; })"]
private opaque pendPrim (op : UInt8) (f a : USize) : BaseIO USize
@[noinline] private def pend (op : UInt8) (f a : USize := 0) : BaseIO USize := pendPrim op f a
initialize VM.afterForkChild.modify fun old => do old; discard <| pend 5
@[export Py_AddPendingCall] def addPendingCall (f a : USize) : BaseIO UInt32 := do
  if (← pend 1 f a) == 0 then return 0xFFFFFFFF
  -- a mark, and not `alert`: this thread may have no lock
  discard <| Ffi.sigState 4 65
  return 0
initialize callsBusy : Cell Bool ← mkCell false
/-- The main thread makes the calls that wait, except from within one of them. -/
partial def runCalls : M Unit := do
  if ← callsBusy.get then return
  callsBusy.set true
  try go ()
  catch e =>
    callsBusy.set false
    if (← pend 0) != 0 then alert
    throw e
  callsBusy.set false
where go (_ : Unit) : M Unit := do
  if (← pend 0) != 0 then
    let f ← pend 2
    let a ← pend 3
    discard <| pend 4
    let r ← callC f a
    if r.toUInt32 != 0 then discard <| status r
    go ()
@[export Py_MakePendingCalls] def makePendingCalls : BaseIO USize := int0 do
  (← Ffi.signalHook.get)
  if ← Ffi.mayHandle then runCalls

initialize attendHook.modify fun old => do
  old
  discard <| Ffi.sigState 3 65
  if ← started.get then
    if ← Ffi.mayHandle then
      runCalls
    else if (← pend 0) != 0 then alert
    if !(← asyncExcs.get).isEmpty then
      let me := (← inside.get, (← curThread.get).toUSize)
      match (← asyncExcs.get)[me]? with
      | none => alert
      | some e =>
        asyncExcs.modify (·.erase me)
        throw (← if e matches .cls _ then call e #[] else pure e)

-- ============================================================
-- Depth of calls
-- ============================================================

@[export Py_CheckRecursiveCall] def checkRecursive (_t what : USize) : BaseIO USize := do
  leaf (0 - 1) do raise "RecursionError" s!"maximum recursion depth exceeded{← cstr what}"

-- ============================================================
-- `pythread.h`: C alone
-- ============================================================

@[extern c inline "({\n%:ifdef __APPLE__\nextern void* calloc(size_t, size_t); extern int pthread_mutex_init(void*, void*); extern int pthread_cond_init(void*, void*); char* p_ = (char*)calloc(1, 128); if (p_) { pthread_mutex_init(p_, 0); pthread_cond_init(p_ + 64, 0); *(int*)(p_ + 112) = 1; } (size_t)p_;\n%:else\n extern void* malloc(size_t); extern int sem_init(void*, int, unsigned); void* p_ = malloc(32); if (p_) sem_init(p_, 0, 1); (size_t)p_; \n%:endif\n})"] private opaque semNew (u : UInt8) : BaseIO USize
@[extern c inline "({\n%:ifdef __APPLE__\nextern int pthread_mutex_destroy(void*); extern int pthread_cond_destroy(void*); extern void free(void*); char* p_ = (char*)#1; if (p_) { pthread_cond_destroy(p_ + 64); pthread_mutex_destroy(p_); free(p_); } lean_box(0);\n%:else\n extern int sem_destroy(void*); extern void free(void*); if (#1) { sem_destroy((void*)#1); free((void*)#1); } lean_box(0); \n%:endif\n})"] private opaque semFree (p : USize) : BaseIO Unit
@[extern c inline "({\n%:ifdef __APPLE__\nextern int pthread_mutex_lock(void*); extern int pthread_mutex_unlock(void*); extern int pthread_cond_signal(void*); char* p_ = (char*)#1; pthread_mutex_lock(p_); *(int*)(p_ + 112) = 1; pthread_cond_signal(p_ + 64); pthread_mutex_unlock(p_); lean_box(0);\n%:else\n extern int sem_post(void*); sem_post((void*)#1); lean_box(0); \n%:endif\n})"] private opaque semPost (p : USize) : BaseIO Unit
/-- 0 not acquired, 1 acquired, 2 interrupted by a signal; the time is in microseconds, negative for no limit. -/
@[extern c inline "({\n%:ifdef __APPLE__\nextern int pthread_mutex_lock(void*); extern int pthread_mutex_unlock(void*); extern int pthread_cond_wait(void*, void*); extern int pthread_cond_timedwait_relative_np(void*, void*, const void*); extern uint64_t clock_gettime_nsec_np(int); \
  char* p_ = (char*)#1; int64_t us_ = (int64_t)#2; uint64_t end_ = us_ > 0 ? clock_gettime_nsec_np(4) + (uint64_t)us_ * 1000 : 0; uint32_t r_ = 0; pthread_mutex_lock(p_); \
  for (;;) { if (*(int*)(p_ + 112)) { *(int*)(p_ + 112) = 0; r_ = 1; break; } if (us_ == 0) break; \
    if (us_ < 0) pthread_cond_wait(p_ + 64, p_); else { uint64_t now_ = clock_gettime_nsec_np(4); if (now_ >= end_) break; int64_t ts_[2] = {(int64_t)((end_ - now_) / 1000000000u), (int64_t)((end_ - now_) % 1000000000u)}; \
      if (pthread_cond_timedwait_relative_np(p_ + 64, p_, ts_) != 0) continue; } \
    if (#3 && !*(int*)(p_ + 112)) { r_ = 2; break; } } pthread_mutex_unlock(p_); r_;\n%:else\n extern int sem_wait(void*); extern int sem_trywait(void*); extern int sem_timedwait(void*, void*); extern int clock_gettime(int, void*); extern int* __errno_location(void); \
  int64_t us_ = (int64_t)#2; int64_t ts_[2]; int e_; if (us_ > 0) { clock_gettime(0, ts_); ts_[0] += us_ / 1000000; ts_[1] += (us_ % 1000000) * 1000; if (ts_[1] >= 1000000000) { ts_[0]++; ts_[1] -= 1000000000; } } \
  do { int r_ = us_ > 0 ? sem_timedwait((void*)#1, ts_) : us_ == 0 ? sem_trywait((void*)#1) : sem_wait((void*)#1); e_ = r_ == 0 ? 0 : *__errno_location(); } while (e_ == 4 && !#3); \
  (uint32_t)(e_ == 0 ? 1 : e_ == 4 ? 2 : 0); \n%:endif\n})"]
private opaque semWait (p : USize) (us : USize) (intr : UInt32) : BaseIO UInt32

@[export PyThread_init_thread] def threadInit : BaseIO Unit := pure ()
@[export PyThread_allocate_lock] def threadAllocLock : BaseIO USize := semNew 0
@[export PyThread_free_lock] def threadFreeLock (p : USize) : BaseIO Unit := semFree p
@[export PyThread_acquire_lock_timed] def threadAcquireTimed (p us : USize) (intr : UInt32) : BaseIO UInt32 := semWait p us intr
@[export PyThread_acquire_lock] def threadAcquire (p : USize) (wait : UInt32) : BaseIO UInt32 := semWait p (if wait != 0 then 0 - 1 else 0) 0
@[export PyThread_release_lock] def threadRelease (p : USize) : BaseIO Unit := semPost p
@[export PyLean_PyThread_at_fork_reinit] def threadForkLock (p : USize) : BaseIO UInt32 := do
  let q ← semNew 0
  if q == 0 then return 0xFFFFFFFF
  poke p q
  return 0

@[extern c inline "({ static size_t size_; if (#1) size_ = #2; size_; })"] private opaque sizePrim (set : UInt8) (n : USize) : BaseIO USize
@[noinline] private def stackSize (set : UInt8) (n : USize) : BaseIO USize := sizePrim set n
@[extern c inline "({ extern int pthread_create(unsigned long*, void*, void*(*)(void*), void*); extern int pthread_detach(unsigned long); extern int pthread_attr_init(void*); extern int pthread_attr_setstacksize(void*, size_t); \
  extern int pthread_attr_destroy(void*); char at_[64]; unsigned long t_ = 0; pthread_attr_init(at_); if (#3) pthread_attr_setstacksize(at_, #3); \
  int r_ = pthread_create(&t_, at_, (void*(*)(void*))#1, (void*)#2); pthread_attr_destroy(at_); if (r_ == 0) pthread_detach(t_); r_ == 0 ? (size_t)t_ : (size_t)-1; })"]
private opaque createPrim (f a size : USize) : BaseIO USize
@[export PyThread_start_new_thread] def threadStart (f a : USize) : BaseIO USize := do createPrim f a (← stackSize 0 0)
@[extern c inline "({ extern void pthread_exit(void*); pthread_exit(0); lean_box(0); })"] private opaque exitPrim (u : UInt8) : BaseIO Unit
@[export PyThread_exit_thread] def threadExit : BaseIO Unit := exitPrim 0
@[export PyThread_get_thread_ident] def threadIdent : BaseIO USize := self_ 0
@[export PyThread_get_thread_native_id] def threadNativeId : BaseIO USize := tid_ 0
@[export PyThread_get_stacksize] def threadGetStack : BaseIO USize := stackSize 0 0
@[export PyThread_set_stacksize] def threadSetStack (n : USize) : BaseIO UInt32 := do
  if n != 0 && n < 0x4000 then return 0xFFFFFFFF
  discard <| stackSize 1 n
  return 0
@[export PyThread_GetInfo] def threadGetInfo : BaseIO USize := obj do getattr (.module sysD) "thread_info"

-- `pthread_key_t` is an `unsigned`, and an `unsigned long` on macOS
@[extern c inline "({\n%:ifdef __APPLE__\nextern int pthread_key_create(unsigned long*, void*); unsigned long k_;\n%:else\nextern int pthread_key_create(unsigned*, void*); unsigned k_;\n%:endif\npthread_key_create(&k_, 0) == 0 ? (uint32_t)k_ : 0xFFFFFFFFu; })"] private opaque keyNew (u : UInt8) : BaseIO UInt32
@[extern c inline "({ extern int pthread_key_delete(unsigned long); pthread_key_delete(#1); lean_box(0); })"] private opaque keyFree (k : UInt32) : BaseIO Unit
@[extern c inline "({ extern int pthread_setspecific(unsigned long, const void*); (uint32_t)(pthread_setspecific(#1, (void*)#2) ? -1 : 0); })"] private opaque keySet (k : UInt32) (v : USize) : BaseIO UInt32
@[extern c inline "({ extern void* pthread_getspecific(unsigned long); (size_t)pthread_getspecific(#1); })"] private opaque keyGet (k : UInt32) : BaseIO USize
@[export PyThread_create_key] def threadKeyNew : BaseIO UInt32 := keyNew 0
@[export PyThread_delete_key] def threadKeyFree (k : UInt32) : BaseIO Unit := keyFree k
@[export PyThread_set_key_value] def threadKeySet (k : UInt32) (v : USize) : BaseIO UInt32 := keySet k v
@[export PyThread_get_key_value] def threadKeyGet (k : UInt32) : BaseIO USize := keyGet k
@[export PyThread_delete_key_value] def threadKeyDrop (k : UInt32) : BaseIO Unit := discard <| keySet k 0
@[export PyThread_ReInitTLS] def threadKeyReinit : BaseIO Unit := pure ()
-- `Py_tss_t` is { int made; unsigned key; }
@[export PyThread_tss_alloc] def tssAlloc : BaseIO USize := calloc 8
@[export PyThread_tss_is_created] def tssMade (p : USize) : BaseIO UInt32 := peek32 p
@[export PyThread_tss_create] def tssCreate (p : USize) : BaseIO UInt32 := do
  if (← peek32 p) != 0 then return 0
  let k ← keyNew 0
  if k == 0xFFFFFFFF then return k
  poke32 (p + 4) k
  poke32 p 1
  return 0
@[export PyThread_tss_delete] def tssDelete (p : USize) : BaseIO Unit := do
  if (← peek32 p) != 0 then
    keyFree (← peek32 (p + 4))
    poke32 p 0
@[export PyThread_tss_free] def tssFree (p : USize) : BaseIO Unit := do
  if p != 0 then
    tssDelete p
    cfree p
@[export PyThread_tss_set] def tssSet (p v : USize) : BaseIO UInt32 := do keySet (← peek32 (p + 4)) v
@[export PyThread_tss_get] def tssGet (p : USize) : BaseIO USize := do keyGet (← peek32 (p + 4))

underscored stateNames "_PyThreadState_Init _PyThreadState_UncheckedGet _PyThreadState_Prealloc _PyThreadState_GetDict _PyGILState_GetInterpreterStateUnsafe _PyInterpreterState_GetMainModule _PyInterpreterState_HasFeature _PyThread_at_fork_reinit"

end LeanPython.VM.Capi
