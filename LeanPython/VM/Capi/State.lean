/- C API: threads and their states, the lock of the interpreter, locks and thread-local storage of `pythread.h`, pending calls
(`Python/pystate.c`, `Python/ceval_gil.c`, `Python/thread.c`).

The functions that may be called without the lock, or by a thread that Lean does not know, are made of C calls alone:
a thread is made known to Lean by `PyGILState_Ensure`. -/
import LeanPython.VM.Capi.Errors
import LeanPython.VM.Lib.Thread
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
@[extern c inline "({ static size_t cur_; if (#1) __atomic_store_n(&cur_, #2, __ATOMIC_RELAXED); __atomic_load_n(&cur_, __ATOMIC_RELAXED); })"] private opaque curPrim (set : UInt8) (v : USize) : BaseIO USize
@[noinline] private def curSlot (set : UInt8) (v : USize) : BaseIO USize := curPrim set v
/-- The current state, for threads that may not have the lock, which must not touch the cell. -/
def rawState : BaseIO USize := curSlot 0 0
def setState (t : USize) : BaseIO Unit := do
  discard <| curSlot 1 t
  tstate.set t
  stackOf t
  ctxP.set (← if t == 0 then pure 0 else peek (t + Off.ts.context))
  ctxSeen.set 0
  -- the exception that is handled goes with the state
  handledP.set (← if t == 0 then pure 0 else handledAt)

@[extern c inline "({ extern void lean_initialize_thread(void); lean_initialize_thread(); lean_box(0); })"] private opaque leanThread : BaseIO Unit
@[extern c inline "({ extern int pause(void); for (;;) pause(); lean_box(0); })"] private opaque stopHere : BaseIO Unit
@[extern c inline "({ extern unsigned long pthread_self(void); (size_t)pthread_self(); })"] opaque self_ (u : UInt8) : BaseIO USize
@[extern c inline "({ extern long syscall(long, ...); (size_t)syscall(186); })"] private opaque tid_ (u : UInt8) : BaseIO USize
/-- Bytes of stack that this thread has. -/
@[extern c inline "({ char at_[64]; size_t n_ = 0; void* p_; extern int pthread_getattr_np(unsigned long, void*); extern int pthread_attr_getstack(void*, void**, size_t*); extern int pthread_attr_destroy(void*); \
  extern unsigned long pthread_self(void); if (pthread_getattr_np(pthread_self(), at_) == 0) { pthread_attr_getstack(at_, &p_, &n_); pthread_attr_destroy(at_); } n_; })"]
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
/-- Attach a state to this thread. -/
def bindState (t : USize) : BaseIO Unit := do
  poke (t + Off.ts.thread_id) (← self_ 0)
  poke (t + Off.ts.native_thread_id) (← tid_ 0)
  setMyState t
initialize mainInterp : Cell USize ← mkCell 0

/-- This thread has just taken the lock: its state is the current one. -/
def entered : BaseIO Unit := do
  let mut t ← myState
  if t == 0 then
    t ← newState (← mainInterp.get)
    bindState t
    poke32 (t + Off.ts.gilstate_counter) 1
  setState t

/-- Release what a state holds. -/
def clearState (t : USize) : BaseIO Unit := do
  for o in [Off.ts.dict, Off.ts.current_exception, Off.ts.async_exc, Off.ts.exc_state, Off.ts.context] do
    let p ← peek (t + o)
    poke (t + o) 0
    decRef? p
def freeState (t : USize) : BaseIO Unit := do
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
  setMyState t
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
  let t ← tstate.get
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
  -- daemon threads do not run any more once the interpreter ends
  if ← Ffi.finalizing.get then if (← ident) != (← mainThread.get) then
    giveTurn
    stopHere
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
@[export PyEval_ThreadsInitialized] def evalThreadsInitialized : BaseIO UInt32 := return 1

/-- Does this thread have the lock? Only the holder can find its own state there. -/
private def holding : BaseIO Bool := do
  let t ← myState
  return t != 0 && (← rawState) == t
@[export PyGILState_Check] def gilStateCheck : BaseIO UInt32 := return if ← holding then 1 else 0
@[export PyGILState_GetThisThreadState] def gilStateThis : BaseIO USize := myState

/-- First call of a thread of C, now known to Lean. -/
@[noinline] private def newcomer : BaseIO Unit := do
  -- its state is made as soon as it has the lock (`entered`)
  gilAcquire
  threaded.set true
  alert
  let small := ((← stackRoom 0) / 0x4000).toNat
  let limit ← recLimit.get
  restore { ctx := ← mkInst contextT ({} : Ctx), depth := if small < limit then limit - small else 0 }
  syncOut
@[noinline] private def again (t : USize) : BaseIO Unit := do
  if !(← holding) then acquire t
  poke32 (t + Off.ts.gilstate_counter) ((← peek32 (t + Off.ts.gilstate_counter)) + 1)
@[export PyGILState_Ensure] def gilStateEnsure : BaseIO UInt32 := do
  let err ← errnoGet
  let had ← holding
  let t ← myState
  if t == 0 then
    leanThread
    newcomer
  else again t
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
    locForget (← ident)
    curExc.set .none
    runPending
    discard <| syncIn.toBaseIO
    restore {}
    setState 0
    setMyState 0
    freeState t
    giveTurn
  else if old == 1 then discard release

@[export PyThreadState_Get] def threadStateGet : BaseIO USize := do
  let t ← tstate.get
  needState t "PyThreadState_Get"
  return t
@[export PyLean_PyThreadState_UncheckedGet] def threadStateUnchecked : BaseIO USize := tstate.get
@[export PyThreadState_Swap] def threadStateSwap (new : USize) : BaseIO USize := do
  let old ← tstate.get
  if new == old then return old
  if new == 0 then discard release
  else if old == 0 then acquire new
  else
    setMyState new
    setState new
  return old
@[export PyThreadState_New] def threadStateNew (interp : USize) : BaseIO USize := newState interp
@[export PyLean_PyThreadState_Prealloc] def threadStatePrealloc (interp : USize) : BaseIO USize := newState interp
@[export PyThreadState_Clear] def threadStateClear (t : USize) : BaseIO Unit := clearState t
@[export PyThreadState_Delete] def threadStateDelete (t : USize) : BaseIO Unit := do
  if (← myState) == t then setMyState 0
  freeState t
@[export PyThreadState_DeleteCurrent] def threadStateDeleteCurrent : BaseIO Unit := do
  let t ← tstate.get
  setState 0
  setMyState 0
  freeState t
  restore {}
  giveTurn
@[export PyThreadState_Next] def threadStateNext (t : USize) : BaseIO USize := peek (t + Off.ts.next)
@[export PyThreadState_GetInterpreter] def threadStateInterp (t : USize) : BaseIO USize := peek (t + Off.ts.interp)
@[export PyThreadState_GetID] def threadStateId (t : USize) : BaseIO USize := peek (t + Off.ts.id)
@[export PyLean_PyThreadState_GetDict] def threadStateDictOf (t : USize) : BaseIO USize := do
  if t == 0 then return 0
  if (← peek (t + Off.ts.dict)) == 0 then poke (t + Off.ts.dict) (← toC (← mkDict Dict.empty))
  peek (t + Off.ts.dict)
@[export PyThreadState_GetDict] def threadStateDict : BaseIO USize := do threadStateDictOf (← tstate.get)
@[export PyThreadState_EnterTracing] def threadStateEnterTracing (t : USize) : BaseIO Unit := do
  poke32 (t + Off.ts.tracing) ((← peek32 (t + Off.ts.tracing)) + 1)
  tracing.set false
@[export PyThreadState_LeaveTracing] def threadStateLeaveTracing (t : USize) : BaseIO Unit := do
  let n := (← peek32 (t + Off.ts.tracing)) - 1
  poke32 (t + Off.ts.tracing) n
  if n == 0 then startTracing

@[export PyInterpreterState_Get] def interpGet : BaseIO USize := do
  let t ← tstate.get
  needState t "PyInterpreterState_Get"
  peek (t + Off.ts.interp)
@[export PyInterpreterState_Main] def interpMain : BaseIO USize := mainInterp.get
@[export PyInterpreterState_Head] def interpHead : BaseIO USize := mainInterp.get
@[export PyInterpreterState_Next] def interpNext (_i : USize) : BaseIO USize := return 0
@[export PyLean_PyGILState_GetInterpreterStateUnsafe] def interpUnsafe : BaseIO USize := mainInterp.get
@[export PyInterpreterState_GetID] def interpId (_i : USize) : BaseIO USize := return 0
@[export PyInterpreterState_ThreadHead] def interpThreads (_i : USize) : BaseIO USize := states'.get
initialize interpDict : Cell USize ← mkCell 0
@[export PyInterpreterState_GetDict] def interpGetDict (_i : USize) : BaseIO USize := do
  if (← interpDict.get) == 0 then interpDict.set (← toC (← mkDict Dict.empty))
  interpDict.get
@[export PyInterpreterState_New] def interpNew : BaseIO USize := leaf 0 do raise "RuntimeError" "one interpreter per process"
@[export PyLean_PyInterpreterState_GetMainModule] def interpMainModule (_i : USize) : BaseIO USize := obj do
  match (← rdDict sysModules).getStr? "__main__" with
  | some m => return m
  | none => raise "RuntimeError" "interpreter has no __main__ module"
-- there is only the main interpreter, which these may not end
@[export PyInterpreterState_Clear] def interpClear (_i : USize) : BaseIO Unit := fatal "PyInterpreterState_Clear" "this is the main interpreter"
@[export PyInterpreterState_Delete] def interpDelete (_i : USize) : BaseIO Unit := fatal "PyInterpreterState_Delete" "this is the main interpreter"
@[export PyLean_PyThreadState_Init] def threadStateInit (_t : USize) : BaseIO Unit := fatal "_PyThreadState_Init" "_PyThreadState_Init() is for internal use only"
/-- `Py_RTFLAGS_...` that the main interpreter has. -/
@[export PyLean_PyInterpreterState_HasFeature] def interpHasFeature (_i f : USize) : BaseIO UInt32 :=
  return if f != 0 && ((0x18C20 : USize) &&& f) == f then 1 else 0

-- ============================================================
-- Exceptions sent to a thread, calls asked for by C
-- ============================================================

initialize asyncExcs : Cell (Std.HashMap Nat Value) ← mkCell {}
@[export PyThreadState_SetAsyncExc] def setAsyncExc (id e : USize) : BaseIO UInt32 := do
  let mut t ← states'.get
  let mut known := (← VM.states.get).contains id.toNat || (← curThread.get) == id.toNat
  while t != 0 do
    if (← peek (t + Off.ts.thread_id)) == id then known := true
    t ← peek (t + Off.ts.next)
  if !known then return 0
  if e == 0 then asyncExcs.modify (·.erase id.toNat)
  else match ← (fromC e).toBaseIO with
    | .ok v => asyncExcs.modify (·.insert id.toNat v); alert
    | .error e => setErr e
  return 1

/-- Calls waiting: a ring written by any thread, or by a signal handler. Operations: 0 how many, 1 put, 2 function of the first, 3 its argument, 4 drop it. -/
@[extern c inline "({ static size_t f_[32], a_[32]; static unsigned r_, w_; static char l_; size_t x_ = 0; while (__atomic_test_and_set(&l_, __ATOMIC_ACQUIRE)) ; \
  if (#1 == 0) x_ = w_ - r_; else if (#1 == 1) { if (w_ - r_ < 32) { f_[w_ % 32] = #2; a_[w_ % 32] = #3; w_++; x_ = 1; } } else if (#1 == 2) x_ = f_[r_ % 32]; else if (#1 == 3) x_ = a_[r_ % 32]; else r_++; \
  __atomic_clear(&l_, __ATOMIC_RELEASE); x_; })"]
private opaque pendPrim (op : UInt8) (f a : USize) : BaseIO USize
@[noinline] private def pend (op : UInt8) (f a : USize := 0) : BaseIO USize := pendPrim op f a
@[export Py_AddPendingCall] def addPendingCall (f a : USize) : BaseIO UInt32 := do
  if (← pend 1 f a) == 0 then return 0xFFFFFFFF
  alert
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
  if ← Ffi.inMain.get then runCalls

initialize attendHook.modify fun old => do
  old
  if ← started.get then
    if ← Ffi.inMain.get then
      runCalls
    else if (← pend 0) != 0 then alert
    if !(← asyncExcs.get).isEmpty then
      let me ← curThread.get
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

@[extern c inline "({ extern void* malloc(size_t); extern int sem_init(void*, int, unsigned); void* p_ = malloc(32); if (p_) sem_init(p_, 0, 1); (size_t)p_; })"] private opaque semNew (u : UInt8) : BaseIO USize
@[extern c inline "({ extern int sem_destroy(void*); extern void free(void*); if (#1) { sem_destroy((void*)#1); free((void*)#1); } lean_box(0); })"] private opaque semFree (p : USize) : BaseIO Unit
@[extern c inline "({ extern int sem_post(void*); sem_post((void*)#1); lean_box(0); })"] private opaque semPost (p : USize) : BaseIO Unit
/-- 0 not acquired, 1 acquired, 2 interrupted by a signal; the time is in microseconds, negative for no limit. -/
@[extern c inline "({ extern int sem_wait(void*); extern int sem_trywait(void*); extern int sem_timedwait(void*, void*); extern int clock_gettime(int, void*); extern int* __errno_location(void); \
  int64_t us_ = (int64_t)#2; int64_t ts_[2]; int e_; if (us_ > 0) { clock_gettime(0, ts_); ts_[0] += us_ / 1000000; ts_[1] += (us_ % 1000000) * 1000; if (ts_[1] >= 1000000000) { ts_[0]++; ts_[1] -= 1000000000; } } \
  do { int r_ = us_ > 0 ? sem_timedwait((void*)#1, ts_) : us_ == 0 ? sem_trywait((void*)#1) : sem_wait((void*)#1); e_ = r_ == 0 ? 0 : *__errno_location(); } while (e_ == 4 && !#3); \
  (uint32_t)(e_ == 0 ? 1 : e_ == 4 ? 2 : 0); })"]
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

@[extern c inline "({ extern int pthread_key_create(unsigned*, void*); unsigned k_; pthread_key_create(&k_, 0) == 0 ? (uint32_t)k_ : 0xFFFFFFFFu; })"] private opaque keyNew (u : UInt8) : BaseIO UInt32
@[extern c inline "({ extern int pthread_key_delete(unsigned); pthread_key_delete(#1); lean_box(0); })"] private opaque keyFree (k : UInt32) : BaseIO Unit
@[extern c inline "({ extern int pthread_setspecific(unsigned, const void*); (uint32_t)(pthread_setspecific(#1, (void*)#2) ? -1 : 0); })"] private opaque keySet (k : UInt32) (v : USize) : BaseIO UInt32
@[extern c inline "({ extern void* pthread_getspecific(unsigned); (size_t)pthread_getspecific(#1); })"] private opaque keyGet (k : UInt32) : BaseIO USize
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
