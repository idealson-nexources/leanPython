/- `_thread`: system threads that take turns running Python code. -/
import LeanPython.VM.Lib.Sys
import LeanPython.VM.Lib.Time
set_option autoImplicit false

namespace LeanPython.VM
open Ffi

-- ============================================================
-- Turns
-- ============================================================

/-- Lock to release when the thread ends (`_set_sentinel`). -/
initialize sentinel : Cell Value ← mkCell .none
/-- The event loop that runs (`_asyncio`). -/
initialize runningLoop : Cell Value ← mkCell .none
/-- `ctypes.get_errno()` -/
initialize ownErrno : Cell UInt32 ← mkCell 0

/-- What belongs to a thread in one interpreter: it is in global cells while the thread runs there, and here while it does not (in `states`
for a thread that waits, in `Capi.stash` for one that runs in another interpreter). `tests/cells.py` reads the names of these cells in
`snapshot` and `restore`.

Where the fields of CPython's `PyThreadState` are:
- `py_recursion_remaining`: `depth` (the limit is the interpreter's: `recLimit`); `c_recursion_remaining`: `Capi.callDepth`, for each stack of C;
- `tracing`: `untraced`; `what_event`: `event`; `cframe`: `frame`, `pos`;
- `c_tracefunc`, `c_traceobj`: `trace`, and `traced`, `jump`, `left`, `traceErr` while it runs; `c_profilefunc`, `c_profileobj`: `prof`;
- `current_exception`: the error of a function of Lean is its result, that of a function of C is in the block of the state;
- `exc_info`, `exc_state`: `exc`, `outer`;
- `dict`: in the block; what modules of CPython keep in it: `reprs` (`Py_ReprEnter`), `loop`, `errno`, and the attributes of
  `_thread._local` in `locSaved`, by thread, since an object is used in one interpreter;
- `async_exc`: `Capi.asyncExcs`, by interpreter and thread; `trash`: `Capi.trash`, by stack of C;
- `on_delete`, `on_delete_data`: `sentinel`;
- `coroutine_origin_tracking_depth`: `origins`; `async_gen_firstiter`, `async_gen_finalizer`: `agens`; `context`: `ctx`;
- `prev`, `next`, `interp`, `_status`, `gilstate_counter`, `thread_id`, `native_thread_id`, `id`: in the block (`Capi/State.lean`);
- `datastack_chunk`, `datastack_top`: number of the stack of C (`Capi.stackOf`). -/
structure TState where
  /-- Number of the interpreter. -/
  interp : Nat := 0
  frame : Option Frame := none
  exc : Value := .none
  outer : Value := .none
  depth : Nat := 0
  pos : Nat := 0
  tbDone : Bool := false
  reprs : Array USize := #[]
  trace : Value := .none
  prof : Value := .none
  ctx : Value := .none
  importing : List String := []
  /-- Frame whose events a trace function is handling, the event, and where it wants to go on. -/
  traced : Option Frame := none
  event : String := ""
  jump : Option Nat := none
  left : Option (Value × Nat) := none
  traceErr : Option Value := none
  untraced : Nat := 0
  /-- How many code objects had begun to be watched when the thread stopped. -/
  seen : Nat := 0
  sentinel : Value := .none
  origins : Nat := 0
  agens : Value × Value := (.none, .none)
  loop : Value := .none
  errno : UInt32 := 0
instance : Nonempty TState := ⟨{}⟩

initialize states : Cell (Std.HashMap Nat TState) ← mkCell {}
/-- Running thread, and the main one. -/
initialize curThread : Cell Nat ← mkCell 0
initialize mainThread : Cell Nat ← mkCell 0
/-- Threads started and not finished, the main one apart. -/
initialize threadCount : Cell Nat ← mkCell 0
/-- `Py_FatalError`: reports and ends the process; set by `faulthandler`. -/
initialize fatalReport : Cell (String → BaseIO Unit) ← mkCell fun s => do
  discard <| (IO.eprint s!"Fatal Python error: {s}\n").toBaseIO
  discard <| Ffi.c? "abort" #[]
initialize otherThreads.set do return (← threadCount.get) > 0
initialize threadStack : Cell Nat ← mkCell 0

def ident : BaseIO Nat := thisThread

def snapshot : BaseIO TState := do
  return { interp := (← curInterp.get).id, frame := ← curFrame.get, exc := ← curExc.get, outer := ← genOuter.get, depth := ← depth.get, pos := ← curPos.get, tbDone := ← tbDone.get, reprs := ← reprStack.get
           trace := ← traceFn.get, prof := ← profFn.get, ctx := ← curCtx.get, importing := ← importing.get
           traced := ← tracedFrame.get, event := ← traceEvent.get, jump := ← jumpTo.get, left := ← midJump.get, traceErr := ← traceErr.get
           untraced := ← untraced.get, seen := ← Mon.begun, sentinel := ← sentinel.get, origins := ← originDepth.get, agens := ← agenHooks.get
           loop := ← runningLoop.get, errno := ← ownErrno.get }
def restore (s : TState) : BaseIO Unit := do
  curFrame.set s.frame; curExc.set s.exc; genOuter.set s.outer; depth.set s.depth; curPos.set s.pos; tbDone.set s.tbDone; reprStack.set s.reprs
  traceFn.set s.trace; profFn.set s.prof; curCtx.set s.ctx; importing.set s.importing
  tracedFrame.set s.traced; traceEvent.set s.event; jumpTo.set s.jump; midJump.set s.left; traceErr.set s.traceErr
  untraced.set s.untraced; sentinel.set s.sentinel; originDepth.set s.origins; agenHooks.set s.agens
  runningLoop.set s.loop; ownErrno.set s.errno
  if (← Mon.begun) != s.seen then beginFrames (Mon.since s.seen)
  tracing.set false
  startTracing

/-- Counters and conditions of the turns, in memory of C: threads look at them before they have the turn, when no value of Lean
may be touched. Operations: 0 make, 1 take the turn, 2 give it, 3 give it to a thread that waits, then take it back, 4 give it, wait for
the release of a lock or `ns` nanoseconds, take it back, 5 a lock was released, 6 how many wait for the turn, 7 set the share of a
thread to `ns`: one that has waited so long while no other got the turn asks for it, by the attention flag. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define LP_CLOCK(a)\n%:define LP_WAIT(c, m, t, ns) ({ extern int pthread_cond_timedwait_relative_np(void*, void*, const void*); int64_t w_[2] = {(ns) / 1000000000, (ns) % 1000000000}; (void)(t); pthread_cond_timedwait_relative_np(c, m, w_); })\n%:else\n%:define LP_CLOCK(a) ({ extern int pthread_condattr_setclock(void*, int); pthread_condattr_setclock(a, 1); })\n%:define LP_WAIT(c, m, t, ns) pthread_cond_timedwait(c, m, t)\n%:endif\n static struct { size_t m[8], c[3][8]; int held; size_t waiting, switches, locks; int64_t share; } g_; extern uint32_t leanpython_sig_state(uint32_t, size_t); \
  extern int pthread_mutex_init(void*, void*); extern int pthread_mutex_lock(void*); extern int pthread_mutex_unlock(void*); \
  extern int pthread_condattr_init(void*); extern int pthread_cond_init(void*, void*); \
  extern int pthread_cond_wait(void*, void*); extern int pthread_cond_timedwait(void*, void*, void*); extern int pthread_cond_signal(void*); \
  extern int pthread_cond_broadcast(void*); extern int clock_gettime(int, void*); \
  uint8_t op_ = #1; int64_t ns_ = (int64_t)#2; size_t r_ = 0; \
  if (op_ == 0) { size_t a_[8]; pthread_mutex_init(g_.m, 0); pthread_condattr_init(a_); LP_CLOCK(a_); \
    for (int i_ = 0; i_ < 3; i_++) pthread_cond_init(g_.c[i_], a_); g_.held = 1; g_.waiting = 0; g_.locks = 0; if (!g_.share) g_.share = 5000000; } \
  else if (op_ == 7) __atomic_store_n(&g_.share, ns_, __ATOMIC_RELAXED); \
  else if (op_ == 6) r_ = __atomic_load_n(&g_.waiting, __ATOMIC_RELAXED); \
  else if (op_ == 5 && !__atomic_load_n(&g_.locks, __ATOMIC_RELAXED)) ; \
  else { pthread_mutex_lock(g_.m); \
    if (op_ == 5) pthread_cond_broadcast(g_.c[2]); \
    if (op_ == 2 || op_ == 3 || op_ == 4) { g_.held = 0; pthread_cond_signal(g_.c[0]); } \
    if (op_ == 3) { size_t n_ = g_.switches; while (g_.switches == n_ && g_.waiting > 0) pthread_cond_wait(g_.c[1], g_.m); } \
    if (op_ == 4) { g_.locks++; if (ns_ < 0) pthread_cond_wait(g_.c[2], g_.m); \
      else { int64_t t_[2]; clock_gettime(1, t_); t_[1] += ns_ % 1000000000; t_[0] += ns_ / 1000000000 + t_[1] / 1000000000; t_[1] %= 1000000000; \
        LP_WAIT(g_.c[2], g_.m, t_, ns_); } g_.locks--; } \
    if (op_ == 1 || op_ == 3 || op_ == 4) { g_.waiting++; while (g_.held) { size_t n_ = g_.switches; int64_t t_[2], s_ = __atomic_load_n(&g_.share, __ATOMIC_RELAXED); clock_gettime(1, t_); \
        t_[1] += s_ % 1000000000; t_[0] += s_ / 1000000000 + t_[1] / 1000000000; t_[1] %= 1000000000; \
        if (LP_WAIT(g_.c[0], g_.m, t_, s_) && g_.held && g_.switches == n_) leanpython_sig_state(12, 0); } g_.waiting--; g_.held = 1; g_.switches++; \
      pthread_cond_broadcast(g_.c[1]); } \
    pthread_mutex_unlock(g_.m); } r_; })"]
private opaque gilPrim (op : UInt8) (ns : USize) : BaseIO USize
@[noinline] def gilOp (op : UInt8) (ns : USize := 0) : BaseIO USize := gilPrim op ns

/-- An extension module is loaded: threads that this file does not start may run, and each has a `PyThreadState`. -/
initialize extLoaded : Cell Bool ← mkCell false
/-- Called by a thread that has just taken its turn, and by one that ends, when an extension module is loaded. -/
initialize threadSwitch : Cell (BaseIO Unit) ← mkCell (pure ())
initialize threadEnd : Cell (BaseIO Unit) ← mkCell (pure ())

/-- Interpreter of the threads that a sub-interpreter has just started. -/
initialize bornIn : Cell (Std.HashMap Nat Nat) ← mkCell {}

def gilShare : BaseIO Unit := do discard <| gilOp 7 (min 1e18 ((← switchInterval.get) * 1e9)).toUSize

def gilSetup : BaseIO Unit := do
  discard <| gilOp 0
  holder.set (← ident)

/-- To do once the turn is taken. -/
def tookTurn (me : Nat) : BaseIO Unit := do
  holder.set me
  curThread.set me
  ioThread.set me
  inMain.set (me == (← mainThread.get))
  -- what came for this thread meanwhile
  alert
  if ← extLoaded.get then (← threadSwitch.get)
def takeTurn (me : Nat) : BaseIO Unit := do
  discard <| gilOp 1
  tookTurn me
def giveTurn : BaseIO Unit := do
  holder.set 0
  discard <| gilOp 2
def resume (me : Nat) : BaseIO Unit := do
  if let some s := (← states.get)[me]? then
    states.modify (·.erase me)
    restore s
def suspend (me : Nat) : BaseIO Unit := do
  let s ← snapshot
  states.modify (·.insert me s)

/-- May another thread want the turn? One of Python, or one that C started, which calls an extension module or a function that ctypes made. -/
@[inline] def shared : BaseIO Bool := do
  if ← threaded.get then return true
  if ← extLoaded.get then return true
  return (← lentCalls.get) != 0
def gilRelease : BaseIO Unit := do
  if !(← shared) then return
  suspend (← curThread.get)
  giveTurn
def gilAcquire : BaseIO Unit := do
  let me ← ident
  if (← holder.get) == me then return
  takeTurn me
  resume me

initialize lastSwitch : Cell Nat ← mkCell 0
/-- Let another thread run if one is waiting and this one had its share. -/
def yieldTurn : BaseIO Unit := do
  if !(← shared) then return
  if (← gilOp 6) == 0 then return
  let now ← IO.monoNanosNow
  if now - (← lastSwitch.get) < ((← switchInterval.get) * 1e9).toUInt64.toNat then return
  let me ← curThread.get
  suspend me
  holder.set 0
  discard <| gilOp 3
  tookTurn me
  resume me
  lastSwitch.set (← IO.monoNanosNow)

/-- Wait until some lock is released, or `ns` nanoseconds. -/
def waitLock (ns : Option Nat) : BaseIO Unit := do
  let me ← ident
  suspend me
  holder.set 0
  discard <| gilOp 4 (match ns with | none => 0 - 1 | some n => (min n 0x7fffffffffffffff).toUSize)
  tookTurn me
  resume me
def wakeLocks : BaseIO Unit := discard <| gilOp 5

/-- Repeat `try_` until it succeeds; `ns` limits the wait. False on time-out. -/
partial def lockWait (try_ : BaseIO Bool) (ns : Option Nat) : M Bool := do
  if ← try_ then return true
  if ns == some 0 then return false
  let stop ← ns.mapM fun n => return (← IO.monoNanosNow) + n
  repeat
    let left ← match stop with
      | none => pure none
      | some t => do
        let now ← IO.monoNanosNow
        if now ≥ t then return false
        pure (some (t - now))
    -- the main thread looks at signals now and then
    let slice := if ← inMain.get then some (min (left.getD 50000000) 50000000) else left
    if !(← threaded.get) && (slice.isNone) then waitLock (some 50000000) else waitLock slice
    if ← inMain.get then (← signalHook.get)
    if ← try_ then return true
  return false

-- ============================================================
-- Locks
-- ============================================================

initialize lockT : Value ← mkCls "_thread" "lock" (weak := true) (final := true)
initialize rlockT : Value ← mkCls "_thread" "RLock" (weak := true)
initialize hookArgsT : Value ← mkStructSeq "_thread" "_ExceptHookArgs" ["exc_type", "exc_value", "exc_traceback", "thread"] 4
initialize localT : Value ← do
  let t ← mkCls "_thread" "_local" (dict := true) (weak := true)
  if let .cls r := t then modCls r ({ · with hasDel := true, hasGetattribute := true, hasSetattr := true })
  return t

def threadError {α : Type} (m : String) : M α := raise "RuntimeError" m
def timeoutMax : Nat := 9223372036

/-- Time limit from the arguments of `acquire`. -/
def acquireArgs (a : Array Value) : M (Option Nat) := do
  let block ← match a[0]! with | .unbound => pure true | v => match v.prim with | .bool b => pure b | _ => do pure ((← cInt v) != 0)
  let t := a[1]!
  let neg ← match t with
    | .unbound => pure true
    | v => match v.prim with | .float f => pure (f == -1.0) | _ => do pure ((← index? v) == some (-1))
  if !block then
    if !neg then valueError "can't specify a timeout for a non-blocking call"
    return some 0
  if neg then return none
  let ns ← nsOf t true
  if ns < 0 then valueError "timeout value must be positive"
  if ns > timeoutMax * 1000000000 then raise "OverflowError" "timeout value is too large"
  return some ns.toNat

structure RL where
  owner : Nat := 0
  count : Nat := 0
instance : Nonempty RL := ⟨{}⟩

def lockRelease (v : Value) : M Unit := do
  let c ← payload Bool v
  if !(← c.get) then threadError "release unlocked lock"
  c.set false
  wakeLocks
/-- What waits for the end of a thread in an interpreter goes on. -/
def dropSentinel (l : Value) : BaseIO Unit := do
  if l matches .none then return
  if ← (← (payload Bool l).toBaseIO).toOption.elim (pure false) (·.get) then discard <| (lockRelease l).toBaseIO

-- ============================================================
-- Thread-local data
-- ============================================================

structure Loc where
  id : Nat := 0
  args : Array Value := #[]
  kw : Kw := #[]
  /-- Thread whose attributes are in place. -/
  cur : Nat := 0
instance : Nonempty Loc := ⟨{}⟩
initialize locIds : Cell Nat ← mkCell 1
/-- Attributes put aside, by thread then by object. -/
initialize locSaved : Cell (Std.HashMap Nat (Std.HashMap Nat Dict)) ← mkCell {}
/-- Weak references to the objects. -/
initialize locObjs : Cell (Std.HashMap Nat U) ← mkCell {}

/-- Put the attributes of the running thread in place. -/
def locSwitch (v : Value) : M Unit := do
  let c ← payload Loc v
  let s ← c.get
  let me ← ident
  if s.cur == me then return
  let some d ← dictOf? v | return
  let old ← (d.ref Dict).get
  if s.cur != 0 then locSaved.modify fun m => m.insert s.cur ((m[s.cur]?.getD {}).insert s.id { old with guard := none })
  let mine := ((← locSaved.get)[me]?.getD {})[s.id]?
  locSaved.modify fun m => m.insert me ((m[me]?.getD {}).erase s.id)
  -- the owner of the object stays where it is
  (d.ref Dict).set { (mine.getD Dict.empty) with guard := old.guard }
  c.modify ({ · with cur := me })
  if mine.isNone && s.cur != 0 then
    if let some f ← tryAttr (typeOf v) "__init__" then discard <| callKw f (#[v] ++ s.args) s.kw

/-- Forget an object. -/
def locDrop (id : Nat) : BaseIO Unit := do
  locObjs.modify (·.erase id)
  locSaved.modify fun m => m.fold (fun (m : Std.HashMap Nat (Std.HashMap Nat Dict)) k x => m.insert k (x.erase id)) {}

/-- Drop the attributes that a finished thread left in objects. -/
def locForget (me : Nat) : BaseIO Unit := do
  let mine := (← locSaved.get)[me]?
  locSaved.modify (·.erase me)
  let mut gone := #[]
  for (id, w) in (← locObjs.get) do
    let some v ← weakGet (← (w.ref WeakData).get) | do gone := gone.push id; continue
    let .ok st ← (payload Loc v).toBaseIO | continue
    if (← st.get).cur == me then
      if let some d ← dictOf? v then
        let old ← (d.ref Dict).get
        (d.ref Dict).set { Dict.empty with guard := old.guard }
      st.modify ({ · with cur := 1 })
  for id in gone do locDrop id
  let _ := mine

-- ============================================================
-- Threads
-- ============================================================

/-- Function, arguments of the threads being started. -/
initialize starting : Cell (Std.HashMap Nat (Value × Array Value × Kw)) ← mkCell {}
initialize startNo : Cell Nat ← mkCell 0

/-- Run the function of a thread. Its values are released on return, while the thread still has its turn. -/
@[noinline] def threadWork (no : Nat) : BaseIO Unit := do
  let some (f, a, kw) := (← starting.get)[no]? | return
  starting.modify (·.erase no)
  restore { ctx := ← mkInst contextT ({} : Ctx) }
  let r ← (do discard <| callKw f a kw : M Unit).toBaseIO
  match r with
  | .ok _ => pure ()
  | .error e => if !(← isExc e "SystemExit") then (← unraisableHook.get) e "Exception ignored in thread started by" f

/-- System numbers of the threads that have ended for Python, and may still be on their way out. -/
initialize leaving : Cell (Array Int) ← mkCell #[]
def gone (tid : Int) : BaseIO Bool := do
  return int32 ((← c? "tgkill" #[.i ((← c? "getpid" #[]).getD 0), .i tid, .i 0]).getD (-1)) == -1
/-- Lean's allocator (mimalloc) and its list of tasks have locks that nobody makes anew in a new process. A thread takes them when it begins
and when it ends, without its turn: none may be there when the process is copied. (Elsewhere the allocator takes one to get another
region from the system only.) At most a tenth of a second, for a thread that ends in C code which waits for a turn. -/
def settleThreads : BaseIO Unit := do
  let ts ← leaving.get
  if !(← threaded.get) && ts.isEmpty then return
  let stop := (← IO.monoNanosNow) + 100000000
  for t in ts do
    while !(← gone t) && (← IO.monoNanosNow) < stop do discard <| c? "usleep" #[.i 20]
  leaving.set #[]
  -- one that begins has told its number, with the lock that this takes in its turn
  let p ← IO.Promise.new (α := Nat)
  p.resolve 0

/-- Drop what a thread leaves, which has its turn for the last time. -/
def leftBy (me : Nat) : BaseIO Unit := do
  curFrame.set none; curExc.set .none
  locForget me
  runPending
  dropSentinel (← sentinel.modifyGet fun l => (l, .none))
  restore {}
  if ← extLoaded.get then (← threadEnd.get)

/-- Makes ready what Lean's runtime keeps for each thread, in one that it did not start. -/
@[extern c inline "({ extern void lean_initialize_thread(void); lean_initialize_thread(); lean_box(0); })"] opaque leanThread : BaseIO Unit
/-- Take the turn for C code that calls Python; the result gives it back. A thread that C started is not known here: as in CPython each of its calls
begins with nothing, neither frames nor an exception that is handled, and leaves nothing. (With the C API: `PyGILState_Ensure`, `Capi/State.lean`.) -/
def comeIn : BaseIO (BaseIO Unit) := do
  let me ← ident
  takeTurn me
  if (← states.get).contains me then
    resume me
    return gilRelease
  leanThread
  threaded.set true
  restore { ctx := ← mkInst contextT ({} : Ctx) }
  return do
    leftBy me
    giveTurn

def threadBody (no : Nat) : BaseIO Unit := do
  let me ← ident
  takeTurn me
  threadWork no
  finish me
where
  @[noinline] finish (me : Nat) : BaseIO Unit := do
    leftBy me
    threadCount.modify (· - 1)
    let l ← leaving.get
    leaving.set ((← if l.size < 64 then pure l else l.filterM fun t => return !(← gone t)).push (← gettid))
    giveTurn

@[extern c inline "({ extern void lean_initialize_thread(void); extern void lean_finalize_thread(void); lean_initialize_thread(); \
  lean_dec(lean_apply_1((lean_object*)#1, lean_box(0))); lean_finalize_thread(); (size_t)0; })"]
private opaque threadMainPrim (act : USize) : BaseIO USize
@[export lp_thread_main] private def threadMain (act : USize) : BaseIO USize := do
  let r ← threadMainPrim act
  discard <| keepAside 4
  return r
@[extern c inline "({ extern int pthread_create(unsigned long*, void*, void*(*)(void*), void*); extern int pthread_detach(unsigned long); extern int pthread_attr_init(void*); extern int pthread_attr_setstacksize(void*, size_t); \
  extern int pthread_attr_destroy(void*); extern size_t lp_thread_main(size_t); size_t at_[8]; unsigned long t_ = 0; lean_object* f_ = #2; lean_mark_mt(f_); pthread_attr_init(at_); pthread_attr_setstacksize(at_, #1); \
  int r_ = pthread_create(&t_, at_, (void*(*)(void*))lp_thread_main, (void*)f_); pthread_attr_destroy(at_); if (r_ == 0) pthread_detach(t_); else lean_dec(f_); (uint8_t)(r_ == 0); })"]
private opaque spawnPrim (stack : USize) (act : BaseIO Unit) : BaseIO Bool
/-- Run `act` in a new thread, with this many bytes of stack; false if the system refuses it. (Lean stops the program then.) -/
@[noinline] def newThread (stack : USize) (act : BaseIO Unit) : BaseIO Bool := spawnPrim stack act

def startThread (f : Value) (a : Array Value) (kw : Kw) : M Nat := do
  if ← finalizing.get then threadError "can't create new thread at interpreter shutdown"
  let interp ← curInterp.get
  if interp.flags &&& 0x400 == 0 then raise "RuntimeError" "thread is not supported for isolated subinterpreters"
  if !(← threaded.get) then
    threaded.set true
  let no ← startNo.modifyGet fun n => (n, n + 1)
  starting.modify (·.insert no (f, a, kw))
  threadCount.modify (· + 1)
  let sz ← threadStack.get
  -- the new thread's identifier is known once it has had a turn or is waiting for one
  let started ← IO.Promise.new (α := Nat)
  -- addresses are counted too (`docs/runtime.md`): 8 MB, as in C, hold 1,800 levels of the recursions that take most, 14,000 calls of a function
  let limit ← recLimit.get
  let sz := if sz != 0 then max 0x1000000 sz else if limit ≤ 1500 then 0x800000 else if limit ≤ 3000 then 0x1000000 else 0x4000000
  if !(← newThread ((sz + 4095) / 4096 * 4096).toUSize (do started.resolve (← ident); threadBody no)) then
    starting.modify (·.erase no)
    threadCount.modify (· - 1)
    raise "RuntimeError" "can't start new thread"
  let id := (← IO.wait started.result?).getD 0
  -- it reads this at its first turn, which this thread still has
  if interp.id != 0 then bornIn.modify (·.insert id interp.id)
  return id

def threadHook (args : Value) : M Value := do
  if !isCls (typeOf args) hookArgsT then typeError "_thread.excepthook argument type must be ExceptHookArgs"
  let .tuple #[tp, v, tb, th] := args.prim | typeError "_thread.excepthook argument type must be ExceptHookArgs"
  if isCls tp (excT "SystemExit") then return .none
  let file ← match ← stdNow "stderr" with
    | .none => if th matches .none then return .none else getattr th "_stderr"
    | f => pure f
  if file matches .none then return .none
  writeTo file "Exception in thread "
  let name ← if th matches .none then pure none else tryAttr th "name"
  match name with
  | some n => writeTo file (← strV n)
  | none => writeTo file (toString (← ident))
  writeTo file ":\n"
  if v matches .none then writeTo file ((← qualExc tp) ++ "\n") else
    if !(tb matches .none) then if let .exc x := v.prim then if (← rdExc x).tb matches .none then modExc x ({ · with tb := tb })
    showExc v file
  try discard <| callMeth file "flush" #[] catch _ => pure ()
  return .none

def initThread : BaseIO Unit := do
  let id ← ident
  curThread.set id
  ioThread.set id
  mainThread.set id
  discard <| Ffi.sigState 5 0
  gilSetup
  switchHook.set gilShare
  releaseHook.set (gilRelease, gilAcquire)
  enterHook.set comeIn
  attendHook.modify fun old => do old; yieldTurn
  beforeFork.set settleThreads
  afterForkChild.modify fun old => do
    old
    let id ← ident
    gilSetup
    curThread.set id
    ioThread.set id
    mainThread.set id
    discard <| Ffi.sigState 5 0
    inMain.set true
    threadCount.set 0
    threaded.set false
    states.set {}
    starting.set {}
    leaving.set #[]
    -- the loop that ran is the parent's
    runningLoop.set .none
  allThreadsHook.set fun trace f => do
    let here := (← curInterp.get).id
    states.modify fun m => m.map fun _ s => if s.interp != here then s else if trace then { s with trace := f } else { s with prof := f }
  let others ← otherFrames.get
  otherFrames.set do
    let mut out ← others
    for (_, s) in ← states.get do if let some f := s.frame then out := out.push (f, s.pos)
    return out
  framesHook.set do
    let some f ← curFrame.get | return #[]
    let mut out := #[(← ident, f, ← curExc.get)]
    for (i, s) in ← states.get do if let some f := s.frame then out := out.push (i, f, s.exc)
    return out
  -- plain locks
  let t := lockT
  regStatic t "__new__" fun _ _ => typeError "cannot create '_thread.lock' instances"
  let acq (v : Value) (a : Array Value) : M Value := do
    let ns ← acquireArgs a
    let c ← payload Bool v
    return .bool (← lockWait (c.modifyGet fun b => (!b, true)) ns)
  for n in ["acquire", "acquire_lock"] do regS t n "blocking=, timeout=" acq
  for n in ["release", "release_lock"] do regS t n "" fun v _ => do lockRelease v; return .none
  for n in ["locked", "locked_lock"] do regS t n "" fun v _ => do return .bool (← (← payload Bool v).get)
  regS t "__enter__" "" fun v _ => acq v #[.unbound, .unbound]
  reg t "__exit__" fun a _ => do lockRelease a[0]!; return .none
  regS t "_at_fork_reinit" "" fun v _ => do (← payload Bool v).set false; return .none
  regS t "__repr__" "" fun v _ => do return .str s!"<{if ← (← payload Bool v).get then "locked" else "unlocked"} _thread.lock object at {addrText v}>"
  -- recursive ones
  let t := rlockT
  regStatic t "__new__" fun a _ => mkInst a[0]! ({} : RL)
  let acq (v : Value) (a : Array Value) : M Value := do
    let c ← payload RL v
    let me ← ident
    let plain := a[0]! matches .unbound && a[1]! matches .unbound
    let ns ← if plain then pure none else acquireArgs a
    let s ← c.get
    if s.count > 0 && s.owner == me then
      c.set { s with count := s.count + 1 }
      return .bool true
    if s.count == 0 then
      c.set { owner := me, count := 1 }
      return .bool true
    return .bool (← lockWait (c.modifyGet fun s => if s.count == 0 then (true, { owner := me, count := 1 }) else (false, s)) ns)
  let rel (v : Value) : M Unit := do
    let c ← payload RL v
    let s ← c.get
    if s.count == 0 || s.owner != (← ident) then threadError "cannot release un-acquired lock"
    c.set (if s.count == 1 then {} else { s with count := s.count - 1 })
    if s.count == 1 then wakeLocks
  regS t "acquire" "blocking=, timeout=" acq
  regS t "__enter__" "" fun v _ => acq v #[.unbound, .unbound]
  regS t "release" "" fun v _ => do rel v; return .none
  reg t "__exit__" fun a _ => do rel a[0]!; return .none
  regS t "_is_owned" "" fun v _ => do let s ← (← payload RL v).get; return .bool (s.count > 0 && s.owner == (← ident))
  regS t "_recursion_count" "" fun v _ => do let s ← (← payload RL v).get; return .int (if s.owner == (← ident) then s.count else 0)
  regS t "_acquire_restore" "state, /" fun v a => do
    let .tuple #[n, o] := a[0]!.prim | typeError "_acquire_restore() argument 1 must be 2-item tuple"
    let c ← payload RL v
    let (n, o) := (← index n, ← index o)
    discard <| lockWait (c.modifyGet fun s => if s.count == 0 then (true, { owner := o.toNat, count := n.toNat }) else (false, s)) none
    return .none
  regS t "_release_save" "" fun v _ => do
    let c ← payload RL v
    let s ← c.get
    if s.count == 0 then threadError "cannot release un-acquired lock"
    c.set {}
    wakeLocks
    return .tuple #[.int s.count, .int s.owner]
  regS t "_at_fork_reinit" "" fun v _ => do (← payload RL v).set {}; return .none
  regS t "__repr__" "" fun v _ => do
    let s ← (← payload RL v).get
    let c := typeOf v
    return .str s!"<{if s.count > 0 then "locked" else "unlocked"} {← strV (← getattr c "__module__")}.{← clsName c} object owner={s.owner} count={s.count} at {addrText v}>"
  -- thread-local data
  let t := localT
  regStatic t "__new__" fun a kw => do
    let args := a.extract 1 a.size
    if !(args.isEmpty && kw.isEmpty) then
      if let some i ← lookupMro a[0]! "__init__" then
        if let some o ← lookupMro objectT "__init__" then if i.is o then typeError "Initialization arguments are not supported"
    let id ← locIds.modifyGet fun n => (n, n + 1)
    let v ← mkInst a[0]! ({ id, args, kw, cur := ← ident } : Loc)
    let w ← ownWeak v
    locObjs.modify (·.insert id w)
    return v
  regS t "__del__" "" fun v _ => do
    locDrop (← (← payload Loc v).get).id
    return .none
  let base (n : String) : M Value := do return (← lookupMro objectT n).getD .none
  reg t "__getattribute__" fun a kw => do locSwitch a[0]!; callKw (← base "__getattribute__") a kw
  regGet t "__dict__" fun v => do
    locSwitch v
    let some d ← dictOf? v | return .none
    return .dict d
  let isDict (n : Value) : M Bool := do match n with | .str s => return s == "__dict__" | n => eqv n (.str "__dict__")
  reg t "__setattr__" fun a kw => do
    locSwitch a[0]!
    if ← isDict (a[1]?.getD .none) then raise "AttributeError" s!"'{← typeName a[0]!}' object attribute {← reprV a[1]!} is read-only"
    callKw (← base "__setattr__") a kw
  reg t "__delattr__" fun a kw => do
    locSwitch a[0]!
    if ← isDict (a[1]?.getD .none) then raise "AttributeError" s!"'{← typeName a[0]!}' object attribute {← reprV a[1]!} is read-only"
    callKw (← base "__delattr__") a kw
  defMod "_thread" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_thread" n sig g
    let start (a : Array Value) : M Value := do
      if !(← isCallable a[0]!) then typeError "first arg must be callable"
      let .tuple args := a[1]!.prim | typeError "2nd arg must be a tuple"
      let kw ← match a[2]! with
        | .unbound => pure #[]
        | v => match v.prim with
          | .dict d => (← rdDict d).items.mapM fun (k, x) => do match k with | .str k => pure (k, x) | _ => typeError "keywords must be strings"
          | _ => typeError "optional 3rd arg must be a dictionary"
      audit "_thread.start_new_thread" #[a[0]!, a[1]!, if a[2]! matches .unbound then .none else a[2]!]
      -- from now on, a module that another thread is importing must be waited for
      if (← warmMod.get) matches .none then (← warmHook.get)
      return .int (← startThread a[0]! args kw)
    let alloc (_ : Array Value) : M Value := mkInst lockT false
    let exit_ (_ : Array Value) : M Value := do throw (← mkExc (excT "SystemExit") #[])
    return [("error", excT "RuntimeError"), ("LockType", lockT), ("RLock", rlockT), ("_local", localT), ("_ExceptHookArgs", hookArgsT), ("TIMEOUT_MAX", .float timeoutMax.toFloat),
      ← f "start_new_thread" "function, args, kwargs=, /" start, ← f "start_new" "function, args, kwargs=, /" start,
      ← f "daemon_threads_allowed" "" fun _ => return .bool ((← curInterp.get).flags &&& 0x800 != 0),
      ← f "allocate_lock" "" alloc, ← f "allocate" "" alloc, ← f "exit" "" exit_, ← f "exit_thread" "" exit_,
      ← f "interrupt_main" "signum=, /" fun a => do
        let n ← optInt a[0]! 2
        if n < 1 || n > 64 then valueError "signal number out of range"
        let h := (← sigHandlers.get)[n.toNat]!
        if !(h matches .int _ | .none) then discard <| (sigState 4 n.toNat.toUSize)
        if h matches .none then discard <| (sigState 4 n.toNat.toUSize)
        return .none,
      ← f "get_ident" "" fun _ => return .int (← ident),
      ← f "get_native_id" "" fun _ => return .int (← gettid),
      ← f "_count" "" fun _ => return .int (← threadCount.get),
      ← f "stack_size" "size=, /" fun a => do
        let old ← threadStack.get
        match a[0]! with
        | .unbound => pure ()
        | v =>
          let n ← index v
          if n < 0 then valueError "size must be 0 or a positive value"
          if n != 0 && n < 32768 then valueError s!"size not valid: {n} bytes"
          threadStack.set n.toNat
        return .int old,
      ← f "_set_sentinel" "" fun _ => do
        let l ← mkInst lockT false
        sentinel.set l
        return l,
      ← f "_excepthook" "args, /" fun a => threadHook a[0]!,
      ← f "_is_main_interpreter" "" fun _ => return .bool ((← curInterp.get).id == 0)]

initialize initThread

end LeanPython.VM
