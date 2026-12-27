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
- `py_recursion_remaining`: `depth` (the limit is the interpreter's: `recLimit`); `c_recursion_remaining`: `cDepth`, and in the block what C code counts itself;
- `tracing`: `untraced`; `what_event`: `event`; `cframe`: `frame`, `pos`;
- `c_tracefunc`, `c_traceobj`: `trace`, and `traced`, `jump`, `left`, `traceErr` while it runs; `c_profilefunc`, `c_profileobj`: `prof`;
- `current_exception`: the error of a function of Lean is its result, that of a function of C is in the block of the state;
- `exc_info`, `exc_state`: `exc`, `outer`;
- `dict`: in the block; what modules of CPython keep in it: `reprs` (`Py_ReprEnter`), `loop`, `errno`, and the attributes of
  `_thread._local` in the object, by thread (`Loc`), since it is used in one interpreter;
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
  cdepth : Nat := 2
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
initialize threadStack : Cell Nat ← mkCell 0

def ident : BaseIO Nat := thisThread

def snapshot : BaseIO TState := do
  return { interp := (← curInterp.get).id, frame := ← curFrame.get, exc := ← curExc.get, outer := ← genOuter.get, depth := ← depth.get, cdepth := ← cDepth.get, pos := ← curPos.get, tbDone := ← tbDone.get, reprs := ← reprStack.get
           trace := ← traceFn.get, prof := ← profFn.get, ctx := ← curCtx.get, importing := ← importing.get
           traced := ← tracedFrame.get, event := ← traceEvent.get, jump := ← jumpTo.get, left := ← midJump.get, traceErr := ← traceErr.get
           untraced := ← untraced.get, seen := ← Mon.begun, sentinel := ← sentinel.get, origins := ← originDepth.get, agens := ← agenHooks.get
           loop := ← runningLoop.get, errno := ← ownErrno.get }
def restore (s : TState) : BaseIO Unit := do
  curFrame.set s.frame; curExc.set s.exc; genOuter.set s.outer; depth.set s.depth; cDepth.set s.cdepth; curPos.set s.pos; tbDone.set s.tbDone; reprStack.set s.reprs
  traceFn.set s.trace; profFn.set s.prof; curCtx.set s.ctx; importing.set s.importing
  tracedFrame.set s.traced; traceEvent.set s.event; jumpTo.set s.jump; midJump.set s.left; traceErr.set s.traceErr
  untraced.set s.untraced; sentinel.set s.sentinel; originDepth.set s.origins; agenHooks.set s.agens
  runningLoop.set s.loop; ownErrno.set s.errno
  if (← Mon.begun) != s.seen then beginFrames (Mon.since s.seen)
  tracing.set false
  startTracing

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

@[extern c inline "({ extern int pause(void); for (;;) pause(); lean_box(0); })"] private opaque stopPrim (u : Unit) : BaseIO Unit
/-- This thread, which has the turn, gives it and does nothing any more. -/
@[noinline] def stopHere : BaseIO Unit := do
  holder.set 0
  discard <| gilOp 2
  stopPrim ()
/-- To do once the turn is taken. The threads that are still there when the program ends stop at this point, as in CPython. -/
def tookTurn (me : Nat) : BaseIO Unit := do
  if ← finalizing.get then if me != (← mainThread.get) then stopHere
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
/-- From here on this thread touches no object of Lean: this comes last. `leaves`: it may end without a word. -/
def giveTurn (leaves := false) : BaseIO Unit := do
  holder.set 0
  discard <| gilOp (if leaves then 11 else 2)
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
/-- Get ready to give the turn; false if nobody else can want it. -/
def putAside : BaseIO Bool := do
  if !(← shared) then return false
  suspend (← curThread.get)
  holder.set 0
  return true
/-- The turn is back. -/
def backAgain : BaseIO Unit := do
  let me ← ident
  tookTurn me
  resume me
/-- For C code that gives the turn itself. This comes last: see `giveTurn`. -/
def gilRelease : BaseIO Unit := do if ← putAside then discard <| gilOp 2
def gilAcquire : BaseIO Unit := do
  let me ← ident
  if (← holder.get) == me then return
  takeTurn me
  resume me

/-- Let another thread run if one asked for it: it does so once it has waited for the share of a thread, as in CPython (`gil_drop_request`). This one may be
here for any other reason, and have the turn since a moment. -/
def yieldTurn : BaseIO Unit := do
  if !(← shared) then return
  if (← gilOp 6) == 0 then return
  let me ← curThread.get
  suspend me
  holder.set 0
  discard <| gilOp 3
  tookTurn me
  resume me

/-- Locks on their way: the address of the state of a lock, the thread that it was handed to, and what makes the lock free.

A thread that takes a lock again as soon as it released it still has the turn, while the one that its release woke needs the turn before it can try: without more,
those that wait would get nothing for as long as the first goes on. So the release of a lock that a thread has wanted for some time hands it over (`gilPrim`, 14).

**A lock that was handed to a thread belongs to that thread from then on**: it is never free in between, its state says that it is taken (an `RLock`: by whom), and that
thread takes it or passes it on; it is never lost, and two threads never have it.
- `lockWait` takes it before all else: a time limit that ends, a signal or an exception for this thread come after, as in CPython once the semaphore is had.
- A thread that is woken when the program ends, and stops there, passes it on (`waitLock`).
- In the child of a fork there is no such thread: the locks on their way are free (`freeHanded`).
- Another thread may release it, or make it new (`_at_fork_reinit`), before its new owner runs: it is taken off this table, and that owner leaves the state as it
  finds it, for it has had the lock and lost it since.
- Programs see it free until then (`onWay`): in CPython the field that `locked()` reads is set by the new owner once it runs. `threading._shutdown` counts on it: it releases
  the lock that a thread in `join()` waits for, and asserts at once that it is free. -/
initialize handed : Cell (Std.HashMap USize (Nat × BaseIO Unit)) ← mkCell {}
/-- The lock is not on its way any more. -/
def notHanded (key : USize) : BaseIO Unit := do if !(← handed.get).isEmpty then handed.modify (·.erase key)
/-- Was this lock released, and handed to a thread that has not run since? -/
def onWay (key : USize) : BaseIO Bool := return (← handed.get).contains key
/-- Take the lock that was handed to this thread; false: it was released since. -/
def takeHanded (key : USize) (me : Nat) : BaseIO Bool := do
  let some (to, _) := (← handed.get)[key]? | return false
  if to != me then return false
  handed.modify (·.erase key)
  return true
/-- One of the threads that wait for this lock may go on. -/
def wakeLock (key : USize) : BaseIO Unit := discard <| gilOp 5 key
/-- Release a lock: `free` makes it free, `give` makes it the lock of a thread. -/
def freeLock (key : USize) (free : BaseIO Unit) (give : Nat → BaseIO Unit) : BaseIO Unit := do
  notHanded key
  if ← finalizing.get then
    free
    wakeLock key
  else
    let to ← gilOp 14 key
    if to == 0 then free
    else
      give to.toNat
      handed.modify (·.insert key (to.toNat, free))
/-- In the child of a fork: the threads that were to take these locks are not there. -/
def freeHanded : BaseIO Unit := do
  let m ← handed.get
  handed.set {}
  for (_, _, free) in m do free

/-- Wait until the lock `key` is released (the address of its state), or `ns` nanoseconds. True: it was handed to this thread. -/
def waitLock (key : USize) (ns : Option Nat) : BaseIO Bool := do
  let me ← ident
  suspend me
  holder.set 0
  discard <| gilOp 13 key
  let mine := (← gilOp 4 (match ns with | none => 0 - 1 | some n => (min n 0x7fffffffffffffff).toUSize)) == 2
  if mine then if ← finalizing.get then if me != (← mainThread.get) then
    -- this thread stops in `tookTurn`
    if let some (to, free) := (← handed.get)[key]? then if to == me then
      handed.modify (·.erase key)
      free
      wakeLock key
  tookTurn me
  resume me
  return mine

/-- Repeat `try_` until it succeeds, or the lock is handed to this thread (`got` then completes its state); `ns` limits the wait. False on time-out. -/
partial def lockWait (key : USize) (try_ : BaseIO Bool) (ns : Option Nat) (got : BaseIO Unit := pure ()) : M Bool := do
  if ← try_ then return true
  if ns == some 0 then return false
  let stop ← ns.mapM fun n => return (← IO.monoNanosNow) + n
  discard <| gilOp 15
  repeat
    let left ← match stop with
      | none => pure none
      | some t => do
        let now ← IO.monoNanosNow
        if now ≥ t then return false
        pure (some (t - now))
    -- the main thread looks at signals now and then
    let slice := if ← inMain.get then some (min (left.getD 50000000) 50000000) else left
    if ← waitLock key (if !(← threaded.get) && slice.isNone then some 50000000 else slice) then
      if ← takeHanded key (← ident) then got
      return true
    if ← inMain.get then
      -- a release that woke this thread, which gives up, is for the next one
      try (← signalHook.get) catch e => wakeLock key; throw e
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
  let block ← match a[0]! with | .unbound => pure true | v => match v.prim with | .bool b => pure b | _ => truthy v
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

/-- `locked()` -/
def isLocked (v : Value) : M Bool := do
  let c ← payload Bool v
  if ← c.get then return !(← onWay c.ref.addr) else return false
def lockRelease (v : Value) : M Unit := do
  let c ← payload Bool v
  if !(← isLocked v) then threadError "release unlocked lock"
  freeLock c.ref.addr (c.set false) fun _ => pure ()
/-- What waits for the end of a thread in an interpreter goes on. -/
def dropSentinel (l : Value) : BaseIO Unit := do
  if l matches .none then return
  if ← (← (payload Bool l).toBaseIO).toOption.elim (pure false) (·.get) then discard <| (lockRelease l).toBaseIO

-- ============================================================
-- Thread-local data
-- ============================================================

/- Each thread that uses the object has a dict of its own there, which the object holds, as in CPython. The object itself (`Dict.fwd`) shows that of the thread
that used it last: `locSwitch` comes before all that reads or writes an attribute, and nothing lets another thread run between the two. -/
structure Loc where
  id : Nat := 0
  args : Array Value := #[]
  kw : Kw := #[]
  dicts : Std.HashMap Nat U := {}
  /-- Thread whose attributes are shown. -/
  cur : Nat := 0
instance : Nonempty Loc := ⟨{}⟩
initialize locIds : Cell Nat ← mkCell 1
/-- Weak references to the objects. -/
initialize locObjs : Cell (Std.HashMap Nat U) ← mkCell {}

/-- Show the attributes of the running thread. The first time that it uses the object, `__init__` runs for it. -/
def locSwitch (v : Value) : M Unit := do
  let c ← payload Loc v
  let me ← ident
  if (← c.get).cur == me then return
  let .obj _ d _ := v | return
  let show_ (u : U) : BaseIO Unit := do
    modDict d ({ · with fwd := some u })
    c.modify ({ · with cur := me })
  if let some u := (← c.get).dicts[me]? then return ← show_ u
  let u ← mkU Dict.empty
  c.modify fun s => { s with dicts := s.dicts.insert me u }
  show_ u
  let some f ← lookupMro (typeOf v) "__init__" | return
  if let some g ← lookupMro objectT "__init__" then if ← f.is g then return
  let s ← c.get
  try discard <| callKw (← getattr (typeOf v) "__init__") (#[v] ++ s.args) s.kw
  catch e =>
    c.modify fun s => { s with dicts := s.dicts.erase me, cur := if s.cur == me then 0 else s.cur }
    throw e
  -- other threads may have used the object meanwhile
  if (← c.get).cur != me then show_ u

/-- Forget an object. -/
def locDrop (id : Nat) : BaseIO Unit := locObjs.modify (·.erase id)

/-- Drop the attributes of the threads that have ended. -/
def locForget (ended : Nat → Bool) : BaseIO Unit := do
  let mut gone := #[]
  for (id, w) in (← locObjs.get) do
    let some v ← weakGet (← (w.ref WeakData).get) | do gone := gone.push id; continue
    let .ok st ← (payload Loc v).toBaseIO | continue
    if ended (← st.get).cur then
      if let .obj _ d _ := v then modDict d ({ · with fwd := none })
      st.modify ({ · with cur := 0 })
    st.modify fun s => { s with dicts := s.dicts.filter fun k _ => !ended k }
  for id in gone do locDrop id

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
  restore { ctx := ← mkInst0 contextT ({} : Ctx) }
  let r ← (do discard <| callKw f a kw : M Unit).toBaseIO
  match r with
  | .ok _ => pure ()
  | .error e => if !(← isExc e "SystemExit") then (← unraisableHook.get) e "Exception ignored in thread started by" f

/-- Drop what a thread leaves, which has its turn for the last time. -/
def leftBy (me : Nat) : BaseIO Unit := do
  curFrame.set none; curExc.set .none
  locForget (· == me)
  runPending
  dropSentinel (← sentinel.modifyGet fun l => (l, .none))
  restore {}
  if ← extLoaded.get then (← threadEnd.get)

/-- C code calls Python, and this thread has just taken the turn (`Ffi.enterTurn`). 1: it had given it before the call of C that this comes from; 2: a thread that C
started, not known here: as in CPython each of its calls begins with nothing, neither frames nor an exception that is handled, and leaves nothing.
(With the C API: `PyGILState_Ensure`, `Capi/State.lean`.) -/
def comeIn : BaseIO UInt8 := do
  let me ← ident
  tookTurn me
  if (← states.get).contains me then
    resume me
    return 1
  threaded.set true
  restore { ctx := ← mkInst0 contextT ({} : Ctx) }
  return 2
/-- Before it gives the turn again. -/
def goOut (how : UInt8) : BaseIO Unit := do
  let me ← ident
  if how == 1 then suspend me else leftBy me
  holder.set 0

/-- All that a thread of Python does: it has the turn when this begins, and gives it after the end. -/
def threadBody (no : Nat) : BaseIO Unit := do
  let me ← ident
  tookTurn me
  threadWork no
  finish me
where
  @[noinline] finish (me : Nat) : BaseIO Unit := do
    leftBy me
    threadCount.modify (· - 1)
    holder.set 0

-- `arg`: address of the action. The thread that makes this one goes on once it has said its number; the action belongs to this one from then on.
-- It has the turn from its first object to its last: the allocator too has locks, which must be free when the process is copied (`fork`)
@[extern c inline "({ extern size_t lp_turn(uint8_t, size_t); extern unsigned long pthread_self(void); \
  lean_object* f_ = *(lean_object**)#1; lp_turn(9, pthread_self()); lp_turn(1, 0); \
  lean_dec(lean_apply_1(f_, lean_box(0))); lp_turn(11, 0); (size_t)0; })"]
private opaque threadMainPrim (arg : USize) : BaseIO USize
@[export lp_thread_main] private def threadMain (arg : USize) : BaseIO USize := threadMainPrim arg
@[extern c inline "({ extern int pthread_create(unsigned long*, void*, void*(*)(void*), void*); extern int pthread_detach(unsigned long); extern int pthread_attr_init(void*); extern int pthread_attr_setstacksize(void*, size_t); \
  extern int pthread_attr_destroy(void*); extern size_t lp_thread_main(size_t); extern size_t lp_turn(uint8_t, size_t); size_t at_[8]; unsigned long t_ = 0; lean_object* arg_ = #2; pthread_attr_init(at_); pthread_attr_setstacksize(at_, #1); \
  int r_ = pthread_create(&t_, at_, (void*(*)(void*))lp_thread_main, &arg_); pthread_attr_destroy(at_); size_t n_ = 0; if (r_ == 0) { pthread_detach(t_); n_ = lp_turn(8, 0); } else lean_dec(arg_); n_; })"]
private opaque spawnPrim (stack : USize) (act : BaseIO Unit) : BaseIO USize
/-- Run `act` in a new thread, with this many bytes of stack, once it has the turn; its identifier, 0 if the system refuses it. (Lean stops the program then.) -/
@[noinline] def newThread (stack : USize) (act : BaseIO Unit) : BaseIO USize := spawnPrim stack act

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
  -- addresses are counted too (`docs/runtime.md`): 8 MB, as in C, hold 1,800 levels of the recursions that take most, 14,000 calls of a function
  let limit ← recLimit.get
  let sz := if sz != 0 then max 0x1000000 sz else if limit ≤ 1500 then 0x800000 else if limit ≤ 3000 then 0x1000000 else 0x4000000
  let id := (← newThread ((sz + 4095) / 4096 * 4096).toUSize (threadBody no)).toNat
  if id == 0 then
    starting.modify (·.erase no)
    threadCount.modify (· - 1)
    raise "RuntimeError" "can't start new thread"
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
  releaseHook.set (putAside, backAgain)
  enterHook.set comeIn
  leaveHook.set goOut
  attendHook.modify fun old => do old; yieldTurn
  afterForkChild.modify fun old => do
    old
    let id ← ident
    gilSetup
    freeHanded
    curThread.set id
    ioThread.set id
    mainThread.set id
    discard <| Ffi.sigState 5 0
    inMain.set true
    threadCount.set 0
    threaded.set false
    states.set {}
    starting.set {}
    locForget (· != id)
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
  framesHere.set do
    let here := (← curInterp.get).id
    let mut out := (← curFrame.get).toArray
    for (_, s) in ← states.get do if s.interp == here then if let some f := s.frame then out := out.push f
    return out
  -- plain locks
  let t := lockT
  regNoNew [t]
  let acq (v : Value) (a : Array Value) : M Value := do
    let ns ← acquireArgs a
    let c ← payload Bool v
    return .bool (← lockWait c.ref.addr (c.modifyGet fun b => (!b, true)) ns)
  for n in ["acquire", "acquire_lock"] do regS t n "blocking=, timeout=" acq
  for n in ["release", "release_lock"] do regS t n "" fun v _ => do lockRelease v; return .none
  for n in ["locked", "locked_lock"] do regS t n "" fun v _ => return .bool (← isLocked v)
  regS t "__enter__" "" fun v _ => acq v #[.unbound, .unbound]
  reg t "__exit__" fun a _ => do lockRelease a[0]!; return .none
  regS t "_at_fork_reinit" "" fun v _ => do
    let c ← payload Bool v
    notHanded c.ref.addr
    c.set false
    return .none
  regS t "__repr__" "" fun v _ => do return mkText s!"<{if ← isLocked v then "locked" else "unlocked"} _thread.lock object at {← addrText v}>"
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
    return .bool (← lockWait c.ref.addr (c.modifyGet fun s => if s.count == 0 then (true, { owner := me, count := 1 }) else (false, s)) ns)
  let rel (v : Value) : M Unit := do
    let c ← payload RL v
    let s ← c.get
    if s.count == 0 || s.owner != (← ident) then threadError "cannot release un-acquired lock"
    if s.count == 1 then freeLock c.ref.addr (c.set {}) fun to => c.set { owner := to, count := 1 }
    else c.set { s with count := s.count - 1 }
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
    let to : RL := { owner := o.toNat, count := n.toNat }
    discard <| lockWait c.ref.addr (c.modifyGet fun s => if s.count == 0 then (true, to) else (false, s)) none (got := c.set to)
    return .none
  regS t "_release_save" "" fun v _ => do
    let c ← payload RL v
    let s ← c.get
    if s.count == 0 then threadError "cannot release un-acquired lock"
    freeLock c.ref.addr (c.set {}) fun to => c.set { owner := to, count := 1 }
    return .tuple #[.int s.count, .int s.owner]
  regS t "_at_fork_reinit" "" fun v _ => do
    let c ← payload RL v
    notHanded c.ref.addr
    c.set {}
    return .none
  regS t "__repr__" "" fun v _ => do
    let r ← payload RL v
    let s ← if ← onWay r.ref.addr then pure {} else r.get
    let c := typeOf v
    return mkText s!"<{if s.count > 0 then "locked" else "unlocked"} {← strV (← getattr c "__module__")}.{← clsName c} object owner={s.owner} count={s.count} at {← addrText v}>"
  -- thread-local data
  let t := localT
  regStatic t "__new__" fun a kw => do
    let args := a.extract 1 a.size
    if !(args.isEmpty && kw.isEmpty) then
      if let some i ← lookupMro a[0]! "__init__" then
        if let some o ← lookupMro objectT "__init__" then if (← i.is o) then typeError "Initialization arguments are not supported"
    let id ← locIds.modifyGet fun n => (n, n + 1)
    let me ← ident
    let u ← mkU Dict.empty
    let v ← mkInst a[0]! ({ id, args, kw, dicts := {(me, u)}, cur := me } : Loc)
    if let .obj _ d _ := v then modDict d ({ · with fwd := some u })
    let w ← ownWeak v
    locObjs.modify (·.insert id w)
    return v
  regEnd t fun v => do
    locDrop (← (← payload Loc v).get).id
    return .none
  let base (n : String) : M Value := do return (← lookupMro objectT n).getD .none
  reg t "__getattribute__" fun a kw => do locSwitch a[0]!; callKw (← base "__getattribute__") a kw
  regGet t "__dict__" fun v => do
    locSwitch v
    let some d ← dictOf? v | return .none
    return .dict d
  let isDict (n : Value) : M Bool := do match n with | .str s | .wide s => return s == "__dict__" | n => eqv n (.str "__dict__")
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
          | .dict d => (← rdDict d).items.mapM fun (k, x) => return (← argName k, x)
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
        if n < 1 || n > maxSig then valueError "signal number out of range"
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
