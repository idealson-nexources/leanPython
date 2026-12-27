/- `_asyncio`: a port of CPython's `_asynciomodule.c`. -/
import LeanPython.VM.Lib.Thread
import LeanPython.VM.Lib.Sysmods
import LeanPython.VM.Lib.Sys
set_option autoImplicit false

namespace LeanPython.VM.AsyncioMod

inductive State where | pending | cancelled | finished
  deriving BEq, Inhabited

/-- Data of a future, and of the task that a future may be; `.unbound` stands for a null pointer. -/
structure Fut where
  loop : Value := .unbound
  /-- Pairs of a callback and its context. -/
  callbacks : Array (Value × Value) := #[]
  exc : Value := .unbound
  tb : Value := .unbound
  result : Value := .unbound
  sourceTb : Value := .unbound
  cancelMsg : Value := .unbound
  cancelledExc : Value := .unbound
  state : State := .pending
  logTb : Bool := false
  blocking : Bool := false
  -- a task
  waiter : Value := .unbound
  coro : Value := .unbound
  name : Value := .unbound
  ctx : Value := .none
  mustCancel : Bool := false
  logDestroy : Bool := false
  cancels : Nat := 0
  deriving Inhabited

structure Step where
  task : Value
  exc : Value
  deriving Inhabited

initialize futureT : Value ← mkCls "_asyncio" "Future" (dict := true) (weak := true)
initialize taskT : Value ← mkCls "_asyncio" "Task" futureT (dict := true) (weak := true)
initialize iterT : Value ← mkCls "_asyncio" "FutureIter" (final := true)
initialize stepT : Value ← mkCls "_asyncio" "TaskStepMethWrapper" (final := true)

initialize cancelledError : Cell Value ← mkCell .none
initialize invalidState : Cell Value ← mkCell .none
initialize currentTasks : Cell Value ← mkCell .none
initialize scheduledTasks : Cell Value ← mkCell .none
initialize eagerTasks : Cell Value ← mkCell .none
initialize taskCounter : Cell Nat ← mkCell 0
/-- Types whose instances `asyncio.iscoroutine` accepted. -/
initialize coroTypes : Cell (Array Value) ← mkCell #[]
/-- Callback of what a task waits for, bound to the task. -/
initialize wakeup : Cell Value ← mkCell .none

def fut (v : Value) : M (Cell Fut) := payload Fut v
def imported (m n : String) : M Value := do getattr (← importModule m) n
def isFut (v : Value) : Bool := match v with
  | .obj c _ _ => (isCls c futureT) || (isCls c taskT)
  | _ => false
def invalid {α : Type} (m : String) : M α := do throw (← call (← invalidState.get) #[mkText m])
def orNone (v : Value) : Value := if v matches .unbound then .none else v

def alive (r : Cell Fut) : M Fut := do
  let s ← r.get
  if s.loop matches .unbound then raise "RuntimeError" "Future object is not initialized."
  return s

def eventLoop : M Value := do
  let l ← runningLoop.get
  if !(l matches .none) then return l
  callMeth (← call (← imported "asyncio.events" "get_event_loop_policy") #[]) "get_event_loop" #[]

def callSoon (loop f : Value) (args : Array Value) (ctx : Value) : M Unit := do
  discard <| callMeth loop "call_soon" (#[f] ++ args) #[("context", ctx)]

def schedule (v : Value) (r : Cell Fut) : M Unit := do
  let s ← r.modifyGet fun s => (s, { s with callbacks := #[] })
  for (f, ctx) in s.callbacks do callSoon s.loop f #[v] ctx

def init (r : Cell Fut) (loop : Value) : M Unit := do
  let old ← r.get
  r.set { ctx := old.ctx, coro := old.coro, name := old.name, waiter := old.waiter, mustCancel := old.mustCancel, logDestroy := old.logDestroy, cancels := old.cancels }
  let loop ← if loop matches .none | .unbound then eventLoop else pure loop
  r.modify ({ · with loop })
  if (← truthy (← callMeth loop "get_debug" #[])) && !(← Ffi.finalizing.get) then
    let tb ← call (← imported "traceback" "extract_stack") #[]
    r.modify ({ · with sourceTb := tb })

def setResult (v : Value) (r : Cell Fut) (x : Value) : M Unit := do
  if (← alive r).state != .pending then invalid "invalid state"
  r.modify ({ · with result := x, state := .finished })
  schedule v r

def setException (v : Value) (r : Cell Fut) (e : Value) : M Unit := do
  if (← r.get).state != .pending then invalid "invalid state"
  let isExcCls ← if e matches .cls _ then isSubclassRaw e (excT "BaseException") else pure false
  let e ← if isExcCls then do
      let e ← call e #[]
      if (← r.get).state != .pending then invalid "invalid state"
      pure e
    else pure e
  if !(← isInstance e (excT "BaseException")) then typeError "invalid exception object"
  let e ← if ← isExc e "StopIteration" then do
      let n ← mkExc (excT "RuntimeError") #[.lit "StopIteration interacts badly with generators and cannot be raised into a Future"]
      setattr n "__cause__" e
      setattr n "__context__" e
      pure n
    else pure e
  r.modify ({ · with exc := e, state := .finished })
  let tb ← getattr e "__traceback__"
  r.modify ({ · with tb })
  schedule v r
  r.modify ({ · with logTb := true })

def makeCancelled (r : Cell Fut) : M Value := do
  let s ← r.get
  if !(s.cancelledExc matches .unbound) then
    r.modify ({ · with cancelledExc := .unbound })
    return s.cancelledExc
  call (← cancelledError.get) (if s.cancelMsg matches .unbound | .none then #[] else #[s.cancelMsg])

/-- The result, or the exception to raise; an error if there is neither. -/
def getResult (r : Cell Fut) : M (Except Value Value) := do
  let s ← r.get
  match s.state with
  | .cancelled => throw (← makeCancelled r)
  | .pending => invalid "Result is not set."
  | .finished =>
    r.modify ({ · with logTb := false })
    if s.exc matches .unbound then return .ok s.result
    setattr s.exc "__traceback__" (orNone s.tb)
    r.modify ({ · with tb := .unbound })
    return .error s.exc

def result (r : Cell Fut) : M Value := do
  if (← r.get).loop matches .unbound then invalid "Future object is not initialized."
  let x ← try getResult r catch e => setContext e (← curExc.get); throw e
  match x with
  | .ok x => return x
  | .error e => setContext e (← curExc.get); throw e

def addCallback (v : Value) (r : Cell Fut) (f ctx : Value) : M Unit := do
  let s ← r.get
  if s.loop matches .unbound then raise "RuntimeError" "uninitialized Future object"
  if s.state != .pending then callSoon s.loop f #[v] ctx
  else r.modify fun s => { s with callbacks := s.callbacks.push (f, ctx) }

def cancelFut (v : Value) (r : Cell Fut) (msg : Value) : M Bool := do
  r.modify ({ · with logTb := false })
  if (← r.get).state != .pending then return false
  r.modify ({ · with state := .cancelled, cancelMsg := msg })
  schedule v r
  return true

-- ------------------------------------------------------------ tasks

def dictOf (c : Cell Value) : M U := do
  let .dict d := (← c.get).prim | typeError "current_tasks is not a dict"
  return d

def enter (loop task : Value) : M Unit := do
  let d ← dictOf currentTasks
  if let some t := ← dictGet? (← rdDict d) loop then
    raise "RuntimeError" s!"Cannot enter into task {← reprV task} while another task {← reprV t} is being executed."
  dictSetR d loop task
def leave (loop task : Value) : M Unit := do
  let d ← dictOf currentTasks
  let t := (← dictGet? (← rdDict d) loop).getD .none
  if !((← t.is task)) then raise "RuntimeError" s!"Leaving task {← reprV task} does not match the current task {← reprV t}."
  discard <| dictDel d loop
/-- Make `task` the current one, and return the one before. -/
def swap (loop task : Value) : M Value := do
  let d ← dictOf currentTasks
  let old := (← dictGet? (← rdDict d) loop).getD .none
  if task matches .none then
    if (← dictDel d loop).isNone then throw (← mkExc (excT "KeyError") #[loop])
  else dictSetR d loop task
  return old

def isCoroutine (v : Value) : M Bool := do
  if v matches .gen 1 _ then return true
  let t := typeOf v
  if ← t.isIn (← coroTypes.get) then return true
  let r ← truthy (← call (← imported "asyncio.coroutines" "iscoroutine") #[v])
  if r && (← coroTypes.get).size < 100 then coroTypes.modify (·.push t)
  return r

def stepSoon (v : Value) (r : Cell Fut) (exc : Value := .unbound) : M Unit := do
  let s ← r.get
  callSoon s.loop (← mkInst stepT ({ task := v, exc } : Step)) #[] s.ctx

def errorSoon (v : Value) (r : Cell Fut) (msg : String) : M Unit := do stepSoon v r (← mkExc (excT "RuntimeError") #[mkText msg])

def futLoop (f : Value) : M Value := do
  if isFut f then return orNone (← (← fut f).get).loop
  match ← tryAttr f "get_loop" with
  | some g => call g #[]
  | none => getattr f "_loop"

/-- What the coroutine of a task waits for. -/
def handle (v : Value) (r : Cell Fut) (x : Value) : M Unit := do
  if (← x.is v) then return ← errorSoon v r s!"Task cannot await on itself: {← reprV v}"
  if x matches .none then return ← stepSoon v r
  let blocking ← if isFut x then pure (some (← (← fut x).get).blocking) else match ← tryAttr x "_asyncio_future_blocking" with
    | some .none | none => pure none
    | some b => some <$> truthy b
  let some blocking := blocking |
    if x matches .gen 0 _ then
      return ← errorSoon v r s!"yield was used instead of yield from for generator in task {← reprV v} with {← reprV x}"
    return ← errorSoon v r s!"Task got bad yield: {← reprV x}"
  if !(← (← futLoop x).is (← r.get).loop) then return ← errorSoon v r s!"Task {← reprV v} got Future {← reprV x} attached to a different loop"
  if !blocking then return ← errorSoon v r s!"yield was used instead of yield from in task {← reprV v} with {← reprV x}"
  let cb := Value.meth v (← wakeup.get)
  let ctx := (← r.get).ctx
  if isFut x then
    let f ← fut x
    f.modify ({ · with blocking := false })
    addCallback x f cb ctx
  else
    setattr x "_asyncio_future_blocking" (.bool false)
    discard <| callMeth x "add_done_callback" #[cb] #[("context", ctx)]
  r.modify ({ · with waiter := x })
  if (← r.get).mustCancel then
    if ← truthy (← callMeth x "cancel" #[orNone (← r.get).cancelMsg]) then r.modify ({ · with mustCancel := false })

def stepBody (v : Value) (r : Cell Fut) (exc : Value) : M Unit := do
  let s ← r.get
  if s.state != .pending then invalid s!"_step(): already done: {← reprV v} {← reprV (orNone exc)}"
  let exc ← if !s.mustCancel then pure exc else do
    let e ← if !(exc matches .unbound) && (← isInstance exc (← cancelledError.get)) then pure exc else makeCancelled r
    r.modify ({ · with mustCancel := false })
    pure e
  r.modify ({ · with waiter := .unbound })
  if s.coro matches .unbound then raise "RuntimeError" "uninitialized Task object"
  let x : Except Value (Value ⊕ Value) ← (stepSub s.coro (if exc matches .unbound then .ok .none else .error exc)).toBaseIO
  match x with
  | .ok (.inl y) => handle v r y
  | .ok (.inr ret) =>
    if (← r.get).mustCancel then
      -- cancelled right before the coroutine ended
      r.modify ({ · with mustCancel := false })
      discard <| cancelFut v r (← r.get).cancelMsg
    else setResult v r ret
  | .error e =>
    -- raised by a function written in C, with no frame that would have told what is being handled
    if exc matches .unbound then if let .exc d := e.prim then
      let d ← rdExc d
      if d.tb matches .none then if d.context matches .none then setContext e (← curExc.get)
    if ← isInstance e (← cancelledError.get) then
      r.modify ({ · with cancelledExc := e })
      discard <| cancelFut v r .unbound
    else
      setException v r e
      if (← isExc e "KeyboardInterrupt") || (← isExc e "SystemExit") then throw e

def step (v exc : Value) : M Value := do
  let r ← fut v
  let loop := (← r.get).loop
  enter loop v
  try stepBody v r exc catch e =>
    try leave loop v catch _ => pure ()
    throw e
  leave loop v
  return .none

def registerIn (c : Cell Value) (m : String) (task : Value) : M Unit := do discard <| callMeth (← c.get) m #[task]

/-- First step of a task, taken when it is created. -/
def eagerStart (v : Value) (r : Cell Fut) : M Unit := do
  let s ← r.get
  let prev ← swap s.loop v
  registerIn eagerTasks "add" v
  let c ← ctxData s.ctx
  if (← c.get).entered then raise "RuntimeError" s!"cannot enter context: {← reprV s.ctx} is already entered"
  let old ← curCtx.get
  c.modify ({ · with entered := true })
  curCtx.set s.ctx
  let fin : M Unit := do
    curCtx.set old
    c.modify ({ · with entered := false })
    discard <| swap s.loop prev
    registerIn eagerTasks "discard" v
    if (← r.get).state == .pending then registerIn scheduledTasks "add" v else r.modify ({ · with coro := .unbound })
  try stepBody v r .unbound catch e => fin; throw e
  fin

def wake (v f : Value) : M Value := do
  let x ← try
      if isFut f then
        match ← getResult (← fut f) with
        | .ok _ => pure Value.unbound
        | .error e => pure e
      else
        discard <| callMeth f "result" #[]
        pure .unbound
    catch e => pure e
  step v x

def finalize (v : Value) (r : Cell Fut) (isTask : Bool) : M Unit := do
  let tell (items : List (String × Value)) : M Unit := do
    let s ← r.get
    let items := items ++ (if s.sourceTb matches .unbound then [] else [("source_traceback", s.sourceTb)])
    let f ← getattr s.loop "call_exception_handler"
    try discard <| call f #[← mkDict (Dict.ofStrs items)] catch e => (← unraisableHook.get) e "Exception ignored in: " f
  let s ← r.get
  if isTask && s.state == .pending && s.logDestroy then tell [("message", .lit "Task was destroyed but it is pending!"), ("task", v)]
  if s.logTb then
    r.modify ({ · with logTb := false })
    let name := (((← typeName v).splitOn ".").getLast?).getD ""
    tell [("message", mkText s!"{name} exception was never retrieved"), ("exception", s.exc), ("future", v)]

initialize
  regStatic futureT "__new__" fun a _ => do
    if a.isEmpty then typeError "Future.__new__(): not enough arguments"
    if !(← isSubclassRaw a[0]! futureT) then typeError "Future.__new__(X): X is not a subtype of Future"
    mkInst a[0]! ({} : Fut)
  regS futureT "__init__" "*, loop=" fun v a => do init (← fut v) a[0]!; return .none
  reg futureT "__del__" fun a _ => do finalize a[0]! (← fut a[0]!) false; return .none
  regS futureT "__repr__" "" fun v _ => do discard <| alive (← fut v); call (← imported "asyncio.base_futures" "_future_repr") #[v]
  regS futureT "result" "" fun v _ => do result (← fut v)
  regS futureT "exception" "" fun v _ => do
    let r ← fut v
    let s ← r.get
    if s.loop matches .unbound then invalid "Future object is not initialized."
    match s.state with
    | .cancelled => throw (← makeCancelled r)
    | .pending => invalid "Exception is not set."
    | .finished =>
      if s.exc matches .unbound then return .none
      r.modify ({ · with logTb := false })
      return s.exc
  regS futureT "set_result" "result, /" fun v a => do setResult v (← fut v) a[0]!; return .none
  regS futureT "set_exception" "exception, /" fun v a => do
    let r ← fut v
    discard <| alive r
    setException v r a[0]!
    return .none
  regS futureT "add_done_callback" "fn, /, *, context=" fun v a => do
    let ctx ← if a[1]! matches .unbound then callMeth (← curCtx.get) "copy" #[] else pure a[1]!
    addCallback v (← fut v) a[0]! ctx
    return .none
  regS futureT "remove_done_callback" "fn, /" fun v a => do
    let r ← fut v
    let old := (← alive r).callbacks
    let mut kept := #[]
    let mut i := 0
    -- a comparison may change the callbacks
    while i < (← r.get).callbacks.size do
      let x := (← r.get).callbacks[i]!
      if !(← eqv x.1 a[0]!) then kept := kept.push x
      i := i + 1
    if (← r.get).callbacks.isEmpty then return .int old.size
    r.modify ({ · with callbacks := kept })
    return .int (old.size - kept.size : Nat)
  regS futureT "cancel" "msg=None" fun v a => do
    let r ← fut v
    discard <| alive r
    return .bool (← cancelFut v r (orNone a[0]!))
  regS futureT "cancelled" "" fun v _ => return .bool ((← (← fut v).get).state == .cancelled)
  regS futureT "done" "" fun v _ => return .bool ((← (← fut v).get).state != .pending)
  regS futureT "get_loop" "" fun v _ => return (← alive (← fut v)).loop
  regS futureT "_make_cancelled_error" "" fun v _ => do makeCancelled (← fut v)
  regClass futureT "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  let iter (v : Value) (_ : Array Value) : M Value := do discard <| alive (← fut v); mkInst iterT v
  regS futureT "__iter__" "" iter
  regS futureT "__await__" "" iter
  let noDel {α : Type} (x : Value) (f : M α) : M α := if x matches .unbound then attrError "cannot delete attribute" else f
  regGet futureT "_state" fun v => return mkText (match (← alive (← fut v)).state with | .pending => "PENDING" | .cancelled => "CANCELLED" | .finished => "FINISHED")
  regGet futureT "_asyncio_future_blocking" (fun v => return .bool (← (← fut v).get).blocking) (some fun v x => do
    let r ← fut v
    discard <| alive r
    noDel x do let b ← truthy x; r.modify ({ · with blocking := b }))
  regGet futureT "_loop" fun v => return orNone (← (← fut v).get).loop
  regGet futureT "_callbacks" fun v => do
    let cs := (← alive (← fut v)).callbacks
    if cs.isEmpty then return .none
    mkList (cs.map fun (f, c) => .tuple #[f, c])
  regGet futureT "_result" fun v => return orNone (← alive (← fut v)).result
  regGet futureT "_exception" fun v => return orNone (← alive (← fut v)).exc
  regGet futureT "_source_traceback" fun v => return orNone (← (← fut v).get).sourceTb
  regGet futureT "_log_traceback" (fun v => return .bool (← alive (← fut v)).logTb) (some fun v x => noDel x do
    if ← truthy x then valueError "_log_traceback can only be set to False"
    (← fut v).modify ({ · with logTb := false }))
  regGet futureT "_cancel_message" (fun v => return orNone (← (← fut v).get).cancelMsg) (some fun v x => noDel x do (← fut v).modify ({ · with cancelMsg := x }))

initialize
  -- iterators
  let it (v : Value) : M (Cell Value) := payload Value v
  let next (v : Value) : M Value := do
    let c ← it v
    let f ← c.get
    if f matches .unbound then stopIter .none
    let r ← fut f
    let s ← r.get
    if s.state == .pending then
      if s.blocking then raise "RuntimeError" "await wasn't used with future"
      r.modify ({ · with blocking := true })
      return f
    c.set .unbound
    stopIter (← result r)
  regMaker iterT fun c a kw => do
    if !a.isEmpty || !kw.isEmpty then typeError s!"{← tpName c}() takes no arguments"
    mkInst c Value.unbound
  regS iterT "__iter__" "" fun v _ => return v
  regS iterT "__next__" "" fun v _ => next v
  regS iterT "send" "value, /" fun v _ => next v
  reg iterT "throw" fun a _ => do
    if a.size < 2 then typeError "throw expected at least 1 argument, got 0"
    if a.size > 4 then typeError s!"throw expected at most 3 arguments, got {a.size - 1}"
    let e ← excOfArgs a
    (← it a[0]!).set .unbound
    throw e
  regS iterT "close" "" fun v _ => do (← it v).set .unbound; return .none
  -- steps
  regMaker stepT fun c a kw => do
    if !a.isEmpty || !kw.isEmpty then typeError s!"{← tpName c}() takes no arguments"
    mkInst c ({ task := .none, exc := .unbound } : Step)
  reg stepT "__call__" fun a kw => do
    if !kw.isEmpty then typeError "function takes no keyword arguments"
    if a.size > 1 then typeError "function takes no positional arguments"
    let s ← (← payload Step a[0]!).get
    step s.task s.exc
  regGet stepT "__self__" fun v => return (← (← payload Step v).get).task
  wakeup.set (.bi "task_wakeup" 1 (← mkU ({ fn := fun a _ => do arity "task_wakeup" a 2 2; wake a[0]! a[1]!, owner := taskT } : NFn)))

initialize
  regS taskT "__init__" "coro, *, loop=, name=, context=, eager_start=" fun v a => do
    let r ← fut v
    init r a[1]!
    if !(← isCoroutine a[0]!) then
      r.modify ({ · with logDestroy := false })
      typeError s!"a coroutine was expected, got {← reprV a[0]!}"
    let ctx ← if a[3]! matches .none | .unbound then callMeth (← curCtx.get) "copy" #[] else pure a[3]!
    let name ← match a[2]! with
      | .none | .unbound => do
        taskCounter.modify (· + 1)
        pure (Value.int (← taskCounter.get))
      | .str s | .wide s => pure (mkText s)
      | x => mkText <$> strV x
    r.modify ({ · with coro := a[0]!, ctx, name, waiter := .unbound, mustCancel := false, logDestroy := true, cancels := 0 })
    if ← optBool a[4]! false then
      if ← truthy (← callMeth a[1]! "is_running" #[]) then
        eagerStart v r
        return .none
    stepSoon v r
    registerIn scheduledTasks "add" v
    return .none
  reg taskT "__del__" fun a _ => do finalize a[0]! (← fut a[0]!) true; return .none
  regS taskT "__repr__" "" fun v _ => do call (← imported "asyncio.base_tasks" "_task_repr") #[v]
  regS taskT "cancel" "msg=None" fun v a => do
    let r ← fut v
    r.modify ({ · with logTb := false })
    if (← r.get).state != .pending then return .bool false
    r.modify fun s => { s with cancels := s.cancels + 1 }
    let w := (← r.get).waiter
    if !(w matches .unbound) then if ← truthy (← callMeth w "cancel" #[orNone a[0]!]) then return .bool true
    r.modify ({ · with mustCancel := true, cancelMsg := orNone a[0]! })
    return .bool true
  regS taskT "cancelling" "" fun v _ => return .int (← (← fut v).get).cancels
  regS taskT "uncancel" "" fun v _ => do
    let r ← fut v
    r.modify fun s => { s with cancels := s.cancels - 1 }
    return .int (← r.get).cancels
  regS taskT "get_stack" "*, limit=None" fun v a => do call (← imported "asyncio.base_tasks" "_task_get_stack") #[v, orNone a[0]!]
  regS taskT "print_stack" "*, limit=None, file=None" fun v a => do call (← imported "asyncio.base_tasks" "_task_print_stack") #[v, orNone a[0]!, orNone a[1]!]
  regS taskT "set_result" "result, /" fun _ _ => raise "RuntimeError" "Task does not support set_result operation"
  regS taskT "set_exception" "exception, /" fun _ _ => raise "RuntimeError" "Task does not support set_exception operation"
  regS taskT "get_coro" "" fun v _ => return orNone (← (← fut v).get).coro
  regS taskT "get_context" "" fun v _ => return (← (← fut v).get).ctx
  regS taskT "get_name" "" fun v _ => do
    let r ← fut v
    if let .int n := (← r.get).name then r.modify ({ · with name := mkText s!"Task-{n}" })
    return orNone (← r.get).name
  regS taskT "set_name" "value, /" fun v a => do
    let name ← match a[0]! with | .str s | .wide s => pure s | x => strV x
    (← fut v).modify ({ · with name := mkText name })
    return .none
  regGet taskT "_log_destroy_pending" (fun v => return .bool (← (← fut v).get).logDestroy) (some fun v x => do
    if x matches .unbound then attrError "cannot delete attribute"
    let b ← truthy x
    (← fut v).modify ({ · with logDestroy := b }))
  regGet taskT "_must_cancel" fun v => return .bool (← (← fut v).get).mustCancel
  regGet taskT "_coro" fun v => return orNone (← (← fut v).get).coro
  regGet taskT "_fut_waiter" fun v => return orNone (← (← fut v).get).waiter

initialize
  defMod "_asyncio" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_asyncio" n sig g
    cancelledError.set (← imported "asyncio.exceptions" "CancelledError")
    invalidState.set (← imported "asyncio.exceptions" "InvalidStateError")
    currentTasks.set (← mkDict Dict.empty)
    scheduledTasks.set (← call (← imported "weakref" "WeakSet") #[])
    eagerTasks.set (← call setT #[])
    let unit (g : M Unit) : M Value := do g; return .none
    return [("Future", futureT), ("Task", taskT), ("_current_tasks", ← currentTasks.get), ("_scheduled_tasks", ← scheduledTasks.get),
      ("_eager_tasks", ← eagerTasks.get),
      ← f "_get_running_loop" "" fun _ => (return ← runningLoop.get),
      ← f "_set_running_loop" "loop, /" fun a => do
        runningLoop.set a[0]!
        return .none,
      ← f "get_event_loop" "" fun _ => eventLoop,
      ← f "get_running_loop" "" fun _ => do
        let l ← runningLoop.get
        if l matches .none then raise "RuntimeError" "no running event loop"
        return l,
      ← f "_register_task" "task" fun a => unit (registerIn scheduledTasks "add" a[0]!),
      ← f "_register_eager_task" "task" fun a => unit (registerIn eagerTasks "add" a[0]!),
      ← f "_unregister_task" "task" fun a => unit (registerIn scheduledTasks "discard" a[0]!),
      ← f "_unregister_eager_task" "task" fun a => unit (registerIn eagerTasks "discard" a[0]!),
      ← f "_enter_task" "loop, task" fun a => unit (enter a[0]! a[1]!),
      ← f "_leave_task" "loop, task" fun a => unit (leave a[0]! a[1]!),
      ← f "_swap_current_task" "loop, task" fun a => swap a[0]! a[1]!,
      ← f "current_task" "loop=None" fun a => do
        let l ← if (orNone a[0]!) matches .none then runningLoop.get else pure a[0]!
        if l matches .none then raise "RuntimeError" "no running event loop"
        return (← dictGet? (← rdDict (← dictOf currentTasks)) l).getD .none]

end LeanPython.VM.AsyncioMod
