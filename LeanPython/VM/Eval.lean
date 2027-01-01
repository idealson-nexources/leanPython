/- The interpreter proper: expressions, statements, function calls, generators, imports. -/
import LeanPython.VM.Compile
import LeanPython.VM.Tree
import LeanPython.VM.Monitor
import LeanPython.VM.Parse
import LeanPython.VM.Grammar
import LeanPython.VM.Recur
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

/-- Sources of the standard library modules written in Python. -/
initialize embedded : Cell (Std.HashMap String String) ← mkCell {}
/-- Library modules with submodules. -/
initialize libPackages : Cell (Std.HashSet String) ← mkCell {}
/-- Native modules, completed by their embedded Python part if there is one. -/
initialize natives : Cell (Std.HashMap String (M Dict)) ← mkCell {}
/-- Native modules that exist only if this holds: a system library is there, which this opens. -/
initialize nativeCond : Cell (Std.HashMap String (BaseIO Bool)) ← mkCell {}
/-- The native module of this name, unless it needs a library that the system does not have. All that imports or looks for a module asks here.
The libraries are opened when a module is asked for, not before: until then `sys.builtin_module_names` does not list the modules that need one.
`importlib` makes only modules that are listed. -/
def native? (name : String) : BaseIO (Option (M Dict)) := do
  let some init := (← natives.get)[name]? | return none
  if let some there := (← nativeCond.get)[name]? then
    if !(← there) then return none
    if let some (.tuple a) := (← rdDict sysD).getStr? "builtin_module_names" then
      if !a.any (fun | .str s | .wide s => s == name | _ => false) then modDict sysD (·.setStr "builtin_module_names" (.tuple ((a.push (mkText name)).qsort less)))
  return some init
where
  less (a b : Value) : Bool := match a, b with | .str a, .str b => a < b | _, _ => false  -- one form: names of modules
/-- What to run once a native module is in place. -/
initialize nativeExec : Cell (Std.HashMap String (M Unit)) ← mkCell {}
/-- Operations on type parameters. -/
initialize intrHook : Cell (Intr → Array Value → M Value) ← mkCell fun _ _ => pure .none
/-- `sys.settrace` and `sys.setprofile` functions. -/
initialize traceFn : Cell Value ← mkCell .none
/-- `f_trace_opcodes` was set in some frame; it was when `sys.settrace` was last called, from which on CPython tells of instructions. -/
initialize opcodesSet : Cell Bool ← mkCell false
initialize opcodesOn : Cell Bool ← mkCell false
initialize profFn : Cell Value ← mkCell .none
/-- Profiler written in Lean: told of a code object or native function that is entered (0) or left (1). -/
initialize profHook : Cell (Option (Nat → Value → BaseIO Unit)) ← mkCell none

-- ============================================================
-- Frames
-- ============================================================

def nameError {α : Type} (n : String) (what : String := "") : M α := do
  throw (← mkExcF (excT "NameError") #[mkText (if what.isEmpty then s!"name '{n}' is not defined" else what)] (Dict.ofStrs [("name", mkText n)]))

/-- `Dict` of the frame object, which also identifies the frame. -/
def frameDict (fr : Frame) : BaseIO U := do
  let i := fr.code.info.slotNames.size
  match (← fr.locals.get)[i]?.getD .unbound with
  | .dict u => return u
  | _ =>
    let u ← mkU Dict.empty
    fr.locals.modify (·.set! i (.dict u))
    return u
def sameFrame (a b : Frame) : Bool := a.locals.ref.addr == b.locals.ref.addr

/-- What stands for its generator in a frame that runs: the address of its state, which does not keep it alive. -/
@[inline] def genMark (g : U) (r : @& U) : Value := .dview r.raw.toNat g
/-- A frame that is kept after it has run knows its generator by a weak reference. -/
partial def looseFrame (fr : Frame) : BaseIO Frame := do
  let weak (g : Value) : BaseIO Frame := do match ← (ownWeak g).toBaseIO with
    | .ok w => return { fr with gen := .weak w }
    | .error _ => return { fr with gen := .none, back := none }
  match fr.gen with
  | .gen .. => weak fr.gen
  | .dview .. =>
    -- The address is good as long as the generator runs: the one that the running frame has. This frame may be older, from before its generator was dropped and
    -- its owner closed it, which is done on a copy of the state (`GenState.owner`).
    let rec find (at_ : Option Frame) : Option Nat := match at_ with
      | none => none
      | some f => if sameFrame f fr then match f.gen with | .dview a _ => some a | _ => none else find f.back
    let mut found := find (← curFrame.get)
    if found.isNone then found := (← (← otherFrames.get)).findSome? fun (f, _) => find (some f)
    if let some a := found then
      weak (.gen (match fr.code.info.kind with | .coro => 1 | .agen => 2 | _ => 0) (← revive a.toUSize))
    else return { fr with gen := .none, back := none }
  | _ => return fr
/-- The object of a frame. -/
def frameObj (fr : Frame) : BaseIO Value := do
  -- the first one counts for the collector, as in CPython
  if !(((← fr.locals.get)[fr.code.info.slotNames.size]?.getD .unbound) matches .dict _) then Gc.tick 0
  let fr ← looseFrame fr
  return .obj frameT (← frameDict fr) (.opq (← mkU fr))
/-- The generator of a frame, if it still lives. -/
def frameGen (fr : Frame) : BaseIO Value := do
  match (← looseFrame fr).gen with
  | .weak w => return (← weakGet (← (w.ref WeakData).get)).getD .none
  | g => return g

/-- Remember where a frame that is not running has stopped (the position stands in a payload that needs no conversion). -/
def markPos (fr : @& Frame) (pos : Nat) : BaseIO Unit := fr.locals.modify (·.set! (fr.code.info.slotNames.size + 1) (.dview pos fr.globals))

/-- The frame that called one which is kept: a generator has no caller of its own once it is suspended, and what called it may hold it. -/
def keptCaller (c : Option Frame) : BaseIO (Option Frame) := do
  match c with
  | some f => if f.gen matches .dview .. then return some { ← looseFrame f with back := none } else return c
  | none => return none
/-- `fr` for a traceback. A generator that keeps an exception it has caught must still end when it is dropped. -/
def keptFrame (fr : Frame) : BaseIO Frame := do
  if fr.gen matches .dview .. then return { ← looseFrame fr with back := none }
  if fr.back matches some { gen := .dview .., .. } then return { fr with back := ← keptCaller fr.back }
  return fr
/-- `fr`, the frame of a generator that `e` has ended, holds the one that called it: said wherever the exceptions that it raised one after the other hold it. -/
def keepBack (fr : @& Frame) (caller : Option Frame) (e : Value) : BaseIO Unit := do
  let caller ← keptCaller caller
  let mut e := e
  -- generators in one another have their exceptions mixed; a long chain is not worth its price
  for _ in [0:16] do
    let .exc r := e.prim | return
    let d ← rdExc r
    if let .obj _ _ (.opq u) := d.tb then if sameFrame (← (u.ref TbData).get).frame fr then
      (u.ref TbData).modify fun d => { d with frame := { d.frame with back := caller } }
    e := d.context

/-- Position the frame is at, or stopped at. -/
def framePos (fr : Frame) : BaseIO Nat := do
  let mut cur ← curFrame.get
  let mut pos ← curPos.get
  repeat
    match cur with
    | none => break
    | some f =>
      if sameFrame f fr then return pos
      pos := f.callPos
      cur := f.back
  for (f, p) in ← (← otherFrames.get) do
    let mut at_ := some f
    let mut p := p
    repeat
      let some f := at_ | break
      if sameFrame f fr then return p
      p := f.callPos
      at_ := f.back
  match (← fr.locals.get)[fr.code.info.slotNames.size + 1]?.getD .unbound with
  | .dview n _ => return n
  | _ => return 0

@[extern c inline "((uint8_t)(!lean_is_scalar(#2) && lean_is_exclusive(#2)))"] private opaque alonePrim {α : Type} (a : @& α) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Bool // Still w o.state } := ⟨⟨false, w⟩, .refl w⟩
@[inline] private def alone {α : Type} (a : @& α) : BaseIO Bool := fun w => (alonePrim a w).1
/-- Does only the caller hold this object? No says nothing. An object is its cell, which two values may share: both are looked at. -/
def heldHere (e : @& Value) : BaseIO Bool := do
  let .obj _ u _ := e | return false
  if ← alone e then alone u else return false

/-- Record `ctx` as the exception being handled when `e` is raised. -/
partial def setContext (e : @& Value) (ctx : Value) : BaseIO Unit := do
  if ctx matches .none then return
  if (← e.is ctx) then return
  -- avoid new cycles, and do not hang on old ones: to the end of the chain, however long, with Floyd's second walker as in `_PyErr_SetObject`
  let context (v : Value) : BaseIO Value := do if let .exc r := v.prim then return contextOf (← rdExc r) else return .none
  let rec cut (o slow : Value) (step : Bool) : BaseIO Unit := do
    let c ← context o
    if c matches .none then return
    if ← c.is e then if let .exc r := o.prim then return ← modExc r ({ · with context := .none })
    if ← c.is slow then return
    cut c (← if step then context slow else pure slow) (!step)
  -- a chain holds its exceptions, so one that only the caller holds is in none: `raise ValueError()` costs the same however long the chain is.
  -- That it was never raised would not do: a program can have set it as the context of another
  if !(← heldHere e) then cut ctx ctx false
  if let .exc r := e.prim then modExc r ({ · with context := ctx })

/-- Local variables of a frame, as `locals()` returns them. -/
def localsOf (fr : Frame) : M Value := do
  if !fr.code.info.useNs && (fr.ns.isSome || !(fr.nsObj matches .unbound) || fr.code.info.flags &&& 2 == 0) then
    let ns := if !(fr.nsObj matches .unbound) then fr.nsObj else .dict (fr.ns.getD fr.globals)
    let i := fr.code.info
    let raw ← fr.locals.get
    -- the scopes of annotations have the namespace for a variable, which goes there itself, as in CPython
    let at_ := i.slotNames.findIdx? (· == "__classdict__")
    if let some k := at_ then if let .cell c := raw[k]! then
      let v ← (c.ref Value).get
      if !(v matches .unbound) then setitem ns (.lit "__classdict__") v
    -- the variables of a comprehension that is running are only seen in a copy
    let mut out := Dict.empty
    for h : k in [0:i.slotNames.size] do
      let some n := shownSlot i.slotNames[k] | continue
      if i.cells.contains k && i.hasClass && k == 0 || at_ == some k || i.caps.any (·.2 == k) then continue
      let v ← match raw[k]! with | .cell c => (c.ref Value).get | v => pure v
      if !(v matches .unbound) then out := out.setStr n v
    if out.live == 0 then return ns
    let .dict d := ns.prim | return ns
    let mut all := (← rdDict d).copy
    for (k, v) in out.items do if let some n := k.text? then all := all.setStr n v
    return .dict (← mkU all)
  let u ← frameDict fr
  let d ← match (← rdDict u).getStr? "f_locals" with
    | some (.dict d) => pure d
    | _ => let d ← mkU Dict.empty; modDict u (·.setStr "f_locals" (.dict d)); pure d
  let raw ← fr.locals.get
  let names := fr.code.info.slotNames
  -- the variables of running comprehensions come last and hide those of the function
  let mut found := #[]
  for h : i in [0:names.size] do
    let some n := shownSlot names[i] | continue
    let v ← match raw[i]! with
      | .cell c => (c.ref Value).get
      | v => pure v
    if v matches .unbound then
      if !found.contains n then discard <| dropStr d n
    else
      putStr d n v
      found := found.push n
  return .dict d

/-- Is there something that wants to know what all code does, and cannot be told that it was enough? For tools see `Mon.watched`. -/
def everywhere : BaseIO Bool := do
  if (← profHook.get).isSome then return true
  return !((← traceFn.get) matches .none) || !((← profFn.get) matches .none)
/-- Set `tracing` for the frame that runs from now on, unless a trace function or the like is running. `begins`: it has not run yet. -/
def traceIfSeen (f : @& Option Frame) (begins : Bool := false) : BaseIO Unit := do
  if (← tracedFrame.get).isSome || (← untraced.get) != 0 then return
  let on ← if ← everywhere then pure true else if ← Mon.watching.get then (match f with | some f => if begins then Mon.watched f.code else Mon.watchedOn f.code | none => pure false) else pure false
  tracing.set on
  if on then attention.set true
/-- Follow the trace functions and events now set, unless one of the functions is running. -/
def startTracing : BaseIO Unit := do traceIfSeen (← curFrame.get)
/-- The running frame goes on after a call: only it may have events of its own (see `Monitor.lean`). -/
@[noinline] def goOn : BaseIO Unit := do if ← Mon.watching.get then startTracing
/-- May `tracing` have to change for a call of this code, or stay on for it? -/
@[inline] def isSeen (c : @& Code) : BaseIO Bool := do
  if ← tracing.get then return true
  if ← Mon.watching.get then Mon.watched c else return false
/-- When it may (`isSeen`): will something look at what this code does, or only at its caller? -/
@[noinline] def isTold (c : @& Code) : BaseIO Bool := do
  if !(← Mon.watching.get) then return true
  if ← Mon.watched c then return true
  everywhere

/-- Give the variables of a function the values left in `f_locals` by a trace function. -/
def storeLocals (fr : Frame) : M Unit := do
  if fr.code.info.flags &&& 3 != 3 || fr.code.info.useNs then return
  let some (.dict d) := (← rdDict (← frameDict fr)).getStr? "f_locals" | return
  let d ← rdDict d
  let names := fr.code.info.slotNames
  for h : i in [0:names.size] do
    if names[i].startsWith slotMark then continue
    let raw := (← fr.locals.get)[i]!
    let old ← match raw with | .cell c => (c.ref Value).get | v => pure v
    let v := (← d.ask names[i]).getD .unbound
    if (← v.is old) || (v matches .unbound) && (old matches .unbound) then continue
    let v ← if v matches .unbound then do
        issue "RuntimeWarning" s!"assigning None to unbound local '{names[i]}'"
        pure .none
      else pure v
    match raw with
    | .cell c => (c.ref Value).set v
    | _ => fr.locals.modify (·.set! i v)

/-- Call a trace function with tracing off. -/
def traceCall (fr : Frame) (f : Value) (event : String) (arg : Value) (kind : String := "") : M Value := do
  tracing.set false
  let pos ← curPos.get
  let done ← tbDone.get
  let old ← traceEvent.get
  let oldFr ← tracedFrame.get
  traceEvent.set (if kind.isEmpty then event else kind)
  tracedFrame.set (some fr)
  try
    let o ← frameObj fr
    if ((← rdDict (← frameDict fr)).getStr? "f_locals").isSome then discard <| localsOf fr
    let r ← call f #[o, mkText event, arg]
    storeLocals fr
    traceEvent.set old
    tracedFrame.set oldFr
    startTracing
    setPos pos
    tbDone.set done
    return r
  catch e =>
    traceEvent.set old
    tracedFrame.set oldFr
    traceFn.set .none
    profFn.set .none
    startTracing
    setPos pos
    throw e
/-- Tracing begins: what is left of the current lines is not a new line. -/
def syncLines : BaseIO Unit := do
  let mut cur ← curFrame.get
  let mut pos ← curPos.get
  repeat
    let some f := cur | break
    modDict (← frameDict f) (·.setStr "$line" (.int (posLine pos)))
    pos := f.callPos
    cur := f.back
/-- Code objects begin to have events of their own, and `new` tells which: frames that run them already go on with these events when the call that
they wait for ends (`goOn`). What is left of their current lines is not a new line. -/
def beginFrames (new : Code → BaseIO Bool) : BaseIO Unit := do
  let mut cur ← curFrame.get
  let mut pos ← curPos.get
  let mut called : Option Frame := none
  repeat
    let some f := cur | break
    if ← new f.code then
      if let some g := called then discard <| frameDict g
      modDict (← frameDict f) (·.setStr "$line" (.int (posLine pos)))
    called := cur
    pos := f.callPos
    cur := f.back
/-- Call the function of a monitoring tool, with tracing off. -/
def monCall (fr : Frame) (f : Value) (a : Array Value) : M Value := do
  tracing.set false
  let pos ← curPos.get
  let done ← tbDone.get
  let old ← traceEvent.get
  let oldFr ← tracedFrame.get
  traceEvent.set "monitor"
  tracedFrame.set (some fr)
  let back : BaseIO Unit := do
    traceEvent.set old
    tracedFrame.set oldFr
    startTracing
    setPos pos
    tbDone.set done
  try
    let r ← call f a
    back
    return r
  catch e => back; throw e
/-- Remember that a frame that runs bytecode, and is traced, runs the unit `i`, at position `q` (in payloads that need no conversion, as in `markPos`). -/
def noteUnit (fr : @& Frame) (i q : Nat) : BaseIO Unit :=
  fr.locals.modify (·.set! (fr.code.info.slotNames.size - 1) (.tuple #[.dview i fr.globals, .dview q fr.globals]))
/-- The unit and the position that were noted last. -/
def notedUnit (fr : @& Frame) : BaseIO (Option (Nat × Nat)) := do
  if !fr.code.info.coded then return none
  let some (.tuple #[.dview i _, .dview q _]) := (← fr.locals.get)[fr.code.info.slotNames.size - 1]? | return none
  return some (i, q)
/-- Where the running frame is, for tools: the unit itself if it runs bytecode. -/
def monPos (fr : Frame) : BaseIO Nat := do
  let q ← curPos.get
  if let some (i, p) ← notedUnit fr then if p == q then return Mon.exact i
  return q
/-- Where a frame that runs the tree is for the event `ev` (`Mon.unitHook`). -/
def monUnit (fr : Frame) (ev : Nat) (to : Nat := 0) (again : Bool := false) : BaseIO (Option (Option (Nat × Nat))) := do
  let line := match (← rdDict (← frameDict fr)).getStr? "$line" with | some (.int l) => l.toNat | _ => 0
  (← Mon.unitHook.get) fr.code.self ev (← curPos.get) to line again
/-- `monPos`, with the unit also for a frame that runs the tree: what is disabled there is disabled for those that run the bytecode. -/
def monAt (fr : Frame) (ev : Nat) (again : Bool := false) : BaseIO Nat := do
  if fr.code.info.coded || ev == Mon.pyStart then return ← monPos fr
  match ← monUnit fr ev (again := again) with
  | some (some (i, _)) => return Mon.exact i
  | _ => monPos fr
/-- Tell monitoring tools of an event. -/
@[noinline] def mon (fr : Frame) (ev : Nat) (args : Array Value := #[]) (before : Option Nat := none) : M Unit := do
  if !(← Mon.wants (Mon.bitOf ev)) then return
  if (← tracing.get) && (← tracedFrame.get).isNone then Mon.fire (monCall fr) fr.code.self ev (← monAt fr ev) (pure args) before
/-- Tell of a jump or branch from the current position; `to` is 0 at the end of a `for`. -/
@[noinline] def monTo (fr : Frame) (ev to : Nat) : M Unit := do
  if (← tracing.get) && (← Mon.wants ev) && (← tracedFrame.get).isNone then
    let code := fr.code.self
    let tell (ev i to : Nat) : M Unit := Mon.fire (monCall fr) code ev (Mon.exact i) (return #[.int (2 * to)])
    -- a `while` that goes on: the test is there twice in the bytecode, and the jump comes after the second one
    let u ← frameDict fr
    let turn ← (·.any (· matches .bool true)) <$> (return (← rdDict u).getStr? "$turn")
    match ← if fr.code.info.coded then pure none else monUnit fr ev to turn with
    | some (some (i, to)) =>
      tell ev i to
      if turn then
        modDict u (·.setStr "$turn" (.bool false))
        if ev == Mon.branch then if ← Mon.wants Mon.jump then if let some (some (j, to)) ← monUnit fr Mon.jump (Mon.exact to) then tell Mon.jump j to
    | some none => if ev == Mon.jump then modDict u (·.setStr "$turn" (.bool true))
    | none => Mon.fire (monCall fr) code ev (← monPos fr) do
      let to ← if to == 0 then curPos.get else pure to
      return #[.int (← (← Mon.offsetHook.get) code to)]
/-- The branch taken by the `if` or loop at `p`: `b` is run next. -/
@[noinline] def monBranch (fr : Frame) (p : Nat) (b : Block) : M Unit := do
  if ← Mon.wants Mon.branch then
    let q ← curPos.get
    setPos p
    let to ← if b.size > 0 then pure (Mon.first b 0) else (·.1) <$> Mon.after fr.code p
    monTo fr Mon.branch to
    setPos q
/-- The first part of the `if` at `p` is over, and another part follows. -/
@[noinline] def monSkip (fr : Frame) (p : Nat) : M Unit := do
  if ← Mon.wants Mon.jump then
    let (to, back) ← Mon.after fr.code p
    if to != 0 && !back then monTo fr Mon.jump to

/-- The trace function is one of C: every frame uses it, without `f_trace`. -/
initialize traceAll : Cell Bool ← mkCell false
def traceLocal (fr : Frame) (event : String) (arg : Value) (kind : String := "") : M Unit := do
  if ← traceAll.get then
    discard <| traceCall fr (← traceFn.get) event arg kind
    return
  let u ← frameDict fr
  match (← rdDict u).getStr? "f_trace" with
  | none | some .none => pure ()
  | some f =>
    let r ← traceCall fr f event arg kind
    if !(r matches .none) then modDict u (·.setStr "f_trace" r)
def traceEnter (fr : Frame) (kind : String := "") : M Unit := do
  if let some h ← profHook.get then h 0 fr.code.self
  if (← Mon.wanted.get) != 0 && kind != "throw" then mon fr (if kind == "resume" then Mon.pyResume else Mon.pyStart)
  let f ← traceFn.get
  let p ← profFn.get
  -- what is left of the line of a `yield` is not a new line
  let mark : BaseIO Unit := do
    if kind == "resume" && !fr.code.info.coded then modDict (← frameDict fr) (·.setStr "$line" (.int (posLine (← curPos.get))))
  if f matches .none then
    if ← Mon.wants Mon.line then mark
    if p matches .none then return
  if !(f matches .none) then
    let r ← traceCall fr f "call" .none kind
    if !(r matches .none) then if !(← traceAll.get) then modDict (← frameDict fr) (·.setStr "f_trace" r)
    mark
  if !(p matches .none) then discard <| traceCall fr p "call" .none
def traceLeave (fr : Frame) (v : Value) (kind : String := "") : M Unit := do
  -- the generators the frame was the last to use end before it does
  if kind != "unwind" then runPending
  -- the body of a class ends with its `__class__` cell
  let v := cellV v
  if let some h ← profHook.get then h 1 fr.code.self
  if (← Mon.wanted.get) != 0 && kind != "unwind" then mon fr (if kind == "yield" then Mon.pyYield else Mon.pyReturn) #[v]
  if !((← traceFn.get) matches .none) then traceLocal fr "return" v kind
  let p ← profFn.get
  if !(p matches .none) then discard <| traceCall fr p "return" v
/-- Tell the trace function of a new line; `again`: also if it is the same one, after a jump back. -/
def traceLine (fr : Frame) (p : Nat) (again : Bool := false) (onlyTrace : Bool := false) : M Unit := do
  if p == 0 then return
  if !(← tracing.get) then return
  let own := !((← traceFn.get) matches .none)
  let told := !onlyTrace && (← Mon.wants Mon.line)
  if !own && !told then
    -- the last line says which jump of the bytecode the next one is
    if !onlyTrace && !fr.code.info.coded then if ← Mon.wants Mon.jump then modDict (← frameDict fr) (·.setStr "$line" (.int (posLine p)))
    return
  let u ← frameDict fr
  let l := posLine p
  let d ← rdDict u
  if !again then if let some (.int k) := d.getStr? "$line" then if k == l then return
  modDict u (·.setStr "$line" (.int l))
  if own then if !(d.getStr? "f_trace_lines" matches some (.bool false)) then
    setPos p
    traceLocal fr "line" .none
  if told && (← tracedFrame.get).isNone then
    setPos p
    Mon.fire (monCall fr) fr.code.self Mon.line (← monAt fr Mon.line (again := again)) (pure #[.int l])
/-- A native function is called or left. -/
def traceNative (fr : Frame) (event : String) (f : Value) : M Unit := do
  if ← tracing.get then
    let p ← profFn.get
    if !(p matches .none) then discard <| traceCall fr p event f
    if let some h ← profHook.get then h (if event == "c_call" then 0 else 1) f
/-- Lines told in the middle of a statement. -/
def traceIn (fr : Frame) (p : Nat) : M Unit := do
  if (← tracing.get) && p != 0 then
    traceLine fr p
    if let some l ← jumpTo.get then
      if (← tracedFrame.get).isNone then
        jumpTo.set none
        try raise "NotImplementedError" "jumping to another line from the middle of a statement is not supported here"
        catch e =>
          midJump.set (some (e, l))
          throw e
/-- The line to go to, if `e` is what leaves a statement for it. -/
def jumpOf (fr : Frame) (e : Value) : BaseIO (Option Nat) := do
  let some (x, l) ← midJump.get | return none
  midJump.set none
  if !(← x.is e) then return none
  tbDone.set false
  modDict (← frameDict fr) (·.setStr "$line" (.int l))
  return some l
/-- Keeps the arguments of a call until its end has been told: what they release comes after. -/
@[noinline] def keepArgs (a : @& Array Value) : BaseIO Unit := do if a.size > 0xFFFFFFFF then setPos 0
/-- `super()` with the arguments that the compiler of CPython leaves out: tools are told of a call without any. -/
def callSuper (fr : Frame) (args : Array Value) : M Value := do
  if !(← tracing.get) then
    if h : args.size = 2 then if let .cls c := args[0] then
      match ← superFits c args[1] with | .unbound => pure () | t => return .super args[0] args[1] t
    return ← call superT args
  if !(← Mon.wants Mon.call_) then return ← call superT args
  let off ← Mon.offAt fr.code.self Mon.call_ (← monPos fr)
  mon fr Mon.call_ #[superT, Mon.missingV]
  let r ← try call superT args catch e =>
    mon fr Mon.cRaise #[superT, Mon.missingV] off
    throw e
  mon fr Mon.cReturn #[superT, Mon.missingV] off
  return r
/-- A call written in the program; profilers are told of those of native functions. -/
def callLoud (fr : Frame) (f : Value) (a : Array Value) (k : Kw) (meth : Bool := false) : M Value := do
  -- what was released while the arguments were evaluated
  if ← attending then runPending
  if !(← tracing.get) then return ← callKw f a k
  let p ← curPos.get
  traceIn fr p
  setPos p
  if ← Mon.wants Mon.call_ then
    -- a method called by its name counts as the function, called with the object
    let (g, x) := match f with
      | .meth s g _ => if meth then (g, s) else (f, a[0]?.getD (k[0]?.elim Mon.missingV (·.2)))
      | _ => (f, a[0]?.getD (k[0]?.elim Mon.missingV (·.2)))
    let off ← Mon.offAt fr.code.self Mon.call_ (← monPos fr)
    mon fr Mon.call_ #[g, x]
    if !(g matches .func _ | .meth _ (.func _) _) then
      let r ← try callProf f p catch e =>
        mon fr Mon.cRaise #[g, x] off
        throw e
      mon fr Mon.cReturn #[g, x] off
      return r
  callProf f p
where callProf (f : Value) (p : Nat) : M Value := do
  setPos p
  if !(match f with | .bi _ kind _ | .meth _ (.bi _ kind _) _ => kind != 2 | _ => false) then return ← callKw f a k
  -- a method found in its class is told of with the object that it is called for, and not at all without one of that class
  let (told, any) ← if exactly (typeOf f) mdescT then (match a[0]?, f with
    | some x, .bi _ _ r => do if ← isSubclassRaw (← typeOfM x) (← rdFn r).owner then pure ((← bind f x (← typeOfM x)), true) else pure (f, false)
    | _, _ => pure (f, false)) else pure (f, true)
  let traceNative (fr : Frame) (event : String) (f : Value) : M Unit := if any then traceNative fr event f else pure ()
  traceNative fr "c_call" told
  let r ← try callKw f a k
    catch e =>
      traceNative fr "c_exception" told
      throw e
  -- what the call released ends before its end is told: its finalizers would not be traced within the hook
  runPending
  traceNative fr "c_return" told
  keepArgs a
  return r

/-- Call a function where something wants to know of it: `sys.settrace` and the like, `tracemalloc`. -/
def callT (fr : Frame) (f : Value) (a : Array Value) (k : Kw) (meth : Bool := false) : M Value := do
  if !(← memOn.get) then return ← callLoud fr f a k meth
  for v in a do memSee v
  for (_, v) in k do memSee v
  let p ← curPos.get
  let v ← callLoud fr f a k meth
  setPos p
  memSee v
  return v

def traceExc (fr : Frame) (e : Value) : M Unit := do
  mon fr Mon.raise_ #[e]
  if !(← tracing.get) || (← traceFn.get) matches .none then return
  let tb ← match e.prim with | .exc r => (·.tb) <$> rdExc r | _ => pure .none
  traceLocal fr "exception" (.tuple #[typeOf e, e, tb])

/-- What a trace function raised about an exception; it replaces that exception. -/
initialize traceErr : Cell (Option Value) ← mkCell none
/-- Add the running frame to the traceback of `e`, unless that has been done; `e` is about to be handled. -/
def caughtAt (fr : Frame) (e : Value) : BaseIO Unit := do
  if ← tbDone.get then tbDone.set false; return
  let .exc r := e.prim | return
  let d ← rdExc r
  let pos ← curPos.get
  markPos fr pos
  let ctx ← curExc.get
  let ctx := if d.tb matches .none && d.context matches .none && !((← ctx.is e)) then ctx else contextOf d
  -- a generator that keeps an exception it has caught must still end when it is dropped
  let own ← keptFrame fr
  let tb ← mkObj tracebackT (.opq (← mkU ({ frame := own, pos, next := d.tb } : TbData)))
  let _ := d
  modExc r ({ · with tb, context := ctx })
  if ← tracing.get then
    if let some (x, _) ← midJump.get then if ← x.is e then return
    match ← (traceExc fr e).toBaseIO with
    | .ok _ => pure ()
    | .error e2 => traceErr.set (some e2)
/-- `caughtAt` for what was thrown into a generator: its context is only what that generator handles, not what its caller does. -/
def caughtThrown (fr : Frame) (e own : Value) : BaseIO Unit := do
  let now ← curExc.get
  curExc.set own
  setContext e own
  caughtAt fr e
  curExc.set now
@[noinline] def handledIn (fr : Frame) (e : Value) : M Unit := do
  if let some e2 ← traceErr.get then traceErr.set none; throw e2
  mon fr Mon.handled #[e]
/-- `e`, seen in this frame, is about to be handled there. -/
@[inline] def monHandled (fr : Frame) (e : Value) : M Unit := do
  if ← tracing.get then handledIn fr e
@[noinline] def reraisedIn (fr : Frame) (e : Value) (first : Bool) : M Unit := do
  if first then mon fr Mon.reraise #[e]
  mon fr Mon.handled #[e]
  mon fr Mon.reraise #[e]
/-- A clause that was running for an exception is left with `e`, which its own clean-up handles first. -/
@[inline] def monReraise (fr : Frame) (e : Value) (first : Bool := false) : M Unit := do
  if ← tracing.get then reraisedIn fr e first
/-- The frame is left from `pos`, not from where the exception was raised. -/
def leftAt (fr : Frame) (pos : Nat) : BaseIO Unit := markPos fr pos
/-- Position of the last statement of a block. -/
partial def lastPos : Block → Nat
  | .mk ss ps _ => match ss.back? with
    | some (.ite _ a b) | some (.loop _ a b) => let q := lastPos b; if q != 0 then q else let q := lastPos a; if q != 0 then q else ps.back?.getD 0
    | some _ => ps.back?.getD 0
    | none => 0
/-- Pass on an exception already seen in this frame. -/
@[inline] def rethrow {α : Type} (e : Value) : M α := do tbDone.set true; throw e


/-- An iterator is exhausted: tell of the `StopIteration` that CPython raises for some of them. -/
def traceStop (fr : Frame) (it v : Value) (sent : Bool) : M Unit := do
  if it matches .gen .. then if (← Mon.wants Mon.stopIteration) then
    mon fr Mon.stopIteration #[← mkExc (excT "StopIteration") (if v matches .none then #[] else #[v])]
  let told ← match it with
    | .gen .. => pure (sent || !(v matches .none))
    | .obj c _ _ => if sent then pure true else pure ((← lookupMro c "__next__").any (· matches .func _))
    | _ => pure sent
  if told then
    let p ← curPos.get
    let e ← mkExc (excT "StopIteration") (if v matches .none then #[] else #[v])
    if !(it matches .gen ..) then mon fr Mon.raise_ #[e]
    traceLocal fr "exception" (.tuple #[typeOf e, e, .none])
    setPos p

-- ============================================================
-- Names
-- ============================================================

/-- Was something else than a plain dict given as globals or builtins? The `Dict` that stands for it in frames knows it, in the cell of its `fwd`: a dict with
three or four slots, `dummy`, which no other dict that a `fwd` leads to has there, and
- `false` and, for a dict of a subclass that looks names up in its own way, the same object around `None`, for it holds this very dict. The guard of an object
  that has a finalizer is left out: held here, it would put the end of the object off to a collection. A table here would keep both for ever;
- `true` and the mapping, in an empty dict;
- `true`, the mapping or dict of the built-in names and the globals, in an empty dict given as built-in names: that keeps the globals alive as an object. -/
initialize oddSeen : Cell Bool ← mkCell false
/-- The dict in an instance of a subclass of `dict`, which may have a finalizer. -/
def subDict? : Value → Option U
  | .obj _ _ (.dict d) | .obj _ _ (.owned _ (.dict d)) => some d
  | _ => none
/-- Does the class of a dict change how items are read? -/
def isOdd (v : Value) (missing : Bool) : BaseIO Bool := do
  if (subDict? v).isNone then return false
  let .obj c _ _ := v | return false
  if !((← lookupMro c "__getitem__") matches none | some (.bi ..)) then return true
  return missing && (← lookupMro c "__missing__").isSome
/-- The mapping that `d` stands for, if there is one. -/
def oddOf (d : U) : BaseIO Value := do
  let some w := (← rdDict d).fwd | return .unbound
  -- the dict of a class: what it leads to is no dict
  if w.addr == Dict.ofClass.addr then return .unbound
  match (← rdDict w).slots with
  | #[.dummy, .bool true, .cell u] => (u.ref Value).get
  | #[.dummy, .bool true, v] | #[.dummy, .bool true, v, _] => return v
  | #[.dummy, .bool false, .obj c a _] => return .obj c a (.dict d)
  | _ => return .unbound
/-- Look `n` up in the mapping that `d` stands for. -/
def oddGet (d : U) (n : String) : M Value := do
  let o ← oddOf d
  if o matches .unbound then return .unbound
  if let .dict r := o then return ← askStr r n
  try getitem o (mkText n) catch e => if ← isExc e "KeyError" then return .unbound else throw e
private def oddMark (own : Bool) (v : Value) (more : Array Value := #[]) : BaseIO U := do
  oddSeen.set true
  mkU { Dict.empty with slots := (#[.dummy, .bool own, v] : Array Value) ++ more }
/-- Remember the globals `v`, a dict of a subclass. -/
def noteGlobals (v : Value) : BaseIO Unit := do
  if let some d := subDict? v then if let .obj c a _ := v then
    if ← isOdd v true then
      if (← oddOf d) matches .unbound then
        let w ← oddMark false (.obj c a .none)
        modDict d ({ · with fwd := some w })

/-- An empty dict standing for the mapping `v`; for the one that a cell of closures holds when it is asked, if `v` is that cell. -/
def standIn (v : Value) : BaseIO U := do mkU { Dict.empty with fwd := some (← oddMark true v) }
/-- The same for the built-in names `b` of code whose globals are the object `g` (see `oddSeen`). -/
def standFor (b g : Value) : BaseIO U := do mkU { Dict.empty with fwd := some (← oddMark true b #[g]) }
/-- Do the globals `d` read all items in their own way, those that the dict holds too? Only bytecode asks them then (`lookupAsked`). -/
def readsOdd (d : U) : BaseIO Bool := do
  if !(← oddSeen.get) then return false
  match ← oddOf d with
  | .unbound => return false
  | o => isOdd o false
/-- One of the built-in names `d`. -/
def builtinOf (d : U) (n : String) : M Value := do
  match ← askStr d n with
  | .unbound => if ← oddSeen.get then oddGet d n else return .unbound
  | v => return v

/-- A name that neither dict holds as such. `LOAD_NAME` (`loc`) does not ask the globals, unless they are the namespace of the code too. -/
def lookupRest (loc : Bool) (fr : @& Frame) (n : @& String) (p : @& Nat) : M Value := do
  setPos p
  if ← oddSeen.get then
    if !loc || fr.code.info.useNs || fr.ns.isNone && (fr.nsObj matches .unbound) then match ← oddGet fr.globals n with
      | .unbound => pure ()
      | v => return v
    match ← oddGet fr.builtins n with
    | .unbound => pure ()
    | v => return v
  nameError n

/-- `lookupGlobal` where a key must be asked if it is the name. -/
@[noinline] def lookupAsk (loc : Bool) (fr : @& Frame) (n : @& Nm) (p : @& Nat) : M Value := do
  setPos p
  match ← askStr fr.globals n with
  | .unbound => match ← askStr fr.builtins n with
    | .unbound => lookupRest loc fr n.s p
    | v => return v
  | v => return v

def lookupGlobal (fr : @& Frame) (n : @& Nm) (p : @& Nat) : M Value := do
  match ← dictStr fr.globals n.h n.s with
  | .unbound => match ← dictStr fr.builtins n.h n.s with
    | .unbound => lookupRest false fr n.s p
    | .dummy => lookupAsk false fr n p
    | v => return v
  | .dummy => lookupAsk false fr n p
  | .none =>
    -- filled in when `importlib` takes over, see `getattr?`
    if (n.s == "__spec__" || n.s == "__loader__") && (← warmMod.get) matches .none then
      if !((← rdDict fr.globals).getStr? "__name__" matches some (.str "__main__")) then
        (← warmHook.get)
        return ← askStr fr.globals n
    return .none
  | v => return v
/-- A name that the code of a class, of a module or of a scope of annotations did not find in its own namespace. -/
def lookupName (fr : @& Frame) (n : @& Nm) (p : @& Nat) : M Value := do
  match ← dictStr fr.globals n.h n.s with
  | .unbound => match ← dictStr fr.builtins n.h n.s with
    | .unbound => lookupRest true fr n.s p
    | .dummy => lookupAsk true fr n p
    | v => return v
  | .dummy => lookupAsk true fr n p
  | .none => lookupGlobal fr n p
  | v => return v
/-- `LOAD_GLOBAL`, for any globals. -/
def lookupAsked (fr : Frame) (n : Nm) (p : Nat) : M Value := do
  if !(← oddSeen.get) then return ← lookupGlobal fr n p
  if (← oddOf fr.globals) matches .unbound then return ← lookupGlobal fr n p
  setPos p
  match ← oddGet fr.globals n.s with
  | .unbound => match ← builtinOf fr.builtins n.s with
    | .unbound => nameError n.s
    | v => return v
  | v => return v

@[inline] def setLoc (fr : Frame) (i : Nat) (v : Value) : M Unit := do
  slotSet fr.locals.ref i v
/-- `setLoc fr i (.int n)`, in place when nothing else holds the integer that was there. -/
@[inline] def setInt (fr : Frame) (i : Nat) (n : Int) : M Unit := do
  if !(← slotIntPrim fr.locals.ref i n) then slotSet fr.locals.ref i (.int n)

@[inline] def rawLoc (fr : Frame) (i : Nat) : M Value := do
  slotGetPrim fr.locals.ref i

def unboundLoc {α : Type} (fr : Frame) (i : Nat) (n : String) (p : Nat) : M α := do
  if p != 0 then setPos p
  let n := if n.isEmpty then fr.code.info.slotNames[i]?.getD "?" else n
  if fr.code.info.caps.any (·.2 == i) then
    nameError n s!"cannot access free variable '{n}' where it is not associated with a value in enclosing scope"
  raise "UnboundLocalError" s!"cannot access local variable '{n}' where it is not associated with a value"

@[inline] def getLoc (fr : Frame) (i : Nat) (n : String) (p : Nat) : M Value := do
  match ← rawLoc fr i with
  | .unbound => unboundLoc fr i n p
  | v => return v

instance : Inhabited Flow := ⟨.next⟩

/-- Write the status of a generator in place, also when its state is being read: the first byte after the pointers and the `USize`. -/
-- writes: a number
@[extern c inline "({ lean_object* o_ = ((lean_ref_object*)#1)->m_value; lean_ctor_set_uint8(o_, (lean_ctor_num_objs(o_) + 1) * sizeof(void*), #2); lean_box(0); })"]
private opaque putStatusPrim (r : @& U) (s : UInt8) : BaseIO Unit
def GenStatus.byte : GenStatus → UInt8 | .created => 0 | .suspended => 1 | .running => 2 | .done => 3
@[noinline] def putStatus (r : @& U) (s : GenStatus) : BaseIO Unit := putStatusPrim r s.byte

/-- Set what a suspended generator goes on with, in place unless the state is shared; tells if it was. Fields of `GenState`: 1 `stack`,
4 `target`, 5 `sub`, 8 `pos`. The collector is told, as by `Cell.set`. -/
@[extern c inline "({ lean_object* o_ = ((lean_ref_object*)#1)->m_value; uint8_t x_ = lean_is_exclusive(o_); if (x_) { \
  lean_object* a_ = lean_ctor_get(o_, 1); lean_object* b_ = lean_ctor_get(o_, 4); lean_object* c_ = lean_ctor_get(o_, 5); lean_object* e_ = lean_ctor_get(o_, 8); \
  lean_inc(#2); lean_ctor_set(o_, 1, #2); lean_inc(#3); lean_ctor_set(o_, 4, #3); lean_inc(#4); lean_ctor_set(o_, 5, #4); lean_inc(#5); lean_ctor_set(o_, 8, #5); \
  if (((lean_object*)#1)->m_other & 8) ((lean_object*)#1)->m_other ^= 24; lean_dec(a_); lean_dec(b_); lean_dec(c_); lean_dec(e_); } x_; })"]
private opaque parkPrim (r : @& U) (stack : @& List K) (target : @& Option T) (sub : @& Option Value) (pos : @& Nat) : BaseIO Bool
@[noinline] def park (r : @& U) (stack : @& List K) (target : @& Option T) (sub : @& Option Value) (pos : @& Nat) : BaseIO Unit := do
  if !(← parkPrim r stack target sub pos) then (r.ref GenState).modify ({ · with stack, target, sub, pos })

@[extern c inline "(#2 == #3)"] opaque samePtr {α : Type} (a b : @& α) : BaseIO Bool

initialize
  -- the layout that `putStatus` relies on
  let code : Code := default
  let u ← mkU Dict.empty
  let fr : Frame := { locals := ← mkCell #[], globals := u, ns := none, code, callPos := 0, builtins := u }
  let r ← mkU ({ frame := fr, stack := [], status := .created, name := "", qual := "", pos := 7 } : GenState)
  for s in [GenStatus.suspended, .running, .done] do
    putStatus r s
    let st ← (r.ref GenState).get
    if st.status != s || st.running || st.pos != 7 then throw (IO.userError "putStatus: unexpected layout of GenState")

/-- What a generator needs to go on. -/
structure GenTaken where
  frame : Frame
  stack : List K
  target : Option T
  sub : Option Value
  exc : Value
  pos : Nat
  owner : Option Guard
instance : Nonempty GenTaken := ⟨{ frame := Classical.choice inferInstance, stack := [], target := none, sub := none, exc := .none, pos := 0, owner := none }⟩

def appendH : UInt64 := hashStr "append"
def classH : UInt64 := hashStr "__class__"
def getNm : Nm := "__get__"
/-- The method asked when an attribute is not found. -/
def lastNm : Nm := "__getattr__"
def setNm : Nm := "__set__"
/-- `ev fr e`, with constants and variables read in place. -/
@[inline] def quick (ev : Frame → E → M Value) (fr : Frame) (e : E) : M Value := do
  match e with
  | .const v => return v
  | .loc i _ _ => match ← rawLoc fr i with
    | .unbound => ev fr e
    | v => return v
  | _ => ev fr e

/-- After `AttributeError` from a descriptor: `__getattr__`, if there is one. -/
@[noinline] def fetchLast (last : Value) (cr : U) (o : @& Value) (n : Nm) (e : Value) : M Value := do
  if !(← isExc e "AttributeError") then throw e
  if last matches .unbound then tellAttr o n.s e; throw e
  (do call (← bind last o (.cls cr)) #[mkText n.s] : M Value).cases (err := fun e => do tellAttr o n.s e; throw e) pure
/-- What `C.n` gives for a class `r`: what a descriptor of the metaclass such as `__name__` says, or else a function, a static method, a class method or a plain value of the
class; `unbound` for all others (`clsAttr` says). -/
@[noinline] def fetchCls (r : @& U) (n : @& Nm) : M Value := do
  let .cls m := (match (← rdCls r).mcls with | .unbound => typeT | m => m) | return .unbound
  if (← clsKind m) &&& 1 == 1 then return .unbound
  match ← mroStr m n.h n.s with
  -- these hide nothing that the class has
  | .unbound | .func _ | .bi .. => pure ()
  -- not for another metaclass: an error is told of there (`tellAttr`)
  | .desc _ d => if isCls (.cls m) typeT then return ← (← (d.ref DescData).get).get (.cls r) else return .unbound
  | _ => return .unbound
  match ← mroStr r n.h n.s with
  | v@(.func _) | v@(.bi _ 0 _) | v@(.int _) | v@(.str _) | v@(.wide _) | v@(.bool _) | v@(.tuple _) | v@(.dict _) | v@(.list _) => return v
  | a@(.obj _ _ (.staticm _)) | a@(.obj _ _ (.classm _)) => wrapped a (.cls r)
  | _ => return .unbound
/-- What `super(c, r).n(…)` calls for a class `r` where it looks by the class `t`, and whether `r` is its first argument, where no method need be bound: if `t` is `r`, a static method of a class after `c` in its MRO,
above all `__new__`; if `t` is a metaclass, a function after `c` in the MRO of that; `unbound` for all others (`superAttr` says). -/
@[noinline] def superOfCls (c r t : @& U) (n : @& Nm) : BaseIO (Value × Bool) := do
  if n.h == classH then return (.unbound, false)
  if t.addr == r.addr then
    match ← mroStrAfter r c n.h n.s with
    | f@(.bi _ 0 _) => return (f, false)
    | .obj ac _ (.staticm u) => if isCls ac staticT then return (← (u.ref Value).get, false) else return (.unbound, false)
    | _ => return (.unbound, false)
  match ← mroStrAfter t c n.h n.s with
  | f@(.func _) | f@(.bi _ 1 _) | f@(.bi _ 2 _) => return (f, true)
  | _ => return (.unbound, false)

/-- `getattr`, with the most common cases first. -/
def fetch (o : @& Value) (n : Nm) : M Value := do
  match o with
  | .super (.cls c) s@(.obj ..) (.cls r) =>
    if n.s != "__class__" then if let f@(.func _) ← mroStrAfter r c n.h n.s then return .meth s f
    getattr o n
  | .super (.cls c) s@(.cls r) (.cls t) => match ← superOfCls c r t n with
    | (.unbound, _) => getattr o n
    | (f, self) => return if self then .meth s f else f
  | .obj (.cls cr) d _ =>
    let k ← clsKind cr
    if k &&& 1 == 1 then return ← getattr o n
    let a ← mroStr cr n.h n.s
    let last : BaseIO Value := if k &&& 8 == 0 then pure .unbound else mroStr cr lastNm.h lastNm.s
    let own : M Value := do
      if k &&& 2 == 0 then return .unbound
      if (← rdDict d).fwd.isSome then return ← getattr o n
      match ← dictStr d n.h n.s with
      | .dummy => askStr d n
      | v => return v
    match a with
    | .desc _ r => ((← (r.ref DescData).get).get o : M Value).cases (err := fetchLast (← last) cr o n) pure
    | .func _ | .bi _ 1 _ | .bi _ 2 _ => match ← own with
      | .unbound => return .meth o a
      | v => return v
    | .obj ac _ (.prop r) =>
      if exactly ac propT then
        let g := (← (r.ref PropData).get).get
        if g matches .func _ then return ← (call g #[o]).cases (err := fetchLast (← last) cr o n) pure
      getattr o n
    | .obj _ _ (.staticm _) | .obj _ _ (.classm _) => match ← wrapped a (.cls cr) with
      | .unbound => getattr o n
      | x => match ← own with
        | .unbound => return x
        | v => return v
    | .obj (.cls ar) _ _ => match ← mroStr ar getNm.h getNm.s with
      -- an object like any other; one that has `__set__` alone does not hide what the instance has
      | .unbound => match ← own with
        | .unbound => return a
        | v => return v
      | g@(.func _) =>
        if !(← isDataDescr a) then match ← own with
          | .unbound => pure ()
          | v => return v
        (do let r ← call g #[a, o, .cls cr]; held a; return r : M Value).cases (err := fetchLast (← last) cr o n) pure
      | _ => match ← wrapped a (.cls cr) with
        | .unbound => getattr o n
        | x => match ← own with
          | .unbound => return x
          | v => return v
    | .obj .. | .bi _ 3 _ | .super .. => getattr o n
    | _ => match ← own with
      | .unbound => if a matches .unbound then getattr o n else return a
      | v => return v
  | .module r => match ← dictStr r n.h n.s with
    | .unbound | .none | .dummy => getattr o n
    | v => if n.s == "__dict__" || n.s == "__class__" then getattr o n else return v
  | .cls r => match ← fetchCls r n with
    | .unbound => getattr o n
    | v => return v
  | _ => getattr o n

/-- What `_PyObject_GetMethod` gives to be called with the object as its first argument, when it is an object of C whose type says so
(`Py_TPFLAGS_METHOD_DESCRIPTOR`), such as the functions of Cython; else `unbound`: `fetch` says. -/
@[noinline] def plainMethod (o : @& Value) (n : Nm) : M Value := do
  let .obj (.cls cr) d _ := o | return .unbound
  let k ← clsKind cr
  if k &&& 1 == 1 then return .unbound
  let a ← mroStr cr n.h n.s
  let .obj (.cls ar) _ _ := a | return .unbound
  if !(← rdCls ar).methDescr then return .unbound
  if k &&& 2 != 0 then
    if (← rdDict d).fwd.isSome then return .unbound
    if !((← dictStr d n.h n.s) matches .unbound) then return .unbound
  return a

/-- `setattr`, with the most common cases first. -/
def store (o : @& Value) (n : Nm) (v : Value) : M Unit := do
  match o with
  | .obj (.cls cr) d _ =>
    let k ← clsKind cr
    if k &&& 4 != 0 then return ← setattr o n v
    let a ← mroStr cr n.h n.s
    if let .desc _ r := a then
      if ← slotPut o r v then return
      if let some s := (← (r.ref DescData).get).set then return ← s o v
    if k &&& 2 == 0 then return ← setattr o n v
    match a with
    | .unbound | .func _ | .none | .int _ | .str _ | .wide _ | .bool _ | .tuple _ | .dict _ | .list _ | .bi .. =>
      if (← rdDict d).fwd.isSome then setattr o n v
      else putAttr cr d n v
    | a@(.obj (.cls ar) _ _) => match ← mroStr ar setNm.h setNm.s with
      | s@(.func _) => discard <| call s #[a, o, v]; held a; held v
      | _ => setattr o n v
    | _ => setattr o n v
  | _ => setattr o n v

/-- The bytecode that a code object stands for, as something to run. -/
initialize codedHook : Cell (Code → BaseIO Code) ← mkCell fun c => pure c
/-- Lines, jumps and instructions are those of the bytecode: that is what runs for trace functions and monitoring tools. -/
@[noinline] def traced (c : Code) : BaseIO Code := do
  if c.info.coded || (← tracedFrame.get).isSome then return c
  if !c.info.tracer then if (← traceFn.get) matches .none then if !(← Mon.watched c) then return c
  (← codedHook.get) c
/-- What a new function runs: its bytecode if somebody looks at the instructions it is specialized to. -/
@[noinline] def observed (c : Code) : BaseIO Code := do
  if (← Compile.observing.get) == 0 then return c
  if c.info.coded || !(← Compile.observes c.info) then return c
  (← codedHook.get) c
/-- What runs of `c`, itself or what `traced` or `observed` made of it, with the globals `g`. -/
def codedFor (g : U) (c : Code) : BaseIO Code := do if ← readsOdd g then (← codedHook.get) c else return c
/-- The same as `observed` for a function with the globals `g`. -/
def observedIn (c : Code) (g : U) : BaseIO Code := do codedFor g (← observed c)
/-- A new function. Those who watch functions are told while it has no defaults and no annotations yet, as in CPython. -/
def newFunc (d : FuncData) : BaseIO Value := do
  if (← funcWatch.get).isNone then return .func (← mkU d) else watched d
where
  @[noinline] watched (d : FuncData) : BaseIO Value := do
    let r ← mkU { d with defaults := #[], noDefaults := false, kwDefaults := .none, ann := .none }
    tellFunc 0 (.func r) .unbound
    (r.ref FuncData).modify ({ · with defaults := d.defaults, noDefaults := d.noDefaults, kwDefaults := d.kwDefaults, ann := d.ann })
    return .func r
/-- The last number given to a code object or to a changed function (`_Py_next_func_version`). -/
initialize lastFuncTag : Cell Nat ← mkCell 0
def nextFuncTag : BaseIO Nat := lastFuncTag.modifyGet fun n => (n + 1, n + 1)

/-- Frame slots with fresh cells for captured variables, then the captured cells. -/
def mkLocals (i : CodeInfo) (args : Array Value) (caps : Array Value) : BaseIO (Array Value) := do
  let mut a := padArr args (i.slotNames.size + 2)
  if i.cells.isEmpty && i.caps.isEmpty then return a
  for c in i.cells do a := a.set! c (.cell (← mkU a[c]!))
  for h : k in [0:i.caps.size] do a := a.set! i.caps[k].2 caps[k]!
  return a

/-- The variable `__classdict__` of the body of a class: what the scopes of annotations in it look names up in. It is the namespace of the body, until `type.__new__`
puts there the dict of the new class. The bytecode of a body has it too, but makes it by itself. -/
def classdictOf (fr : Frame) : BaseIO (Option U) := do
  let i := fr.code.info
  if i.cells.size ≤ (if i.hasClass then 1 else 0) || i.coded || i.useNs then return none
  let some k := i.slotNames.findIdx? (· == "__classdict__") | return none
  let some (.cell u) := (← fr.locals.get)[k]? | return none
  if (← (u.ref Value).get) matches .unbound then
    (u.ref Value).set (if fr.nsObj matches .unbound then .dict (fr.ns.getD fr.globals) else fr.nsObj)
  return some u

/-- What the built-in names `b` and the globals `g`, given as an object, are in a frame or a function: `b` itself where it is a plain dict, or that of a module, and `g` no dict of a subclass. -/
def namesFrom (b g : Value) : BaseIO U := do
  let b ← match b with
    | .module d => pure (.dict d)
    | .obj c d _ => pure (if ← isSubclassRaw c moduleT then .dict d else b)
    | _ => pure b
  if (subDict? g).isNone then if let .dict d := b then return d
  standFor b g
def builtinsNm : Nm := "__builtins__"
/-- Built-in names for code that runs in `globals`, given as `obj`, and for a function made with these (`_PyEval_BuiltinsFromGlobals`): any object that stands there under `__builtins__`, asked only when a name is
looked up; else the names of the frame that runs. -/
def builtinsFor (globals : U) (obj : Value := .unbound) : M U := do
  let b ← match ← askStr globals builtinsNm with
    | .unbound => match ← curFrame.get with | some f => builtinsOf f.builtins | none => pure (.dict builtinsD)
    | v => pure v
  namesFrom b (if (subDict? obj).isSome then obj else .unbound)
/-- The same for a function that code running in `fr` makes: its globals are those of the frame, and mostly the built-in names too. -/
def builtinsIn (fr : @& Frame) : M U := do
  match ← dictStr fr.globals builtinsNm.h builtinsNm.s with
  | .unbound => return fr.builtins
  | .module d | .dict d => if d.addr == fr.builtins.addr then return fr.builtins else others fr
  | _ => others fr
where
  @[noinline] others (fr : @& Frame) : M U := do
    let g := match ← standsFor fr.builtins with | some (_, g) => g | none => .unbound
    match ← askStr fr.globals builtinsNm with
    | .unbound => return fr.builtins
    | b => namesFrom b g

-- ============================================================
-- Arguments
-- ============================================================

def plural (n : Nat) (s : String) : String := if n == 1 then s else s ++ "s"
def joinNames (l : List String) : String :=
  let q := l.map fun n => s!"'{n}'"
  match q.reverse with
  | [a, b] => s!"{b} and {a}"
  | a :: r@(_ :: _ :: _) => ", ".intercalate r.reverse ++ ", and " ++ a
  | _ => ", ".intercalate q

def unexpectedKw {α : Type} (fd : FuncData) (kw : Kw) (k : String) : M α := do
  let i := fd.code.info
  let mut po := []
  for p in i.params.extract 0 i.nposonly do
    for (k, _) in kw do
      if ← (match ← argKey k with | .str s | .wide s => return s == p | key => eqv (mkText p) key : M Bool) then po := po ++ [k]
  if !po.isEmpty then
    typeError s!"{fd.qual}() got some positional-only arguments passed as keyword arguments: '{", ".intercalate po}'"
  typeError s!"{fd.qual}() got an unexpected keyword argument '{← strV (← argKey k)}'"

partial def paramIdx (ps : @& Array String) (k : @& String) (j : Nat) : Nat :=
  if h : j < ps.size then if ps[j] == k then j else paramIdx ps k (j + 1) else j

/-- `paramIdx` for the text `k` that may stand for a key of a class derived from `str`: this one is compared with the parameters from `j` to `n`. -/
@[noinline] def paramAsk (ps : Array String) (k : String) (j n : Nat) : M Nat := do
  match ← argKey k with
  | .str _ | .wide _ => return paramIdx ps k 0
  | key =>
    for h : q in [j:n] do if ← eqv key (mkText (ps[q]?.getD "")) then return q
    return n

/-- Put keyword arguments, from the `j`th, in the slots `a` of their parameters, the others in `extra`. With `own` some may have been keys that
are no plain texts (`ownNames`). -/
partial def placeKw (fd : @& FuncData) (i : @& CodeInfo) (kw : @& Kw) (own : Bool) (j : Nat) (a : Array Value) (extra : Dict) : M (Array Value × Dict) := do
  if h : j < kw.size then
    let (k, v) := kw[j]
    let q ← if own then paramAsk i.params k i.nposonly (i.npos + i.nkw) else pure (paramIdx i.params k 0)
    if q ≥ i.nposonly && q < i.npos + i.nkw then
      if !(a[q]! matches .unbound) then typeError s!"{fd.qual}() got multiple values for argument '{← strV (← argKey k)}'"
      placeKw fd i kw own (j + 1) (a.set! q v) extra
    else if i.hasKw then
      if own then placeKw fd i kw own (j + 1) a (← dictSet extra (← argKey k) v)
      else placeKw fd i kw own (j + 1) a (extra.setStr (.plain k) v)
    else unexpectedKw fd kw k
  else return (a, extra)

/-- Default values of the parameters from `j` to `n`; those of `d` stand for the parameters from `first`. -/
partial def fillDefaults (d : @& Array Value) (first n j : Nat) (a : Array Value) : Array Value :=
  if j < n then
    fillDefaults d first n (j + 1) (if j ≥ first && (a[j]! matches .unbound) then a.set! j (d[j - first]?.getD .unbound) else a)
  else a
/-- `a`, which has the first `j` parameters, with the default values of those up to `n`; `j ≥ first`. -/
def pushDefaults (d : @& Array Value) (first n j : Nat) (a : Array Value) : Array Value :=
  if j < n then pushDefaults d first n (j + 1) (a.push (d[j - first]?.getD .unbound)) else a
termination_by n - j
/-- The default value of the parameter `s` where it usually is: its place among the keyword-only parameters is `c`. `unbound`: to be looked for. -/
@[inline] def kwDefaultAt (d : @& Dict) (s : @& String) (c : Nat) : Value :=
  match d.ks[c]? with
  | some (.str t) | some (.wide t) => if t == s then (d.vals[c]?.getD .unbound) else .unbound
  | _ => .unbound
/-- A parameter remains `unbound` without a default value, and is `dummy` when a key of `__kwdefaults__` must be asked. -/
partial def fillKwDefaults (d : @& Dict) (ps : @& Array String) (first n j : Nat) (a : Array Value) : Array Value :=
  if j < n then
    fillKwDefaults d ps first n (j + 1) <| if a[j]! matches .unbound then
      let s := ps[j]!
      let v := kwDefaultAt d s (j - first)
      if !(v matches .unbound) then a.set! j v else
      let i := d.findStrU (hashStr s) s
      if i < Dict.unsure then a.set! j (d.valAt i) else if i == Dict.nowhere then a else a.set! j .dummy
    else a
  else a
def askKwDefaults (d : Dict) (ps : Array String) (n j : Nat) (a : Array Value) : M (Array Value) := do
  let mut a := a
  for k in [j:n] do if a[k]! matches .dummy then a := a.set! k ((← d.ask ps[k]!).getD .unbound)
  return a
partial def anyUnbound (a : @& Array Value) (n j : Nat) : Bool := j < n && ((a[j]! matches .unbound) || anyUnbound a n (j + 1))
/-- The same for those that `fillKwDefaults` leaves. -/
partial def anyLeft (a : @& Array Value) (n j : Nat) : Bool := j < n && ((a[j]! matches .unbound | .dummy) || anyLeft a n (j + 1))

def tooMany (fd : FuncData) (size : Nat) (a : Array Value) : M Unit := do
  let i := fd.code.info
  let lo := i.npos - fd.defaults.size
  let given := ((a.extract i.npos (i.npos + i.nkw)).filter fun v => !(v matches .unbound)).size
  let sig := if fd.defaults.isEmpty then s!"{i.npos} positional {plural i.npos "argument"}" else s!"from {lo} to {i.npos} positional arguments"
  let more := if given > 0 then s!" positional {plural size "argument"} (and {given} keyword-only {plural given "argument"})" else ""
  typeError s!"{fd.qual}() takes {sig} but {size}{more} {if size == 1 && given == 0 then "was" else "were"} given"

def missingArgs (fd : FuncData) (a : Array Value) (lo n : Nat) (what : String) : M Unit := do
  let ps := fd.code.info.params
  let missing := (List.range (n - lo)).filterMap fun j => if a[lo + j]! matches .unbound then some ps[lo + j]! else none
  typeError s!"{fd.qual}() missing {missing.length} required {what} {plural missing.length "argument"}: {joinNames missing}"

/-- Match arguments to parameters. -/
def bindArgs (fd : @& FuncData) (args : Array Value) (kw : Kw) : M (Array Value) := do
  let i := fd.code.info
  if kw.isEmpty && args.size == i.npos && i.nkw == 0 && !i.hasVar && !i.hasKw then return args
  let size := args.size
  let first := i.npos - fd.defaults.size
  -- the usual call that leaves out arguments
  if kw.isEmpty && i.nkw == 0 && !i.hasVar && !i.hasKw && size < i.npos && size ≥ first then return pushDefaults fd.defaults first i.npos size args
  let var := if i.hasVar && size > i.npos then args.extract i.npos size else #[]
  let n := i.npos + i.nkw
  let a := padArr (if size > i.npos then args.shrink i.npos else args) n
  let (a, extra) ← if kw.isEmpty then pure (a, Dict.empty) else do
    let r ← placeKw fd i kw (← anyOwn.get) 0 a Dict.empty
    -- only the variables hold the arguments now; without this the array would live as long as the call
    letGo kw
    pure r
  if size > i.npos && !i.hasVar then tooMany fd size a
  let a := fillDefaults fd.defaults first i.npos size a
  if anyUnbound a i.npos size then missingArgs fd a 0 i.npos "positional"
  let a ← if i.nkw > 0 && anyUnbound a n i.npos then do
      let kd ← match fd.kwDefaults with | .dict r => rdDict r | _ => pure Dict.empty
      let a := fillKwDefaults kd i.params i.npos n i.npos a
      if !anyLeft a n i.npos then pure a else do
        let a ← askKwDefaults kd i.params n i.npos a
        if anyUnbound a n i.npos then missingArgs fd a i.npos n "keyword-only"
        pure a
    else pure a
  let a := if i.hasVar then a.push (.tuple var) else a
  if i.hasKw then return a.push (← newDict extra) else return a

-- ============================================================
-- Exceptions and context managers
-- ============================================================

/-- Instantiate a raised class; reject non-exceptions. -/
def toExc (v : Value) (what : String := "exceptions must derive from BaseException") : M Value := do
  match v with
  | .cls _ =>
    if !(← isSubclassRaw v baseExcT) then typeError what
    let e ← call v #[]
    if !(← isSubclassRaw (typeOf e) baseExcT) then
      typeError s!"calling {← reprV v} should have returned an instance of BaseException, not {← reprV (← typeOfM e)}"
    return e
  | .obj c _ _ => if ← isSubclassRaw c baseExcT then return v else typeError what
  | _ => typeError what

/-- Does exception `e` match the evaluated `except` clause? -/
def excMatches (e t : Value) : M Bool := do
  if let .cls r := t then
    if let .obj (.cls k) _ (.exc _) := e then if k.addr == r.addr then return true
  check t
  go t
where
  bad {α : Type} : M α := typeError "catching classes that do not inherit from BaseException is not allowed"
  check (t : Value) : M Unit := do
    match t.prim with
    | .tuple ts => for t in ts do match t with
      | .cls _ => if !(← isSubclassRaw t baseExcT) then bad
      | _ => bad
    | .cls _ => if !(← isSubclassRaw t baseExcT) then bad
    | _ => bad
  go (t : Value) : M Bool := do
    match t.prim with
    | .tuple ts => ts.anyM go
    | _ => isSubclassRaw (typeOf e) t
  partial_fixpoint

def enterCtx (m : @& Value) : M (Value × Value) := do
  let some en ← special m "__enter__" | typeError s!"'{← typeName m}' object does not support the context manager protocol"
  let some ex ← special m "__exit__" | typeError s!"'{← typeName m}' object does not support the context manager protocol (missed __exit__ method)"
  -- the bound methods `__enter__` and `__exit__` hold it as well
  let m' ← oneMore m
  let r ← call en #[m]
  held m'
  return (r, ex)

/-- `__exit__` when nothing was raised. -/
def leaveCtx (m : @& Value) (ex : Value) : M Unit := do
  discard <| call ex #[m, .none, .none, .none]

/-- `truthy`, whose errors are at `p`. -/
@[inline] def truthyAt (p : Nat) (x : @& Value) : M Bool := do
  match x with
  | .bool b => return b
  | .obj .. | .cls _ => setPos p; truthy x
  | _ => truthy x

/-- Where a value that is only read stands: nothing else has set the position. -/
def readPos : E → Option Nat
  | .loc _ _ p | .glob _ p | .name _ _ p => some p
  | .line _ _ e => readPos e
  | _ => none

/-- `truthy` of the value `x` of a test `e`. -/
@[noinline] def truthyOf (e : @& E) (x : @& Value) : M Bool := do
  if let some p := readPos e then setPos p
  truthy x

/-- `truthy` of the left side of `and` and `or` (at `p`), whose copy stays on the stack. -/
@[inline] def truthTwice (p : Nat) (x : @& Value) : M Bool := do
  match x with
  | .bool b => return b
  | .cls _ => setPos p; truthy x
  | .obj .. =>
    setPos p
    let x' ← oneMore x
    let r ← truthy x
    held x'
    return r
  | _ => truthy x

def excTb (e : Value) : BaseIO Value := do
  match e.prim with | .exc r => return (← rdExc r).tb | _ => return .none

/-- Run `__exit__` for exception `e`; true if it is swallowed. -/
def exitCtx (fr : Frame) (p : Nat) (m : @& Value) (ex e : Value) : M Bool := do
  caughtAt fr e
  if ← attending then runPending
  traceIn fr p
  let saved ← curExc.get
  curExc.set e
  setPos p
  try
    let r ← truthy (← call ex #[m, typeOf e, e, ← excTb e])
    curExc.set saved
    return r
  catch e2 =>
    caughtAt fr e2
    curExc.set saved
    rethrow e2

inductive Step where
  | yield (v : Value) (stack : List K) (target : Option T) (sub : Option Value)
  | done (r : Except Value Value)
instance : Inhabited Step := ⟨.done (.ok .none)⟩

/-- `types.coroutine` generators are awaitable. -/
def isIterCoro (r : U) : BaseIO Bool := return (← (r.ref GenState).get).frame.code.info.flags &&& 0x100 != 0

/-- Iterator driving an awaited object. -/
def awaitIter (v : Value) : M Value := do
  match v with
  | .gen 1 r =>
    if (← (r.ref GenState).get).sub.isSome then raise "RuntimeError" "coroutine is being awaited already"
    return v
  | .iter "coroutine_wrapper" _ | .iter "async_generator_asend" _ | .iter "async_generator_athrow" _ | .iter "anext_awaitable" _ => return v
  | .gen 0 r => if ← isIterCoro r then return v
  | _ => pure ()
  match ← special v "__await__" with
  | some f =>
    let r ← call f #[v]
    held v
    match r with
    | .gen 1 _ => typeError "__await__() returned a coroutine"
    | .gen 0 g => if ← isIterCoro g then typeError "__await__() returned a coroutine" else return r
    | .iter .. => return r
    | _ =>
      if (← lookupMro (← typeOfM r) "__next__").isNone then typeError s!"__await__() returned non-iterator of type '{← typeName r}'"
      return r
  | none => typeError s!"object {← typeName v} can't be used in 'await' expression"

@[inline] def setStatus (r : U) (f : GenState → GenState) : BaseIO Unit := (r.ref GenState).modify f

/-- Exception described by the arguments of `throw`. -/
def excOfArgs (a : Array Value) (warn : Bool := true) : M Value := do
  let opt (i : Nat) : Value := match a[i]? with | none | some .unbound => .none | some v => v
  let tb := opt 3
  if !(tb matches .none) && !isCls (typeOf tb) tracebackT then typeError "throw() third argument must be a traceback object"
  if a.size > 2 && warn then issue "DeprecationWarning" "the (type, exc, tb) signature of throw() is deprecated, use the single-arg signature instead."
  let t := a[1]!
  let v := opt 2
  let e ← match t with
    | .cls _ => do
      if !(← isSubclassRaw t baseExcT) then typeError s!"exceptions must be classes or instances deriving from BaseException, not {← typeName t}"
      -- a failure here is what gets thrown into the generator
      try
        let r ← match v with
          | .none => call t #[]
          | v => if ← isInstance v t then pure v else match v with | .tuple xs => call t xs | v => call t #[v]
        if !(← isSubclassRaw (typeOf r) baseExcT) then
          typeError s!"calling {← reprV t} should have returned an instance of BaseException, not {← reprV (← typeOfM r)}"
        pure r
      catch e => pure e
    | _ => do
      if !(← isSubclassRaw (← typeOfM t) baseExcT) then typeError s!"exceptions must be classes or instances deriving from BaseException, not {← typeName t}"
      if !(v matches .none) then typeError "instance exception may not have a separate value"
      pure t
  if !(tb matches .none) then if let .exc r := e.prim then modExc r ({ · with tb })
  return e

/-- Close a generator: `GeneratorExit` is raised where it stopped. -/
partial def closeGen (kind : Nat) (r : U) : M Unit := do
  let st ← (r.ref GenState).get
  match st.status with
  | .done => return
  | .created =>
    if let some o := st.owner then disarm o
    setStatus r ({ · with status := .done, stack := [], owner := none })
  | _ =>
    let e ← mkExc (excT "GeneratorExit") #[]
    -- raised by the caller, unlike what `throw` is given
    setContext e (← curExc.get)
    let r ← try Except.ok <$> (← genHook.get) r (.error e) catch x => pure (.error x)
    match r with
    | .ok none => return
    | .ok (some _) =>
      let e ← mkExc (excT "RuntimeError") #[mkText s!"{if kind == 0 then "generator" else if kind == 1 then "coroutine" else "async generator"} ignored GeneratorExit"]
      setContext e (← curExc.get)
      throw e
    | .error x =>
      if (← isExc x "GeneratorExit") || (← isExc x "StopIteration") || (kind == 2 && (← isExc x "StopAsyncIteration")) then letEnd x; return
      throw x

/-- Resume a delegate of `yield from`/`await`.
`direct`: a call of its `throw` method, which passes `GeneratorExit` on like other exceptions. -/
partial def stepSub (it : Value) (inp : Except Value Value) (direct : Bool := false) : M (Value ⊕ Value) := do
  if let .error e := inp then
    if !direct && (← isExc e "GeneratorExit") then
      match it with
      | .gen k r => closeGen k r
      | .iter "anext_awaitable" r => discard <| anextStep r inp; throw e
      | .iter _ r => match ← (r.ref Iter).get with
        | .agen .. => discard <| agenStep r inp; throw e
        | _ => pure ()
      | _ =>
        let c ← try tryAttr it "close" catch x => do (← unraisableHook.get) x "Exception ignored in: " it; pure none
        if let some c := c then discard <| call c #[]
      throw e
  match it with
  | .gen _ r =>
    match ← (← genHook.get) r inp with
    | some y => return .inl y
    | none => return .inr (← (r.ref GenState).get).ret
  | .iter "anext_awaitable" r => anextStep r inp direct
  | .iter _ r =>
    match ← (r.ref Iter).get with
    | .agen .. => agenStep r inp
    | .coro g => stepSub g inp
    | _ => match inp with
      | .ok .none =>
        try match ← iterNext? it with
          | some y => return .inl y
          | none => return .inr .none
        catch e => if ← isExc e "StopIteration" then return .inr (← excField e "value") else throw e
      | .ok _ => attrError s!"'{← typeName it}' object has no attribute 'send'"
      | .error e => throw e
  | _ =>
    try
      match inp with
      | .ok .none => match ← special it "__next__" with
        | some f => return .inl (← call f #[it])
        | none => match ← tryAttr it "send" with
          | some f => return .inl (← call f #[.none])
          | none => typeError s!"'{← typeName it}' object is not an iterator"
      | .ok v => return .inl (← callMeth it "send" #[v])
      | .error e =>
        match ← tryAttr it "throw" with
        | some t => return .inl (← call t #[e])
        | none => throw e
    catch e =>
      if ← isExc e "StopIteration" then return .inr (← excField e "value")
      throw e
where
  /-- One step of what `anext(it, default)` returns. -/
  anextStep (r : U) (inp : Except Value Value) (direct : Bool := false) : M (Value ⊕ Value) := do
    let .agen v mode d ← (r.ref Iter).get | return .inr .none
    let it ← if mode == 0 then awaitIter v else pure v
    (r.ref Iter).set (.agen it 1 d)
    try stepSub it inp direct catch e => if ← isExc e "StopAsyncIteration" then return .inr d else throw e
  /-- One step of an awaitable made by an async generator. Modes: 0 send, 1 throw, 2 close before the
  first step; 3 (send, throw) and 4 (close) afterwards; 5, 6 finished. -/
  agenStep (r : U) (inp : Except Value Value) : M (Value ⊕ Value) := do
    let .agen (.gen k g) mode v ← (r.ref Iter).get | return .inr .none
    let put (m : Nat) (v : Value := .none) : BaseIO Unit := (r.ref Iter).set (.agen (.gen k g) m v)
    let closing := mode == 2 || mode == 4 || mode == 6
    if mode ≥ 5 then
      raise "RuntimeError" s!"cannot reuse already awaited {if mode == 5 && v matches .none then "__anext__()/asend()" else "aclose()/athrow()"}"
    let over := if mode == 0 || mode == 3 && v matches .none then 5 else 6
    let first ← if mode ≥ 3 then pure inp else
      let st ← (g.ref GenState).get
      if st.running then
        put over (if over == 5 then .none else .bool true)
        raise "RuntimeError" s!"{if mode == 0 then "anext()" else if mode == 1 then "athrow()" else "aclose()"}: asynchronous generator is already running"
      if mode != 0 && inp matches .ok _ then
        if st.status matches .done then
          put 6 (.bool true)
          return .inr .none
        if st.closed then
          put 6 (.bool true)
          throw (← mkExc (excT "StopAsyncIteration") #[])
        if let .ok x := inp then
          if !(x matches .none) then raise "RuntimeError" "can't send non-None value to a just-started coroutine"
        if mode == 2 then setStatus g ({ · with closed := true })
      setStatus g ({ · with running := true })
      match mode, inp with
      | 0, .ok .none => pure (.ok v)
      | 1, .ok _ => do
        let .tuple xs := v | throw v
        try pure (.error (← excOfArgs (#[.none] ++ xs) false))
        catch e =>
          put 6 (.bool true)
          setStatus g ({ · with running := false })
          throw e
      | 2, .ok _ => do pure (.error (← mkExc (excT "GeneratorExit") #[]))
      | _, i => pure i
    let tag := if over == 5 then Value.none else .bool true
    put (if closing then 4 else 3) tag
    let finish : BaseIO Unit := do put over tag; setStatus g ({ · with running := false })
    try
      match ← (← genHook.get) g first with
      | some y =>
        -- values coming from an awaited delegate are passed on, `yield` ends the step
        if (← (g.ref GenState).get).sub.isSome then return .inl y
        finish
        if closing then raise "RuntimeError" "async generator ignored GeneratorExit"
        return .inr y
      | none =>
        finish
        setStatus g ({ · with closed := true })
        if closing then return .inr .none else throw (← mkExc (excT "StopAsyncIteration") #[])
    catch e =>
      finish
      if (← isExc e "GeneratorExit") || (← isExc e "StopAsyncIteration") then
        setStatus g ({ · with closed := true })
        if closing then return .inr .none
      throw e

@[noinline] partial def endMore (e : Ended) : BaseIO Unit := do
  runPending
  if let .more fr := e then
    let e ← dropFrame fr
    if !(e matches .clean) then endMore e
/-- The end of a frame: what only its variables held is released and finalized, one after the other. -/
@[inline] def endFrame (fr : Frame) : BaseIO Unit := do
  match ← dropFrame fr with
  | .clean => pure ()
  | e => endMore e

/-- After `runBody`: finalize what only the variables held, before the caller goes on with `v`. -/
@[inline] def finished (fr : Frame) (v : Value) : M Value := do
  endFrame fr
  return v

def deadFrame (fr : Frame) : BaseIO Frame := return { fr with locals := ← mkCell (Array.replicate (fr.code.info.slotNames.size + 2) .unbound), back := none }

/-- Must something run if a generator suspended here is dropped? -/
def needsClose (stack : List K) : Bool := stack.any fun
  | .with_ .. | .try_ .. | .fin _ | .code _ _ true => true
  -- the name goes when the handler is left: the exception holds the frame that holds it
  | .handler _ (some _) | .star (name := some _) .. => true
  | _ => false

/-- Does an object that the generator delegates to have to hear of it? A dropped generator calls its `close`. Generators see to that themselves. -/
def hears (sub : @& Option Value) : Bool := sub matches some (.obj ..)

/-- Is no exception handled in a generator suspended with this stack? -/
def calm (stack : @& List K) : Bool := stack.all fun
  | .handler .. | .star .. | .code .. | .after _ => false
  | _ => true

/-- Keep what is needed to finish a suspended generator that is dropped. -/
@[noinline] def keepOwner (r : @& U) (kind : Nat) : BaseIO Unit := do
  let own ← mkOwner (← mkU (Value.gen kind (← mkU { ← (r.ref GenState).get with guard := none, owner := none })))
  (r.ref GenState).modify ({ · with owner := some own })

/-- Where `break` or `continue` leads, if nothing has to be done on the way. -/
def leave (f : @& Flow) (ks : @& List K) : Option (List K) :=
  match f, ks with
  | .brk, .block .. :: ks | .cont, .block .. :: ks => leave f ks
  | .brk, .loop .. :: ks | .brk, .for_ .. :: ks => some ks
  | .cont, .loop .. :: _ | .cont, .for_ .. :: _ => some ks
  | _, _ => none

/-- Is it executed at once in a generator? The others are taken apart by `genStep`. -/
def S.whole (s : @& S) : Bool :=
  match s with
  | .run _ | .yield_ .. | .yieldFrom .. => false
  | .ite _ a b | .loop _ a b | .for_ _ _ _ a b => !a.susp && !b.susp
  | .with_ _ _ _ b => !b.susp
  | .try_ b hs e f _ => !(b.susp || e.susp || f.susp || hs.any fun (.mk _ _ _ b) => b.susp)
  | .match_ _ cs => !cs.any fun (.mk _ _ _ b) => b.susp
  | _ => true

/-- Whether `match` takes an object for a sequence (1) or a mapping (2). -/
def isSeqMap (v : Value) (k : Nat) : M Bool := do
  match v with
  | .obj (.cls c) _ _ => return (← rdCls c).seqMap == k
  | _ => return false

/-- Further work before a statement when `attention` is set: signal handlers, thread switches. When the allocator has found nothing more, garbage may hold
what it needed: a collection comes before `MemoryError`, which is not raised if all that is kept aside could be taken again. That is a part of the limit, which
the program must use up before the next of these collections. In a thread that begins or ends it stays due (`onlyThreading`). -/
initialize attendHook : Cell (M Unit) ← mkCell do
  if (← keepAside 10) == 0 then return
  if ← onlyThreading then return ← alert
  if (← keepAside 2) != 0 then
    if ← gcEnabled.get then discard <| collect 2 false
    -- without the collector too: what was lacking may have been given back by what ended since
    if (← keepAside 9) != 0 then return
    outOfMemory
initialize discard <| keepAside 0

/-- A statement changed a variable. -/
@[noinline] def seenLoc (fr : @& Frame) (i : Nat) : M Unit := do memSee (← rawLoc fr i)
/-- Within a statement that got the value `v`. -/
def attendOf (v : Value) : M Unit := do
  memSee v
  (← attendHook.get)

/-- Issued before the next statement when `attention` is set. `leaving`: before the `__exit__` of a `with` whose body ended well. A signal is not answered there, nor
is the turn given: what the handler raises would leave the object entered for ever (a lock taken), and CPython looks at signals in the body or after `__exit__`. -/
def attend (fr : Frame) (p : Nat) (again : Bool := false) (onlyTrace : Bool := false) (leaving : Bool := false) : M Unit := do
  if ← onlyRefs then
    -- most often an object of an extension module, whose class is no business of ours
    freeRefs
    if !(← attending) then return
  owed.set false
  runPending
  -- what is left out is for the next statement
  if leaving then alert else (← attendHook.get)
  if ← tracing.get then
    traceLine fr p again onlyTrace
    if let some e ← traceErr.get then traceErr.set none; throw e

/-- `attend` where no jump is possible. -/
def attendIn (fr : Frame) (p : Nat) : M Unit := do
  attend fr p
  traceIn fr p
/-- `attend`, then the line a trace function wants to go to. -/
def attendJ (fr : Frame) (p : Nat) (again : Bool := false) (leaving : Bool := false) : M (Option Nat) := do
  -- back to the start of a loop
  if again then
    if ← tracing.get then if !fr.code.info.coded then if !(← Mon.wants Mon.jump) then if ← Mon.wants Mon.branch then
      if let some none ← monUnit fr Mon.jump p then modDict (← frameDict fr) (·.setStr "$turn" (.bool true))
    monTo fr Mon.jump p
  attend fr p again (leaving := leaving)
  -- the functions called by the trace function itself go on normally
  if (← jumpTo.get).isNone || (← tracedFrame.get).isSome then return none
  let j ← jumpTo.get
  if j.isSome then
    jumpTo.set none
    -- the line gone to is not told
    modDict (← frameDict fr) (·.setStr "$line" (.int (j.getD 0)))
  return j

/-- The control stack at the statement of `b` that begins at `line`, on top of `ks`. -/
partial def stackTo (b : Block) (line : Nat) (ks : List K) : Option (List K) := Id.run do
  let .mk ss ps _ := b
  for h : i in [0:ss.size] do
    if posLine ps[i]! == line then return some (.block b i :: ks)
    let rest := K.block b (i + 1) :: ks
    let r := match ss[i] with
      | .ite _ x y => (stackTo x line rest).orElse fun _ => stackTo y line rest
      | .loop c x y => (stackTo x line (.loop ps[i]! c x y false :: rest)).orElse fun _ => stackTo y line rest
      | .for_ _ _ _ _ y => stackTo y line rest
      | .try_ x hs y f star =>
        let fin := if f.size == 0 then rest else .fin f :: rest
        ((stackTo x line (.try_ hs y f star :: rest)).orElse fun _ => stackTo y line fin).orElse fun _ => stackTo f line rest
      | .match_ _ cs => cs.findSome? fun (.mk _ _ _ x) => stackTo x line rest
      | _ => none
    if r.isSome then return r
  return none

/-- `module.name()` of a callable, for messages. -/
def funcStr (f : Value) : M String := do
  match ← tryAttr f "__qualname__" with
  | some (.str q) | some (.wide q) => match ← tryAttr f "__module__" with
    | some (.str m) | some (.wide m) => return if m == "builtins" then q ++ "()" else m ++ "." ++ q ++ "()"
    | _ => return q ++ "()"
  | _ => strV f

/-- What the method `keys` of `v` gives, called `name` (`PyMapping_Keys`). -/
def keysOf (v keys : Value) (name : String := "keys") : M (Array Value) := do
  let ks ← call keys #[]
  fastOr ks (return s!"{← typeName v}.{name}() returned a non-iterable (type {← typeName ks})")
/-- Is this method the one of the built-in class? -/
def isStock (v : Value) (name : String) : M Bool := do
  let .obj c _ _ := v | return true
  let f ← lookupMro c name
  return f matches some (.bi ..)
/-- The dict whose items CPython reads directly for `v`: it iterates as `dict` does, whatever else its class redefines. The iterator of an `OrderedDict`
is another one: there, the methods that a class redefines are asked, and keys whose hash may have changed are looked up. -/
def plainDict? (v : Value) : M (Option U) := do
  match v with
  | .dict r => return some r
  | .obj _ _ (.dict r) =>
    if !(← isStock v "__iter__") then return none
    let d ← rdDict r
    if d.slots.size > 0 then
      if !d.allKeys fixedHash then return none
      if !(← isStock v "keys") then return none
      if !(← isStock v "__getitem__") then return none
    return some r
  | _ => return none
/-- Items of a mapping, `none` if it is not one. -/
def mapItems? (v : Value) : M (Option (Array (Value × Value))) := do
  if let some r ← plainDict? v then return some (← rdDict r).items
  match ← tryAttr v "keys" with
  | some k => return some (← (← keysOf v k).mapM fun k => return (k, ← getitem v k))
  | none => return none
def mapItems (v : Value) : M (Array (Value × Value)) := do
  match ← mapItems? v with
  | some a => return a
  | none => typeError s!"'{← typeName v}' object is not a mapping"

/-- `dict_update_arg`: what `update` and `|=` put into a dict; for `DICT_UPDATE`, something that is not a mapping is refused (`onlyMap`). -/
def dictUpdate (r : U) (v : Value) (onlyMap : Bool := false) : M Unit := do
  let merge (s : U) : M Unit := do
    if s.addr == r.addr then return
    let size := (← rdDict s).size
    let n := (← rdDict s).live
    let d ← rdDict r
    if d.live == 0 && n == size && d.fwd.isNone && d.slots.isEmpty then
      if n == 0 then return
      -- those who watch the dict are told of each item of an `OrderedDict`, which CPython does not copy
      if ← if (← rdDict s).slots.isEmpty then pure true else (·.isNone) <$> dictWatch.get then
        tellDict r v
        let c := (← rdDict s).copy
        return ← modDict r fun d => { c with guard := d.guard }
    discard <| allEntries s true fun e => do dictSetH r e.h e.k e.v; return true
    Dict.shareIn r
  if let some s ← plainDict? v then return ← merge s
  if let some ks ← tryAttr v "keys" then
    for k in ← keysOf v ks do dictSetR r k (← getitem v k)
  else
    if onlyMap then typeError s!"'{← typeName v}' object is not a mapping"
    let it ← getIter v
    let mut i := 0
    repeat do
      let some p ← next? it | break
      let kv ← match p with
        | .tuple a => pure a
        | _ => try fastArr p catch e =>
          if ← isExc e "TypeError" then typeError s!"cannot convert dictionary update sequence element #{i} to a sequence" else throw e
      if kv.size != 2 then valueError s!"dictionary update sequence element #{i} has length {kv.size}; 2 is required"
      dictSetR r kv[0]! kv[1]!
      i := i + 1

/-- Is the object iterable at all? One whose class has `None` for `__iter__` gets its message from `getIter`. -/
def iterable (v : Value) : M Bool := do
  match v with
  | .obj .. | .cls _ | .module _ =>
    if (← special v "__iter__").isSome then return true
    if (← special v "__getitem__").isSome then return true
    isNoneSlot v "__iter__"
  | .int _ | .none | .float _ | .bool _ | .func _ | .bi .. | .meth .. | .complex .. | .ellipsis | .notImpl | .slice .. | .super .. | .gen 1 _ | .gen 2 _ => return false
  | _ => return true

/-- The `n` items of `v`, or at least `n` items: `first` before the name with a star, which stands for a list made of the iterator, then the others. -/
def unpack (v : Value) (n : Nat) (more : Bool) (first : Nat := 0) : M (Array Value) := do
  let few {α : Type} (k : Nat) : M α := valueError s!"not enough values to unpack (expected {if more then "at least " else ""}{n}, got {k})"
  let known (a : Array Value) : M (Array Value) := do
    if a.size < n then few a.size
    if !more && a.size > n then valueError s!"too many values to unpack (expected {n})"
    return a
  match v with
  | .tuple a => known a
  | .list r => known (← rdList r)
  | _ =>
    if !(← iterable v) then typeError s!"cannot unpack non-iterable {← typeName v} object"
    let mut it ← getIter v
    let mut out := #[]
    repeat do
      if more && out.size == first then
        it ← getIter it
        discard <| askLength it
      if !more && out.size == n then
        if (← next? it).isSome then valueError s!"too many values to unpack (expected {n})"
        break
      match ← next? it with
      | some x => out := out.push x
      | none => if out.size < n then few out.size else break
    return out

/-- In-place operator. -/
def augment (op : BinOp) (a b : @& Value) : M Value := do
  -- the number protocol of the other operand comes before the sequence itself
  if let some r ← reflected then return r
  match op, a with
  | .add, .int m => if let .int n := b then return .int (m + n)
  | .add, .list r => do
    listExtend r b
    return a
  | .add, .bytearray r => if let some x ← bytesPlain? b then
      if x.size > 0 then noExports r; cellRoom r x.size
      (r.ref ByteArray).modify (· ++ x)
      return a
  | .mult, .list r => if let some n ← index? b then
      countOk b n
      sizeOk ((← rdList r).size * n.toNat) 8
      if n ≤ 0 then if (← rdList r).size > 0 then letEnd (.tuple (← (r.ref (Array Value)).modifyGet fun a => (a, #[])))
      if n > 0 then (r.ref (Array Value)).modify (repArr · n)
      return a
  | .mult, .bytearray r => if let some n ← index? b then
      countOk b n
      let size := (← (r.ref ByteArray).get).size
      sizeOk (size * n.toNat)
      if size * n.toNat == size then return a
      noExports r
      (r.ref ByteArray).modify (repBytes · n)
      return a
  | .bitOr, .dict r => do
    dictUpdate r b
    return a
  | _, .set r => if ← setInPlace op r b then return a
  | _, .obj .. =>
    if let some f ← special a (opNames op).2.2.1 then
      if op == .add || op == .mult then if ← seqMethod f then
        if let some r ← reflectedBy then return r
        if op == .mult then if (← index? b).isNone then typeError s!"can't multiply sequence by non-int of type '{← typeName b}'"
      match ← call f #[a, b] with
      | .notImpl => pure ()
      | r => return r
  | _, _ => pure ()
  binop op a b true
where
  reflected : M (Option Value) := do
    unless op == .add || op == .mult do return none
    unless a matches .list _ | .bytearray _ do return none
    reflectedBy
  reflectedBy : M (Option Value) := do
    unless b matches .obj .. do return none
    let some f ← special b (opNames op).2.1 | return none
    if ← seqMethod f then return none
    match ← call f #[b, a] with
    | .notImpl => return none
    | r => return some r

/-- `PySequence_Concat` and `PySequence_InPlaceConcat`: the function of the sequence, without the reflected method; the operator only between two sequences. -/
def seqConcat (inplace : Bool) (a b : Value) : M Value := do
  if let some r ← (← concatHook.get) inplace a b then return r
  let t ← typeOfM a
  -- the method, if it is the one of a sequence written in Lean
  let own (n : String) : M (Option Value) := do
    let some f ← lookupMro t n | return none
    return if ← seqMethod f then some f else none
  if inplace then if let some f ← own "__iadd__" then return ← call f #[a, b]
  if let some f ← own "__add__" then return ← call f #[a, b]
  let seq ← seqCheck.get
  if !((← seq a) && (← seq b)) then typeError s!"'{← typeName a}' object can't be concatenated"
  try if inplace then augment .add a b else binop .add a b
  catch e =>
    if a matches .range .. | .mview _ then typeError s!"'{← typeName a}' object can't be concatenated" else throw e

-- ============================================================
-- Exception groups
-- ============================================================

def isGroup (e : Value) : BaseIO Bool := isExc e "BaseExceptionGroup"

/-- The traceback, the cause, the context and the notes of a group, for a part of it. To set a cause, even none, hides the context (`PyException_SetCause`). -/
def copyMeta (src dst : Value) : M Unit := do
  if let some d ← excData? src then
    if let .exc r := dst.prim then modExc r fun x => { x with tb := d.tb, cause := d.cause, context := d.context, suppress := true }
  if let .obj _ a _ := src then
    if let some n := (← rdDict a).getStr? "__notes__" then
      -- anything but a sequence is left out
      if (n matches .list _ | .tuple _) then setattr dst "__notes__" (← mkList (← toArr n))

/-- Split an exception by a predicate into matching and other parts, `none` when empty. -/
partial def splitExc (e : Value) (f : Value → M Bool) : M (Value × Value) := do
  if ← f e then return (e, .none)
  if !(← isGroup e) then return (.none, e)
  let .tuple xs ← excField e "exceptions" | return (.none, e)
  let mut yes := #[]
  let mut no := #[]
  for x in xs do
    let (a, b) ← recurse " in exceptiongroup_split_recursive" (splitExc x f)
    if !(a matches .none) then yes := yes.push a
    if !(b matches .none) then no := no.push b
  let mk (xs : Array Value) : M Value := do
    if xs.isEmpty then return .none
    let g ← callMeth e "derive" #[← mkList xs]
    if !(← isGroup g) then typeError "derive must return an instance of BaseExceptionGroup"
    copyMeta e g
    return g
  return (← mk yes, ← mk no)

partial def excLeaves (e : Value) : M (Array Value) := do
  if !(← isGroup e) then return #[e]
  match ← excField e "exceptions" with
  | .tuple xs => return (← xs.mapM fun x => recurse " in collect_exception_group_leaf_ids" (excLeaves x)).flatten
  | _ => return #[]

/-- What an `except*` statement finally raises: `raised` by the clauses, and the unhandled rest. -/
def finishStar (orig rest : Value) (raised : Array Value) : M (Option Value) := do
  let all := if rest matches .none then raised else raised.push rest
  if all.isEmpty then return none
  if !(← isGroup orig) then return all[0]?
  let some od ← excData? orig | return none
  let notes (v : Value) : BaseIO (Option Value) := do match v with | .obj _ a _ => return (← rdDict a).getStr? "__notes__" | _ => return none
  let mut mine := #[]
  let mut other := #[]
  for x in all do
    let same ← match ← excData? x with
      | some d => do
        let sn ← match ← notes x, ← notes orig with
          | none, none => pure true
          | some (.list a), some (.list b) => do
            let a ← rdList a
            let b ← rdList b
            if a.size != b.size then pure false else (a.zip b).allM fun (x, y) => x.is y
          | _, _ => pure false
        pure (sn && (← d.tb.is od.tb) && (← d.cause.is od.cause) && (← d.context.is od.context))
      | none => pure false
    if same then mine := mine.push x else other := other.push x
  let proj ← if mine.isEmpty then pure Value.none else do
    let leaves := (← mine.mapM excLeaves).flatten
    pure (← splitExc orig fun x => do if ← isGroup x then return false else x.isIn leaves).1
  if other.isEmpty then return some proj
  let all := if proj matches .none then other else other.push proj
  if all.size == 1 && proj matches .none then
    if let some x := all[0]? then return some x
  return some (← call (excT "BaseExceptionGroup") #[.lit "", ← mkList all])

/-- Part of `rest` handled by an `except* t` clause, and what remains. -/
def matchStar (fr : Frame) (rest t : Value) : M (Value × Value) := do
  if rest matches .none then return (.none, .none)
  let ts := match t.prim with | .tuple a => a | _ => #[t]
  for x in ts do
    let bad {α : Type} : M α := typeError "catching classes that do not inherit from BaseException is not allowed"
    if !(x matches .cls _) then bad
    if !(← isSubclassRaw x baseExcT) then bad
  for x in ts do
    if ← isSubclassRaw x (excT "BaseExceptionGroup") then typeError "catching ExceptionGroup with except* is not allowed. Use except instead."
  if ← excMatches rest t then
    if ← isGroup rest then return (rest, .none)
    let g ← call (excT (if ← isExc rest "Exception" then "ExceptionGroup" else "BaseExceptionGroup")) #[.lit "", .tuple #[rest]]
    if let .exc r := g.prim then
      -- the group is made here
      let tb ← mkObj tracebackT (.opq (← mkU ({ frame := ← keptFrame fr, pos := ← curPos.get, next := .none } : TbData)))
      modExc r ({ · with tb })
    return (g, .none)
  if !(← isGroup rest) then return (.none, rest)
  match ← lookupMro (typeOf rest) "split" with
  | some f@(.func _) =>
    match (← call f #[rest, t]).prim with
    | .tuple xs =>
      if xs.size < 2 then typeError s!"{← typeName rest}.split must return a 2-tuple, got tuple of size {xs.size}"
      return (xs[0]!, xs[1]!)
    | r => typeError s!"{← typeName rest}.split must return a tuple, not {← typeName r}"
  | _ => splitExc rest fun x => excMatches x t

/-- `sys.set_coroutine_origin_tracking_depth` -/
initialize originDepth : Cell Nat ← mkCell 0
/-- Handled exception outside the running generator. -/
initialize genOuter : Cell Value ← mkCell .none

/-- Make `e` the handled exception; returns what to restore. -/
def enterHandler (e : Value) : BaseIO Value := do
  -- what the way here released ends before `e` counts as handled
  if ← attending then runPending
  let old ← curExc.get
  curExc.set e
  if (← old.is (← genOuter.get)) then return .unbound else return old
def leaveHandler (saved : Value) : BaseIO Unit := do
  if ← attending then runPending
  match saved with
  | .unbound => curExc.set (← genOuter.get)
  | v => curExc.set v

/-- Module containing an import statement, and the absolute name imported. -/
def absName (globals : U) (m : String) (level : Nat) : M String := do
  if level == 0 then return m
  let g ← rdDict globals
  let bad {α : Type} : M α := raise "ImportError" "attempted relative import with no known parent package"
  let pkg ← match g.getStr? "__package__" with
    | some .none | none => do
      let specParent ← match g.getStr? "__spec__" with
        | some .none | none => pure none
        | some s => tryAttr s "parent"
      match specParent with
      | some (.str s) | some (.wide s) => pure s
      | some _ => typeError "__spec__.parent must be a string"
      | none =>
        issue "ImportWarning" "can't resolve package from __spec__ or __package__, falling back on __name__ and __path__"
        match g.getStr? "__name__" with
        | some (.str n) | some (.wide n) => pure (if (g.getStr? "__path__").isSome then n else ".".intercalate (n.splitOn ".").dropLast)
        | some _ => typeError "__name__ must be a string"
        | none => throw (← mkExc (excT "KeyError") #[.lit "'__name__' not in globals"])
    | some (.str s) | some (.wide s) => do
      if let some sp := g.getStr? "__spec__" then
        if !(sp matches .none) then
          if let some q := ((← tryAttr sp "parent").getD .none).text? then
            if q != s then issue "DeprecationWarning" "__package__ != __spec__.parent"
      pure s
    | some _ => typeError "package must be a string"
  if pkg.isEmpty then bad
  let parts := pkg.splitOn "."
  if level > parts.length then raise "ImportError" "attempted relative import beyond top-level package"
  let base := ".".intercalate (parts.take (parts.length + 1 - level))
  return if m.isEmpty then base else base ++ "." ++ m

/-- Has it a `__path__`? Then the names of a `from … import` may be submodules. A module without one is asked by its `__getattr__`. -/
def isPackage (m : Value) : M Bool := do
  if let .module d := m then
    let d ← rdDict d
    if (← d.ask "__path__").isSome then return true
    if (← d.ask "__getattr__").isNone then return false
  return (← tryAttr m "__path__").isSome
/-- Import the submodules of `m`, a package, that the list of a `from … import` names; `inAll` when it is `m.__all__`: `_handle_fromlist` of `importlib`.
A list that grows meanwhile is read to its end. -/
partial def submodules (m : Value) (names : Value) (inAll : Bool := false) : M Unit := do
  let own : M String := do formatV (← getattr m "__name__") ""
  forEach names fun v => do
    let some x := v.prim.text?
      | do
        let list ← if inAll then (· ++ ".__all__") <$> (do strV (← getattr m "__name__")) else pure "``from list''"
        typeError s!"Item in {list} must be str, not {← typeName v}"
    if x == "*" then
      if !inAll then if (← tryAttr m "__all__").isSome then submodules m (← getattr m "__all__") true
    else if (← tryAttr m x).isNone then
      let sub := (← own) ++ "." ++ (← formatV v "")
      try
        discard <| (← importHook.get) sub
        -- `__import__` gives the first package of the name, and imports it if it is not there
        discard <| (← importHook.get) (sub.splitOn ".").head!
      catch e =>
        let blocked := (← rdDict sysModules).getStr? sub matches some .none
        if blocked || !((← isExc e "ModuleNotFoundError") && (match (← excField e "name").prim with | .str s | .wide s => s == sub | _ => false)) then throw e
    return true

/-- Does the `__spec__` of what stands for a module say that it is still being loaded? No error comes from the question. -/
def specBusy (m : Value) : M Bool := do
  try
    let some b ← tryAttr (← getattr m "__spec__") "_initializing" | return false
    truthy b
  catch _ => return false
/-- Is this module still being loaded? One whose `__spec__` is not in its dict is asked by its `__getattr__`; before `importlib` runs, `__spec__` is `None`. -/
def moduleBusy (m : Value) : M Bool := do
  let .module r := m | specBusy m
  let d ← rdDict r
  match d.getStr? "__spec__" with
  | some (.obj _ x _) => match (← rdDict x).getStr? "_initializing" with
    | some (.bool b) => return b
    | _ => specBusy m
  | some .none => isInitializing r
  | some _ => specBusy m
  | none => if (← d.ask "__getattr__").isSome then specBusy m else isInitializing r
/-- Wait for the module `m`, found in `sys.modules` under this name, if it is still being loaded (`import_ensure_initialized`). -/
def waitModule (m : Value) (name : String) : M Unit := do
  let boot ← warmMod.get
  if !(boot matches .module _) then
    -- nobody to wait for: only a `__spec__` of the program is asked
    if let .module r := m then if (← rdDict r).getStr? "__spec__" matches some .none then return
    discard <| specBusy m
  else if ← moduleBusy m then discard <| callMeth boot "_lock_unlock_module" #[mkText name]
/-- `from md import n` -/
def importAttr (md : Value) (n : String) : M Value := do
  if let some v ← tryAttr md n then return v
  -- a name of a subclass of `str` is one, and is shown by its own `__repr__`
  let name ← try getattr md "__name__" catch _ => pure .none
  let known := name.prim.text?
  if let some m := known then
    let full := m ++ "." ++ n
    if let some v := (← rdDict sysModules).getStr? full then
      if !(v matches .none) then waitModule v full
      return v
  let mn ← if known.isSome then reprV name else pure "'<unknown module name>'"
  -- the file is that of the dict of a module; nothing else has one
  let file ← match md with
    | .module d => pure ((← rdDict d).getStr? "__file__")
    | _ => if ← isSubclassRaw (typeOf md) moduleT then match ← dictOf? md with | some d => pure ((← rdDict d).getStr? "__file__") | none => pure none else pure none
  let path := match file with | some f => if f.prim.text?.isSome then f else .none | none => .none
  let msg ← if path matches .none then pure s!"cannot import name {strRepr n} from {mn} (unknown location)" else do
    let start := if ← moduleBusy md then s!"partially initialized module {mn} (most likely due to a circular import)" else mn
    pure s!"cannot import name {strRepr n} from {start} ({← strV path})"
  throw (← mkExcF (excT "ImportError") #[mkText msg] (Dict.ofStrs [("msg", mkText msg), ("name", if known.isSome then name else .none), ("path", path), ("name_from", mkText n)]))

/-- `from … import *` -/
def starNames (md : Value) : M (Array String) := do
  let bad {α : Type} (what : String) (v : Value) : M α := do
    let n ← match ← tryAttr md "__name__" with | some (.str s) | some (.wide s) => pure s | _ => typeError "module __name__ must be a string"
    typeError s!"{if what == "a" then s!"Item in {n}.__all__" else s!"Key in {n}.__dict__"} must be str, not {← typeName v}"
  match ← tryAttr md "__all__" with
    | some a => (← match a with | .tuple _ | .list _ => toArr a | _ => byIndex a).mapM fun v => match v.prim with | .str s | .wide s => pure s | _ => bad "a" v
    | none => do
      let some d ← tryAttr md "__dict__" | raise "ImportError" "from-import-* object has no __dict__ and no __all__"
      let ks ← (← toArr (← callMeth d "keys" #[])).mapM fun v => match v.prim with | .str s | .wide s => pure s | _ => bad "k" v
      return ks.filter fun s => !s.startsWith "_"
where
  /-- By `PySequence_GetItem`, until `IndexError`. -/
  byIndex (a : Value) : M (Array Value) := do
    if a.prim matches .dict _ | .mproxy _ then typeError s!"{← typeName a} is not a sequence"
    if (← special a "__getitem__").isNone then typeError s!"'{← typeName a}' object does not support indexing"
    let mut out := #[]
    repeat do
      let x ← try getitem a (.int out.size) catch e => if ← isExc e "IndexError" then break else throw e
      out := out.push x
    return out

/-- Values of `keys` in the mapping `v`, for a `match` statement. -/
def mapValues (v : Value) (keys : Array Value) : M (Option (Array Value)) := do
  let mut vals := #[]
  let get ← if v matches .dict _ || keys.isEmpty then pure Value.none else getattr v "get"
  let miss ← mkObj objectT .unbound
  -- no code of the program runs to compare texts and integers: they need no set
  let plain := keys.all (· matches .str _ | .wide _ | .int _)
  let seen ← mkCell PSet.empty
  for h : i in [0:keys.size] do
    let k := keys[i]
    if ← (if plain then (keys.extract 0 i).anyM (eqv k ·) else (·.1) <$> setFindIn seen k) then
      valueError s!"mapping pattern checks duplicate key ({← reprV k})"
    if !plain then seen.set (← setAdd (← seen.get) k)
    let x ← match v with
      | .dict r => pure ((← dictGetR r k).getD miss)
      | _ => call get #[k, miss]
    if (← x.is miss) then return none
    vals := vals.push x
  return some vals

/-- Attributes of `v` for the pattern `c(…)` with `npos` positional patterns and those called `names`. -/
def classAttrs (v c : Value) (npos : Nat) (names : Array String) : M (Option (Array Value)) := do
  if !(c matches .cls _) then typeError "called match pattern must be a class"
  if !(← isInstance v c) then return none
  let mut attrs := #[]
  let mut seen : Array String := #[]
  if npos > 0 then
    let ma ← tryAttr c "__match_args__"
    let ma ← match ma with
      | some (.tuple a) => pure (some a)
      | some o => typeError s!"{← clsName c}.__match_args__ must be a tuple (got {← typeName o})"
      | none => pure none
    let selfOk ← if ma.isSome then pure false else
      [intT, boolT, floatT, strT, bytesT, bytearrayT, listT, tupleT, dictT, setT, fsetT].anyM (isSubclassRaw c ·)
    let allowed := if selfOk then 1 else (ma.getD #[]).size
    if npos > allowed then
      typeError s!"{← clsName c}() accepts {allowed} positional sub-pattern{if allowed == 1 then "" else "s"} ({npos} given)"
    if selfOk then attrs := attrs.push v
    else
      for x in (ma.getD #[]).extract 0 npos do
        let some n := x.text? | typeError s!"__match_args__ elements must be strings (got {← typeName x})"
        if seen.contains n then typeError s!"{← clsName c}() got multiple sub-patterns for attribute {strRepr n}"
        seen := seen.push n
        match ← tryAttr v n with
        | some x => attrs := attrs.push x
        | none => return none
  for n in names do
    if seen.contains n then typeError s!"{← clsName c}() got multiple sub-patterns for attribute {strRepr n}"
    seen := seen.push n
    match ← tryAttr v n with
    | some x => attrs := attrs.push x
    | none => return none
  return some attrs

inductive Next where
  | go (stack : List K) (flow : Except Value Flow)
  | stop (s : Step)
instance : Inhabited Next := ⟨.go [] (.ok .next)⟩

/-- What `genLight` has done. -/
inductive Light where
  | no
  | yielded (v : Value)
  /-- The generator has returned; `ret` of its state is the value. -/
  | ended
  /-- It has stopped in an unusual way: how, position, handled exception. -/
  | other (s : Step) (pos : Nat) (exc : Value)
instance : Inhabited Light := ⟨.no⟩

/-- Runs bytecode: the frame, the suspended machine if there is one, how it is resumed. -/
initialize codeHook : Cell (Frame → Option U → Except Value Flow → M Next) ← mkCell fun _ _ _ => raise "NotImplementedError" "bytecode"
/-- A generator that runs bytecode (its frame, its machine) stops again where it did, since the one that it delegates to has yielded. -/
initialize stoppedHook : Cell (Frame → U → BaseIO Unit) ← mkCell fun _ _ => pure ()

/-- What is asked of `frameEval`: said in words and not as a function, so that the evaluator hands out no call of itself, which it could have no equation with. -/
inductive GenRun where
  | body (fr : Frame)
  | makeGen (fd : FuncData) (k : CodeKind) (fr : Frame)
  /-- A step of the generator `r`. `ran`: it was asked for; `out`: what came out. -/
  | step (r : U) (inp : Except Value Value) (status : GenStatus) (ran : Cell Bool) (out : Cell (Option Value))
  | coro (fr : Frame)

/-- Counts the calls of a code object that runs bytecode; gives the same code as a tree once that pays. -/
initialize treeHook : Cell (Code → BaseIO (Option Code)) ← mkCell fun _ => pure none
/-- Calls the C function that a function was given in the place of its code (`FuncData.vector`). -/
initialize vectorHook : Cell (USize → Value → Array Value → Kw → M Value) ← mkCell fun _ _ _ _ => raise "NotImplementedError" "vectorcall"
/-- The C function that evaluates the frames of this interpreter in the place of ours (PEP 523, `_PyInterpreterState_SetEvalFrameFunc`), or 0. While there is one,
`Mon.watching` is set too: the short ways of a call and of a generator are then not taken, and nothing else has to ask. -/
initialize frameEval : Cell USize ← mkCell 0
/-- What that function gets to evaluate: a call, a body or one step of a generator. -/
structure Evaluation where
  fr : Frame
  /-- `unbound`: only its code is known. -/
  func : Value := .unbound
  /-- A generator goes on: with this value, or this exception. -/
  sent : Option (Except Value Value) := none
  /-- It has not run yet. -/
  created : Bool := false
  /-- What the interpreter does by itself (`Evaluation.go`). -/
  run : GenRun
initialize evalHook : Cell (USize → Evaluation → M Value) ← mkCell fun _ _ => raise "NotImplementedError" "evaluation of frames in C"
@[noinline] def evaluated (e : Evaluation) : M Value := do (← evalHook.get) (← frameEval.get) e
/-- Another code for this function. If a C function runs in its place, the short way of a call must not be taken. -/
def FuncData.withCode (d : FuncData) (code : Code) : FuncData :=
  { d with code := if d.vector == 0 then code else .mk { code.info with simple := false } code.body_ code.self }

/-- Errors while a generator advances a construct unwind from `under`. -/
@[inline] def guarded (fr : Frame) (under : List K) (x : M Next) : M Next := do
  x.cases (err := fun e => do caughtAt fr e; return .go under (.error e)) pure

/-- Tell of a generator that goes on. -/
@[noinline] def stepEnter (fr : @& Frame) (inp : @& Except Value Value) (first : Bool) : M Unit := do
  -- it goes on after `YIELD_VALUE`
  if !first then if let some (k, q) ← notedUnit fr then noteUnit fr (k + 1) q
  traceEnter fr (if inp matches .error _ then "throw" else if first then "" else "resume")
  if let .error e := inp then if ← tracing.get then mon fr Mon.throw_ #[e]
/-- Tell of a generator that suspends or ends. -/
@[noinline] def stepLeave (fr : @& Frame) (step : @& Step) : BaseIO Unit := do
  let x : M Unit := do
    if let .done (.error e) := step then mon fr Mon.unwind #[e]
    traceLeave fr (match step with | .yield v .. => v | .done (.ok v) => v | _ => .none) (match step with | .yield .. => "yield" | .done (.error _) => "unwind" | _ => "")
  match ← x.toBaseIO with | _ => pure ()

/-- `d` with the items of `v`: `**v` in a dict display. -/
def dictAnd (d : Dict) (v : Value) : M Dict := do
  let s ← if d.size == 0 then plainDict? v else pure none
  if let some s := s then return (← rdDict s).copy
  let r ← mkU d
  dictUpdate r v (onlyMap := true)
  rdDict r

/-- Signals are answered where a generator goes on; an exception from there comes in the place of the value. -/
def answered (inp : Except Value Value) (exc : Value) : M (Except Value Value) := do
  if ← hailed then match ← (← attendHook.get).toBaseIO with
    | .ok _ => pure inp
    | .error e => do setContext e exc; pure (.error e)
  else pure inp
/-- The end of one step of the generator `r`, which ran in `fr`: the frame of its caller comes back, and `r` holds what it goes on with. -/
@[inline] def genLeave (r : U) (kind : CodeKind) (what : String) (status : GenStatus) (inp : Except Value Value) (fr : Frame) (caller : Option Frame) (outer outer2 : Value)
    (pos d : Nat) (step : Step) : M (Option Value) := do
  -- what the way out released, the iterator of a loop for example, ends in this frame
  if step matches .done _ then if ← attending then runPending
  let seen ← tracing.get
  if seen then stepLeave fr step
  let inner ← curExc.get
  let gpos ← curPos.get
  curExc.set outer
  genOuter.set outer2
  depth.set d
  curFrame.set caller
  setPos pos
  goOn
  match step with
  | .yield v stack target sub =>
    markPos fr gpos
    let exc := if stack.any (fun | .handler .. | .star .. | .code _ true _ => true | _ => false) then inner else .none
    let owner ← if needsClose stack || hears sub || kind == .agen && !((← (r.ref GenState).get).finalizer matches .none) || seen then do
        let st' : GenState := { ← (r.ref GenState).get with status := .suspended, stack, target, sub, exc, pos := gpos, owner := none }
        some <$> (do mkOwner (← mkU (Value.gen (match kind with | .coro => 1 | .agen => 2 | _ => 0) (← mkU { st' with guard := none }))))
      else pure none
    setStatus r fun s => { s with status := .suspended, stack, target, sub, exc, pos := gpos, owner }
    return some v
  | .done res =>
    let dead ← deadFrame fr
    setStatus r fun s => { s with status := .done, stack := [], frame := dead, exc := .none }
    match res with
    | .ok v => setStatus r ({ · with ret := v }); endFrame fr; return none
    | .error e =>
      -- a frame that is kept after its end holds the one that called it, that of a generator too (`caughtAt` made it without)
      keepBack fr caller e
      let conv ← if status == .created && inp matches .error _ then pure none
        else if ← isExc e "StopIteration" then pure (some "StopIteration")
        else if kind == .agen && (← isExc e "StopAsyncIteration") then pure (some "StopAsyncIteration") else pure none
      if let some n := conv then
        let x ← mkExc (excT "RuntimeError") #[mkText s!"{what} raised {n}"]
        if let .exc xr := x.prim then modExc xr ({ · with cause := e, context := e, suppress := true })
        throw x
      throw e

/-- What a comprehension does with its element. -/
inductive Leaf where
  | list (acc : Cell (Array Value)) (e : E)
  | set (acc : Cell PSet) (e : E)
  | dict (d : U) (k v : E)

/-- A block that is `yield e` alone, and what becomes of the value sent. -/
@[inline] def onlyYield (b : Block) : Option (T × E) :=
  match b with | .mk ss _ _ => if h : ss.size = 1 then match ss[0] with | .yield_ t e => some (t, e) | _ => none else none
/-- A generator that is in `for x in it: yield e`, not for the first time. -/
@[inline] def usualFor (stack : List K) : Option (Nat × T × Value × Block × T × E × Block × List K) :=
  match stack with
  | .for_ q t it b els false :: ks => match onlyYield b with | some (yt, e) => some (q, t, it, b, yt, e, els, ks) | none => none
  | _ => none

/-- The class of a new class: the one given, or the most derived of those of its bases. -/
def metaFor (asked : Option Value) (bs : Array Value) : M Value := do
  let mut mt ← match asked with
    | some m => pure m
    | none => match bs[0]? with
      | some b => typeOfM b
      | none => pure typeT
  if mt matches .cls _ then
    for b in bs do
      let m ← typeOfM b
      if ← isSubclassRaw mt m then pure ()
      else if ← isSubclassRaw m mt then mt := m
      else typeError "metaclass conflict: the metaclass of a derived class must be a (non-strict) subclass of the metaclasses of all its bases"
  return mt

/-- The pattern `[*_]`. -/
def anyItems (ps : Array P) : Bool := ps.size == 1 && ps[0]! matches .star none
def onlyStarred : @& E → Bool | .star .. => true | _ => false
/-- `f(*x)`: position and `x`. -/
@[inline] def onlyStar (args : Array E) : Option (Nat × E) := if h : args.size = 1 then match args[0] with | .star q x => some (q, x) | _ => none else none
/-- One more reference to a bound method. -/
@[inline] def boundMore (f : Value) : M Value := do match f with | .meth .. => oneMore f | _ => return .none

section
open Lean.Order
@[partial_fixpoint_monotone] theorem monotone_withNames {γ : Sort _} [PartialOrder γ] {α : Type} (x : γ → M α) (h : monotone x) : monotone fun c => withNames (x c) := by
  unfold withNames; repeat' first | exact h | monotonicity
@[partial_fixpoint_monotone] theorem monotone_guarded {γ : Sort _} [PartialOrder γ] (fr : Frame) (under : List K) (x : γ → M Next) (h : monotone x) :
    monotone fun c => guarded fr under (x c) := M.monotone_cases _ _ _ h (monotone_const _) (monotone_const _)
@[partial_fixpoint_monotone] theorem monotone_quick {γ : Sort _} [PartialOrder γ] (ev : γ → Frame → E → M Value) (fr : Frame) (e : E) (h : monotone ev) :
    monotone fun c => quick (ev c) fr e := by
  unfold quick
  split
  · exact monotone_const _
  · refine monotone_bind _ _ _ (monotone_const _) (monotone_of_monotone_apply _ fun v => ?_)
    split
    · exact monotone_apply _ _ (monotone_apply _ _ h)
    · exact monotone_const _
  · exact monotone_apply _ _ (monotone_apply _ _ h)
end

/-- `int(x)`, `float(x)` and `str(x)` of one plain argument, without going through `__new__`. -/
@[noinline] def convQuick (c x : Value) : Option Value :=
  match x with
  | .int n =>
    if isCls c intT then some x
    else if isCls c strT then (if n.natAbs < 0x10000000000000000 then some (mkText (intStr n)) else none)
    else if isCls c floatT then (if n.natAbs < 0x20000000000000 then some (.float (Float.ofInt n)) else none) else none
  | .float f =>
    if isCls c floatT then some x
    else if isCls c intT then (if f.abs < 9e15 then some (.int f.toInt64.toInt) else none) else none
  | .str s | .wide s =>
    if isCls c strT then some x
    else if isCls c intT then (if s.utf8ByteSize ≤ 18 then (plainNat? s).map fun n => .int n else none)
    else if isCls c floatT then (let f := plainFloat s; if f.isNaN then none else some (.float f)) else none
  | _ => none

@[inline] def Value.isStatic (v : Value) : Bool := v matches .bi _ 0 _
@[inline] def Value.static? (v : Value) : Option U := match v with | .bi _ 0 f => some f | _ => Option.none
@[inline] def Value.isNew (v : Value) : Bool := v matches .bi "__new__" 0 _

/-- The memory of an instance of `c`, and of its attributes, from the allocator of C code if there is one. -/
@[noinline] def askBlocks (c : Value) : M Unit := do
  if ← otherAlloc.get then if let .cls r := c then (← allocHook.get) (← rdCls r).hasDict

/- What `instantiate` does before it calls anything of the program, in small steps, each of which is given what comes next. Apart, for the proof that `instantiate` is monotone, which doubles at each test (`docs/kernel.md`);
inline: nothing is allocated, though the compiler copies what is short. -/
namespace instantiate
def isAbstract (c : Value) : BaseIO Bool := do match c with | .cls r => return let d := (← rdCls r); d.abstract || d.hadNew | _ => return false

def finish (r : Value) : M Unit := do
  if !(r matches .none) then typeError s!"__init__() should return None, not '{← typeName r}'"

/-- The classes that are factories above all: of one argument. -/
@[inline] def ofOne (next : M Value) (c : Value) (args : Array Value) (kw : Kw) : M Value := do
  if args.size == 1 && kw.isEmpty then
    if let some r := convQuick c args[0]! then return r
    -- nobody else has the list while it is filled
    if isCls c listT then return ← mkList (← toArr args[0]!)
    if isCls c boolT then return .ofBool (← truthy args[0]!)
    -- what its `__new__` does (`initWeak`); its `__init__` has nothing to do then
    if isCls c weakT then return ← mkWeak c args[0]! .none 1
  next

/-- `list()`, `dict()`, `set()`, and `type`. -/
@[inline] def ofNone (next : M Value) (c : Value) (args : Array Value) (kw : Kw) : M Value := do
  if args.isEmpty && kw.isEmpty then
    if isCls c listT then return ← mkList #[]
    if isCls c dictT then return ← newDict Dict.empty
    if isCls c setT then return ← newSet PSet.empty
  if isCls c typeT && args.size != 3 then
    if args.size == 1 && kw.isEmpty then return ← typeOfM args[0]!
    typeError "type() takes 1 or 3 arguments"
  next

/-- `__new__`, and whether it is the one of `object`. -/
@[inline] def newOf_ (next : Value → Bool → M Value) (c : Value) : M Value := do
  let some found ← lookupMro c "__new__" | typeError s!"cannot create '{← qualName c}' instances"
  let mut nw := found
  let mut plain ← isObjectFn nw "__new__"
  if let .cls r := c then
    let cd ← rdCls r
    if cd.noNew then typeError s!"cannot create '{← tpName c}' instances"
    if plain && cd.hasDel then
      if ((← (← nativeAttr.get) "no tp_new" c)).isSome then typeError s!"cannot create '{cd.fullName}' instances"
    -- the class makes its instances in its own way, under the `__new__` of `object` or `dict`
    if !(cd.tpNew matches .unbound) then if nw.isNew then
      nw := cd.tpNew
      plain := false
  next nw plain

/-- `__init__`; and an exception whose `__new__` and `__init__` only keep the arguments. -/
@[inline] def initOf (next : Option Value → M Value) (c : Value) (args : Array Value) (kw : Kw) (nw : Value) (plain : Bool) : M Value := do
  -- another `__new__` may change the class: `__init__` is looked up after it
  let ini ← if plain || nw.isStatic then lookupMro c "__init__" else pure none
  if kw.isEmpty && !plain then
    if let some f := nw.static? then
      if (← rdFn f).keeps then
        if let some (.bi _ _ g) := ini then
          if ← samePtr (← rdFn g).fn (← excInit.get) then return ← newObj c (.exc (← mkU ({ args } : ExcData)))
  next ini

/-- The common case, `object.__new__` and an `__init__` written in Python: `init o f`, where `o` is new and `f` is its `__init__`. -/
@[inline] def common (init : Value → U → M Value) (next : M Value) (c : Value) (args : Array Value) (kw : Kw) (ini : Option Value) (plain : Bool) : M Value := do
  if plain && !(← isAbstract c) then
    if ← attending then askBlocks c
    -- neither is written in Python
    if args.isEmpty && kw.isEmpty then if let some i@(.bi ..) := ini then if let .cls r := c then
      if ← isObjectFn i "__init__" then
        let cd ← rdCls r
        if !cd.builtin && !cd.hasDel && ((isCls cd.layout objectT) || (← cd.layout.is c)) then return ← newObj c .unbound
    if let some (.func f) := ini then
      return ← init (← newObj c .unbound) f
  next

/-- What is called for `__new__`. -/
@[inline] def maker (next : Value → M Value) (c nw : Value) (plain : Bool) : M Value := do
  let mut made := nw
  if !plain then if let .cls cr := c then
    let cd ← rdCls cr
    if cd.mixed && !(cd.tpNew matches .unbound) then pure () else if cd.mixed then if let some f ← newOf c then made := f
  next made

/-- `all` for a type of C whose `__new__` has done everything; not those that may give an object of a subclass, whose `__init__` then runs. -/
@[inline] def newIsAll (all next : M Value) (c : Value) (ini : Option Value) (plain : Bool) : M Value := do
  if !plain && !isCls c strT && !isCls c bytesT then if let some i := ini then if let .cls r := c then if (← rdCls r).builtin then
    if ← isObjectFn i "__init__" then return ← all
  next

section
open Lean.Order
variable {γ : Sort _} [PartialOrder γ] (c : Value) (args : Array Value) (kw : Kw) (nw : Value) (ini : Option Value) (plain : Bool)
@[partial_fixpoint_monotone] theorem monotone_ofOne (next : γ → M Value) (h : monotone next) : monotone fun x => ofOne (next x) c args kw := by
  unfold ofOne; repeat' first | exact h | monotonicity
@[partial_fixpoint_monotone] theorem monotone_ofNone (next : γ → M Value) (h : monotone next) : monotone fun x => ofNone (next x) c args kw := by
  unfold ofNone; repeat' first | exact h | monotonicity
@[partial_fixpoint_monotone] theorem monotone_newOf_ (next : γ → Value → Bool → M Value) (h : monotone next) : monotone fun x => newOf_ (next x) c := by
  unfold newOf_; repeat' first | exact monotone_apply _ _ (monotone_apply _ _ h) | monotonicity
@[partial_fixpoint_monotone] theorem monotone_initOf (next : γ → Option Value → M Value) (h : monotone next) : monotone fun x => initOf (next x) c args kw nw plain := by
  unfold initOf; repeat' first | exact monotone_apply _ _ h | monotonicity
@[partial_fixpoint_monotone] theorem monotone_common (init : γ → Value → U → M Value) (next : γ → M Value) (h : monotone init) (k : monotone next) :
    monotone fun x => common (init x) (next x) c args kw ini plain := by
  unfold common; repeat' first | exact k | exact monotone_apply _ _ (monotone_apply _ _ h) | monotonicity
@[partial_fixpoint_monotone] theorem monotone_maker (next : γ → Value → M Value) (h : monotone next) : monotone fun x => maker (next x) c nw plain := by
  unfold maker; repeat' first | exact monotone_apply _ _ h | monotonicity
@[partial_fixpoint_monotone] theorem monotone_newIsAll (all next : γ → M Value) (h : monotone all) (k : monotone next) : monotone fun x => newIsAll (all x) (next x) c ini plain := by
  unfold newIsAll; repeat' first | exact h | exact k | monotonicity
end
end instantiate

open instantiate in
set_option maxHeartbeats 0 in
mutual

/-- Expressions met most often; `evalRare` takes the others, which would slow these down. -/
def evalB (fr : @& Frame) (e : @& E) : M Value := do
  match e with
  | .const v => return v
  | .loc i n p => getLoc fr i n p
  | .glob n p => lookupGlobal fr n p
  | .line p back e => evalLine fr p back e
  | .bin p op a b => do
    let x ← quick evalB fr a
    let y ← quick evalB fr b
    match op, x, y with
    | .add, .int m, .int n => return .int (m + n)
    | .sub, .int m, .int n => return .int (m - n)
    | .mult, .int m, .int n => return .int (m * n)
    | .add, .float m, .float n => return .float (m + n)
    | .sub, .float m, .float n => return .float (m - n)
    | .mult, .float m, .float n => return .float (m * n)
    | _, _, _ =>
      setPos p
      let v ← binop op x y
      -- `tracemalloc` gives it to the line of the operation
      if ← attending then memSee v
      return v
  | .call p f args => do
    let f ← quick evalB fr f
    if let .bi _ 0 r := f then
      -- `len(x)`, `isinstance(x, c)`: without an array for the arguments
      if h : args.size = 1 then
        if let some g := (← rdFn r).one then
          let x ← quick evalB fr args[0]
          setPos p
          return ← if (← attending) || (← stackLow) then callV fr f #[x] else g x
      else if h : args.size = 2 then
        if let some g := (← rdFn r).two then
          let x ← quick evalB fr args[0]
          let y ← quick evalB fr args[1]
          setPos p
          return ← if (← attending) || (← stackLow) then callV fr f #[x, y] else g x y
    -- `type(x)`, `bool(x)`
    if let .cls _ := f then if h : args.size = 1 then if isCls f typeT || isCls f boolT then
      let x ← quick evalB fr args[0]
      setPos p
      if (← attending) || (← stackLow) then return ← callV fr f #[x]
      return ← if isCls f boolT then .ofBool <$> truthy x else typeOfM x
    callArgs fr f (← argArr f (args.size + 4)) args p
  | .meth p at_ o n args => do
    let o ← quick evalB fr o
    setPos at_
    if ← attending then callOther fr o n args p else
    -- the method is looked up before the arguments are evaluated
    match o with
    | .obj .. => do match ← methStr o n.h n.s with
      | .unbound => callOther fr o n args p
      | f => callArgs fr f ((← argArr f (args.size + 5)).push o) args p
    | .super (.cls c) s@(.obj ..) (.cls r) =>
      if n.h == classH then callOther fr o n args p else
      match ← mroStrAfter r c n.h n.s with
      | f@(.func _) => callArgs fr f ((← argArr f (args.size + 5)).push s) args p
      | _ => callOther fr o n args p
    | .super (.cls c) s@(.cls r) (.cls t) =>
      let (f, self) ← superOfCls c r t n
      if f matches .unbound then callOther fr o n args p else
      let a ← argArr f (args.size + 5)
      callArgs fr f (if self then a.push s else a) args p
    | .cls _ | .module _ | .func _ | .super .. | .cell _ => callOther fr o n args p
    | .list r =>
      if n.h != appendH then callNat fr o n args p else
      if h : args.size = 1 then
        if ← listOpen.get then return ← callNat fr o n args p
        let v ← quick evalB fr args[0]
        listPush r v
        return .none
      else callNat fr o n args p
    | _ => callNat fr o n args p
  | .attr p o n => do
    let o ← quick evalB fr o
    match ← ownStr o n.h n.s with
    | .unbound => setPos p; fetch o n
    | v => return v
  | .sub p o i => do
    let o ← quick evalB fr o
    let i ← quick evalB fr i
    if let .int k := i then if 0 ≤ k then match o with
      | .list r => if let some v := (← rdList r)[k.toNat]? then return v
      | .tuple a => if let some v := a[k.toNat]? then return v
      | _ => pure ()
    setPos p
    getitem o i
  | .cmp p a rest =>
    if h : rest.size = 1 then
      let (op, b) := rest[0]
      let x ← quick evalB fr a
      let y ← quick evalB fr b
      match op, x, y with
      | .is_, _, _ => return .ofBool ((← x.is y))
      | .isNot, _, _ => return .ofBool (!(← x.is y))
      | .lt, .int x, .int y => return .ofBool (x < y)
      | .gt, .int x, .int y => return .ofBool (y < x)
      | .eq, .int x, .int y => return .ofBool (x == y)
      | _, _, _ => setPos p; compareOp op x y
    else evalRare fr e
  | .and_ p a b => do
    let x ← eval fr a
    if ← truthTwice p x then eval fr b else return x
  | .or_ p a b => do
    let x ← eval fr a
    if ← truthTwice p x then return x else eval fr b
  -- the value, then its truth: `not (a and b)` asks a false `a` twice, but not under `if`
  | .un p .not_ a => do
    let x ← quick evalB fr a
    return .ofBool !(← truthyAt p x)
  | .ite c a b => do if ← evalCond fr c then eval fr a else eval fr b
  | .tuple es => return .tuple (← evalStar fr es)
  | _ => evalRare fr e
partial_fixpoint

def eval (fr : @& Frame) (e : @& E) : M Value := evalB fr e
partial_fixpoint

/-- Positional arguments, after those in `a`. -/
def evalArgs (fr : @& Frame) (es : @& Array E) (a : Array Value) (i : Nat) : M (Array Value) := do
  if h : i < es.size then evalArgs fr es (a.push (← quick evalB fr es[i])) (i + 1) else return a
partial_fixpoint

def evalLine (fr : @& Frame) (p back : Nat) (e : @& E) : M Value := do
  if p != 0 then
    setPos p
    if ← attending then attendIn fr p
  let v ← eval fr e
  -- `tracemalloc` gives what was made to this line
  if ← attending then memSee v
  if back != 0 then
    setPos back
    if ← attending then traceIn fr back
  return v
partial_fixpoint

/-- Evaluate arguments, after those in `a`, then call. -/
def callArgs (fr : @& Frame) (f : Value) (a : Array Value) (args : @& Array E) (p : Nat) : M Value := do
  let a ← evalArgs fr args a 0
  setPos p
  callV fr f a
partial_fixpoint

/-- Method of a value that is not a plain instance. -/
def callNat (fr : @& Frame) (o : Value) (n : Nm) (args : @& Array E) (p : Nat) : M Value := do
  match typeOf o with
  | .cls cr => do
    let f ← mroStr cr n.h n.s
    match f with
    | .bi _ 1 _ => callArgs fr f ((Array.mkEmpty (args.size + 1)).push o) args p
    | _ => callOther fr o n args p
  | _ => callOther fr o n args p
partial_fixpoint

/-- Call the attribute `n` of `o`. -/
def callOther (fr : @& Frame) (o : Value) (n : Nm) (args : @& Array E) (p : Nat) : M Value := do
  if ← tracing.get then
    let f ← plainMethod o n
    if !(f matches .unbound) then
      let a ← evalArgs fr args #[o] 0
      setPos p
      return ← callT fr f a #[]
    let f ← getattr o n
    let meth := !(o matches .super ..)
    letGo o
    let a ← evalArgs fr args #[] 0
    setPos p
    return ← callT fr f a #[] (meth := meth)
  let f ← if o matches .obj .. then plainMethod o n else pure .unbound
  if !(f matches .unbound) then return ← callArgs fr f ((← argArr f (args.size + 5)).push o) args p
  let f ← fetch o n
  -- an object that nothing else holds ends before the arguments are evaluated
  letGo o
  if ← hailed then (← attendHook.get)
  callArgs fr f (← argArr f (args.size + 4)) args p
partial_fixpoint

/-- Call without keyword arguments. -/
def callV (fr : @& Frame) (f : Value) (a : Array Value) : M Value := do
  if ← attending then callT fr f a #[] else
  if ← stackLow then raise "RecursionError" "maximum recursion depth exceeded" else
  match f with
  | .func r => callFuncB r a #[]
  | .meth s (.func r) _ => callFuncB r (consArr s a) #[]
  | .bi _ 0 r => (← rdFn r).fn a #[]
  | .bi _ 1 r => do
    let nf ← rdFn r
    if h : 0 < a.size then if isCls (typeOf a[0]) nf.owner then nf.fn a #[] else callKw f a #[]
    else callKw f a #[]
  | .obj (.cls c) _ (.opq u) => do if c.addr == (← lruClass.get) then (← lruHook.get) u a else callKw f a #[]
  | .cls _ => callAny f a #[]
  | _ => callKw f a #[]
partial_fixpoint

/-- Truth of an expression. -/
def evalCond (fr : @& Frame) (e : @& E) : M Bool := do
  match e with
  | .cmp p a rest =>
    if h : rest.size = 1 then
      let (op, b) := rest[0]
      let x ← quick evalB fr a
      let y ← quick evalB fr b
      match op, x, y with
      | .is_, _, _ => return (← x.is y)
      | .isNot, _, _ => return !(← x.is y)
      | .lt, .int x, .int y => return x < y
      | .ltE, .int x, .int y => return x ≤ y
      | .gt, .int x, .int y => return y < x
      | .gtE, .int x, .int y => return y ≤ x
      | .eq, .int x, .int y => return x == y
      | .notEq, .int x, .int y => return x != y
      | _, _, _ =>
        setPos p
        truthy (← compareOp op x y)
    else truthy (← evalRare fr e)
  | .un _ .not_ a => return !(← evalCond fr a)
  | .and_ _ a b => if ← evalCond fr a then evalCond fr b else return false
  | .or_ _ a b => if ← evalCond fr a then return true else evalCond fr b
  | .ite c a b => if ← evalCond fr c then evalCond fr a else evalCond fr b
  | _ =>
    let x ← quick evalB fr e
    match x with
    | .obj .. | .cls _ => truthyOf e x
    | _ => truthy x
partial_fixpoint

/-- The value of an f-string: `s`, then its parts from the `i`th on. `one`: `s` is still the text of one part, which the result, made of several, must not be, even if
the others are empty. `k`: no part had a mark, so `s` has none. -/
def joinParts (fr : @& Frame) (ps : @& Array E) (i : Nat) (s : String) (one : Bool) (k : { b : Bool // b = true → Plain s }) : M Value := do
  if h : i < ps.size then
    match ← eval fr ps[i] with
    | .text ⟨t, ht⟩ =>  -- one form: the other is below
      -- a long `s` is copied, however short `t` is
      if s.utf8ByteSize + t.utf8ByteSize > 0x40000 then textRoom s t.utf8ByteSize
      if s.isEmpty then joinParts fr ps (i + 1) t true ⟨true, fun _ => ht⟩
      else if t.isEmpty then joinParts fr ps (i + 1) s one k
      else joinParts fr ps (i + 1) (s ++ t) false ⟨k.1, fun h => (k.2 h).append ht⟩
    | .wide t =>
      if s.utf8ByteSize + t.utf8ByteSize > 0x40000 then textRoom s t.utf8ByteSize
      if s.isEmpty then joinParts fr ps (i + 1) t true ⟨false, nofun⟩ else joinParts fr ps (i + 1) (s ++ t) false ⟨false, nofun⟩
    | _ => joinParts fr ps (i + 1) s one k
  else if one then return mkText (← newText s)
  else return if h : k.1 = true then .str s (h := k.2 h) else mkText s
partial_fixpoint

def evalRare (fr : @& Frame) (e : @& E) : M Value := do
  match e with
  | .take i => do
    let v ← rawLoc fr i
    setLoc fr i .unbound
    return v
  | .name n slot p => do
    if !(fr.nsObj matches .unbound) then
      setPos p
      if let some v ← (try some <$> getitem fr.nsObj (mkText n) catch e => if ← isExc e "KeyError" then pure none else throw e) then return v
    else if let some ns := fr.ns then
      match ← dictStr ns n.h n.s with
      | .unbound => pure ()
      | .dummy => setPos p; match ← askStr ns n with | .unbound => pure () | v => return v
      | v => return v
      if ← oddSeen.get then match ← oddGet ns n with | .unbound => pure () | v => return v
    if let some i := slot then
      match ← rawLoc fr i with
      | .unbound =>
        setPos p
        nameError n s!"cannot access free variable '{n}' where it is not associated with a value in enclosing scope"
      | v => return v
    lookupName fr n p
  | .cmp p a rest =>
    if h : rest.size = 1 then
      let (op, b) := rest[0]
      let x ← eval fr a
      let y ← eval fr b
      setPos p
      compareOp op x y
    else
      let mut x ← eval fr a
      let mut r := Value.bool true
      for (op, b) in rest do
        let y ← eval fr b
        setPos p
        r ← compareOp op x y
        if !(← truthy r) then return r
        x := y
      return r
  | .un p op a => do
    let x ← eval fr a
    match op with
    | .not_ => return .bool (!(← truthy x))
    | _ => setPos p; unop op x
  | .list es => mkList (← evalStar fr es)
  | .set p es => do
    let one := es.size == 1
    -- a constant set, taken whole
    if one then if let .star _ (.const v@(.fset _)) := es[0]! then return ← newSet (← toSet v)
    if es.size ≤ 30 && !es.any (· matches .star ..) then
      let a ← evalArgs fr es (Array.mkEmpty es.size) 0
      setPos p
      return ← newSet (← setOf a)
    evalSet fr p es
  | .dict p ps => do
    if let some (some (E.const (.str _)), _) := ps[0]? then  -- one form: only decides what to keep
      -- the keys of this place in the program
      let h := (p.toUInt64 * (0x9E3779B97F4A7C15 : UInt64)) >>> 40
      let n := ps.size
      let d ← evalPairs p ps 0 (← Dict.begin h n) fr
      d.finish h n
      return ← newDict d
    newDict (← evalPairs p ps 0 Dict.empty fr)
  | .callX p f args kw => do
    let packed := args.any (· matches .star ..) || kw.any (·.1.isNone)
    -- keywords without `*` or `**`: a method that need not be bound is not, as in `callOther`
    let (f, self) ← match f with
      | .attr q o n => if packed || (← tracing.get) then pure (← eval fr f, .unbound) else
        let o ← eval fr o
        setPos q
        if let f@(.func _) ← methStr o n.h n.s then pure (f, o) else
        match ← plainMethod o n with
        | .unbound => match ← ownStr o n.h n.s with
          | .unbound => pure (← fetch o n, .unbound)
          | v => pure (v, .unbound)
        | m => pure (m, o)
      | _ => pure (← eval fr f, Value.unbound)
    if !(self matches .unbound) then
      let a ← evalArgs fr args ((Array.mkEmpty (args.size + 5)).push self) 0
      let k ← plainKw fr kw 0 (Array.mkEmpty kw.size)
      setPos p
      return ← callT fr f a k
    -- a tuple or a dictionary of arguments: the bound method stays on the stack
    let f' ← if packed then boundMore f else pure .none
    -- the keywords found before what is not a tuple is gone through
    let mut early := none
    let a ← match onlyStar args with
      | some (q, x) => do
        let v ← eval fr x
        setPos q
        match v with
        | .tuple a => pure a
        | _ =>
          if !kw.isEmpty then
            early := some (← if kw.any (·.1.isNone) then evalKw fr p (some f) kw else plainKw fr kw 0 (Array.mkEmpty kw.size))
            setPos q
          if !(← iterable v) then
            setPos p
            typeError s!"{← funcStr f} argument after * must be an iterable, not {← typeName v}"
          toArr v
      | _ => if args.any (· matches .star ..) then evalStar fr args else evalArgs fr args (Array.mkEmpty (args.size + 4)) 0
    if kw.any (·.1.isNone) then
      let k ← match early with | some k => pure k | none => evalKw fr p (some f) kw
      setPos p
      let r ← withNames (callT fr f a k)
      held f'
      return r
    let k ← match early with | some k => pure k | none => plainKw fr kw 0 (Array.mkEmpty kw.size)
    setPos p
    let r ← callT fr f a k
    held f'
    return r
  | .slice a b c => return .slice (← eval fr a) (← eval fr b) (← eval fr c)
  | .star _ e => eval fr e
  | .fstr ps => do
    if h : ps.size = 0 then return .lit "" else
    match ← eval fr ps[0] with
    | .text t => if ps.size == 1 then return .text t else joinParts fr ps 1 t.1 true ⟨true, fun _ => t.2⟩
    | .wide s => if ps.size == 1 then return .wide s else joinParts fr ps 1 s true ⟨false, nofun⟩
    | _ => return .lit ""
  | .fmt p e conv spec => do
    let v ← eval fr e
    setPos p
    let v ← match conv with
      | some 'r' => pure (mkText (← reprV v))
      | some 's' => pure (mkText (← strV v))
      | some 'a' => pure (mkText (escAscii (← reprV v)))
      | _ => pure v
    match spec with
    | none => match v with
      | .str _ | .wide _ => return v
      | .int _ | .float _ => return mkText (← strV v)
      | _ => return mkText (← formatV v "")
    | some s => match ← eval fr s with
      | .str sp | .wide sp => setPos p; return mkText (← formatV v sp)
      | _ => return v
  | .walrus t e => do
    let v ← eval fr e
    assign fr t v
    return v
  | .super0 p c s => do
    let f ← lookupGlobal fr (.of "super") p
    setPos p
    if (!isCls f superT) then return ← call f #[]
    let some s := s | raise "RuntimeError" "super(): no arguments"
    let self ← rawLoc fr s
    if self matches .unbound then raise "RuntimeError" "super(): arg[0] deleted"
    let some c := c | raise "RuntimeError" "super(): __class__ cell not found"
    let cls ← rawLoc fr c
    if cls matches .unbound then raise "RuntimeError" "super(): empty __class__ cell"
    if !(cls matches .cls _) then raise "RuntimeError" s!"super(): __class__ is not a type ({← typeName cls})"
    if !(← tracing.get) then if let .cls k := cls then
      match ← superFits k self with | .unbound => pure () | t => return .super cls self t
    callSuper fr #[cls, self]
  | .fn code dflts kwd ann => do
    let i := code.info
    let ds ← dflts.mapM (eval fr ·)
    let mut kd := Value.none
    if kwd.any (·.isSome) then
      let mut d := Dict.empty
      for h : j in [0:kwd.size] do
        if let some e := kwd[j] then d := d.setStr (.plain i.params[i.npos + j]!) (← eval fr e)
      kd := .dict (← mkU d)
    let an ← match ann with
      | some a => eval fr a
      | none => pure Value.none
    let raw ← fr.locals.get
    let caps := i.caps.map fun (p, _) => raw[p]!
    let ns ← if !i.useNs then pure none else match ← classdictOf fr with
      | some u => some <$> standIn (.cell u)
      | none => match fr.ns, fr.nsObj with
        | some n, .unbound => pure (some n)
        | _, .unbound =>
          pure (if fr.code.info.kind == .plain && fr.code.info.flags &&& 2 == 0 then some fr.globals else none)
        | _, o => match subDict? o with
          | some d => do noteGlobals o; pure (some d)
          | none => some <$> standIn o
    -- through a variable that it shares, a function may hold itself
    if !caps.isEmpty then Gc.tick 0
    return ← newFunc { code := ← observed code, defaults := ds, kwDefaults := kd, caps, globals := fr.globals, attrs := ← mkU Dict.empty, name := i.name, qual := i.qual
                       ann := an, ns, builtins := ← builtinsIn fr }
  | .comp _ kind fresh gens elt val => do
    let some (G.mk q t it ifs) := gens[0]? | return .none
    let src ← eval fr it
    setPos q
    let src ← getIter src
    let saved ← fresh.mapM fun s => return (← fr.locals.get)[s]!
    for s in fresh, v in saved do
      match v with
      | .cell _ => do
        let c ← mkU Value.unbound
        fr.locals.modify (·.set! s (.cell c))
      | _ => fr.locals.modify (·.set! s .unbound)
    let restore : BaseIO Unit := for s in fresh, v in saved do fr.locals.modify (·.set! s v)
    try
      let r ← match kind with
        | 0 => do
          let acc ← mkCell (#[] : Array Value)
          loopComp fr q t src ifs gens 0 (.list acc elt)
          mkList (← acc.get)
        | 1 => do
          let acc ← mkCell PSet.empty
          loopComp fr q t src ifs gens 0 (.set acc elt)
          newSet (← acc.get)
        | _ => do
          let r ← mkU Dict.empty
          loopComp fr q t src ifs gens 0 (.dict r elt val)
          pure (.dict r)
      restore
      return r
    catch e => restore; throw e
  | .cls code p bases kw => evalClass fr code p bases kw
  | .annDict items => do
    let mut a := Array.mkEmpty (2 * items.size)
    for (n, e) in items do
      let v ← match e with
        -- `*args: *Ts`: the one item of `Ts`
        | .star p e => do
          let x ← eval fr e
          setPos p
          pure (← unpack x 1 false)[0]!
        | e => eval fr e
      a := (a.push (mkText n)).push v
    return .tuple a
  | .intr p op args => do
    let a ← args.mapM (eval fr ·)
    setPos p
    intrinsic op a
  | _ => eval fr e
partial_fixpoint
where
  itPos : E → Nat | .comp p .. => p | _ => 0
  escAscii (s : String) : String :=
    foldP s (fun acc n => if n < 127 then acc.push (Char.ofNat n) else
      acc ++ (if n < 256 then "\\x" ++ hexPad n 2 else if n < 65536 then "\\u" ++ hexPad n 4 else "\\U" ++ hexPad n 8)) ""
  partial_fixpoint

def intrinsic (op : Intr) (a : Array Value) : M Value := do
  let x := a[0]?.getD .none
  match op with
  | .iter => getIter x
  | .aiter =>
    let some f ← special x "__aiter__" | typeError s!"'async for' requires an object with __aiter__ method, got {← typeName x}"
    let r ← call f #[x]
    held x
    if (← lookupMro (← typeOfM r) "__anext__").isNone then
      typeError s!"'async for' received an object from __aiter__ that does not implement __anext__: {← typeName r}"
    return r
  | .anext =>
    let some f ← special x "__anext__" | typeError s!"'async for' requires an iterator with __anext__ method, got {← typeName x}"
    let r ← call f #[x]
    held x
    try awaitIter r
    catch cause =>
      let e ← mkExc (excT "TypeError") #[mkText s!"'async for' received an invalid object from __anext__: {← typeName r}"]
      if let .exc u := e.prim then modExc u ({ · with cause, context := cause, suppress := true })
      throw e
  | .aenter =>
    let n ← typeName x
    let some en ← special x "__aenter__" | typeError s!"'{n}' object does not support the asynchronous context manager protocol"
    let some ex ← special x "__aexit__" | typeError s!"'{n}' object does not support the asynchronous context manager protocol (missed __aexit__ method)"
    let r ← call en #[x]
    if !(← awaitable r) then typeError s!"'async with' received an object from __aenter__ that does not implement __await__: {← typeName r}"
    return .tuple #[.meth x ex, r]
  | .aexit =>
    if !(← awaitable x) then typeError s!"'async with' received an object from __aexit__ that does not implement __await__: {← typeName x}"
    return x
  | .excInfo => do
    let e ← curExc.get
    return .tuple #[typeOf e, e, ← excTb e]
  | .display => do
    -- what the statement released ends before its value is shown: `open(name).read()` at the prompt
    if ← attending then runPending; attendOf x
    let some sys := (← rdDict sysModules).getStr? "sys" | return .none
    match ← tryAttr sys "displayhook" with
    | some f => discard <| call f #[x]; return .none
    | none => raise "RuntimeError" "lost sys.displayhook"
  | .setParams => do
    if let .func r := x then (r.ref FuncData).modify ({ · with typeParams := a[1]! })
    return x
  | op => (← intrHook.get) op a
partial_fixpoint
where
  awaitable (v : Value) : M Bool := do
    match v with
    | .gen 1 _ => return true
    | .gen 0 r => isIterCoro r
    | .iter .. => return true
    | _ => return (← special v "__await__").isSome
  partial_fixpoint

/-- The items of a dict display from `i` on, into `d`. -/
def evalPairs (p : Nat) (ps : @& Array (Option E × E)) (i : Nat) (d : Dict) (fr : @& Frame) : M Dict := do
  let some (k, v) := ps[i]? | return d
  match k with
  | some k =>
    let k ← eval fr k
    let v ← eval fr v
    setPos p
    evalPairs p ps (i + 1) (← dictSet d k v) fr
  | none =>
    let v ← eval fr v
    setPos p
    evalPairs p ps (i + 1) (← dictAnd d v) fr
partial_fixpoint

/-- A display of a set with a star or many items: what stands before the first star is put in once it is known, the rest one by one. -/
def evalSet (fr : @& Frame) (p : Nat) (es : @& Array E) : M Value := do
  let mut first := #[]
  let mut s := PSet.empty
  let mut built : Bool := es.size > 30
  for e in es do
    match e with
    | .star q x =>
      let v ← eval fr x
      setPos q
      if !built then
        for x in first do s ← setAdd s x
        built := true
      s ← setJoin s v
    | _ =>
      let v ← eval fr e
      if built then
        setPos p
        s ← setAdd s v
      else first := first.push v
  newSet s
partial_fixpoint

def evalStar (fr : @& Frame) (es : @& Array E) : M (Array Value) := do
  let mut a := Array.mkEmpty es.size
  for e in es do
    match e with
    | .star p x =>
      let v ← eval fr x
      setPos p
      if !(← iterable v) then typeError s!"Value after * must be an iterable, not {← typeName v}"
      a := a ++ (← toArr v a.size)
    | _ => a := a.push (← eval fr e)
  return a
partial_fixpoint

def plainKw (fr : @& Frame) (kw : @& Array (Option String × E)) (i : Nat) (out : Kw) : M Kw := do
  if h : i < kw.size then
    match kw[i] with
    | (n, e) => plainKw fr kw (i + 1) (out.push (n.getD "", ← eval fr e))
  else return out
partial_fixpoint

def evalKw (fr : @& Frame) (p : Nat) (f : Option Value) (kw : Array (Option String × E)) : M Kw := do
  let who : M String := match f with | some f => funcStr f | none => pure "__build_class__()"
  let twice {α : Type} (n : String) : M α := do typeError s!"{← who} got multiple values for keyword argument '{n}'"
  let mut out : Kw := #[]
  -- the keys so far, from the first that is not a plain text: only a dictionary can tell then what is given twice
  let mut keys : Option Dict := none
  let mut texts := true
  for (n, e) in kw do
    let v ← eval fr e
    match n with
    | some n =>
      if out.any fun (m, _) => m == n then
        setPos p
        if let some d := keys then if (← dictGet? d (mkText n)).isNone then
          keys := some (← dictSet d (mkText n) .none)
          out := out.push (n, v)
          continue
        twice n
      if let some d := keys then keys := some (← dictSet d (mkText n) .none)
      out := out.push (n, v)
    | none =>
      setPos p
      let some items ← mapItems? v | typeError s!"{← who} argument after ** must be a mapping, not {← typeName v}"
      if keys.isNone && items.any fun (k, _) => !(k matches .str _ | .wide _) then keys := some (out.foldl (fun d (n, _) => d.setStr n .none) .empty)
      if keys.isSome then
        for (k, x) in items do
          let d := keys.getD .empty
          let h ← hashV k
          if (← d.find h k eqv).isSome then twice (← strV k)
          keys := some (d.push h k .none)
          if k.prim matches .str _ | .wide _ then out := out.push (← argName k, x) else texts := false
        continue
      -- the names of a dict are not repeated: they are compared with those before it only
      let before := if v matches .dict _ then out.size else out.size + items.size
      let set : Std.HashSet String := if before * items.size > 1000 then out.foldl (fun h x => h.insert x.1) {} else {}
      let useSet := !set.isEmpty && v matches .dict _
      for (k, x) in items do
        if let some s := k.text? then
          if if useSet then set.contains s else before != 0 && out.any (·.1 == s) (stop := min before out.size) then twice s
          out := out.push (s, x)
  if !texts then typeError "keywords must be strings"
  return out
partial_fixpoint

def loopComp (fr : @& Frame) (p : Nat) (t : @& T) (it : Value) (ifs : Array E) (gens : Array G) (i : Nat) (leaf : @& Leaf) : M Unit := do
  setPos p
  if ← tracing.get then traceIn fr p
  match ← nextV it with
  | .unbound => return
  | v =>
    if ← attending then
      -- there may be no statement for a long time
      runPending
      attendOf v
      setPos p
    assign fr t v
    if ← conds 0 then
      if h : i + 1 < gens.size then
        let .mk q t2 it2 ifs2 := gens[i + 1]
        let v ← eval fr it2
        setPos q
        loopComp fr q t2 (← getIter v) ifs2 gens (i + 1) leaf
      else match leaf with
        | .list acc e => listPush acc.ref (← eval fr e)
        | .set acc e => do
          let v ← eval fr e
          setPut acc (← hashV v) v
        | .dict d k e => do
          let k ← eval fr k
          dictSetR d k (← eval fr e)
    if ← tracing.get then traceLine fr p true
    loopComp fr p t it ifs gens i leaf
partial_fixpoint
where
  conds (j : Nat) : M Bool := do
    if h : j < ifs.size then
      if ← evalCond fr ifs[j] then conds (j + 1) else return false
    else return true
  partial_fixpoint

def evalClass (fr : @& Frame) (code : Code) (p : Nat) (bases : Array E) (kw : Array (Option String × E)) : M Value := do
  let orig ← evalStar fr bases
  if kw.isEmpty then
    setPos p
    classWith fr code p orig #[]
  else
    let kwv ← evalKw fr p none kw
    setPos p
    withNames (classWith fr code p orig kwv)
partial_fixpoint

def classWith (fr : @& Frame) (code : Code) (p : Nat) (orig : Array Value) (kwv : Kw) : M Value := do
  let raw ← fr.locals.get
  let caps := code.info.caps.map fun (p, _) => raw[p]!
  match ← builtinOf fr.builtins "__build_class__" with
  | .unbound => raise "NameError" "__build_class__ not found"
  | f =>
    if f matches .bi "__build_class__" .. then if (← funcWatch.get).isNone then return ← buildClass code caps fr.globals (← builtinsIn fr) code.info.name orig kwv p
    -- replaced by the program, or the function that is made for the body of the class is watched
    let g ← newFunc { code := ← observed code, defaults := #[], caps, globals := fr.globals, attrs := ← mkU Dict.empty, name := code.info.name, qual := code.info.qual, builtins := ← builtinsIn fr }
    callKw f (#[g, mkText code.info.name] ++ orig) kwv
partial_fixpoint

def buildClass (code : Code) (caps : Array Value) (globals builtins : U) (name : String) (orig : Array Value) (kwv : Kw) (p : Nat) : M Value := do
  let i := code.info
  let mut bs := #[]
  let mut changed := false
  for b in orig do
    match b with
    | .cls _ => bs := bs.push b
    | _ => match ← tryAttr b "__mro_entries__" with
      | some f => match ← call f #[.tuple orig] with
        | .tuple a => bs := bs ++ a; changed := true
        | _ => typeError "__mro_entries__ must return a tuple"
      | none => bs := bs.push b
  let given := kwv.find "metaclass"
  let kwv := if given.isSome then kwv.filter (·.1 != "metaclass") else kwv
  let mt ← metaFor given bs
  let nsv ← match ← (if isCls mt typeT then pure none else tryAttr mt "__prepare__") with
    | some p => callKw p #[mkText name, .tuple bs] kwv
    | none => pure (.dict (← mkU Dict.empty))
  let (ns, nsObj) ← match nsv with
    | .dict ns => pure (ns, Value.unbound)
    | _ => do
      if (← special nsv "__getitem__").isNone then
        typeError s!"{← (match mt with | .cls _ => clsName mt | _ => pure "<metaclass>")}.__prepare__() must return a mapping, not {← typeName nsv}"
      pure (match nsv.prim with | .dict r => r | _ => globals, nsv)
  let code ← if ← isSeen code then traced code else observed code
  let i := code.info
  let locals ← mkLocals i #[] caps
  let fr' : Frame := { locals := ← mkCell locals, globals, ns := some ns, code, back := ← curFrame.get, callPos := p, nsObj, builtins }
  let dcell ← classdictOf fr'
  let r ← runSeen fr'
  -- bytecode returns the cell, after storing it in the namespace
  let hasClass := i.hasClass || r matches .cell _
  let first := (← fr'.locals.get)[0]?.getD .none
  let cell := if r matches .cell _ then r else first
  let put (n : String) (v : Value) : M Unit := if nsObj matches .unbound then putStr ns n v else setitem nsObj (mkText n) v
  if let some u := dcell then put "__classdictcell__" (cellV (.cell u))
  if i.hasClass then put "__classcell__" (cellV cell)
  if changed then put "__orig_bases__" (.tuple orig)
  let c ← if isCls mt typeT then newClass mt name bs ns kwv
    else callKw mt #[mkText name, .tuple bs, nsv] kwv
  if hasClass then
    if let .cell u := cell then
      if c matches .cls _ then
        match ← (u.ref Value).get with
        | .unbound => raise "RuntimeError" s!"__class__ not set defining {strRepr name} as {← reprV c}. Was __classcell__ propagated to type.__new__?"
        | v => if !(← v.is c) then typeError s!"__class__ set to {← reprV v} defining {strRepr name} as {← reprV c}"
  return c
partial_fixpoint

def assign (fr : @& Frame) (t : @& T) (v : Value) : M Unit := do
  match t with
  | .loc i => setLoc fr i v
  | .glob n => putStr fr.globals n v
  | .name n => match fr.nsObj with
    | .unbound => putStr (fr.ns.getD fr.globals) n v
    | o => setitem o (mkText n) v
  | .attr p o n => do
    let o ← quick evalB fr o
    setPos p
    store o n v
  | .sub p o i => do
    let o ← quick evalB fr o
    let i ← quick evalB fr i
    setPos p
    setitem o i v
  | .seq p ts star => do
    setPos p
    match star with
    | none =>
      assignAll fr ts (← unpack v ts.size false) 0
    | some k =>
      let xs ← unpack v (ts.size - 1) true k
      let after := ts.size - k - 1
      for i in [0:k] do assign fr ts[i]! xs[i]!
      assign fr ts[k]! (← mkList (xs.extract k (xs.size - after)))
      for i in [0:after] do assign fr ts[k + 1 + i]! xs[xs.size - after + i]!
  | .drop => pure ()
  | .at_ p t => do
    setPos p
    if ← attending then attendIn fr p
    assign fr t v
partial_fixpoint

def assignAll (fr : @& Frame) (ts : @& Array T) (xs : @& Array Value) (i : Nat) : M Unit := do
  if h : i < ts.size then
    assign fr ts[i] xs[i]!
    assignAll fr ts xs (i + 1)
partial_fixpoint

/-- The same value given to several targets. -/
def assignEach (fr : @& Frame) (ts : @& Array T) (v : @& Value) (i : Nat) : M Unit := do
  if h : i < ts.size then
    assign fr ts[i] v
    assignEach fr ts v (i + 1)
partial_fixpoint

def delTarget (fr : @& Frame) (t : @& T) : M Unit := do
  match t with
  | .loc i => do
    if (← rawLoc fr i) matches .unbound then unboundLoc fr i "" 0
    setLoc fr i .unbound
  | .glob n => delName fr.globals n
  | .name n => match fr.nsObj with
    -- whatever happened, as in CPython
    | .unbound => try delName (fr.ns.getD fr.globals) n catch _ => nameError n
    | o => try delitem o (mkText n) catch _ => nameError n
  | .attr p o n => do
    let o ← eval fr o
    setPos p
    delattr o n
  | .sub p o i => do
    let o ← eval fr o
    let i ← eval fr i
    setPos p
    delitem o i
  | .seq _ ts _ => ts.forM (delTarget fr ·)
  | .at_ p t => do
    if !(t matches .seq ..) then
      setPos p
      if ← attending then attendIn fr p
    delTarget fr t
  | .drop => pure ()
partial_fixpoint
where
  delName (d : U) (n : String) : M Unit := do
    if !(← dropStr d n) then nameError n
  partial_fixpoint

/-- Unbind the name of an `except … as` clause. -/
def unbind (fr : @& Frame) (t : Option T) : M Unit := do
  match t with
  | none => pure ()
  | some (.loc i) => setLoc fr i .unbound
  | some (.name n) => match fr.nsObj with
    | .unbound => discard <| dropStr (fr.ns.getD fr.globals) n
    | o => try delitem o (mkText n) catch _ => pure ()
  | some (.glob n) => discard <| dropStr fr.globals n
  | _ => pure ()
partial_fixpoint

def execBlock (fr : @& Frame) (b : @& Block) : M Flow := execFrom fr b 0
partial_fixpoint

/-- The statements of a block from the `i`th on. -/
def execFrom (fr : @& Frame) (b : @& Block) (i : Nat) : M Flow := do
  let .mk ss lines _ := b
  if h : i < ss.size then
    let p := lines[i]!
    if ← attending then
      -- what the statement before this one released ends at its line
      runPending
      setPos p
      match ← attendBlock fr b p with
      | .jump 0 =>
        let f ← try execB fr ss[i] catch e => match ← jumpOf fr e with
          | some l => pure (Flow.jump l)
          | none => throw e
        step b f i
      | f => return f
    else setPos p; match ← execB fr ss[i] with
      | .next => if i + 1 < ss.size then execFrom fr b (i + 1) else return .next
      | .jump l => jumpIn fr b l
      | f => return f
  else return .next
partial_fixpoint
where
  @[inline] step (b : @& Block) (f : Flow) (i : Nat) : M Flow := do
    match f with
    | .next => execFrom fr b (i + 1)
    | .jump l => jumpIn fr b l
    | f => return f
  partial_fixpoint

/-- Outcome of the jump asked by a trace function, or `.jump 0` if there is none. -/
def attendBlock (fr : @& Frame) (b : @& Block) (p : Nat) : M Flow := do
  match ← attendJ fr p with
  | some l => jumpIn fr b l
  | none => setPos p; return .jump 0
partial_fixpoint

/-- Go on at another line of a block. -/
def jumpIn (fr : @& Frame) (b : @& Block) (l : Nat) : M Flow := do
  match stackTo b l [] with
  | none => return .jump l
  | some ks => runStack fr ks (.ok .next)
partial_fixpoint

/-- Run with an explicit control stack, after a jump. -/
def runStack (fr : @& Frame) (ks : List K) (flow : Except Value Flow) : M Flow := do
  match ks, flow with
  | [], .ok f => return f
  | [], .error e => rethrow e
  | _, _ => match ← genStep fr ks flow with
    | .go s f => runStack fr s f
    | .stop (.done (.ok v)) => return .ret v
    | .stop (.done (.error e)) => rethrow e
    | .stop (.yield ..) => raise "SystemError" "unexpected yield"
partial_fixpoint

def stopped (fr : @& Frame) (it : Value) : M Unit := do
  let v ← match it with
    | .gen _ r => return ← traceStop fr it (← (r.ref GenState).get).ret false
    | _ => pure .none
  traceStop fr it v false
partial_fixpoint

def forLoop (fr : @& Frame) (p : Nat) (t : @& T) (body : @& Block) (it : Value) : M Flow := do
  setPos p
  match ← nextV it with
  | .unbound =>
    if ← tracing.get then stopped fr it; monTo fr Mon.branch 0
    return .next
  | v =>
    if ← attending then memSee v; monTo fr Mon.branch p
    match t with | .loc i => setLoc fr i v | t => assign fr t v
    match ← execFrom fr body 0 with
    | .next | .cont =>
      if ← attending then if let some l ← attendJ fr p true then return .jump l
      forLoop fr p t body it
    | .jump l => if l == posLine p then forLoop fr p t body it else return .jump l
    | f => return f
partial_fixpoint

/-- Iterate over a list without an iterator object: nothing could reach it. -/
def listLoop (fr : @& Frame) (p : Nat) (t : @& T) (body : @& Block) (l : @& U) (i : Nat) : M Flow := do
  setPos p
  match (← rdList l)[i]? with
  | none =>
    if ← attending then monTo fr Mon.branch 0
    return .next
  | some v =>
    if ← attending then memSee v; monTo fr Mon.branch p
    match t with | .loc i => setLoc fr i v | t => assign fr t v
    match ← execFrom fr body 0 with
    | .next | .cont =>
      if ← attending then if let some l ← attendJ fr p true then return .jump l
      listLoop fr p t body l (i + 1)
    | .jump k => if k == posLine p then listLoop fr p t body l (i + 1) else return .jump k
    | f => return f
partial_fixpoint

def tupLoop (fr : @& Frame) (p : Nat) (t : @& T) (body : @& Block) (a : @& Array Value) (i : Nat) : M Flow := do
  setPos p
  if ← attending then monTo fr Mon.branch (if i < a.size then p else 0)
  if h : i < a.size then
    assign fr t a[i]
    match ← execFrom fr body 0 with
    | .next | .cont =>
      if ← attending then if let some l ← attendJ fr p true then return .jump l
      tupLoop fr p t body a (i + 1)
    | .jump k => if k == posLine p then tupLoop fr p t body a (i + 1) else return .jump k
    | f => return f
  else return .next
partial_fixpoint

def rangeLoop (fr : @& Frame) (p : Nat) (t : @& T) (body : @& Block) (x step : Int) (n : Nat) : M Flow := do
  match n with
  | 0 =>
    if ← attending then setPos p; monTo fr Mon.branch 0
    return .next
  | n + 1 =>
    if ← attending then setPos p; monTo fr Mon.branch p
    match t with
    | .loc i => setInt fr i x
    | _ => assign fr t (.int x)
    match ← execFrom fr body 0 with
    | .next | .cont =>
      if ← attending then if let some l ← attendJ fr p true then return .jump l
      setPos p
      rangeLoop fr p t body (x + step) step n
    | .jump l => if l == posLine p then rangeLoop fr p t body (x + step) step n else return .jump l
    | f => return f
partial_fixpoint

def iteTraced (fr : @& Frame) (c : @& E) (a b : @& Block) : M Flow := do
  let p ← curPos.get
  let b' := if ← evalCond fr c then a else b
  if ← tracing.get then monBranch fr p b'
  let r ← execBlock fr b'
  if ← tracing.get then if r matches .next then if b.size > 0 && a.size > 0 && Mon.first b' 0 == Mon.first a 0 then monSkip fr p
  return r
partial_fixpoint

def whileLoop (fr : @& Frame) (p : Nat) (c : @& E) (body orelse : @& Block) : M Flow := do
  let t ← evalCond fr c
  if ← attending then monBranch fr p (if t then body else orelse)
  if t then
    match ← execFrom fr body 0 with
    | .next | .cont =>
      if ← attending then if let some l ← attendJ fr p true then return .jump l
      setPos p
      whileLoop fr p c body orelse
    | .brk => return .next
    | f => return f
  else execFrom fr orelse 0
partial_fixpoint

def exec (fr : @& Frame) (s : @& S) : M Flow := execB fr s
partial_fixpoint

def execB (fr : @& Frame) (s : @& S) : M Flow := do
  match s with
  | .expr e => do
    letEnd (← eval fr e)
    -- a signal that arrived during a call is handled within the statement
    if ← hailed then (← attendHook.get)
    return .next
  | .assign ts e => do
    if h : ts.size = 1 then
      match ts[0], e with
      | .seq p ts none, .tuple es => do
        if es.size == ts.size && !(← attending) && !(es.any (· matches .star ..)) then
          let xs ← evalArgs fr es (Array.mkEmpty es.size) 0
          setPos p
          assignAll fr ts xs 0
          return .next
        let v ← evalRare fr (.tuple es)
        if ← attending then attendOf v
        assign fr (.seq p ts none) v
        return .next
      | .loc i, .bin p op a b => do
        let x ← quick evalB fr a
        let y ← quick evalB fr b
        match op, x, y with
        | .add, .int m, .int n => setInt fr i (m + n)
        | .sub, .int m, .int n => setInt fr i (m - n)
        | .mult, .int m, .int n => setInt fr i (m * n)
        | .add, .float m, .float n => setLoc fr i (.float (m + n))
        | .sub, .float m, .float n => setLoc fr i (.float (m - n))
        | .mult, .float m, .float n => setLoc fr i (.float (m * n))
        | _, _, _ => do
          setPos p
          let v ← binop op x y
          if ← attending then attendOf v
          setLoc fr i v
        return .next
      | t, e => do
        let v ← quick evalB fr e
        if ← attending then attendOf v
        match t with
        | .loc i => setLoc fr i v
        | t => assign fr t v
        return .next
    else
      let v ← quick evalB fr e
      if ← attending then attendOf v
      assignEach fr ts v 0
      return .next
  | .ret e =>
    let v ← quick evalB fr e
    if ← attending then attendOf v
    return .ret v
  | .ite c a b => do
    if ← attending then iteTraced fr c a b else
    if ← evalCond fr c then execFrom fr a 0 else execFrom fr b 0
  | .aug (.loc i) op e _ => do
    let p ← curPos.get
    let x ← getLoc fr i "" p
    let y ← quick evalB fr e
    match op, x, y with
    | .add, .int a, .int b => setInt fr i (a + b)
    | .sub, .int a, .int b => setInt fr i (a - b)
    | .add, .float a, .float b => setLoc fr i (.float (a + b))
    | .add, .text ⟨a, ha⟩, .text ⟨b, hb⟩ =>  -- one form: the other goes the general way
      -- one of the two itself if the other is empty
      if b.isEmpty then setLoc fr i x else if a.isEmpty then setLoc fr i y else
        -- drop the slot's reference first, so appending can happen in place
        setLoc fr i .none
        if a.utf8ByteSize + b.utf8ByteSize > 0x40000 then
          if let .error e := ← (textRoom a b.utf8ByteSize).toBaseIO then
            setLoc fr i (.str a (h := ha))
            throw e
        setLoc fr i (.str (a ++ b) (h := ha.append hb))
      if ← attending then seenLoc fr i
    | _, _, _ =>
      setPos p
      setLoc fr i (← augment op x y)
      if ← attending then seenLoc fr i
    return .next
  | .loop c body orelse => do whileLoop fr (← curPos.get) c body orelse
  | .for_ p t it body orelse => do
    let v ← eval fr it
    match ← (match v with
      | .range a b s => rangeLoop fr p t body a s (rangeLen a b s)
      | .list l => if onlyStarred it then forLoop fr p t body v else listLoop fr p t body l 0
      | .tuple a => if onlyStarred it then forLoop fr p t body v else tupLoop fr p t body a 0
      | _ => do
        setPos p
        forLoop fr p t body (← if onlyStarred it then pure v else getIter v) : M Flow) with
    | .next => execFrom fr orelse 0
    | .brk => return .next
    | f => return f
  | .pass => return .next
  | .brk => return .brk
  | .cont => return .cont
  | _ => execRare fr s
partial_fixpoint

def execRare (fr : @& Frame) (s : @& S) : M Flow := do
  match s with
  | .aug t op e back => do
    let p ← curPos.get
    let step (x y : Value) : M Value := do setPos p; augment op x y
    match t with
    | .glob n => do
      let x ← lookupGlobal fr n p
      assign fr t (← step x (← quick evalB fr e))
    | .name n => do
      let x ← eval fr (.name n none p)
      assign fr t (← step x (← quick evalB fr e))
    | .attr q o n => do
      let o ← quick evalB fr o
      setPos q
      -- here and below: CPython's stack has the object twice while the old value is read
      let o' ← oneMore o
      let x ← fetch o n
      held o'
      let r ← step x (← quick evalB fr e)
      setPos back
      store o n r
    | .sub q o i => do
      let o ← quick evalB fr o
      let i ← quick evalB fr i
      setPos q
      let o' ← oneMore o
      let x ← getitem o i
      held o'
      let r ← step x (← quick evalB fr e)
      setPos back
      setitem o i r
    | .loc _ | .seq .. | .drop | .at_ .. => typeError "illegal target for augmented assignment"
    return .next
  | .setupAnn => do
    match fr.nsObj with
    | .unbound =>
      let d := fr.ns.getD fr.globals
      if ((← rdDict d).getStr? "__annotations__").isNone then modDict d (·.setStr "__annotations__" (.dict (← mkU Dict.empty)))
    | o =>
      try discard <| getitem o (.lit "__annotations__")
      catch e => if ← isExc e "KeyError" then setitem o (.lit "__annotations__") (.dict (← mkU Dict.empty)) else throw e
    return .next
  | .with_ p ctx t body => do
    let m ← eval fr ctx
    setPos p
    let (v, ex) ← enterCtx m
    let r ← try
        if let some t := t then assign fr t v
        let f ← execBlock fr body
        -- a signal that came in the last statement is for `__exit__`
        if ← hailed then (← attendHook.get)
        pure (Except.ok f)
      catch e => pure (.error e)
    match r with
    | .ok (.jump l) => if l != posLine p then return .jump l else setPos p; leaveCtx m ex; return .next
    | .ok f =>
      if ← attending then if let some l ← attendJ fr p (leaving := true) then return .jump l
      setPos p
      leaveCtx m ex
      return f
    | .error e =>
      if let some l ← jumpOf fr e then return .jump l
      if ← exitCtx fr p m ex e then letEnd e; return .next else rethrow e
  | .try_ body hs orelse fin star => do
    if fin.size == 0 then execTry fr body hs orelse star
    else
      let r ← try Except.ok <$> execTry fr body hs orelse star catch e => pure (.error e)
      match r with
      | .ok f@(.jump _) => return f
      | .ok f =>
        match ← execBlock fin (fr := fr) with
        | .next => return f
        | f => return f
      | .error e =>
        caughtAt fr e
        monHandled fr e
        let saved ← enterHandler e
        let r ← try Except.ok <$> execBlock fin (fr := fr) catch e2 => caughtAt fr e2; pure (.error e2)
        leaveHandler saved
        match r with
        | .ok .next =>
          monReraise fr e true
          leftAt fr (lastPos fin)
          rethrow e
        | .ok f => letEnd e; return f
        | .error e2 => monReraise fr e2; rethrow e2
  | .raise e cause => do
    match e with
    | none => match ← curExc.get with
      | .none => raise "RuntimeError" "No active exception to reraise"
      | e =>
        if ← tracing.get then mon fr Mon.reraise #[e]
        rethrow e
    | some e =>
      let p ← curPos.get
      let v ← eval fr e
      let c ← cause.mapM (eval fr ·)
      setPos p
      let x ← toExc v
      if let some c := c then
        let c ← match c with
          | .none => pure .none
          | c => toExc c "exception causes must derive from BaseException"
        if let .exc r := x.prim then modExc r ({ · with cause := c, suppress := true })
      setContext x (← curExc.get)
      throw x
  | .assert e m => do
    let p ← curPos.get
    if !(← truthy (← eval fr e)) then
      let a ← m.toArray.mapM (eval fr ·)
      setPos p
      throw (← mkExc (excT "AssertionError") a)
    return .next
  | .del ts => do ts.forM (delTarget fr ·); return .next
  | .import_ n full t => do
    let m ← doImport fr n .none 0
    -- `import a.b as c` binds the submodule
    let m ← if full && !(m matches .none) then (n.splitOn ".").tail.foldlM importAttr m else pure m
    assign fr t m
    return .next
  | .importFrom m level names => do
    let md ← doImport fr m (.tuple (names.map fun (n, _) => mkText n)) level
    for (n, t) in names do assign fr t (← importAttr md n)
    return .next
  | .importStar m level => do
    let md ← doImport fr m (.tuple #[.lit "*"]) level
    for n in ← starNames md do assign fr (.name n) (← getattr md n)
    return .next
  | .match_ e cs => do
    match ← findCase fr (← eval fr e) cs with
    | some b => execBlock fr b
    | none => return .next
  | .yield_ .. | .yieldFrom .. => raise "SystemError" "yield outside a generator"
  | .run _ => match ← (← codeHook.get) fr none (.ok .next) with
    | .stop (.done (.ok v)) => return .ret v
    | .stop (.done (.error e)) => throw e
    | _ => raise "SystemError" "yield outside a generator"
  | _ => exec fr s
partial_fixpoint

/-- `__import__`, unless the program replaced it. -/
def doImport (fr : @& Frame) (n : String) (fromlist : Value) (level : Nat) : M Value := do
  match ← builtinOf fr.builtins "__import__" with
  | .unbound => raise "ImportError" "__import__ not found"
  | .bi "__import__" 0 _ => do
    let full ← absName fr.globals n level
    let hook ← importHook.get
    match fromlist with
    | .none =>
      let m ← hook full
      if !hasChar full '.' then return m else return ← hook (full.splitOn ".").head!
    | .tuple _ =>
      let m ← hook full
      -- submodules named in the list are imported too
      if ← isPackage m then submodules m fromlist
      return m
    | _ => return .none
  | f =>
    let l ← match fr.nsObj with | .unbound => pure (match fr.ns with | some n => .dict n | none => if fr.code.info.flags &&& 2 == 0 then .dict fr.globals else .none) | o => pure o
    call f #[mkText n, ← globalsOf fr.globals fr.builtins, l, fromlist, .int level]
partial_fixpoint

def execTry (fr : @& Frame) (body : @& Block) (hs : Array H) (orelse : Block) (star : Bool) : M Flow := do
  (execBlock fr body).cases (fun | .next => execBlock fr orelse | f => return f) fun e => do
    if hs.isEmpty then throw e
    caughtAt fr e
    monHandled fr e
    if star then return ← execStar fr hs e
    let saved ← enterHandler e
    let r ← try handle hs e 0 catch e2 => caughtAt fr e2; pure (.error e2)
    leaveHandler saved
    letEnd e
    match r with
    | .ok f => return f
    | .error e2 =>
      monReraise fr e2
      rethrow e2
partial_fixpoint
where
  handle (hs : Array H) (e : Value) (i : Nat) : M (Except Value Flow) := do
    if h : i < hs.size then
      let .mk p ty name body := hs[i]
      if ← attending then attendIn fr p
      setPos p
      let ok ← match ty with
        | none => pure true
        | some t => do
          let ok ← excMatches e (← eval fr t)
          if ← tracing.get then monTo fr Mon.branch (if ok then Mon.first body p else match hs[i + 1]? with | some (.mk q ..) => q | none => p)
          pure ok
      if !ok then return ← handle hs e (i + 1)
      match name with
      | none => .ok <$> execBlock fr body
      | some t =>
        assign fr t e
        let r ← try Except.ok <$> execBlock fr body catch e2 => caughtAt fr e2; monReraise fr e2; pure (.error e2)
        unbind fr name
        return r
    else
      if ← tracing.get then mon fr Mon.reraise #[e]
      leftAt fr (← curPos.get)
      return .error e
  partial_fixpoint

/-- `except*`: each clause handles its part of the group. -/
def execStar (fr : @& Frame) (hs : Array H) (e : Value) : M Flow := do
  let saved ← enterHandler e
  let r ← try
      let mut rest := e
      let mut raised := #[]
      for h in hs do
        let .mk p ty name body := h
        if rest matches .none then break
        if ← attending then attendIn fr p
        setPos p
        let t ← match ty with | some t => eval fr t | none => pure baseExcT
        setPos p
        let (hit, other) ← matchStar fr rest t
        rest := other
        if ← attending then monTo fr Mon.branch (if hit matches .none then p else Mon.first body p)
        if hit matches .none then continue
        curExc.set hit
        if let some n := name then assign fr n hit
        try discard <| execBlock fr body
        catch x =>
          caughtAt fr x
          if ← attending then runPending
          raised := raised.push x
        curExc.set e
        unbind fr name
      let out ← finishStar e rest raised
      if ← attending then monTo fr Mon.branch (← curPos.get)
      pure out
    catch e2 => caughtAt fr e2; pure (some e2)
  leaveHandler saved
  match r with
  | none => return .next
  | some e => monReraise fr e true; rethrow e
partial_fixpoint

def findCase (fr : @& Frame) (v : Value) (cs : Array C) : M (Option Block) := do
  for c in cs do
    let .mk q p g b := c
    if ← attending then setPos q; attendIn fr q
    let binds ← mkCell (#[] : Array (T × Value))
    if ← matchP fr binds p v then
      for (t, v) in ← binds.get do assign fr t v
      if ← (match g with | some g => do truthy (← eval fr g) | none => pure true) then return some b
  return none
partial_fixpoint

def matchP (fr : @& Frame) (binds : Cell (Array (T × Value))) (p : @& P) (v : Value) : M Bool := do
  match p with
  | .wild => return true
  | .val p e => match ← eval fr e with
    | x@.none | x@(.bool _) => if e matches .const _ then return (← v.is x) else setPos p; eqv v x
    | x => setPos p; eqv v x
  | .cap t q => do
    if let some q := q then if !(← matchP fr binds q v) then return false
    binds.modify (·.push (t, v))
    return true
  | .star _ => return false
  | .or ps => do
    let n := (← binds.get).size
    for q in ps do
      if ← matchP fr binds q v then return true
      binds.modify (·.extract 0 n)
    return false
  | .seq p ps => do
    setPos p
    let isSeq ← match v with
      | .tuple _ | .list _ | .range .. | .mview _ => pure true
      | _ => isSeqMap v 1
    if !isSeq then return false
    if anyItems ps then return true
    let len ← pyLen v
    let part (i j : Nat) : M (Array Value) := do
      match v with
      | .tuple a => return a.extract i j
      | .list r => return (← rdList r).extract i j
      | _ => (Array.range (j - i)).mapM fun k => getitem v (.int ((i + k : Nat) : Int))
    match ps.findIdx? fun p => match p with | .star _ => true | _ => false with
    | none =>
      if len != ps.size then return false
      if ps.all fun p => p matches .wild then return true
      let xs ← unpack v ps.size false
      for h : i in [0:ps.size] do if !(← matchP fr binds ps[i] xs[i]!) then return false
      return true
    | some k =>
      if len + 1 < ps.size then return false
      let after := ps.size - k - 1
      let xs ← part 0 k
      for i in [0:k] do if !(← matchP fr binds ps[i]! xs[i]!) then return false
      if let .star (some t) := ps[k]! then binds.modify (·.push (t, .none))
      let slot := (← binds.get).size - 1
      if let .star (some t) := ps[k]! then
        let mid ← mkList (← part k (len - after))
        binds.modify (·.set! slot (t, mid))
      let ys ← part (len - after) len
      for i in [0:after] do if !(← matchP fr binds ps[k + 1 + i]! ys[i]!) then return false
      return true
  | .map p ks ps rest => do
    setPos p
    let isD ← match v with
      | .dict _ | .mproxy _ => pure true
      | _ => isSeqMap v 2
    if !isD then return false
    if ks.size > 0 then if (← pyLen v) < ks.size then return false
    let keys ← ks.mapM (eval fr ·)
    setPos p
    let some vals ← mapValues v keys | return false
    for h : i in [0:ps.size] do if !(← matchP fr binds ps[i] vals[i]!) then return false
    if let some t := rest then
      let r ← mkU Dict.empty
      dictUpdate r v (onlyMap := true)
      for k in keys do if (← dictDel r k).isNone then keyError k
      binds.modify (·.push (t, .dict r))
    return true
  | .cls p c pos names pats => do
    let c ← eval fr c
    setPos p
    let some attrs ← classAttrs v c pos.size names | return false
    let all := pos ++ pats
    for h : i in [0:all.size] do if !(← matchP fr binds all[i] attrs[i]!) then return false
    return true

-- ------------------------------------------------------------
-- Functions
-- ------------------------------------------------------------
partial_fixpoint

def runBody (fr : @& Frame) : M Value := do
  let d ← depth.get
  if d ≥ (← recLimit.get) then goOn; raise "RecursionError" "maximum recursion depth exceeded" else
  setPosPrim depth.ref (d + 1)
  enterFrame curFrame.ref fr
  (bodyValue fr).cases (err := bodyError fr d) fun v => do
    setPosPrim depth.ref d
    if ← hasFrameObj fr then
      markPos fr (← curPos.get)
      setPos fr.callPos
      leaveFrame curFrame.ref fr
      goOn
      return v
    setPos fr.callPos
    leaveFrame curFrame.ref fr
    return v
partial_fixpoint

/-- `runBody` for code that may have events of its own, or be called by such code. -/
def runSeen (fr : @& Frame) : M Value := do
  if !(← Mon.watching.get) then return ← runBody fr
  runOther fr .unbound
partial_fixpoint

/-- `runSeen` of a frame of the function `func`, while `Mon.watching` is set. -/
@[noinline] def runOther (fr : @& Frame) (func : Value) : M Value := do
  if (← frameEval.get) != 0 then
    return ← evaluated { fr, func, run := .body fr }
  runWatched fr
partial_fixpoint

def runWatched (fr : @& Frame) : M Value := do
  if !(← isSeen fr.code) then return ← runBody fr
  traceIfSeen (some fr) true
  let v ← runBody fr
  goOn
  return v
partial_fixpoint

def bodyValue (fr : @& Frame) : M Value := do
  if ← tracing.get then bodyTraced fr else
  let v ← bodyFrom fr fr.code.body 0
  if ← attending then bodyLast fr v else return v
partial_fixpoint

/-- What the last statement of a body released ends while the function is still there, as in CPython; its variables do so once it is left. -/
@[noinline] def bodyLast (fr : @& Frame) (v : Value) : M Value := do
  runPending
  if ← tracing.get then traceLeave fr v
  return v
partial_fixpoint

/-- What the statements of a body return, from the `i`th on: `execFrom`, without an object for the value of a `return` that stands in no other statement. -/
def bodyFrom (fr : @& Frame) (b : @& Block) (i : Nat) : M Value := do
  let .mk ss lines _ := b
  if h : i < ss.size then
    if ← attending then valueOf (← execFrom fr b i) else
    setPos lines[i]!
    match ss[i] with
    | .ret e =>
      let v ← quick evalB fr e
      if ← attending then attendOf v
      return v
    | s => match ← execB fr s with
      | .next => bodyFrom fr b (i + 1)
      | .jump l => valueOf (← jumpIn fr b l)
      | f => valueOf f
  else return .none
partial_fixpoint
where
  @[inline] valueOf (f : Flow) : M Value := match f with | .ret v => return v | _ => return .none
  partial_fixpoint

def bodyTraced (fr : @& Frame) : M Value := do
  let l := max 1 fr.code.info.line
  setPos (if fr.code.info.name == "<module>" then packPos 0 1 0 0 else packPos l l 0 0)
  traceEnter fr
  let v ← match ← execBlock fr fr.code.body with
    | .ret v => pure v
    | _ => pure .none
  if ← tracing.get then traceLeave fr v
  return v
partial_fixpoint

def bodyError (fr : @& Frame) (d : Nat) (e : Value) : M Value := do
  caughtAt fr e
  if ← hasFrameObj fr then markPos fr (← curPos.get)
  if ← tracing.get then
    try
      mon fr Mon.unwind #[e]
      traceLeave fr .none "unwind"
    catch e2 => traceErr.set (some e2)
  depth.set d
  setPos fr.callPos
  curFrame.set fr.back
  goOn
  if let some e2 ← traceErr.get then traceErr.set none; throw e2
  throw e
partial_fixpoint

/-- Where a coroutine is created: `(file, line, function)` of the innermost calls, as many as asked for. -/
def originOfCall : BaseIO Value := do
  let n ← originDepth.get
  if n == 0 then return .none
  let rec go (n : Nat) (f : Option Frame) (pos : Nat) (acc : Array Value) : Array Value :=
    match n, f with
    | n + 1, some f => go n f.back f.callPos (acc.push (.tuple #[mkText f.code.info.file, .int (posLine pos), mkText f.code.info.name]))
    | _, _ => acc
  return .tuple (go n (← curFrame.get) (← curPos.get) #[])
partial_fixpoint

def callFunc (r : U) (args : Array Value) (kw : Kw) : M Value := callFuncB r args kw
partial_fixpoint

def callFuncB (r : U) (args : Array Value) (kw : Kw) : M Value := do
  if ← usualCall r args kw tracing.ref Mon.watching.ref then
    let fr ← openFrame r args curFrame.ref curPos.ref
    finished fr (← runBody fr)
  else if ← plainCall r tracing.ref Mon.watching.ref then
    let fd ← (r.ref FuncData).get
    if fd.vector != 0 then callFuncS r fd args kw else
    let i := fd.code.info
    let a ← bindArgs fd args kw
    let a ← if i.cells.isEmpty && i.caps.isEmpty then pure a else mkLocals i a fd.caps
    let fr ← openFrame r a curFrame.ref curPos.ref
    finished fr (← runBody fr)
  else callFuncS r (← (r.ref FuncData).get) args kw
partial_fixpoint

def callFuncS (r : U) (fd : FuncData) (args : Array Value) (kw : Kw) : M Value := do
  if fd.vector != 0 then return ← (← vectorHook.get) fd.vector (.func r) args kw
  let seen ← isSeen fd.code
  let told ← if seen then isTold fd.code else pure false
  let fd ← if fd.code.info.tracer || told then pure { fd with code := ← traced fd.code } else pure fd
  let i := fd.code.info
  if i.coded && !i.tracer && !told then if !(← readsOdd fd.globals) then
    if let some code ← (← treeHook.get) fd.code then
      (r.ref FuncData).modify (·.withCode code)
      return ← callFuncS r { fd with code } args kw
  let locals ← if i.simple && args.size == i.npos && kw.isEmpty then pure (padArr args (i.slotNames.size + 2))
    else do mkLocals i (← bindArgs fd args kw) fd.caps
  let locals ← mkCell locals
  match i.kind with
  | .plain =>
    let back ← curFrame.get
    let callPos ← curPos.get
    let fr : Frame := { locals, globals := fd.globals, ns := if i.useNs then fd.ns else none, code := fd.code, back, callPos, builtins := fd.builtins }
    finished fr (← if ← Mon.watching.get then runOther fr (.func r) else runBody fr)
  | k =>
    let fr : Frame := { locals, globals := fd.globals, ns := if i.useNs then fd.ns else none, code := fd.code, callPos := ← curPos.get, builtins := fd.builtins }
    if ← Mon.watching.get then genOther r fd k fr else makeGen fd k fr
partial_fixpoint

/-- `makeGen` for a call of the function `r`, while `Mon.watching` is set. -/
@[noinline] def genOther (r : U) (fd : FuncData) (k : CodeKind) (fr : Frame) : M Value := do
  if (← frameEval.get) == 0 then return ← makeGen fd k fr
  modDict (← frameDict fr) (·.setStr "$func" (.func r))
  evaluated { fr, func := .func r, run := .makeGen fd k fr }
partial_fixpoint

/-- The generator or coroutine that a call returns. -/
def makeGen (fd : FuncData) (k : CodeKind) (fr : Frame) : M Value := do
  Gc.tick 0
  let i := fd.code.info
  let kind := match k with | .gen => 0 | .coro => 1 | _ => 2
  let st : GenState := { frame := fr, stack := [.block fd.code.body 0], status := .created, name := fd.name, qual := fd.qual, pos := packPos i.line i.line 0 0 }
  if kind == 1 then
    -- reports coroutines that are never awaited
    let copy ← mkU { st with origin := ← originOfCall }
    let own ← mkOwner (← mkU (Value.gen 1 copy))
    let r ← mkU { ← (copy.ref GenState).get with owner := some own }
    setStatus copy ({ · with addr := r.addr })
    return .gen kind r
  if kind == 2 then return .gen kind (← mkU { st with ident := some (← mkCell ()) })
  return .gen kind (← mkU st)

-- ------------------------------------------------------------
-- Generators
-- ------------------------------------------------------------
partial_fixpoint

/-- Resume a generator with a value, without taking its state apart: the usual case. Tells if it could do so. No exception leaves it, nor `lightGo`, `lightEnd`
and `delegated`: they are in `M` for the sake of their equations. -/
def genLight (r : @& U) (inp : Value) : M Light := do
  let s ← (r.ref GenState).get
  match s.status with
  | .running | .done => return .no
  | .created => if !(inp matches .none) then return .no
  | .suspended => pure ()
  if !(s.exc matches .none) then return .no
  if (← depth.get) ≥ (← recLimit.get) then return .no
  if ← stackLow then return .no
  if ← attending then return .no
  if ← Mon.watching.get then
    if (← frameEval.get) != 0 then return .no
    if ← Mon.watched s.frame.code then return .no
  let kind := match s.frame.code.info.kind with | .agen => 2 | .coro => 1 | _ => 0
  if kind == 2 then return .no
  -- nothing refers to `s` any more when `lightGo` changes the state
  lightGo r kind inp s.frame s.stack s.target s.sub s.pos s.owner
partial_fixpoint

def lightGo (r : @& U) (kind : Nat) (inp : Value) (f : Frame) (stack : List K) (target : Option T) (sub : Option Value) (at0 : Nat)
    (owner : Option Guard) : M Light := do
  let d ← depth.get
  let pos ← curPos.get
  let caller ← curFrame.get
  let outer ← curExc.get
  let outer2 ← genOuter.get
  putStatus r .running
  let fr : Frame := { locals := f.locals, globals := f.globals, ns := f.ns, nsObj := f.nsObj, code := f.code, builtins := f.builtins, back := caller, callPos := pos
                      gen := genMark f.globals r }
  depth.set (d + 1)
  curFrame.set (some fr)
  genOuter.set outer
  setPos at0
  -- it stops again where it was: the state, and what is kept for the case it is dropped, are still right
  let same (v : Value) : M Light := do
    genOuter.set outer2
    depth.set d
    curFrame.set caller
    setPos pos
    putStatus r .suspended
    if ← Mon.watching.get then if ← hasFrameObj fr then startTracing
    return .yielded v
  let clear : BaseIO Unit := do
    if let some o := owner then disarm o; (r.ref GenState).modify ({ · with owner := none })
    park r [] none none at0
  let on (flow : Next) : M Step := do
    match ← (match flow with | .go s f => genRun fr s f | .stop s => pure s : M Step).result with
    | .ok x => return x
    | .error e => caughtAt fr e; return .done (.error e)
  let stop (step : Step) : M Light := lightEnd r kind fr caller outer outer2 pos d step
  match sub with
  | some (.gen k g) =>
    let l ← genLight g inp
    if let .yielded v := l then if !(← attending) then return ← same v
    let res ← (genAfter g inp l).result
    setPos at0
    clear
    stop (← on (← delegated fr stack target k g res))
  | some sub => do
    clear
    match ← (delegate fr stack target sub (.ok inp)).result with
    | .ok n => stop (← on n)
    | .error e => caughtAt fr e; stop (.done (.error e))
  | none =>
    match usualFor stack with
    | some (q, t, it, body, yt, e, els, ks) =>
      -- the usual `for x in it: yield e`
      let one : M Bool := do
        if let some t := target then assign fr t inp
        setPos q
        match ← nextV it with
        | .unbound =>
          if ← tracing.get then stopped fr it
          return false
        | v => assign fr t v; return true
      one.cases (err := fun e => do caughtAt fr e; clear; stop (← on (.go ks (.error e)))) fun more => do
        if !more then clear; return ← stop (← on (.go (.block els 0 :: ks) (.ok .next)))
        if ← attending then
          clear
          return ← stop (← on (.go (.block body 0 :: stack) (.ok .next)))
        setPos at0
        (eval fr e).cases (err := fun e => do caughtAt fr e; clear; stop (← on (.go stack (.error e)))) fun v => do
          if ← attending then clear; stop (.yield v stack target none) else same v
    | _ =>
      clear
      (do if let some t := target then assign fr t inp : M Unit).cases (err := fun e => do caughtAt fr e; stop (← on (.go stack (.error e)))) fun _ => do
        stop (← on (.go stack (.ok .next)))
partial_fixpoint

/-- What is left of a resumption that has stopped otherwise than it began. The frame is given, not lent: the variables of one that ends are released in
their order only if nothing else holds it (`dropFrame`). -/
def lightEnd (r : @& U) (kind : Nat) (fr : Frame) (caller : Option Frame) (outer outer2 : Value) (pos d : Nat) (step : Step) : M Light := do
  let at1 ← curPos.get
  let exc ← curExc.get
  genOuter.set outer2
  depth.set d
  curFrame.set caller
  setPos pos
  curExc.set outer
  if ← Mon.watching.get then if ← hasFrameObj fr then startTracing
  if ← attending then return .other step at1 exc
  match step with
  | .yield v stack target sub =>
    if !calm stack then return .other (.yield v stack target sub) at1 exc
    markPos fr at1
    park r stack target sub at1
    putStatus r .suspended
    if needsClose stack || hears sub then keepOwner r kind
    return .yielded v
  | .done (.ok v) =>
    let dead ← deadFrame fr
    (r.ref GenState).modify fun s => { s with status := .done, stack := [], frame := dead, ret := v }
    endFrame fr
    return .ended
  | step => return .other step at1 exc
partial_fixpoint

/-- End of a resumption with a value that `genLight` has begun. -/
def genAfter (r : @& U) (inp : Value) (l : Light) : M (Option Value) := do
  match l with
  | .yielded v => return some v
  | .ended => return none
  | .no => genFull r (.ok inp) none
  | .other n p e => genFull r (.ok inp) (some (n, p, e))
partial_fixpoint

/-- Next value of a generator, or `unbound` at the end. -/
def genNext (r : U) : M Value := do
  match ← genLight r .none with
  | .yielded v => return v
  | .ended => return .unbound
  | l => match ← genAfter r .none l with
    | some v => return v
    | none => return .unbound
partial_fixpoint

/-- What follows a step of the generator that another one delegates to. -/
def delegated (fr : @& Frame) (stack : List K) (t : Option T) (k : Nat) (r : U) (res : Except Value (Option Value)) : M Next := do
  match ← (do
    match res with
    | .ok (some y) => return .stop (.yield y stack t (some (.gen k r)))
    | .ok none =>
      let v := (← (r.ref GenState).get).ret
      if ← tracing.get then if !fr.code.info.coded then traceStop fr (.gen k r) v true
      if let some t := t then assign fr t v
      return .go stack (.ok .next)
    | .error e => caughtAt fr e; return .go stack (.error e) : M Next).result with
  | .ok n => return n
  | .error e => caughtAt fr e; return .go stack (.error e)
partial_fixpoint

def genResume (r : U) (inp : Except Value Value) : M (Option Value) := do
  match inp with
  | .ok v => genAfter r v (← genLight r v)
  | _ => genFull r inp none
partial_fixpoint

/-- `first`: how it has stopped, if this resumption has been made, with the position and the handled exception it left. -/
def genFull (r : U) (inp : Except Value Value) (first : Option (Step × Nat × Value)) : M (Option Value) := do
  let (status, kind) ← (do let s ← (r.ref GenState).get; pure (s.status, s.frame.code.info.kind) : BaseIO (GenStatus × CodeKind))
  let what := match kind with | .coro => "coroutine" | .agen => "async generator" | _ => "generator"
  if first.isNone then
    match status with
    | .running => valueError s!"{what} already executing"
    | .done =>
      if kind == .coro then raise "RuntimeError" "cannot reuse already awaited coroutine"
      match inp with
      | .ok _ => setStatus r ({ · with ret := .none }); return none
      | .error e => outOfContext e; throw e
    | .created =>
      match inp with
      | .ok .none => pure ()
      | .ok _ => typeError s!"can't send non-None value to a just-started {what}"
      | .error _ => pure ()
    | .suspended => pure ()
    if (← frameEval.get) != 0 then return ← genEvaluated r inp status
  genRest r inp first status kind what
partial_fixpoint

/-- A step of a generator that a C function evaluates (`frameEval`): it goes on where that one asks for it. -/
def genEvaluated (r : U) (inp : Except Value Value) (status : GenStatus) : M (Option Value) := do
  let s ← (r.ref GenState).get
  markPos s.frame s.pos
  let func := ((← rdDict (← frameDict s.frame)).getStr? "$func").getD .unbound
  setStatus r ({ · with status := .running })
  let ran ← mkCell false
  let out ← mkCell (none : Option Value)
  let done : BaseIO Unit := do
    if !(← ran.get) then
      if let some o := (← (r.ref GenState).get).owner then disarm o
      let dead ← deadFrame s.frame
      setStatus r fun s => { s with status := .done, stack := [], target := none, sub := none, owner := none, frame := dead, exc := .none }
  match ← (evaluated { fr := s.frame, func, sent := some inp, created := status == .created, run := .step r inp status ran out }).result with
  | .error e => done; throw e
  | .ok v =>
    if !(← ran.get) then
      done
      raise "NotImplementedError" "C code that evaluates the frame of a generator has to call _PyEval_EvalFrameDefault"
    if (← out.get).isSome then return some v
    setStatus r ({ · with ret := v })
    return none
partial_fixpoint

/-- What `genFull` does once it is known that the generator can go on. -/
def genRest (r : U) (inp : Except Value Value) (first : Option (Step × Nat × Value)) (status : GenStatus) (kind : CodeKind) (what : String) : M (Option Value) := do
  let d ← depth.get
  let pos ← curPos.get
  let caller ← curFrame.get
  let outer ← curExc.get
  let outer2 ← genOuter.get
  let started := first.isSome
  -- take the stack out of the shared state while running
  -- what it handles too, which nothing else may hold once its handler ends
  let st ← (r.ref GenState).modifyGet fun s =>
    (({ frame := s.frame, stack := s.stack, target := s.target, sub := s.sub, exc := s.exc, pos := s.pos, owner := s.owner } : GenTaken),
     { s with status := .running, stack := [], target := none, sub := none, owner := none, exc := .none })
  if let some o := st.owner then disarm o
  if (← stackLow) || d ≥ (← recLimit.get) then
    setStatus r fun s => { s with status := .done }
    raise "RecursionError" "maximum recursion depth exceeded"
  let fr := { st.frame with back := caller, callPos := pos, gen := genMark st.frame.globals r }
  depth.set (d + 1)
  curFrame.set (some fr)
  if ← Mon.watching.get then traceIfSeen (some fr) (status == .created && !started)
  genOuter.set outer
  if !(st.exc matches .none) then curExc.set st.exc
  match first with
  | some (_, p, e) => do setPos p; curExc.set e
  | none => setPos st.pos
  -- signals are answered where the generator goes on, after `yield` but not after `yield from`
  let inp ← if inp matches .ok _ && status matches .suspended && st.sub.isNone then answered inp st.exc else pure inp
  let step ← try
      if !started then if ← tracing.get then stepEnter fr inp (status == .created)
      match first with
      | some (s, _) => pure s
      | none =>
      match st.sub with
      | some sub => match ← delegate fr st.stack st.target sub inp with
        | .go s f => genRun fr s f
        | .stop s => pure s
      | none => match inp with
        | .ok v =>
          if let some t := st.target then assign fr t v
          genRun fr st.stack (.ok .next)
        | .error e =>
          caughtThrown fr e st.exc
          if status == .created then pure (.done (.error e)) else genRun fr st.stack (.error e)
    catch e => caughtAt fr e; pure (.done (.error e))
  genLeave r kind what status inp fr caller outer outer2 pos d step
partial_fixpoint

/-- Resume the delegate; on completion continue the generator body. -/
def delegate (fr : @& Frame) (stack : List K) (t : Option T) (sub : Value) (inp : Except Value Value) : M Next := do
  let p ← curPos.get
  let mine ← curExc.get
  -- this generator does not run yet when something is thrown into its delegate: what it handles is not the context of that
  if inp matches .error _ then curExc.set (← genOuter.get)
  let r : Except Value (Value ⊕ Value) ← try let r ← stepSub sub inp; curExc.set mine; pure (.ok r) catch e =>
    curExc.set mine
    setPos p
    -- a `StopIteration` thrown into an iterator without `throw` ends it
    if ← (do if inp matches .error _ then isExc e "StopIteration" else pure false : M Bool) then pure (.ok (.inr (← excField e "value")))
    else
      if inp matches .error _ then caughtThrown fr e (if (← mine.is (← genOuter.get)) then .none else mine) else caughtAt fr e
      pure (.error e)
  setPos p
  match r with
  | .ok (.inl y) =>
    if ← tracing.get then if let .code u _ _ :: _ := stack then (← stoppedHook.get) fr u
    return .stop (.yield y stack t (some sub))
  | .ok (.inr v) =>
    -- bytecode tells of it itself, where it goes on
    if ← tracing.get then if !fr.code.info.coded then traceStop fr sub v true
    if let some t := t then assign fr t v
    return .go stack (.ok .next)
  | .error e => return .go stack (.error e)
partial_fixpoint

def genRun (fr : @& Frame) (stack : List K) (flow : Except Value Flow) : M Step := do
  match ← (if flow matches .ok .next then genGo fr stack (.mk #[] #[] false) 0 else genStep fr stack flow) with
  | .go s f => genRun fr s f
  | .stop s => return s
partial_fixpoint

/-- Go on in a generator from statement `i` of a block, then with `ks`, until it stops or something unusual happens: what `genStep` does,
without making what stands for each step. Everything else is left to `genStep`. -/
def genGo (fr : @& Frame) (ks : List K) (b : Block) (i : Nat) : M Next := do
  let .mk ss lines _ := b
  let fail (under : List K) (e : Value) : M Next := do caughtAt fr e; return .go under (.error e)
  if h : i < ss.size then
    let p := lines[i]!
    -- what the statement before this one released ends at its line
    if ← attending then runPending
    setPos p
    if ← attending then genStep fr (.block b i :: ks) (.ok .next) else
    let rest (_ : Unit) : List K := if i + 1 < ss.size then .block b (i + 1) :: ks else ks
    let whole : M Next := (execB fr ss[i]).cases (err := fail (rest ())) fun
      | .next => genGo fr ks b (i + 1)
      | f => match leave f ks with
        | some ks => genGo fr ks (.mk #[] #[] false) 0
        | none => return .go (.block b (i + 1) :: ks) (.ok f)
    match ss[i] with
    | .yield_ t e => (quick eval fr e).cases (err := fail (rest ())) fun v => do
        setPos p
        return .stop (.yield v (rest ()) (some t) none)
    | .ite c x y =>
      if x.susp || y.susp then
        (evalCond fr c).cases (err := fail (rest ())) fun t => genGo fr (rest ()) (if t then x else y) 0
      else whole
    | .loop c body e => if body.susp || e.susp then genGo fr (.loop p c body e false :: rest ()) (.mk #[] #[] false) 0 else whole
    | .for_ q t it body e =>
      if body.susp || e.susp then
        (do let v ← eval fr it
            setPos q
            if it matches .star .. then pure v else getIter v : M Value).cases (err := fail (rest ())) fun v => do
          -- a trace function may have been set by the iterable
          if ← attending then return .go (.for_ q t v body e true :: rest ()) (.ok .next)
          genGo fr (.for_ q t v body e false :: rest ()) (.mk #[] #[] false) 0
      else whole
    | .try_ body hs e f star =>
      if body.susp || e.susp || f.susp || hs.any (fun (.mk _ _ _ b) => b.susp) then genGo fr (.try_ hs e f star :: rest ()) body 0
      else whole
    | .yieldFrom t e aw => (do let v ← eval fr e; setPos p; delegateOf fr v aw : M Value).cases (err := fail (rest ())) fun
        | it@(.gen k g) => do
          let l ← genLight g .none
          let res ← (genAfter g .none l).result
          setPos p
          delegated fr (rest ()) (some t) k g res
        | it => delegate fr (rest ()) (some t) it (.ok .none)
    | .run _ => genStep fr (.block b i :: ks) (.ok .next)
    | .with_ _ _ _ body => if body.susp then genStep fr (.block b i :: ks) (.ok .next) else whole
    | .match_ _ cs => if cs.any (fun (.mk _ _ _ b) => b.susp) then genStep fr (.block b i :: ks) (.ok .next) else whole
    | _ => whole
  else match ks with
    | [] => return .stop (.done (.ok .none))
    | .block b i :: ks => genGo fr ks b i
    | .loop p c body e _ :: ks' =>
      if ← attending then runPending
      setPos p
      if ← attending then genStep fr ks (.ok .next) else
      (evalCond fr c).cases (err := fail ks') fun t => if t then genGo fr ks body 0 else genGo fr ks' e 0
    | .for_ q t it body e _ :: ks' =>
      if ← attending then runPending
      setPos q
      if ← attending then genStep fr ks (.ok .next) else
      (nextV it).cases (err := fail ks') fun
        | .unbound => (do if ← tracing.get then stopped fr it; monTo fr Mon.branch 0 : M Unit).cases (err := fail ks') fun _ => genGo fr ks' e 0
        | v => (do if ← attending then monTo fr Mon.branch q
                   assign fr t v : M Unit).cases (err := fail ks') fun _ => genGo fr ks body 0
    | .try_ _ e f _ :: ks => genGo fr (if f.size == 0 then ks else .fin f :: ks) e 0
    | _ => genStep fr ks (.ok .next)
partial_fixpoint

/-- The iterator that `yield from` or `await` goes through. -/
def delegateOf (fr : @& Frame) (v : Value) (aw : Bool) : M Value := do
  if aw then return ← awaitIter v
  match v with
  | .gen 1 _ =>
    -- in an asynchronous generator (0x200), this is what `__anext__` gave to `async for`
    if fr.code.info.flags &&& 0x380 == 0 then typeError "cannot 'yield from' a coroutine object in a non-coroutine generator"
    return v
  | _ => getIter v
partial_fixpoint

/-- Execute the statements of a block from `i` until one that has to be taken apart, or that ends the block. -/
def genWhole (fr : @& Frame) (b : Block) (i : Nat) (ks : List K) : M Next := do
  let .mk ss lines _ := b
  if h : i < ss.size then
    if !ss[i].whole then return .go (.block b i :: ks) (.ok .next)
    if ← attending then runPending
    setPos lines[i]!
    if ← attending then return .go (.block b i :: ks) (.ok .next)
    match ← execB fr ss[i] with
    | .next => genWhole fr b (i + 1) ks
    | f => return .go (.block b (i + 1) :: ks) (.ok f)
  else return .go ks (.ok .next)
partial_fixpoint

/-- Advance the control stack once. Exceptions in `flow` have been recorded in the traceback already. -/
def genStep (fr : @& Frame) (stack : List K) (flow : Except Value Flow) : M Next := do
  match stack with
  | [] => match flow with
    | .ok (.ret v) => return .stop (.done (.ok v))
    | .ok _ => return .stop (.done (.ok .none))
    | .error e => return .stop (.done (.error e))
  | k :: ks =>
    match k with
    | .block b i => match flow with
      | .ok (.jump l) => match stackTo b l ks with
        | some s => return .go s (.ok .next)
        | none => return .go ks flow
      | .ok .next =>
        let .mk ss lines _ := b
        if h : i < ss.size then
          let p := lines[i]!
          setPos p
          let rest := if i + 1 < ss.size || (← tracing.get) then K.block b (i + 1) :: ks else ks
          guarded fr rest do
          if ss[i].whole then if !(← attending) then return ← genWhole fr b i ks
          if ← attending then
            if let some l ← attendJ fr p then return .go (.block b i :: ks) (.ok (.jump l))
            setPos p
          let plain : M Next := return .go rest (.ok (← exec fr ss[i]))
          match ss[i] with
          | .run _ => (← codeHook.get) fr none flow
          | .yield_ t e =>
            let v ← eval fr e
            setPos p
            return .stop (.yield v rest (some t) none)
          | .yieldFrom t e aw =>
            let v ← eval fr e
            setPos p
            delegate fr rest (some t) (← delegateOf fr v aw) (.ok .none)
          | .ite c a b' =>
            if a.susp || b'.susp then
              let x := if ← evalCond fr c then a else b'
              if ← attending then monBranch fr p x
              return .go (.block x 0 :: rest) (.ok .next)
            else plain
          | .loop c body e => if body.susp || e.susp then return .go (.loop p c body e true :: rest) (.ok .next) else plain
          | .for_ q t it body e =>
            if body.susp || e.susp then
              let v ← eval fr it
              setPos q
              let v ← if it matches .star .. then pure v else getIter v
              return .go (.for_ q t v body e true :: rest) (.ok .next)
            else plain
          | .with_ q ctx t body =>
            if body.susp then
              let m ← eval fr ctx
              setPos q
              let (v, ex) ← enterCtx m
              let under := .with_ q m ex :: rest
              guarded fr under do
                if let some t := t then assign fr t v
                return .go (.block body 0 :: under) (.ok .next)
            else plain
          | .try_ body hs e f star =>
            if body.susp || e.susp || f.susp || hs.any (fun (.mk _ _ _ b) => b.susp) then
              return .go (.block body 0 :: .try_ hs e f star :: rest) (.ok .next)
            else plain
          | .match_ e cs =>
            if cs.any (fun (.mk _ _ _ b) => b.susp) then
              match ← findCase fr (← eval fr e) cs with
              | some b => return .go (.block b 0 :: rest) (.ok .next)
              | none => return .go rest (.ok .next)
            else plain
          | _ => plain
        else return .go ks flow
      | .error e => match ← jumpOf fr e with
        | some l => return .go stack (.ok (.jump l))
        | none => return .go ks flow
      | _ => return .go ks flow
    | .loop p c body e first => match flow with
      | .ok .next | .ok .cont => guarded fr ks do
          setPos p
          if ← attending then
            if let some l ← attendJ fr p (!first) then return .go ks (.ok (.jump l))
            setPos p
          let t ← evalCond fr c
          if ← attending then monBranch fr p (if t then body else e)
          if t then return .go (.block body 0 :: .loop p c body e false :: ks) (.ok .next)
          else return .go (.block e 0 :: ks) (.ok .next)
      | .ok .brk => return .go ks (.ok .next)
      | _ => return .go ks flow
    | .for_ q t it body e first => match flow with
      | .ok (.jump l) => if l == posLine q then return .go stack (.ok .next) else return .go ks flow
      | .ok .next | .ok .cont => guarded fr ks do
          setPos q
          if ← attending then
            if let some l ← attendJ fr q (!first) then return .go ks (.ok (.jump l))
          setPos q
          match ← next? it with
          | some v =>
            if ← attending then monTo fr Mon.branch q
            assign fr t v
            let again := if first then .for_ q t it body e false :: ks else stack
            match onlyYield body with
            | some (t, e) =>
              if ← attending then return .go (.block body 0 :: again) (.ok .next)
              -- the usual `for x in it: yield e`
              let p := (match body with | .mk _ l _ => l[0]!)
              setPos p
              guarded fr again do
                let v ← eval fr e
                setPos p
                return .stop (.yield v again (some t) none)
            | _ => return .go (.block body 0 :: again) (.ok .next)
          | none =>
            if ← tracing.get then stopped fr it; monTo fr Mon.branch 0
            return .go (.block e 0 :: ks) (.ok .next)
      | .ok .brk => return .go ks (.ok .next)
      | _ => return .go ks flow
    | .with_ q m ex => match flow with
      | .error e => guarded fr ks do
          tbDone.set true
          if ← exitCtx fr q m ex e then return .go ks (.ok .next) else return .go ks flow
      | .ok (.jump l) => guarded fr ks do
          if l != posLine q then return .go ks flow
          setPos q
          leaveCtx m ex
          return .go ks (.ok .next)
      | f =>
        -- a signal that came in the last statement is for `__exit__`
        if ← hailed then if let .error e ← (← attendHook.get).toBaseIO then return .go (.with_ q m ex :: ks) (.error e)
        guarded fr ks do
          if ← attending then if let some l ← attendJ fr q (leaving := true) then return .go ks (.ok (.jump l))
          setPos q
          leaveCtx m ex
          return .go ks f
    | .try_ hs e f star =>
      let ks' := if f.size == 0 then ks else .fin f :: ks
      match flow with
      | .ok .next => return .go (.block e 0 :: ks') flow
      | .ok (.jump _) => return .go ks flow
      | .ok _ => return .go ks' flow
      | .error x =>
        if hs.isEmpty then return .go ks' flow
        monHandled fr x
        if star then
          let saved ← enterHandler x
          return .go (.star x hs 0 x #[] saved none :: ks') (.ok .next)
        let saved ← enterHandler x
        let under := K.handler saved none :: ks'
        guarded fr under do
          for h in hs do
            let .mk p ty name b := h
            if ← attending then attendIn fr p
            setPos p
            let ok ← match ty with
              | none => pure true
              | some t => do
                let ok ← excMatches x (← eval fr t)
                if ← tracing.get then monTo fr Mon.branch (Mon.first b p)
                pure ok
            if ok then
              if let some t := name then assign fr t x
              return .go (.block b 0 :: .handler saved name :: ks') (.ok .next)
          if ← tracing.get then mon fr Mon.reraise #[x]
          return .go under flow
    | .handler saved name =>
      if let .error e := flow then if ← tracing.get then try monReraise fr e catch _ => pure ()
      let e ← if ← orderly then curExc.get else pure .none
      leaveHandler saved
      unbind fr name
      letEnd e
      return .go ks flow
    | .star x hs i rest raised saved name =>
      if ← attending then runPending
      unbind fr name
      curExc.set x
      let raised := match flow with | .error e => raised.push e | _ => raised
      let next : M Next := do
        if h : i < hs.size then
          if !(rest matches .none) then
            let .mk p ty name b := hs[i]
            if ← attending then attendIn fr p
            setPos p
            let t ← match ty with | some t => eval fr t | none => pure baseExcT
            setPos p
            let (hit, other) ← matchStar fr rest t
            if hit matches .none then return .go (.star x hs (i + 1) other raised saved none :: ks) (.ok .next)
            curExc.set hit
            if let some n := name then assign fr n hit
            return .go (.block b 0 :: .star x hs (i + 1) other raised saved name :: ks) (.ok .next)
        let r ← finishStar x rest raised
        leaveHandler saved
        match r with
        | none => return .go ks (.ok .next)
        | some e => return .go ks (.error e)
      try next catch e => caughtAt fr e; leaveHandler saved; return .go ks (.error e)
    | .fin f => match flow with
      | .ok (.jump _) => return .go ks flow
      | .error x => do
        if ← tracing.get then try monHandled fr x catch _ => pure ()
        let saved ← enterHandler x
        return .go (.block f 0 :: .handler saved none :: .after flow :: ks) (.ok .next)
      | _ => return .go (.block f 0 :: .after flow :: ks) (.ok .next)
    | .code m .. => (← codeHook.get) fr (some m) flow
    | .after f => match flow with
      | .ok .next =>
        if let .error e := f then if ← tracing.get then try monReraise fr e true catch _ => pure ()
        return .go ks f
      | _ => return .go ks flow
partial_fixpoint

/-- Call a class: `__new__` then `__init__`. -/
def instantiate (c : Value) (args : Array Value) (kw : Kw) : M Value :=
  ofOne (c := c) (args := args) (kw := kw) <| ofNone (c := c) (args := args) (kw := kw) <| newOf_ (c := c) fun nw plain => initOf (c := c) (args := args) (kw := kw) (nw := nw) (plain := plain) fun ini =>
  common (c := c) (args := args) (kw := kw) (ini := ini) (plain := plain) (fun o f => do
    finish (← callFuncB f (consArr o args) kw)
    return o) <| maker (c := c) (nw := nw) (plain := plain) fun made => do
  let make ← if made matches .obj .. | .desc .. then bindC nw else pure made
  newIsAll (c := c) (ini := ini) (plain := plain) (callKw make (consArr c args) kw) do
  let o ← match make with
    | .func f => callFuncB f (consArr c args) kw
    | _ => callKw make (consArr c args) kw
  let t ← typeOfM o
  if !(← isSubclassRaw t c) then return o
  match ← lookupMro t "__init__" with
  | none => pure ()
  | some f@(.bi _ _ _) =>
    -- the one of `object` has nothing to do, and takes any arguments where `__new__` is another one
    if ← isObjectFn f "__init__" then if (args.isEmpty && kw.isEmpty) || (!plain && (← t.is c)) then return o
    match f with
    | .bi _ 1 _ | .bi _ 2 _ => finish (← callKw f (consArr o args) kw)
    | _ => finish (← callKw (← bind f o c) args kw)
  | some (.func f) => finish (← callFuncB f (consArr o args) kw)
  | some f => finish (← callKw (← bind f o c) args kw)
  return o
partial_fixpoint
where
  bindC (f : Value) : M Value := do
    match f with
    | .obj ac _ (.staticm r) => if isCls ac staticT then (r.ref Value).get else through f ac
    | .obj ac _ _ => through f ac
    | _ => return f
  partial_fixpoint
  through (f ac : Value) : M Value := do
    match ← lookupMro ac "__get__" with
      | some g => call g #[f, .none, c]
      | none => return f
  partial_fixpoint
def callAny (f : Value) (args : Array Value) (kw : Kw) : M Value := do
  match f with
  | .cls r =>
    match (← rdCls r).mcls with
    | .unbound =>
      if args.size == 1 && kw.isEmpty && isCls f typeT then typeOfM args[0]! else make r
    | m => match ← lookupMro m "__call__" with
      | some g@(.bi "__call__" 2 u) =>
        if (isCls (← rdFn u).owner typeT) then make r
        -- a metaclass written in C that has a `tp_call`
        else match ← recurse " while calling a Python object" ((← nativeCall.get) f args kw) with
          | some v => return v
          | none => callKw g (consArr f args) kw
      | none => make r
      | some c => callKw (← bind c f m) args kw
  | .meth s g _ => noteBound f; callKw g (consArr s args) kw
  | .obj _ _ (.owned ..) =>
    match ← recurse " while calling a Python object" ((← nativeCall.get) f args kw) with
    | some r => return r
    | none => byMethod
  | _ => byMethod
partial_fixpoint
where
  make (r : U) : M Value := do
    -- a type of C may have a `tp_vectorcall`, called in place of `tp_new` and `tp_init`
    if (← rdCls r).native then if let some v ← recurse " while calling a Python object" ((← nativeCall.get) f args kw) then return v
    instantiate f args kw
  partial_fixpoint
  byMethod : M Value := do
    match ← special f "__call__" with
    | some g@(.func _) =>
      -- keywords come through a dictionary there, for which the arguments are copied
      let f' ← if kw.isEmpty then pure Value.none else oneMore f
      let r ← callKw g (consArr f args) kw
      held f
      held f'
      return r
    | some g => recurse " while calling a Python object" (callKw g (consArr f args) kw)
    | none =>
      -- a module that holds what has its name
      if let .module d := f then if let some n := ((← rdDict d).getStr? "__name__" |>.getD .none).text? then
        if let some g := (← rdDict d).getStr? n then if ← (if g matches .func _ | .bi .. | .cls _ | .meth .. then pure true else (·.isSome) <$> special g "__call__") then
          typeError s!"'module' object is not callable. Did you mean: '{n}.{n}(...)'?"
      typeError s!"'{← typeName f}' object is not callable"
  partial_fixpoint

end

/-- Warn that a coroutine is dropped before being awaited. -/
def warnUnawaited (v : Value) : M Unit := do
  let .gen _ r := v | return
  let st ← (r.ref GenState).get
  try
    let f ← match (← rdDict sysModules).getStr? "warnings" with
      | some m => tryAttr m "_warn_unawaited_coroutine"
      | none => pure none
    let mut warned := false
    if let some f := f then
      try discard <| call f #[v]; warned := true
      catch e =>
        warned := ← isExc e "RuntimeWarning"
        (← unraisableHook.get) e "Exception ignored in: " v
    if !warned then issue "RuntimeWarning" s!"coroutine '{st.qual}' was never awaited"
  catch e => (← unraisableHook.get) e "Exception ignored in: " v

/-- What CPython's stack holds in a frame suspended here, the first of the list on top. The exception that a handler with neither name nor `finally` handles is not
there: only the generator holds it. -/
def onStack (stack : List K) (sub : Option Value) : Array Value := stack.foldl (init := sub.toArray) fun a => fun
  | .for_ _ _ it .. => a.push it
  | .with_ _ _ exit => a.push exit
  | .handler saved _ => if saved matches .unbound | .none then a else a.push saved
  | .star orig _ _ rest raised saved _ => (a ++ raised ++ #[rest, orig, saved]).filter fun v => !(v matches .unbound | .none)
  | .after (.error e) => a.push e
  | _ => a
/-- A dropped generator that ignored `GeneratorExit` ends where it is suspended, and its stack ends with its frame: an exception there whose traceback has the
frame keeps both until the next collection. -/
def leaveOnStack (r : U) : BaseIO Unit := do
  let st ← (r.ref GenState).get
  let vs := onStack st.stack st.sub
  setStatus r ({ · with stack := [], sub := none })
  if !vs.isEmpty then modDict (← frameDict st.frame) (·.setStr "$stack" (.tuple vs))
/-- Finish a dropped generator (see `GenState.owner`). -/
def closeOwned (v : Value) : M Unit := do
  let .gen k r := v | return
  let st ← (r.ref GenState).get
  -- `__del__` that a program calls finds the generator itself, which goes on
  let dropped := st.owner.isNone
  if k == 1 && st.status == .created then
    warnUnawaited v
    return
  -- the copy kept by the owner was made before the end of the step
  if st.sub.isNone then setStatus r ({ · with running := false })
  if k == 2 && !(st.finalizer matches .none) && !st.closed then discard <| call st.finalizer #[v]
  else
    (closeGen k r).cases pure fun e => do
      -- a generator that has yielded again is finished only once
      if let some o := (← (r.ref GenState).get).owner then disarm o; setStatus r ({ · with owner := none })
      if dropped then leaveOnStack r
      throw e

-- ============================================================
-- Compiling source text
-- ============================================================

/-- Text of a source file, honouring its encoding declaration. -/
initialize decodeHook : Cell (ByteArray → String → Bool → M String) ← mkCell fun b _ _ => pure (String.fromUTF8! b)

/-- Raise the `SyntaxError` described by `e`. -/
def Syn.raiseAt {α : Type} (msg : String) (pos : Nat × Int × Nat × Int) (text : Value) (file : String) (cls : String := "SyntaxError") (bare : Bool := false) (zero : Bool := false) : M α := do
  let (l, c, el, ec) := pos
  -- the end is looked for in the text of the first line, even when it is on another one
  let ec := match text with
    | .str t | .wide t => if el > l && ec > 0 then min ec (((t.toList.takeWhile (· != '\n')).length : Int) + 1) else ec
    | _ => ec
  let args := if (l == 0 && !zero) || bare then #[mkText msg] else #[mkText msg, .tuple #[mkText file, .int l, .int c, text, .int el, .int ec]]
  throw (← mkExcF (excT cls) args (Dict.ofStrs [("msg", mkText msg), ("filename", mkText file), ("lineno", .int l), ("offset", .int c), ("text", text)
                                                , ("end_lineno", .int el), ("end_offset", .int ec)]))

def syntaxError {α : Type} (e : Syn.Err) (src file : String) (exec : Bool := false) (hasText : Bool := true) (raw : Bool := !hasText) : M α := do
  for n in ["RecursionError", "MemoryError"] do
    if e.msg.startsWith (n ++ ": ") then raise n (e.msg.drop (n.length + 2)).toString
  let (cls, msg) := match ["IndentationError", "TabError"].find? fun n => e.msg.startsWith (n ++ ": ") with
    | some n => (n, (e.msg.drop (n.length + 2)).toString)
    | none => ("SyntaxError", e.msg)
  let (l, c, el, ec) := e.offsets src raw
  let text : Value := match (src.splitOn "\n")[l - 1]? with
    | some t =>
      let t := if l == 1 && t.startsWith "\uFEFF" then String.ofList (t.toList.drop 1) else t
      let last := (src.splitOn "\n").length ≤ l
      if l == 0 || !hasText then .none else mkText (ofRaw t ++ (if (e.at_ ≤ l || e.at_ == Syn.fromSymtab) && (!last || exec && !t.isEmpty) then "\n" else ""))
    | none => .none
  Syn.raiseAt msg (l, c, el, ec) text file cls (e.at_ == Syn.fromSymtab)

inductive SrcMode where | exec | eval | single | funcType
  deriving BEq

/-- What the last source parsed for its tree says besides: type comments, `# type: ignore` comments, minor version of the language. -/
structure Notes where
  types : Array ((Nat × Nat) × String) := #[]
  ignores : Array (Nat × String) := #[]
  version : Int := 12
  /-- The place of a number with underscores. -/
  underscore : Option Syn.Sp := none
  deriving Inhabited
initialize notes : Cell Notes ← mkCell {}

/-- Tree of the last module that was parsed, for its bytecode: `py_compile` and imports ask for it at once. -/
initialize lastTree : Cell (Option (String × Bool × List Syn.Stmt)) ← mkCell none

/-- Has a warning been told since the last compilation of `sharedCode` began? -/
initialize warned : Cell (ByThread Unit) ← mkCell #[]

/-- Parse source text; `incomplete` reports input that could be continued as such, with `noDedent` also when an indented block is not closed. `typed`: lines given at a prompt, of which
`incomplete` says that more may come; see `explain`, and `typed` of the tokenizer. -/
def parseSrc (src file : String) (mode : SrcMode) (incomplete noDedent barry comments : Bool := false) (version : Int := 12) (typed := false) : M (List Syn.Stmt ⊕ Syn.Expr) := do
  if ← otherAlloc.get then (← allocHook.get) false
  let src := if hasChar src '\r' then (src.replace "\r\n" "\n").replace "\r" "\n" else src
  let names := !((← rdDict sysModules).getStr? "unicodedata").any (· matches .none)
  -- a program may have put a function of its own there
  let own ← match (← rdDict sysModules).getStr? "unicodedata" with
    | some (.module d) => pure (((← rdDict d).getStr? "normalize").getD .none)
    | _ => pure .none
  let asIs := own matches .none | .bi ..
  let fns ← Syn.uniFns.get
  let fns := if asIs then fns else { fns with nfkc := id }
  let renamed := Syn.renameM (m := M) fun s => do
    if isAsciiS s then return s
    match (← call own #[.lit "NFKC", mkText s]).prim with
    | .str s | .wide s => return s
    | r => typeError s!"unicodedata.normalize() must return a string, not {← typeName r}"
  let (toks, warns, ignores) := Syn.tokenize src { fns with digits := ← maxDigits.get, names } (nl := mode == .exec) (comments := comments) (typed := typed)
  let toks ← if asIs || isAsciiS src then pure toks else renamed toks
  let toks := if version < 7 then Syn.oldAsync toks else toks
  let toks ← flufl toks src file barry
  if (mode matches .eval | .single) && !incomplete && !typed then
    let ls := src.splitOn "\n"
    let ls := if ls.length > 1 && ls.getLast! == "" then ls.dropLast else ls
    if ls.all fun l => let t := l.trimAscii.toString; t.isEmpty || t.startsWith "#" then
      -- no token at all: the place is the start of the last line
      let l := ls.getLast!
      if l.trimAscii.toString.isEmpty && !l.isEmpty && !src.endsWith "\n" then
        Syn.raiseAt "unexpected indent" (ls.length, (l.length : Int), ls.length, -1) (mkText (ofRaw l)) file "IndentationError"
      let n := if src.isEmpty then 0 else ls.length
      Syn.raiseAt "invalid syntax" (n, 0, n, 0) (mkText (ofRaw (if src.endsWith "\n" then l ++ "\n" else l))) file (zero := true)
  let warnAll : M Unit := do for w in warns do warnSyn w.msg w.p src file
  let room ← stackRoom 1000
  let run {α : Type} (x : Syn.P α) (start : String) : M (Except Syn.Err (α × Array ((Nat × Nat) × String))) := do
    match Syn.Parse.run x toks (min room Syn.Parse.most) with
    | .error e =>
      if e.msg == Syn.Parse.tooDeep.msg then
        if (Syn.Gram.explain (← Syn.Gram.rules) toks start incomplete room true).1.msg.isEmpty then return Syn.Parse.run x toks room
      return .error e
    | r => return r
  let fail {α : Type} (start : String) : M α := do
    let (e, strs) := Syn.Gram.explain (← Syn.Gram.rules) toks start incomplete (← stackRoom 1000) (src := src) (typed := typed)
    if e.msg != "incomplete input" then
      let within (w q : Syn.Sp) : Bool := (q.l < w.l || (q.l == w.l && q.c ≤ w.c)) && (w.l < q.el || (w.l == q.el && w.c ≤ q.ec))
      for w in warns do if !w.ofParser || strs.any (within w.p) then warnSyn w.msg w.p src file
    syntaxError e src file (mode == .exec)
  let keep (types : Array ((Nat × Nat) × String)) : BaseIO Unit := do
    let place (t : Syn.Tok) : Bool := match t.1 with
      | .num _ => ((src.splitOn "\n")[t.2.l - 1]?.getD "").contains '_'
      | _ => false
    let underscore := if version ≥ 6 then none else (toks.find? place).map (·.2)
    notes.set { types, ignores, version, underscore }
  let (r, types) ← match mode with
    | .funcType => match ← run Syn.Parse.funcType "func_type" with
      | .ok (e, n) => pure (.inr e, n)
      | .error _ => fail "func_type"
    | .exec => match ← run Syn.Parse.file "file" with
      | .ok (ss, n) => pure (.inl ss, n)
      | .error _ => fail "file"
    | .eval => match ← run Syn.Parse.evalInput "eval" with
      | .ok (e, n) => pure (.inr e, n)
      | .error _ => fail "eval"
    | .single => match ← run Syn.Parse.interactive "interactive" with
      | .ok (ss, n) =>
        if typed && incomplete then
          if (ss.getLast?.any Syn.Parse.isCompound) && !src.endsWith "\n\n" then syntaxError ⟨"incomplete input", (toks.back?.getD default).2, 0⟩ src file
        else if (ss.getLast?.any Syn.Parse.isCompound) && !src.endsWith "\n" then
          let block := toks.any fun (t, _) => t matches .dedent
          let p := (toks.back?.getD default).2
          if incomplete && (noDedent || !block) then syntaxError ⟨"incomplete input", p, 0⟩ src file
          if !block then
            let l := (src.splitOn "\n").length
            syntaxError ⟨"invalid syntax", ⟨l, Syn.colZero, l, Syn.colZero⟩, 0⟩ src file
        pure (.inl ss, n)
      | .error e => if e.msg == Syn.Parse.multiple then syntaxError e src file else fail "interactive"
  warnAll
  -- after the warnings, which may let another thread parse
  keep types
  if version == 12 && !incomplete && !comments then if let .inl ss := r then if mode == .exec then lastTree.set (some (src, barry, ss))
  return r
where
  /-- With the `barry_as_FLUFL` future feature, `<>` stands for `!=`. -/
  flufl (toks : Array Syn.Tok) (src file : String) (barry : Bool) : M (Array Syn.Tok) := do
    let isOp (t : Syn.Tok) (o : String) : Bool := match t.1 with | .op s => s == o | _ => false
    let isNm (t : Syn.Tok) (o : String) : Bool := match t.1 with | .name s => s == o | _ => false
    if !barry && !(toks.any (isNm · "barry_as_FLUFL")) then return toks
    let mut on := barry
    let mut out := #[]
    let mut skip := false
    for h : i in [0:toks.size] do
      let t := toks[i]
      let p := t.2
      if skip then
        skip := false
        continue
      if isNm t "barry_as_FLUFL" && ((toks.extract 0 i).findIdx? (isNm · "__future__")).any (fun j => j > 0 && isOp toks[j - 1]! "from") then on := true
      if on && isOp t "!=" then syntaxError ⟨"with Barry as BDFL, use '<>' instead of '!='", p, 0⟩ src file
      if on && isOp t "<>" then
        out := out.push (.op "!=", p)
        continue
      if on && isOp t "<" then
        if let some u := toks[i + 1]? then
          if isOp u ">" && u.2.l == p.el && u.2.c == p.ec then
            out := out.push (.op "!=", { p with el := u.2.el, ec := u.2.ec })
            skip := true
            continue
      out := out.push t
    return out
  warnSyn (m : String) (p : Syn.Sp) (src file : String) : M Unit := do
    setMine warned (some ())
    try (← warnAtHook.get) "SyntaxWarning" m file p.l
    catch e =>
      if !(← isExc e "SyntaxWarning") then throw e
      -- those of the tokenizer have a point for a place, and see the text without the newline that is added to it
      let ls := src.splitOn "\n"
      let exec := mode == .exec && p.ec != p.c
      let most := match ls[p.l - 1]? with | some t => t.utf8ByteSize + (if exec || ls.length > p.l then 1 else 0) | none => p.ec
      syntaxError ⟨m, { p with ec := min p.ec (max most p.c) }, 0⟩ src file (exec := exec)

def compileAst (body : List Syn.Stmt ⊕ Syn.Expr) (src : String) (o : Compile.Options) : M Code := do
  let told ← mkCell #[]
  let warnAll (warns : Array (String × Syn.Sp)) : M Unit := do
    for (m, p) in warns do
      setMine warned (some ())
      try (← warnAtHook.get) "SyntaxWarning" m o.file p.l
      catch e => if ← isExc e "SyntaxWarning" then syntaxError ⟨m, p, 0⟩ src o.file (hasText := false) else throw e
  match ← (Compile.program body { o with told := some told }).toBaseIO with
  | .error e =>
    -- of what comes before the error
    warnAll (← told.get)
    -- the text comes from the file, when there is one
    let text : M (Option String) := do
      let .ok b ← (IO.FS.readBinFile o.file).toBaseIO | return none
      try return some (← (← decodeHook.get) b o.file false) catch _ => return none
    match ← text with
    | some t => syntaxError e t o.file true (raw := true)
    | none => syntaxError e src o.file (hasText := false)
  | .ok (c, warns) =>
    warnAll warns
    return c

def originOf (src : String) (mode : SrcMode) (o : Compile.Options) : BaseIO Origin :=
  return { source := ← Packed.of src, mode := match mode with | .exec => 0 | .eval | .funcType => 1 | .single => 2, optimize := o.optimize, topAwait := o.topAwait, annotations := o.annotations, barry := o.barry, old := o.old }
def parseCode (src file : String) (mode : SrcMode := .exec) (opts : Compile.Options := { file := "", optimize := 0 }) : M Code := do
  compileAst (← parseSrc src file mode (barry := opts.barry)) src { opts with file, interactive := mode == .single, origin := some (← originOf src mode opts) }

/-- May compiled code be written? -/
def writesPyc : M Bool := do return !(← truthy ((← rdDict sysD).getStr? "dont_write_bytecode" |>.getD .none))

/-- The library comes from `LEANPYTHON_LIB`, near which no `.pyc` file is wanted: the cache is written unless `-B` was given. -/
initialize devLib : Cell (Option (Bool × List String)) ← mkCell none
/-- Modules of the library that CPython freezes, besides those of `importlib`: their code is in the interpreter, and says that it comes from `<frozen NAME>`. -/
def frozenLib : List String := ["abc", "codecs", "io", "_collections_abc", "_sitebuiltins", "genericpath", "ntpath", "posixpath", "os", "site", "stat",
  "importlib.util", "importlib.machinery", "runpy"]
/-- `use_frozen_modules` is 0. -/
initialize frozenOff : Cell Bool ← mkCell false
/-- `_imp._override_frozen_modules_for_tests` -/
initialize frozenOverride : Cell Int ← mkCell 0
def useFrozen : BaseIO Bool := do
  let o ← frozenOverride.get
  if o == 0 then return !(← frozenOff.get) else return o > 0
/-- Text of a frozen module: in the binary, or in the directories that stand for it. -/
def frozenSource (name : String) : BaseIO (Option String) := do
  if let some s := (← embedded.get)[name]? then return some s
  let some (_, dirs) ← devLib.get | return none
  for d in dirs do for suffix in [".py", "/__init__.py"] do
    if let .ok s ← (IO.FS.readFile (d ++ name.replace "." "/" ++ suffix)).toBaseIO then return some s
  return none

/-- May the code of this file go to the cache? For the library that `LEANPYTHON_LIB` names, `sys.dont_write_bytecode` is true: that is about `.pyc` files. -/
def cachesCode (file : String) : M Bool := do
  if let some (b, dirs) := ← devLib.get then if dirs.any (file.startsWith ·) then return b
  writesPyc
/-- Code of a module of the library, from the cache of compiled code if it is there. -/
def libCode (src file : String) (optimize : Nat := 0) : M Code :=
  Tree.cached src file optimize (do match ← devLib.get with | some (b, _) => return b | none => writesPyc) (parseCode src file .exec { file := "", optimize })

/-- Code of a module that is kept in a file, compiled only if no file with the same contents was. What warns is compiled each time. -/
def sharedCode (src file : String) (optimize : Nat) : M Code := do
  if let some c ← Tree.shared src file optimize then return c
  setMine warned none
  let c ← parseCode src file .exec { file := "", optimize }
  if (← mine warned).isNone then if ← cachesCode file then return ← try Tree.share c src file optimize catch _ => pure c
  return c

/-- The coroutine that a body with `await` outside of a function is. -/
@[noinline] def coroOf (fr : Frame) : M Value := do
  let code := fr.code
  return .gen 1 (← mkU ({ frame := { fr with back := none }, stack := [.block code.body 0], status := .created, name := code.info.name, qual := code.info.qual } : GenState))

/-- What the interpreter does by itself; an exception given is raised in the frame; one that has not begun gets no line in the traceback. -/
def Evaluation.go (e : Evaluation) (exc : Option Value) : M Value :=
  match e.run, exc with
  | .step r inp status ran out, exc => do
    ran.set true
    setStatus r ({ · with status })
    let kind := e.fr.code.info.kind
    let what := match kind with | .coro => "coroutine" | .agen => "async generator" | _ => "generator"
    let v ← genRest r (match exc, inp with | some e, _ => .error e | none, .ok v => .ok v | none, .error _ => .ok .none) none status kind what
    out.set v
    match v with
    | some v => return v
    | none => return (← (r.ref GenState).get).ret
  | _, some e => throw e
  | .body fr, none => runWatched fr
  | .makeGen fd k fr, none => makeGen fd k fr
  | .coro fr, none => coroOf fr

/-- Run module-level code in `globals`, with local variables in `ns`. The globals were given as `obj`. -/
def runModule (code : Code) (globals : U) (ns : Option U := none) (nsObj : Value := .unbound) (caps : Array Value := #[]) (obj : Value := .unbound) : M Value := do
  let main := code.info.tracer && ((← rdDict globals).getStr? "__name__" matches some (.str "__main__"))
  let code ← if ← pure main <||> isSeen code then traced code else observed code
  let code ← codedFor globals code
  let locals ← mkLocals code.info #[] caps
  let fr : Frame := { locals := ← mkCell locals, globals, ns, nsObj, code, back := ← curFrame.get, callPos := ← curPos.get, builtins := ← builtinsFor globals obj }
  if code.info.kind == .coro then
    if ← Mon.watching.get then if (← frameEval.get) != 0 then
      return ← evaluated { fr, run := .coro fr }
    return ← coroOf fr
  runSeen fr

-- ============================================================
-- Modules
-- ============================================================

def newModule (name : String) (file : Option String) (pkg : Bool) : BaseIO U := do
  let parent := ".".intercalate ((name.splitOn ".").dropLast)
  mkU (Dict.ofStrs ([("__name__", mkText name), ("__doc__", .none), ("__package__", mkText (if pkg then name else parent)), ("__loader__", .none),
    ("__spec__", .none)] ++ (file.map fun f => ("__file__", mkText f)).toList))

def isFile (p : System.FilePath) : BaseIO Bool := do
  match ← p.metadata.toBaseIO with
  | .ok m => return m.type == .file
  | .error _ => return false

/-- Directory name standing for the embedded library in `sys.path`. -/
initialize libRoot : Cell String ← mkCell "/leanpython/lib/python3.12"

/-- Text of a module of the library, with what this interpreter adds at its end. `sysconfig` names a file that has to be written first. -/
def completed (name src : String) : String :=
  if name == "sysconfig" then src ++ "\nfrom _dev import get_makefile_filename\n" else src

/-- Is it a frozen module for `_imp` (`frozen` in Lib/Marshal.lean)? When `importlib` starts, it refuses those that something else has loaded. -/
def isFrozen (name : String) : Bool :=
  name == "zipimport" || name.startsWith "_frozen_importlib" || name.startsWith "__hello" || name.startsWith "__phello"

/-- Directories of the library when the program started. -/
initialize startDirs : Cell (Array Value) ← mkCell #[]
/-- Modules that CPython has loaded before the program runs, and that are loaded here when they are asked for, and helpers of this interpreter:
they are looked for in the library of the start, whatever the program made of `sys.path`. -/
def startNames : List String := ["encodings", "codecs", "zipimport", "_embedded", "_excprint", "_repl", "_unsupported"]
/-- The other modules of the library that CPython keeps in itself: a file with such a name in `PYTHONPATH` does not hide them. Once `importlib` runs,
which the program may have changed, they are looked for like all others. -/
def keptNames : List String := ["abc", "io", "_collections_abc", "_sitebuiltins", "genericpath", "ntpath", "posixpath", "os", "site", "stat", "runpy"]

/-- Embedded replacements of third-party packages: a real one that is installed goes first. -/
initialize replacements : Cell (Std.HashSet String) ← mkCell {}

/-- Embedded module that a name below directory `dir` stands for. -/
def embeddedIn (dir name : String) : BaseIO (Option String) := do
  let root ← libRoot.get
  if dir == root then return some name
  if dir.startsWith (root ++ "/") then return some ((dir.drop (root.length + 1)).toString.replace "/" "." ++ "." ++ name)
  return none

/-- Ends of the names of modules made of machine code. -/
def extSuffixes : List String := [if System.Platform.isOSX then ".cpython-312-darwin.so" else ".cpython-312-x86_64-linux-gnu.so", ".abi3.so", ".so"]

/-- Source file, or directory of a namespace package (empty name), of a module below `dir`. -/
def fileIn (dir name : String) (namespaces : Bool) : BaseIO (Option (String × Bool)) := do
  let last := (name.splitOn ".").getLast!
  if let some n ← embeddedIn dir last then
    if !(← embedded.get).contains n then return none
    return some (if (← libPackages.get).contains n then (dir ++ "/" ++ last ++ "/__init__.py", true) else (dir ++ "/" ++ last ++ ".py", false))
  let base := (if dir.isEmpty then "." else dir) ++ "/" ++ last
  if ← isFile (base ++ "/__init__.py") then
    -- machine code goes before the source, in a package too (mypyc keeps both)
    for x in extSuffixes do if ← isFile (base ++ "/__init__" ++ x) then return some (base ++ "/__init__" ++ x, true)
    return some (base ++ "/__init__.py", true)
  for x in extSuffixes do if ← isFile (base ++ x) then return some (base ++ x, false)
  if ← isFile (base ++ ".py") then return some (base ++ ".py", false)
  if namespaces then if ← isFile (base ++ ".pyc") <||> isFile (base ++ "/__init__.pyc") then return some ("?", false)
  if namespaces && (← (System.FilePath.mk base).isDir) then return some ("", true)
  return none


def notFoundErr {α : Type} (name : String) (extra : String := "") : M α := do
  let msg := s!"No module named {strRepr name}{extra}"
  throw (← mkExcF (excT "ModuleNotFoundError") #[mkText msg] (Dict.ofStrs [("msg", mkText msg), ("name", mkText name)]))

/-- Hide the frames of `importlib` from the traceback of an exception raised by an import. -/
partial def trimImport (e : Value) : M Unit := do
  let always ← isExc e "ImportError"
  let lib (f : Frame) : Bool := f.code.info.file == "<frozen importlib._bootstrap>" || f.code.info.file == "<frozen importlib._bootstrap_external>"
  -- `get_code` of `_embedded.py`, which calls the one of `importlib`: CPython has no such function
  let ours (f : Frame) : Bool := f.code.info.name == "get_code" && f.code.info.file.endsWith "/_embedded.py"
  -- entries, innermost last
  let mut tbs := #[]
  let mut t ← match e.prim with | .exc x => pure (← rdExc x).tb | _ => pure .none
  repeat
    let .obj _ _ (.opq u) := t | break
    let d ← (u.ref TbData).get
    if !ours d.frame then tbs := tbs.push (t, d)
    t := d.next
  if !tbs.any (fun (x : Value × TbData) => lib x.2.frame) then return
  let mut keep := #[]
  let mut chunk := #[]
  for (x, d) in tbs do
    if lib d.frame then
      if always || d.frame.code.info.name == "_call_with_frames_removed" then chunk := #[] else chunk := chunk.push (x, d)
    else
      keep := keep ++ chunk
      chunk := #[]
      keep := keep.push (x, d)
  keep := keep ++ chunk
  let mut next := Value.none
  for (x, _) in keep.reverse do
    if let .obj _ _ (.opq u) := x then (u.ref TbData).modify ({ · with next })
    next := x
  if let .exc x := e.prim then modExc x ({ · with tb := next })

def auditImport (name : String) : M Unit := do
  if ← audited.get then
    let d ← rdDict sysD
    audit "import" (#[mkText name, .none] ++ #["path", "meta_path", "path_hooks"].map fun (n : String) => (d.getStr? n).getD .none)

/-- The module of that name, which is not in `sys.modules`, through `importlib`. -/
def importWarm (boot : Value) (name : String) : M Value := do
  auditImport name
  try callMeth boot "_find_and_load" #[mkText name, (← rdDict builtinsD).getStr? "__import__" |>.getD .none]
  catch e => trimImport e; throw e

/-- `marshal.loads` and `marshal.dumps`. -/
structure PycHooks where
  loads : ByteArray → M Value
  dumps : Value → M ByteArray
initialize pycHooks : Cell (Option PycHooks) ← mkCell none
/-- Give the second file the rights of the first. -/
initialize likeHook : Cell (String → String → M Unit) ← mkCell fun _ _ => pure ()

/-- `-O` level. -/
initialize optLevel : Cell Nat ← mkCell 0

/-- Place of the compiled form of a source, and the 16 bytes that begin it: magic number, flags, time, size. -/
def cachePlace (path : String) : M (Option (String × ByteArray)) := do
  if (← pycHooks.get).isNone || !path.endsWith ".py" then return none
  let .ok m ← (System.FilePath.metadata path).toBaseIO | return none
  let d ← rdDict sysD
  let tag ← match d.getStr? "implementation" with
    | some i => do if let some t := ((← tryAttr i "cache_tag").getD .none).text? then pure t else return none
    | none => return none
  let parts := path.splitOn "/"
  let dir := "/".intercalate parts.dropLast
  let dir := match d.getStr? "pycache_prefix" with
    | some (.str p) | some (.wide p) => p ++ dir
    | _ => dir ++ "/__pycache__"
  let n ← optLevel.get
  let opt := if n > 0 then s!".opt-{n}" else ""
  let le (n : Nat) : ByteArray := ⟨#[n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]⟩
  return some (s!"{dir}/{(parts.getLast!.dropEnd 3).toString}.{tag}{opt}.pyc",
    ⟨#[0xCB, 0x0D, 0x0D, 0x0A]⟩ ++ le 0 ++ le (m.modified.sec % 4294967296).toNat ++ le (m.byteSize.toNat % 4294967296))

inductive Pyc where
  | code (c : Code)
  | none
  /-- Checked by its contents, or made for another file: for `importlib`. -/
  | other

def sourceText (path : String) : M (Option String) := do
  let .ok b ← (IO.FS.readBinFile path).toBaseIO | return none
  try return some (← (← decodeHook.get) b path false) catch _ => return none

/-- What our tree cache has for a `.pyc` file. -/
inductive Own where
  | code (c : Code)
  /-- Nothing, but this source gives the same code: compile it once more to have the tree next time. -/
  | again (src : String)
  /-- What the file says must be run: somebody made or changed it, or the source changed since. -/
  | changed

/-- The code of the `.pyc` file with the contents `b`, made of the source `path`, if they are what we wrote. -/
def ownPyc (path : String) (b : ByteArray) : M Own := do
  if !Tree.pycOwn b then return .changed
  let level ← optLevel.get
  if let some c ← Tree.find path level (Tree.pycKey (Tree.pycData b)) then return .code c
  let some src ← sourceText path | return .changed
  -- the source may have changed unseen: in the same second, or because nobody checks it
  if !Tree.pycOf b src level then return .changed
  if let some c ← Tree.shared src path level then return .code c
  if ← writesPyc then if let some dir ← Tree.getCacheDir then if ← Tree.canStore dir then return .again src
  return .changed

/-- Compiled form of the source `path`, whose version `head` tells: from the file `place`, or the tree that belongs to it. -/
def readPyc (path place : String) (head : ByteArray) : M Pyc := do
  let b := match ← (IO.FS.readBinFile place).toBaseIO with | .ok b => b | .error _ => .empty
  if b.size ≥ 16 && b.extract 0 4 == head.extract 0 4 then
    if b.extract 4 8 != head.extract 4 8 then return .other
    if b.extract 8 16 != head.extract 8 16 then return .none
  else
    -- a source without a compiled form is compiled
    if ← writesPyc then return .none
    if let some src ← sourceText path then if let some c ← Tree.shared src path (← optLevel.get) then return .code c
    return .none
  match ← ownPyc path b with
  | .code c => return .code c
  | .again _ => return .none
  | .changed => pure ()
  let some h ← pycHooks.get | return .none
  match ← (h.loads (b.extract 16 b.size)).toBaseIO with
  | .ok v@(.obj _ _ (.opq u)) =>
    -- what the object holds does not tell the object itself (`frame.f_code`)
    let c ← (u.ref Code).get
    if c.info.file == path then return .code (.mk c.info c.body_ v) else return .other
  | _ => return .other

/-- Keep the compiled form of a source. A place that cannot be written is no error. -/
def writePyc (c : Code) (path place : String) (head : ByteArray) : M Unit := do
  -- what warns is not kept by its contents
  let keep (data : ByteArray) : M Unit := do if (← mine warned).isSome then try Tree.keep c (Tree.pycKey data) catch _ => pure ()
  let some h ← pycHooks.get | return
  -- written already, for a tree that was missing
  if let .ok b ← (IO.FS.readBinFile place).toBaseIO then if b.extract 0 16 == head && Tree.pycOwn b then
    if let some o := c.info.origin then if Tree.pycOf b o.src o.optimize then return ← keep (Tree.pycData b)
  let tmp := s!"{place}.{← IO.Process.getPID}"
  let act : IO Unit := do
    IO.FS.createDirAll ("/".intercalate (place.splitOn "/").dropLast)
    IO.FS.writeBinFile tmp .empty
  if (← act.toBaseIO) matches .error _ then return
  let done ← try
    let b := head ++ (← h.dumps c.self)
    let .ok _ ← (IO.FS.writeBinFile tmp (b ++ Tree.pycEnd b c.info.origin)).toBaseIO | pure false
    keep b
    (← likeHook.get) path tmp
    pure ((← (IO.FS.rename tmp place).toBaseIO) matches .ok _)
  catch _ => pure false
  if !done then discard <| (IO.FS.removeFile tmp).toBaseIO

partial def importModule (name : String) : M Value := do
  if name.isEmpty then valueError "Empty module name"
  let boot ← warmMod.get
  if let some m := (← rdDict sysModules).getStr? name then
    if m matches .none then
      if boot matches .module _ then if !startNames.contains name then return ← importWarm boot name
      let msg := s!"import of {name} halted; None in sys.modules"
      throw (← mkExcF (excT "ModuleNotFoundError") #[mkText msg] (Dict.ofStrs [("msg", mkText msg), ("name", mkText name)]))
    waitModule m name
    return m
  let atStart := startNames.contains name || !(boot matches .module _) && keptNames.contains name
  if boot matches .module _ then if !atStart then return ← importWarm boot name
  if boot matches .none then
    -- names that are not text need the encoding of file names
    if hasSurr name || isFrozen name || name == "importlib" || name.startsWith "importlib." then
      (← warmHook.get)
      return ← importModule name
  auditImport name
  let parts := name.splitOn "."
  let parent := ".".intercalate parts.dropLast
  if let some n := ← native? name then
    let d ← newModule name none false
    for (k, v) in (← n).items do if let some k := k.text? then modDict d (·.setStr k v)
    let m ← mkModule d
    modDict sysModules (·.setStr name m)
    if let some f := (← nativeExec.get)[name]? then f
    return ← specified d m
  if frozenLib.contains name then if ← useFrozen then
    if let some src ← frozenSource name then
      let file := match (← rdDict sysD).getStr? "_stdlib_dir" with | some (.str d) | some (.wide d) => some (d ++ "/" ++ name.replace "." "/" ++ ".py") | _ => none
      let d ← newModule name file false
      return ← finish (← specified d (← run d (do libCode src s!"<frozen {name}>" (← optLevel.get))))
  let mut dirs := #[]
  if atStart then dirs ← startDirs.get
  else if parent.isEmpty then
    match (← rdDict sysD).getStr? "path" with
    | some l => dirs ← toArr l
    | none => raise "RuntimeError" "sys.path must be a list of directory names"
    if (← replacements.get).contains name then
      let root ← libRoot.get
      let isRoot (d : Value) : Bool := match d with | .str s | .wide s => s == root | _ => false
      dirs := dirs.filter (!isRoot ·) ++ dirs.filter isRoot
  else
    let p ← match (← rdDict sysModules).getStr? parent with | some p => pure p | none => importModule parent
    if let some m := (← rdDict sysModules).getStr? name then return m
    -- the package may have started `importlib`, by reading its `__spec__`: what it holds is loaded by it from here on
    if !(boot matches .module _) && (← warmMod.get) matches .module _ then return ← importModule name
    match ← tryAttr p "__path__" with
    | some l =>
      -- `importlib` reads the `__spec__` of the package next
      if !(p matches .module _) then discard <| getattr p "__spec__"
      dirs ← toArr l
    | none => notFoundErr name s!"; {strRepr parent} is not a package"
  let cwd := (← io IO.currentDir).toString
  let mut found := none
  let mut spaces := #[]
  for dir in dirs do
    let some dir := dir.text? | continue
    match ← fileIn dir name true with
    | some ("", _) => spaces := spaces.push ((if dir.isEmpty then cwd else dir) ++ "/" ++ parts.getLast!)
    | some ("?", _) =>
      -- compiled files are for `importlib`
      (← warmHook.get)
      return ← importModule name
    | some r => found := some (dir, r); break
    | none => pure ()
  if let some (_, path, _) := found then if path.endsWith ".so" then
    -- `importlib` loads them
    (← warmHook.get)
    return ← importModule name
  let m ← match found with
    | some (dir, path, pkg) =>
      let path := if dir.isEmpty then cwd ++ (path.drop 1).toString else if path.startsWith "/" then path else cwd ++ "/" ++ path
      let d ← newModule name (some path) pkg
      if pkg then modDict d (·.setStr "__path__" (← mkList #[mkText (path.dropEnd 12).toString]))
      let load (code : M Code) : M Value := do specified d (← run d code)
      let ours ← embeddedIn dir parts.getLast!
      if ours.isNone then
        if let some (place, head) ← cachePlace path then
          modDict d (·.setStr "__cached__" (mkText place))
          if let some (_, ours) := ← devLib.get then if ours.any (fun d => path.startsWith d) then
            audit "open" #[mkText path, .lit "r", .int (if System.Platform.isOSX then 0x1000000 else 524288)]
            let src ← (← decodeHook.get) (← io (IO.FS.readBinFile path)) path true
            return ← finish (← load (do libCode (completed name src) path (← optLevel.get)))
          match ← readPyc path place head with
          | .code c => return ← finish (← load (pure c))
          | .other =>
            (← warmHook.get)
            return ← importModule name
          | .none =>
            audit "open" #[mkText path, .lit "r", .int (if System.Platform.isOSX then 0x1000000 else 524288)]
            let src ← (← decodeHook.get) (← io (IO.FS.readBinFile path)) path true
            return ← finish (← load do
              let c ← compiled src path
              if ← writesPyc then writePyc c path place head
              return c)
      let src ← match ours with
        | some n => pure ((← embedded.get)[n]?.getD "")
        | none => do
          audit "open" #[mkText path, .lit "r", .int (if System.Platform.isOSX then 0x1000000 else 524288)]
          (← decodeHook.get) (← io (IO.FS.readBinFile path)) path true
      load (if ours.isSome then (do libCode (completed name src) path (← optLevel.get)) else compiled src path)
    | none =>
      if spaces.isEmpty then notFoundErr name
      -- a namespace package needs the real thing
      (← warmHook.get)
      return ← importModule name
  finish m
where
  finish (m : Value) : M Value := do
    let parts := name.splitOn "."
    if parts.length > 1 then
      if let some p := (← rdDict sysModules).getStr? (".".intercalate parts.dropLast) then setattr p parts.getLast! m
    return m
  /-- The module is loaded, or has failed: if `importlib` started meanwhile, its `__spec__` says so. -/
  ended : M Unit := do
    if (← warmMod.get) matches .module _ then
      if let some e := (← rdDict sysModules).getStr? "_embedded" then discard <| callMeth e "_ended" #[mkText name]
  /-- What `importlib` would have set, if it runs by now: it may have started meanwhile. -/
  specified (d : U) (m : Value) : M Value := do
    if (← rdDict d).getStr? "__spec__" matches some .none then if (← warmMod.get) matches .module _ then
      if let some e := (← rdDict sysModules).getStr? "_embedded" then discard <| callMeth e "_fix" #[mkText name, m]
    return m
  compiled (src file : String) : M Code := do
    if ← audited.get then audit "compile" #[.bytes src.toUTF8, mkText file]
    if file.endsWith ".py" then sharedCode src file (← optLevel.get) else parseCode src file .exec { file := "", optimize := ← optLevel.get }
  run (d : U) (get : M Code) : M Value := do
    let m ← mkModule d
    modDict sysModules (·.setStr name m)
    modDict d (·.setStr "__builtins__" (.dict builtinsD))
    let saved ← curExc.get
    curExc.set .none
    importing.modify (name :: ·)
    let early := (← warmMod.get) matches .none
    try
      let c ← get
      audit "exec" #[c.self]
      discard <| runModule c d
    catch e =>
      importing.modify (·.erase name)
      if early then ended
      modDict sysModules (·.eraseStr name)
      curExc.set saved
      throw e
    importing.modify (·.erase name)
    if early then ended
    curExc.set saved
    -- a module may replace itself
    return ((← rdDict sysModules).getStr? name).getD m

/-- Load part of `importlib` directly. -/
def loadBoot (name src : String) : M Value := do
  let some s := (← embedded.get)[src]? | raise "ImportError" s!"{src} is missing"
  let d ← newModule name none false
  modDict d (·.setStr "__origname__" (mkText src))
  modDict d (·.setStr "__builtins__" (.module builtinsD))
  modDict sysModules (·.setStr name (.module d))
  discard <| runModule (← libCode s s!"<frozen {src}>") d
  return .module d

/-- Hand imports over to CPython's `importlib`. -/
def warmUp : M Unit := do
  if !((← warmMod.get) matches .none) then return
  warmMod.set (.bool true)
  try
    let old := ((← rdDict sysModules).items.map (·.1)).filterMap fun (k : Value) => match k with | .str s | .wide s => some s | _ => none
    let boot ← loadBoot "_frozen_importlib" "importlib._bootstrap"
    let ext ← loadBoot "_frozen_importlib_external" "importlib._bootstrap_external"
    let emb ← importModule "_embedded"
    discard <| callMeth emb "setup" #[boot, ext, ← mkList (old.map mkText), mkText (← libRoot.get)]
    warmMod.set boot
    for n in ← importing.get do discard <| callMeth emb "_begun" #[mkText n]
  catch e => warmMod.set .none; throw e

initialize
  funcHook.set callFunc
  genHook.set genResume
  genNextHook.set genNext
  agenHook.set stepSub
  callHook.set callAny
  importHook.set importModule
  globalsHook.set noteGlobals
  closeHook.set closeOwned
  warmHook.set warmUp

end LeanPython.VM
