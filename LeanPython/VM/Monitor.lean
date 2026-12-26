/- `sys.monitoring`: tools, the events they asked for, and their delivery.

Nothing is told unless `tracing` is set (see `startTracing` in `Eval.lean`), which makes code much slower. It is set only while a frame is the one that
runs whose code is `watched`: a tool wants an event from it, from this code object (`set_local_events`; these events hang on it, and end with it) or from
all code, and can still be told of it. A tool that answers `DISABLE` is not told again of an event at a place: once this holds for each place where the
code object can give an event that is wanted, it is `quiet` and runs like any other, until `restart_events`, or until other events are wanted.
So `tracing` is looked at again
- when a frame begins whose code is watched, or that is called while `tracing` is set (`runSeen`, `genFull`), and when that call ends;
- when a call ends with an exception, or whose frame has an object (`goOn`). Code that begins to be watched while frames run it gives an object to those
  that they called (`beginFrames`): a call that began before still has them go on watched. -/
import LeanPython.VM.Obj
set_option autoImplicit false

namespace LeanPython.VM.Mon

/-- Names of the events; the number of an event is its place here. -/
def names : Array String := #["PY_START", "PY_RESUME", "PY_RETURN", "PY_YIELD", "CALL", "LINE", "INSTRUCTION", "JUMP", "BRANCH", "STOP_ITERATION",
  "RAISE", "EXCEPTION_HANDLED", "PY_UNWIND", "PY_THROW", "RERAISE", "C_RETURN", "C_RAISE"]
def pyStart := 0
def pyResume := 1
def pyReturn := 2
def pyYield := 3
def call_ := 4
def line := 5
def instruction := 6
def jump := 7
def branch := 8
def stopIteration := 9
def raise_ := 10
def handled := 11
def unwind := 12
def throw_ := 13
def reraise := 14
def cReturn := 15
def cRaise := 16

initialize tools : Cell (Array Value) ← mkCell (Array.replicate 6 .none)
/-- Function of a tool for an event. -/
initialize callbacks : Cell (Std.HashMap (Nat × Nat) Value) ← mkCell {}
/-- Set of events of each tool, for all code. -/
initialize globals : Cell (Array Nat) ← mkCell (Array.replicate 6 0)
/-- Their union. -/
initialize wide : Cell Nat ← mkCell 0
/-- All that was ever wanted from one code object, and that with `wide`. -/
initialize asked : Cell Nat ← mkCell 0
initialize wanted : Cell Nat ← mkCell 0
/-- Did a code object ever get events of its own? -/
initialize marked : Cell Bool ← mkCell false
/-- May code be watched: is that so, or are events wanted from all code? Also set while C evaluates the frames (`frameEval`). -/
initialize watching : Cell Bool ← mkCell false
/-- How many times code began to be watched, for a code object or for all. -/
initialize beginnings : Cell Nat ← mkCell 0
/-- `beginnings` when all code that is now watched last began to be. -/
initialize allBegun : Cell Nat ← mkCell 0
/-- Changes with the events that are wanted from all code and with `restart_events`: never the same number twice, in any interpreter (`stamps`). -/
initialize stamp : Cell Nat ← mkCell 0
initialize stamps : Cell Nat ← mkCell 0
/-- Number of calls of `restart_events`. -/
initialize restarts : Cell Nat ← mkCell 0
/-- What tools asked for about one code object. -/
structure Own where
  /-- Set of events of each tool. -/
  sets : Array Nat := Array.replicate 6 0
  /-- `beginnings` when these sets were last empty. -/
  begun : Nat := 0
  /-- Tools (as a set) that asked not to be told again of an event at a place; holds until `restarts` changes. -/
  off : Std.HashMap (Nat × Nat) Nat := {}
  offAt : Nat := 0
  /-- Known to be quiet, or not to be with so many places in `off`, while `stamp` is this. -/
  quietAt : Option Nat := none
  loudAt : Option (Nat × Nat) := none
  /-- `placesHook`, once it was needed. -/
  places : Option (Option (Array (Nat × Nat × Nat))) := none
  /-- `follow`, once it was needed. -/
  flow : Option (Std.HashMap Nat (Nat × Bool)) := none
instance : Nonempty Own := ⟨{}⟩
/-- Tools that had enough of event `bit` at a place, under either of its names. -/
def Own.enough (o : Own) (bit pos alt : Nat) : Nat :=
  let n := o.off[(bit, pos)]?.getD 0
  if alt == pos then n else n ||| o.off[(bit, alt)]?.getD 0
/-- Stands for the position of the unit `i` of a code object: events of code that runs bytecode. What `packPos` gives is never in this range: in line 0
nothing has half a million lines. -/
def exact (i : Nat) : Nat := 0x8000000000000 + i
def exact? (p : Nat) : Option Nat := if p >>> 51 == 1 then some (p &&& 0x7FFFFFFFFFFFF) else none
/-- Offset standing for a position, as in `f_lasti`. -/
initialize offsetHook : Cell (Value → Nat → M Int) ← mkCell fun _ _ => pure 0
initialize disableV : Value ← mkObj objectT .unbound
initialize missingV : Value ← mkObj objectT .unbound

-- the mark of a code object that has events of its own, on the cell of its attributes (see `cellSet`)
@[extern c inline "((uint8_t)(((lean_object*)#1)->m_other >> 7))"] private opaque markedPrim (d : @& U) : BaseIO Bool
@[extern c inline "({ lean_object* o_ = (lean_object*)#1; o_->m_other = (o_->m_other & 127) | (#2 << 7); lean_box(0); })"]
private opaque markPrim (d : @& U) (on : Bool) : BaseIO Unit

/-- Where the attributes of a code object keep its `Own`. -/
def ownNm : Nm := .of "$events"
def own? (code : Value) : BaseIO (Option (Cell Own)) := do
  let .obj _ d _ := code | return none
  match (← (d.ref Dict).get).getStr? ownNm with
  | some (.opq u) => return some (u.ref Own)
  | _ => return none
def ownOf (code : Value) : BaseIO (Cell Own) := do
  if let some c ← own? code then return c
  let c ← mkCell ({} : Own)
  if let .obj _ d _ := code then (d.ref Dict).modify (·.setStr ownNm (.opq c.ref))
  return c
/-- The places where code gives the events in `countable`, `pyStart` apart: each event with what `fire` gets as its place, and `alt`. `none` for code whose places
are not known, which is never quiet. -/
initialize placesHook : Cell (Value → BaseIO (Option (Array (Nat × Nat × Nat)))) ← mkCell fun _ => pure none
/-- Events whose places are known. The others keep code watched: the end of a call is told to who had enough of its beginning, and the exceptions cannot
be disabled. -/
def countable : Nat := [pyStart, pyResume, pyReturn, pyYield, line, jump, branch].foldl (fun n e => n ||| (1 <<< e)) 0
/-- The events that tool `t` wants from a code object. -/
@[inline] def askedOf (g sets : Array Nat) (t : Nat) : Nat := g[t]! ||| (sets[t]?.getD 0 &&& 1023)
/-- Has every tool enough of each event that it wants from this code, wherever that can happen? -/
@[noinline] def quiet (code : @& Value) : BaseIO Bool := do
  let some cell ← own? code | return false
  let now ← stamp.get
  let o ← cell.get
  if o.quietAt == some now then return true
  if o.loudAt == some (now, o.off.size) then return false
  let g ← globals.get
  let wants := (Array.range 6).map (askedOf g o.sets)
  let all := wants.foldl (· ||| ·) 0
  let yes ← if all == 0 then pure true else if all &&& countable != all || o.off.size == 0 || o.offAt != (← restarts.get) then pure false else do
    -- the tools that want `ev` had enough of it at `pos`
    let enough (ev : Nat) (off : Nat) : Bool := (List.range 6).all fun t => wants[t]! >>> ev &&& 1 == 0 || off >>> t &&& 1 != 0
    -- a code object begins in one place only
    if all &&& 1 != 0 && !(o.off.fold (fun b (ev, _) off => b || ev == pyStart && enough pyStart off) false) then pure false else
    if all == 1 then pure true else
    let ps ← match o.places with
      | some ps => pure ps
      | none => do
        let ps ← (← placesHook.get) code
        cell.modify ({ · with places := some ps })
        pure ps
    match ps with
    | some ps => pure (ps.all fun (ev, pos, alt) => all >>> ev &&& 1 == 0 || enough ev (o.enough ev pos alt))
    | none => pure false
  if yes then cell.modify ({ · with quietAt := some now }) else
    let n := o.off.size
    cell.modify ({ · with loudAt := some (now, n) })
  return yes
/-- Is a tool still to be told of what this code does? -/
@[inline] def watchedV (code : @& Value) : BaseIO Bool := do
  let own ← match code with | .obj _ d _ => markedPrim d | _ => pure false
  if own then return !(← quiet code)
  if (← wide.get) == 0 then return false
  return !(← quiet code)
@[inline] def watched (c : @& Code) : BaseIO Bool := watchedV c.self
/-- The same for a frame that has begun: it will not give `PY_START`. -/
def watchedOn (c : @& Code) : BaseIO Bool := do
  if !(← watched c) then return false
  let own ← match ← own? c.self with
    | some o => pure ((← o.get).sets.foldl (· ||| ·) 0)
    | none => pure 0
  return ((← wide.get) ||| own) >>> 1 != 0

/-- All code that is watched may only now have begun to be: `beginFrames (since n)`, with the number `begun` gave before, has to follow. -/
def beginAll : BaseIO Unit := do
  let n ← beginnings.get
  allBegun.set n
  beginnings.set (n + 1)
def newStamp : BaseIO Unit := do
  let n := (← stamps.get) + 1
  stamps.set n
  stamp.set n
/-- `evaluated`: does C evaluate the frames? -/
def setWatching (evaluated : Bool) : BaseIO Unit := do watching.set (evaluated || (← marked.get) || (← wide.get) != 0)
/-- The events of tool `t` for all code. `setWatching` has to follow. -/
def setWide (t events : Nat) : BaseIO Unit := do
  let old := (← globals.get)[t]!
  globals.modify (·.set! t events)
  let w := (← globals.get).foldl (· ||| ·) 0
  wide.set w
  wanted.set (w ||| (← asked.get))
  if old == events then return
  newStamp
  if old ||| events != old then beginAll
/-- `DISABLE` no longer holds. -/
def restart : BaseIO Unit := do
  restarts.modify (· + 1)
  newStamp
  beginAll
/-- The events of tool `t` for a code object. Was it not watched, and is now? -/
def setOwn (code : Value) (t events : Nat) : BaseIO Bool := do
  let .obj _ d _ := code | return false
  if events == 0 && !(← markedPrim d) then return false
  let was ← watchedV code
  let own ← ownOf code
  let sets := (← own.modifyGet fun o => (o.sets, { o with sets := #[] })).set! t events
  let now := sets.any (· != 0)
  own.modify ({ · with sets, quietAt := none, loudAt := none })
  markPrim d now
  asked.modify (· ||| events)
  wanted.modify (· ||| events)
  if now then marked.set true; watching.set true
  if was || !(← watchedV code) then return false
  let n ← beginnings.get
  own.modify ({ · with begun := n })
  beginnings.set (n + 1)
  return true
def begun : BaseIO Nat := beginnings.get
/-- Did this code begin to be watched after the first `n` times? -/
def since (n : Nat) (c : Code) : BaseIO Bool := do
  if !(← watched c) then return false
  if (← allBegun.get) ≥ n then return true
  let some o ← own? c.self | return false
  return (← o.get).begun ≥ n
@[inline] def wants (ev : Nat) : BaseIO Bool := return (← wanted.get) >>> ev &&& 1 != 0

/-- The event that a tool asks for to be told of `ev`: returns and exceptions of native functions come with their calls. -/
def bitOf (ev : Nat) : Nat := if ev == cReturn || ev == cRaise then call_ else ev
/-- Tools (as a set) that had enough of event `bit` at `pos` of a code object. -/
def offAt (code : Value) (bit pos : Nat) : BaseIO Nat := do
  let some c ← own? code | return 0
  let o ← c.get
  return if o.offAt == (← restarts.get) then o.off[(bit, pos)]?.getD 0 else 0
/-- Tell the tools of event `ev` at `pos` of a code object. `call` runs a callback with tracing off. `before`: for the end of a call, `offAt` before
its beginning was told; the only tool of a code object that has enough of a call when it begins is still told of its end. `alt`: another name of the place,
which a frame gave that ran the tree: the number of a line. -/
def fire (call : Value → Array Value → M Value) (code : Value) (ev pos : Nat) (args : M (Array Value)) (before : Option Nat := none) (alt : Nat := pos) : M Unit := do
  let bit := bitOf ev
  if !(← wants bit) then return
  let (own, off) ← match ← own? code with
    | some c => do let o ← c.get; pure (o.sets, if o.offAt == (← restarts.get) then o.enough bit pos alt else 0)
    | none => pure (#[], 0)
  let g ← globals.get
  let asks (t : Nat) : Bool := (g[t]! ||| (if bit < 10 then own[t]?.getD 0 else 0)) >>> bit &&& 1 != 0
  let off := match before with
    | some b => if ((List.range 6).filter asks).length > 1 then off else b
    | none => off
  let mut a := none
  for k in [0:6] do
    let t := 5 - k
    if !asks t || off >>> t &&& 1 != 0 then continue
    let some f := (← callbacks.get)[(t, ev)]? | continue
    let xs ← match a with
      | some xs => pure xs
      | none => do
        let mut xs := #[code]
        if ev != line then xs := xs.push (.int (← (← offsetHook.get) code pos))
        xs := xs ++ (← args)
        a := some xs
        pure xs
    if (← call f xs).is disableV then
      if ev ≥ 10 then
        callbacks.modify (·.erase (t, ev))
        valueError s!"Cannot disable {names[ev]!} events. Callback removed."
      let now ← restarts.get
      (← ownOf code).modify fun o =>
        let (o, m) := if o.offAt == now then ({ o with off := {} }, o.off) else ({ o with off := {} }, {})
        { o with offAt := now, off := m.insert (ev, pos) (m[(ev, pos)]?.getD 0 ||| (1 <<< t)) }

/-- First position executed by a block, `next` for an empty one. -/
def first (b : Block) (next : Nat) : Nat := match b with | .mk _ ps _ => ps[0]?.getD next

/-- What follows each `if` and loop of a block, itself followed by `next`; for the `if`s, whether that is the start of a loop. -/
partial def follow (b : Block) (next : Nat) (back : Bool) (m : Std.HashMap Nat (Nat × Bool)) : Std.HashMap Nat (Nat × Bool) := Id.run do
  let .mk ss ps _ := b
  let mut m := m
  for h : i in [0:ss.size] do
    let p := ps[i]!
    let last := i + 1 ≥ ss.size
    let n := if last then next else ps[i + 1]!
    let bk := last && back
    match ss[i] with
    | .ite _ x y => m := follow y n bk (follow x n bk (m.insert p (n, bk)))
    | .loop _ x y | .for_ _ _ _ x y => m := follow y n bk (follow x p true (m.insert p (n, bk)))
    | .with_ _ _ _ x => m := follow x n false m
    | .try_ x hs y f _ =>
      let n := first f n
      m := follow f n false (follow y n false (follow x (first y n) false m))
      for .mk _ _ _ x in hs do m := follow x n false m
    | .match_ _ cs => for .mk _ _ _ x in cs do m := follow x n false m
    | _ => pure ()
  return m
/-- Where a statement leads when it does nothing, and whether that is back to a loop. -/
def after (c : Code) (p : Nat) : BaseIO (Nat × Bool) := do
  let own ← ownOf c.self
  let m ← match (← own.get).flow with
    | some m => pure m
    | none =>
      let m := follow c.body 0 false {}
      own.modify ({ · with flow := some m })
      pure m
  return m[p]?.getD (p, false)

end LeanPython.VM.Mon
