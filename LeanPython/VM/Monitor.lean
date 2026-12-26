/- `sys.monitoring`: tools, the events they asked for, and their delivery.

Nothing is told unless `tracing` is set (see `startTracing` in `Eval.lean`). Events that a tool wants from all code set it for good. Those wanted from
one code object (`set_local_events`) must not make other code slower: a program may ask for them for each expression that it evaluates. They hang on
the code object, with which they end, and `tracing` is set only while a frame with such code is the one that runs. So it is looked at again
- when a frame begins whose code has events, or that is called while `tracing` is set (`runSeen`, `genFull`), and when that call ends;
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
initialize watching : Cell Bool ← mkCell false
/-- How many times a code object began to have events of its own. -/
initialize beginnings : Cell Nat ← mkCell 0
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
  /-- `follow`, once it was needed. -/
  flow : Option (Std.HashMap Nat (Nat × Bool)) := none
instance : Nonempty Own := ⟨{}⟩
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
/-- Does this code have events of its own? -/
@[inline] def watched (c : @& Code) : BaseIO Bool := match c.self with | .obj _ d _ => markedPrim d | _ => return false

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
/-- The events of tool `t` for all code. -/
def setWide (t events : Nat) : BaseIO Unit := do
  globals.modify (·.set! t events)
  let w := (← globals.get).foldl (· ||| ·) 0
  wide.set w
  wanted.set (w ||| (← asked.get))
/-- The events of tool `t` for a code object. Did it have none for any tool, and has some now? -/
def setOwn (code : Value) (t events : Nat) : BaseIO Bool := do
  let .obj _ d _ := code | return false
  let was ← markedPrim d
  if events == 0 && !was then return false
  let c ← ownOf code
  let sets := (← c.modifyGet fun o => (o.sets, { o with sets := #[] })).set! t events
  let now := sets.any (· != 0)
  c.modify ({ · with sets })
  markPrim d now
  asked.modify (· ||| events)
  wanted.modify (· ||| events)
  if was || !now then return false
  watching.set true
  let n ← beginnings.get
  c.modify ({ · with begun := n })
  beginnings.set (n + 1)
  return true
def begun : BaseIO Nat := beginnings.get
/-- Did this code begin to have events after the first `n`? -/
def since (n : Nat) (c : Code) : BaseIO Bool := do
  if !(← watched c) then return false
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
its beginning was told; the only tool of a code object that has enough of a call when it begins is still told of its end. -/
def fire (call : Value → Array Value → M Value) (code : Value) (ev pos : Nat) (args : M (Array Value)) (before : Option Nat := none) : M Unit := do
  let bit := bitOf ev
  if !(← wants bit) then return
  let (own, off) ← match ← own? code with
    | some c => do let o ← c.get; pure (o.sets, if o.offAt == (← restarts.get) then o.off[(bit, pos)]?.getD 0 else 0)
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
    if (← (← call f xs).is disableV) then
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
