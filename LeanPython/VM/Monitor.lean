/- `sys.monitoring`: tools, the events they asked for, and their delivery.
Nothing here runs unless `tracing` is set (see `startTracing` in `Eval.lean`). -/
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
/-- Sets of events of each tool for one code object, by its address; the object is kept, so that the address stays its own. -/
initialize locals : Cell (Std.HashMap USize (Value × Array Nat)) ← mkCell {}
/-- Union of all these sets. -/
initialize wanted : Cell Nat ← mkCell 0
/-- Tools (as a set) that asked not to be told again of an event at a place of a code object. -/
initialize disabled : Cell (Std.HashMap USize (Value × Std.HashMap (Nat × Nat) Nat)) ← mkCell {}
/-- Stands for the position of the unit `i` of a code object: events of code that runs bytecode. -/
def exact (i : Nat) : Nat := 2 ^ 64 + i
/-- Offset standing for a position, as in `f_lasti`. -/
initialize offsetHook : Cell (Value → Nat → M Int) ← mkCell fun _ _ => pure 0
initialize disableV : Value ← newObj objectT .unbound
initialize missingV : Value ← newObj objectT .unbound

def addrOf (code : Value) : USize := match code with | .obj _ d _ => d.addr | _ => 0
def refresh : BaseIO Unit := do
  let mut w := 0
  for g in ← globals.get do w := w ||| g
  for (_, _, l) in (← locals.get).toList do for g in l do w := w ||| g
  wanted.set w
@[inline] def wants (ev : Nat) : BaseIO Bool := return (← wanted.get) >>> ev &&& 1 != 0

/-- Tell the tools of event `ev` at `pos` of a code object. `call` runs a callback with tracing off. -/
def fire (call : Value → Array Value → M Value) (code : Value) (ev pos : Nat) (args : M (Array Value)) : M Unit := do
  -- returns and exceptions of native functions come with their calls
  let bit := if ev == cReturn || ev == cRaise then call_ else ev
  if !(← wants bit) then return
  let key := addrOf code
  let own := match (← locals.get)[key]? with | some (_, l) => l | none => #[]
  let off := match (← disabled.get)[key]? with | some (_, m) => m[(ev, pos)]?.getD 0 | none => 0
  let g ← globals.get
  let mut a := none
  for k in [0:6] do
    let t := 5 - k
    if (g[t]! ||| (if bit < 10 then own[t]?.getD 0 else 0)) >>> bit &&& 1 == 0 || off >>> t &&& 1 != 0 then continue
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
      if ev ≥ 10 && ev != cReturn && ev != cRaise then
        callbacks.modify (·.erase (t, ev))
        valueError s!"Cannot disable {names[ev]!} events. Callback removed."
      disabled.modify fun d => d.alter key fun e =>
        let m := match e with | some (_, m) => m | none => {}
        some (code, m.insert (ev, pos) (m[(ev, pos)]?.getD 0 ||| (1 <<< t)))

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
/-- `follow` for whole code objects, by address, while events are told. -/
initialize follows : Cell (Std.HashMap USize (Value × Std.HashMap Nat (Nat × Bool))) ← mkCell {}
/-- Where a statement leads when it does nothing, and whether that is back to a loop. -/
def after (c : Code) (p : Nat) : BaseIO (Nat × Bool) := do
  let k := addrOf c.self
  let m ← match (← follows.get)[k]? with
    | some (_, m) => pure m
    | none =>
      let m := follow c.body 0 false {}
      follows.modify (·.insert k (c.self, m))
      pure m
  return m[p]?.getD (p, false)

end LeanPython.VM.Mon
