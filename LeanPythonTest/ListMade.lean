/- The theorems of `KernelDisplay.lean` and `KernelLists.lean`: the shape of the code; the law of a new list tried on the real operations, with small random values; altered laws, of which an example is found that refutes them; then the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelLists
set_option autoImplicit false

namespace ListMadeTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter

private def program := "def line0():
    return []
def line1(a):
    return [a]
def line3(a, b, c):
    return [a, b, c]
def line5(a, b, c, d, e):
    return [a, b, c, d, e]
def note(log, v):
    log.append(v)
    return v
def around(log):
    return [len(log), note(log, 7), len(log), log[-1]]
def spoiled(log):
    return [note(log, 1), log[9], note(log, 2)]
class Loud:
    def __init__(self, xs):
        self.xs = xs
    def __del__(self):
        self.xs.append(0)
def dropped(log):
    [1, 2]
    return log[:]
def heard(log):
    [Loud(log), 2]
    return log[:]
"
private def withPython (act : U → M String) : BaseIO String := do
  hosted.set true
  hereIsMain
  config.set { argv := #[""] }
  let r ← (do
    start (← libPath)
    runSource program "t.py" none
    let some (.module d) := (← rdDict sysModules).getStr? "__main__" | return "no __main__"
    act d : M String).toBaseIO
  let r ← match r with
    | .ok s => pure s
    | .error e => match ← (formatExc.headline e).toBaseIO with | .ok m => pure m | .error _ => pure "exception"
  discard <| finish.toBaseIO
  return r
private def get (d : U) (n : String) : M Value := getattr (.module d) n
private def cell (v : Value) : M U := do
  match v with
  | .list r => return r
  | _ => raise "TypeError" "no list"
/-- The same objects, in the same order. -/
private def alike (a b : Array Value) : BaseIO Bool := do
  if a.size != b.size then return false
  for (x, y) in a.zip b do if !(← x.is y) then return false
  return true
private def next (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2147483648

-- `lineCode`: what `line_call` asks of the body, for 0, 1, 3 and 5 variables
/-- info: "[0, 1, 3, 5]" -/
#guard_msgs in #eval withPython fun m => do
  let mut good : Array Nat := #[]
  for n in [0, 1, 3, 5] do
    let body : Block ← match ← get m s!"line{n}" with | .func r => pure (← rdFunc r).code.body | _ => pure (.mk #[] #[] false)
    match body with
    | .mk #[.ret (.list es)] _ _ => if es.size == n && ((Array.range n).zip es).all (fun (i, e) => match e with | .loc j _ _ => i == j | _ => false) then good := good.push n
    | _ => pure ()
  return s!"{good.toList}"

-- `line_call`: 300 calls with 0, 1, 3 or 5 values, numbers and lists that were made before, which stay. The new list is none of them, it holds the very values that were given, and none of the others changes. `altered`: "the new list is the one before" and
-- "it holds copies: other lists with the same items" are refuted
/-- info: "wrong 0, altered refuted 300 and refuted" -/
#guard_msgs in #eval withPython fun m => do
  let fs ← #[0, 1, 3, 5].mapM fun n => return (n, ← get m s!"line{n}")
  let mut made : Array (Value × Array Value) := #[]
  let mut (wrong, apart, shared, seed) := (0, 0, 0, 5)
  for _ in [0:300] do
    seed := next seed
    let (n, f) := fs[seed / 65536 % 4]!
    let mut vs : Array Value := #[]
    for _ in [0:n] do
      seed := next seed
      let x := seed / 65536
      vs := vs.push (if x % 2 == 0 && made.size > 0 then made[x / 2 % made.size]!.1 else .int (x % 3))
    let new ← call f vs
    if !(← alike (← rdList (← cell new)) vs) then wrong := wrong + 1
    for (old, held) in made do
      if ← new.is old then wrong := wrong + 1
      if !(← alike (← rdList (← cell old)) held) then wrong := wrong + 1
    match made.back? with
    | some (old, _) => if !(← new.is old) then apart := apart + 1
    | none => apart := apart + 1
    for (v, x) in (← rdList (← cell new)).zip vs do if v matches .list _ then if ← v.is x then shared := shared + 1
    made := made.push (new, vs)
  return s!"wrong {wrong}, altered refuted {apart} and {if shared > 0 then "refuted" else "stands"}"

-- `Items`: from left to right, each in the memory that the one before leaves. "All read the memory of the start" would give `[2, 7, 2, 6]`, and "from right to left" `[3, 7, 2, 6]`
/-- info: "[2, 7, 3, 7], and the log [5, 6, 7]" -/
#guard_msgs in #eval withPython fun m => do
  let log ← mkList #[.int 5, .int 6]
  let got ← call (← get m "around") #[log]
  return s!"{← reprV got}, and the log {← reprV log}"

-- `raised_display`: the item before has run and what it wrote is there, the one behind does not run
/-- info: "IndexError: list index out of range, and the log [1]" -/
#guard_msgs in #eval withPython fun m => do
  let log ← mkList #[]
  match ← hand (← get m "spoiled") #[log] with
  | .raised e => return s!"{← formatExc.headline e}, and the log {← reprV log}"
  | _ => return "no exception"

-- `fits` cannot be left out: the end of a list ends its items, and a `__del__` may write in a list
/-- info: "told: []; without the hypothesis: [0]" -/
#guard_msgs in #eval withPython fun m => do
  let try_ (n : String) : M String := do reprV (← call (← get m n) #[← mkList #[]])
  return s!"told: {← try_ "dropped"}; without the hypothesis: {← try_ "heard"}"

-- `left`: a list is one object of the 1023, of whatever length. After an alert and 1023 - k others, k lists bring no alert and the next does. "A list of n items counts for n" is refuted: 40 lists of 5 would be 200
/-- info: "as told 4 of 4" -/
#guard_msgs in #eval withPython fun m => do
  let mut good := 0
  for n in [0, 1, 3, 5] do
    let f ← get m s!"line{n}"
    let vs : Array Value := (Array.range n).map fun (i : Nat) => .int i
    discard <| call f vs
    while !(← attending) do Gc.tick 0
    discard <| orderly
    for _ in [0:1023 - 40] do Gc.tick 0
    let mut kept : Array Value := #[]
    for _ in [0:40] do kept := kept.push (← call f vs)
    let quiet := !(← attending)
    Gc.tick 0
    if quiet && (← attending) && kept.size == 40 then good := good + 1
  return s!"as told {good} of 4"

/-- info: 'LeanPython.VM.Kernel.makes_display' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_display
/-- info: 'LeanPython.VM.Kernel.raised_display' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raised_display
/-- info: 'LeanPython.VM.Kernel.told_display' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_display
/-- info: 'LeanPython.VM.Kernel.line_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms line_call
/-- info: 'LeanPython.VM.Kernel.Model.one_cell_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.one_cell_refused
/-- info: 'LeanPython.VM.Kernel.Model.loud_item_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.loud_item_refused
/-- info: 'LeanPython.VM.Kernel.Model.lists_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.lists_joint
/-- info: 'LeanPython.VM.Kernel.Model.lists_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.lists_world
end ListMadeTest
