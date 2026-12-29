/- The theorems of `KernelRows.lean`: the shape of the code, `rows[i]` for every index around the ends, a write on the left read on the right, cycles; then their axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelRows
set_option autoImplicit false

namespace RowsTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter

private def program := "def apart():
    return [[], []]
def twice():
    return [[]] * 2
def first(rows):
    rows[0].append(5)
    return rows[-1]
def at(rows, i):
    return rows[i]
def join(rows, i, x):
    rows[i].append(x)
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

/-- info: "apart twice first append" -/
#guard_msgs in #eval withPython fun m => do
  let body (n : String) : M Block := do match ← get m n with | .func r => return (← rdFunc r).code.body | _ => return .mk #[] #[] false
  let one := if (← body "apart") matches .mk #[.ret (.list #[.list #[], .list #[]])] _ _ then "apart" else "?"
  let two := if (← body "twice") matches .mk #[.ret (.bin _ .mult (.list #[.list #[]]) (.const (.int 2)))] _ _ then "twice" else "?"
  let three := match ← body "first" with
    | .mk #[.expr (.meth _ _ (.sub _ (.loc 0 _ _) (.const (.int 0))) n #[.const (.int 5)]), .ret (.sub _ (.loc 0 _ _) (.const (.int (-1))))] _ _ => "first " ++ n.s
    | _ => "?"
  return s!"{one} {two} {three}"

-- `makes_apart`, `makes_twice`, `left_right`
/-- info: "apart: False [] [[5], []]; twice: True [5] [[5], [5]]" -/
#guard_msgs in #eval withPython fun m => do
  let try_ (n : String) : M String := do
    let rows ← call (← get m n) #[]
    let same ← (← getitem rows (.int 0)).is (← getitem rows (.int 1))
    let right ← call (← get m "first") #[rows]
    if !(← right.is (← getitem rows (.int 1))) then return "another object"
    return s!"{n}: {if same then "True" else "False"} {← reprV right} {← reprV rows}"
  return s!"{← try_ "apart"}; {← try_ "twice"}"

-- `does_at`, `out_at`: every length to 5, every index from -8 to 7 (96, of which 30 are in the list)
/-- info: "wrong 0, out 66" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "at"
  let mut (wrong, out) := (0, 0)
  for n in [0:6] do
    let rows ← mkList (← (Array.range n).mapM fun _ => mkList #[])
    let .list r := rows | return "no list"
    for j in [0:16] do
      let i := (j : Int) - 8
      match spot i n, ← hand f #[rows, .int i] with
      | some k, .value v => if !(← v.is (← rdList r)[k]!) then wrong := wrong + 1
      | none, .raised e => out := out + 1; if (← formatExc.headline e) != "IndexError: list index out of range" then wrong := wrong + 1
      | _, _ => wrong := wrong + 1
  return s!"wrong {wrong}, out {out}"

-- `row_append` against the heap of the theorem: three lists that hold one another as they like, written at random; each cell is compared after each step
/-- info: "wrong 0" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "join"
  let mut wrong := 0
  let mut seed := 7
  for _ in [0:60] do
    let lists ← (Array.range 3).mapM fun _ => mkList #[]
    -- what each holds: the numbers of the lists
    let mut held : Array (Array Nat) := #[#[], #[], #[]]
    for u in [0:3] do
      seed := (seed * 1103515245 + 12345) % 2147483648
      let x := seed / 65536 % 3
      let .list r := lists[u]! | return "no list"
      listPush r lists[x]!
      held := held.modify u (·.push x)
    for _ in [0:12] do
      seed := (seed * 1103515245 + 12345) % 2147483648
      let (o, x, c) := (seed / 65536 % 3, seed / 1048576 % 3, seed / 8388608)
      let i := (c % (2 * held[o]!.size) : Nat) - (held[o]!.size : Int)
      let some k := spot i held[o]!.size | return "no place"
      discard <| call f #[lists[o]!, .int i, lists[x]!]
      held := held.modify held[o]![k]! (·.push x)
      for u in [0:3] do
        let .list r := lists[u]! | return "no list"
        let l ← rdList r
        if l.size != held[u]!.size then wrong := wrong + 1
        for (v, y) in l.zip held[u]! do if !(← v.is lists[y]!) then wrong := wrong + 1
  return s!"wrong {wrong}"

/-- info: 'LeanPython.VM.Kernel.does_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_at
/-- info: 'LeanPython.VM.Kernel.out_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms out_at
/-- info: 'LeanPython.VM.Kernel.row_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms row_append
/-- info: 'LeanPython.VM.Kernel.left_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms left_right
/-- info: 'LeanPython.VM.Kernel.row_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms row_other
/-- info: 'LeanPython.VM.Kernel.own_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_cycle
/-- info: 'LeanPython.VM.Kernel.two_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_cycle
/-- info: 'LeanPython.VM.Kernel.makes_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_apart
/-- info: 'LeanPython.VM.Kernel.makes_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_twice
/-- info: 'LeanPython.VM.Kernel.held_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms held_iff
/-- info: 'LeanPython.VM.Kernel.Model.held_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.held_witness
end RowsTest
