/- `KernelDefaults.lean`: calls that leave out arguments. The shape of the code; the laws of `LeavesOut` tried on the functions in Python of the modules that are loaded; whole calls beside those that give every argument, with altered laws
that an example refutes; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelDefaults
set_option autoImplicit false

namespace LeftOutTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def program := "import json, collections, argparse, inspect, textwrap, random
rate = 5
def pick(x, y=[]): return y
def show(a, b=rate, c=(1, 2), d=None): return (a, b, c, d)
def keep(v, kept=[], more=1):
    kept.append(v)
    return kept, len(kept) * more
rate = 6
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

/-- info: "pick" -/
#guard_msgs in #eval withPython fun m => do
  let .func r ← getattr (.module m) "pick" | return "no function"
  return if (← rdFunc r).code.body matches .mk #[.ret (.loc 1 _ _)] _ _ then "pick" else "?"

/-- What `Optional` asks of a function of `n` parameters. -/
private def optional (fd : FuncData) : Bool :=
  let i := fd.code.info
  i.simple && i.kind == .plain && !i.useNs && !i.coded && !i.tracer && i.nkw == 0 && !i.hasVar && !i.hasKw && i.cells.isEmpty && i.caps.isEmpty && fd.vector == 0 && fd.defaults.size ≤ i.npos

-- `LeavesOut`, and `bind_completed`: for each function, each number of arguments that may be left out. `usualCall` takes the call that gives all and refuses the others, `plainCall` takes them, and `bindArgs` gives the very objects of
-- `completed`. Altered: the default values are counted from the first parameter.
/-- info: "wrong 0, some functions true, some calls true, altered refuted true" -/
#guard_msgs in #eval withPython fun _ => do
  let mut (funcs, calls, wrong, altered) := (0, 0, 0, 0)
  for v in (← rdDict sysModules).vals do
    let .module d := v | continue
    for (_, f) in pairs (← rdDict d) do
      let .func r := f | continue
      let fd ← (r.ref FuncData).get
      if !(optional fd) || fd.defaults.isEmpty then continue
      funcs := funcs + 1
      let n := fd.code.info.npos
      for k in [n - fd.defaults.size:n + 1] do
        let args : Array Value := (Array.range k).map fun (j : Nat) => .int j
        let usual ← usualCall r args #[] tracing.ref Mon.watching.ref
        if usual != (k == n) || !(← plainCall r tracing.ref Mon.watching.ref) then wrong := wrong + 1
        if k == n then continue
        calls := calls + 1
        let got ← bindArgs fd args #[]
        let want := completed fd.defaults args n
        let first := args ++ fd.defaults.extract k n
        if got.size != n || want.size != n then wrong := wrong + 1
        for (a, b) in got.zip want do if !(← a.is b) then wrong := wrong + 1
        if first.size != n then altered := altered + 1
  return s!"wrong {wrong}, some functions {decide (20 < funcs)}, some calls {decide (100 < calls)}, altered refuted {decide (0 < altered)}"

-- Whole calls: the end is that of the call which gives the kept objects. Altered: the default value is made again at each call, or is what the name of the module holds at the time of the call.
/-- info: "[(0, 5, (1, 2), None), (0, 7, (1, 2), None), (0, 7, 8, None), (0, 7, 8, 9)] [1, 2, 3, 4, 5, 6] wrong 0 of 200, altered: made again 199, of the call 200" -/
#guard_msgs in #eval withPython fun m => do
  let (pick, keep, show_) := (← getattr (.module m) "pick", ← getattr (.module m) "keep", ← getattr (.module m) "show")
  let rows ← mkList #[← call show_ #[.int 0], ← call show_ #[.int 0, .int 7], ← call show_ #[.int 0, .int 7, .int 8], ← call show_ #[.int 0, .int 7, .int 8, .int 9]]
  let .func r := pick | return "no function"
  let kept := (← (r.ref FuncData).get).defaults[0]!
  let .list c := kept | return "no list"
  for j in [0:6] do
    if !(← (← call pick #[.none]).is kept) then return "another object"
    listPush c (.int (j + 1))
  let .func k := keep | return "no function"
  let .list q := (← (k.ref FuncData).get).defaults[0]! | return "no list"
  let mut (wrong, again, late) := (0, 0, 0)
  for j in [0:200] do
    let .tuple #[l, size] ← call keep #[.int j] | wrong := wrong + 1
    if !(← l.is (.list q)) || (← rdList q).size != j + 1 || (← reprV size) != toString (j + 1) then wrong := wrong + 1
    if (← reprV size) != "1" then again := again + 1
    let .tuple a ← call show_ #[.int j] | wrong := wrong + 1
    if (← reprV a[1]!) != (← reprV (← getattr (.module m) "rate")) then late := late + 1
  return s!"{← reprV rows} {← reprV (← call pick #[.none])} wrong {wrong} of 200, altered: made again {again}, of the call {late}"

/-- info: 'LeanPython.VM.Kernel.bind_completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bind_completed
/-- info: 'LeanPython.VM.Kernel.told_goes_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_goes_short
/-- info: 'LeanPython.VM.Kernel.pick_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pick_call
/-- info: 'LeanPython.VM.Kernel.Model.leavesOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.leavesOut
end LeftOutTest
