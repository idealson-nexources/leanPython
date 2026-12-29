/- The theorems of `KernelNew.lean`: the shape of the code of `run`, what the interpreter has of the class, what a new cell is, and `run` itself against what `run_ends` says; then their axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelNewModel
import Std.Data.HashSet
set_option autoImplicit false

namespace RunTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter

-- the program
private def program := "def weighted(xs: list[int]) -> int:
    i, acc = 0, 0
    while i < len(xs):
        acc += (i + 1) * xs[i]
        i += 1
    return acc
class Gate:
    def __init__(self, cell, fail):
        self.cell, self.fail, self.calls = cell, fail, 0
        self.seen = None
    @property
    def value(self):
        self.calls += 1
        self.seen = len(self.cell)
        self.cell.append(7)
        if self.fail:
            raise ValueError('after callback')
        return self.cell
def mixed(xs, d, gate):
    total = weighted(xs)
    d['a'].append(total)
    y = gate.value
    return len(d['b']), y is d['b']
def run(shared, fail):
    a = [1]
    b = a if shared else [1]
    gate = Gate(a, fail)
    raised = False
    try:
        out = mixed([2, -1, 4], {'a': a, 'b': b}, gate)
    except ValueError:
        raised = True
        out = None
    return out, raised, a, b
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

/-- info: "Gate mixed ValueError; a b; 7 variables" -/
#guard_msgs in #eval withPython fun m => do
  let .func r ← get m "run" | return "no function"
  let c := (← rdFunc r).code
  let words (l : List Nm) := " ".intercalate (l.map fun n : Nm => n.s)
  let text : Value → String | .str s => s | _ => "?"  -- one form: these two are ASCII
  match c.body with
  | .mk #[.assign #[.loc 2] (.list #[.const (.int 1)]), .assign #[.loc 3] (.ite (.loc 0 _ _) (.loc 2 _ _) (.list #[.const (.int 1)])),
      .assign #[.loc 4] (.call _ (.glob gate _) #[.loc 2 _ _, .loc 1 _ _]), .assign #[.loc 5] (.const (.bool false)),
      .try_ (.mk #[.assign #[.loc 6] (.call _ (.glob mix _) #[.list #[.const (.int 2), .const (.int (-1)), .const (.int 4)],
          .dict _ #[(some (.const ka), .loc 2 _ _), (some (.const kb), .loc 3 _ _)], .loc 4 _ _])] _ _)
        #[.mk _ (some (.glob value _)) none (.mk #[.assign #[.loc 5] (.const (.bool true)), .assign #[.loc 6] (.const .none)] _ _)] (.mk #[] _ _) (.mk #[] _ _) false,
      .ret (.tuple #[.loc 6 _ _, .loc 5 _ _, .loc 2 _ _, .loc 3 _ _])] _ _ => return s!"{words [gate, mix, value]}; {text ka} {text kb}; {c.info.slotNames.size} variables"
  | _ => return "other"

-- `Classes`, field by field, before the first instance and after a few
/-- info: "[true, true, true, true, true, true, true, true, true, true, true, true, true, true]" -/
#guard_msgs in #eval withPython fun m => do
  let g ← get m "Gate"
  let .cls c := g | return "no class"
  let one : M (List Bool) := do
    let cd ← rdCls c
    let new_ ← lookupMro g "__new__"
    let init_ ← lookupMro g "__init__"
    let own ← match new_ with | some (.bi "__new__" 0 q) => pure (isCls (← rdFn q).owner objectT) | _ => pure false
    return [own, init_ matches some (.func _), !isCls g typeT, cd.mcls matches .unbound, !cd.native, !cd.noNew, cd.tpNew matches .unbound, !cd.hasDel, cd.nslots == 0, !cd.abstract, !cd.hadNew,
      cd.keys.vals.isEmpty, cd.keys.live == 0, cd.keys.fwd.isNone]
  let before ← one
  for _ in [0:5] do discard <| call g #[.none, .bool true]
  return toString (before.zipWith (· && ·) (← one))

-- `News`: 3000 lists, dicts and instances that live together have cells all different, a new one holds what it was given, and those before it keep what they held
/-- info: "wrong 0" -/
#guard_msgs in #eval withPython fun m => do
  let g ← get m "Gate"
  let mut wrong := 0
  let mut seen : Std.HashSet USize := {}
  let mut all : Array (Value × U × Value) := #[]
  for k in [0:1000] do
    let l ← mkList #[.int k]
    let d ← newDict (← dictSet .empty (.int k) l)
    let o ← newObj g .unbound
    let .list r := l | return "no list"
    let .dict s := d | return "no dict"
    let .obj _ a _ := o | return "no instance"
    if !(← rdDict a).vals.isEmpty then wrong := wrong + 1
    for u in [r, s, a] do
      if seen.contains u.addr then wrong := wrong + 1
      seen := seen.insert u.addr
    all := all.push (d, r, o)
  let mut k := 0
  for (d, r, _) in all do
    if (← reprV d) != s!"\{{k}: [{k}]}" || (← rdList r).size != 1 then wrong := wrong + 1
    k := k + 1
  return s!"wrong {wrong}"

-- `run_ends`, for the four pairs of arguments, many times (the cells that ended are used again)
/-- info: "wrong 0 | (1, False) [1, 12, 7] [1] | None [1, 12, 7] [1] | (3, True) [1, 12, 7] [1, 12, 7] | None [1, 12, 7] [1, 12, 7]" -/
#guard_msgs in #eval withPython fun m => do
  let run ← get m "run"
  let mut wrong := 0
  let mut texts : List String := []
  for round in [0:50] do for shared in [false, true] do for fail in [false, true] do
    let .tuple #[out, raised, a, b] ← call run #[.bool shared, .bool fail] | return "no tuple"
    let told := s!"{if fail then "None" else if shared then "(3, True)" else "(1, False)"} [1, 12, 7] {if shared then "[1, 12, 7]" else "[1]"}"
    let is := s!"{← reprV out} {← reprV a} {← reprV b}"
    if is != told || (← a.is b) != shared || !(raised matches .bool _) || (← truthy raised) != fail then wrong := wrong + 1
    if round == 0 then texts := texts ++ [is]
  return s!"wrong {wrong} | {" | ".intercalate texts}"

/-- info: 'LeanPython.VM.Kernel.makes_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_list
/-- info: 'LeanPython.VM.Kernel.makes_newDict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_newDict
/-- info: 'LeanPython.VM.Kernel.does_dictSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_dictSet
/-- info: 'LeanPython.VM.Kernel.makes_ints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_ints
/-- info: 'LeanPython.VM.Kernel.makes_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_two
/-- info: 'LeanPython.VM.Kernel.makes_newObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_newObj
/-- info: 'LeanPython.VM.Kernel.makes_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_instance
/-- info: 'LeanPython.VM.Kernel.fills_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fills_call
/-- info: 'LeanPython.VM.Kernel.mixing_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixing_call
/-- info: 'LeanPython.VM.Kernel.run_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_ends
/-- info: 'LeanPython.VM.Kernel.runner_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runner_iff
/-- info: 'LeanPython.VM.Kernel.fills_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fills_iff
/-- info: 'LeanPython.VM.Kernel.mixing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixing_iff
/-- info: 'LeanPython.VM.Kernel.Model.run_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.run_witness
/-- info: 'LeanPython.VM.Kernel.goes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_iff
/-- info: 'LeanPython.VM.Kernel.Thrown.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Thrown.fresh
/-- info: 'LeanPython.VM.Kernel.Stock.live_exc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Stock.live_exc
end RunTest
