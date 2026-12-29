/- The theorems of `KernelMixed.lean` and `KernelInit.lean`: the shape of the program that they speak of, the program itself against what they say, for each way in which its lists are the same, then their axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelInit
set_option autoImplicit false

namespace MixedTest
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

-- the code is the one of the theorems, with the names in their places
/-- info: "weighted: len; mixed: weighted a append value len b b; value: calls seen len cell append cell fail cell" -/
#guard_msgs in #eval withPython fun m => do
  let code (v : Value) : M (Block × Nat) := do match v with | .func r => let c := (← rdFunc r).code; return (c.body, c.info.slotNames.size) | _ => return (.mk #[] #[] false, 0)
  let words (l : List Nm) := " ".intercalate (l.map fun n : Nm => n.s)
  let text : Value → String | .str s => s | _ => "?"  -- one form: these two are ASCII
  let one := match ← code (← get m "weighted") with
    | (.mk #[.assign #[.seq _ #[.loc 1, .loc 2] none] (.const (.tuple #[.int 0, .int 0])), .loop (.cmp _ (.loc 1 _ _) #[(.lt, .call _ (.glob len _) #[.loc 0 _ _])])
          (.mk #[.aug (.loc 2) .add (.bin _ .mult (.bin _ .add (.loc 1 _ _) (.const (.int 1))) (.sub _ (.loc 0 _ _) (.loc 1 _ _))) _, .aug (.loc 1) .add (.const (.int 1)) _] _ _) (.mk #[] _ _),
        .ret (.loc 2 _ _)] _ _, 3) => s!"weighted: {words [len]}"
    | _ => "other"
  let two := match ← code (← get m "mixed") with
    | (.mk #[.assign #[.loc 3] (.call _ (.glob wn _) #[.loc 0 _ _]), .expr (.meth _ _ (.sub _ (.loc 1 _ _) (.const ka)) app #[.loc 3 _ _]), .assign #[.loc 4] (.attr _ (.loc 2 _ _) n),
        .ret (.tuple #[.call _ (.glob len _) #[.sub _ (.loc 1 _ _) (.const kb)], .cmp _ (.loc 4 _ _) #[(.is_, .sub _ (.loc 1 _ _) (.const kb'))]])] _ _, 5) =>
      s!"mixed: {words [wn]} {text ka} {words [app, n, len]} {text kb} {text kb'}"
    | _ => "other"
  let .obj (.cls c) _ _ ← call (← get m "Gate") #[.none, .bool false] | return "no instance"
  let n : Nm := "value"
  let .obj _ _ (.prop pr) ← mroStr c n.h n.s | return "no property"
  let three := match ← code (← (pr.ref PropData).get).get with
    | (.mk #[.aug (.attr _ (.loc 0 _ _) calls) .add (.const (.int 1)) _, .assign #[.attr _ (.loc 0 _ _) seen] (.call _ (.glob len _) #[.attr _ (.loc 0 _ _) cell]),
        .expr (.meth _ _ (.attr _ (.loc 0 _ _) cell') app #[.const (.int 7)]), .ite (.attr _ (.loc 0 _ _) fail) (.mk #[.raise (some _) none] _ _) (.mk #[] _ _),
        .ret (.attr _ (.loc 0 _ _) cell'')] _ _, _) => s!"value: {words [calls, seen, len, cell, app, cell', fail, cell'']}"
    | _ => "other"
  return s!"{one}; {two}; {three}"

/-- info: "cell fail calls; cell fail; seen" -/
#guard_msgs in #eval withPython fun m => do
  let .func r ← getattr (← get m "Gate") "__init__" | return "no function"
  let words (l : List Nm) := " ".intercalate (l.map fun n : Nm => n.s)
  match (← rdFunc r).code.body with
  | .mk #[.assign #[.seq _ #[.attr _ (.loc 0 _ _) cell, .attr _ (.loc 0 _ _) fail, .attr _ (.loc 0 _ _) calls] none] (.tuple #[.loc 1 nc _, .loc 2 nf _, .const (.int 0)]),
      .assign #[.attr _ (.loc 0 _ _) seen] (.const .none)] _ _ => return s!"{words [cell, fail, calls]}; {nc} {nf}; {words [seen]}"
  | _ => return "other"
-- the attributes, in the order of `fresh`: the first instance, which teaches its keys to the class, those that begin with them, and one that has some already
/-- info: "wrong 0 | {'cell': 1, 'fail': 2, 'calls': 0, 'seen': None} | {'calls': 0, 'x': 5, 'cell': 1, 'fail': 2, 'seen': None}" -/
#guard_msgs in #eval withPython fun m => do
  let g ← get m "Gate"
  let mut wrong := 0
  let read (o : Value) : M String := do reprV (← getattr o "__dict__")
  let new (names : List String) : M Value := do
    let o ← call (← getattr g "__new__") #[g]
    for n in names do setattr o n (.int 5)
    discard <| call (← getattr g "__init__") #[o, .int 1, .int 2]
    return o
  let first ← read (← new [])
  for _ in [0:50] do if (← read (← new [])) != first then wrong := wrong + 1
  let o ← new ["calls", "x"]
  for _ in [0:20] do if (← read (← new [])) != first then wrong := wrong + 1
  return s!"wrong {wrong} | {first} | {← read o}"

/-- What `mixed_call` says, for these lists: what `a`, `b` and `e` hold at the end, `calls`, `seen`, the value. `1`, `2`, `3`: which list is which. -/
private def told (ns : Array Int) (xs a b e : Nat) (start : Nat → Array Int) (fail : Bool) : String :=
  let s := (List.range ns.size).foldl (fun s (k : Nat) => s + (k + 1) * ns[k]!) (0 : Int)
  let one (u : Nat) := if u = a then (start u).push s else start u
  let two (u : Nat) := if u = e then (one u).push 7 else one u
  s!"{(two xs).toList} {(two a).toList} {(two b).toList} {(two e).toList} 1 {(one e).size} " ++
    if fail then "ValueError('after callback')" else s!"({(two b).size}, {if e = b then "True" else "False"})"

-- every way for four names to be of one to four lists (15), five contents, both ends
-- each run twice: by the interpreter, then by the translation of `handed_ends`, whose laws are those of the operations of the VM
/-- info: "300 runs, wrong 0" -/
#guard_msgs in #eval withPython fun m => do
  let mut (runs, wrong) := (0, 0)
  for ns in [#[], #[5], #[2, -1, 4], #[10 ^ 30, -7, 0, -(10 ^ 31)], (Array.range 300).map fun k : Nat => (k : Int) - 100] do
    for a in [0:2] do for b in [0:a + 2] do for e in [0:(max a b) + 2] do for fail in [false, true] do for lean in [false, true] do
      let start (u : Nat) : Array Int := if u = 0 then ns else #[1]
      let lists ← (List.range 4).mapM fun u => mkList ((start u).map .int)
      let at_ (u : Nat) := lists[u]!
      let d ← mkDict .empty
      setitem d (mkText "a") (at_ a)
      setitem d (mkText "b") (at_ b)
      let gate ← call (← get m "Gate") #[at_ e, .bool fail]
      let total := (List.range ns.size).foldl (fun s (k : Nat) => s + (k + 1) * ns[k]!) (0 : Int)
      let r ← if lean then
          try
            let v ← handed (.int total) d (mkText "a") (mkText "b") (fun l x => match l with | .list r => listPush r x | _ => throw .none)
              (fun l => match l with | .list r => do return .int (← rdList r).size | _ => throw .none) (handRead gate "value")
            pure (.value v)
          catch x => pure (.raised x)
        else hand (← get m "mixed") #[at_ 0, d, gate]
      let last ← match r with | .value v | .raised v => reprV v | .refused _ => pure "refused"
      let parts ← [at_ 0, at_ a, at_ b, at_ e, ← getattr gate "calls", ← getattr gate "seen"].mapM fun v => reprV v
      if " ".intercalate (parts ++ [last]) != told ns 0 a b e start fail then wrong := wrong + 1
      runs := runs + 1
  return s!"{runs} runs, wrong {wrong}"

/-- info: 'LeanPython.VM.Kernel.while_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms while_rule
/-- info: 'LeanPython.VM.Kernel.does_while' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_while
/-- info: 'LeanPython.VM.Kernel.does_assign_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_assign_two
/-- info: 'LeanPython.VM.Kernel.does_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_is
/-- info: 'LeanPython.VM.Kernel.does_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_two
/-- info: 'LeanPython.VM.Kernel.raised_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raised_assign
/-- info: 'LeanPython.VM.Kernel.does_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_sub
/-- info: 'LeanPython.VM.Kernel.weighted_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weighted_ends
/-- info: 'LeanPython.VM.Kernel.weighted_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weighted_call
/-- info: 'LeanPython.VM.Kernel.mixed_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixed_ends
/-- info: 'LeanPython.VM.Kernel.mixed_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixed_call
/-- info: 'LeanPython.VM.Kernel.mixed_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixed_shared
/-- info: 'LeanPython.VM.Kernel.mixed_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixed_apart
/-- info: 'LeanPython.VM.Kernel.mixed_beside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixed_beside
/-- info: 'LeanPython.VM.Kernel.mixed_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixed_own
/-- info: 'LeanPython.VM.Kernel.opened_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms opened_iff
/-- info: 'LeanPython.VM.Kernel.gated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gated_iff
/-- info: 'LeanPython.VM.Kernel.summed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms summed_iff
/-- info: 'LeanPython.VM.Kernel.mixes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixes_iff
/-- info: 'LeanPython.VM.Kernel.slots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slots_iff
/-- info: 'LeanPython.VM.Kernel.lists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_iff
/-- info: 'LeanPython.VM.Kernel.fresh_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fresh_before
/-- info: 'LeanPython.VM.Kernel.Model.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.witness
/-- info: 'LeanPython.VM.Kernel.Model.slots_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.slots_whole
/-- info: 'LeanPython.VM.Kernel.Model.lists_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.lists_whole
/-- info: 'LeanPython.VM.Kernel.handed_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handed_ends
/-- info: 'LeanPython.VM.Kernel.around_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms around_iff
/-- info: 'LeanPython.VM.Kernel.nextIs_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nextIs_key
/-- info: 'LeanPython.VM.Kernel.fill_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fill_pairs
/-- info: 'LeanPython.VM.Kernel.does_putAttr_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_putAttr_new
/-- info: 'LeanPython.VM.Kernel.does_store_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_store_new
/-- info: 'LeanPython.VM.Kernel.init_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_ends
/-- info: 'LeanPython.VM.Kernel.init_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_call
/-- info: 'LeanPython.VM.Kernel.inits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inits_iff
/-- info: 'LeanPython.VM.Kernel.Model.init_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.init_witness
/-- info: 'LeanPython.VM.Kernel.handed_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handed_call
/-- info: 'LeanPython.VM.Kernel.asks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms asks_iff
/-- info: 'LeanPython.VM.Kernel.throws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms throws_iff
/-- info: 'LeanPython.VM.Kernel.quits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quits_iff
/-- info: 'LeanPython.VM.Kernel.Model.gated_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.gated_whole
end MixedTest
