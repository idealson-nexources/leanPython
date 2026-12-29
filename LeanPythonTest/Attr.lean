/- The theorems of `KernelAttr.lean`: the shape of the programs that they speak of, what they ask of the interpreter tried on instances that it makes, the calls themselves, then their axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelModel
set_option autoImplicit false

namespace AttrTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter

private def program := "class Gate:
    def __init__(self, cell, fail): self.cell, self.fail, self.calls, self.seen = cell, fail, 0, None
    @property
    def value(self):
        self.calls += 1
        self.seen = len(self.cell)
        self.cell.append(7)
        if self.fail:
            raise ValueError('after callback')
        return self.cell
    def take(self, x):
        self.cell.append(x)
        return self
def read(gate): return gate.value
def call(gate, x): return gate.take(x)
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
private def bodyOf : Value → M Block
  | .func r => return (← rdFunc r).code.body
  | _ => return .mk #[] #[] false
private def getter (gate : Value) : M Value := do
  let .obj (.cls c) _ _ := gate | return .none
  let n : Nm := "value"
  let .obj _ _ (.prop pr) ← mroStr c n.h n.s | return .none
  return (← (pr.ref PropData).get).get

-- the code of the getter is the one of `value_ends`, with the names in their places; the reader is the one of `ends_attr`, the caller the one of `ends_method`
/-- info: "value_ends: calls seen len cell append cell fail cell; return x.value; return x.take(y)" -/
#guard_msgs in #eval withPython fun m => do
  let gate ← call (← get m "Gate") #[← mkList #[], .bool false]
  let one := match ← bodyOf (← getter gate) with
    | .mk #[.aug (.attr _ (.loc 0 _ _) calls) .add (.const (.int 1)) _, .assign #[.attr _ (.loc 0 _ _) seen] (.call _ (.glob len _) #[.attr _ (.loc 0 _ _) cell]),
        .expr (.meth _ _ (.attr _ (.loc 0 _ _) cell') app #[.const (.int 7)]), .ite (.attr _ (.loc 0 _ _) fail) (.mk #[.raise (some _) none] _ _) (.mk #[] _ _),
        .ret (.attr _ (.loc 0 _ _) cell'')] _ _ =>
      s!"value_ends: {" ".intercalate ([calls, seen, len, cell, app, cell', fail, cell''].map fun n : Nm => n.s)}"
    | _ => "other"
  let two := match ← bodyOf (← get m "read") with | .mk #[.ret (.attr _ (.loc 0 _ _) n)] _ _ => s!"return x.{n.s}" | _ => "other"
  let three := match ← bodyOf (← get m "call") with | .mk #[.ret (.meth _ _ (.loc 0 _ _) n #[.loc 1 _ _])] _ _ => s!"return x.{n.s}(y)" | _ => "other"
  return s!"{one}; {two}; {three}"

private def alike (l m : Pairs) : M Bool := do
  if l.length != m.length then return false
  (l.zip m).allM fun (a, b) => do return same a.1 b.1 && (← a.2.is b.2)
/-- What `Fields` asks, of the names that are there. -/
private def lawsOk (gate : Value) (names : List Nm) : M Bool := do
  let .obj (.cls c) d _ := gate | return false
  let e ← rdDict d
  let k ← clsKind c
  let mut ok := (k &&& 1 == 1) == false && (k &&& 2 == 0) == false && (k &&& 4 != 0) == false && e.fwd.isNone
  for n in names do
    let some v := look (pairs e) (key n) | return false
    let own ← ownStr gate n.h n.s
    ok := ok && (← mroStr c n.h n.s) matches .unbound && ((← own.is v) || own matches .unbound) && (← (← dictStr d n.h n.s).is v) && !(← e.nextIs n.h n.s) && (← (← fetch gate n).is v)
  return ok

-- 60 instances, some alone, some with others whose dicts have the same keys, some while their dict is held by someone else, so that it is not written in place
/-- info: "wrong 0 of 2400, not in place seen true" -/
#guard_msgs in #eval withPython fun m => do
  let names : List Nm := ["cell", "fail", "calls", "seen"]
  let class_ ← get m "Gate"
  let mut wrong := 0
  let mut (seen, count) := (false, 0)
  for i in [0:60] do
    let gate ← call class_ #[← mkList #[.int i], .bool false]
    let .obj _ d _ := gate | return "no instance"
    if i % 3 == 0 then setattr gate "more" (.int i)
    for step in [0:40] do
      let n := names[step % 4]!
      let before ← rdDict d
      let kept := if step % 5 == 0 then #[before] else #[]
      let l := pairs before
      let v : Value := if step % 3 == 0 then mkText s!"v{step}" else .int (step + i)
      store gate n v
      if !(← alike (pairs (← rdDict d)) (put l (key n) v)) || !(← lawsOk gate names) then wrong := wrong + 1
      if h : 0 < kept.size then
        if (← alike (pairs kept[0]) l) then seen := true else wrong := wrong + 1
      count := count + 1
  return s!"wrong {wrong} of {count}, not in place seen {seen}"

-- both ends of the property from Lean, `value_read`: the attributes are `counted`, the list has a 7 more, the list or the exception itself; a method, `ends_method`, gets the object itself
/-- info: "value: itself true, counted true, [1, 7]; raised ValueError('after callback'), counted true, [1, 7]; take: itself true, [1, 7, 5]" -/
#guard_msgs in #eval withPython fun m => do
  let run (fail : Bool) : M (Value × Value × Bool × Answer) := do
    let l ← mkList #[.int 1]
    let gate ← call (← get m "Gate") #[l, .bool fail]
    let .obj _ d _ := gate | return (l, gate, false, .value .none)
    let before := pairs (← rdDict d)
    let r ← handRead gate "value"
    return (l, gate, ← alike (pairs (← rdDict d)) (counted before "calls" "seen" 0 #[.int 1]), r)
  let (l, gate, told, r) ← run false
  let same ← match r with | .value v => v.is l | _ => pure false
  let one := s!"value: itself {same}, counted {told}, {← reprV l}"
  let (l', _, told, r) ← run true
  let two := s!"raised {← match r with | .raised e => reprV e | _ => pure "nothing"}, counted {told}, {← reprV l'}"
  let r ← hand (← get m "call") #[gate, .int 5]
  let same ← match r with | .value v => v.is gate | _ => pure false
  return s!"{one}; {two}; take: itself {same}, {← reprV l}"

/-- info: 'LeanPython.VM.Kernel.does_putAttr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_putAttr
/-- info: 'LeanPython.VM.Kernel.does_fetch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_fetch
/-- info: 'LeanPython.VM.Kernel.does_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_attr
/-- info: 'LeanPython.VM.Kernel.does_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_store
/-- info: 'LeanPython.VM.Kernel.does_assign_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_assign_attr
/-- info: 'LeanPython.VM.Kernel.does_aug_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_aug_attr
/-- info: 'LeanPython.VM.Kernel.ends_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_attr
/-- info: 'LeanPython.VM.Kernel.ends_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_method
/-- info: 'LeanPython.VM.Kernel.goes_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_attr
/-- info: 'LeanPython.VM.Kernel.goes_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_method
/-- info: 'LeanPython.VM.Kernel.value_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_ends
/-- info: 'LeanPython.VM.Kernel.value_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_call
/-- info: 'LeanPython.VM.Kernel.value_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_read
/-- info: 'LeanPython.VM.Kernel.fields_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fields_iff
/-- info: 'LeanPython.VM.Kernel.Model.attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.attrs
end AttrTest
