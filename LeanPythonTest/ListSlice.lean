/- `KernelSlice.lean`: the shape of the code; what is registered for `list.copy`; `xs[a:b]` for every pair of ends around a list, beside `part`, `Array.extract` told in another way and two altered laws; the copies, whose cell is another and whose
items are the same objects; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelSlice
set_option autoImplicit false

namespace ListSliceTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def program := "def part(xs, i, j): return xs[i:j]
def dup(xs): return xs[:]
def twin(xs): return xs.copy()
def keep(xs):
    saved = xs[:]
    xs.append(9)
    saved[0].append(1)
    return xs, saved, xs is saved, xs[0] is saved[0]
def ends(xs): return [xs[1:], xs[:-1], xs[-2:], xs[5:2], xs[2:2], xs[-9:9], xs[10**30:], xs[:-10**30]]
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

/-- info: "part dup twin copy" -/
#guard_msgs in #eval withPython fun m => do
  let body (n : String) : M Block := do match ← get m n with | .func r => return (← rdFunc r).code.body | _ => return .mk #[] #[] false
  let one := if (← body "part") matches .mk #[.ret (.sub _ (.loc 0 _ _) (.slice (.loc 1 _ _) (.loc 2 _ _) (.const .none)))] _ _ then "part" else "?"
  let two := if (← body "dup") matches .mk #[.ret (.sub _ (.loc 0 _ _) (.slice (.const .none) (.const .none) (.const .none)))] _ _ then "dup" else "?"
  let three := match ← body "twin" with | .mk #[.ret (.meth _ _ (.loc 0 _ _) n #[])] _ _ => if n.h != appendH then "twin " ++ n.s else "append" | _ => "?"
  return s!"{one} {two} {three}"

-- `Facts.ListMethod` but for `fn`, which is a function (`registers` says what is put there), and `Signed copySig 0 0`
/-- info: "[] 0 0 0 tag 1 owner true" -/
#guard_msgs in #eval withPython fun _ => do
  let .cls c := listT | return "no class"
  let .bi _ k r := (← mroStr c (Nm.plain "copy").h "copy") | return "no method"
  let g := parseSig copySig
  return s!"[{copySig}] {g.least} {g.npos} {g.names.size} tag {k} owner {isCls listT (← rdFn r).owner}"

-- `part_call`: every length to 6 and every pair of ends among 19, `None` and beyond 64 bits included. The items are lists, compared by `is`. Altered: ends that are not brought back inside, as an `extract` of natural numbers would read them; the
-- end `j` included
/-- info: "2527 calls, wrong 0, altered: not brought back 285, end included 420" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "part"
  let at_ : Array Value := #[.none, .int (10 ^ 30), .int (-10 ^ 30), .int (2 ^ 63)] ++ (Array.range 15).map fun (k : Nat) => .int ((k : Int) - 7)
  let mut (calls, wrong, raw, oneMoreEnd) := (0, 0, 0, 0)
  for n in [0:7] do
    let xs ← mkList (← (Array.range n).mapM fun _ => mkList #[])
    let .list r := xs | return "no list"
    let l ← rdList r
    for x in at_ do for y in at_ do
      calls := calls + 1
      let .list q ← call f #[xs, x, y] | wrong := wrong + 1
      let got ← rdList q
      let same (want : Array Value) : BaseIO Bool := do
        if got.size != want.size then return false
        for (a, b) in got.zip want do if !(← a.is b) then return false
        return true
      if q.addr == r.addr || !(← same (part l x y)) then wrong := wrong + 1
      let back (v : Value) (o : Int) : Int := match v with | .int i => (if i < 0 then i + n else i) | _ => o
      let (i, j) := (back x 0, back y n)
      -- the same, item by item
      let slow := (Array.range n).filterMap fun (k : Nat) => if i ≤ k && (k : Int) < j then l[k]? else none
      if !(← same slow) then wrong := wrong + 1
      let nat (v : Value) (o : Nat) : Nat := match v with | .int i => i.toNat | _ => o
      if !(← same (l.extract (nat x 0) (nat y n))) then raw := raw + 1
      if !(← same ((Array.range n).filterMap fun (k : Nat) => if i ≤ k && (k : Int) ≤ j then l[k]? else none)) then oneMoreEnd := oneMoreEnd + 1
  return s!"{calls} calls, wrong {wrong}, altered: not brought back {raw}, end included {oneMoreEnd}"

-- `dup_call`, `twin_call`: another cell, the same objects; a write in one is not in the other, one in a shared item is in both
/-- info: "[([[1], 9], [[1]], False, True), [[2, 3], [1, 2], [2, 3], [], [], [1, 2, 3], [], []]] copies 80, wrong 0" -/
#guard_msgs in #eval withPython fun m => do
  let shown ← mkList #[← call (← get m "keep") #[← mkList #[← mkList #[]]], ← call (← get m "ends") #[← mkList #[.int 1, .int 2, .int 3]]]
  let mut (copies, wrong) := (0, 0)
  for name in ["dup", "twin"] do
    let f ← get m name
    for n in [0:40] do
      copies := copies + 1
      let xs ← mkList (← (Array.range n).mapM fun _ => mkList #[])
      let .list r := xs | return "no list"
      let old ← rdList r
      let .list q ← call f #[xs] | wrong := wrong + 1
      let new ← rdList q
      if q.addr == r.addr || new.size != n then wrong := wrong + 1
      for (a, b) in old.zip new do if !(← a.is b) then wrong := wrong + 1
      listPush q .none
      if (← rdList r).size != n then wrong := wrong + 1
  return s!"{← reprV shown} copies {copies}, wrong {wrong}"

/-- info: 'LeanPython.VM.Kernel.part_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms part_call
/-- info: 'LeanPython.VM.Kernel.dup_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dup_call
/-- info: 'LeanPython.VM.Kernel.twin_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms twin_call
end ListSliceTest
