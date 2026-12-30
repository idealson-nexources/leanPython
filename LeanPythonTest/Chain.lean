/- `KernelChain.lean`: the shape of the code; `a op b op c` for every pair of comparisons and integers and bools; `xs.pop() < xs.pop() < xs.pop()` for every list of up to five integers, beside `rising` and an altered law, where each operand runs
whatever the first comparison says; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelChain
set_option autoImplicit false

namespace ChainTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter
open LeanPython.AST (CmpOp)

private def signs : Array String := #["<", "<=", ">", ">=", "==", "!="]
private def ops : Array CmpOp := #[.lt, .ltE, .gt, .gtE, .eq, .notEq]
private def program := "def rising(xs): return xs.pop() < xs.pop() < xs.pop()
def under(xs):
    if xs.pop() < xs.pop() < xs.pop(): return True
    return False
def notes():
    seen = []
    class V:
        def __init__(self, n, r): self.n, self.r = n, r
        def __lt__(self, o): seen.append((self.n, o.n)); return self.r
    def v(n, r): seen.append(n); return V(n, r)
    out = [v(1, []) < v(2, 1) < v(3, 1), v(4, 'yes') < v(5, 0.0) < v(6, 1)]
    return out, seen
" ++ "".intercalate ((List.range 36).map fun k => s!"def between{k}(a, b, c): return a {signs[k / 6]!} b {signs[k % 6]!} c\n")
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

/-- info: "between rising pop" -/
#guard_msgs in #eval withPython fun m => do
  let body (n : String) : M Block := do match ← get m n with | .func r => return (← rdFunc r).code.body | _ => return .mk #[] #[] false
  let mut one := "between"
  for k in [0:36] do
    match ← body s!"between{k}" with
    | .mk #[.ret (.cmp _ (.loc 0 _ _) #[(a, .loc 1 _ _), (b, .loc 2 _ _)])] _ _ => if a != ops[k / 6]! || b != ops[k % 6]! then one := "?"
    | _ => one := "?"
  match ← body "rising" with
  | .mk #[.ret (.cmp _ (.meth _ _ (.loc 0 _ _) a #[]) #[(.lt, .meth _ _ (.loc 0 _ _) b #[]), (.lt, .meth _ _ (.loc 0 _ _) c #[])])] _ _ => return s!"{one} rising {if a.s == b.s && b.s == c.s then a.s else "?"}"
  | _ => return one

-- `between_call`
/-- info: "18432 calls, wrong 0" -/
#guard_msgs in #eval withPython fun m => do
  let some_ : Array Value := #[.int (-1), .int 0, .int 1, .int 2, .int (2 ^ 63), .int (-10 ^ 30), .bool true, .bool false]
  let mut (calls, wrong) := (0, 0)
  for k in [0:36] do
    let f ← get m s!"between{k}"
    for a in some_ do for b in some_ do for c in some_ do
      calls := calls + 1
      let want := intTest ops[k / 6]! (intOf a) (intOf b) && intTest ops[k % 6]! (intOf b) (intOf c)
      match ← call f #[a, b, c] with
      | .bool t => if t != want then wrong := wrong + 1
      | _ => wrong := wrong + 1
  return s!"{calls} calls, wrong {wrong}"

-- `rising_call` as a value, and the same chain under `if`
/-- info: "728 calls, 14 raise, wrong 0, altered 468" -/
#guard_msgs in #eval withPython fun m => do
  let mut (calls, raised, wrong, altered) := (0, 0, 0, 0)
  for name in ["rising", "under"] do
    let f ← get m name
    for n in [0:6] do for k in [0:3 ^ n] do
      calls := calls + 1
      let l : List Int := (List.range n).map fun j => ((k / 3 ^ j % 3 : Nat) : Int)
      let xs ← mkList (stackOf l)
      let .list r := xs | return "no list"
      let (want, left_) := rising l
      let got ← hand f #[xs]
      let rest ← rdList r
      let same (a b : Array Value) := a.size == b.size && (a.zip b).all fun (x, y) => keyEqFast x y == some true
      if !same rest (stackOf left_) then wrong := wrong + 1
      match want, got with
      | some t, .value (.bool u) => if t != u then wrong := wrong + 1
      | none, .raised e => raised := raised + 1; if (← formatExc.headline e) != "IndexError: pop from empty list" then wrong := wrong + 1
      | _, _ => wrong := wrong + 1
      if !same rest (stackOf (l.drop 3)) then altered := altered + 1
  return s!"{calls} calls, {raised} raise, wrong {wrong}, altered {altered}"

-- What the theorems do not say, beside CPython 3.12.16: the value is that of the last comparison that was made, whatever its type
/-- info: "([[], 0.0], [1, 2, (1, 2), 4, 5, (4, 5), 6, (5, 6)])" -/
#guard_msgs in #eval withPython fun m => do reprV (← call (← get m "notes") #[])

/-- info: 'LeanPython.VM.Kernel.goes_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_chain
/-- info: 'LeanPython.VM.Kernel.goes_chain_cond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_chain_cond
/-- info: 'LeanPython.VM.Kernel.between_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms between_call
/-- info: 'LeanPython.VM.Kernel.rising_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rising_call
end ChainTest
