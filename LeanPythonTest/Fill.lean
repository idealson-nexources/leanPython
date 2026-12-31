/- `KernelFill.lean`: the shapes of the code; `n = a + b; n += b` for the three operations, around the places where Lean's integers and CPython's digits change their form; a loop that writes in a list up to its bound or past the end of the
list, where each place is compared with what the theorem says; the axioms. The same values from CPython: `tests/conformance/loop_past_end.py`. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelFill
set_option autoImplicit false

namespace FillTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter
open LeanPython.AST (BinOp)

/-- info: 'LeanPython.VM.Kernel.fill_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fill_call
/-- info: 'LeanPython.VM.Kernel.added_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms added_call

private def signs : Array (String × BinOp) := #[("+", .add), ("-", .sub), ("*", .mult)]
private def program := "".intercalate ((List.range 6).map fun k => s!"def added{k}(a, b):\n    n = a {signs[k / 2]!.1} b\n    n {signs[k % 2]!.1}= b\n    return n\n") ++ "def fill(xs, i, n):
    while i < n:
        xs[i] = i
        i += 1
    return xs
"
/-- info: "6 shapes, 4704 calls, wrong 0; of two texts: 'abb'; fill: true, 700 calls, 336 raise, wrong 0" -/
#guard_msgs in #eval show BaseIO String from do
  hosted.set true
  hereIsMain
  config.set { argv := #[""] }
  let r ← (do
    start (← libPath)
    runSource program "t.py" none
    let some (.module m) := (← rdDict sysModules).getStr? "__main__" | return "no __main__"
    let mut (shapes, calls, wrong) := (0, 0, 0)
    -- around the places where Lean's integers, and CPython's digits, change their form
    let near := #[0, 30, 31, 62, 63, 64, 100].flatMap fun e => #[(2 : Int) ^ e - 1, 2 ^ e, -(2 ^ e), -(2 ^ e) - 1]
    let near := (near.push 0 |>.push (-1)).toList.eraseDups.toArray
    for k in [0:6] do
      let (op1, op2) := (signs[k / 2]!.2, signs[k % 2]!.2)
      let f ← getattr (.module m) s!"added{k}"
      let .func r := f | return "?"
      match (← rdFunc r).code.body with
      | .mk #[.assign #[.loc 2] (.bin _ x (.loc 0 _ _) (.loc 1 _ _)), .aug (.loc 2) y (.loc 1 _ _) _, .ret (.loc 2 _ _)] _ _ => if x == op1 && y == op2 then shapes := shapes + 1
      | _ => pure ()
      for a in near do for b in near do
        calls := calls + 1
        let .int n ← callFunc r #[.int a, .int b] #[] | wrong := wrong + 1
        if n != intArith op2 (intArith op1 a b) b then wrong := wrong + 1
    -- not integers: another way, of which the theorem says nothing
    let t ← callAny (← getattr (.module m) "added0") #[.lit "a", .lit "b"] #[]
    let sums := s!"{shapes} shapes, {calls} calls, wrong {wrong}; of two texts: {← reprV t}"
    -- the loop: what `fill_call` says of the end and of each place, beside what the call does
    let .func r ← getattr (.module m) "fill" | return "?"
    let shape := match (← rdFunc r).code.body with
      | .mk #[.loop (.cmp _ (.loc 1 _ _) #[(.lt, .loc 2 _ _)]) (.mk #[.assign #[.sub _ (.loc 0 _ _) (.loc 1 _ _)] (.loc 1 _ _), .aug (.loc 1) .add (.const (.int 1)) _] _ _) (.mk #[] _ _), .ret (.loc 0 _ _)] _ _ => true
      | _ => false
    let mut (made, raised, bad) := (0, 0, 0)
    for size in [0:7] do for i in [0:size + 1] do for n in [0:25] do
      let n : Int := n - 8
      let xs := (← mkCell (Array.replicate size (Value.lit "old"))).ref
      made := made + 1
      let r ← (callFunc r #[.list xs, .int i, .int n] #[] : M Value).toBaseIO
      let last : Int := if n ≤ size then n else size
      match r with
      | .ok (.list ys) => if n > size || ys.addr != xs.addr then bad := bad + 1
      | .ok _ => bad := bad + 1
      | .error e =>
        raised := raised + 1
        if n ≤ size || (← (formatExc.headline e).toBaseIO).toOption != some s!"IndexError: {farText size}" then bad := bad + 1
      let now ← rdList xs
      if now.size != size then bad := bad + 1
      for k in [0:size] do
        unless (match now[k]! with | .int v => i ≤ k && (k : Int) < last && v == k | .str o => o == "old" && !(i ≤ k && (k : Int) < last) | _ => false) do bad := bad + 1
    return s!"{sums}; fill: {shape}, {made} calls, {raised} raise, wrong {bad}" : M String).toBaseIO
  let r ← match r with
    | .ok s => pure s
    | .error e => match ← (formatExc.headline e).toBaseIO with | .ok m => pure m | .error _ => pure "exception"
  discard <| finish.toBaseIO
  return r
end FillTest
