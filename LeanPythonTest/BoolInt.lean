/- `compareOp_whole` (`KernelInt.lean`): a bool against an integer. The interpreter beside `richcmp`, which answered before, and beside the theorem; instances of a class that inherits from `int` go the other way; an altered law that an example
refutes; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelText
set_option autoImplicit false

namespace BoolIntTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter
open LeanPython.AST (CmpOp)

private def program := "class Odd(int):
    def __gt__(self, other): return 'mine'
    def __lt__(self, other): return 'theirs'
def f(a, b): return a > b
def g(a, b): return [a < b, a <= b, a > b, a >= b, a == b, a != b]
def h(a, b):
    r = []
    if a < b: r.append('<')
    if a <= b: r.append('<=')
    if a > b: r.append('>')
    if a >= b: r.append('>=')
    if a == b: r.append('==')
    if a != b: r.append('!=')
    return r
answer = [f(True, 1), f(True, 0), g(True, 1), g(False, True), g(2, True), h(True, -1), h(False, 0), f(True, Odd(0)), f(Odd(0), True), f(2 ** 70, True), g(True, 1.0), 1 < True < 2]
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

/-- info: "[False, True, [False, True, False, True, True, False], [True, True, False, False, False, True], [False, False, True, True, False, True], ['>', '>=', '!='], ['<=', '>=', '=='], True, 'mine', True, [False, True, False, True, True, False], False]" -/
#guard_msgs in #eval withPython fun m => do reprV (← getattr (.module m) "answer")

-- Every pair, for the six comparisons: `compareOp`, `richcmp`, the call of the program and `intTest` say the same. Altered: `True` is any number but 0, as in a condition.
/-- info: "wrong 0 of 1014, altered refuted 72" -/
#guard_msgs in #eval withPython fun m => do
  let g ← getattr (.module m) "g"
  let all : Array Value := #[.bool true, .bool false] ++ (#[0, 1, -1, 2, 2 ^ 63 - 1, 2 ^ 63, -2 ^ 63, -2 ^ 63 - 1, 2 ^ 64, 2 ^ 70, -2 ^ 70] : Array Int).map .int
  let ops : Array CmpOp := #[.lt, .ltE, .gt, .gtE, .eq, .notEq]
  let mut (wrong, count, altered) := (0, 0, 0)
  for a in all do for b in all do
    let .list r ← call g #[a, b] | return "no list"
    let row ← rdList r
    for op in ops, c in row do
      count := count + 1
      let want := intTest op (intOf a) (intOf b)
      let same (v : Value) : Bool := v matches .bool _ && (match v with | .bool t => t == want | _ => false)
      if !same (← compareOp op a b) || !same (← richcmp op a b) || !same c then wrong := wrong + 1
      if let (.bool true, .int y) := (a, b) then if intTest op (if y != 0 then y else 1) y != want then altered := altered + 1
      if let (.int x, .bool true) := (a, b) then if intTest op x (if x != 0 then x else 1) != want then altered := altered + 1
  return s!"wrong {wrong} of {count}, altered refuted {altered}"

/-- info: 'LeanPython.VM.Kernel.compareOp_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareOp_whole
/-- info: 'LeanPython.VM.Kernel.does_cmp_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_cmp_bool
end BoolIntTest
