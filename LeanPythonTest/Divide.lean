/- `KernelDivide.lean`: `//` and `%` of two integers. The shape of the code, the laws tried on the real VM for all pairs of integers around the edges (the signs, 30 bits, 60 bits, large ones), altered laws that an
example refutes, the exception and what is left after it, then the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelDivide
set_option autoImplicit false

namespace DivideTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter
open LeanPython.AST (BinOp)

private def program := "def quotient(x, y):
    return x // y
def rest(x, y):
    return x % y
def stored(x, y):
    q = x // y
    r = x % y
    return [q, r]
def own(x, y):
    a = x
    x //= y
    a %= y
    return [x, a]
def left(x, y, seen):
    seen.append(x)
    try:
        x //= y
    except ZeroDivisionError as e:
        seen.append(x)
        return [type(e) is ZeroDivisionError, e.args, x]
    return x
class Odd(int):
    def __rfloordiv__(self, x):
        return 'mine'
odd = Odd(2)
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

/-- info: "quotient rest stored own" -/
#guard_msgs in #eval withPython fun m => do
  let body (n : String) : M Block := do match ← getattr (.module m) n with | .func r => return (← rdFunc r).code.body | _ => return .mk #[] #[] false
  let one := if (← body "quotient") matches .mk #[.ret (.bin _ .floorDiv (.loc 0 _ _) (.loc 1 _ _))] _ _ then "quotient" else "?"
  let two := if (← body "rest") matches .mk #[.ret (.bin _ .mod (.loc 0 _ _) (.loc 1 _ _))] _ _ then "rest" else "?"
  let three := if (← body "stored") matches .mk #[.assign #[.loc 2] (.bin _ .floorDiv (.loc 0 _ _) (.loc 1 _ _)), .assign #[.loc 3] (.bin _ .mod (.loc 0 _ _) (.loc 1 _ _)), .ret _] _ _ then "stored" else "?"
  let four := if (← body "own") matches .mk #[.assign #[.loc 2] (.loc 0 _ _), .aug (.loc 0) .floorDiv (.loc 1 _ _) _, .aug (.loc 2) .mod (.loc 1 _ _) _, .ret _] _ _ then "own" else "?"
  return s!"{one} {two} {three} {four}"

/-- Around 0, 2^30 and 2^60 (the digits of CPython), 2^63 and 2^200, on both sides. -/
private def edges : Array Int :=
  let up : Array Int := #[0, 1, 2, 3, 7, 10, 2 ^ 30 - 1, 2 ^ 30, 2 ^ 30 + 1, 2 ^ 60 - 1, 2 ^ 60, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 200, 2 ^ 200 + 12345]
  up ++ (up.filter (· != 0)).map (- ·)
private def pair (v : Value) : M (Int × Int) := do
  let .list r := v | raise "TypeError" "no list"
  match ← rdList r with | #[.int a, .int b] => return (a, b) | _ => raise "TypeError" "not two integers"

-- Each pair in the three forms. `spec`: the two results have what `divide_spec` says. Altered: rounded towards 0, as C does; the rest never negative, as `Int.emod`.
/-- info: "812 pairs, wrong 0, spec 812; altered: towards zero 302, never negative 302; x itself 148" -/
#guard_msgs in #eval withPython fun m => do
  let get (n : String) := getattr (.module m) n
  let (quotient, rest, stored, own) := (← get "quotient", ← get "rest", ← get "stored", ← get "own")
  let mut (n, wrong, spec, toZero, never, itself) := (0, 0, 0, 0, 0, 0)
  for x in edges do for y in edges do
    if y == 0 then continue
    n := n + 1
    let .int q ← call quotient #[.int x, .int y] | wrong := wrong + 1
    let .int r ← call rest #[.int x, .int y] | wrong := wrong + 1
    let want := (divArith .floorDiv x y, divArith .mod x y)
    if (q, r) != want || (← pair (← call stored #[.int x, .int y])) != want || (← pair (← call own #[.int x, .int y])) != want then wrong := wrong + 1
    if y * q + r == x && (if y > 0 then 0 ≤ r && r < y else y < r && r ≤ 0) then spec := spec + 1
    if (q, r) != (x.tdiv y, x.tmod y) then toZero := toZero + 1
    if r != x % y then never := never + 1
    if modGives x y then itself := itself + 1
  return s!"{n} pairs, wrong {wrong}, spec {spec}; altered: towards zero {toZero}, never negative {never}; x itself {itself}"

-- By 0, for each number: the class and the text, and nothing else happened. Altered: one text for both.
/-- info: "ZeroDivisionError: integer division or modulo by zero; ZeroDivisionError: integer modulo by zero; 58 errors, wrong 0; altered: one text 29; [True, ('integer division or modulo by zero',), 5] [5, 5]" -/
#guard_msgs in #eval withPython fun m => do
  let get (n : String) := getattr (.module m) n
  let error (f : String) (x : Int) : M String := do try discard <| call (← get f) #[.int x, .int 0]; return "no error" catch e => formatExc.headline e
  let (one, two) := (← error "quotient" 1, ← error "rest" 1)
  let mut (n, wrong, same) := (0, 0, 0)
  for x in edges do
    for (f, op) in [("quotient", BinOp.floorDiv), ("rest", .mod)] do
      n := n + 1
      let got ← error f x
      if got != "ZeroDivisionError: " ++ divText op then wrong := wrong + 1
      if got != "ZeroDivisionError: " ++ divText .floorDiv then same := same + 1
  let seen ← mkList #[]
  let r ← call (← get "left") #[.int 5, .int 0, seen]
  return s!"{one}; {two}; {n} errors, wrong {wrong}; altered: one text {same}; {← reprV r} {← reprV seen}"

-- What the theorems do not say: an object of a subclass runs code of the program; a bool goes another way.
/-- info: "'mine' 5" -/
#guard_msgs in #eval withPython fun m => do
  let quotient ← getattr (.module m) "quotient"
  return s!"{← reprV (← call quotient #[.int 5, ← getattr (.module m) "odd"])} {← reprV (← call quotient #[.int 5, .bool true])}"

/-- info: 'LeanPython.VM.Kernel.divide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divide_spec
/-- info: 'LeanPython.VM.Kernel.divide_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divide_only
/-- info: 'LeanPython.VM.Kernel.binop_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms binop_div
/-- info: 'LeanPython.VM.Kernel.binop_div_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms binop_div_zero
/-- info: 'LeanPython.VM.Kernel.does_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_div
/-- info: 'LeanPython.VM.Kernel.does_assign_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_assign_div
/-- info: 'LeanPython.VM.Kernel.out_assign_div_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms out_assign_div_zero
/-- info: 'LeanPython.VM.Kernel.does_aug_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_aug_div
/-- info: 'LeanPython.VM.Kernel.out_aug_div_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms out_aug_div_zero
/-- info: 'LeanPython.VM.Kernel.told_div_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_div_zero
end DivideTest
