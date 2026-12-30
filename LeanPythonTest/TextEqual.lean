/- `KernelText.lean`: `==`, `!=`, `in`, `not in` and `+` of two texts. The theorems tried on the real `compareOp` and `binop`, for the four pairs of forms and for texts that are equal and not the same object; two altered laws, of which an example shows that they are false; what the theorem does not say (a subclass) stays Python's. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelText
set_option autoImplicit false

namespace TextEqualTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter
open LeanPython.AST (BinOp CmpOp)

private def program := "class Odd(str):
    def __eq__(self, other):
        return 'odd'
    def __ne__(self, other):
        return 'not odd'
    __hash__ = str.__hash__
    def __contains__(self, x):
        return 'yes'
    def __radd__(self, x):
        return 'mine'
o = Odd('ab')
def pick(s, t):
    if s == t:
        return 1
    return s != t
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

/-- Texts with a form each, made again by `f` so that no two are one object. -/
private def texts : List Value :=
  let plain := ["", "a", "ab", "b", "é", "😀", String.ofList (List.replicate 300 'x')]
  plain.flatMap fun s => [mkText (s ++ ""), .wide (s ++ "")]

/-- info: "392 answers, wrong 0; altered: forms 14, order 84" -/
#guard_msgs in #eval withPython fun _ => do
  let mut n := 0; let mut wrong := 0; let mut forms := 0; let mut order := 0
  for a in texts do for b in texts do
    let some x := a.text? | throw .none
    let some y := b.text? | throw .none
    for op in [CmpOp.eq, .notEq] do
      n := n + 1
      let .bool got ← compareOp op a b | wrong := wrong + 1
      if got != textTest op x y then wrong := wrong + 1
      -- altered: two texts of different forms are different
      if op matches .eq then
        let other := match a, b with | .text _, .wide _ | .wide _, .text _ => false | _, _ => x == y
        if got != other then forms := forms + 1
    -- altered: the theorem without its condition on the operator, here for `<`
    let .bool got ← compareOp .lt a b | wrong := wrong + 1
    if got != textTest .lt x y then order := order + 1
  return s!"{n} answers, wrong {wrong}; altered: forms {forms}, order {order}"

/-- info: "'odd' 'not odd' 'odd' True False; pick 1 True; 'odd'" -/
#guard_msgs in #eval withPython fun m => do
  let o ← getattr (.module m) "o"
  let say (op : CmpOp) (a b : Value) : M String := do reprV (← compareOp op a b)
  let pick ← getattr (.module m) "pick"
  let call (a b : Value) : M String := do reprV (← LeanPython.VM.call pick #[a, b])
  return s!"{← say .eq o (.lit "ab")} {← say .notEq o (.lit "ab")} {← say .eq (.lit "ab") o} {← say .notEq (.lit "ab") (.int 1)} {← say .eq (.lit "ab") .none}; pick {← call (.lit "ab") (mkText ("a" ++ "b"))} {← call (.lit "ab") (.lit "b")}; {← say .eq o o}"

/-- The same texts as a program can have them, some with a mark, and pieces of them. -/
private def real : List Value :=
  let u := spellRaw (Char.ofNat 0x10F000).toString
  ["", "a", "b", "ab", "aab", "é", "aéb", "😀", "x😀ab", u, "a" ++ u, u ++ "b", "a" ++ u ++ "ab", u ++ u, String.ofList (List.replicate 300 'x') ++ "ab"].map mkText
/-- Is the one list a part of the other? -/
private def part (p : List Nat) : List Nat → Bool | [] => p.isEmpty | c :: l => p.isPrefixOf (c :: l) || part p l

-- `in` against the lists of the code points; then two altered laws: `x in t` where `t` begins with `x`, or where both have the same form.
/-- info: "450 answers, wrong 0; altered: begins 17, forms 10; with a mark: 5 texts" -/
#guard_msgs in #eval withPython fun _ => do
  let mut n := 0; let mut wrong := 0; let mut begins := 0; let mut forms := 0
  for t in real do for x in real do
    let some s := t.text? | throw .none
    let some p := x.text? | throw .none
    let is := part (points p).toList (points s).toList
    for op in [CmpOp.in_, .notIn] do
      n := n + 1
      let .bool got ← compareOp op x t | wrong := wrong + 1
      if got != inTest op x t || got != (is == (op matches .in_)) then wrong := wrong + 1
      if op matches .in_ then
        if got != (points p).toList.isPrefixOf (points s).toList then begins := begins + 1
        if got != (is && x.isWide == t.isWide) then forms := forms + 1
  return s!"{n} answers, wrong {wrong}; altered: begins {begins}, forms {forms}; with a mark: {(real.filter (·.isWide)).length} texts"

-- `+`: then an altered law, the other order. A place that no machine has is refused, by `MemoryError`: so a law that says that `textRoom` never raises is false.
/-- info: "225 sums, wrong 0; altered: order 180; large: 6000000 True; MemoryError" -/
#guard_msgs in #eval withPython fun _ => do
  let mut n := 0; let mut wrong := 0; let mut order := 0
  for a in real do for b in real do
    let some x := a.text? | throw .none
    let some y := b.text? | throw .none
    n := n + 1
    let some got := (← binop .add a b).text? | wrong := wrong + 1
    if got != x ++ y then wrong := wrong + 1
    if got != y ++ x then order := order + 1
  let l := mkText (String.ofList (List.replicate 3000000 'x'))
  let some sum := (← binop .add l l).text? | throw .none
  let refused ← try textRoom "a" 0x4000000000; pure "no error" catch e => typeName e
  return s!"{n} sums, wrong {wrong}; altered: order {order}; large: {sum.length} {if sum.all (· == 'x') then "True" else "False"}; {refused}"

-- What the theorems do not say: an object of a subclass runs code of the program, on either side.
/-- info: "True 'mine' True" -/
#guard_msgs in #eval withPython fun m => do
  let o ← getattr (.module m) "o"
  return s!"{← reprV (← compareOp .in_ (.lit "zz") o)} {← reprV (← binop .add (.lit "a") o)} {← reprV (← compareOp .in_ o (.lit "xaby"))}"

/-- info: 'LeanPython.VM.Kernel.compareOp_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareOp_text
/-- info: 'LeanPython.VM.Kernel.value_cmp_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_cmp_text
/-- info: 'LeanPython.VM.Kernel.cond_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cond_text
/-- info: 'LeanPython.VM.Kernel.does_cmp_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_cmp_text
/-- info: 'LeanPython.VM.Kernel.does_value_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_value_text
/-- info: 'LeanPython.VM.Kernel.contains_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contains_text
/-- info: 'LeanPython.VM.Kernel.does_in_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_in_text
/-- info: 'LeanPython.VM.Kernel.does_value_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_value_in
/-- info: 'LeanPython.VM.Kernel.does_sizeOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_sizeOk
/-- info: 'LeanPython.VM.Kernel.does_textRoom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_textRoom
/-- info: 'LeanPython.VM.Kernel.does_add_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_add_text
/-- info: 'LeanPython.VM.Kernel.does_value_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_value_add
end TextEqualTest
