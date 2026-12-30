/- `KernelText.lean`: `==` and `!=` of two texts. The theorem tried on the real `compareOp`, for the four pairs of forms and for texts that are equal and not the same object; two altered laws, of which an example shows that they are false; what the theorem does not say (a subclass) stays Python's. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelText
set_option autoImplicit false

namespace TextEqualTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter
open LeanPython.AST (CmpOp)

private def program := "class Odd(str):
    def __eq__(self, other):
        return 'odd'
    def __ne__(self, other):
        return 'not odd'
    __hash__ = str.__hash__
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
end TextEqualTest
