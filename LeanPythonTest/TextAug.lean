/- `s += t` for two texts (`KernelText.lean`, `does_aug_text`), and the loop over a list that its body changes (`KernelLoop.lean`, `list_rule_any`, `list_rule_changed`): the shape of the code, the laws tried on the
real VM, altered laws that an example refutes, and the axioms. What happens when there is no room: `tests/conformance/memory_append.py`. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelText
import LeanPython.VM.KernelLoop
set_option autoImplicit false

namespace TextAugTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def program := "def grow(s, t):
    s += t
    return s
def beside(s, t):
    old = s
    s += t
    return [old, s]
class Loud(str):
    def __radd__(self, x):
        return 'mine'
loud = Loud('ab')
def walk(xs, seen):
    for x in xs:
        if x > 2:
            xs.append(x - 3)
        elif x == 2:
            xs.pop()
        elif x < 0:
            continue
        elif x == 1:
            break
        seen.append(x)
    else:
        seen.append(99)
    return seen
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

/-- info: "grow beside walk" -/
#guard_msgs in #eval withPython fun m => do
  let body (n : String) : M Block := do match ← getattr (.module m) n with | .func r => return (← rdFunc r).code.body | _ => return .mk #[] #[] false
  let one := if (← body "grow") matches .mk #[.aug (.loc 0) .add (.loc 1 _ _) _, .ret (.loc 0 _ _)] _ _ then "grow" else "?"
  let two := if (← body "beside") matches .mk #[.assign #[.loc 2] (.loc 0 _ _), .aug (.loc 0) .add (.loc 1 _ _) _, .ret (.list #[.loc 2 _ _, .loc 0 _ _])] _ _ then "beside" else "?"
  let three := if (← body "walk") matches .mk #[.for_ _ (.loc 2) (.loc 0 _ _) _ _, .ret (.loc 1 _ _)] _ _ then "walk" else "?"
  return s!"{one} {two} {three}"

/-- Some with a mark, some empty, two that are large enough for the evaluator to ask for room. -/
private def texts : List Value :=
  let u := spellRaw (Char.ofNat 0x10F000).toString
  ["", "a", "ab", "é", "x😀ab", u, "a" ++ u, String.ofList (List.replicate 300 'x'), String.ofList (List.replicate 200000 'y'), String.ofList (List.replicate 300000 'z') ++ "é"].map mkText

-- Both functions, for each pair. Altered: the other order; and "whoever had the text sees it grow", as a list would.
/-- info: "200 calls, wrong 0; altered: order 72, shared 90; with a mark: 2 texts" -/
#guard_msgs in #eval withPython fun m => do
  let grow ← getattr (.module m) "grow"; let beside ← getattr (.module m) "beside"
  let mut n := 0; let mut wrong := 0; let mut order := 0; let mut shared := 0
  for a in texts do for b in texts do
    let some x := a.text? | throw .none
    let some y := b.text? | throw .none
    n := n + 2
    let some got := (← call grow #[a, b]).text? | wrong := wrong + 1
    if got != x ++ y then wrong := wrong + 1
    if got != y ++ x then order := order + 1
    let .list r ← call beside #[a, b] | wrong := wrong + 1
    let #[old, new] ← rdList r | wrong := wrong + 1
    if old.text? != some x || new.text? != some (x ++ y) then wrong := wrong + 1
    if old.text? != new.text? then shared := shared + 1
  return s!"{n} calls, wrong {wrong}; altered: order {order}, shared {shared}; with a mark: {(texts.filter (·.isWide)).length} texts"

-- What the theorem does not say: an object of a subclass runs code of the program.
/-- info: "'mine'" -/
#guard_msgs in #eval withPython fun m => do
  reprV (← call (← getattr (.module m) "grow") #[.lit "a", ← getattr (.module m) "loud"])

/-- What one turn of `walk` does to the list, and whether it goes on: `none` for `break`. -/
private def turn (l : Array Int) (x : Int) : Option (Array Int) :=
  if x > 2 then some (l.push (x - 3)) else if x == 2 then some l.pop else if x == 1 then none else some l
/-- As the rule says: the item of the turn `k` is read in what the list holds then, and the loop ends at the first `k` that is not below its length. -/
private def told (l : Array Int) (k : Nat) (seen : Array Int) : Nat → Array Int × Array Int
  | 0 => (l, seen)
  | fuel + 1 => match l[k]? with
    | none => (l, seen.push 99)
    | some x => match turn l x with
      | none => (l, seen)
      | some l' => told l' (k + 1) (if x < 0 then seen else seen.push x) fuel
/-- Altered: the length is the one that the list had at the start. -/
private def frozen (l : Array Int) (k : Nat) (seen : Array Int) : Nat → Array Int × Array Int
  | 0 => (l, seen.push 99)
  | left + 1 => match l[k]? with
    | none => (l, seen.push 99)
    | some x => match turn l x with
      | none => (l, seen)
      | some l' => frozen l' (k + 1) (if x < 0 then seen else seen.push x) left
/-- Altered: the items are the ones that the list had at the start. -/
private def early (start : Array Int) (l : Array Int) (k : Nat) (seen : Array Int) : Nat → Array Int × Array Int
  | 0 => (l, seen.push 99)
  | left + 1 => match start[k]? with
    | none => (l, seen.push 99)
    | some x => match turn l x with
      | none => (l, seen)
      | some l' => early start l' (k + 1) (if x < 0 then seen else seen.push x) left

-- Every list of at most four of these six numbers: `append`, `pop`, `continue`, `break`, `else` and the empty list are among them.
/-- info: "1555 loops, wrong 0; longer 706, shorter 287; altered: frozen 472, early 672" -/
#guard_msgs in #eval withPython fun m => do
  let walk ← getattr (.module m) "walk"
  let mut all : Array (Array Int) := #[#[]]; let mut last := all
  for _ in [0:4] do
    last := last.flatMap fun l => #[-1, 0, 1, 2, 3, 7].map fun (x : Int) => l.push x
    all := all ++ last
  let mut wrong := 0; let mut longer := 0; let mut shorter := 0; let mut fixed := 0; let mut before := 0
  let ints (r : U) : M (Array Int) := return (← rdList r).filterMap fun | .int n => some n | _ => none
  for l in all do
    let .list xs ← mkList (l.map .int) | throw .none
    let .list seen ← mkList #[] | throw .none
    discard <| call walk #[.list xs, .list seen]
    let got := (← ints xs, ← ints seen)
    if got != told l 0 #[] 100 then wrong := wrong + 1
    if got.1.size > l.size then longer := longer + 1
    if got.1.size < l.size then shorter := shorter + 1
    if got != frozen l 0 #[] l.size then fixed := fixed + 1
    if got != early l l 0 #[] l.size then before := before + 1
  return s!"{all.size} loops, wrong {wrong}; longer {longer}, shorter {shorter}; altered: frozen {fixed}, early {before}"

/-- info: 'LeanPython.VM.Kernel.view_toBaseIO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms view_toBaseIO
/-- info: 'LeanPython.VM.Kernel.does_aug_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_aug_text
/-- info: 'LeanPython.VM.Kernel.list_rule_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms list_rule_any
/-- info: 'LeanPython.VM.Kernel.list_rule_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms list_rule_changed
/-- info: 'LeanPython.VM.Kernel.does_for_list_break' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_for_list_break
/-- info: 'LeanPython.VM.Kernel.does_for_list_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_for_list_return
end TextAugTest
