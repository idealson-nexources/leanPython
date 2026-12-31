import Lean
import LeanPython.VM.Lib
import LeanPython.VM.KernelGround
/-
What Lean's kernel knows of the interpreter must be true of the program that runs.

A definition whose code is replaced (`@[extern]`, `@[implemented_by]`) can break that: the kernel computes with the definition, the program runs
the other code. When the two disagree, theorems that need no axiom are false of the program. So such a function is `opaque`: the kernel knows its
type only, and what must be known of it stands in the type. The exceptions are below, each with the reason why both agree.
-/
set_option autoImplicit false
open LeanPython.VM

/-
Identity. Whether two values are one object is asked of memory, so it is an action (`BaseIO`): as a function it would say something false, for from `a = b`
the kernel proves `f a b = f a a`, and two equal floats may be two objects. What is known of the answer stands in its type, and rests on the axioms of Lean only (the last lines).
Nothing says that an object that is passed on stays the same, nor that two objects are not one: only tests do (`tests/conformance/identity_*.py`).
-/
example (a b : Value) : BaseIO { r : Bool // r = true → a = b } := sameObj a b
example (a b : Array Value) : BaseIO { r : Bool // r = true → a = b } := sameArr a b
example (a b : String) : BaseIO { r : Bool // r = true → a = b } := sameStr a b
/-- `is` of Python: yes means the same value, or the same cell seen as two values (an object and what stands for it). -/
example (a b : Value) : BaseIO { r : Bool // r = true → OneObject a b } := a.isSame b
-- So yes is never said of two numbers, or of two texts, that differ.
example (x y : Int) (h : OneObject (.int x) (.int y)) : x = y := by
  rcases h with h | ⟨_, h, _⟩
  · exact Value.int.inj h
  · cases h
example (x y : Text) (h : OneObject (.text x) (.text y)) : x = y := by
  rcases h with h | ⟨_, h, _⟩
  · exact Value.text.inj h
  · cases h
/-- info: 'LeanPython.VM.Value.isSame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Value.isSame

-- So `x is None` is known both ways, in every world.
example (v : Value) (w : World) : (v.is .none w).val = true ↔ v = .none := Kernel.is_none_iff
/-- info: 'LeanPython.VM.Kernel.is_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kernel.is_none_iff
-- `None is None`, `True is True`: yes, in every world. It is proved of the code of `is`: nothing is believed of what C answers of the addresses.
example (w : World) : (Value.none.is .none w).val = true ∧ ((Value.bool true).is (.bool true) w).val = true :=
  ⟨Kernel.is_const (v := .none) trivial w, Kernel.is_const (v := .bool true) trivial w⟩
/-- info: 'LeanPython.VM.Value.is_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Value.is_const
-- Tried too on the five constants without a field, each beside the others and beside values that look like them; one address each, which no theorem asks. Then two laws that are false: that equal
-- values are one address (`True`, `1000`), and that they are one object (`1000` made twice).
@[noinline] private def again (v : Value) : IO Value := return v
@[noinline] private def made (n : Int) : IO Value := return freshInt n
#eval show IO Unit from do
  let constants : Array Value := #[.none, .ellipsis, .notImpl, .unbound, .dummy]
  let others : Array Value := #[.bool true, .bool false, .int 0, .lit "", .lit "None", .tuple #[], .tuple #[.none], .float 0.0]
  for h : i in [0:constants.size] do
    for h' : j in [0:constants.size] do
      unless (← sameObj constants[i] (← again constants[j])).1 == (i == j) && (← constants[i].is constants[j]) == (i == j) do throw (.userError s!"constants {i} and {j}")
    for o in others do
      if (← constants[i].is o) || (← o.is constants[i]) then throw (.userError s!"constant {i} is another value")
  for i in [0:2] do for j in [0:2] do
    unless (← others[i]!.is others[j]!) == (i == j) do throw (.userError "True and False")
  let a ← made 1000
  let b ← made 1000
  if (← sameObj a b).1 || (← a.is b) || !(← a.is a) then throw (.userError "two numbers made apart are one: this test tells nothing")

/-
A read of a cell. What is known of it stands in its type as well: the world after it is the world before (`cellGet`, `VM/Value.lean`), where the reason why the line of C does that stands. So two reads that follow each other give the same,
and whatever a predicate tells is told after a read. Nothing says what the value is, nor that a cell gives what was written: these are laws (`docs/kernel.md`, kind `C`).
Counts of references are not in the world: what looks at one (`BaseIO Bool`, `BaseIO USize`) is `opaque`, and no theorem may say what it answers from what the cells hold. `LeanPythonTest/Reads.lean` tries the line of C.
-/
example {α : Type} (c : Cell α) (w : World) : (c.get w).state = w := c.get_state w
example {α : Type} (c : Cell α) (w : World) : (c.get (c.get w).state).val = (c.get w).val := by rw [c.get_state w]
/-- info: 'LeanPython.VM.Cell.get_state' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms Cell.get_state

-- A part of a text that a function written in C cuts is that part of its characters; Lean's three usual axioms, none of ours.
example (s : String) (lo hi n : USize) (i j : Nat) (a : Ref.IsOffset s i lo) (b : Ref.IsOffset s j hi) (le : i ≤ j) (h : n.toNat = j - i) :
    (textCut s lo hi n).toList = (s.toList.take j).drop i := by rw [textCut_eq a b le h, Ref.part, String.toList_ofList]
/-- info: 'LeanPython.VM.textCut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms textCut_eq
-- `s * n` made in one block of its size: what it holds stands in the type of the function, whose witness is the definition with lists.
example (s : String) (n : Nat) (h : n < USize.size) : (repText s n).toList = (List.replicate n s.toList).flatten := by rw [repText_eq s n h, Ref.rep, String.toList_ofList]
/-- info: 'LeanPython.VM.repText_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms repText_eq
-- `x in t` without a copy of the two texts: the answer is that of the search in their bytes, which is what the theorems speak of (`textIn`).
example (s p : String) : hasText s p = (findBytes s.toUTF8 p.toUTF8 0).isSome := hasText_eq s p
/-- info: 'LeanPython.VM.hasText_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasText_eq
-- `s.startswith(p, lo, hi)`, and the last place of `p`.
example {s : String} {lo hi : Nat} (p : String) (a : From s lo hi) (b : To s lo hi) (f : Ref.Fits s) (l : hi ≤ s.length) :
    textBegins s p a.1 b.1 = Ref.begins s p lo hi := begins_span p a b f l
-- What asks C for a byte first says what it would say without: the places of the marks, and so the length and the order of texts, are those of `Points.lean`.
example (s : String) : hasEsc s = s.any (· == escC) ∧ hasSurr s = s.any isReserved ∧ lenP s = (points s).size := ⟨hasEsc_eq s, hasSurr_eq s, lenP_eq s⟩
/-- info: 'LeanPython.VM.hasSurr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasSurr_eq
/-- info: 'LeanPython.VM.lenP_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lenP_eq
/-- info: 'LeanPython.VM.ltP_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ltP_eq
/-- info: 'LeanPython.VM.begins_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms begins_span
/-- info: 'LeanPython.VM.ends_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_span
/-- info: 'LeanPython.VM.strCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strCut
/-- info: 'LeanPython.VM.strFindAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strFindAt
/-- info: 'LeanPython.VM.strSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strSplit_eq
/-- info: 'LeanPython.VM.countIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms countIn

/-
A `.str` has no mark, whoever made it: the value holds the proof. So the text of a value tells which of the two forms it has.
-/
example (t : Text) : t.1.any (· == escC) = false := by
  rw [any_list, List.any_eq_false]; exact fun c m => by simpa using List.all_eq_true.mp t.2 c m
example (a b : String) (h : Plain a) (g : Plain b) : mkText (a ++ b) = .str (a ++ b) (h := h.append g) := mkText_plain _
example : mkText "été" = .lit "été" := mkText_plain _
/-- info: 'LeanPython.VM.mkText_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mkText_plain

-- What spares the array of the code points, or half of a search, is equal to what does not.
/-- info: 'LeanPython.VM.foldPC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foldPC_eq
/-- info: 'LeanPython.VM.Text.lt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Text.lt_eq

open Lean in
/-- Definitions that the kernel unfolds although other code runs in their place. -/
def replaced : Array (Name × String) := #[
  -- a value or no value, and this is the address of an object made for that: `VM/Value.lean`. `never` is true of a computation that does not end only: nobody is left to ask
  (``Res.never, "encoding"),
  (``Res.ok, "encoding"), (``Res.isErr, "encoding"), (``Res.get, "encoding"), (``Res.fail, "encoding"), (`LeanPython.VM.Res.err, "encoding"),
  -- keeps the digits that were computed: more digits of the same number, cut
  (``Dec.log10Digits, "memory")]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mine (n : Name) := (env.getModuleIdxFor? n).any fun i => (`LeanPython.VM).isPrefixOf env.header.moduleNames[i.toNat]!
  let mut n : Nat := 0
  for (c, i) in env.constants.fold (fun a c i => a.push (c, i)) (#[] : Array (Name × ConstantInfo)) do
    unless mine c do continue
    n := n + 1
    let u := privateToUserName c
    match i with
    -- `native_decide` adds an axiom each time
    | .axiomInfo _ => logError m!"axiom: {u}"
    | .defnInfo d =>
      let other := isExtern env c || (Compiler.getImplementedBy? env c).any fun m => !(`_impl).isSuffixOf m
      if other && d.safety == .safe && !replaced.any (·.1 == u) then
        logError m!"{u}: the kernel unfolds a definition that is not what runs; make it `opaque`, or explain in LeanPythonTest/Logic.lean why they agree"
    | _ => pure ()
  if n < 10000 then logError m!"only {n} declarations seen"
