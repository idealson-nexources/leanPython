import Lean
import LeanPython.VM.Lib
/-
What Lean's kernel knows of the interpreter must be true of the program that runs.

A definition whose code is replaced (`@[extern]`, `@[implemented_by]`) can break that: the kernel computes with the definition, the program runs
the other code. When the two disagree, theorems that need no axiom are false of the program. So such a function is `opaque`: the kernel knows its
type only, and what must be known of it stands in the type. The exceptions are below, each with the reason why both agree.
-/
set_option autoImplicit false
open LeanPython.VM

-- The same address means the same value, which needs no axiom.
example (a b : Array Value) (h : sameArr a b = true) : a = b := eq_of_sameArr h
example (a b : Value) (h : sameObj a b = true) : a = b := eq_of_sameObj h
example (a b : String) (h : sameStr a b = true) : a = b := eq_of_sameStr h
/-- info: 'LeanPython.VM.eq_of_sameArr' does not depend on any axioms -/
#guard_msgs in #print axioms eq_of_sameArr
/-- info: 'LeanPython.VM.eq_of_sameObj' does not depend on any axioms -/
#guard_msgs in #print axioms eq_of_sameObj
/-- info: 'LeanPython.VM.eq_of_sameStr' does not depend on any axioms -/
#guard_msgs in #print axioms eq_of_sameStr
-- Two tuples of the same length are not the same tuple (this was a theorem, false of the program).
example : sameArr #[.none] #[.ellipsis] = false := by
  cases h : sameArr #[.none] #[.ellipsis] with
  | false => rfl
  | true => simpa using eq_of_sameArr h

-- A part of a text that a function written in C cuts is that part of its characters; Lean's three usual axioms, none of ours.
example (s : String) (lo hi n : USize) (i j : Nat) (a : Ref.IsOffset s i lo) (b : Ref.IsOffset s j hi) (le : i ≤ j) (h : n.toNat = j - i) :
    (textCut s lo hi n).toList = (s.toList.take j).drop i := by rw [textCut_eq a b le h, Ref.part, String.toList_ofList]
/-- info: 'LeanPython.VM.textCut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms textCut_eq
-- `s.startswith(p, lo, hi)`, and the last place of `p`.
example {s : String} {lo hi : Nat} (p : String) (a : From s lo hi) (b : To s lo hi) (f : Ref.Fits s) (l : hi ≤ s.length) :
    textBegins s p a.1 b.1 = Ref.begins s p lo hi := begins_span p a b f l
/-- info: 'LeanPython.VM.begins_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms begins_span
/-- info: 'LeanPython.VM.ends_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_span
/-- info: 'LeanPython.VM.strCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strCut
/-- info: 'LeanPython.VM.strFindAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strFindAt

open Lean in
/-- Definitions that the kernel unfolds although other code runs in their place. -/
def replaced : Array (Name × String) := #[
  -- an `Option` whose `none` is the address of an object made for that: `VM/Value.lean`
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
