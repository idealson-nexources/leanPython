/- `KernelTextEnum.lean`, `KernelTextCall.lean`: the tree that the compiler makes is that of the theorem; what the call gives beside the sums said with lists, around the sizes where the memory is asked; what is read of the class `enumerate`; statements altered, which Lean refuses; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelTextCallModel
import LeanPython.VM.KernelTextTree
set_option autoImplicit false

namespace TextCallTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def program := "def checksum(s):
    a = b = 0
    c = s[-2::-1]
    for i, d in enumerate(c):
        if i % 2 == 0: b += int(d)
        else: a += int(d)
    total = b * 3 + a
    return (10 - total % 10) % 10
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

/-- `checkCode`, but the second branch reads the slot 5 by another name: a pattern that passed over the names of the slots took it for `checkCode`. -/
private def twoNames (e n : Nm) (other : String) : Block :=
  let .mk a l b := checkCode e n (fun _ => 1) (fun i => s!"v{i}") #[1] #[1] #[1] #[1] #[1] false false false false false
  .mk (a.map fun
    | .for_ p t o (.mk c l b) z => .for_ p t o (.mk (c.map fun
      | .ite k x _ => .ite k x (.mk #[.aug (.loc 1) .add (.call 1 (.glob n 1) #[.loc 5 other 1]) 1] #[1] false)
      | y => y) l b) z
    | y => y) l b
private def nm (s : String) : Nm := ⟨s, hashStr s⟩
-- the same name: the block of the theorem; another one: refused
#guard (readCheck (twoNames (nm "enumerate") (nm "int") "v5")).isSome
#guard (readCheck (twoNames (nm "enumerate") (nm "int") "other")).isNone
/-- It is no `checkCode` at all: the refusal is right. -/
example (e n : Nm) (p p' : Nat → Nat) (v v' : Nat → String) (l0 l1 l2 l3 l4 k0 k1 k2 k3 k4 : Array Nat) (b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : Bool) (e' n' : Nm)
    (h : checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4 = checkCode e' n' p' v' k0 k1 k2 k3 k4 c0 c1 c2 c3 c4) : e = e' ∧ n = n' ∧ v 5 = v' 5 := by
  simp only [checkCode, Block.mk.injEq, Array.mk.injEq, List.cons.injEq, S.for_.injEq, S.ite.injEq, S.aug.injEq, E.call.injEq, E.glob.injEq, E.loc.injEq] at h
  simp [h]

/-- info: "enumerate, int; usual: true true true true true 1; slots: 7" -/
#guard_msgs in #eval withPython fun m => do
  let .func f ← getattr (.module m) "checksum" | return "no function"
  let c := (← rdFunc f).code
  -- from here `c.body = q.code`, a `checkCode`, is proved and not tried
  let some ⟨q, _⟩ := readCheck c.body | return "another tree"
  let i := c.info
  return s!"{q.e.s}, {q.n.s}; usual: {i.simple} {i.kind matches .plain} {!i.useNs} {!i.coded} {!i.tracer} {i.npos}; slots: {i.slotNames.size}"

private def digits (seed n : Nat) : String := String.ofList ((List.range n).map fun i => Char.ofNat (48 + (seed * 7919 + i * i * 31 + i * 17 + seed / (i + 1)) % 10))
/-- `checkOf`, in one pass, for long texts. -/
private def expected (l : List Char) : Int :=
  let (b, a, _) := l.dropLast.reverse.foldl (fun (b, a, even) d => if even then (b + worth d, a, false) else (b, a + worth d, true)) (0, 0, true)
  (10 - ((b * 3 + a : Nat) : Int) % 10) % 10
#guard (List.range 300).all fun i => let l := (digits i (2 + i % 40)).toList; expected l == checkOf l
#guard (checkOf "00".toList, checkOf "10".toList, checkOf "4006381333931".toList) == (0, 7, 1)

/-- info: "[0 of 600 differ, true, true, true, true]" -/
#guard_msgs in #eval withPython fun m => do
  let f ← getattr (.module m) "checksum"
  let mut bad := 0
  for i in List.range 600 do
    let s := digits i (2 + i % 60)
    unless (match ← call f #[mkText s] with | .int n => n == expected s.toList | _ => false) do bad := bad + 1
  let mut out := [s!"{bad} of 600 differ"]
  for n in [524289, 524290, 2097153, 2097154] do
    let s := digits 7 n
    out := out ++ [s!"{match ← call f #[mkText s] with | .int n => n == expected s.toList | _ => false}"]
  return s!"{out}"

-- What `PlainSeen` asks of the class `enumerate` (the first line: its record; the second: its two functions; the third: the addresses).
/-- info: "true true true true true true true | __new__ __init__ true true true | true" -/
#guard_msgs in #eval withPython fun _ => do
  let .cls c := enumT | return "no class"
  let d ← rdCls c
  let some (.bi a 0 new) ← lookupMro enumT "__new__" | return "no __new__"
  let some (.bi b _ init) ← lookupMro enumT "__init__" | return "no __init__"
  let q ← rdFn new; let g ← rdFn init
  let others := [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT].all fun t => !isCls enumT t
  return s!"{d.mcls matches .unbound} {!d.abstract} {!d.hadNew} {!d.noNew} {d.tpNew matches .unbound} {!d.mixed} {d.builtin} | {a} {b} {!q.keeps} {!isCls q.owner objectT} {isCls g.owner objectT} | {others}"

-- ------------------------------------------------------------
-- Statements altered: refused
-- ------------------------------------------------------------

/-- The other weights: the sum of the odd places taken three times. -/
example : ¬∀ l : List Char, (10 - ((odds l.dropLast.reverse * 3 + evens l.dropLast.reverse : Nat) : Int) % 10) % 10 = checkOf l := fun h => absurd (h ['1', '0']) (by decide)
open Model in
/-- **Both questions put in the first world**, and not each in its own: not the same function. Granted, then refused: this one says that the call gives a number. -/
example (k : Shop Model.Store) (c i : U) (last : Cell (Array Value)) (w : Model.Store × Besides) (first : w.2.asked = 0) : let It := turner k c i last (· == 0)
    ¬∀ n, (Any.granted It (n - 1) w && Any.granted It (4 * (n - 1)) w) = Any.allowed It n w := fun h => by
  have := h 3000000
  simp [Any.allowed, Any.granted, Any.asked, turner, first] at this
/-- **The call as one that always gives a number**: false wherever `checksum_huge` applies, by what it says. -/
example {P : World → Prop} {E : Value → World → Prop} {y : M Value} (raised : Raised P y E) (w : World) (here : P w) : ¬∃ z t, M.view y w = LeanPython.VM.End.ok z t := fun ⟨z, t, run⟩ => by
  obtain ⟨u, run', _⟩ := raised w here; rw [run] at run'; cases run'
open Model in
/-- An iterator that `enumerate` would have made one turn ahead: it is not that of `Counted` at its beginning. -/
example (k : Shop Model.Store) (c i : U) (last : Cell (Array Value)) (s : String) (w : Model.Store × Besides) (plan : Nat → Bool) : ¬Stand c i s (some 1) 1 ((turner k c i last plan).made s w).2.2 := fun h => by
  have e : Model.spot (some 0) = Model.spot (some 1) := (Heap.at_same ..).symm.trans h.1
  simp [Model.spot] at e

/-- info: 'LeanPython.VM.Kernel.told_enumerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_enumerate
/-- info: 'LeanPython.VM.Kernel.checksum_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checksum_call
/-- info: 'LeanPython.VM.Kernel.checksum_few' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checksum_few
/-- info: 'LeanPython.VM.Kernel.checksum_huge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checksum_huge
/-- info: 'LeanPython.VM.Kernel.check_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_only
/-- info: 'LeanPython.VM.Kernel.Model.call_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.call_world
end TextCallTest
