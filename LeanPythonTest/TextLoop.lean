/- `KernelTextLoop.lean`: the shape of the code; what runs beside what the laws say, by the way of C and by that of Lean, with the tuples kept or not; the functions in C beside what they mean; laws altered, which Lean refuses; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelTextLoopModel
import LeanPython.VM.KernelTextRoom
set_option autoImplicit false

namespace TextLoopTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def program := "def checksum(s):
    a = b = 0
    c = s[-2::-1]
    for i, d in enumerate(c):
        if i % 2 == 0: b += int(d)
        else: a += int(d)
    return (10 - (b * 3 + a) % 10) % 10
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

/-- info: "seen" -/
#guard_msgs in #eval withPython fun m => do
  let .func f ← getattr (.module m) "checksum" | return "no function"
  match (← rdFunc f).code.body with
  | .mk #[.assign #[.loc 1, .loc 2] (.const (.int 0)), .assign #[.loc 3] (.sub _ (.loc 0 _ _) (.slice (.const (.int (-2))) (.const .none) (.const (.int (-1))))),
      .for_ _ (.seq _ #[.loc 4, .loc 5] none) (.call _ (.glob e _) #[.loc 3 _ _])
        (.mk #[.ite _ (.mk #[.aug (.loc 2) .add (.call _ (.glob n _) #[.loc 5 _ _]) _] _ _) (.mk #[.aug (.loc 1) .add (.call _ (.glob n' _) #[.loc 5 _ _]) _] _ _)] _ _) _, .ret _] _ _ =>
    return if e.s == "enumerate" && n.s == "int" && n'.s == "int" then "seen" else "other names"
  | _ => return "another shape"

/-- What the function gives, said with lists. -/
private def expected (l : List Char) : Int :=
  let c := l.dropLast.reverse.zipIdx
  let sum (r : Nat) : Int := (c.filter (·.2 % 2 == r)).foldl (fun n d => n + (d.1.toNat - 48 : Nat)) 0
  (10 - (sum 0 * 3 + sum 1) % 10) % 10
/-- Digits, as many as asked, that look like chance. -/
private def digits (seed n : Nat) : String := String.ofList ((List.range n).map fun i => Char.ofNat (48 + (seed * 7919 + i * i * 31 + i * 17 + seed / (i + 1)) % 10))

/-- info: "0 of 1207 differ" -/
#guard_msgs in #eval withPython fun m => do
  let f ← getattr (.module m) "checksum"
  let mut bad := 0
  let mut all := 0
  for s in (List.range 1000).map (fun i => digits i (2 + i % 17)) ++ (List.range 200).map (digits 3 <| · + 2) ++ [63, 64, 65, 66, 127, 1000, 4000].map (digits 5) do
    all := all + 1
    unless (match ← call f #[mkText s] with | .int n => n == expected s.toList | _ => false) do bad := bad + 1
  return s!"{bad} of {all} differ"

private def sameItem (v : Value) (k : Nat) (ch : Char) : Bool := match v with | .tuple #[.int n, .str t] => n == k && t == String.singleton ch | _ => false
private def standsAt (r i : U) (s : String) (q : Option Nat) (n : Nat) : BaseIO Bool := do
  let outer := match ← (r.ref Iter).get with | .enum (.iter _ j) k _ => j.addr == i.addr && k == n | _ => false
  let inner := match ← (i.ref Iter).get, q with | .str t p, some q => t == s && p.byteIdx == q | .done, none => true | _, _ => false
  return outer && inner
/-- **`quick`, and the way in Lean**: `quick` of every turn of `enumerate(s)`; `keep`: the tuples are kept, and read again at the end. -/
private def turns (s : String) (keep lean : Bool) : M String := do
  let .iter _ r ← callAny enumT #[mkText s] #[] | return "no iterator"
  let .enum (.iter _ i) .. ← (r.ref Iter).get | return "not that of a text"
  let it := Value.iter "enumerate" r
  let mut kept := #[]
  let mut slow := 0
  for (ch, k) in s.toList.zipIdx do
    unless ← standsAt r i s (some k) k do return s!"not at {k}"
    let v ← if lean then pure .unbound else iterStep r
    let v ← if v matches .unbound then
        slow := slow + 1
        unless ← standsAt r i s (some k) k do return s!"moved at {k}"
        match ← iterMore it r with | some v => pure v | none => return s!"ended at {k}"
      else pure v
    unless sameItem v k ch do return s!"another item at {k}"
    if keep then kept := kept.push v
  for v in kept, (ch, k) in s.toList.zipIdx do unless sameItem v k ch do return s!"the tuple {k} has changed"
  let n := s.length
  unless ← standsAt r i s (some n) n do return "not at the end"
  unless (← iterStep r) matches .unbound do return "an item more"
  unless ← standsAt r i s (some n) n do return "moved at the end"
  if (← iterMore it r).isSome then return "an item more, in Lean"
  unless ← standsAt r i s none n do return "no end"
  return s!"{kept.size} kept, {slow} in Lean"

-- The last text is not ASCII: its place is counted in bytes, and `Counted` in characters. So the laws are for ASCII texts, as the theorems are.
/-- info: "[0 kept, 0 in Lean; 300 kept, 0 in Lean; 0 kept, 300 in Lean; 300 kept, 300 in Lean; 0 kept, 0 in Lean; 128 kept, 0 in Lean; not at 2]" -/
#guard_msgs in #eval withPython fun _ => do
  let d := digits 4 300
  let all := String.ofList ((List.range 128).map Char.ofNat)
  let mut out := []
  for (s, keep, lean) in [(d, false, false), (d, true, false), (d, false, true), (d, true, true), ("", true, false), (all, true, false), ("a\u00e9b", false, false)] do out := out ++ [← turns s keep lean]
  return "[" ++ "; ".intercalate out ++ "]"

-- `s[-2::-1]` around the sizes where the interpreter begins to ask for room (`sliceRoom`, `sizeOk`), and well above
/-- info: "[true, true, true, true, true]" -/
#guard_msgs in #eval withPython fun _ => do
  let mut out := []
  for n in [0x40000 - 1, 0x40000, 0x40000 + 1, 0x80000, 3000000] do
    let s := String.ofList ((List.range n).map fun i => Char.ofNat (48 + (i * 7 + i / 10) % 10))
    out := out ++ [match ← getitem (mkText s) (.slice (.int (-2)) .none (.int (-1))) with | .str t => t == String.ofList s.toList.dropLast.reverse | _ => false]
  return s!"{out}"

-- What `IntClass` asks of the class `int`.
/-- info: "false false false true false" -/
#guard_msgs in #eval withPython fun _ => do
  let .cls c := intT | return "no class"
  let d ← rdCls c
  return s!"{isCls intT strT} {isCls intT typeT} {isCls intT boolT} {d.mcls matches .unbound} {d.native}"

-- the functions in C beside what they mean
#guard (List.range 10).all fun k => plainNat? (String.singleton (Char.ofNat (48 + k))) == some k
#guard ["", "7", "007", "12a", "a", "-1", " 1", "1 ", "٣", "1_0", "999999999999999999", "1000000000000000000000", digits 1 361, digits 2 1000].all fun s => plainNat? s == Meant.number s
#guard [1, 2, 3, 63, 64, 65, 300].all fun n => let s := digits n n; (List.range n).all fun k => latin1 (pickBytes s.toUTF8 k (-1) (k + 1)) == String.ofList (s.toList.take (k + 1)).reverse
#guard [(0, 1, 9), (8, -1, 9), (1, 3, 3), (7, -2, 4), (5, 1, 0)].all fun (i, st, n) => let b := "abcdefghi".toUTF8; (pickBytes b i st n).data == (Meant.pick b i st n).data && latin1 (pickBytes b i st n) == Meant.text (Meant.pick b i st n)
#guard let b : ByteArray := ⟨(Array.range 256).map UInt8.ofNat⟩; latin1 b == Meant.text b

-- ------------------------------------------------------------
-- Laws altered: refused, each for a case that Lean has looked at
-- ------------------------------------------------------------

/-- Digits read as one more than they are. -/
example : ¬Any.Digits fun s => (Meant.number s).map (· + 1) := fun h => absurd (h '0' (by decide)) (by decide)
/-- The same order, and not the other. -/
example : ¬Any.Backward (fun b i _ n => Meant.pick b (i + 1 - n) 1 n) Meant.text := fun h => by
  have asc : Ascii (String.ofList ['1', '2']).toList := by rw [String.toList_ofList]; unfold Ascii; decide
  have b := congrArg String.toList (h (String.ofList ['1', '2']) 1 asc (by unfold Ref.Fits; rcases USize.size_eq with e | e <;> rw [e] <;> decide) (by rw [String.toList_ofList]; decide))
  have bytes : (String.ofList ['1', '2']).toUTF8.data = #[49, 50] := by rw [← Array.toList_inj, ascii_bytes asc, String.toList_ofList]; decide
  rw [String.toList_ofList, Meant.text, String.toList_ofList] at b
  simp only [Meant.pick, bytes, String.toList_ofList] at b
  exact absurd b (by decide)
open Model in
/-- A step that numbers the items from 1, in the worlds of `counted_world`. -/
example (names : Nat → U) (X : Facts) (L : Life) (c i : U) (name : String) (last : Cell (Array Value)) (attend low : Model.Store → Bool × Model.Store) (own text : Model.Store → Iter × Model.Store) (setOwn setText : Iter → Model.Store → Model.Store)
    (lend : Model.Store → (Array Value × Bool) × Model.Store) (put : Array Value → Model.Store → Model.Store) (w : Model.Store) (pw : Turning X names L c i (some 0) 0 w) :
    ¬Any.Counted attend low (fun w => (.tuple #[.int 1, mkText "7"], w)) own text setOwn setText lend put i name last (String.ofList ['7']) (Turning X names L c i) := fun h => by
  have q := h.quick 0 w pw
  rcases q with q | q
  · cases q.1
  · obtain ⟨_, e, _⟩ := q
    have e := congrArg (fun v => match v with | Value.tuple a => a[0]? | _ => none) e
    simp at e

/-- The slice as one that always gives the text, whatever its length: false in every world, of a text that a machine of 64 bits can count. -/
example (wide : USize.size = 2 ^ 64) (w : World) :
    ¬∀ s : String, Ascii s.toList → 2 ≤ s.toList.length → Ref.Fits s → ∃ t, M.view (getitem (mkText s) (.slice (.int (-2)) .none (.int (-1)))) w = LeanPython.VM.End.ok (mkText (String.ofList s.toList.dropLast.reverse)) t := fun h => by
  obtain ⟨s, _, asc, fits, huge⟩ := in_domain wide
  obtain ⟨t, run⟩ := h s asc (by omega) fits
  obtain ⟨_, _, _, e⟩ := slice_refused asc huge w
  rw [run] at e; cases e

/-- info: 'LeanPython.VM.Kernel.counted_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counted_rule
/-- info: 'LeanPython.VM.Kernel.does_for_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_for_iter
/-- info: 'LeanPython.VM.Kernel.does_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_int
/-- info: 'LeanPython.VM.Kernel.view_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms view_back
/-- info: 'LeanPython.VM.Kernel.back_or_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms back_or_memory
/-- info: 'LeanPython.VM.Kernel.meant_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meant_backward
/-- info: 'LeanPython.VM.Kernel.Model.counted_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.counted_world
/-- info: 'LeanPython.VM.Kernel.slice_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slice_exact
/-- info: 'LeanPython.VM.Kernel.slice_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slice_refused
/-- info: 'LeanPython.VM.Kernel.told_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_memory
/-- info: 'LeanPython.VM.Kernel.told_sliced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_sliced
end TextLoopTest
