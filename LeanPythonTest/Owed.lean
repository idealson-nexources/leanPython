import Lean
import LeanPython.VM.Lib
import LeanPython.VM.KernelMemory
/-
What the types of the read, the take and the write of a list promise of their C (`cellRead`, `cellTake`, `listSetPrim`, `VM/Value.lean`), tried on cells that are looked at in another way: the word of the content and the byte of the marks, out of memory.
Of a cell on which nothing is owed to C: it is the one that changes, as said, and no mark 1, 2, 128 of any cell does. Of one on which something is owed: C is called (`lookIn`, `lookOut` take the mark away).
-/
set_option autoImplicit false
open Lean LeanPython.VM LeanPython.VM.Kernel

/-- info: 'LeanPython.VM.Kernel.push_wrote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_wrote
/-- info: 'LeanPython.VM.Kernel.read_told' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_told

/-- What stands in the cell, and its marks, without any of the functions that are tried. -/
def seen (r : U) : IO (USize × USize) := return (← Ffi.peek (r.raw + 8), (← Ffi.peek r.raw) >>> 48 &&& 255)
def ints (a : Array Value) : Array Int := a.map fun | .int n => n | _ => -1

def tryLists (seed : Nat) : IO Unit := do
  let fail {α : Type} (s : String) : IO α := throw (.userError s!"{seed}: {s}")
  let mut g := mkStdGen seed
  let none_ := (← mkCell (#[] : Array Value)).ref
  let mut cells : Array U := #[]
  let mut model : Array (Array Int) := #[]
  for i in [0:24] do
    let (n, g') := randNat g 0 9; g := g'
    let a := (Array.range n).map fun k => Int.ofNat (100 * i + k)
    cells := cells.push (← mkCell (a.map Value.int)).ref; model := model.push a
  -- some are owed: there is no block of C behind these marks, so that the call finds nothing and takes the mark away
  for i in [0:24] do if i % 4 == 3 then Capi.markCell (cells.getD i none_).raw (if i % 8 == 3 then 1 else 2) 0
  -- and some are known to the collector, whose marks no type speaks of
  for i in [0:24] do if i % 5 == 0 then Capi.markCell (cells.getD i none_).raw 8 0
  for step in [0:600] do
    let (i, g1) := randNat g 0 23; let (what, g2) := randNat g1 0 3; g := g2
    let c := (cells.getD i none_)
    let due ← isDue c
    let before ← cells.mapM seen
    unless due == (before[i]!.2 &&& 131 != 0) do fail "isDue"
    match what with
    | 0 | 1 =>
      let a ← rdList c
      unless ints a == model[i]! do fail s!"step {step}: a read gives {ints a}, {model[i]!} was written"
    | 2 =>
      match ← (listPush c (.int step)).toBaseIO with | .ok _ => pure () | .error _ => fail "append"
      model := model.modify i (·.push step)
    | _ =>
      let a := (Array.range (step % 7)).map fun k => Int.ofNat (step * k)
      listSet c (a.map Value.int); model := model.set! i a
    let after ← cells.mapM seen
    for j in [0:24] do
      let ((v, m), (v', m')) := (before[j]!, after[j]!)
      if j != i then unless v == v' && m == m' do fail s!"step {step}: the cell {j} changed, {i} was the one"
      else if !due then
        unless m' &&& 131 == 0 do fail s!"step {step}: a mark {m'} stands, of a cell on which nothing was owed"
        if what ≤ 1 then unless v == v' && m == m' do fail s!"step {step}: a read wrote"
      else
        -- a read answers for 1, a write for 2, `append`, which takes out first, for both
        let gone := if what ≤ 1 then 1 else if what == 2 then 3 else 2
        unless m' &&& gone == 0 do fail s!"step {step}: C was not told, the marks were {m}, then {m'}"
    -- a debt again, now and then
    if step % 5 == 0 then Capi.markCell (cells.getD ((step / 5) % 24) none_).raw (if step % 2 == 0 then 1 else 2) 0
  for i in [0:24] do unless ints (← rdList (cells.getD i none_)) == model[i]! do fail s!"at the end, the cell {i}"
#eval do for s in [0:40] do tryLists s

/-
A take, of cells of any kind (`cellTake`): what was there comes out, the same object, and no other cell and no mark changes. The type says so of every kind and says nothing of what is left in the cell; the world before is a witness of it, so that
nothing false follows from it alone. Tried on lists, dicts, sets and classes, each with its neighbours looked at; then the content is put back.
-/
def tryTakes : IO Unit := do
  let fail {α : Type} (s : String) : IO α := throw (.userError s)
  let lists ← (List.range 4).mapM fun (i : Nat) => (mkCell #[Value.int i] : IO _)
  let dicts ← (List.range 4).mapM fun _ => (mkCell Dict.empty.keysOnly : IO _)
  let sets ← (List.range 4).mapM fun _ => (mkCell PSet.empty : IO _)
  let classes ← [listT, dictT, setT, intT].mapM fun v => (do
    match v with
    | .cls r => mkCell (← rdCls r)
    | _ => fail "no class" : IO _)
  let all := (lists.map (·.ref) ++ dicts.map (·.ref) ++ sets.map (·.ref) ++ classes.map (·.ref)).toArray
  for (r, i) in all.zipIdx do if i % 3 == 0 then Capi.markCell r.raw 8 0
  let one {α : Type} (what : String) (c : Cell α) : IO Unit := do
    let before ← all.mapM seen
    let x ← c.take
    let after ← all.mapM seen
    c.set x
    let back ← all.mapM seen
    for j in [0:all.size] do
      let ((v, m), (v', m'), (v'', m'')) := (before[j]!, after[j]!, back[j]!)
      let same := (all.getD j c.ref).raw == c.ref.raw
      unless m == m' && m' &&& 131 == m'' &&& 131 do fail s!"{what}: the marks of the cell {j}: {m}, {m'}, {m''}"
      unless v == v'' do fail s!"{what}: another object came out, or the cell {j} changed"
      unless same || v == v' do fail s!"{what}: a take changed the cell {j}"
  for c in lists do one "list" c
  for c in dicts do one "dict" c
  for c in sets do one "set" c
  for c in classes do one "class" c
#eval tryTakes

/- The C of the write of a list is that of `cellSet`, but for the numbers of the arguments. -/
run_cmd do
  let env ← getEnv
  let code (n : String) : String := match env.constants.map₁.toArray.find? fun (m, _) => privateToUserName m == `LeanPython.VM ++ n.toName with
    | some (m, _) => match getExternAttrData? env m with | some d => " ".intercalate (d.entries.map fun | .inline _ p => p | _ => "") | none => ""
    | none => ""
  let general := code "cellSet"
  unless general.length > 100 && (general.replace "#2" "#1").replace "#3" "#2" == code "listSetPrim" do logError "the write of a list is not the general one"
