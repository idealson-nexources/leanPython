/- **No value holds a function**, as far as it is looked at without following a handle (`U`). A hypothesis that says that a world can have any items in the cell of a list (`WorldMemory`) asks this: if a value could hold a function of the world, it would be false, by Cantor's argument, and everything would follow from it.
The search reads the constructors of `Value`, and those of every type that stands in one of their fields; the counterexample; the faults that the search must see. -/
import Lean
import LeanPython.VM.Recur
set_option autoImplicit false

namespace CarriesTest
open Lean Meta
open LeanPython.VM (U World M Value Cell)

/-- What is looked at so far, and what was found. -/
structure Seen where
  types : Array Expr := #[]
  faults : Array String := #[]
  /-- Only the functions that are given a world: of another, what it is given and what it gives are looked at. -/
  world : Bool := false
/-- Looks at the type `t` of what stands at `place`. A proof is nothing; a handle is not followed; a function is a fault, and so is whatever the search does not understand, a type without constructors among them. -/
partial def look (handles : List Expr) (t : Expr) (place : String) : StateRefT Seen MetaM Unit := do
  if ← isProp t then return
  let fault (what : String) : StateRefT Seen MetaM Unit := modify fun s => { s with faults := s.faults.push s!"{place}: {what}" }
  let t ← instantiateMVars t
  for h in handles do if ← withReducible (isDefEq t h) then return
  let t ← withTransparency .all (whnf t)
  for h in handles do if t == (← withTransparency .all (whnf h)) then return
  if t.isForall then
    unless (← get).world do return ← fault "a function"
    if (← get).types.contains t then return
    modify fun s => { s with types := s.types.push t }
    let w ← withTransparency .all (whnf (mkConst ``World))
    return ← forallBoundedTelescope t (some 1) fun xs b => do
      let d ← xs[0]!.fvarId!.getType
      if (← withTransparency .all (whnf d)) == w then return ← fault "a function of the world"
      look handles d place
      look handles b place
  if t.isSort then return ← fault "a type"
  if (← get).types.contains t then return
  modify fun s => { s with types := s.types.push t }
  if t.hasFVar then return ← fault s!"{← ppExpr t}, which depends on another field"
  let .const n ls := t.getAppFn | return ← fault s!"{← ppExpr t}, which is not understood"
  let some (.inductInfo i) := (← getEnv).find? n | return ← fault s!"{← ppExpr t}, which is not understood"
  for c in i.ctors do
    let all ← inferType (mkAppN (.const c ls) (t.getAppArgs.extract 0 i.numParams))
    forallTelescope all fun fields _ => do
      for f in fields do
        let d ← f.fvarId!.getDecl
        look handles d.type s!"{place} > {c.componentsRev.head!}.{d.userName.eraseMacroScopes}"
/-- The types that were looked at, and the faults. The handles: `U`, and what a guard is, an object of C. -/
def search (t : Expr) (world := false) : MetaM Seen := do
  let handles := [mkConst ``U, ← mkAppM ``NonemptyType.type #[mkConst ``LeanPython.VM.GuardPointed [0]]]
  return (← (look handles t (toString (← ppExpr t))).run { world }).2
def faults (n : Name) : MetaM String := return "; ".intercalate (← search (mkConst n)).faults.toList

/-- info: "" -/
#guard_msgs in #eval faults ``Value
-- It has seen something: the tuple, the text with its proof, the guard of a method.
/-- info: [true, true, true] -/
#guard_msgs in #eval do
  let seen ← (← search (mkConst ``Value)).types.mapM fun t => return toString (← ppExpr t)
  return ["Array Value", "{ s // LeanPython.VM.Plain s }", "LeanPython.VM.Guard"].map seen.contains

/-! ### Why: the same hypothesis for a type that holds a function of the world -/

inductive Bad where | plain (n : Nat) | hook (f : World → Bool)
/-- **No way to read the world gives every list of such values**, `content` of a cell neither: whatever is read in `w`, the function of the item `f` says the contrary in the world that has `#[.hook f]`. -/
theorem no_memory (read : World → Array Bad) : ¬ ∀ a, ∃ w, read w = a := fun all => by
  let f (w : World) : Bool := match (read w)[0]? with | some (Bad.hook g) => !g w | _ => true
  obtain ⟨w, e⟩ := all #[.hook f]
  have : f w = !f w := by
    show (match (read w)[0]? with | some (Bad.hook g) => !g w | _ => true) = _
    rw [e]; rfl
  cases h : f w <;> simp [h] at this
/-- As it is written for the items of a list (`WorldMemory`): for each cell, all items and each world, another world that has them there, and where anything else may be said of the two. -/
theorem no_cells (read : U → World → Array Bad) (rest : U → World → World → Prop) : ¬ ∀ (c : U) (a : Array Bad) (w : World), ∃ v, read c v = a ∧ rest c w v := fun all => by
  have c : U := Classical.choice inferInstance
  have w : World := Classical.choice inferInstance
  exact no_memory (read c) fun a => let ⟨v, e, _⟩ := all c a w; ⟨v, e⟩
/-- info: 'CarriesTest.no_cells' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms no_cells

/-! ### The search sees the fault -/

/-- info: "Bad > hook.f: a function" -/
#guard_msgs in #eval faults ``Bad

-- Behind a name, a name that is not to be unfolded, a pair, an option, an array of another type, a type of the same block, a parameter.
def Named := World → Bool
@[irreducible] def Closed := Nat → Nat
structure Pair where
  a : Nat × Named
structure Box (α : Type) where
  x : α
structure Parts where
  one : Option Closed
  two : Array (Box Bad)
  three : Box (M Unit)
mutual
inductive Left where | l (r : Array Right) | e
inductive Right where | r (l : Left) (f : Thunk Left)
end
opaque Hidden : Type
structure Veiled where
  h : Hidden
  t : Type
/--
info: Pair > mk.a > mk.snd: a function
Parts > mk.one > some.val: a function; Parts > mk.two > mk.toList > cons.head > mk.x > hook.f: a function; Parts > mk.three > mk.x: a function
Left > l.r > mk.toList > cons.head > r.f > mk.fn: a function
Veiled > mk.h: Hidden, which is not understood; Veiled > mk.t: a type
-/
#guard_msgs in #eval do IO.println <| "\n".intercalate (← [``Pair, ``Parts, ``Left, ``Veiled].mapM faults)

-- And is not taken for one: a proof, which is no data, also of "for all"; a handle; a tree.
structure Kept where
  n : Nat
  all : ∀ m : Nat, n ≤ n + m
  f : Float
  c : Cell (Nat → Nat)
inductive Tree where | node (a : Array Tree) (s : Option (String × Kept))
/-- info: "" -/
#guard_msgs in #eval faults ``Tree
end CarriesTest
