/- **The laws of the import contradict each other.** `Any.Loads` speaks of every `FuncData`: each could be made, noted under a name, and read again. But a `FuncData` holds a function of the world (`code.info.origin.tree`), so all of these could be read out of worlds: Cantor's argument says no. No world is told of by these laws where one name has nothing, and the theorems that suppose them (`module_holds`, `noted_holds`, `items_hold`) say nothing of a module with a `def`.
The models of `KernelDef.lean`, `KernelNote.lean` and `KernelConst.lean` do not see it: their memory is another type, for which a function of the world is a thing like others. -/
import LeanPython.VM.KernelConst
set_option autoImplicit false

namespace CantorTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.M
noncomputable instance : Inhabited FuncData := ⟨{ code := default, defaults := #[], caps := #[], globals := Classical.choice inferInstance, attrs := Classical.choice inferInstance, ns := none, builtins := Classical.choice inferInstance }⟩
open Classical in
/-- No world is told of by the laws of `Loads` where one name has nothing: `FuncData` holds a function of the world (`Origin.tree`). -/
theorem empty_ {g : U} {B : Loading → World → Prop} (L : Loads g B) {I : Loading} {n : Nm} (hash : n.h = hashOf (key n)) (none_ : I.names n.s = some .unbound) {w : World} (h : B I w) : False := by
  let read (t : World) : FuncData := match (dictStr g n.h n.s t).val with | .func r => (rdFunc r t).val | _ => default
  have all : ∀ fd, ∃ t, read t = fd := fun fd => by
    have h1 := L.made I fd w h
    obtain ⟨t, _, h2⟩ := L.write_ _ n .unbound (.func (act (mkU fd) w).1) _ hash (by exact none_) rfl nofun h1
    refine ⟨t, ?_⟩
    have a := L.ask_ _ n (.func (act (mkU fd) w).1) t hash (by simp [Loading.name]) h2
    have b := L.holds _ (act (mkU fd) w).1 fd t (by simp [Loading.name, Loading.func]) h2
    show (match (dictStr g n.h n.s t).val with | .func r => (rdFunc r t).val | _ => default) = fd
    rw [show (dictStr g n.h n.s t).val = _ from a]; exact b
  let run (t : World) : Value := match (read t).code.info.origin.bind (·.tree) with | some T => (T t).val | none => .none
  let f : BaseIO Value := fun t => .mk (if run t = .none then .bool true else .none) t
  let c : Code := .mk { (default : CodeInfo) with origin := some { tree := some f } } (.pure default) .none
  obtain ⟨t, e⟩ := all { (default : FuncData) with code := c }
  have r : run t = if run t = .none then .bool true else .none := by
    conv => lhs; simp only [run, e]
    rfl
  by_cases k : run t = .none
  · rw [ite_eq_left k, k] at r; cases r
  · rw [ite_eq_right k] at r; exact k r
/-- So with the laws of `Notes`: whatever is asked of a module that has a name with nothing. -/
theorem notes_empty {K : Tools} {g b : U} {C : Desk → World → Prop} (H : Notes K g b C) {D : Desk} {n : Nm} (hash : n.h = hashOf (key n)) (none_ : D.made.names n.s = some .unbound) {w : World} (h : C D w) : False :=
  empty_ (H.loads D.left D.aliases) hash none_ (I := D.made) (by exact h)
/-- The same of `items_hold`: a `def` in the list is enough. -/
theorem items_empty {K : Tools} {N : Nm → Value → Prop} {g b : U} {C : Lists_ → Desk → World → Prop} (H : ∀ V, Notes K g b (C V)) {V : Lists_} {D : Desk} {d : Header} {k : Nat} (fits : (Item.fn d).Fits K N k) (free : (Item.fn d).Free D.made) {w : World} (h : C V D w) : False := by
  cases fits with | fn n => exact notes_empty (H V) n.hash free h

/-- info: 'CantorTest.empty_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms empty_
/-- info: 'CantorTest.items_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms items_empty
end CantorTest
