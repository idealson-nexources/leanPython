/- **A law that lets a world hold any function of the world is false**, by Cantor's argument, and everything follows from it. So were those of the import of a module (`Any.Loads`) as they were first written: `made` and `holds` spoke of every `FuncData`, and one of its fields holds a function of the world (`code.info.origin.tree`). No world was told of where one name has nothing, and the theorems said nothing of a module with a `def`.
The models of `KernelDef.lean`, `KernelNote.lean` and `KernelConst.lean` did not see it: their memory was another type, for which a function of the world is a thing like others.
Here: that proof, of any laws of that form; why it does not go through for a list of codes, and the codes that no list may have; that the memory of the models holds no such function now; and a search of the same fault in every law of the kernel. -/
import LeanPythonTest.Carries
import LeanPython.VM.Kernel
import LeanPython.VM.KernelAttr
import LeanPython.VM.KernelBind
import LeanPython.VM.KernelC
import LeanPython.VM.KernelCalls
import LeanPython.VM.KernelChain
import LeanPython.VM.KernelConst
import LeanPython.VM.KernelDef
import LeanPython.VM.KernelDefaults
import LeanPython.VM.KernelDict
import LeanPython.VM.KernelDisplay
import LeanPython.VM.KernelDivide
import LeanPython.VM.KernelExc
import LeanPython.VM.KernelFill
import LeanPython.VM.KernelFinally
import LeanPython.VM.KernelGround
import LeanPython.VM.KernelHost
import LeanPython.VM.KernelInit
import LeanPython.VM.KernelInt
import LeanPython.VM.KernelIter
import LeanPython.VM.KernelLen
import LeanPython.VM.KernelLenCall
import LeanPython.VM.KernelLenCode
import LeanPython.VM.KernelListSet
import LeanPython.VM.KernelLists
import LeanPython.VM.KernelLoop
import LeanPython.VM.KernelMemory
import LeanPython.VM.KernelMethod
import LeanPython.VM.KernelMixed
import LeanPython.VM.KernelMixedModel
import LeanPython.VM.KernelModel
import LeanPython.VM.KernelModule
import LeanPython.VM.KernelMutate
import LeanPython.VM.KernelNew
import LeanPython.VM.KernelNewModel
import LeanPython.VM.KernelNote
import LeanPython.VM.KernelPop
import LeanPython.VM.KernelRanged
import LeanPython.VM.KernelRemove
import LeanPython.VM.KernelResume
import LeanPython.VM.KernelRows
import LeanPython.VM.KernelRuntime
import LeanPython.VM.KernelSlice
import LeanPython.VM.KernelStrip
import LeanPython.VM.KernelText
import LeanPython.VM.KernelWalkModel
import LeanPython.VM.KernelWithLists
import LeanPython.VM.KernelClient
import LeanPython.VM.KernelClientModel
import LeanPython.VM.KernelClientSeen
import LeanPython.VM.KernelClientRun
import LeanPython.VM.KernelClientRunModel
import LeanPython.VM.KernelAsked
import LeanPython.VM.KernelAskedRun
import LeanPython.VM.KernelAskedModel
import LeanPython.VM.KernelTextRoom
import LeanPython.VM.KernelTextCallModel
import LeanPython.VM.KernelTextTree
set_option autoImplicit false

namespace CantorTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.M

noncomputable instance : Inhabited FuncData := ⟨{ code := default, defaults := #[], caps := #[], globals := Classical.choice inferInstance, attrs := Classical.choice inferInstance, ns := none, builtins := Classical.choice inferInstance }⟩
/-- The function that the name `n` finds in the dict `g`. -/
noncomputable def read (g : U) (n : Nm) (t : World) : FuncData := match (dictStr g n.h n.s t).val with | .func r => (rdFunc r t).val | _ => default
/-- What the tree of its code gives. -/
noncomputable def run (g : U) (n : Nm) (t : World) : Value := match (read g n t).code.info.origin.bind (·.tree) with | some T => (T t).val | none => .none
open Classical in
/-- **The code whose tree reads the function that `n` finds, runs its tree, and gives something else.** -/
noncomputable def odd (g : U) (n : Nm) : Code :=
  .mk { (default : CodeInfo) with origin := some { tree := some fun t => .mk (if run g n t = .none then .bool true else .none) t } } (.pure default) .none

open Classical in
/-- **The proof**, for laws that let the functions be made whose code is such that `P`: this code is none of them. -/
theorem knot {P : Code → Prop} {g : U} {B : Loading → World → Prop}
    (made : ∀ I fd w, P fd.code → B I w → B (I.func (act (mkU fd) w).1 fd) (act (mkU fd) w).2)
    (holds : ∀ I r fd w, I.funcs r = some fd → B I w → (rdFunc r w).val = fd)
    (ask_ : ∀ I n v w, n.h = hashOf (key n) → I.names n.s = some v → B I w → (dictStr g n.h n.s w).val = v)
    (write_ : ∀ I (n : Nm) r w, n.h = hashOf (key n) → I.names n.s = some .unbound → B I w → ∃ t, B (I.name n.s (.func r)) t)
    {I : Loading} {n : Nm} (hash : n.h = hashOf (key n)) (none_ : I.names n.s = some .unbound) {w : World} (h : B I w) : ¬P (odd g n) := fun p => by
  let fd : FuncData := { (default : FuncData) with code := odd g n }
  obtain ⟨t, h2⟩ := write_ _ n (act (mkU fd) w).1 _ hash (by exact none_) (made I fd w p h)
  have e : read g n t = fd := by
    unfold read
    rw [ask_ _ n (.func (act (mkU fd) w).1) t hash (by simp [Loading.name]) h2]
    exact holds _ (act (mkU fd) w).1 fd t (by simp [Loading.name, Loading.func]) h2
  have r : run g n t = if run g n t = Value.none then Value.bool true else Value.none := by
    conv => lhs; simp only [run, e]
    rfl
  by_cases k : run g n t = Value.none
  · rw [ite_eq_left k, k] at r; cases r
  · rw [ite_eq_right k] at r; exact k r

/-- **The laws as they were, of every code, are false together.** -/
theorem every_code {g : U} {B : Loading → World → Prop}
    (made : ∀ I fd w, B I w → B (I.func (act (mkU fd) w).1 fd) (act (mkU fd) w).2)
    (holds : ∀ I r fd w, I.funcs r = some fd → B I w → (rdFunc r w).val = fd)
    (ask_ : ∀ I n v w, n.h = hashOf (key n) → I.names n.s = some v → B I w → (dictStr g n.h n.s w).val = v)
    (write_ : ∀ I (n : Nm) r w, n.h = hashOf (key n) → I.names n.s = some .unbound → B I w → ∃ t, B (I.name n.s (.func r)) t)
    {I : Loading} {n : Nm} (hash : n.h = hashOf (key n)) (none_ : I.names n.s = some .unbound) {w : World} (h : B I w) : False :=
  knot (P := fun _ => True) (fun I fd w _ => made I fd w) holds ask_ write_ hash none_ h trivial

/-- **The same proof, of the laws as they are**: it does not reach `False`, but that this code is not in `F`. It asks to make a function with this code, and `made` speaks only of those of `F`.
So the laws stay false together for a module that would have this code; no text of a module gives it: `tree` is for what is compiled from a syntax tree that a program made, and empty in the codes of a text. -/
theorem not_listed {F : List Code} {g : U} {B : Loading → World → Prop} (L : Loads F g B) {I : Loading} {n : Nm} (hash : n.h = hashOf (key n)) (none_ : I.names n.s = some .unbound) {w : World} (h : B I w) : odd g n ∉ F :=
  knot L.made L.holds L.ask_ (fun I n r w a b c => let ⟨t, _, k⟩ := L.write_ I n .unbound (.func r) w a b rfl nofun c; ⟨t, k⟩) hash none_ h
/-! That code is one of many: a code that has no tree, and in its body a `def` whose code has one, will do. So what keeps the proof away from a module is that **no code in it, nested ones included, has a tree**. -/
open Classical in
/-- Wherever a code keeps a program of the world (`dig` finds what `bury` put), one such code is none of `P`. -/
theorem knot_any {P : Code → Prop} {g : U} {B : Loading → World → Prop}
    (made : ∀ I fd w, P fd.code → B I w → B (I.func (act (mkU fd) w).1 fd) (act (mkU fd) w).2)
    (holds : ∀ I r fd w, I.funcs r = some fd → B I w → (rdFunc r w).val = fd)
    (ask_ : ∀ I n v w, n.h = hashOf (key n) → I.names n.s = some v → B I w → (dictStr g n.h n.s w).val = v)
    (write_ : ∀ I (n : Nm) r w, n.h = hashOf (key n) → I.names n.s = some .unbound → B I w → ∃ t, B (I.name n.s (.func r)) t)
    (bury : BaseIO Value → Code) (dig : Code → Option (BaseIO Value)) (found : ∀ f, dig (bury f) = some f)
    {I : Loading} {n : Nm} (hash : n.h = hashOf (key n)) (none_ : I.names n.s = some .unbound) {w : World} (h : B I w) : ∃ f, ¬P (bury f) := by
  let run (t : World) : Value := match dig (read g n t).code with | some T => (T t).val | none => .none
  let f : BaseIO Value := fun t => .mk (if run t = .none then .bool true else .none) t
  refine ⟨f, fun p => ?_⟩
  let fd : FuncData := { (default : FuncData) with code := bury f }
  obtain ⟨t, h2⟩ := write_ _ n (act (mkU fd) w).1 _ hash (by exact none_) (made I fd w p h)
  have e : read g n t = fd := by
    unfold read
    rw [ask_ _ n (.func (act (mkU fd) w).1) t hash (by simp [Loading.name]) h2]
    exact holds _ (act (mkU fd) w).1 fd t (by simp [Loading.name, Loading.func]) h2
  have r : run t = if run t = Value.none then Value.bool true else Value.none := by
    conv => lhs; simp only [run, e, fd, found]
  by_cases k : run t = Value.none
  · rw [ite_eq_left k, k] at r; cases r
  · rw [ite_eq_right k] at r; exact k r
/-- A code (no tree) with an inner `def` whose code has the tree. -/
def inner (f : BaseIO Value) : Code := .mk default (.pure (.mk #[.assign #[] (.fn (.mk { (default : CodeInfo) with origin := some { tree := some f } } (.pure default) .none) #[] #[] none)] #[] false)) .none
def digInner (c : Code) : Option (BaseIO Value) := match c.body with | .mk ss _ _ => match ss[0]? with | some (S.assign _ (E.fn c _ _ _)) => c.info.origin.bind (·.tree) | _ => none
theorem nested {F : List Code} {g : U} {B : Loading → World → Prop} (L : Loads F g B) {I : Loading} {n : Nm} (hash : n.h = hashOf (key n)) (none_ : I.names n.s = some .unbound) {w : World} (h : B I w) :
    ∃ c, c.info.origin.bind (·.tree) = none ∧ c ∉ F :=
  let ⟨f, no⟩ := knot_any L.made L.holds L.ask_ (fun I n r w a b c => let ⟨t, _, k⟩ := L.write_ I n .unbound (.func r) w a b rfl nofun c; ⟨t, k⟩) inner digInner (fun _ => rfl) hash none_ h
  ⟨inner f, rfl, no⟩
/-- A code without a tree is not the odd one. -/
theorem plain_ok {g : U} {n : Nm} {c : Code} (h : c.info.origin.bind (·.tree) = none) : c ≠ odd g n := by rintro rfl; cases h
/-- **What the model does not say**: its steps are any steps, not those that a code runs. So it takes a list with that code too, of which the laws of the interpreter are false (`not_listed`). It shows that the form of the laws brings no contradiction, for no list. -/
example (K : Tools) (g : U) (n : Nm) (cells : Nat → U) (apart : ∀ i j, cells i = cells j → i = j) (keep : Model.Lists [odd g n] → World) (one : ∀ a b, keep a = keep b → a = b) :=
  Model.items K [odd g n] cells apart keep one
/-- info: 'CantorTest.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nested
/-- info: 'CantorTest.every_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms every_code
/-- info: 'CantorTest.not_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_listed

/-! ### The memory of the models

`Model.items` gives the laws in any type where its memories (`Model.Lists F`) find room. By the same argument a memory that holds functions of the world finds no room in `World`. This one is made of `U`, numbers, texts, `Value`, `Alias` and `Stored F`, and of maps from `U` and from texts to these: none holds a function, so that how many there are does not hang on how many worlds there are. -/
open Lean Meta CarriesTest in
/-- info: ["", "", ""] -/
#guard_msgs in #eval show MetaM _ from do
  let codes ← mkAppOptM ``List.nil #[mkConst ``Code]
  return (← [mkApp (mkConst ``Model.Stored) codes, mkConst ``LeanPython.VM.Alias, mkConst ``Value].mapM fun t => return "; ".intercalate (← search t).faults.toList)
/-- The functions as they are would not do. -/
theorem no_room {W : Type} (keep : (W → Bool) → W) (one : ∀ a b, keep a = keep b → a = b) : False := by
  let out (w : W) : Bool := open Classical in if h : ∃ f, keep f = w then !(Classical.choose h) w else true
  have h : ∃ f, keep f = keep out := ⟨out, rfl⟩
  have e : Classical.choose h = out := one _ _ (Classical.choose_spec h)
  have : out (keep out) = !out (keep out) := by
    conv => lhs; simp only [out]; rw [dite_eq_left h, e]
  cases k : out (keep out) <;> simp [k] at this

/-! ### A program that waits in a cell

`Any.Hosts.wait_` puts a program, a function of the world, in a new cell, and `taken_is` says that it is there. It is said of the programs of `X.hosts`, a predicate that whoever uses the theorem gives: **it cannot be all of them**, nor "all that hold nothing whose end runs code". The program here holds nothing at all. Where the theorem is used, `X.hosts` is asked of the one program that is run. -/
open Classical in
/-- **The program that reads the one which waits in the cell of its frame's globals, and does something else than it does.** -/
noncomputable def oddStep (fr : Frame) : BaseIO Value := fun w => .mk (if ∃ b, (takeBody fr.globals w).val = some b ∧ ∃ t, view (b fr) w = .ok .none t then .bool true else .none) w
noncomputable def oddProgram (fr : Frame) : M Value := liftM (oddStep fr)
open Classical in
theorem odd_gives (fr : Frame) (w : World) : view (oddProgram fr) w = .ok (if ∃ b, (takeBody fr.globals w).val = some b ∧ ∃ t, view (b fr) w = .ok .none t then .bool true else .none) w := view_lift (oddStep fr) w
theorem not_hosted {X : Facts} {A : Life → World → Prop} (H : Hosts X A) (any : Frame) {L : Life} {w : World} (h : A L w) : ¬X.hosts oddProgram := fun p => by
  let c := (act (mkU (some oddProgram)) w).1
  let t := (act (mkU (some oddProgram)) w).2
  have is : (takeBody c t).val = some oddProgram := H.taken_is _ c oddProgram t rfl (H.wait_ L oddProgram w p h)
  let fr : Frame := { any with globals := c }
  have gives := odd_gives fr t
  by_cases k : ∃ b, (takeBody fr.globals t).val = some b ∧ ∃ u, view (b fr) t = .ok .none u
  · rw [ite_eq_left k] at gives
    obtain ⟨b, e, u, r⟩ := k
    obtain rfl : oddProgram = b := Option.some.inj (is.symm.trans e)
    rw [gives] at r; cases r
  · rw [ite_eq_right k] at gives; exact k ⟨_, is, t, gives⟩
/-- info: 'CantorTest.not_hosted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_hosted

/-! ### Every law of the kernel

Of each field of each bundle of laws of `VM/Kernel*.lean`: the variables that it binds by "for all" and whose type holds a function of the world. Such a law is a fault where it puts any of these in the memory and another law reads it back. A new one must be looked at, and its reason written. -/
open Lean Meta CarriesTest in
partial def bound (memo : IO.Ref (Array (Expr × Bool))) (e : Expr) : MetaM (Array Name) := do
  let enter (n : Name) (d b : Expr) (all : Bool) : MetaM (Array Name) := do
    let mut out ← bound memo d
    -- what a run is told of is no content of a cell: the laws that say what it has to do with one are looked at
    let told := [``Life, ``Stock, ``Loading, ``Desk, ``Facts].any d.isConstOf || d.isFVar || (← withTransparency .all (whnf d)) == (← withTransparency .all (whnf (mkConst ``World)))
    if all && !told && !d.isSort && !(← isProp d) && !d.getForallBody.isProp then
      let holds ← match (← memo.get).find? (·.1 == d) with
        | some x => pure x.2
        | none => let r := !(← search d true).faults.isEmpty; memo.modify (·.push (d, r)); pure r
      if holds then out := out.push (d.getAppFn.constName?.getD `function).componentsRev.head!
    return out ++ (← withLocalDeclD n d fun x => bound memo (b.instantiate1 x))
  match e with
  | .forallE n d b _ => enter n d b true
  | .lam n d b _ => enter n d b false
  | .letE _ t v b _ => return (← bound memo t) ++ (← bound memo v) ++ (← bound memo (b.instantiate1 v))
  | .app f a => return (← bound memo f) ++ (← bound memo a)
  | .mdata _ e | .proj _ _ e => bound memo e
  | _ => return #[]
open Lean Meta in
def laws : MetaM (Nat × Array String) := do
  let env ← getEnv
  let memo ← IO.mkRef #[]
  let mut n := 0
  let mut all := #[]
  for (c, i) in env.constants.toList do
    let .inductInfo i := i | continue
    unless (`LeanPython.VM.Kernel).isPrefixOf c && isStructure env c && i.type.getForallBody.isProp do continue
    n := n + 1
    for f in getStructureFields env c do
      let some p := getProjFnForField? env c f | continue
      let p ← getConstInfo p
      let out ← forallBoundedTelescope p.type (some (i.numParams + 1)) fun _ b => bound memo b
      unless out.isEmpty do all := all.push s!"{(c.replacePrefix `LeanPython.VM.Kernel .anonymous)}.{f}: {out.toList.eraseDups}"
  return (n, all.qsort (· < ·))
/-!
- **`Any.Loads.made`, `.holds`, `.new_`**: the fault, and its repair: `made` asks that the code be in the list `F`.
- **`Any.Hosts.wait_`, `.taken_is`, `.taken_`**: of the programs of `X.hosts` only (`not_hosted`).
- `FuncData` elsewhere, `NFn`: of the functions that `X.funcs`, `X.records` or `L.host` say, which are given before any world; no law puts another in the memory. `Any.Hosts.native_` puts the function `hosted c`, which has nothing of its own but a handle.
The models of `Ground`, `Hosts`, `Writes` and the others keep functions of the world (`Model.Store`), as those of the import did: for these bundles, that they hold together is shown on another type than `World`, and what follows is what speaks for them there.
- `Frame`: of the frames that `L.frames` has. They come from `Any.Core.hosted`, made of values, of handles and of a code of `X.funcs`, or of `hostCode`, which adds a handle; `enter` puts one of these in `curFrame`, `trace` in a traceback.
- `CallLaws`: each is a theorem from `Ground` (`call_laws`), so that it asks nothing that the lines above do not say; `opens` is `Core.open_`, a frame with the code of a function of `X.funcs`.
- `Any.CallLaws`: the same, of any machine (`given_real`). `Any.Promises`: it is no hypothesis (`promises_real`), and a `Frame` stands there as the one that a step is given.
- `Any.Seen`, `Cells`, `Unmoved`: the answers in one world, of a frame, a function or a record that is given; `opens` and `fresh` as in `CallLaws`.
- `Code` in `Any.Core.hosted`: one of these codes (`Loaned`).
- `Base.Reads.read`: a cell of any type, which is a handle.

What is read above is read by a person, not proved: the search says where to look. It sees the bundles; it does not see a hypothesis that a theorem states by itself, nor a law that would take a function out of `Life` without a name for it. -/
/--
info: 161 bundles
Any.CallLaws.built: [Frame]
Any.CallLaws.built_keeps: [Frame]
Any.CallLaws.dropped: [Frame]
Any.CallLaws.enter: [Frame]
Any.CallLaws.forget: [Frame]
Any.CallLaws.glob: [Frame]
Any.CallLaws.glob_keeps: [Frame]
Any.CallLaws.leave: [Frame]
Any.CallLaws.opens: [FuncData]
Any.CallLaws.plain: [Frame]
Any.CallLaws.record: [NFn]
Any.CallLaws.usual: [FuncData]
Any.CallLaws.var: [Frame]
Any.Core.body: [Frame]
Any.Core.built: [Frame]
Any.Core.built_keeps: [Frame]
Any.Core.calls: [Frame]
Any.Core.classes: [NFn]
Any.Core.enter: [Frame]
Any.Core.forget: [Frame]
Any.Core.glob: [Frame]
Any.Core.glob_keeps: [Frame]
Any.Core.grows: [Frame]
Any.Core.hosted: [FuncData, Code]
Any.Core.keeping: [NFn]
Any.Core.locals: [Frame]
Any.Core.record: [NFn]
Any.Core.size: [Frame]
Any.Core.unhost: [Frame]
Any.Core.usual: [FuncData]
Any.Ground.back: [Frame]
Any.Ground.dropped: [Frame]
Any.Ground.leave: [Frame]
Any.Ground.mark: [Frame]
Any.Ground.settled: [Frame]
Any.Ground.trace: [Frame]
Any.Hosts.current_is: [Frame]
Any.Hosts.native_is: [NFn]
Any.Hosts.taken_: [Frame, function]
Any.Hosts.taken_is: [Frame, function]
Any.Hosts.wait_: [Frame, function]
Any.LeavesOut.data: [FuncData]
Any.LeavesOut.plain: [FuncData]
Any.LeavesOut.short: [FuncData]
Any.Loads.holds: [FuncData]
Any.Loads.made: [FuncData]
Any.Loads.new_: [FuncData]
Any.Promises.dropped: [Frame]
Any.Promises.enter: [Frame]
Any.Promises.leave: [Frame]
Any.Runtime.handles: [Frame]
Any.Runtime.leaves: [Frame]
Any.Runtime.thrown: [Frame]
Any.Runtime.unwinds: [Frame]
Any.Seen.built: [Frame]
Any.Seen.clean: [Frame]
Any.Seen.fresh: [FuncData]
Any.Seen.glob: [Frame]
Any.Seen.opens: [FuncData]
Any.Seen.plain: [Frame]
Any.Seen.record: [NFn]
Any.Seen.usual: [FuncData]
Any.Seen.var: [Frame]
Any.Stands.code_is: [FuncData]
Base.Reads.read: [Cell]
CallLaws.built: [Frame]
CallLaws.built_keeps: [Frame]
CallLaws.dropped: [Frame]
CallLaws.enter: [Frame]
CallLaws.forget: [Frame]
CallLaws.glob: [Frame]
CallLaws.glob_keeps: [Frame]
CallLaws.leave: [Frame]
CallLaws.opens: [FuncData]
CallLaws.plain: [Frame]
CallLaws.record: [NFn]
CallLaws.usual: [FuncData]
CallLaws.var: [Frame]
Cells.record: [NFn]
Unmoved.dropped: [Frame]
Unmoved.frameObj: [Frame]
Unmoved.var: [Frame]
-/
#guard_msgs in #eval show Lean.Meta.MetaM Unit from do let (n, all) ← laws; IO.println s!"{n} bundles"; for s in all do IO.println s
-- All the files of the kernel are looked at.
/-- info: [] -/
#guard_msgs in #eval show Lean.Elab.Command.CommandElabM _ from do
  let here := (← Lean.getEnv).header.moduleNames
  let files ← System.FilePath.readDir "LeanPython/VM"
  return (files.filterMap fun f => if f.fileName.startsWith "Kernel" && f.fileName.endsWith ".lean" then some (`LeanPython.VM ++ (f.fileName.dropEnd 5).toString.toName) else none).filter (!here.contains ·) |>.toList
end CantorTest
