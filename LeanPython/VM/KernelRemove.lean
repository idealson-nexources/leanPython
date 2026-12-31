/- `xs.remove(x)`: the first item that is equal to `x` leaves the list, or a new `ValueError` and nothing is written. The function that `Containers.lean` registers, then the statement and whole calls. After `KernelMethod.lean`; nothing of
the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelMethod
import LeanPython.VM.KernelModule
import LeanPython.VM.KernelDisplay
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.VM.Containers
open Lean Elab Term in
local elab "registered " name:str i:num : term => registeredArg name.getString i.getNat
/-- `list.remove`, as it is registered. -/
def listTakeOut : Value → Array Value → M Value := registered "remove" 3
def removeSig : String := registered "remove" 2
theorem signed_remove : Signed removeSig 1 1 := .of (by decide)
theorem listTakeOut_eq (r : U) (a : Array Value) (w : World) : view (listTakeOut (.list r) a) w = view (removeFrom r a[0]! 0) w := rfl

/-- `v` and `x` are compared without a call: two texts, two integers, two `bytes`, two floats of which one is a number, `None` twice, a text and an integer. For others, `==` is asked of `eqv`, of which the kernel knows nothing. -/
def Told2 (v x : Value) : Prop := keyEqFast v x ≠ none
/-- The place of the first item that is equal to `x`. -/
def firstOf (l : Array Value) (x : Value) : Option Nat := l.findIdx? fun v => keyEqFast v x == some true

theorem does_itemIs {P : World → Prop} {v x : Value} (c : Told2 v x) : Does P (removeFrom.itemIs v x) (keyEqFast v x == some true) P := by
  intro w pw
  unfold removeFrom.itemIs
  cases h : keyEqFast v x with
  | none => exact absurd h c
  | some t => exact ⟨w, by cases t <;> simp [view_pure], pw⟩

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {d : Nat} {r : U} {x : Value}
include G

/-- An item that is not equal is passed. -/
theorem remove_past (is : s.isList r) {i : Nat} (lt : i < (s.lists r).size) (no : Does (Any.Told A s F d) (removeFrom.itemIs (s.lists r)[i]! x) false (Any.Told A s F d)) (w : World) (h : Any.Told A s F d w) :
    ∃ t, Any.Told A s F d t ∧ view (removeFrom r x i) w = view (removeFrom r x (i + 1)) t := by
  have reads := says_of (rdList r) w (s.lists r) (by obtain ⟨_, a, _⟩ := h; exact G.holds _ r w is a)
  have again : Keeps (Any.Told A s F d) (rdList r) := Any.held_keeps fun L => G.holds_keeps L r
  obtain ⟨t, run, ht⟩ := no _ (again _ h)
  have at_ : (s.lists r)[i]? = some (s.lists r)[i]! := by simp [lt]
  refine ⟨t, ht, ?_⟩
  rw [removeFrom.eq_def]
  simp only [view_bind, reads, End.next, at_, run, Bool.false_eq_true, ↓reduceIte]
theorem remove_until (is : s.isList r) (n : Nat) (le : n ≤ (s.lists r).size) (no : ∀ j < n, Does (Any.Told A s F d) (removeFrom.itemIs (s.lists r)[j]! x) false (Any.Told A s F d)) :
    ∀ w, Any.Told A s F d w → ∃ t, Any.Told A s F d t ∧ view (removeFrom r x 0) w = view (removeFrom r x n) t := by
  induction n with
  | zero => exact fun w h => ⟨w, h, rfl⟩
  | succ n ih =>
    intro w h
    obtain ⟨t, ht, eq⟩ := ih (by omega) (fun j lt => no j (by omega)) w h
    obtain ⟨u, hu, eq'⟩ := remove_past G is (by omega) (no n (by omega)) t ht
    exact ⟨u, hu, eq.trans eq'⟩

/-- **`remove`, whatever `==` is**, as long as each comparison gives its answer and leaves what is told: the first item for which it says yes leaves the list, and those behind it are one place nearer. -/
theorem does_removeFrom (H : Cuts X A) (is : s.isList r) {k : Nat} (lt : k < (s.lists r).size) (no : ∀ j < k, Does (Any.Told A s F d) (removeFrom.itemIs (s.lists r)[j]! x) false (Any.Told A s F d))
    (yes : Does (Any.Told A s F d) (removeFrom.itemIs (s.lists r)[k]! x) true (Any.Told A s F d)) (item : X.quiet s.isList s.isDict (s.lists r)[k]!) :
    Does (Any.Told A s F d) (removeFrom r x 0) .none (Any.Told A (s.cut r k) F d) := by
  intro w hw
  obtain ⟨w1, h1, eq⟩ := remove_until G is k (by omega) no w hw
  have reads (w : World) (h : Any.Told A s F d w) := says_of (rdList r) w (s.lists r) (by obtain ⟨_, a, _⟩ := h; exact G.holds _ r w is a)
  have again : Keeps (Any.Told A s F d) (rdList r) := Any.held_keeps fun L => G.holds_keeps L r
  obtain ⟨w2, run, h2⟩ := yes _ (again _ h1)
  have at_ : (s.lists r)[k]? = some (s.lists r)[k]! := by simp [lt]
  have h3 := again _ h2
  have self : ({ s with lists := s.lists.at r (s.lists r) } : Stock) = s := by rw [Heap.at_self]
  have h4 : Any.Told A (s.cut r k) F d (after (cutItem r (s.lists r).size k) (after (rdList r) w2)) := (told_pops G H (F := F) (d := d) is).cut lt item (by rw [self]; exact h3)
  refine ⟨_, ?_, told_ends G (s := s.cut r k) (v := (s.lists r)[k]!) item _ h4⟩
  rw [eq, removeFrom.eq_def]
  simp only [view_bind, reads _ h1, End.next, at_, run, ↓reduceIte, reads _ h2, Option.getD_some]
  rw [show view (liftM ((r.ref (Array Value)).modify _) : M Unit) _ = _ from view_lift (cutItem r (s.lists r).size k) _]
  simp only [view_lift (letEnd _), view_pure]
/-- **No item is equal: a new `ValueError`**, and the memory is as it was. -/
theorem out_removeFrom (is : s.isList r) (no : ∀ j < (s.lists r).size, Does (Any.Told A s F d) (removeFrom.itemIs (s.lists r)[j]! x) false (Any.Told A s F d)) {ve : U} (error : excT "ValueError" = .cls ve) (more : 0 < s.left) :
    Raised (Any.Told A s F d) (removeFrom r x 0) fun e t => Thrown (fun s => Any.Told A s F d) s ve #[mkText "list.remove(x): x not in list"] e t := by
  intro w hw
  obtain ⟨w1, h1, eq⟩ := remove_until G is _ (Nat.le_refl _) no w hw
  have reads := says_of (rdList r) w1 (s.lists r) (by obtain ⟨_, a, _⟩ := h1; exact G.holds _ r w1 is a)
  obtain ⟨u, run, new⟩ := told_throw G (α := Value) more ve (Any.one_fit (.small (light_text "list.remove(x): x not in list"))) _ (Any.held_keeps (fun L => G.holds_keeps L r) _ h1)
  refine ⟨u, ?_, new⟩
  rw [eq, removeFrom.eq_def]
  simp only [view_bind, reads, End.next, show (s.lists r)[(s.lists r).size]? = none by simp]
  rw [valueError, raise, error]; exact run

/-- **`list.remove`** where the items are compared without a call: which item leaves is a calculation. -/
theorem told_list_remove (H : Cuts X A) (is : s.isList r) {args : Array Value} (cmp : ∀ v ∈ s.lists r, Told2 v args[0]!) {k : Nat} (place : firstOf (s.lists r) args[0]! = some k) (item : X.quiet s.isList s.isDict (s.lists r)[k]!) :
    Does (Any.Told A s F d) (listTakeOut (.list r) args) .none (Any.Told A (s.cut r k) F d) := by
  obtain ⟨lt, yes, no⟩ := Array.findIdx?_eq_some_iff_getElem.1 place
  have c (j : Nat) (h : j < (s.lists r).size) := does_itemIs (P := Any.Told A s F d) (cmp _ (Array.getElem_mem h))
  exact does_removeFrom G H is lt (fun j h => by have := c j (by omega); rw [getElem!_pos _ j (by omega)]; rwa [Bool.eq_false_iff.2 (no j h)] at this) (by have := c k lt; rw [getElem!_pos _ k lt]; rwa [yes] at this) item
theorem told_list_unremoved (is : s.isList r) {args : Array Value} (cmp : ∀ v ∈ s.lists r, Told2 v args[0]!) (place : firstOf (s.lists r) args[0]! = none) {ve : U} (error : excT "ValueError" = .cls ve) (more : 0 < s.left) :
    Raised (Any.Told A s F d) (listTakeOut (.list r) args) fun e t => Thrown (fun s => Any.Told A s F d) s ve #[mkText "list.remove(x): x not in list"] e t := by
  refine out_removeFrom G is (fun j h => ?_) error more
  have := does_itemIs (P := Any.Told A s F d) (cmp _ (Array.getElem_mem h))
  rw [getElem!_pos _ j h]
  rwa [show (keyEqFast (s.lists r)[j] args[0]! == some true) = false from Bool.eq_false_iff.2 (by simpa using Array.findIdx?_eq_none_iff.1 place _ (Array.getElem_mem h))] at this
end

-- ------------------------------------------------------------
-- `xs.remove(x)` as a statement, from the call
-- ------------------------------------------------------------

/-- `def drop(xs, x): xs.remove(x); return xs`. -/
def dropCode (remove : Nm) (p q q1 q2 q3 : Nat) (n0 n1 : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.expr (.meth p q (.loc 0 n0 q1) remove #[.loc 1 n1 q2]), .ret (.loc 0 n0 q3)] lines susp

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (H : Cuts X A) (K : Holds A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G H K
/-- **`drop(xs, x)`, from its call.** With an item that is equal to `x`: `xs` itself, without the first such item. With none: a new `ValueError`, and the memory as it was. -/
theorem drop_call {f xs ve c c' : U} {fd : FuncData} {remove : Nm} {x : Value} {p q q1 q2 q3 : Nat} {n0 n1 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 2)
    (slots : 1 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = dropCode remove p q q1 q2 q3 n0 n1 lines susp) (M : X.ListMethod remove removeSig listTakeOut c c') (S : Signed removeSig 1 1) (other : (remove.h != appendH) = true)
    (lx : s.isList xs) (fx : X.quiet s.isList s.isDict x) (real : x ≠ .unbound) (cmp : ∀ v ∈ s.lists xs, Told2 v x) (items : ∀ v ∈ s.lists xs, X.quiet s.isList s.isDict v) (error : excT "ValueError" = .cls ve)
    (bad : firstOf (s.lists xs) x = none → 2 ≤ s.left ∧ X.mild ve) :
    match firstOf (s.lists xs) x with
    | some k => Does (Any.Told A s F d) (callFunc f #[.list xs, x] #[]) (.list xs) (Any.Told A (s.cut xs k) F d)
    | none => Raised (Any.Told A s F d) (callFunc f #[.list xs, x] #[]) fun e u => Thrown (fun s => Any.Told A s F d) (s.less 1) ve #[mkText "list.remove(x): x not in list"] e u := by
  have R := runtime_of G
  have calls (fr : Frame) (s : Stock) : Calls fr (Any.Told A s (opened F fr (Vars.of #[.list xs, x])) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr _))
  have var (fr : Frame) (fc : fr.code = fd.code) (s : Stock) {m p : Nat} {nm : String} (lt : m < 2) (real : Vars.of #[.list xs, x] m ≠ .unbound) := does_loc (n := nm) (p := p)
    (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of #[.list xs, x]) (i := m) (by rw [fc]; omega) real
  have each (fr : Frame) (fc : fr.code = fd.code) : ∀ w, Any.Told A s (opened F fr (Vars.of #[.list xs, x])) (d + 1) w → ∃ t, Runs fr (#[.loc 1 n1 q2] : Array LeanPython.VM.E).toList w [x] t ∧ Any.Told A s (opened F fr (Vars.of #[.list xs, x])) (d + 1) t :=
    fun w h => by obtain ⟨t, run, ht⟩ := var fr fc s (m := 1) (p := q2) (nm := n1) (by omega) real w h; exact ⟨t, .cons run (.nil _), ht⟩
  have at0 : (([x].toArray ++ Array.replicate (1 - [x].length) Value.unbound)[0]!) = x := by simp
  cases place : firstOf (s.lists xs) x with
  | none =>
    obtain ⟨more, mild⟩ := bad place
    refine told_goes R (o := none) (t := s) fn usual (Any.two_fit (.list lx) fx) room (fun _ => ⟨more, mild⟩) fun fr _ fc _ _ => ⟨Vars.of #[.list xs, x], ?_⟩
    rw [fc, code]
    have one := told_method_err G K (p := p) (q := q) M S other (by simp) (by simp) (calls fr s) (var fr fc s (m := 0) (p := q1) (nm := n0) (by omega) nofun) (each fr fc)
      (told_list_unremoved G lx (by rw [at0]; exact cmp) (by rw [at0]; exact place) error (by omega))
    intro w hw
    have st := (calls fr s).toStill
    obtain ⟨t, run, bt⟩ := one _ (st.pos_keeps lines[0]! _ (st.quiet_keeps _ hw))
    refine ⟨t, body_err fr _ lines susp 0 (by simp) w _ t nofun (says_of attending _ _ (st.quiet _ hw)) ?_, bt⟩
    show view (execB fr (.expr (.meth p q (.loc 0 n0 q1) remove #[.loc 1 n1 q2]))) _ = _
    rw [execB.eq_def]
    simp only [view_bind, eval_quick fr (e := .meth p q (.loc 0 n0 q1) remove #[.loc 1 n1 q2]) (by intro _ _ _ h; cases h), run, End.next]
  | some k =>
    have lt : k < (s.lists xs).size := (Array.findIdx?_eq_some_iff_getElem.1 place).1
    refine told_goes R (o := some _) (ve := f) (given := #[]) fn usual (Any.two_fit (.list lx) fx) room nofun fun fr _ fc _ _ => ⟨Vars.of #[.list xs, x], ?_⟩
    rw [fc, code]
    have one := told_method G K (p := p) (q := q) M S other (by simp) (by simp) (calls fr s) (var fr fc s (m := 0) (p := q1) (nm := n0) (by omega) nofun) (each fr fc)
      (told_list_remove G H lx (by rw [at0]; exact cmp) (by rw [at0]; exact place) (items _ (by rw [getElem!_pos _ k lt]; exact Array.getElem_mem _)))
    have after_ := calls fr (s.cut xs k)
    exact does_body (by simp) (calls fr s).toStill nofun
      (does_expr (by rw [eval_quick fr (by intro _ _ _ h; cases h)]; exact one) (told_ends G (.small rfl)) (fun w h => (hailed_quiet (after_.quiet w h)).1) (fun w h => by rw [(hailed_quiet (after_.quiet w h)).2]; exact after_.quiet_keeps w h))
      (does_return (by simp) rfl after_.toStill after_.toStill (var fr fc (s.cut xs k) (m := 0) (by omega) nofun))
end
end LeanPython.VM.Kernel
