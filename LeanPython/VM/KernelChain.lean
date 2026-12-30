/- `a < b < c`: each operand once, from left to right, and none that stands behind the first comparison that says no. After `KernelText.lean` and `KernelMethod.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelText
import LeanPython.VM.KernelMethod
import LeanPython.VM.KernelDisplay
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (CmpOp)

/-- What the loop of a chain does with one comparison: `x` is the operand before it. -/
private abbrev chainStep (fr : Frame) (p : Nat) (c : CmpOp × LeanPython.VM.E) (s : Option Value × Value × Value) : M (ForInStep (Option Value × Value × Value)) := do
  let y ← eval fr c.2
  setPos p
  let r ← compareOp c.1 s.2.1 y
  if !(← truthy r) then pure (.done (some r, s.2.1, r)) else pure (.yield (none, y, r))
private theorem chain_eq (fr : Frame) (p : Nat) (a : LeanPython.VM.E) (rest : List (CmpOp × LeanPython.VM.E)) (many : rest.length ≠ 1) :
    evalRare fr (.cmp p a rest.toArray) = (do let x ← eval fr a; let s ← forIn rest (none, x, .bool true) (chainStep fr p); match s.1 with | some r => pure r | none => pure s.2.2) := by
  rw [evalRare.eq_def]
  simp only [List.forIn_toArray, List.size_toArray, many, ↓reduceDIte]
  refine congrArg _ (funext fun x => ?_)
  refine congr (congrArg _ ?_) (funext fun s => ?_)
  · rfl
  · rcases s with ⟨_ | _, _, _⟩ <;> rfl

/-- **The comparisons that stand behind an operand whose value is `x`**, from the worlds of `A` to those of `C`. `o`: the answer, or `none` for an exception, of which `E` tells. What is behind an answer `False`, or behind an exception, does not run: nothing is asked of it. -/
inductive Chain (fr : Frame) (p : Nat) (E : Value → World → Prop) : Value → List (CmpOp × LeanPython.VM.E) → Option Bool → (World → Prop) → (World → Prop) → Prop
  | nil {x : Value} {A : World → Prop} : Chain fr p E x [] (some true) A A
  | go {x y : Value} {op : CmpOp} {b : LeanPython.VM.E} {rest : List (CmpOp × LeanPython.VM.E)} {o : Option Bool} {A B C D : World → Prop} (one : Does A (eval fr b) y B) (pos : Keeps B (setPos p)) (yes : Does B (compareOp op x y) (.bool true) C)
      (more : Chain fr p E y rest o C D) : Chain fr p E x ((op, b) :: rest) o A D
  | stop {x y : Value} {op : CmpOp} {b : LeanPython.VM.E} {rest : List (CmpOp × LeanPython.VM.E)} {A B C : World → Prop} (one : Does A (eval fr b) y B) (pos : Keeps B (setPos p)) (no : Does B (compareOp op x y) (.bool false) C) :
      Chain fr p E x ((op, b) :: rest) (some false) A C
  | operand {x : Value} {op : CmpOp} {b : LeanPython.VM.E} {rest : List (CmpOp × LeanPython.VM.E)} {A C : World → Prop} (raises : Raised A (eval fr b) E) : Chain fr p E x ((op, b) :: rest) none A C
  | compare {x y : Value} {op : CmpOp} {b : LeanPython.VM.E} {rest : List (CmpOp × LeanPython.VM.E)} {A B C : World → Prop} (one : Does A (eval fr b) y B) (pos : Keeps B (setPos p)) (raises : Raised B (compareOp op x y) E) :
      Chain fr p E x ((op, b) :: rest) none A C

section
variable {fr : Frame} {p : Nat} {E : Value → World → Prop} {A B C : World → Prop} {a : LeanPython.VM.E} {x : Value} {rest : List (CmpOp × LeanPython.VM.E)} {o : Option Bool}
/-- What the loop comes to. -/
private def Looped (fr : Frame) (p : Nat) (E : Value → World → Prop) (C : World → Prop) (x : Value) (rest : List (CmpOp × LeanPython.VM.E)) (w : World) : Option Bool → Prop
  | some t => ∃ s u, view (forIn rest (none, x, .bool true) (chainStep fr p)) w = .ok s u ∧ s.1.getD s.2.2 = .bool t ∧ C u
  | none => ∃ u, view (forIn rest (none, x, .bool true) (chainStep fr p)) w = .err u ∧ E (raised u) (after takeErr u)
private theorem chain_loop (c : Chain fr p E x rest o A C) : ∀ w, A w → Looped fr p E C x rest w o := by
  induction c with
  | @nil x A => exact fun w h => ⟨(none, x, .bool true), w, by simp only [List.forIn_nil, view_pure], rfl, h⟩
  | @go x y op b rest o A B C D one pos yes more ih =>
    intro w aw
    obtain ⟨t, r1, bt⟩ := one w aw; obtain ⟨u, r2, cu⟩ := yes _ (pos _ bt)
    have eq : view (forIn ((op, b) :: rest) (none, x, .bool true) (chainStep fr p)) w = view (forIn rest (none, y, .bool true) (chainStep fr p)) u := by
      rw [List.forIn_cons]
      simp only [view_bind, chainStep, r1, End.next, view_lift (setPos p), r2, truthy, view_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have := ih u cu
    cases o <;> (unfold Looped at this ⊢; rw [eq]; exact this)
  | @stop x _ _ _ _ _ _ _ one pos no =>
    intro w aw
    obtain ⟨t, r1, bt⟩ := one w aw; obtain ⟨u, r2, cu⟩ := no _ (pos _ bt)
    exact ⟨(some (.bool false), x, .bool false), u, by simp only [List.forIn_cons, chainStep, view_bind, r1, End.next, view_lift (setPos p), r2, truthy, view_pure, Bool.not_false, ↓reduceIte], rfl, cu⟩
  | operand raises =>
    intro w aw
    obtain ⟨u, r1, bt⟩ := raises w aw
    exact ⟨u, by simp only [List.forIn_cons, chainStep, view_bind, r1, End.next], bt⟩
  | compare one pos raises =>
    intro w aw
    obtain ⟨t, r1, bt⟩ := one w aw; obtain ⟨u, r2, cu⟩ := raises _ (pos _ bt)
    exact ⟨u, by simp only [List.forIn_cons, chainStep, view_bind, r1, End.next, view_lift (setPos p), r2], cu⟩

/-- `a op b op c …` has two comparisons at least: one alone goes another way (`does_cmp_int`, `does_value_bool`, `does_value_text`). -/
theorem goes_chain_rare (many : rest.length ≠ 1) (first : Does A (eval fr a) x B) (c : Chain fr p E x rest o B C) : Goes A (evalRare fr (.cmp p a rest.toArray)) (o.map .bool) C E := by
  rw [chain_eq fr p a rest many]
  cases o with
  | some t =>
    intro w aw
    obtain ⟨u, r1, bu⟩ := first w aw; obtain ⟨s, z, r2, is, cz⟩ := (chain_loop c u bu : Looped fr p E C x rest u (some t))
    refine ⟨z, ?_, cz⟩
    simp only [view_bind, r1, End.next, r2]
    rcases s with ⟨r | r, y, q⟩ <;> simp only [Option.getD_some, Option.getD_none] at is <;> subst is <;> simp only [view_pure]
  | none =>
    intro w aw
    obtain ⟨u, r1, bu⟩ := first w aw; obtain ⟨z, r2, cz⟩ := (chain_loop c u bu : Looped fr p E C x rest u none)
    exact ⟨z, by simp only [view_bind, r1, End.next, r2], cz⟩
/-- **`a op b op c …` as a value.** -/
theorem goes_chain (many : rest.length ≠ 1) (first : Does A (eval fr a) x B) (c : Chain fr p E x rest o B C) : Goes A (quick evalB fr (.cmp p a rest.toArray)) (o.map .bool) C E := by
  have : quick evalB fr (.cmp p a rest.toArray) = evalRare fr (.cmp p a rest.toArray) := by
    show evalB fr _ = _
    rw [evalB.eq_def]; simp only [List.size_toArray, many, ↓reduceDIte]
  rw [this]; exact goes_chain_rare many first c
/-- The first operand raises. -/
theorem raised_chain (many : rest.length ≠ 1) (first : Raised A (eval fr a) E) : Raised A (quick evalB fr (.cmp p a rest.toArray)) E := by
  intro w aw; obtain ⟨u, r, cu⟩ := first w aw
  refine ⟨u, ?_, cu⟩
  show view (evalB fr _) w = _
  rw [evalB.eq_def]; simp only [List.size_toArray, many, ↓reduceDIte]
  rw [chain_eq fr p a rest many]; simp only [view_bind, r, End.next]
/-- **As a condition**, under `if`, `while`, `not`, `and`. -/
theorem goes_chain_cond (many : rest.length ≠ 1) (first : Does A (eval fr a) x B) (c : Chain fr p E x rest o B C) : Goes A (evalCond fr (.cmp p a rest.toArray)) o C E := by
  have all := goes_chain_rare many first c
  have : evalCond fr (.cmp p a rest.toArray) = (evalRare fr (.cmp p a rest.toArray) >>= truthy) := by
    rw [evalCond.eq_def]; simp only [List.size_toArray, many, ↓reduceDIte]
  rw [this]
  cases o with
  | some t => intro w aw; obtain ⟨u, r, cu⟩ := all w aw; exact ⟨u, by simp only [view_bind, r, End.next, truthy, view_pure], cu⟩
  | none => intro w aw; obtain ⟨u, r, cu⟩ := all w aw; exact ⟨u, by simp only [view_bind, r, End.next], cu⟩
end

/-- One comparison of a chain, for integers and bools, and for two texts. -/
theorem does_compare_whole {P : World → Prop} {op : CmpOp} {a b : Value} (six : ordered op = true) (ha : whole? a = true) (hb : whole? b = true) : Does P (compareOp op a b) (.bool (intTest op (intOf a) (intOf b))) P :=
  fun w h => ⟨w, compareOp_whole six ha hb w, h⟩
theorem does_compare_text {P : World → Prop} {op : CmpOp} (two : op = .eq ∨ op = .notEq) {a b : Value} {x y : String} (ha : a.text? = some x) (hb : b.text? = some y) : Does P (compareOp op a b) (.bool (textTest op x y)) P :=
  fun w h => ⟨w, compareOp_text two ha hb w, h⟩

-- ------------------------------------------------------------
-- Whole calls
-- ------------------------------------------------------------

/-- A list of integers, the last one first. -/
def stackOf (l : List Int) : Array Value := (l.reverse.map Value.int).toArray
/-- The memory where the list `r` is `stackOf l`. -/
noncomputable def Stock.stack (s : Stock) (r : U) (l : List Int) : Stock := { s with lists := s.lists.at r (stackOf l) }
theorem stackOf_cons (x : Int) (l : List Int) : stackOf (x :: l) = (stackOf l).push (.int x) := by simp [stackOf]
theorem cut_stack (s : Stock) (r : U) (x : Int) (l : List Int) : ((s.stack r (x :: l)).cut r ((stackOf (x :: l)).size - 1)) = s.stack r l := by
  have same : (s.lists.at r (stackOf (x :: l))) r = stackOf (x :: l) := Heap.at_same ..
  have cut : (stackOf (x :: l)).eraseIdxIfInBounds ((stackOf (x :: l)).size - 1) = stackOf l := by
    rw [stackOf_cons]; simp [Array.eraseIdxIfInBounds, Array.eraseIdx_eq_take_drop_succ, Array.push]
  simp only [Stock.cut, Stock.stack, same, cut, Heap.at_at]

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G
/-- `def between(a, b, c): return a < b < c`, with any two of the six comparisons. -/
def betweenCode (op1 op2 : CmpOp) (p q1 q2 q3 : Nat) (n1 n2 n3 : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.cmp p (.loc 0 n1 q1) #[(op1, .loc 1 n2 q2), (op2, .loc 2 n3 q3)])] lines susp
/-- **`between(a, b, c)`, from its call, for integers and bools**: both comparisons say yes. -/
theorem between_call {f : U} {fd : FuncData} {op1 op2 : CmpOp} {a b c : Value} {p q1 q2 q3 : Nat} {n1 n2 n3 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3) (slots : 2 < fd.code.info.slotNames.size)
    (room : d < X.limit) (code : fd.code.body = betweenCode op1 op2 p q1 q2 q3 n1 n2 n3 lines susp) (six1 : ordered op1 = true) (six2 : ordered op2 = true) (ha : whole? a = true) (hb : whole? b = true) (hc : whole? c = true) :
    Does (Any.Told A s F d) (callFunc f #[a, b, c] #[]) (.bool (intTest op1 (intOf a) (intOf b) && intTest op2 (intOf b) (intOf c))) (Any.Told A s F d) := by
  have R := runtime_of G
  have lit {v : Value} (h : whole? v = true) : light v = true := by cases v <;> first | rfl | cases h
  have real {v : Value} (h : whole? v = true) : v ≠ .unbound := by rintro rfl; cases h
  refine told_goes R (o := some _) (t := s) (ve := f) (given := #[]) fn usual (Any.three_fit (.small (lit ha)) (.small (lit hb)) (.small (lit hc))) room nofun fun fr _ fc _ _ => ⟨Vars.of #[a, b, c], ?_⟩
  have C : Calls fr (Any.Told A s (opened F fr (Vars.of #[a, b, c])) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr _))
  have var {m p : Nat} {nm : String} (lt : m < 3) (r : Vars.of #[a, b, c] m ≠ .unbound) := does_loc_eval (n := nm) (p := p) (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of #[a, b, c]) (i := m) (by rw [fc]; omega) r
  rw [fc, code]
  refine does_return (by simp) rfl C.toStill C.toStill (goes_chain (E := fun _ _ => False) (o := some _) (rest := [(op1, .loc 1 n2 q2), (op2, .loc 2 n3 q3)]) (by simp) (var (m := 0) (by omega) (real ha)) ?_)
  have one := does_compare_whole (P := Any.Told A s (opened F fr (Vars.of #[a, b, c])) (d + 1)) six1 ha hb
  have two := does_compare_whole (P := Any.Told A s (opened F fr (Vars.of #[a, b, c])) (d + 1)) six2 hb hc
  cases h1 : intTest op1 (intOf a) (intOf b) <;> rw [h1] at one
  · exact .stop (var (m := 1) (by omega) (real hb)) (C.pos_keeps p) one
  · refine .go (var (m := 1) (by omega) (real hb)) (C.pos_keeps p) one ?_
    cases h2 : intTest op2 (intOf b) (intOf c) <;> rw [h2] at two
    · exact .stop (var (m := 2) (by omega) (real hc)) (C.pos_keeps p) two
    · exact .go (var (m := 2) (by omega) (real hc)) (C.pos_keeps p) two .nil

variable (H : Cuts X A) (K : Holds A)
include H K
/-- `xs.pop()` on such a list: the last integer, or the error. -/
theorem pop_stack {fr : Frame} {xs err c c' : U} {pop : Nm} {p q q1 : Nat} {n0 : String} (fc : 0 < fr.code.info.slotNames.size) (M : X.ListMethod pop popSig listPop c c') (S : Signed popSig 0 1) (other : (pop.h != appendH) = true)
    (lx : s.isList xs) (error : excT "IndexError" = .cls err) (more : 0 < s.left) (l : List Int) :
    Goes (Any.Told A (s.stack xs l) (opened F fr (Vars.of #[.list xs])) (d + 1)) (eval fr (.meth p q (.loc 0 n0 q1) pop #[])) (l.head?.map .int) (Any.Told A (s.stack xs l.tail) (opened F fr (Vars.of #[.list xs])) (d + 1))
      fun e u => Thrown (fun s => Any.Told A s (opened F fr (Vars.of #[.list xs])) (d + 1)) (s.stack xs []) err #[mkText "pop from empty list"] e u := by
  have R := runtime_of G
  rw [eval_quick fr (by intro _ _ _ h; cases h)]
  have C (s : Stock) : Calls fr (Any.Told A s (opened F fr (Vars.of #[.list xs])) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr _))
  have var (s : Stock) := does_loc (n := n0) (p := q1) (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of #[.list xs]) (i := 0) fc nofun
  have none_ : PopAt ((([] : List Value).toArray ++ Array.replicate (1 - ([] : List Value).length) Value.unbound)[0]!) (-1) := .last
  have same (l : List Int) : (s.stack xs l).lists xs = stackOf l := Heap.at_same ..
  cases l with
  | nil =>
    have := told_unpopped G H (s := s.stack xs []) (F := opened F fr (Vars.of #[.list xs])) (d := d + 1) error more lx none_ (by rw [same]; rfl)
    rw [ite_eq_left (by rw [same]; rfl)] at this
    exact told_method_err G K M S other (by simp) (by simp) (C _) (var _) (fun w h => ⟨w, .nil _, h⟩) this
  | cons x l =>
    have size : (stackOf (x :: l)).size = l.length + 1 := by simp [stackOf]
    have item : ((s.stack xs (x :: l)).lists xs)[(stackOf (x :: l)).size - 1]! = .int x := by rw [same, stackOf_cons]; simp
    have := told_pop G H (s := s.stack xs (x :: l)) (F := opened F fr (Vars.of #[.list xs])) (d := d + 1) lx none_ (k := (stackOf (x :: l)).size - 1) (by rw [same]; unfold spot; simp; omega) (by rw [item]; exact .small rfl)
    rw [item, cut_stack] at this
    exact told_method G K M S other (by simp) (by simp) (C _) (var _) (fun w h => ⟨w, .nil _, h⟩) this

/-- `def rising(xs): return xs.pop() < xs.pop() < xs.pop()`. -/
def risingCode (pop : Nm) (p a1 a2 a3 b1 b2 b3 c1 c2 c3 : Nat) (n0 : String) (lines : Array Nat) (susp : Bool) : Block :=
  .mk #[.ret (.cmp p (.meth a1 a2 (.loc 0 n0 a3) pop #[]) #[(.lt, .meth b1 b2 (.loc 0 n0 b3) pop #[]), (.lt, .meth c1 c2 (.loc 0 n0 c3) pop #[])])] lines susp
/-- What it comes to: the answer, or `none` for the `IndexError`, and what is left of the list. **The third integer leaves the list only if the first comparison says yes.** -/
def rising : List Int → Option Bool × List Int
  | x :: y :: l => if x < y then (match l with | z :: l => (some (y < z), l) | [] => (none, [])) else (some false, l)
  | _ => (none, [])
/-- **`rising(xs)`, from its call.** -/
theorem rising_call {f xs err c c' : U} {fd : FuncData} {pop : Nm} {p a1 a2 a3 b1 b2 b3 c1 c2 c3 : Nat} {n0 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 1) (slots : 0 < fd.code.info.slotNames.size)
    (room : d < X.limit) (code : fd.code.body = risingCode pop p a1 a2 a3 b1 b2 b3 c1 c2 c3 n0 lines susp) (M : X.ListMethod pop popSig listPop c c') (S : Signed popSig 0 1) (other : (pop.h != appendH) = true)
    (lx : s.isList xs) (error : excT "IndexError" = .cls err) (more : 2 ≤ s.left) (mild : X.mild err) (l : List Int) (is : s.lists xs = stackOf l) :
    Goes (Any.Told A s F d) (callFunc f #[.list xs] #[]) ((rising l).1.map .bool) (Any.Told A (s.stack xs (rising l).2) F d)
      fun e u => Thrown (fun s => Any.Told A s F d) ((s.stack xs []).less 1) err #[mkText "pop from empty list"] e u := by
  have R := runtime_of G
  have start : s.stack xs l = s := by unfold Stock.stack; rw [← is, Heap.at_self]
  have C (fr : Frame) (s : Stock) : Calls fr (Any.Told A s (opened F fr (Vars.of #[.list xs])) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr _))
  have pops (fr : Frame) (fc : fr.code = fd.code) (p q q1 : Nat) := pop_stack G H K (s := s) (F := F) (d := d) (fr := fr) (p := p) (q := q) (q1 := q1) (n0 := n0) (by rw [fc]; exact slots) M S other lx error (by omega)
  have less {x y : Int} {b : Bool} (h : decide (x < y) = b) {P : World → Prop} : Does P (compareOp .lt (.int x) (.int y)) (.bool b) P := h ▸ does_compare_whole (op := .lt) rfl rfl rfl
  have value (fr : Frame) (fc : fr.code = fd.code) : Goes (Any.Told A (s.stack xs l) (opened F fr (Vars.of #[.list xs])) (d + 1))
      (quick evalB fr (.cmp p (.meth a1 a2 (.loc 0 n0 a3) pop #[]) #[(.lt, .meth b1 b2 (.loc 0 n0 b3) pop #[]), (.lt, .meth c1 c2 (.loc 0 n0 c3) pop #[])])) ((rising l).1.map .bool)
      (Any.Told A (s.stack xs (rising l).2) (opened F fr (Vars.of #[.list xs])) (d + 1)) fun e u => Thrown (fun s => Any.Told A s (opened F fr (Vars.of #[.list xs])) (d + 1)) (s.stack xs []) err #[mkText "pop from empty list"] e u := by
    match l with
    | [] => exact raised_chain (rest := [_, _]) (by simp) (pops fr fc _ _ _ [])
    | [x] => exact goes_chain (rest := [_, _]) (o := none) (by simp) (pops fr fc _ _ _ [x]) (.operand (pops fr fc _ _ _ []))
    | x :: y :: l =>
      have one := pops fr fc a1 a2 a3 (x :: y :: l)
      have two := pops fr fc b1 b2 b3 (y :: l)
      cases h : decide (x < y) with
      | false =>
        have e : rising (x :: y :: l) = (some false, l) := by simp only [rising, ite_eq_right (of_decide_eq_false h)]
        rw [e]; exact goes_chain (rest := [_, _]) (o := some false) (by simp) one (.stop two ((C fr _).pos_keeps p) (less h))
      | true =>
        match l with
        | [] =>
          have e : rising [x, y] = (none, []) := by simp only [rising, ite_eq_left (of_decide_eq_true h)]
          rw [e]; exact goes_chain (rest := [_, _]) (o := none) (by simp) one (.go two ((C fr _).pos_keeps p) (less h) (.operand (pops fr fc _ _ _ [])))
        | z :: l =>
          have e : rising (x :: y :: z :: l) = (some (decide (y < z)), l) := by simp only [rising, ite_eq_left (of_decide_eq_true h)]
          have three := pops fr fc c1 c2 c3 (z :: l)
          rw [e]; refine goes_chain (rest := [_, _]) (o := some _) (by simp) one (.go two ((C fr _).pos_keeps p) (less h) ?_)
          cases h2 : decide (y < z) with
          | false => exact .stop three ((C fr _).pos_keeps p) (less h2)
          | true => exact .go three ((C fr _).pos_keeps p) (less h2) .nil
  have gone : (rising l).1 = none → (rising l).2 = [] := by unfold rising; (repeat' split) <;> simp
  have enter := told_goes R (f := f) (args := #[.list xs]) (s := s.stack xs l) (F := F) (d := d) (o := (rising l).1.map .bool) (t := s.stack xs (rising l).2) (ve := err) (given := #[mkText "pop from empty list"]) fn usual (Any.one_fit (.list lx)) room (fun _ => ⟨more, mild⟩)
    fun fr _ fc _ _ => ⟨Vars.of #[.list xs], by
      rw [fc, code]
      have v := value fr fc
      cases h : (rising l).1 with
      | some b => rw [h] at v; exact does_return (by simp) rfl (C fr _).toStill (C fr _).toStill v
      | none => rw [h] at v; rw [gone h]; exact raised_return (by simp) rfl (C fr _).toStill v⟩
  rw [start] at enter
  cases h : (rising l).1 with
  | some b => rw [h] at enter; exact enter
  | none => rw [h, gone h] at enter; exact enter
end
end LeanPython.VM.Kernel
