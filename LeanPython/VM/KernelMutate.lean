/- Several writes in one statement, and writes that read first: `a[i], b[j] = x, y` (all the values, then the targets from left to right), `xs[i] += v`; a target that raises, and what those before it wrote; a list seen through another name.
After `KernelListSet.lean` and `KernelDisplay.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelListSet
import LeanPython.VM.KernelDisplay
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp)

-- ------------------------------------------------------------
-- Several targets
-- ------------------------------------------------------------

/-- **The targets from left to right**, each with its value, each in the memory that the one before leaves. -/
inductive Targets (fr : Frame) : List (T × Value) → (World → Prop) → (World → Prop) → Prop where
  | nil {A : World → Prop} : Targets fr [] A A
  | cons {A B C : World → Prop} {t : T} {v : Value} {l : List (T × Value)} (one : Does A (assign fr t v) () B) (more : Targets fr l B C) : Targets fr ((t, v) :: l) A C

section
variable {fr : Frame} {A B C : World → Prop}

private theorem all_step {ts : Array T} {xs : Array Value} {i : Nat} {t : T} {v : Value} {l1 : List T} {l2 : List Value} (e1 : ts.toList.drop i = t :: l1) (e2 : xs.toList.drop i = v :: l2) (w : World) :
    view (assignAll fr ts xs i) w = (view (assign fr t v) w).next .err (fun _ u => view (assignAll fr ts xs (i + 1)) u) ∧ ts.toList.drop (i + 1) = l1 ∧ xs.toList.drop (i + 1) = l2 := by
  have g1 : ts.toList[i]? = some t := by rw [← List.head?_drop, e1]; rfl
  have g2 : xs.toList[i]? = some v := by rw [← List.head?_drop, e2]; rfl
  have lt : i < ts.size := by have := (List.getElem?_eq_some_iff.1 g1).1; simpa using this
  have a1 : ts[i] = t := by simpa [lt] using g1
  have a2 : xs[i]! = v := by rw [getElem!_def]; simp only [Array.getElem?_toList] at g2; rw [g2]
  refine ⟨?_, by rw [← List.tail_drop, e1]; rfl, by rw [← List.tail_drop, e2]; rfl⟩
  rw [assignAll.eq_def]
  simp only [lt, ↓reduceDIte, a1, a2, view_bind]
theorem does_targets {l : List (T × Value)} (fills : Targets fr l A C) : ∀ {ts : Array T} {xs : Array Value} {i : Nat}, ts.toList.drop i = l.map (·.1) → xs.toList.drop i = l.map (·.2) → Does A (assignAll fr ts xs i) () C := by
  induction fills with
  | nil =>
    intro ts xs i e1 _ w aw
    refine ⟨w, ?_, aw⟩
    have : ¬i < ts.size := by have := List.drop_eq_nil_iff.1 e1; simpa using this
    rw [assignAll.eq_def]; simp only [this, ↓reduceDIte, view_pure]
  | cons one _ ih =>
    intro ts xs i e1 e2 w aw
    obtain ⟨u, run, bu⟩ := one w aw
    obtain ⟨eq, d1, d2⟩ := all_step (fr := fr) e1 e2 w
    obtain ⟨z, rest, cz⟩ := (show Does _ _ _ _ from ih d1 d2) u bu
    exact ⟨z, by rw [eq, run]; simp only [End.next]; rw [rest], cz⟩
/-- **A target that raises**: those before it are written, those behind it are not. -/
theorem raised_targets {l rest : List (T × Value)} {t : T} {v : Value} {X : Value → World → Prop} (fills : Targets fr l A B) (bad : Raised B (assign fr t v) X) :
    ∀ {ts : Array T} {xs : Array Value} {i : Nat}, ts.toList.drop i = (l ++ (t, v) :: rest).map (·.1) → xs.toList.drop i = (l ++ (t, v) :: rest).map (·.2) → Raised A (assignAll fr ts xs i) X := by
  induction fills with
  | nil =>
    intro ts xs i e1 e2 w aw
    obtain ⟨u, stop, xu⟩ := bad w aw
    exact ⟨u, by rw [(all_step (fr := fr) e1 e2 w).1, stop]; rfl, xu⟩
  | cons one _ ih =>
    intro ts xs i e1 e2 w aw
    obtain ⟨u, run, bu⟩ := one w aw
    obtain ⟨eq, d1, d2⟩ := all_step (fr := fr) e1 e2 w
    obtain ⟨z, stop, xz⟩ := (show Raised _ _ _ from ih bad d1 d2) u bu
    exact ⟨z, by rw [eq, run]; simp only [End.next]; rw [stop], xz⟩

/-- **`t1, …, tn = e1, …, en`**: the values from left to right, **all of them before the first write**, then the targets. No tuple is made. -/
theorem assign_many_eq {q : Nat} {ts : Array T} {es : Array LeanPython.VM.E} {vs : List Value} (still : Still fr A) (same : es.size = ts.size) (plain : ∀ e ∈ es, e.starred = false)
    (vals : ∀ w, A w → ∃ t, Runs fr es.toList w vs t ∧ B t) (pos : Keeps B (setPos q)) (w : World) (aw : A w) :
    ∃ t, B t ∧ view (execB fr (.assign #[.seq q ts none] (.tuple es))) w = (view (assignAll fr ts vs.toArray 0) t).next .err fun _ u => .ok .next u := by
  obtain ⟨t, runs, bt⟩ := vals _ (still.quiet_keeps _ aw)
  refine ⟨_, pos _ bt, ?_⟩
  have args := args_ok runs 0 (Array.mkEmpty es.size) rfl
  have stars (f : LeanPython.VM.E → Bool) (no : ∀ e, e.starred = false → f e = false) : es.any f 0 ts.size = false := by
    rw [← same, Array.any_eq_false]; intro i h; rw [no _ (plain _ (Array.getElem_mem h))]; decide
  rw [same] at args
  rw [execB.eq_def]
  simp only [List.size_toArray, List.length_singleton, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero]
  simp only [view_bind, says_of attending _ _ (still.quiet _ aw), End.next, same, BEq.rfl, Bool.not_false, Bool.and_true]
  rw [stars _ (by intro e h; cases e <;> first | rfl | cases h)]
  simp only [Bool.not_false, Bool.and_true, ↓reduceIte, view_bind, args, End.next, view_lift (setPos q)]
  simp [view_pure]
theorem does_assign_many {q : Nat} {ts : Array T} {es : Array LeanPython.VM.E} {vs : List Value} (still : Still fr A) (same : es.size = ts.size) (plain : ∀ e ∈ es, e.starred = false)
    (vals : ∀ w, A w → ∃ t, Runs fr es.toList w vs t ∧ B t) (pos : Keeps B (setPos q)) (count : vs.length = ts.size) (fills : Targets fr (ts.toList.zip vs) B C) :
    Does A (execB fr (.assign #[.seq q ts none] (.tuple es))) .next C := by
  intro w aw
  obtain ⟨t, bt, eq⟩ := assign_many_eq still same plain vals pos w aw
  obtain ⟨u, run, cu⟩ := does_targets fills (ts := ts) (xs := vs.toArray) (i := 0) (by simp [List.map_fst_zip, count]) (by simp [List.map_snd_zip, count]) t bt
  exact ⟨u, by rw [eq, run]; rfl, cu⟩
theorem raised_assign_many {q : Nat} {ts : Array T} {es : Array LeanPython.VM.E} {vs : List Value} {l rest : List (T × Value)} {t : T} {v : Value} {C : World → Prop} {X : Value → World → Prop} (still : Still fr A) (same : es.size = ts.size)
    (plain : ∀ e ∈ es, e.starred = false) (vals : ∀ w, A w → ∃ t, Runs fr es.toList w vs t ∧ B t) (pos : Keeps B (setPos q)) (count : vs.length = ts.size) (split_ : ts.toList.zip vs = l ++ (t, v) :: rest)
    (fills : Targets fr l B C) (bad : Raised C (assign fr t v) X) : Raised A (execB fr (.assign #[.seq q ts none] (.tuple es))) X := by
  intro w aw
  obtain ⟨u, bu, eq⟩ := assign_many_eq still same plain vals pos w aw
  obtain ⟨z, stop, xz⟩ := raised_targets fills bad (ts := ts) (xs := vs.toArray) (i := 0) (rest := rest) (by rw [← split_]; simp [List.map_fst_zip, count]) (by rw [← split_]; simp [List.map_snd_zip, count]) u bu
  exact ⟨z, by rw [eq, stop]; rfl, xz⟩

/-- `o[ie]` as a target: `o`, then `ie`, **when its turn comes**, then `setitem`. -/
theorem target_at_eq {D : World → Prop} {p : Nat} {o ie : LeanPython.VM.E} {x j v : Value} (obj : Does A (quick evalB fr o) x C) (index : Does C (quick evalB fr ie) j D) (pos : Keeps D (setPos p)) (w : World) (aw : A w) :
    ∃ t, D t ∧ view (assign fr (.sub p o ie) v) w = view (setitem x j v) t := by
  obtain ⟨t2, two, c2⟩ := obj _ aw
  obtain ⟨t3, three, d3⟩ := index _ c2
  exact ⟨_, pos _ d3, by rw [assign.eq_def]; simp only [view_bind, two, three, End.next, view_lift (setPos p)]⟩

-- ------------------------------------------------------------
-- `o[ie] op= ex`
-- ------------------------------------------------------------

/-- `xs[i]`, once the two values are there. -/
theorem does_getitem_list {r : U} {l : Array Value} {i : Int} {k : Nat} (holds : ∀ w, A w → (rdList r w).val = l) (keeps : Keeps A (rdList r)) (at_ : spot i l.size = some k) : Does A (getitem (.list r) (.int i)) l[k]! A := by
  intro w aw
  refine ⟨_, ?_, keeps _ aw⟩
  rw [getitem.eq_def]
  simp only [needIdx, view_bind, view_pure, End.next, view_lift (rdList r), holds _ aw, normIdx_some _ at_]

/-- **`o[ie] op= ex`**: `o` and `ie` **once**, the item, then `ex`, the operator, then the write. -/
theorem does_aug_at {D D' H : World → Prop} {p q : Nat} {op : BinOp} {o ie ex : LeanPython.VM.E} {x j a b c : Value} (place : Keeps A curPos.get) (pos : ∀ p, Keeps D (setPos p)) (more : Keeps D (oneMore x)) (over : ∀ v, Keeps D (held v))
    (obj : Does A (quick evalB fr o) x C) (index : Does C (quick evalB fr ie) j D) (read : Does D (getitem x j) a D) (val : Does D (quick evalB fr ex) b D') (pos' : ∀ p, Keeps D' (setPos p))
    (combine : Does D' (augment op a b) c H) (pos'' : ∀ p, Keeps H (setPos p)) {K : World → Prop} (write : Does H (setitem x j c) () K) : Does A (execB fr (.aug (.sub q o ie) op ex p)) .next K := by
  intro w aw
  obtain ⟨t1, one, c1⟩ := obj _ (place _ aw)
  obtain ⟨t2, two, d2⟩ := index _ c1
  obtain ⟨t3, three, d3⟩ := read _ (more _ (pos q _ d2))
  obtain ⟨t4, four, d4⟩ := val _ (over (oneMore x (after (setPos q) t2)).val _ d3)
  obtain ⟨t5, five, d5⟩ := combine _ (pos' (curPos.get w).val _ d4)
  obtain ⟨t6, six, d6⟩ := write _ (pos'' p _ d5)
  refine ⟨t6, ?_, d6⟩
  rw [execB.eq_def]; simp only; rw [execRare.eq_def]
  simp only [view_bind, view_lift curPos.get, End.next, one, two, view_lift (setPos _), view_lift (oneMore _), three, view_lift (held _), four, five, six, view_pure]
/-- **The item is not there**: nothing is evaluated after it, nothing is written. -/
theorem raised_aug_at {D : World → Prop} {p q : Nat} {op : BinOp} {o ie ex : LeanPython.VM.E} {x j : Value} {X : Value → World → Prop} (place : Keeps A curPos.get) (pos : ∀ p, Keeps D (setPos p)) (more : Keeps D (oneMore x))
    (obj : Does A (quick evalB fr o) x C) (index : Does C (quick evalB fr ie) j D) (bad : Raised D (getitem x j) X) : Raised A (execB fr (.aug (.sub q o ie) op ex p)) X := by
  intro w aw
  obtain ⟨t1, one, c1⟩ := obj _ (place _ aw)
  obtain ⟨t2, two, d2⟩ := index _ c1
  obtain ⟨t3, three, d3⟩ := bad _ (more _ (pos q _ d2))
  refine ⟨t3, ?_, d3⟩
  rw [execB.eq_def]; simp only; rw [execRare.eq_def]
  simp only [view_bind, view_lift curPos.get, End.next, one, two, view_lift (setPos _), view_lift (oneMore _), three]
end

-- ------------------------------------------------------------
-- In the memory that is told
-- ------------------------------------------------------------

theorem Stock.put_size (s : Stock) (r q : U) (k : Nat) (v : Value) : ((s.put r k v).lists q).size = (s.lists q).size := by
  by_cases e : q = r
  · subst e; rw [Stock.put_same]; simp
  · rw [Stock.put_other _ _ _ e]
open Classical in
/-- What stands after the write is `v`, or what stood in some list at the same place. -/
theorem Stock.put_get (s : Stock) (r q : U) {k : Nat} (n : Nat) (v : Value) (lt : k < (s.lists r).size) : ((s.put r k v).lists q)[n]! = if q = r ∧ n = k then v else (s.lists q)[n]! := by
  rw [getElem!_def, Stock.put_at _ _ _ _ _ lt]
  by_cases c : q = r ∧ n = k
  · simp only [c, and_self, ↓reduceIte]
  · simp only [c, ↓reduceIte]; rw [getElem!_def]
private theorem there_ {l : Array Value} {i : Int} {k : Nat} (at_ : spot i l.size = some k) : l[k]? = some l[k]! := by rw [getElem!_def, Array.getElem?_eq_getElem (spot_lt at_)]

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {d : Nat} {fr : Frame}
include G
/-- `o[ie]` where the list is told. -/
theorem told_at {B : World → Prop} {p k : Nat} {o ie : LeanPython.VM.E} {r : U} {i : Int} (is : s.isList r) (obj : Does B (quick evalB fr o) (.list r) (Any.Told A s F d)) (sub : Does (Any.Told A s F d) (quick evalB fr ie) (.int i) (Any.Told A s F d))
    (at_ : spot i (s.lists r).size = some k) : Does B (quick evalB fr (.sub p o ie)) (s.lists r)[k]! (Any.Told A s F d) :=
  have k1 : Keeps (Any.Told A s F d) (rdList r) := Any.held_keeps fun L => G.holds_keeps L r
  have k2 : Keeps (Any.Told A s F d) (setPos p) := Any.held_keeps fun L => G.pos L p
  does_at (l := s.lists r) obj sub (fun w ⟨_, a, _⟩ => G.holds _ r w is a) k1 k2 at_ (there_ at_)
variable (H : Writes X A)
include H
/-- **A target `o[ie]`** in its turn. -/
theorem told_target {B : World → Prop} {p k : Nat} {o ie : LeanPython.VM.E} {r : U} {j v : Value} {i : Int} (is : s.isList r) (obj : Does B (quick evalB fr o) (.list r) (Any.Told A s F d)) (sub : Does (Any.Told A s F d) (quick evalB fr ie) j (Any.Told A s F d))
    (one : isSlice j = false) (index : Does (Any.Told A s F d) (needIdx j "list") i (Any.Told A s F d)) (at_ : spot i (s.lists r).size = some k) (old : X.quiet s.isList s.isDict (s.lists r)[k]!) (fits : X.quiet s.isList s.isDict v) :
    Does B (assign fr (.sub p o ie) v) () (Any.Told A (s.put r k v) F d) := by
  intro w bw
  have pos : Keeps (Any.Told A s F d) (setPos p) := Any.held_keeps fun L => G.pos L p
  obtain ⟨t, h, eq⟩ := target_at_eq (v := v) obj sub pos w bw
  obtain ⟨u, run, hu⟩ := told_setitem G H is one index at_ old fits t h
  exact ⟨u, eq.trans run, hu⟩
theorem told_target_far {B : World → Prop} {p : Nat} {o ie : LeanPython.VM.E} {r err : U} {j v : Value} {i : Int} (error : excT "IndexError" = .cls err) (more : 0 < s.left) (is : s.isList r) (obj : Does B (quick evalB fr o) (.list r) (Any.Told A s F d))
    (sub : Does (Any.Told A s F d) (quick evalB fr ie) j (Any.Told A s F d)) (one : isSlice j = false) (index : Does (Any.Told A s F d) (needIdx j "list") i (Any.Told A s F d)) (at_ : spot i (s.lists r).size = none) :
    Raised B (assign fr (.sub p o ie) v) fun e t => Thrown (fun s => Any.Told A s F d) s err #[mkText (farText i)] e t := by
  intro w bw
  have pos : Keeps (Any.Told A s F d) (setPos p) := Any.held_keeps fun L => G.pos L p
  obtain ⟨t, h, eq⟩ := target_at_eq (v := v) obj sub pos w bw
  obtain ⟨u, run, hu⟩ := told_far G H error more is one index at_ t h
  exact ⟨u, eq.trans run, hu⟩
/-- **`o[ie] op= ex`** on integers: read, computed and written at one place, of the list that `o` gave **before** `ex`. -/
theorem told_aug {p q k : Nat} {op : BinOp} (three : threeOps op = true) {o ie ex : LeanPython.VM.E} {r : U} {i a b : Int} (is : s.isList r) (obj : Does (Any.Told A s F d) (quick evalB fr o) (.list r) (Any.Told A s F d))
    (sub : Does (Any.Told A s F d) (quick evalB fr ie) (.int i) (Any.Told A s F d)) (at_ : spot i (s.lists r).size = some k) (item : (s.lists r)[k]! = .int a) (val : Does (Any.Told A s F d) (quick evalB fr ex) (.int b) (Any.Told A s F d)) :
    Does (Any.Told A s F d) (execB fr (.aug (.sub q o ie) op ex p)) .next (Any.Told A (s.put r k (.int (intArith op a b))) F d) := by
  have pos (p : Nat) : Keeps (Any.Told A s F d) (setPos p) := Any.held_keeps fun L => G.pos L p
  have place : Keeps (Any.Told A s F d) curPos.get := Any.held_keeps fun L => G.read L _
  have more : Keeps (Any.Told A s F d) (oneMore (.list r)) := Any.held_keeps fun L => G.more_keeps L _
  have over (v : Value) : Keeps (Any.Told A s F d) (held v) := Any.held_keeps fun L => G.held_keeps L v
  have again : Keeps (Any.Told A s F d) (rdList r) := Any.held_keeps fun L => G.holds_keeps L r
  have read : Does (Any.Told A s F d) (getitem (.list r) (.int i)) (.int a) (Any.Told A s F d) := by
    have := does_getitem_list (A := Any.Told A s F d) (l := s.lists r) (fun w ⟨_, a, _⟩ => G.holds _ r w is a) again at_
    rw [item] at this; exact this
  have sum : Does (Any.Told A s F d) (augment op (.int a) (.int b)) (.int (intArith op a b)) (Any.Told A s F d) := fun w h => ⟨w, augment_int op a b w three, h⟩
  exact does_aug_at place pos more over obj sub read val pos sum pos (told_setitem G H is rfl (index_int i) at_ (by rw [item]; exact .small rfl) (.small rfl))
end

-- ------------------------------------------------------------
-- Whole calls
-- ------------------------------------------------------------

/-- `def cross(xs, ys, i, j): xs[i], ys[j] = ys[j], xs[i]; return xs`. -/
def crossCode (q p1 p2 p3 p4 : Nat) (at_ : Nat → Nat) (n0 n1 n2 n3 : String) (lines : Array Nat) (susp : Bool) : Block :=
  .mk #[.assign #[.seq q #[.sub p1 (.loc 0 n0 (at_ 0)) (.loc 2 n2 (at_ 1)), .sub p2 (.loc 1 n1 (at_ 2)) (.loc 3 n3 (at_ 3))] none]
    (.tuple #[.sub p3 (.loc 1 n1 (at_ 4)) (.loc 3 n3 (at_ 5)), .sub p4 (.loc 0 n0 (at_ 6)) (.loc 2 n2 (at_ 7))]), .ret (.loc 0 n0 (at_ 8))] lines susp
/-- `def both(xs, ys, i, j, v): xs[i], ys[j] = v, v; return xs`. -/
def bothCode (q p1 p2 : Nat) (at_ : Nat → Nat) (n0 n1 n2 n3 n4 : String) (lines : Array Nat) (susp : Bool) : Block :=
  .mk #[.assign #[.seq q #[.sub p1 (.loc 0 n0 (at_ 0)) (.loc 2 n2 (at_ 1)), .sub p2 (.loc 1 n1 (at_ 2)) (.loc 3 n3 (at_ 3))] none] (.tuple #[.loc 4 n4 (at_ 4), .loc 4 n4 (at_ 5)]), .ret (.loc 0 n0 (at_ 6))] lines susp
/-- `def bump(xs, ys, i, v): xs[i] += v; return ys[i]`. -/
def bumpCode (p q p1 : Nat) (at_ : Nat → Nat) (n0 n1 n2 n3 : String) (lines : Array Nat) (susp : Bool) : Block :=
  .mk #[.aug (.sub q (.loc 0 n0 (at_ 0)) (.loc 2 n2 (at_ 1))) .add (.loc 3 n3 (at_ 2)) p, .ret (.sub p1 (.loc 1 n1 (at_ 3)) (.loc 2 n2 (at_ 4)))] lines susp
/-- `def watch(xs, ys, i, v): a = ys[i]; xs[i] = v; return [a, ys[i], len(ys)]`. -/
def watchCode (len : Nm) (p1 p2 p3 p4 q : Nat) (at_ : Nat → Nat) (n0 n1 n2 n3 n4 : String) (lines : Array Nat) (susp : Bool) : Block :=
  .mk #[.assign #[.loc 4] (.sub p1 (.loc 1 n1 (at_ 0)) (.loc 2 n2 (at_ 1))), .assign #[.sub p2 (.loc 0 n0 (at_ 2)) (.loc 2 n2 (at_ 3))] (.loc 3 n3 (at_ 4)),
    .ret (.list #[.loc 4 n4 (at_ 5), .sub p3 (.loc 1 n1 (at_ 6)) (.loc 2 n2 (at_ 7)), .call p4 (.glob len q) #[.loc 1 n1 (at_ 8)]])] lines susp

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (H : Writes X A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G H

/-- **`xs[i], ys[j] = ys[j], xs[i]`, from the call**: for one list or two, and any two integers that name places. Both items are read before the first write; the second target is written in the memory that the first one leaves. -/
theorem cross_call {f xs ys : U} {fd : FuncData} {i j : Int} {k n q p1 p2 p3 p4 : Nat} {at_ : Nat → Nat} {n0 n1 n2 n3 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 4)
    (slots : 3 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = crossCode q p1 p2 p3 p4 at_ n0 n1 n2 n3 lines susp) (lx : s.isList xs) (ly : s.isList ys)
    (pi : spot i (s.lists xs).size = some k) (pj : spot j (s.lists ys).size = some n) (qi : X.quiet s.isList s.isDict (s.lists xs)[k]!) (qj : X.quiet s.isList s.isDict (s.lists ys)[n]!) :
    Does (Any.Told A s F d) (callFunc f #[.list xs, .list ys, .int i, .int j] #[]) (.list xs) (Any.Told A ((s.put xs k (s.lists ys)[n]!).put ys n (s.lists xs)[k]!) F d) := by
  have R := runtime_of G
  let σ := Vars.of #[.list xs, .list ys, .int i, .int j]
  refine told_goes R (o := some (.list xs)) (ve := f) (given := #[]) fn usual (by simpa using ⟨.list lx, .list ly, .small (v := .int i) rfl, .small (v := .int j) rfl⟩) room nofun fun fr _ fc _ _ => ⟨σ, ?_⟩
  have still (s : Stock) : Still fr (Any.Told A s (opened F fr σ) (d + 1)) := (calls_iff.2 (Any.held_calls R (Any.on_ F fr _))).toStill
  have var (s : Stock) {m p : Nat} {nm : String} (lt : m < 4) (real : σ m ≠ .unbound) := does_loc (n := nm) (p := p) (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := σ) (i := m) (by rw [fc]; omega) real
  rw [fc, code]
  have r1 := told_at G (p := p3) ly (var s (m := 1) (p := at_ 4) (nm := n1) (by omega) nofun) (var s (m := 3) (p := at_ 5) (nm := n3) (by omega) nofun) pj
  have r2 := told_at G (p := p4) lx (var s (m := 0) (p := at_ 6) (nm := n0) (by omega) nofun) (var s (m := 2) (p := at_ 7) (nm := n2) (by omega) nofun) pi
  have old : X.quiet s.isList s.isDict ((s.put xs k (s.lists ys)[n]!).lists ys)[n]! := by rw [Stock.put_get _ _ _ _ _ (spot_lt pi)]; split <;> exact qj
  refine does_body (by simp) (still s) (fun e h => by cases h) (does_assign_many (B := Any.Told A s (opened F fr σ) (d + 1)) (vs := [(s.lists ys)[n]!, (s.lists xs)[k]!]) (still s) rfl (by simp [LeanPython.VM.E.starred]) (fun w h => ?_) (Any.held_keeps fun L => G.pos L q) rfl ?_)
    (does_return (by simp) rfl (still _) (still _) (var _ (m := 0) (by omega) nofun))
  · obtain ⟨t1, a, h1⟩ := r1 w h
    obtain ⟨t2, b, h2⟩ := r2 t1 h1
    exact ⟨t2, .cons a (.cons b (.nil _)), h2⟩
  · exact .cons (told_target G H lx (var s (m := 0) (by omega) nofun) (var s (m := 2) (by omega) nofun) rfl (index_int i) pi qi qj)
      (.cons (told_target G H (s := s.put xs k _) ly (var _ (m := 1) (by omega) nofun) (var _ (m := 3) (by omega) nofun) rfl (index_int j) (by rw [Stock.put_size]; exact pj) old qi) .nil)

/-- **A second target out of the list**: `xs[i], ys[j] = v, v` where `j` names no place. A new `IndexError`, **and the first write is there**. -/
theorem both_far {f xs ys err : U} {fd : FuncData} {v : Value} {i j : Int} {k q p1 p2 : Nat} {at_ : Nat → Nat} {n0 n1 n2 n3 n4 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 5)
    (slots : 4 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = bothCode q p1 p2 at_ n0 n1 n2 n3 n4 lines susp) (lx : s.isList xs) (ly : s.isList ys) (some_ : v ≠ .unbound) (fits : X.quiet s.isList s.isDict v)
    (pi : spot i (s.lists xs).size = some k) (pj : spot j (s.lists ys).size = none) (qi : X.quiet s.isList s.isDict (s.lists xs)[k]!) (error : excT "IndexError" = .cls err) (more : 2 ≤ s.left) (mild : X.mild err) :
    Raised (Any.Told A s F d) (callFunc f #[.list xs, .list ys, .int i, .int j, v] #[]) fun e u => Thrown (fun s => Any.Told A s F d) ((s.put xs k v).less 1) err #[mkText (farText j)] e u := by
  have R := runtime_of G
  let σ := Vars.of #[.list xs, .list ys, .int i, .int j, v]
  refine told_goes R (o := none) (t := s.put xs k v) fn usual (by simpa using ⟨.list lx, .list ly, .small (v := .int i) rfl, .small (v := .int j) rfl, fits⟩) room (fun _ => ⟨more, mild⟩) fun fr _ fc _ _ => ⟨σ, ?_⟩
  have still (s : Stock) : Still fr (Any.Told A s (opened F fr σ) (d + 1)) := (calls_iff.2 (Any.held_calls R (Any.on_ F fr _))).toStill
  have var (s : Stock) {m p : Nat} {nm : String} (lt : m < 5) (real : σ m ≠ .unbound) := does_loc (n := nm) (p := p) (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := σ) (i := m) (by rw [fc]; omega) real
  rw [fc, code]
  refine body_goes (o := none) (B := fun _ => False) (by simp) (still s) (fun e h => by cases h) (raised_assign_many (B := Any.Told A s (opened F fr σ) (d + 1)) (vs := [v, v]) (rest := []) (still s) rfl (by simp [LeanPython.VM.E.starred]) (fun w h => ?_) (Any.held_keeps fun L => G.pos L q) rfl rfl
    (.cons (told_target G H lx (var s (m := 0) (by omega) nofun) (var s (m := 2) (by omega) nofun) rfl (index_int i) pi qi fits) .nil)
    (told_target_far G H (s := s.put xs k v) error (show 0 < s.left by omega) ly (var _ (m := 1) (by omega) nofun) (var _ (m := 3) (by omega) nofun) rfl (index_int j) (by rw [Stock.put_size]; exact pj)))
  obtain ⟨t1, a, h1⟩ := var s (m := 4) (p := at_ 4) (nm := n4) (by omega) some_ w h
  obtain ⟨t2, b, h2⟩ := var s (m := 4) (p := at_ 5) (nm := n4) (by omega) some_ t1 h1
  exact ⟨t2, .cons a (.cons b (.nil _)), h2⟩

/-- **`xs[i] += v`, read through another name**: `bump(xs, ys, i, v)` for one list or two. -/
theorem bump_call {f xs ys : U} {fd : FuncData} {i a b : Int} {z : Value} {k n p q p1 : Nat} {at_ : Nat → Nat} {n0 n1 n2 n3 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 4)
    (slots : 3 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = bumpCode p q p1 at_ n0 n1 n2 n3 lines susp) (lx : s.isList xs) (ly : s.isList ys)
    (pi : spot i (s.lists xs).size = some k) (item : (s.lists xs)[k]! = .int a) (pj : spot i (s.lists ys).size = some n) (seen : ((s.put xs k (.int (a + b))).lists ys)[n]! = z) :
    Does (Any.Told A s F d) (callFunc f #[.list xs, .list ys, .int i, .int b] #[]) z (Any.Told A (s.put xs k (.int (a + b))) F d) := by
  have R := runtime_of G
  let σ := Vars.of #[.list xs, .list ys, .int i, .int b]
  refine told_goes R (o := some z) (ve := f) (given := #[]) fn usual (by simpa using ⟨.list lx, .list ly, .small (v := .int i) rfl, .small (v := .int b) rfl⟩) room nofun fun fr _ fc _ _ => ⟨σ, ?_⟩
  have still (s : Stock) : Still fr (Any.Told A s (opened F fr σ) (d + 1)) := (calls_iff.2 (Any.held_calls R (Any.on_ F fr _))).toStill
  have var (s : Stock) {m p : Nat} {nm : String} (lt : m < 4) (real : σ m ≠ .unbound) := does_loc (n := nm) (p := p) (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := σ) (i := m) (by rw [fc]; omega) real
  rw [fc, code]
  subst seen
  exact does_body (by simp) (still s) (fun e h => by cases h) (told_aug G H (op := .add) rfl lx (var s (m := 0) (by omega) nofun) (var s (m := 2) (by omega) nofun) pi item (var s (m := 3) (by omega) nofun))
    (does_return (by simp) rfl (still _) (still _) (told_at G (s := s.put xs k _) ly (var _ (m := 1) (by omega) nofun) (var _ (m := 2) (by omega) nofun) (by rw [Stock.put_size]; exact pj)))

omit G H in
/-- A statement of a body, then the rest. -/
theorem makes_step {P : Stock → World → Prop} {fr : Frame} {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {t : Stock} {Φ : Value → Stock → Prop} (h : i < ss.size) (still : Still fr (P s)) (other : ∀ e, ss[i] ≠ .ret e)
    (one : Does (P s) (execB fr ss[i]) .next (P t)) (rest : Makes P t (bodyFrom fr (.mk ss lines susp) (i + 1)) Φ) : Makes P s (bodyFrom fr (.mk ss lines susp) i) Φ := by
  intro w pw
  obtain ⟨u, run, pu⟩ := one _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ pw))
  obtain ⟨a, s2, z, more, h2, pz⟩ := rest u pu
  exact ⟨a, s2, z, (body_next fr ss lines susp i h w _ u other (says_of attending _ _ (still.quiet _ pw)) run).trans more, h2, pz⟩
omit G H in
/-- `return e`. -/
theorem makes_return {P : Stock → World → Prop} {fr : Frame} {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {e : LeanPython.VM.E} {Φ : Value → Stock → Prop} (h : i < ss.size) (at_ : ss[i] = .ret e) (still : ∀ s, Still fr (P s))
    (val : Makes P s (quick evalB fr e) Φ) : Makes P s (bodyFrom fr (.mk ss lines susp) i) Φ := by
  intro w pw
  obtain ⟨v, s', t, run, is, pt⟩ := val _ ((still s).pos_keeps lines[i]! _ ((still s).quiet_keeps _ pw))
  exact ⟨v, s', _, body_ret fr _ lines susp i h _ at_ w _ t _ v (says_of attending _ _ ((still s).quiet _ pw)) run (says_of attending _ _ ((still s').quiet _ pt)), is, (still s').quiet_keeps _ pt⟩

/-- **A read before a write, a read after it, and the length, in one new list**: `watch(xs, ys, i, v)` for one list or two. The first value is what stood there, whatever the names; the second is what the write through `xs` leaves in `ys`; the length
is that of before. The lists of the caller hold what the write alone gives them. -/
theorem watch_call {f xs ys : U} {fd : FuncData} {i : Int} {v : Value} {k n p1 p2 p3 p4 q : Nat} {len : Nm} {at_ : Nat → Nat} {n0 n1 n2 n3 n4 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 4)
    (slots : 4 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = watchCode len p1 p2 p3 p4 q at_ n0 n1 n2 n3 n4 lines susp) (len_ : X.Len fd.globals fd.builtins len) (lx : s.isList xs) (ly : s.isList ys) (some_ : v ≠ .unbound)
    (fits : X.quiet s.isList s.isDict v) (pi : spot i (s.lists xs).size = some k) (pj : spot i (s.lists ys).size = some n) (qi : X.quiet s.isList s.isDict (s.lists xs)[k]!) (qj : X.quiet s.isList s.isDict (s.lists ys)[n]!)
    (real : (s.lists ys)[n]! ≠ .unbound) (more : 0 < s.left) :
    Makes (fun s => Any.Told A s F d) s (callFunc f #[.list xs, .list ys, .int i, v] #[]) fun z s' =>
      ∃ r σ, z = .list r ∧ ¬s.live r ∧ s' = { (s.put xs k v).list r #[(s.lists ys)[n]!, ((s.put xs k v).lists ys)[n]!, .int (s.lists ys).size] with vars := σ } := by
  have R := runtime_of G
  refine makes_call R fn usual (by simpa using ⟨.list lx, .list ly, .small (v := .int i) rfl, fits⟩) room fun fr _ fc fg fb => ?_
  let σ0 := Vars.of #[.list xs, .list ys, .int i, v]
  let a := (s.lists ys)[n]!
  let σ := σ0.set 4 a
  let P (s : Stock) := Any.Told A s (opened F fr s.vars) (d + 1)
  have still (s : Stock) : Still fr (P s) := (calls_iff.2 (Any.held_calls R (Any.on_ F fr _))).toStill
  have slot (s : Stock) := locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))
  have var (s : Stock) {m p : Nat} {nm : String} (lt : m < 5) (real : s.vars m ≠ .unbound) : Does (P s) (quick evalB fr (.loc m nm p)) (s.vars m) (P s) :=
    does_loc (n := nm) (p := p) (slot s) (σ := s.vars) (i := m) (by rw [fc]; omega) real
  have var' (s : Stock) {m p : Nat} {nm : String} (lt : m < 5) (real : s.vars m ≠ .unbound) : Does (P s) (eval fr (.loc m nm p)) (s.vars m) (P s) :=
    does_loc_eval (n := nm) (p := p) (slot s) (σ := s.vars) (i := m) (by rw [fc]; omega) real
  rw [fc, code]
  let s0 : Stock := { s with vars := σ0 }
  let s1 : Stock := { s with vars := σ }
  let s2 : Stock := { s.put xs k v with vars := σ }
  have r1 : Does (P s0) (quick evalB fr (.sub p1 (.loc 1 n1 (at_ 0)) (.loc 2 n2 (at_ 1)))) a (P s0) := told_at G ly (var s0 (m := 1) (by omega) nofun) (var s0 (m := 2) (by omega) nofun) pj
  have set_ : Does (P s0) (setLoc fr 4 a) () (P s1) := does_setLoc (slot s0) (σ := σ0) a (by rw [fc]; exact slots) rfl qj
  refine makes_step (P := P) (t := s1) (by simp) (still s0) (fun e h => by cases h) (does_assign nofun (still s0) r1 set_) ?_
  have w1 : Does (P s1) (execB fr (.assign #[.sub p2 (.loc 0 n0 (at_ 2)) (.loc 2 n2 (at_ 3))] (.loc 3 n3 (at_ 4)))) .next (P s2) :=
    told_assign_at G H (still s1) lx (var s1 (m := 3) (by omega) some_) (var s1 (m := 0) (by omega) nofun) (var s1 (m := 2) (by omega) nofun) rfl (index_int i) pi qi fits
  refine makes_step (P := P) (t := s2) (by simp) (still s1) (fun e h => by cases h) w1 ?_
  have size : (s2.lists ys).size = (s.lists ys).size := Stock.put_size ..
  have r2 : Does (P s2) (eval fr (.sub p3 (.loc 1 n1 (at_ 6)) (.loc 2 n2 (at_ 7)))) (s2.lists ys)[n]! (P s2) := by
    rw [eval_quick fr (by intro _ _ _ h; cases h)]; exact told_at G ly (var s2 (m := 1) (by omega) nofun) (var s2 (m := 2) (by omega) nofun) (by rw [size]; exact pj)
  have r3 : Does (P s2) (eval fr (.call p4 (.glob len q) #[.loc 1 n1 (at_ 8)])) (.int (s.lists ys).size) (P s2) := by
    rw [eval_quick fr (by intro _ _ _ h; cases h)]
    obtain ⟨tag, r, general, named, rec_, rec_keeps⟩ := length_iff.2 (Any.held_length R (s := s2) (F := opened F fr σ) (d0 := d + 1) fg fb len_)
    have again : Keeps (P s2) (rdList ys) := Any.held_keeps fun L => G.holds_keeps L ys
    have := does_len (p := p4) (does_glob (p := q) rfl named) rec_ rec_keeps (var s2 (m := 1) (p := at_ 8) (nm := n1) (by omega) nofun) (calls_iff.2 (Any.held_calls R (Any.on_ F fr _))) (l := s2.lists ys)
      (fun w ⟨_, h, _⟩ => G.holds _ ys w ly h) again
    rw [size] at this; exact this
  have q2 : X.quiet s.isList s.isDict (s2.lists ys)[n]! := by
    show X.quiet _ _ ((s.put xs k v).lists ys)[n]!; rw [Stock.put_get _ _ _ _ _ (spot_lt pi)]; split <;> assumption
  have items : Items P fr s2 [.loc 4 n4 (at_ 5), .sub p3 (.loc 1 n1 (at_ 6)) (.loc 2 n2 (at_ 7)), .call p4 (.glob len q) #[.loc 1 n1 (at_ 8)]] fun us t => us = [a, (s2.lists ys)[n]!, .int (s.lists ys).size] ∧ t = s2 :=
    .does rfl (var' s2 (m := 4) (by omega) real) (.does rfl r2 (.does rfl r3 (.nil ⟨rfl, rfl⟩)))
  refine makes_return (P := P) (by simp) rfl still (makes_weak (told_display G (W := fun σ => opened F fr σ) items (by
    rintro _ _ ⟨rfl, rfl⟩; exact ⟨more, by simpa using ⟨qj, q2, .small (v := .int (s.lists ys).size) rfl⟩⟩)) fun z s' made => ?_)
  obtain ⟨r, e1, e2, e3⟩ := displayed_iff.1 made
  exact ⟨r, σ, e1, e2, by rw [e3]; rfl⟩
end
end LeanPython.VM.Kernel
