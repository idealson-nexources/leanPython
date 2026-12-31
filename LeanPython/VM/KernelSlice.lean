/- A part of a list, `xs[a:b]`, and the copies `xs[:]` and `xs.copy()`: **a new list that holds the same objects**, in the same order; the old one is as it was. After `KernelMethod.lean` and `KernelDisplay.lean`; nothing of the program imports this
file. `docs/kernel.md`. -/
import LeanPython.VM.KernelMethod
import LeanPython.VM.KernelMutate
import LeanPython.VM.KernelDisplay
import LeanPython.VM.KernelText
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open Lean Elab Term in
local elab "registered " name:str i:num : term => registeredArg name.getString i.getNat
/-- `list.copy`, as it is registered. -/
def listCopy : Value → Array Value → M Value := registered "copy" 3
def copySig : String := registered "copy" 2
theorem signed_copy : Signed copySig 0 0 := .of (by decide)

-- ------------------------------------------------------------
-- Which items
-- ------------------------------------------------------------

/-- An end of a slice that is not written, or is an integer. Not here: a bool, an object with `__index__`. -/
inductive Edge : Value → Prop
  | none_ : Edge .none
  | int (i : Int) : Edge (.int i)
/-- Where the end `x` stands in a list of `n` items: counted from the end if it is negative, and never outside; `other` if it is not written. -/
def edge (x : Value) (n other : Nat) : Nat := match x with | .int i => (max 0 (min (n : Int) (if i < 0 then i + n else i))).toNat | _ => other
/-- **The items of `l[x:y]`.** -/
def part (l : Array Value) (x y : Value) : Array Value := l.extract (edge x l.size 0) (edge y l.size l.size)
theorem part_all (l : Array Value) : part l .none .none = l := by simp [part, edge]
theorem part_mem {l : Array Value} {x y v : Value} (m : v ∈ part l x y) : v ∈ l := by
  obtain ⟨i, h, rfl⟩ := Array.getElem_of_mem m
  simp only [part, Array.getElem_extract]; exact Array.getElem_mem _
theorem part_size (l : Array Value) (x y : Value) : (part l x y).size ≤ l.size := by simp only [part, Array.size_extract]; omega

theorem edge_le (x : Value) (n other : Nat) (h : other ≤ n) : edge x n other ≤ n := by unfold edge; split <;> omega

theorem ends_eq {x y : Value} (ex : Edge x) (ey : Edge y) (n : Nat) (w : World) : view (sliceEnds x y .none n) w = .ok ((edge x n 0 : Int), (edge y n n : Int), 1) w := by
  have a (i : Int) (o : Nat) : max 0 (min (n : Int) (if i < 0 then i + n else i)) = (edge (.int i) n o : Int) := by simp only [edge]; omega
  cases ex <;> cases ey <;>
    simp [sliceEnds, index?, Value.prim, view_pure, a _ 0, -bind_pure_comp] <;> simp [edge]
theorem span_eq {x y : Value} (ex : Edge x) (ey : Edge y) (n : Nat) (w : World) : view (sliceSpan x y .none n) w = .ok ((edge x n 0 : Int), 1, edge y n n - edge x n 0) w := by
  have : rangeLen (edge x n 0) (edge y n n) 1 = edge y n n - edge x n 0 := by simp [rangeLen]
  simp only [sliceSpan, view_bind, ends_eq ex ey, End.next, view_pure, this]
theorem pick_eq (l : Array Value) (x y : Value) : pick l ((edge x l.size 0 : Int), 1, edge y l.size l.size - edge x l.size 0) = part l x y := by
  simp only [pick, part, beq_self_eq_true, ↓reduceIte, Int.toNat_natCast]
  by_cases h : edge x l.size 0 ≤ edge y l.size l.size
  · rw [Nat.add_sub_cancel' h]
  · rw [Array.extract_empty_of_stop_le_start (by omega), Array.extract_empty_of_stop_le_start (by omega)]
/-- So many items that the VM does not ask for room before it copies them: 2 MB. Beyond, it may raise `MemoryError`. -/
def Roomed (n : Nat) : Prop := n ≤ 0x40000

-- ------------------------------------------------------------
-- The new list
-- ------------------------------------------------------------

section
variable {T : Kinds Dict} {Fit : Kinds Value} {P : Stock → World → Prop} (news : News T Fit P) {s : Stock} (more : 0 < s.left) {r : U} (holds : ∀ w, P s w → (rdList r w).val = s.lists r) (keeps : Keeps (P s) (rdList r))
  (fits : ∀ v ∈ s.lists r, Fit s.isList s.isDict v)
include news more holds keeps fits
/-- **`xs[x:y]`, once the values are there: a new list**, a cell that is none of those that live; it holds the very objects of `xs` from `x` to `y`, and all else is as it was. -/
theorem makes_part {x y : Value} (ex : Edge x) (ey : Edge y) (few : Roomed (part (s.lists r) x y).size) :
    Makes P s (getitem (.list r) (.slice x y .none)) fun v s' => ∃ q, v = .list q ∧ ¬s.live q ∧ s' = s.list q (part (s.lists r) x y) := by
  intro w pw
  obtain ⟨v, s', t, run, is, pt⟩ := makes_list news more (part (s.lists r) x y) (fun v m => fits v (part_mem m)) _ (keeps w pw)
  refine ⟨v, s', t, ?_, is, pt⟩
  have size : edge y (s.lists r).size (s.lists r).size - edge x (s.lists r).size 0 = (part (s.lists r) x y).size := by
    have := edge_le y (s.lists r).size (s.lists r).size (Nat.le_refl _)
    simp only [part, Array.size_extract]; omega
  have span := span_eq ex ey (s.lists r).size (after (rdList r) w)
  have ok := sizeOk_small (n := edge y (s.lists r).size (s.lists r).size - edge x (s.lists r).size 0) (each := 8) (by rw [size]; unfold Roomed at few; omega) (after (rdList r) w)
  rw [getitem.eq_def]
  cases ex <;> cases ey <;>
    simp only [withSlice, Bool.and_self, ↓reduceIte, view_bind, view_lift (rdList r), holds w pw, End.next, copySpan, span, ok, view_pure, pick_eq] <;> exact run
/-- **`o[ie]` where `ie` is such a slice**: `o`, then the ends of the slice, then the new list. -/
theorem makes_sliced {fr : Frame} {A : World → Prop} {p : Nat} {o ie : LeanPython.VM.E} {x y : Value} (ex : Edge x) (ey : Edge y) (few : Roomed (part (s.lists r) x y).size) (pos : ∀ q, Keeps (P s) (setPos q))
    (obj : Does (P s) (quick evalB fr o) (.list r) A) (index : Does A (quick evalB fr ie) (.slice x y .none) (P s)) :
    Makes P s (quick evalB fr (.sub p o ie)) fun v s' => ∃ q, v = .list q ∧ ¬s.live q ∧ s' = s.list q (part (s.lists r) x y) := by
  intro w pw
  obtain ⟨t1, one, a1⟩ := obj w pw
  obtain ⟨t2, two, p2⟩ := index t1 a1
  obtain ⟨v, s', t, run, is, pt⟩ := makes_part news more holds keeps fits ex ey few _ (pos p _ p2)
  refine ⟨v, s', t, ?_, is, pt⟩
  show view (evalB fr (.sub p o ie)) w = _
  rw [evalB.eq_def]
  simp only [view_bind, one, two, End.next, view_lift (setPos p)]
  exact run
omit holds in
/-- **`list.copy`**: the same new list as `xs[:]`. `got`: `Cell.get` after `rdList`, as in `Pops`. No room is asked for, however many items there are. -/
theorem makes_copied (got : ∀ w, P s w → ((r.ref (Array Value)).get (after (rdList r) w)).val = s.lists r) (got_keeps : Keeps (P s) (r.ref (Array Value)).get) (args : Array Value) :
    Makes P s (listCopy (.list r) args) fun v s' => ∃ q, v = .list q ∧ ¬s.live q ∧ s' = s.list q (s.lists r) := by
  intro w pw
  have p1 := keeps w pw
  obtain ⟨v, s', t, run, is, pt⟩ := makes_list news more (s.lists r) fits _ (got_keeps _ p1)
  refine ⟨v, s', t, ?_, is, pt⟩
  have g := says_of (r.ref (Array Value)).get _ _ (got _ pw)
  have ref_ : view (lref (.list r)) w = .ok (r.ref (Array Value)) (after (rdList r) w) := by
    simp only [lref, Value.prim, view_bind, discard, view_pure]
    show ((view (liftM (rdList r) >>= fun _ => pure PUnit.unit : M PUnit) w).next End.err fun _ t => End.ok (r.ref (Array Value)) t) = _
    simp only [view_bind, view_lift (rdList r), End.next, view_pure]
  unfold listCopy
  simp only [view_bind, ref_, End.next, g]
  exact run
end

/-- `[a:b]`, whose step is not written: its ends, from left to right. -/
theorem does_slice {fr : Frame} {A B C : World → Prop} {a b : LeanPython.VM.E} {x y : Value} (one : Does A (eval fr a) x B) (two : Does B (eval fr b) y C) :
    Does A (quick evalB fr (.slice a b (.const .none))) (.slice x y .none) C := by
  intro w aw
  obtain ⟨t, r1, bt⟩ := one w aw; obtain ⟨u, r2, cu⟩ := two t bt
  refine ⟨u, ?_, cu⟩
  have last : view (eval fr (.const .none)) u = .ok .none u := by rw [eval.eq_1, evalB.eq_def]; simp only [view_pure]
  show view (evalB fr _) w = _
  rw [evalB.eq_def]; simp only; rw [evalRare.eq_def]
  simp only [view_bind, r1, r2, last, End.next, view_pure]

-- ------------------------------------------------------------
-- In the memory that is told, and whole calls
-- ------------------------------------------------------------

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {d : Nat} {xs : U}
include G

/-- **`def f(…): return e` where `e` makes something**: what `e` gives in the frame of the call, the call gives. -/
theorem returns_call {f : U} {fd : FuncData} {args : Array Value} {e : LeanPython.VM.E} {lines : Array Nat} {susp : Bool} {Φ : Value → Stock → Prop} (fn : X.funcs f = some fd) (usual : Usual fd.code.info args.size)
    (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (room : d < X.limit) (code : fd.code.body = .mk #[.ret e] lines susp)
    (gives : ∀ fr, fr.code = fd.code → Makes (fun s => Any.Told A s (opened F fr s.vars) (d + 1)) { s with vars := Vars.of args } (quick evalB fr e) Φ) :
    Makes (fun s => Any.Told A s F d) s (callFunc f args #[]) Φ := by
  have R := runtime_of G
  refine makes_call R fn usual fits room fun fr _ fc _ _ => ?_
  have still (t : Stock) : Still fr (Any.Told A t (opened F fr t.vars) (d + 1)) := (calls_iff.2 (Any.held_calls R (Any.on_ F fr _))).toStill
  rw [fc, code]
  intro w hw
  let s0 : Stock := { s with vars := Vars.of args }
  obtain ⟨v, s', t, run, made, pt⟩ := gives fr fc _ ((still s0).pos_keeps lines[0]! _ ((still s0).quiet_keeps _ hw))
  exact ⟨v, s', _, body_ret fr _ lines susp 0 (by simp) _ rfl w _ t _ v (says_of attending _ _ ((still s0).quiet _ hw)) run (says_of attending _ _ ((still s').quiet _ pt)), made, (still s').quiet_keeps _ pt⟩

/-- `def dup(xs): return xs[:]`. -/
def dupCode (p q : Nat) (n0 : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.sub p (.loc 0 n0 q) (.slice (.const .none) (.const .none) (.const .none)))] lines susp
/-- `def part(xs, i, j): return xs[i:j]`. -/
def partCode (p q q1 q2 : Nat) (n0 n1 n2 : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.sub p (.loc 0 n0 q) (.slice (.loc 1 n1 q1) (.loc 2 n2 q2) (.const .none)))] lines susp

/-- **`part(xs, i, j)`, from its call**: a new list with the objects of `xs` from `i` to `j`; every list and dict that lived holds what it held (`Stock.list_old`). -/
theorem part_call {f : U} {fd : FuncData} {x y : Value} {p q q1 q2 : Nat} {n0 n1 n2 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3) (slots : 2 < fd.code.info.slotNames.size)
    (room : d < X.limit) (code : fd.code.body = partCode p q q1 q2 n0 n1 n2 lines susp) (ex : Edge x) (ey : Edge y) (lx : s.isList xs) (few : Roomed (part (s.lists xs) x y).size) (items : ∀ v ∈ s.lists xs, X.quiet s.isList s.isDict v)
    (more : 0 < s.left) : Makes (fun s => Any.Told A s F d) s (callFunc f #[.list xs, x, y] #[]) fun v s' => ∃ r, v = .list r ∧ ¬s.live r ∧ s' = { s.list r (part (s.lists xs) x y) with vars := Vars.of #[.list xs, x, y] } := by
  have R := runtime_of G
  have real {z : Value} (e : Edge z) : z ≠ .unbound := by cases e <;> nofun
  have lit {z : Value} (e : Edge z) : light z = true := by cases e <;> rfl
  refine returns_call G fn usual (Any.three_fit (.list lx) (.small (lit ex)) (.small (lit ey))) room code fun fr fc => ?_
  let s0 : Stock := { s with vars := Vars.of #[.list xs, x, y] }
  have L := locals_iff.2 (Any.held_locals R (s := s0) (F := F) (fr := fr) (d0 := d + 1))
  exact makes_sliced (P := fun s => Any.Told A s (opened F fr s.vars) (d + 1)) (s := s0) (news_iff.2 (Any.held_news R (G := fun σ => opened F fr σ))) more (fun w ⟨_, a, _⟩ => G.holds _ xs w lx a) (Any.held_keeps fun L => G.holds_keeps L xs) items ex ey few
    (fun q => (calls_iff.2 (Any.held_calls R (Any.on_ F fr _))).pos_keeps q) (does_loc L (σ := Vars.of #[.list xs, x, y]) (i := 0) (by rw [fc]; omega) nofun)
    (does_slice (does_loc_eval L (σ := Vars.of #[.list xs, x, y]) (i := 1) (by rw [fc]; omega) (real ex)) (does_loc_eval L (σ := Vars.of #[.list xs, x, y]) (i := 2) (by rw [fc]; omega) (real ey)))
/-- **`dup(xs)`, from its call: a copy.** Its cell is another one than `xs`, it holds the very objects of `xs`; `xs` holds what it held. -/
theorem dup_call {f : U} {fd : FuncData} {p q : Nat} {n0 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 1) (slots : 0 < fd.code.info.slotNames.size)
    (room : d < X.limit) (code : fd.code.body = dupCode p q n0 lines susp) (lx : s.isList xs) (few : Roomed (s.lists xs).size) (items : ∀ v ∈ s.lists xs, X.quiet s.isList s.isDict v) (more : 0 < s.left) :
    Makes (fun s => Any.Told A s F d) s (callFunc f #[.list xs] #[]) fun v s' => ∃ r, v = .list r ∧ ¬s.live r ∧ s' = { s.list r (s.lists xs) with vars := Vars.of #[.list xs] } := by
  have R := runtime_of G
  refine returns_call G fn usual (Any.one_fit (.list lx)) room code fun fr fc => ?_
  let s0 : Stock := { s with vars := Vars.of #[.list xs] }
  have L := locals_iff.2 (Any.held_locals R (s := s0) (F := F) (fr := fr) (d0 := d + 1))
  have nothing {B : World → Prop} : Does B (eval fr (.const .none)) .none B := fun w b => ⟨w, by rw [eval.eq_1, evalB.eq_def]; simp only [view_pure], b⟩
  have := makes_sliced (P := fun s => Any.Told A s (opened F fr s.vars) (d + 1)) (s := s0) (p := p) (news_iff.2 (Any.held_news R (G := fun σ => opened F fr σ))) more (fun w ⟨_, a, _⟩ => G.holds _ xs w lx a) (Any.held_keeps fun L => G.holds_keeps L xs) items
    .none_ .none_ (by rw [part_all]; exact few) (fun q => (calls_iff.2 (Any.held_calls R (Any.on_ F fr _))).pos_keeps q) (does_loc (n := n0) (p := q) L (σ := Vars.of #[.list xs]) (i := 0) (by rw [fc]; exact slots) nofun) (does_slice nothing nothing)
  rw [part_all] at this
  exact this

/-- `def twin(xs): return xs.copy()`. -/
def twinCode (copy : Nm) (p q q1 : Nat) (n0 : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.meth p q (.loc 0 n0 q1) copy #[])] lines susp
/-- **`twin(xs)`, from its call: the same copy.** -/
theorem twin_call (H : Cuts X A) (K : Holds A) {f c c' : U} {fd : FuncData} {copy : Nm} {p q q1 : Nat} {n0 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 1) (slots : 0 < fd.code.info.slotNames.size)
    (room : d < X.limit) (code : fd.code.body = twinCode copy p q q1 n0 lines susp) (M : X.ListMethod copy copySig listCopy c c') (S : Signed copySig 0 0) (other : (copy.h != appendH) = true) (lx : s.isList xs)
    (items : ∀ v ∈ s.lists xs, X.quiet s.isList s.isDict v) (more : 0 < s.left) :
    Makes (fun s => Any.Told A s F d) s (callFunc f #[.list xs] #[]) fun v s' => ∃ r, v = .list r ∧ ¬s.live r ∧ s' = { s.list r (s.lists xs) with vars := Vars.of #[.list xs] } := by
  have R := runtime_of G
  refine returns_call G fn usual (Any.one_fit (.list lx)) room code fun fr fc => ?_
  let s0 : Stock := { s with vars := Vars.of #[.list xs] }
  have L := locals_iff.2 (Any.held_locals R (s := s0) (F := F) (fr := fr) (d0 := d + 1))
  intro w hw
  obtain ⟨t, ht, eq⟩ := list_method G (s := s0) (F := opened F fr s0.vars) (d := d + 1) (r := xs) (p := p) (q := q) M S other (as := []) (by simp) (by simp) (calls_iff.2 (Any.held_calls R (Any.on_ F fr _)))
    (does_loc (n := n0) (p := q1) L (σ := Vars.of #[.list xs]) (i := 0) (by rw [fc]; exact slots) nofun) (args := #[]) (fun w h => ⟨w, .nil _, h⟩) w hw
  obtain ⟨v, s', u, run, made, pu⟩ := makes_copied (P := fun s => Any.Told A s (opened F fr s.vars) (d + 1)) (s := s0) (news_iff.2 (Any.held_news R (G := fun σ => opened F fr σ))) more
    (Any.held_keeps fun L => G.holds_keeps L xs) items (fun w ⟨_, a, _⟩ => (got_items xs w).1.trans (G.holds _ xs w lx a)) (Any.held_keeps fun L => G.read L _) _ t ht
  exact ⟨v, s', _, by rw [eq]; exact holding_ok run, made, Any.held_keeps (fun L => K.keep_ L _) u pu⟩
end
end LeanPython.VM.Kernel
