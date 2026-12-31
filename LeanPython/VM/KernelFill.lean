/- Two witnesses. `while i < n: xs[i] = i; i += 1`: a loop that ends by its condition, or by the `IndexError` of the turn that writes past the end. `n = a + b; n += b`: an assignment and `+=`, for integers of any size. After `KernelListSet.lean` and `KernelMixed.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelRanged
import LeanPython.VM.KernelMixed
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp CmpOp)

/-- **The rule of `while`, for a loop that an exception ends**: `n` whole turns, then one, begun where `I n` is true, whose body raises. `while_rule` is its other half. -/
theorem raised_while_rule {fr : Frame} {p n : Nat} {c : E} {body orelse : Block} {I : Nat → World → Prop} {X : Value → World → Prop} (steady : ∀ k, k ≤ n → Still fr (I k))
    (test : ∀ k, k ≤ n → Does (I k) (evalCond fr c) true (I k)) (turn : ∀ k, k < n → Does (I k) (execFrom fr body 0) .next (I (k + 1)))
    (last : Raised (I n) (execFrom fr body 0) X) : ∀ m k, k + m = n → Raised (I k) (whileLoop fr p c body orelse) X := by
  intro m
  induction m with
  | zero =>
    intro k e w iw
    obtain rfl : k = n := by omega
    have s0 := steady k (Nat.le_refl _)
    obtain ⟨t, one, it⟩ := test k (Nat.le_refl _) w iw
    obtain ⟨u, two, xu⟩ := last _ (s0.quiet_keeps _ it)
    refine ⟨u, ?_, xu⟩
    rw [whileLoop.eq_def]
    simp only [view_bind, one, End.next, says_of attending _ _ (s0.quiet _ it), Bool.false_eq_true, ↓reduceIte, two]
  | succ m ih =>
    intro k e w iw
    have s0 := steady k (by omega)
    have s1 := steady (k + 1) (by omega)
    obtain ⟨t, one, it⟩ := test k (by omega) w iw
    obtain ⟨u, two, iu⟩ := turn k (by omega) _ (s0.quiet_keeps _ it)
    obtain ⟨z, rest, xz⟩ := ih (k + 1) (by omega) _ (s1.pos_keeps p _ (s1.quiet_keeps _ iu))
    refine ⟨z, ?_, xz⟩
    rw [whileLoop.eq_def]
    simp only [view_bind, one, End.next, says_of attending _ _ (s0.quiet _ it), Bool.false_eq_true, ↓reduceIte, two, says_of attending _ _ (s1.quiet _ iu), view_lift (setPos p), rest]
/-- The statement `while c: body else: orelse`, that raises. -/
theorem raised_while {fr : Frame} {A : World → Prop} {c : E} {body orelse : Block} {X : Value → World → Prop} (place : Keeps A curPos.get) (loop : ∀ p, Raised A (whileLoop fr p c body orelse) X) :
    Raised A (execB fr (.loop c body orelse)) X := by
  intro w aw
  obtain ⟨t, run, xt⟩ := loop (curPos.get w).val _ (place w aw)
  refine ⟨t, ?_, xt⟩
  rw [execB.eq_def]
  simp only [view_bind, view_lift curPos.get, End.next, run]

/-- The memory after `r[i] = i`, `r[i + 1] = i + 1`…, `k` writes. -/
noncomputable def Stock.fill (s : Stock) (r : U) (i : Nat) : Nat → Stock
  | 0 => s
  | k + 1 => (s.fill r i k).put r (i + k) (.int (i + k : Nat))
theorem Stock.fill_size (s : Stock) (r : U) (i k : Nat) : ((s.fill r i k).lists r).size = (s.lists r).size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fill, put_same]; simpa using ih
theorem Stock.fill_rest (s : Stock) (r : U) (i k : Nat) : (s.fill r i k).isList = s.isList ∧ (s.fill r i k).isDict = s.isDict ∧ (s.fill r i k).left = s.left := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih => exact ih
/-- **What any list shows at any place after the writes**: the places from `i` to `i + k` have their own numbers, and nothing else is another. -/
theorem Stock.fill_at (s : Stock) (r q : U) (i k n : Nat) (within : i + k ≤ (s.lists r).size) :
    ((s.fill r i k).lists q)[n]? = open Classical in if q = r ∧ i ≤ n ∧ n < i + k then some (.int (n : Nat)) else (s.lists q)[n]? := by
  classical
  induction k with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ k ih =>
    rw [fill, put_at _ _ _ _ _ (by rw [fill_size]; omega), ih (by omega)]
    by_cases e : q = r
    · by_cases f : n = i + k
      · subst f; simp [e]
      · by_cases g : i ≤ n ∧ n < i + k
        · rw [ite_eq_right (by simp [f]), ite_eq_left ⟨e, g⟩, ite_eq_left ⟨e, g.1, by omega⟩]
        · rw [ite_eq_right (by simp [f]), ite_eq_right (fun h => g h.2), ite_eq_right (fun h => g ⟨h.2.1, by omega⟩)]
    · simp [e]

/-- `def fill(xs, i, n): while i < n: xs[i] = i; i += 1`, then `return xs`. -/
def fillCode (p back q1 q2 q3 q4 q5 q6 : Nat) (n0 n1 n2 : String) (lines lines' lines'' : Array Nat) (susp susp' susp'' : Bool) : Block :=
  .mk #[.loop (.cmp q1 (.loc 1 n1 q2) #[(.lt, .loc 2 n2 q3)])
      (.mk #[.assign #[.sub p (.loc 0 n0 q4) (.loc 1 n1 q5)] (.loc 1 n1 q6), .aug (.loc 1) .add (.const (.int 1)) back] lines' susp') (.mk #[] lines'' susp''),
    .ret (.loc 0 n0 q4)] lines susp

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (H : Writes X A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G H
/-- **`fill(xs, i, n)`, from its call to its end**, for every list whose items end without code, every place `i` of it or its end, and every integer `n`. Where `n` is no more than the length, the call gives `xs`, whose places from `i` to `n` have
their own numbers. Else **the exception comes out of the loop and of the call**: a new `IndexError` with the message of CPython, after **every place from `i` to the end was written**, and nothing beyond. -/
theorem fill_call {f xs err : U} {fd : FuncData} {i : Nat} {n : Int} {p back q1 q2 q3 q4 q5 q6 : Nat} {n0 n1 n2 : String} {lines lines' lines'' : Array Nat} {susp susp' susp'' : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3)
    (slots : 2 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = fillCode p back q1 q2 q3 q4 q5 q6 n0 n1 n2 lines lines' lines'' susp susp' susp'') (lx : s.isList xs) (within : i ≤ (s.lists xs).size)
    (old : ∀ k, k < (s.lists xs).size → X.quiet s.isList s.isDict (s.lists xs)[k]!) (error : excT "IndexError" = .cls err) (bad : ((s.lists xs).size : Int) < n → 2 ≤ s.left ∧ X.mild err) :
    if n ≤ (s.lists xs).size then Does (Any.Told A s F d) (callFunc f #[.list xs, .int i, .int n] #[]) (.list xs) (Any.Told A (s.fill xs i (n - i).toNat) F d)
    else Raised (Any.Told A s F d) (callFunc f #[.list xs, .int i, .int n] #[])
      fun e u => Thrown (fun s => Any.Told A s F d) ((s.fill xs i ((s.lists xs).size - i)).less 1) err #[mkText (farText ((s.lists xs).size : Nat))] e u := by
  have R := runtime_of G
  let σ (k : Nat) : Vars := (Vars.of #[.list xs, .int i, .int n]).set 1 (.int (i + k : Nat))
  have σ0 : σ 0 = Vars.of #[.list xs, .int i, .int n] := by funext j; by_cases e : j = 1 <;> simp [σ, Vars.set, e, Vars.of]
  have σ1 (k : Nat) : (σ k).set 1 (.int (i + (k + 1) : Nat)) = σ (k + 1) := by funext j; by_cases e : j = 1 <;> simp [σ, Vars.set, e]
  have three := Any.three_fit (Q := X.quiet s.isList s.isDict) (.list lx) (.small (v := .int i) rfl) (.small (v := .int n) rfl)
  have isL (k : Nat) : (s.fill xs i k).isList xs := by rw [(s.fill_rest xs i k).1]; exact lx
  -- what one frame does
  have L (fr : Frame) (k : Nat) := locals_iff.2 (Any.held_locals R (s := s.fill xs i k) (F := F) (fr := fr) (d0 := d + 1))
  have var {fr : Frame} (fc : fr.code = fd.code) (k : Nat) {m q : Nat} {nm : String} (lt : m < 3) (real : σ k m ≠ .unbound) := does_loc (L fr k) (n := nm) (p := q) (σ := σ k) (i := m) (by rw [fc]; omega) real
  have test {fr : Frame} (fc : fr.code = fd.code) (k : Nat) := does_cmp (p := q1) (op := .lt) rfl (var fc k (m := 1) (q := q2) (nm := n1) (by omega) (by simp [σ, Vars.set])) (var fc k (m := 2) (q := q3) (nm := n2) (by omega) (by simp [σ, Vars.set, Vars.of]))
  have quiet (k : Nat) (lt : i + k < (s.lists xs).size) : X.quiet (s.fill xs i k).isList (s.fill xs i k).isDict ((s.fill xs i k).lists xs)[i + k]! := by
    rw [(s.fill_rest xs i k).1, (s.fill_rest xs i k).2.1, getElem!_def, s.fill_at xs xs i k (i + k) (by omega), ite_eq_right (by omega), ← getElem!_def]; exact old _ lt
  have turn {fr : Frame} (fc : fr.code = fd.code) (k : Nat) (lt : i + k < (s.lists xs).size) :
      Does (Any.Told A (s.fill xs i k) (opened F fr (σ k)) (d + 1)) (execFrom fr (.mk #[.assign #[.sub p (.loc 0 n0 q4) (.loc 1 n1 q5)] (.loc 1 n1 q6), .aug (.loc 1) .add (.const (.int 1)) back] lines' susp') 0) .next
        (Any.Told A (s.fill xs i (k + 1)) (opened F fr (σ (k + 1))) (d + 1)) := by
    refine does_step (by simp) ((L fr k).still (σ k)) (told_assign_at G H ((L fr k).still (σ k)) (isL k) (var fc k (m := 1) (by omega) (by simp [σ, Vars.set])) (var fc k (m := 0) (by omega) (by simp [σ, Vars.set, Vars.of]))
      (var fc k (m := 1) (by omega) (by simp [σ, Vars.set])) (by simp [σ, Vars.set, isSlice]) (index_int _) (by rw [s.fill_size]; exact spot_nat lt) (quiet k lt) (.small rfl)) ?_
    have M := locals_iff.2 (Any.held_locals R (s := s.fill xs i (k + 1)) (F := F) (fr := fr) (d0 := d + 1))
    have put := does_setInt M (σ := σ k) (i := 1) (i + (k + 1) : Nat) (by rw [fc]; omega) (by simp [σ, Vars.set, light]) (.small rfl)
    rw [σ1] at put
    refine does_step (by simp) (M.still (σ k)) (does_aug M (σ := σ k) (x := (i + k : Nat)) (y := 1) (i := 1) (by rw [fc]; omega) (.inl rfl) (by simp [σ, Vars.set]) (does_const _) ?_) (does_end (by simp))
    exact (show intArith .add ((i + k : Nat) : Int) 1 = ((i + (k + 1) : Nat) : Int) by simp [intArith]; omega) ▸ put
  have start (fr : Frame) : Any.Told A s (opened F fr (Vars.of #[.list xs, .int i, .int n])) (d + 1) = Any.Told A (s.fill xs i 0) (opened F fr (σ 0)) (d + 1) := by rw [σ0]; rfl
  by_cases le : n ≤ (s.lists xs).size
  · rw [ite_eq_left le]
    refine told_goes R (o := some _) (ve := f) (given := #[]) fn usual three room nofun fun fr _ fc _ _ => ⟨σ (n - i).toNat, ?_⟩
    rw [fc, code, start fr]
    refine does_body (by simp) ((L fr 0).still (σ 0)) (by simp) (does_while ((L fr 0).place (σ 0)) fun q =>
      while_rule (n := (n - i).toNat) (I := fun k => Any.Told A (s.fill xs i k) (opened F fr (σ k)) (d + 1)) (fun k _ => (L fr k).still (σ k)) (fun k lt => ?_) (fun k lt => turn fc k (by omega)) (does_end (by simp)) (n - i).toNat 0 (by omega)) ?_
    · have := test fc k; rw [show intTest .lt ((i + k : Nat) : Int) n = decide (k < (n - i).toNat) by simp only [intTest]; exact decide_eq_decide.2 (by omega)] at this; exact this
    · exact does_return (by simp) rfl ((L fr _).still _) ((L fr _).still _) (var fc _ (m := 0) (by omega) (by simp [σ, Vars.set, Vars.of]))
  · rw [ite_eq_right le]
    obtain ⟨more, mild⟩ := bad (by omega)
    have left (k : Nat) := (s.fill_rest xs i k).2.2
    refine told_goes R (o := none) (t := s.fill xs i ((s.lists xs).size - i)) fn usual three room (fun _ => ⟨by rw [left]; exact more, mild⟩) fun fr _ fc _ _ => ⟨σ ((s.lists xs).size - i), ?_⟩
    rw [fc, code, start fr]
    refine body_goes (o := none) (B := fun _ => False) (by simp) ((L fr 0).still (σ 0)) (by simp) (raised_while ((L fr 0).place (σ 0)) fun q =>
      raised_while_rule (n := (s.lists xs).size - i) (I := fun k => Any.Told A (s.fill xs i k) (opened F fr (σ k)) (d + 1)) (fun k _ => (L fr k).still (σ k)) (fun k lt => ?_) (fun k lt => turn fc k (by omega)) ?_ ((s.lists xs).size - i) 0 (by omega))
    · have := test fc k; rw [show intTest .lt ((i + k : Nat) : Int) n = true by simp only [intTest]; exact decide_eq_true (by omega)] at this; exact this
    · have at_ : i + ((s.lists xs).size - i) = (s.lists xs).size := by omega
      have far := told_assign_far G H (p := p) (o := .loc 0 n0 q4) (ie := .loc 1 n1 q5) (ex := .loc 1 n1 q6) error (by rw [left]; omega) ((L fr _).still _) (isL _) (var fc ((s.lists xs).size - i) (m := 1) (by omega) (by simp [σ, Vars.set])) (var fc _ (m := 0) (by omega) (by simp [σ, Vars.set, Vars.of]))
        (var fc _ (m := 1) (by omega) (by simp [σ, Vars.set])) (by simp [σ, Vars.set, isSlice]) (index_int _) (by rw [s.fill_size, at_]; unfold spot; rw [ite_eq_left (by omega)])
      rw [at_] at far
      exact goes_here (o := none) (B := fun _ => False) (by simp) ((L fr _).still _) nofun nofun far
end

/-- `def added(a, b): n = a + b; n += b; return n`, with any two of `+`, `-`; the first may be `*`. -/
def addedCode (op1 op2 : BinOp) (p q1 q2 q3 q4 back : Nat) (na nb nn : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.assign #[.loc 2] (.bin p op1 (.loc 0 na q1) (.loc 1 nb q2)), .aug (.loc 2) op2 (.loc 1 nb q3) back, .ret (.loc 2 nn q4)] lines susp
/-- **The witness**: the value of the call, from the laws of the runtime. `n` holds the first sum when the second begins, and the second when `return` reads it. -/
theorem added_call {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {d : Nat} {f : U} {fd : FuncData} {op1 op2 : BinOp} {a b : Int} {p q1 q2 q3 q4 back : Nat}
    {na nb nn : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 2) (slots : 2 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = addedCode op1 op2 p q1 q2 q3 q4 back na nb nn lines susp)
    (three : threeOps op1 = true) (two : op2 = .add ∨ op2 = .sub) :
    Does (Any.Told A s F d) (callFunc f #[.int a, .int b] #[]) (.int (intArith op2 (intArith op1 a b) b)) (Any.Told A s F d) := by
  have R := runtime_of G
  let v0 := Vars.of #[.int a, .int b]
  let v1 := v0.set 2 (.int (intArith op1 a b))
  let v2 := v1.set 2 (.int (intArith op2 (intArith op1 a b) b))
  refine told_goes R (o := some _) (t := s) (ve := f) (given := #[]) fn usual (Any.two_fit (.small rfl) (.small rfl)) room nofun fun fr _ fc _ _ => ⟨v2, ?_⟩
  have L := locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))
  have lt : 2 < fr.code.info.slotNames.size := by rw [fc]; exact slots
  rw [fc, code]
  refine does_body (by simp) (L.still v0) (by simp) (does_assign_arith three (does_loc L (σ := v0) (i := 0) (by omega) nofun) (does_loc L (σ := v0) (i := 1) (by omega) nofun) (does_setInt L (σ := v0) (i := 2) _ lt rfl (.small rfl))) ?_
  refine does_body (by simp) (L.still v1) (by simp) (does_aug L (σ := v1) (x := intArith op1 a b) (y := b) (i := 2) lt two (by simp [v1, Vars.set]) (does_loc L (σ := v1) (i := 1) (by omega) nofun) (does_setInt L (σ := v1) (i := 2) _ lt (by simp [v1, Vars.set, light]) (.small rfl))) ?_
  have last := does_loc L (σ := v2) (i := 2) (p := q4) (n := nn) lt (by simp [v2, Vars.set])
  rw [show v2 2 = .int (intArith op2 (intArith op1 a b) b) by simp [v2, Vars.set]] at last
  exact does_return (by simp) rfl (L.still v2) (L.still v2) last
end LeanPython.VM.Kernel
