/- `x // y` and `x % y` for two integers: the result, of the sign that CPython gives, and `ZeroDivisionError`; as a value, in `v = x // y` and in `v //= y`. After `KernelRanged.lean`; nothing of the program imports this file.
`docs/kernel.md`. -/
import LeanPython.VM.KernelRanged
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp)

-- ------------------------------------------------------------
-- The numbers
-- ------------------------------------------------------------

/-- `//` and `%` -/
def divides : BinOp → Bool | .floorDiv | .mod => true | _ => false
/-- What they give for a divisor that is not 0: the quotient is rounded down (`Int.fdiv`), and the rest has the sign of the divisor. `divide_spec` says it with inequalities. -/
def divArith (op : BinOp) (x y : Int) : Int := match op with | .floorDiv => x.fdiv y | _ => x.fmod y
/-- The text of the error for the divisor 0, as CPython 3.12 has it. -/
def divText : BinOp → String | .floorDiv => "integer division or modulo by zero" | _ => "integer modulo by zero"

/-- **What the two results are**: `x = y * (x // y) + x % y`, and the rest lies between 0 and the divisor, on its side. No other pair of integers has this (`divide_only`). -/
theorem divide_spec (x y : Int) :
    y * divArith .floorDiv x y + divArith .mod x y = x ∧ (0 < y → 0 ≤ divArith .mod x y ∧ divArith .mod x y < y) ∧ (y < 0 → y < divArith .mod x y ∧ divArith .mod x y ≤ 0) := by
  refine ⟨Int.mul_fdiv_add_fmod x y, fun h => ⟨Int.fmod_nonneg_of_pos x h, Int.fmod_lt_of_pos x h⟩, fun h => ?_⟩
  have low := Int.fmod_nonneg_of_pos (-x) (b := -y) (by omega)
  have high := Int.fmod_lt_of_pos (-x) (b := -y) (by omega)
  rw [Int.neg_fmod_neg] at low high
  show y < x.fmod y ∧ x.fmod y ≤ 0
  omega
theorem divide_only {x y q r : Int} (some_ : y ≠ 0) (sum : y * q + r = x) (pos : 0 < y → 0 ≤ r ∧ r < y) (neg : y < 0 → y < r ∧ r ≤ 0) :
    q = divArith .floorDiv x y ∧ r = divArith .mod x y := by
  obtain ⟨sum', pos', neg'⟩ := divide_spec x y
  generalize divArith .floorDiv x y = q' at *
  generalize divArith .mod x y = r' at *
  have e : y * (q - q') = r' - r := by rw [Int.mul_sub]; omega
  have same : q - q' = 0 := by
    rcases Int.lt_or_gt_of_ne some_ with h | h
    · have := pos'; have a := neg h; have b := neg' h
      rcases Int.lt_trichotomy (q - q') 0 with c | c | c
      · have : y * (q - q') ≥ y * (-1) := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
        omega
      · exact c
      · have : y * (q - q') ≤ y * 1 := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
        omega
    · have a := pos h; have b := pos' h
      rcases Int.lt_trichotomy (q - q') 0 with c | c | c
      · have : y * (q - q') ≤ y * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · exact c
      · have : y * 1 ≤ y * (q - q') := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
  rw [same] at e
  omega

/-- Where the evaluator gives `x` itself for `x % y`, because its digits are the smaller ones, that is the rest. -/
theorem modGives_same {x y : Int} (gives : modGives x y = true) : x.fmod y = x := by
  simp only [modGives, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at gives
  obtain ⟨⟨⟨nz, sign⟩, big⟩, less⟩ := gives
  have lt : x.natAbs < y.natAbs := by
    rcases less with h | ⟨same, h⟩
    · have ny : y.natAbs ≠ 0 := fun e => by rw [e] at h; simp at h
      have : x.natAbs.log2 < y.natAbs.log2 := by omega
      exact Nat.lt_of_lt_of_le ((Nat.log2_lt nz).1 this) (Nat.log2_self_le ny)
    · rw [same, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h
      exact Nat.lt_of_not_le fun le => absurd (Nat.div_le_div_right (c := 2 ^ (30 * (y.natAbs.log2 / 30))) le) (by omega)
  have sign' : x < 0 ↔ y < 0 := by simpa using sign
  by_cases h : x < 0
  · have := Int.neg_fmod_neg x y
    rw [Int.fmod_eq_of_lt (a := -x) (b := -y) (by omega) (by have := sign'.1 h; omega)] at this
    omega
  · exact Int.fmod_eq_of_lt (by omega) (by have : ¬ y < 0 := fun e => h (sign'.2 e); omega)

-- ------------------------------------------------------------
-- The operation
-- ------------------------------------------------------------

/-- What is raised ends in the same world, whatever the type of what was wanted. -/
theorem raise_ends (c m : String) (w : World) : ∃ t, ∀ α : Type, view (raise c m : M α) w = .err t :=
  ⟨_, fun α => by unfold raise; simp only [view_bind, view_lift, End.next, view_throw]; rfl⟩

/-- **`x // y` and `x % y`, `y` not 0**: from every world, and it stays as it is. -/
theorem binop_div {op : BinOp} (two : divides op = true) (x : Int) {y : Int} (some_ : y ≠ 0) (inplace : Bool) (w : World) : view (binop op (.int x) (.int y) inplace) w = .ok (.int (divArith op x y)) w := by
  have ne : (y == 0) = false := by simpa using some_
  cases op <;> first | exact absurd two (by decide) | skip
  · by_cases gives : (y.natAbs > 0x3FFFFFFF && modGives x y) = true
    · have same : x.fmod y = x := modGives_same (by simp only [Bool.and_eq_true] at gives; exact gives.2)
      simp only [binop, builtinOp, primOp, gives, view_bind, view_pure, End.next, Bool.not_false, Bool.and_self, ↓reduceIte, divArith, same]
    · simp only [binop, builtinOp, primOp, intOp, gives, ne, view_bind, view_pure, End.next, Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, divArith]
  · simp only [binop, builtinOp, primOp, intOp, ne, view_bind, view_pure, End.next, Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, divArith]
/-- **By 0: this error**, and nothing else was done before. -/
theorem binop_div_zero {op : BinOp} (two : divides op = true) (x : Int) (inplace : Bool) (w : World) :
    view (binop op (.int x) (.int 0) inplace) w = view (raise "ZeroDivisionError" (divText op) : M Value) w := by
  obtain ⟨t, all⟩ := raise_ends "ZeroDivisionError" (divText op) w
  have some_ := all (Option Value)
  cases op <;> first | exact absurd two (by decide) | skip
  all_goals
    simp only [divText] at some_ all ⊢
    simp only [all, binop, builtinOp, primOp, intOp, zeroDiv, view_bind, End.next, Bool.not_false, Bool.and_self, ↓reduceIte, beq_self_eq_true, Int.natAbs_zero, gt_iff_lt, Nat.not_lt_zero, decide_false, Bool.false_and, Bool.false_eq_true]
/-- `v //= y`, `v %= y`: the same as the operation. -/
theorem augment_div {op : BinOp} (two : divides op = true) (x y : Int) (w : World) : view (augment op (.int x) (.int y)) w = view (binop op (.int x) (.int y) true) w := by
  cases op <;> first | exact absurd two (by decide) | simp [augment, augment.reflected]

-- ------------------------------------------------------------
-- In a program
-- ------------------------------------------------------------

section
variable {fr : Frame} {A B C D : World → Prop} {i p back : Nat} {op : BinOp} {a b e : E} {x y : Int}
/-- `a op b` goes the general way: both operands, the position, then `binop`. -/
theorem value_div (two : divides op = true) (w w1 w2 : World) (left : view (quick evalB fr a) w = .ok (.int x) w1) (right : view (quick evalB fr b) w1 = .ok (.int y) w2) :
    view (evalB fr (.bin p op a b)) w = (view (binop op (.int x) (.int y)) (after (setPos p) w2)).next .err fun v t => view (do let seen ← attending; if seen = true then (do memSee v; pure v) else pure v : M Value) t := by
  rw [evalB.eq_def]
  cases op <;> first | exact absurd two (by decide) | simp only [view_bind, left, right, End.next, view_lift (setPos p)]
/-- **`a // b`, `a % b`** for a divisor that is not 0. -/
theorem does_div (two : divides op = true) (some_ : y ≠ 0) (still : Still fr C) (left : Does A (quick evalB fr a) (.int x) B) (right : Does B (quick evalB fr b) (.int y) C) :
    Does A (evalB fr (.bin p op a b)) (.int (divArith op x y)) C := by
  intro w aw; obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two_, cu⟩ := right t bt
  have c1 := still.pos_keeps p u cu
  exact ⟨_, by rw [value_div two w t u one two_, binop_div two x some_]; simp only [view_bind, End.next, says_of attending _ _ (still.quiet _ c1), Bool.false_eq_true, ↓reduceIte, view_pure], still.quiet_keeps _ c1⟩
/-- **By 0**: both operands are evaluated, then this error is raised, in a world where `C` still is true. -/
theorem out_div_zero (two : divides op = true) (still : Still fr C) (left : Does A (quick evalB fr a) (.int x) B) (right : Does B (quick evalB fr b) (.int 0) C) (w : World) (aw : A w) :
    ∃ t, C t ∧ view (evalB fr (.bin p op a b)) w = view (raise "ZeroDivisionError" (divText op) : M Value) t := by
  obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two_, cu⟩ := right t bt
  refine ⟨_, still.pos_keeps p u cu, ?_⟩
  obtain ⟨z, all⟩ := raise_ends "ZeroDivisionError" (divText op) (after (setPos p) u)
  rw [value_div two w t u one two_, binop_div_zero two, all]; simp only [End.next]

/-- `v = a // b`, `v = a % b`. The integer goes in the variable by `setLoc`. -/
theorem does_assign_div (two : divides op = true) (some_ : y ≠ 0) (still : Still fr C) (left : Does A (quick evalB fr a) (.int x) B) (right : Does B (quick evalB fr b) (.int y) C)
    (put : Does C (setLoc fr i (.int (divArith op x y))) () D) : Does A (execB fr (.assign #[.loc i] (.bin p op a b))) .next D := by
  intro w aw; obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two_, cu⟩ := right t bt
  have c1 := still.pos_keeps p u cu
  obtain ⟨z, three, dz⟩ := put _ (still.quiet_keeps _ c1)
  refine ⟨z, ?_, dz⟩
  rw [execB.eq_def]
  cases op <;> first | exact absurd two (by decide) | (
    simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero, view_bind, one, two_, End.next, view_lift (setPos p), binop_div two x some_,
      says_of attending _ _ (still.quiet _ c1), Bool.false_eq_true, ↓reduceIte, view_pure, three])
theorem out_assign_div_zero (two : divides op = true) (still : Still fr C) (left : Does A (quick evalB fr a) (.int x) B) (right : Does B (quick evalB fr b) (.int 0) C) (w : World) (aw : A w) :
    ∃ t, C t ∧ view (execB fr (.assign #[.loc i] (.bin p op a b))) w = view (raise "ZeroDivisionError" (divText op) : M Flow) t := by
  obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two_, cu⟩ := right t bt
  refine ⟨_, still.pos_keeps p u cu, ?_⟩
  obtain ⟨z, all⟩ := raise_ends "ZeroDivisionError" (divText op) (after (setPos p) u)
  rw [execB.eq_def, all]
  cases op <;> first | exact absurd two (by decide) | (
    simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero, view_bind, one, two_, End.next, view_lift (setPos p), binop_div_zero two, all])

/-- `v //= e`, `v %= e`. -/
theorem does_aug_div (two : divides op = true) (some_ : y ≠ 0) (place : Leads A curPos.get A) (still : Still fr C) (var : Does A (rawLoc fr i) (.int x) B) (val : Does B (quick evalB fr e) (.int y) C)
    (put : Does C (setLoc fr i (.int (divArith op x y))) () D) (after_ : Still fr D) : Does A (execB fr (.aug (.loc i) op e back)) .next D := by
  intro w aw
  obtain ⟨t, one, bt⟩ := var _ (place w aw); obtain ⟨u, two_, cu⟩ := val t bt
  obtain ⟨z, three, dz⟩ := put _ (still.pos_keeps (curPos.get w).val u cu)
  refine ⟨_, ?_, after_.quiet_keeps z dz⟩
  rw [execB.eq_def]
  cases op <;> first | exact absurd two (by decide) | (
    simp only [view_bind, view_lift curPos.get, getLoc, one, two_, End.next, view_lift (setPos _), augment_div two, binop_div two x some_, three, says_of attending _ _ (after_.quiet _ dz), Bool.false_eq_true, ↓reduceIte, view_pure])
/-- By 0: **the variable holds what it held**, as `C` tells it. -/
theorem out_aug_div_zero (two : divides op = true) (place : Leads A curPos.get A) (still : Still fr C) (var : Does A (rawLoc fr i) (.int x) B) (val : Does B (quick evalB fr e) (.int 0) C) (w : World) (aw : A w) :
    ∃ t, C t ∧ view (execB fr (.aug (.loc i) op e back)) w = view (raise "ZeroDivisionError" (divText op) : M Flow) t := by
  obtain ⟨t, one, bt⟩ := var _ (place w aw); obtain ⟨u, two_, cu⟩ := val t bt
  refine ⟨_, still.pos_keeps (curPos.get w).val u cu, ?_⟩
  obtain ⟨z, all⟩ := raise_ends "ZeroDivisionError" (divText op) (after (setPos (curPos.get w).val) u)
  rw [execB.eq_def, all]
  cases op <;> first | exact absurd two (by decide) | (
    simp only [view_bind, view_lift curPos.get, getLoc, one, two_, End.next, view_lift (setPos _), augment_div two, view_pure, binop_div_zero two, all])
end

-- ------------------------------------------------------------
-- The exception
-- ------------------------------------------------------------

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G
/-- **What ends as `raise c text` does from a world that is told raises a new exception of this class with this text**, and the memory is as it was there. For `out_div_zero` and the two others. -/
theorem told_raise {α : Type} {P : World → Prop} {c text : String} {ce : U} {x : M α} (error : excT c = .cls ce) (more : 0 < s.left)
    (ends : ∀ w, P w → ∃ t, Any.Told A s F d t ∧ view x w = view (raise c text : M α) t) :
    Raised P x fun e t => Thrown (fun s => Any.Told A s F d) s ce #[mkText text] e t := by
  intro w pw; obtain ⟨t, pt, eq⟩ := ends w pw
  obtain ⟨u, run, new⟩ := told_throw G (α := α) more ce (Any.one_fit (.small (light_text text))) t pt
  exact ⟨u, by rw [eq, raise, error]; exact run, new⟩
/-- **`a // 0`, `a % 0`: a new `ZeroDivisionError`** with the text of CPython, and what the memory was once both operands were evaluated. -/
theorem told_div_zero {P Q : World → Prop} {fr : Frame} {p : Nat} {op : BinOp} {a b : E} {x : Int} {ze : U} (error : excT "ZeroDivisionError" = .cls ze) (more : 0 < s.left) (two : divides op = true)
    (still : Still fr (Any.Told A s F d)) (left : Does P (quick evalB fr a) (.int x) Q) (right : Does Q (quick evalB fr b) (.int 0) (Any.Told A s F d)) :
    Raised P (evalB fr (.bin p op a b)) fun e t => Thrown (fun s => Any.Told A s F d) s ze #[mkText (divText op)] e t :=
  told_raise G error more (out_div_zero two still left right)
end
end LeanPython.VM.Kernel
