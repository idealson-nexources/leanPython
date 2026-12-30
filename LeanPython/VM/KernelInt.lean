/- Theorems about the evaluator that runs: comparisons, `if`, `elif`, `else`, and `+`, `-`, `*` on integers, by the quick paths and by the general one; then `Does`, which follows a
program statement by statement. After `KernelExc.lean`; nothing of the program imports this file. `docs/kernel.md` says what they rest on. -/
import LeanPython.VM.KernelExc
set_option autoImplicit false

namespace LeanPython.VM.Kernel
open M
open LeanPython.AST (BinOp CmpOp UnaryOp)

-- ------------------------------------------------------------
-- Comparisons
-- ------------------------------------------------------------

/-- The six comparisons of two integers. `Int` is of any size: small and large integers are one type here, and the choice between a word and GMP is the runtime's. -/
def intTest (op : CmpOp) (x y : Int) : Bool :=
  match op with | .lt => x < y | .ltE => x ≤ y | .gt => y < x | .gtE => y ≤ x | .eq => x == y | .notEq => x != y | _ => false
/-- Not `is`, `is not`, `in`, `not in`. -/
def ordered : CmpOp → Bool | .lt | .ltE | .gt | .gtE | .eq | .notEq => true | _ => false

/-- **Condition `a op b`, quick path**: under `if`, `while`, `not`, `and`…, the six comparisons of integers never leave `evalCond`. The answer is `intTest`; the world is the one that
the two operands leave, from left to right. -/
theorem cond_int (fr : Frame) (p : Nat) (op : CmpOp) (a b : E) (x y : Int) (w w1 w2 : World) (six : ordered op = true) (left : view (quick evalB fr a) w = .ok (.int x) w1)
    (right : view (quick evalB fr b) w1 = .ok (.int y) w2) : view (evalCond fr (.cmp p a #[(op, b)])) w = .ok (intTest op x y) w2 := by
  rw [evalCond.eq_def]
  cases op <;> first | exact absurd six (by decide) | simp [view_bind, left, right, End.next, view_pure, intTest, -bind_pure_comp]

theorem ordBool_int (op : CmpOp) (x y : Int) (six : ordered op = true) : ordBool op (decide (x < y)) (x == y) = intTest op x y := by
  cases op <;> first | exact absurd six (by decide) | skip
  all_goals
    simp only [ordBool, intTest, bne]
    try (rw [Bool.eq_iff_iff]; simp <;> omega)

/-- The general path of a comparison gives the same answer: `compareOp`, on two integers. -/
theorem compareOp_int (op : CmpOp) (x y : Int) (w : World) (six : ordered op = true) : view (compareOp op (.int x) (.int y)) w = .ok (.bool (intTest op x y)) w := by
  have same := ordBool_int op x y six
  cases op <;> first | exact absurd six (by decide) | simp only [compareOp, view_pure, same]

/-- `v` is an integer or a bool, exactly: not an instance of a class of the program that inherits from `int`, which may have a `__lt__` of its own. Its number is `intOf v`: `True` is 1, `False` is 0. -/
def whole? : Value → Bool | .int _ | .bool _ => true | _ => false
/-- **Two integers, two bools, or one of each: the comparison is that of their numbers**, and nothing else is read or written. No code of the program runs. -/
theorem compareOp_whole {op : CmpOp} {a b : Value} (six : ordered op = true) (ha : whole? a = true) (hb : whole? b = true) (w : World) :
    view (compareOp op a b) w = .ok (.bool (intTest op (intOf a) (intOf b))) w := by
  have same := ordBool_int op (intOf a) (intOf b) six
  cases a <;> first | (cases ha; done) | skip
  all_goals cases b <;> first | (cases hb; done) | skip
  all_goals cases op <;> first | exact absurd six (by decide) | (simp only [compareOp, numCmp, view_pure]; exact congrArg (fun t => End.ok (Value.bool t) w) same)
section
variable (fr : Frame) (p : Nat) {op : CmpOp} (six : ordered op = true) (e1 e2 : E) {a b : Value} (ha : whole? a = true) (hb : whole? b = true) (mixed : ¬∃ x y, a = .int x ∧ b = .int y) (w w1 w2 : World)
  (left : view (quick evalB fr e1) w = .ok a w1) (right : view (quick evalB fr e2) w1 = .ok b w2)
include six ha hb mixed left right
/-- `e1 op e2` where its value is wanted, one of the two a bool. For two integers: `value_cmp_quick`, `value_cmp_general`. -/
theorem value_cmp_bool : view (evalB fr (.cmp p e1 #[(op, e2)])) w = .ok (.bool (intTest op (intOf a) (intOf b))) (after (setPos p) w2) := by
  have general := compareOp_whole six ha hb (after (setPos p) w2)
  rw [evalB.eq_def]
  cases a <;> first | (cases ha; done) | skip
  all_goals cases b <;> first | (cases hb; done) | exact absurd ⟨_, _, rfl, rfl⟩ mixed | skip
  all_goals cases op <;> first | exact absurd six (by decide) | simp [view_bind, left, right, End.next, view_lift (setPos p), general, -bind_pure_comp]
/-- `if e1 op e2:`. -/
theorem cond_bool : view (evalCond fr (.cmp p e1 #[(op, e2)])) w = .ok (intTest op (intOf a) (intOf b)) (after (setPos p) w2) := by
  have general := compareOp_whole six ha hb (after (setPos p) w2)
  rw [evalCond.eq_def]
  cases a <;> first | (cases ha; done) | skip
  all_goals cases b <;> first | (cases hb; done) | exact absurd ⟨_, _, rfl, rfl⟩ mixed | skip
  all_goals cases op <;> first | exact absurd six (by decide) | simp [view_bind, left, right, End.next, view_lift (setPos p), general, truthy, view_pure, -bind_pure_comp]
end

/-- A comparison whose value is wanted (`c = a <= b`, `return a < b`), **quick path**: `<`, `>`, `==`. -/
theorem value_cmp_quick (fr : Frame) (p : Nat) (op : CmpOp) (a b : E) (x y : Int) (w w1 w2 : World) (three : op = .lt ∨ op = .gt ∨ op = .eq)
    (left : view (quick evalB fr a) w = .ok (.int x) w1) (right : view (quick evalB fr b) w1 = .ok (.int y) w2) :
    view (evalB fr (.cmp p a #[(op, b)])) w = .ok (.bool (intTest op x y)) w2 := by
  have made (b : Bool) : Value.ofBool b = .bool b := by cases b <;> rfl
  rw [evalB.eq_def]
  rcases three with rfl | rfl | rfl <;> simp [view_bind, left, right, End.next, view_pure, intTest, made, -bind_pure_comp]
/-- And **general path**: `<=`, `>=`, `!=` set the position and call `compareOp`. -/
theorem value_cmp_general (fr : Frame) (p : Nat) (op : CmpOp) (a b : E) (x y : Int) (w w1 w2 : World) (three : op = .ltE ∨ op = .gtE ∨ op = .notEq)
    (left : view (quick evalB fr a) w = .ok (.int x) w1) (right : view (quick evalB fr b) w1 = .ok (.int y) w2) :
    view (evalB fr (.cmp p a #[(op, b)])) w = .ok (.bool (intTest op x y)) (after (setPos p) w2) := by
  rw [evalB.eq_def]
  have six : ordered op = true := by rcases three with rfl | rfl | rfl <;> rfl
  have general := compareOp_int op x y (after (setPos p) w2) six
  rcases three with rfl | rfl | rfl <;> simp [view_bind, left, right, End.next, view_lift (setPos p), general, -bind_pure_comp]

/-- `if n:` for a variable that holds an integer: anything but zero. -/
theorem cond_loc_int (fr : Frame) (i p : Nat) (n : String) (x : Int) (w w1 : World) (read : view (rawLoc fr i) w = .ok (.int x) w1) :
    view (evalCond fr (.loc i n p)) w = .ok (x != 0) w1 := by
  rw [evalCond.eq_def]
  simp only [view_bind, quick_loc fr i p n w w1 _ read (by simp), End.next, truthy, view_pure]
theorem cond_not (fr : Frame) (p : Nat) (a : E) (t : Bool) (w w1 : World) (one : view (evalCond fr a) w = .ok t w1) : view (evalCond fr (.un p .not_ a)) w = .ok (!t) w1 := by
  rw [evalCond.eq_def]
  simp only [view_bind, one, End.next, view_pure]
/-- `a and b`: `b` is looked at only if `a` is true. -/
theorem cond_and (fr : Frame) (p : Nat) (a b : E) (t : Bool) (w w1 : World) (one : view (evalCond fr a) w = .ok t w1) :
    view (evalCond fr (.and_ p a b)) w = if t then view (evalCond fr b) w1 else .ok false w1 := by
  rw [evalCond.eq_def]
  cases t <;> simp only [view_bind, one, End.next, view_pure, Bool.false_eq_true, ↓reduceIte]
theorem cond_or (fr : Frame) (p : Nat) (a b : E) (t : Bool) (w w1 : World) (one : view (evalCond fr a) w = .ok t w1) :
    view (evalCond fr (.or_ p a b)) w = if t then .ok true w1 else view (evalCond fr b) w1 := by
  rw [evalCond.eq_def]
  cases t <;> simp only [view_bind, one, End.next, view_pure, Bool.false_eq_true, ↓reduceIte]

-- ------------------------------------------------------------
-- `if`, `elif`, `else`
-- ------------------------------------------------------------

/-- **`if c: a else: b`** when nothing waits: the condition once, then the block that it chooses, and that one only, whatever the other is. -/
theorem if_eq (fr : Frame) (c : E) (a b : Block) (t : Bool) (w w1 w2 : World) (quiet : says attending w = .ok false w1) (test : view (evalCond fr c) w1 = .ok t w2) :
    view (execB fr (.ite c a b)) w = view (execFrom fr (if t then a else b) 0) w2 := by
  rw [execB.eq_def]
  cases t <;> simp only [view_bind, quiet, test, End.next, Bool.false_eq_true, ↓reduceIte]
/-- The condition raises: no block runs. -/
theorem if_err (fr : Frame) (c : E) (a b : Block) (w w1 w2 : World) (quiet : says attending w = .ok false w1) (test : view (evalCond fr c) w1 = .err w2) :
    view (execB fr (.ite c a b)) w = .err w2 := by
  rw [execB.eq_def]
  simp only [view_bind, quiet, test, End.next, Bool.false_eq_true, ↓reduceIte]
/-- Without `else`, a false condition does nothing. -/
theorem if_skip (fr : Frame) (c : E) (a : Block) (lines : Array Nat) (susp : Bool) (w w1 w2 : World) (quiet : says attending w = .ok false w1)
    (test : view (evalCond fr c) w1 = .ok false w2) : view (execB fr (.ite c a (.mk #[] lines susp))) w = .ok .next w2 := by
  rw [if_eq fr c a _ false w w1 w2 quiet test]
  exact block_end fr #[] lines susp 0 (by simp) w2
/-- **`if c: a elif c': a' else: b`**, compiled as an `if` alone in the `else` of the other, when the first condition is false: the second one is asked, at its line, and chooses. -/
theorem elif_eq (fr : Frame) (c c' : E) (a a' b : Block) (lines : Array Nat) (susp : Bool) (t : Bool) (f : Flow) (w w1 w2 w3 w4 w5 u : World)
    (quiet : says attending w = .ok false w1) (test : view (evalCond fr c) w1 = .ok false w2) (quiet2 : says attending w2 = .ok false w3)
    (quiet3 : says attending (after (setPos lines[0]!) w3) = .ok false w4) (test2 : view (evalCond fr c') w4 = .ok t w5)
    (run : view (execFrom fr (if t then a' else b) 0) w5 = .ok f u) (goes : ∀ l, f ≠ .jump l) :
    view (execB fr (.ite c a (.mk #[.ite c' a' b] lines susp))) w = .ok f u := by
  rw [if_eq fr c a _ false w w1 w2 quiet test]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [block_eq fr #[.ite c' a' b] lines susp 0 (by simp) w2 w3 quiet2]
  have inner := if_eq fr c' a' b t _ w4 w5 quiet3 test2
  rw [run] at inner
  simp only [List.getElem_toArray, List.getElem_cons_zero, inner, End.next]
  cases f <;> first | rfl | exact absurd rfl (goes _) | exact block_end fr _ lines susp 1 (by simp) u

-- ------------------------------------------------------------
-- `+`, `-`, `*`
-- ------------------------------------------------------------

/-- The three operations that the evaluator does itself. -/
def intArith (op : BinOp) (x y : Int) : Int := match op with | .add => x + y | .sub => x - y | .mult => x * y | _ => 0
def threeOps : BinOp → Bool | .add | .sub | .mult => true | _ => false

/-- **`a op b` as a value, quick path**: two integers never leave `evalB`; no position is set. -/
theorem value_arith (fr : Frame) (p : Nat) (op : BinOp) (a b : E) (x y : Int) (w w1 w2 : World) (three : threeOps op = true) (left : view (quick evalB fr a) w = .ok (.int x) w1)
    (right : view (quick evalB fr b) w1 = .ok (.int y) w2) : view (evalB fr (.bin p op a b)) w = .ok (.int (intArith op x y)) w2 := by
  rw [evalB.eq_def]
  cases op <;> first | exact absurd three (by decide) | simp only [view_bind, left, right, End.next, view_pure, intArith]
/-- **The general path** gives the same integer: `binop`, by `builtinOp`, `primOp` and `intOp`. -/
theorem binop_int (op : BinOp) (x y : Int) (inplace : Bool) (w : World) (three : threeOps op = true) :
    view (binop op (.int x) (.int y) inplace) w = .ok (.int (intArith op x y)) w := by
  cases op <;> first | exact absurd three (by decide) | simp [binop, builtinOp, primOp, intOp, view_pure, intArith]
/-- And so does that of `x *= y`: `augment`, then `binop`. -/
theorem augment_int (op : BinOp) (x y : Int) (w : World) (three : threeOps op = true) : view (augment op (.int x) (.int y)) w = .ok (.int (intArith op x y)) w := by
  have general := binop_int op x y true w three
  cases op <;> first
    | exact absurd three (by decide)
    | (simp [augment, augment.reflected, intArith, view_pure]; done)
    | simpa [augment, augment.reflected] using general

/-- A variable takes an integer: written over the one that is there, when that one is small, alone, and the new one is small too (`slotIntPrim` says so)… -/
theorem setInt_in_place (fr : Frame) (i : Nat) (n : Int) (w t : World) (there : says (slotIntPrim fr.locals.ref i n) w = .ok true t) : view (setInt fr i n) w = .ok () t := by
  simp only [setInt, view_bind, there, End.next, Bool.not_true, Bool.false_eq_true, ↓reduceIte, view_pure]
/-- …and as a new object otherwise: a large integer always goes this way. -/
theorem setInt_new (fr : Frame) (i : Nat) (n : Int) (w t : World) (other : says (slotIntPrim fr.locals.ref i n) w = .ok false t) :
    view (setInt fr i n) w = .ok () (after (slotSet fr.locals.ref i (.int n)) t) := by
  simp only [setInt, view_bind, other, End.next, Bool.not_false, ↓reduceIte, view_lift (slotSet _ _ _)]

/-- **`v = a op b`, quick path**: the integer goes straight to the variable, by `setInt`. -/
theorem assign_arith (fr : Frame) (i p : Nat) (op : BinOp) (a b : E) (x y : Int) (w w1 w2 w3 : World) (three : threeOps op = true)
    (left : view (quick evalB fr a) w = .ok (.int x) w1) (right : view (quick evalB fr b) w1 = .ok (.int y) w2)
    (put : view (setInt fr i (intArith op x y)) w2 = .ok () w3) : view (execB fr (.assign #[.loc i] (.bin p op a b))) w = .ok .next w3 := by
  rw [execB.eq_def]
  cases op <;> first | exact absurd three (by decide) | (simp only [intArith] at put; simp [view_bind, left, right, put, End.next, view_pure, -bind_pure_comp])
/-- `v = e` for another expression. -/
theorem assign_eq (fr : Frame) (i : Nat) (e : E) (v : Value) (w w1 w2 : World) (other : ∀ p op a b, e ≠ .bin p op a b) (val : view (quick evalB fr e) w = .ok v w1)
    (quiet : says attending w1 = .ok false w2) : view (execB fr (.assign #[.loc i] e)) w = view (setLoc fr i v >>= fun _ => pure .next) w2 := by
  rw [execB.eq_def]
  cases e <;> first | exact absurd rfl (other _ _ _ _) | simp [view_bind, val, quiet, End.next, -bind_pure_comp]

/-- **`v += e` and `v -= e`, quick path**, by `setInt`. -/
theorem aug_quick (fr : Frame) (i back : Nat) (op : BinOp) (e : E) (x y : Int) (w w1 w2 w3 : World) (two : op = .add ∨ op = .sub)
    (var : view (rawLoc fr i) (after curPos.get w) = .ok (.int x) w1) (val : view (quick evalB fr e) w1 = .ok (.int y) w2)
    (put : view (setInt fr i (intArith op x y)) w2 = .ok () w3) : view (execB fr (.aug (.loc i) op e back)) w = .ok .next w3 := by
  rw [execB.eq_def]
  rcases two with rfl | rfl <;> (simp only [intArith] at put; simp [view_bind, view_lift curPos.get, getLoc, var, val, put, End.next, view_pure, -bind_pure_comp])
/-- **`v *= e`, general path**: the position is set, `augment` gives the product, and `setLoc` writes it. -/
theorem aug_mult (fr : Frame) (i back : Nat) (e : E) (x y : Int) (w w1 w2 w3 w4 : World) (var : view (rawLoc fr i) (after curPos.get w) = .ok (.int x) w1)
    (val : view (quick evalB fr e) w1 = .ok (.int y) w2) (put : view (setLoc fr i (.int (x * y))) (after (setPos (curPos.get w).val) w2) = .ok () w3)
    (quiet : says attending w3 = .ok false w4) : view (execB fr (.aug (.loc i) .mult e back)) w = .ok .next w4 := by
  rw [execB.eq_def]
  simp [view_bind, view_lift curPos.get, getLoc, var, val, view_lift (setPos _), augment_int .mult x y _ rfl, intArith, put, quiet, End.next, view_pure, -bind_pure_comp]

/-- `-e` for an integer: `evalRare`, then `unop`. -/
theorem value_neg (fr : Frame) (p : Nat) (e : E) (x : Int) (w w1 : World) (val : view (eval fr e) w = .ok (.int x) w1) :
    view (evalB fr (.un p .uSub e)) w = .ok (.int (-x)) (after (setPos p) w1) := by
  rw [evalB.eq_def]
  simp only
  rw [evalRare.eq_def]
  simp only [view_bind, val, End.next, view_lift (setPos p), unop, view_pure]

-- ------------------------------------------------------------
-- Programs, step by step
-- ------------------------------------------------------------

/-- From every world where `A` is true, `x` **ends**, with the value `a`, in a world where `B` is true. -/
def Does {α : Type} (A : World → Prop) (x : M α) (a : α) (B : World → Prop) : Prop := ∀ w, A w → ∃ t, view x w = .ok a t ∧ B t

/-- What the variables of a frame hold. -/
abbrev Vars := Nat → Value
def Vars.set (σ : Vars) (i : Nat) (v : Value) : Vars := fun j => if j = i then v else σ j
/-- The parameters have the arguments, and the other variables no value. -/
def Vars.of (args : Array Value) : Vars := fun i => args[i]?.getD .unbound
/-- Values whose end runs no code of a program, so that they can be written over in peace. -/
def light : Value → Bool | .unbound | .none | .bool _ | .int _ | .float _ | .str _ | .wide _ => true | _ => false

/-- `P σ`: the frame `fr` runs undisturbed (`Still`), and its variables hold `σ`. The laws of the primitives that read and write them.
`Fit`: the values that this run may put in a variable. They are not all values: a memory has an end, and what is read of a cell of a closure is what the cell holds. Whoever uses
this has to show `Fit` of each value that the program writes. -/
structure Locals (fr : Frame) (Fit : Value → Prop) (P : Vars → World → Prop) : Prop where
  still : ∀ σ, Still fr (P σ)
  place : ∀ σ, Keeps (P σ) curPos.get
  read : ∀ σ i w, i < fr.code.info.slotNames.size → P σ w → (slotGetPrim fr.locals.ref i w).val = σ i
  read_keeps : ∀ σ i, Keeps (P σ) (slotGetPrim fr.locals.ref i)
  put : ∀ σ i v w, i < fr.code.info.slotNames.size → light (σ i) = true → Fit v → P σ w → P (σ.set i v) (after (slotSet fr.locals.ref i v) w)
  /-- In place, or not at all. -/
  int : ∀ σ i n w, i < fr.code.info.slotNames.size → Fit (.int n) → P σ w →
    P (if (slotIntPrim fr.locals.ref i n w).val then σ.set i (.int n) else σ) (after (slotIntPrim fr.locals.ref i n) w)
/-- The same where `P` says nothing of the depth. -/
structure Slots (fr : Frame) (Fit : Value → Prop) (P : Vars → World → Prop) : Prop extends Locals fr Fit P where
  steady : ∀ σ, Steady fr (P σ)
  still := fun σ => (steady σ).toStill

section
variable {fr : Frame} {Fit : Value → Prop} {P : Vars → World → Prop} (slots : Locals fr Fit P) {σ : Vars}
include slots

theorem does_loc {i p : Nat} {n : String} (h : i < fr.code.info.slotNames.size) (value : σ i ≠ .unbound) : Does (P σ) (quick evalB fr (.loc i n p)) (σ i) (P σ) := fun w pw =>
  ⟨_, quick_loc fr i p n w _ _ (says_of _ w _ (slots.read σ i w h pw)) value, slots.read_keeps σ i w pw⟩
/-- The same where the evaluator does not go through `quick` (`-x`, an operand of `and`…). -/
theorem does_loc_eval {i p : Nat} {n : String} (h : i < fr.code.info.slotNames.size) (value : σ i ≠ .unbound) : Does (P σ) (eval fr (.loc i n p)) (σ i) (P σ) := by
  intro w pw
  refine ⟨_, ?_, slots.read_keeps σ i w pw⟩
  rw [eval.eq_1, evalB.eq_def]
  simp only [getLoc, view_bind, rawLoc, view_lift (slotGetPrim _ _), slots.read σ i w h pw, End.next, view_pure]
theorem does_setLoc {i : Nat} (v : Value) (h : i < fr.code.info.slotNames.size) (old : light (σ i) = true) (fits : Fit v) : Does (P σ) (setLoc fr i v) () (P (σ.set i v)) := fun w pw =>
  ⟨_, view_lift (slotSet fr.locals.ref i v) w, slots.put σ i v w h old fits pw⟩
/-- Both ways of `setInt`. -/
theorem does_setInt {i : Nat} (n : Int) (h : i < fr.code.info.slotNames.size) (old : light (σ i) = true) (fits : Fit (.int n)) :
    Does (P σ) (setInt fr i n) () (P (σ.set i (.int n))) := by
  intro w pw
  have one := slots.int σ i n w h fits pw
  cases e : (slotIntPrim fr.locals.ref i n w).val with
  | true => rw [e] at one; exact ⟨_, setInt_in_place fr i n w _ (says_of _ w _ e), one⟩
  | false => rw [e] at one; exact ⟨_, setInt_new fr i n w _ (says_of _ w _ e), slots.put σ i (.int n) _ h old fits one⟩
omit slots
theorem does_const {A : World → Prop} (v : Value) : Does A (quick evalB fr (.const v)) v A := fun w pw => ⟨w, quick_const fr v w, pw⟩

theorem does_cmp {A B C : World → Prop} {p : Nat} {op : CmpOp} {a b : E} {x y : Int} (six : ordered op = true) (left : Does A (quick evalB fr a) (.int x) B)
    (right : Does B (quick evalB fr b) (.int y) C) : Does A (evalCond fr (.cmp p a #[(op, b)])) (intTest op x y) C := by
  intro w aw; obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two, cu⟩ := right t bt
  exact ⟨u, cond_int fr p op a b x y w t u six one two, cu⟩
theorem does_arith {A B C : World → Prop} {p : Nat} {op : BinOp} {a b : E} {x y : Int} (three : threeOps op = true) (left : Does A (quick evalB fr a) (.int x) B)
    (right : Does B (quick evalB fr b) (.int y) C) : Does A (evalB fr (.bin p op a b)) (.int (intArith op x y)) C := by
  intro w aw; obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two, cu⟩ := right t bt
  exact ⟨u, value_arith fr p op a b x y w t u three one two, cu⟩
theorem does_neg {A B : World → Prop} {p : Nat} {e : E} {x : Int} (steady : Still fr B) (val : Does A (eval fr e) (.int x) B) :
    Does A (evalB fr (.un p .uSub e)) (.int (-x)) B := by
  intro w aw; obtain ⟨t, one, bt⟩ := val w aw
  exact ⟨_, value_neg fr p e x w t one, steady.pos_keeps p _ bt⟩
/-- An `if`: whoever proves something of it has the block that the condition chooses to follow, and no other. -/
theorem does_if {A B C : World → Prop} {c : E} {a b : Block} {t : Bool} {f : Flow} (steady : Still fr A) (test : Does A (evalCond fr c) t B)
    (run : Does B (execFrom fr (if t then a else b) 0) f C) : Does A (execB fr (.ite c a b)) f C := by
  intro w aw; obtain ⟨t1, one, b1⟩ := test _ (steady.quiet_keeps _ aw); obtain ⟨u, two, cu⟩ := run t1 b1
  exact ⟨u, (if_eq fr c a b t w _ t1 (says_of attending _ _ (steady.quiet _ aw)) one).trans two, cu⟩
theorem does_assign_arith {A B C D : World → Prop} {i p : Nat} {op : BinOp} {a b : E} {x y : Int} (three : threeOps op = true) (left : Does A (quick evalB fr a) (.int x) B)
    (right : Does B (quick evalB fr b) (.int y) C) (put : Does C (setInt fr i (intArith op x y)) () D) : Does A (execB fr (.assign #[.loc i] (.bin p op a b))) .next D := by
  intro w aw; obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two, cu⟩ := right t bt; obtain ⟨v, three', dv⟩ := put u cu
  exact ⟨v, assign_arith fr i p op a b x y w t u v three one two three', dv⟩
theorem does_assign {A B C : World → Prop} {i : Nat} {e : E} {v : Value} (other : ∀ p op a b, e ≠ .bin p op a b) (steady : Still fr B) (val : Does A (quick evalB fr e) v B)
    (put : Does B (setLoc fr i v) () C) : Does A (execB fr (.assign #[.loc i] e)) .next C := by
  intro w aw; obtain ⟨t, one, bt⟩ := val w aw; obtain ⟨u, two, cu⟩ := put _ (steady.quiet_keeps _ bt)
  refine ⟨u, ?_, cu⟩
  rw [assign_eq fr i e v w t _ other one (says_of attending _ _ (steady.quiet _ bt)), view_bind, two]
  exact view_pure ..
theorem does_ret {A B : World → Prop} {e : E} {v : Value} (steady : Still fr B) (val : Does A (quick evalB fr e) v B) : Does A (execB fr (.ret e)) (.ret v) B := by
  intro w aw; obtain ⟨t, one, bt⟩ := val w aw
  exact ⟨_, ret_eq fr e w t _ v one (says_of attending _ _ (steady.quiet _ bt)), steady.quiet_keeps _ bt⟩

/-- A block: one statement, then the others. -/
theorem does_step {A B C : World → Prop} {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {f : Flow} (h : i < ss.size) (steady : Still fr A)
    (one : Does A (execB fr ss[i]) .next B) (rest : Does B (execFrom fr (.mk ss lines susp) (i + 1)) f C) : Does A (execFrom fr (.mk ss lines susp) i) f C := by
  intro w aw; obtain ⟨t, run, bt⟩ := one _ (steady.pos_keeps lines[i]! _ (steady.quiet_keeps _ aw)); obtain ⟨u, more, cu⟩ := rest t bt
  exact ⟨u, (block_next fr ss lines susp i h w _ t (says_of attending _ _ (steady.quiet _ aw)) run).trans more, cu⟩
theorem does_end {A : World → Prop} {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} (h : ¬i < ss.size) : Does A (execFrom fr (.mk ss lines susp) i) .next A := fun w aw =>
  ⟨w, block_end fr ss lines susp i h w, aw⟩
/-- A block of one statement ends as it does. -/
theorem does_only {A B : World → Prop} {s : S} {lines : Array Nat} {susp : Bool} {f : Flow} (steady : Still fr A) (goes : ∀ l, f ≠ .jump l) (one : Does A (execB fr s) f B) :
    Does A (execFrom fr (.mk #[s] lines susp) 0) f B := by
  intro w aw; obtain ⟨t, run, bt⟩ := one _ (steady.pos_keeps lines[0]! _ (steady.quiet_keeps _ aw))
  refine ⟨t, ?_, bt⟩
  rw [block_eq fr #[s] lines susp 0 (by simp) w _ (says_of attending _ _ (steady.quiet _ aw))]
  simp only [List.getElem_toArray, List.getElem_cons_zero, run, End.next]
  cases f <;> first | rfl | exact absurd rfl (goes _) | exact block_end fr _ lines susp 1 (by simp) t
/-- The body of a function: one statement, then the others. -/
theorem does_body {A B C : World → Prop} {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {v : Value} (h : i < ss.size) (steady : Still fr A) (other : ∀ e, ss[i] ≠ .ret e)
    (one : Does A (execB fr ss[i]) .next B) (rest : Does B (bodyFrom fr (.mk ss lines susp) (i + 1)) v C) : Does A (bodyFrom fr (.mk ss lines susp) i) v C := by
  intro w aw; obtain ⟨t, run, bt⟩ := one _ (steady.pos_keeps lines[i]! _ (steady.quiet_keeps _ aw)); obtain ⟨u, more, cu⟩ := rest t bt
  exact ⟨u, (body_next fr ss lines susp i h w _ t other (says_of attending _ _ (steady.quiet _ aw)) run).trans more, cu⟩
theorem does_return {A B : World → Prop} {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {e : E} {v : Value} (h : i < ss.size) (at_ : ss[i] = .ret e) (before : Still fr A)
    (then_ : Still fr B) (val : Does A (quick evalB fr e) v B) : Does A (bodyFrom fr (.mk ss lines susp) i) v B := by
  intro w aw; obtain ⟨t, run, bt⟩ := val _ (before.pos_keeps lines[i]! _ (before.quiet_keeps _ aw))
  exact ⟨_, body_ret fr ss lines susp i h e at_ w _ t _ v (says_of attending _ _ (before.quiet _ aw)) run (says_of attending _ _ (then_.quiet _ bt)), then_.quiet_keeps _ bt⟩
include slots
/-- `v += e`, `v -= e`. -/
theorem does_aug {C : World → Prop} {i back : Nat} {op : BinOp} {e : E} {x y : Int} (h : i < fr.code.info.slotNames.size) (two : op = .add ∨ op = .sub) (var : σ i = .int x)
    (val : Does (P σ) (quick evalB fr e) (.int y) (P σ)) (put : Does (P σ) (setInt fr i (intArith op x y)) () C) : Does (P σ) (execB fr (.aug (.loc i) op e back)) .next C := by
  intro w pw
  have p1 := slots.place σ w pw
  obtain ⟨t, one, pt⟩ := val _ (slots.read_keeps σ i _ p1); obtain ⟨u, last, cu⟩ := put t pt
  exact ⟨u, aug_quick fr i back op e x y w _ t u two (says_of _ _ _ ((slots.read σ i _ h p1).trans var)) one last, cu⟩
end

/-- `call_body` for a body of which a `Does` is known. -/
theorem call_does (r : U) (args : Array Value) (kw : Kw) (fr : Frame) (d : Nat) (v : Value) (P P' : World → Prop) (steady : Steady fr P) (steady' : Steady fr P')
    (w w1 w2 : World) (usual : says (usualCall r args kw tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val) (body : Does P (bodyFrom fr fr.code.body 0) v P')
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) {R : World → Prop} (held : ∀ w, P' w → R w)
    (look : Keeps R attending) (back : Keeps R (setPosPrim depth.ref d)) (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    ∃ u, view (callFunc r args kw) w = .ok v u ∧ Reads depth d u ∧ R u :=
  call_body r args kw fr d v P P' R steady steady' w w1 w2 usual opened start deep room
    (fun s ps => by obtain ⟨t, run, pt⟩ := body s ps; exact ⟨t, run, pt, held t pt⟩) written calm look back

/-- **A whole call with three ways.** For
```
def f(a, b):
    if a < b:
        r = a + b
    elif a == b:
        r = a * b
    else:
        r = a - b
    return r
```
and two integers of any size: `f(a, b)` is the result of the branch that the comparisons choose, and the depth is that of the caller. -/
theorem call_three_ways (r : U) (fr : Frame) (d : Nat) (a b : Int) (Fit : Value → Prop) (P : Vars → World → Prop) (slots : Slots fr Fit P)
    (size : fr.code.info.slotNames.size = 3) (fits : Fit (.int (if a < b then a + b else if a = b then a * b else a - b)))
    (p1 p2 p3 p4 p5 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : Nat) (na nb nr : String) (l0 l1 l2 l3 l4 : Array Nat) (s0 s1 s2 s3 s4 : Bool)
    (code : fr.code.body = .mk #[
      .ite (.cmp p1 (.loc 0 na q1) #[(.lt, .loc 1 nb q2)]) (.mk #[.assign #[.loc 2] (.bin p2 .add (.loc 0 na q3) (.loc 1 nb q4))] l1 s1) (.mk #[
        .ite (.cmp p3 (.loc 0 na q5) #[(.eq, .loc 1 nb q6)]) (.mk #[.assign #[.loc 2] (.bin p4 .mult (.loc 0 na q7) (.loc 1 nb q8))] l3 s3)
          (.mk #[.assign #[.loc 2] (.bin p5 .sub (.loc 0 na q9) (.loc 1 nb q10))] l4 s4)] l2 s2),
      .ret (.loc 2 nr q11)] l0 s0)
    (w w1 w2 : World) (usual : says (usualCall r #[.int a, .int b] #[] tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r #[.int a, .int b] curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P (.of #[.int a, .int b]) w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val)
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) {R : World → Prop} (held : ∀ σ w, P σ w → R w)
    (look : Keeps R attending) (back : Keeps R (setPosPrim depth.ref d)) (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    ∃ u, view (callFunc r #[.int a, .int b] #[]) w = .ok (.int (if a < b then a + b else if a = b then a * b else a - b)) u ∧ Reads depth d u ∧ R u := by
  let σ : Vars := .of #[.int a, .int b]
  have st (σ) := (slots.steady σ).toStill
  have get0 (q : Nat) : Does (P σ) (quick evalB fr (.loc 0 na q)) (.int a) (P σ) := does_loc slots.toLocals (by omega) (by simp [σ, Vars.of])
  have get1 (q : Nat) : Does (P σ) (quick evalB fr (.loc 1 nb q)) (.int b) (P σ) := does_loc slots.toLocals (by omega) (by simp [σ, Vars.of])
  have way {p : Nat} (op : BinOp) (three : threeOps op = true) (q q' : Nat) (l : Array Nat) (s : Bool) (fits : Fit (.int (intArith op a b))) :
      Does (P σ) (execFrom fr (.mk #[.assign #[.loc 2] (.bin p op (.loc 0 na q) (.loc 1 nb q'))] l s) 0) .next (P (σ.set 2 (.int (intArith op a b)))) :=
    does_only (st σ) (by simp) (does_assign_arith three (get0 q) (get1 q') (does_setInt slots.toLocals _ (by omega) rfl fits))
  let v : Int := if a < b then a + b else if a = b then a * b else a - b
  have choice : Does (P σ) (execB fr (.ite (.cmp p1 (.loc 0 na q1) #[(.lt, .loc 1 nb q2)]) (.mk #[.assign #[.loc 2] (.bin p2 .add (.loc 0 na q3) (.loc 1 nb q4))] l1 s1) (.mk #[
        .ite (.cmp p3 (.loc 0 na q5) #[(.eq, .loc 1 nb q6)]) (.mk #[.assign #[.loc 2] (.bin p4 .mult (.loc 0 na q7) (.loc 1 nb q8))] l3 s3)
          (.mk #[.assign #[.loc 2] (.bin p5 .sub (.loc 0 na q9) (.loc 1 nb q10))] l4 s4)] l2 s2))) .next (P (σ.set 2 (.int v))) := by
    refine does_if (st σ) (does_cmp rfl (get0 _) (get1 _)) ?_
    by_cases less : a < b
    · simpa [intTest, v, less, intArith] using way .add rfl q3 q4 l1 s1 (by simpa [less, intArith] using fits)
    · simp only [intTest, less, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine does_only (st σ) (by simp) (does_if (st σ) (does_cmp rfl (get0 _) (get1 _)) ?_)
      by_cases same : a = b
      · simpa [intTest, v, less, same, intArith] using way .mult rfl q7 q8 l3 s3 (by simpa [less, same, intArith] using fits)
      · simpa [intTest, v, less, same, intArith] using way .sub rfl q9 q10 l4 s4 (by simpa [less, same, intArith] using fits)
  have body : Does (P σ) (bodyFrom fr fr.code.body 0) (.int v) (P (σ.set 2 (.int v))) := by
    rw [code]
    exact does_body (by simp) (st σ) (fun e h => by cases h) choice (does_return (by simp) rfl (st _) (st _) (does_loc slots.toLocals (by omega) (by simp [Vars.set])))
  exact call_does r _ #[] fr d _ (P σ) _ (slots.steady _) (slots.steady _) w w1 w2 usual opened start deep room body written (held _) look back calm

end LeanPython.VM.Kernel
