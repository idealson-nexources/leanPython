/- Two texts, each in either form (`docs/texts.md`): `==`, `!=`, `in` and `not in`, as a value and as a condition, then `a + b`, and the truth of one text. After `KernelInt.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelInt
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open M
open LeanPython.AST (BinOp CmpOp)

/-- What `x == y` and `x != y` are, for two texts. -/
def textTest (op : CmpOp) (x y : String) : Bool := match op with | .eq => x == y | _ => x != y

/-- The two forms of a text. -/
theorem text_forms {v : Value} {x : String} (h : v.text? = some x) : v = .wide x ∨ ∃ plain, v = .text ⟨x, plain⟩ := by
  cases v with
  | text t => cases h; exact .inr ⟨t.2, rfl⟩
  | wide _ => cases h; exact .inl rfl
  | _ => cases h

/-- **Two texts are compared by what they hold**, whatever object each is: the four pairs of forms. No code of the program runs. -/
theorem compareOp_text {op : CmpOp} (two : op = .eq ∨ op = .notEq) {a b : Value} {x y : String} (ha : a.text? = some x) (hb : b.text? = some y) (w : World) :
    view (compareOp op a b) w = .ok (.bool (textTest op x y)) w := by
  rcases text_forms ha with rfl | ⟨_, rfl⟩ <;> rcases text_forms hb with rfl | ⟨_, rfl⟩ <;> rcases two with rfl | rfl <;> simp only [compareOp, textTest, view_pure]
section
variable (fr : Frame) (p : Nat) {op : CmpOp} (two : op = .eq ∨ op = .notEq) (e1 e2 : E) {a b : Value} {x y : String} (ha : a.text? = some x) (hb : b.text? = some y) (w w1 w2 : World)
  (left : view (quick evalB fr e1) w = .ok a w1) (right : view (quick evalB fr e2) w1 = .ok b w2)
include two ha hb left right
/-- `e1 == e2` where its value is wanted. -/
theorem value_cmp_text : view (evalB fr (.cmp p e1 #[(op, e2)])) w = .ok (.bool (textTest op x y)) (after (setPos p) w2) := by
  have general := compareOp_text two ha hb (after (setPos p) w2)
  rw [evalB.eq_def]
  rcases text_forms ha with rfl | ⟨_, rfl⟩ <;> rcases text_forms hb with rfl | ⟨_, rfl⟩ <;> rcases two with rfl | rfl <;> simp [view_bind, left, right, End.next, view_lift (setPos p), general, -bind_pure_comp]
/-- `if e1 == e2:`. -/
theorem cond_text : view (evalCond fr (.cmp p e1 #[(op, e2)])) w = .ok (textTest op x y) (after (setPos p) w2) := by
  have general := compareOp_text two ha hb (after (setPos p) w2)
  rw [evalCond.eq_def]
  rcases text_forms ha with rfl | ⟨_, rfl⟩ <;> rcases text_forms hb with rfl | ⟨_, rfl⟩ <;> rcases two with rfl | rfl <;> simp [view_bind, left, right, End.next, view_lift (setPos p), general, truthy, view_pure, -bind_pure_comp]
end
section
variable {fr : Frame} {A B C : World → Prop} {p : Nat} {op : CmpOp} (two : op = .eq ∨ op = .notEq) {e1 e2 : E} {a b : Value} {x y : String} (ha : a.text? = some x) (hb : b.text? = some y)
  (left : Does A (quick evalB fr e1) a B) (right : Does B (quick evalB fr e2) b C) (pos : Keeps C (setPos p))
include two ha hb left right pos
/-- The same, for a program followed statement by statement: as a condition, and as a value. -/
theorem does_cmp_text : Does A (evalCond fr (.cmp p e1 #[(op, e2)])) (textTest op x y) C := fun w aw => by
  obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two_, cu⟩ := right t bt
  exact ⟨_, cond_text fr p two e1 e2 ha hb w t u one two_, pos _ cu⟩
theorem does_value_text : Does A (quick evalB fr (.cmp p e1 #[(op, e2)])) (.bool (textTest op x y)) C := fun w aw => by
  obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two_, cu⟩ := right t bt
  exact ⟨_, value_cmp_text fr p two e1 e2 ha hb w t u one two_, pos _ cu⟩
end

-- ------------------------------------------------------------
-- `x in t`, `x not in t`
-- ------------------------------------------------------------

/-- What `x in t` answers for two texts: a function of what they hold and of their forms, **not of the world**. `findPoints` is written in Lean; `findBytes` asks C (`memmem`), of which the kernel knows nothing more:
no theorem here says for which texts the answer is yes. -/
def textIn (t x : Value) : Bool :=
  match t, x with
  | .str t, .str x => (findBytes t.toUTF8 x.toUTF8 0).isSome  -- one form: the others are below
  | .str _, _ => false  -- `x` has a mark, and `t` has none
  | .wide t, x => (findPoints (points t) (points (x.text?.getD "")) 0).isSome
  | _, _ => false
/-- **`x in t` for two texts gives a bool, leaves the world as it is, and runs no code of the program.** -/
theorem contains_text {t x : Value} {s p : String} (ht : t.text? = some s) (hx : x.text? = some p) (w : World) : view (contains t x) w = .ok (textIn t x) w := by
  rw [contains.eq_def]
  rcases text_forms ht with rfl | ⟨_, rfl⟩ <;> rcases text_forms hx with rfl | ⟨_, rfl⟩ <;> simp only [Value.prim, textIn, view_pure] <;> rfl
/-- `in`, or `not in`. -/
def inTest (op : CmpOp) (x t : Value) : Bool := match op with | .in_ => textIn t x | _ => !textIn t x
theorem compareOp_in {op : CmpOp} (two : op = .in_ ∨ op = .notIn) {t x : Value} {s p : String} (hx : x.text? = some p) (ht : t.text? = some s) (w : World) :
    view (compareOp op x t) w = .ok (.bool (inTest op x t)) w := by
  rcases two with rfl | rfl <;> simp only [compareOp, inTest, view_bind, contains_text ht hx, End.next, view_pure]
section
variable {fr : Frame} {A B C : World → Prop} {p : Nat} {op : CmpOp} (two : op = .in_ ∨ op = .notIn) {e1 e2 : E} {x t : Value} {s q : String} (hx : x.text? = some q) (ht : t.text? = some s)
  (left : Does A (quick evalB fr e1) x B) (right : Does B (quick evalB fr e2) t C) (pos : Keeps C (setPos p))
include two hx ht left right pos
/-- `if x in t:`. -/
theorem does_in_text : Does A (evalCond fr (.cmp p e1 #[(op, e2)])) (inTest op x t) C := fun w aw => by
  obtain ⟨u, one, bu⟩ := left w aw; obtain ⟨z, two_, cz⟩ := right u bu
  refine ⟨_, ?_, pos z cz⟩
  have general := compareOp_in two hx ht (after (setPos p) z)
  rw [evalCond.eq_def]
  rcases two with rfl | rfl <;> simp [view_bind, one, two_, End.next, view_lift (setPos p), general, truthy, view_pure, -bind_pure_comp]
/-- `x in t` where its value is wanted. -/
theorem does_value_in : Does A (quick evalB fr (.cmp p e1 #[(op, e2)])) (.bool (inTest op x t)) C := fun w aw => by
  obtain ⟨u, one, bu⟩ := left w aw; obtain ⟨z, two_, cz⟩ := right u bu
  refine ⟨_, ?_, pos z cz⟩
  have general := compareOp_in two hx ht (after (setPos p) z)
  show view (evalB fr _) w = _
  rw [evalB.eq_def]
  rcases two with rfl | rfl <;> simp [view_bind, one, two_, End.next, view_lift (setPos p), general, -bind_pure_comp]
end

-- ------------------------------------------------------------
-- `a + b`
-- ------------------------------------------------------------

/-- `x` gives `a` in a world where `B` is true, or ends as `MemoryError` does when it is raised from a world of `B`. -/
def OrMemory {α : Type} (A : World → Prop) (x : M α) (a : α) (B : World → Prop) : Prop :=
  ∀ w, A w → (∃ t, view x w = .ok a t ∧ B t) ∨ ∃ u t, B u ∧ view (outOfMemory : M Unit) u = .err t ∧ view x w = .err t
/-- What asks the system for room keeps `P`. Asked from 2 MB on only. -/
def Roomy (P : World → Prop) : Prop := ∀ n, Keeps P (sizeOk.tryRoom n)
theorem memory_ends (w : World) {α : Type} : ∃ t, view (outOfMemory : M Unit) w = .err t ∧ view (outOfMemory : M α) w = .err t :=
  ⟨_, by unfold outOfMemory; simp only [view_bind, view_lift, End.next, view_throw]; rfl, by unfold outOfMemory; simp only [view_bind, view_lift, End.next, view_throw]⟩
/-- **`sizeOk` does nothing for what is not large**, whatever the world. -/
theorem sizeOk_small {n each : Nat} (small : n * each ≤ 0x200000) (w : World) : view (sizeOk n each) w = .ok () w := by
  unfold sizeOk; simp only [show ¬ n * each > 0x200000 by omega, ↓reduceIte, view_pure]
section
variable {P : World → Prop} (room : Roomy P)
include room
/-- Else it asks, and raises `MemoryError` if the answer is no. -/
theorem does_sizeOk (n each : Nat) : OrMemory P (sizeOk n each) () P := fun w pw => by
  by_cases small : n * each ≤ 0x200000
  · exact .inl ⟨w, sizeOk_small small w, pw⟩
  · have run : view (sizeOk n each) w = if (sizeOk.tryRoom (n * each) w).val then .ok () (after (sizeOk.tryRoom (n * each)) w) else view (outOfMemory : M Unit) (after (sizeOk.tryRoom (n * each)) w) := by
      unfold sizeOk
      simp only [show n * each > 0x200000 by omega, ↓reduceIte, view_bind, view_lift, End.next]
      cases (sizeOk.tryRoom (n * each) w).val <;> simp [view_pure]
    cases yes : (sizeOk.tryRoom (n * each) w).val
    · obtain ⟨t, stop, _⟩ := memory_ends (after (sizeOk.tryRoom (n * each)) w) (α := Unit)
      exact .inr ⟨_, t, room _ w pw, stop, by rw [run, yes]; exact stop⟩
    · exact .inl ⟨_, by rw [run, yes]; rfl, room _ w pw⟩
theorem does_textRoom (s : String) (n : Nat) : OrMemory P (textRoom s n) () P := does_sizeOk room _ 1
/-- **`a + b` for two texts gives a text that holds the one, then the other**, or raises `MemoryError`; no code of the program runs. `inplace`: `a += b`. -/
theorem does_add_text {a b : Value} {x y : String} (ha : a.text? = some x) (hb : b.text? = some y) (inplace : Bool) : ∃ c : Value, c.text? = some (x ++ y) ∧ OrMemory P (binop .add a b inplace) c P := by
  have at_once (c : Value) (run : ∀ w, view (binop .add a b inplace) w = .ok c w) : OrMemory P (binop .add a b inplace) c P := fun w pw => .inl ⟨w, run w, pw⟩
  have asks (c : Value) (run : ∀ w, view (binop .add a b inplace) w = (view (textRoom x y.utf8ByteSize) w).next .err fun _ t => .ok c t) : OrMemory P (binop .add a b inplace) c P := fun w pw => by
    rcases does_textRoom room x y.utf8ByteSize w pw with ⟨t, ok, pt⟩ | ⟨u, t, pu, stop, err⟩
    · exact .inl ⟨t, by rw [run, ok]; rfl, pt⟩
    · exact .inr ⟨u, t, pu, stop, by rw [run, err]; rfl⟩
  have yes : (BinOp.add == BinOp.add) = true := rfl
  by_cases ey : y.isEmpty = true
  · have e : y = "" := by simpa using ey
    refine ⟨a, by rw [ha, e]; simp, at_once _ fun w => ?_⟩
    rcases text_forms ha with rfl | ⟨_, rfl⟩ <;> rcases text_forms hb with rfl | ⟨_, rfl⟩ <;> simp only [binop, builtinOp, primOp, view_bind, view_pure, yes, ey, End.next, Bool.not_false, Bool.and_self, ↓reduceIte]
  by_cases ex : x.isEmpty = true
  · have e : x = "" := by simpa using ex
    refine ⟨b, by rw [hb, e]; simp, at_once _ fun w => ?_⟩
    rcases text_forms ha with rfl | ⟨_, rfl⟩ <;> rcases text_forms hb with rfl | ⟨_, rfl⟩ <;> simp only [binop, builtinOp, primOp, view_bind, view_pure, yes, ey, ex, End.next, Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  rcases text_forms ha with rfl | ⟨px, rfl⟩ <;> rcases text_forms hb with rfl | ⟨py, rfl⟩
  · refine ⟨.wide (x ++ y), rfl, asks _ fun w => ?_⟩
    simp only [binop, builtinOp, primOp, view_bind, view_pure, yes, ey, ex, Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]; cases view (textRoom x y.utf8ByteSize) w <;> rfl
  · refine ⟨.wide (x ++ y), rfl, asks _ fun w => ?_⟩
    simp only [binop, builtinOp, primOp, view_bind, view_pure, yes, ey, ex, Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]; cases view (textRoom x y.utf8ByteSize) w <;> rfl
  · refine ⟨.wide (x ++ y), rfl, asks _ fun w => ?_⟩
    simp only [binop, builtinOp, primOp, view_bind, view_pure, yes, ey, ex, Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]; cases view (textRoom x y.utf8ByteSize) w <;> rfl
  · refine ⟨.str (x ++ y) (h := px.append py), rfl, asks _ fun w => ?_⟩
    simp only [binop, builtinOp, primOp, view_bind, view_pure, yes, ey, ex, Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]; cases view (textRoom x y.utf8ByteSize) w <;> rfl
/-- The same in a program: `e1 + e2`, where nothing waits. -/
theorem does_value_add {fr : Frame} {A B : World → Prop} {p : Nat} {e1 e2 : E} {a b : Value} {x y : String} (ha : a.text? = some x) (hb : b.text? = some y)
    (left : Does A (quick evalB fr e1) a B) (right : Does B (quick evalB fr e2) b P) (pos : Keeps P (setPos p)) (quiet : ∀ w, P w → (attending w).val = false) (quiet_keeps : Keeps P attending) :
    ∃ c : Value, c.text? = some (x ++ y) ∧ OrMemory A (quick evalB fr (.bin p .add e1 e2)) c P := by
  obtain ⟨c, is, adds⟩ := does_add_text room ha hb false
  refine ⟨c, is, fun w aw => ?_⟩
  obtain ⟨u, one, bu⟩ := left w aw; obtain ⟨z, two_, pz⟩ := right u bu
  have run : view (quick evalB fr (.bin p .add e1 e2)) w = (view (binop .add a b false) (after (setPos p) z)).next .err fun v t => (says attending t).next .err fun s t => if s then (view (memSee v) t).next .err fun _ t => .ok v t else .ok v t := by
    show view (evalB fr _) w = _
    rw [evalB.eq_def]
    rcases text_forms ha with rfl | ⟨_, rfl⟩ <;> rcases text_forms hb with rfl | ⟨_, rfl⟩ <;>
      (simp only [view_bind, one, two_, End.next, view_lift (setPos p)]
       cases view (binop .add _ _ false) (after (setPos p) z) with
       | ok v t => simp only [says]; cases view (liftM attending : M Bool) t with
         | ok s t => cases s <;> simp [view_bind, view_pure, End.next, -bind_pure_comp]
         | _ => rfl
       | _ => rfl)
  rcases adds _ (pos z pz) with ⟨t, ok, pt⟩ | ⟨u, t, pu, stop, err⟩
  · exact .inl ⟨after attending t, by rw [run, ok]; simp only [End.next, says_of attending t false (quiet t pt)]; rfl, quiet_keeps t pt⟩
  · exact .inr ⟨u, t, pu, stop, by rw [run, err]; rfl⟩
end

-- ------------------------------------------------------------
-- `if s:`
-- ------------------------------------------------------------

/-- Is it not empty? Of a `.wide`: has it code points? A program has none that is empty; the type of `Value` does not say so. -/
def textTrue : Value → Bool | .str s => !s.isEmpty | .wide s => (points s).size != 0 | _ => false
/-- **The truth of a text**, in either form: it depends on the text alone, and no code of the program runs. -/
theorem truthy_text {v : Value} {x : String} (h : v.text? = some x) (w : World) : view (truthy v) w = .ok (textTrue v) w := by
  rcases text_forms h with rfl | ⟨_, rfl⟩
  · simp only [truthy, lenOpt, textTrue, view_bind, view_pure, End.next]; congr 1
  · simp only [truthy, textTrue, view_pure]
/-- `if s:` for a variable that holds a text. -/
theorem cond_loc_text (fr : Frame) (i p : Nat) (n : String) {v : Value} {x : String} (h : v.text? = some x) (w w1 : World) (read : view (rawLoc fr i) w = .ok v w1) :
    view (evalCond fr (.loc i n p)) w = .ok (textTrue v) w1 := by
  have one : view (quick evalB fr (.loc i n p)) w = .ok v w1 := quick_loc fr i p n w w1 _ read (by rcases text_forms h with rfl | ⟨_, rfl⟩ <;> simp)
  rw [evalCond.eq_def]
  rcases text_forms h with rfl | ⟨_, rfl⟩ <;> simp only [view_bind, one, End.next] <;> exact truthy_text h w1
end LeanPython.VM.Kernel
