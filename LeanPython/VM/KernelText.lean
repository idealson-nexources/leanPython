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
variable {fr : Frame} {A B C : World → Prop} {p : Nat} {op : CmpOp} (six : ordered op = true) {e1 e2 : E} {a b : Value} (ha : whole? a = true) (hb : whole? b = true) (mixed : ¬∃ x y, a = .int x ∧ b = .int y)
  (left : Does A (quick evalB fr e1) a B) (right : Does B (quick evalB fr e2) b C) (pos : Keeps C (setPos p))
include six ha hb mixed left right pos
/-- **A bool and an integer, or two bools** (`compareOp_whole`), for a program followed statement by statement: as a condition, and as a value. -/
theorem does_cmp_bool : Does A (evalCond fr (.cmp p e1 #[(op, e2)])) (intTest op (intOf a) (intOf b)) C := fun w aw => by
  obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two_, cu⟩ := right t bt
  exact ⟨_, cond_bool fr p six e1 e2 ha hb mixed w t u one two_, pos _ cu⟩
theorem does_value_bool : Does A (quick evalB fr (.cmp p e1 #[(op, e2)])) (.bool (intTest op (intOf a) (intOf b))) C := fun w aw => by
  obtain ⟨t, one, bt⟩ := left w aw; obtain ⟨u, two_, cu⟩ := right t bt
  exact ⟨_, value_cmp_bool fr p six e1 e2 ha hb mixed w t u one two_, pos _ cu⟩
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

/-- What `x in t` answers for two texts: a function of what they hold and of their forms, **not of the world**. `findPoints` is written in Lean; `findBytes` asks C (`memmem`), of which the kernel knows nothing more (`hasText`, which runs, gives the same answer by its type):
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
  rcases text_forms ht with rfl | ⟨_, rfl⟩ <;> rcases text_forms hx with rfl | ⟨_, rfl⟩ <;> simp only [Value.prim, textIn, view_pure, hasText_eq] <;> rfl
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
structure Roomy (P : World → Prop) : Prop where
  asks : ∀ n, Keeps P (sizeOk.tryRoom n)
  /-- To see how much a text will take when it grows in place looks at the count of the text and at the room that it has: it writes nothing, and its answer follows from no world. -/
  grows : ∀ s n, Keeps P (textGrowth s n)
theorem memory_ends (w : World) {α : Type} : ∃ t, view (outOfMemory : M Unit) w = .err t ∧ view (outOfMemory : M α) w = .err t :=
  ⟨_, by unfold outOfMemory; simp only [view_bind, view_lift, End.next, view_throw]; rfl, by unfold outOfMemory; simp only [view_bind, view_lift, End.next, view_throw]⟩
/-- **`sizeOk` does nothing for what is not large**, whatever the world. -/
theorem sizeOk_small {n each : Nat} (small : n * each ≤ 0x200000) (w : World) : view (sizeOk n each) w = .ok () w := by
  unfold sizeOk; simp only [show ¬ n * each > 0x200000 by omega, ↓reduceIte, view_pure]
section
variable {P : World → Prop}
/-- Else it asks, and raises `MemoryError` if the answer is no. -/
theorem does_sizeOk (asks : ∀ n, Keeps P (sizeOk.tryRoom n)) (n each : Nat) : OrMemory P (sizeOk n each) () P := fun w pw => by
  by_cases small : n * each ≤ 0x200000
  · exact .inl ⟨w, sizeOk_small small w, pw⟩
  · have run : view (sizeOk n each) w = if (sizeOk.tryRoom (n * each) w).val then .ok () (after (sizeOk.tryRoom (n * each)) w) else view (outOfMemory : M Unit) (after (sizeOk.tryRoom (n * each)) w) := by
      unfold sizeOk
      simp only [show n * each > 0x200000 by omega, ↓reduceIte, view_bind, view_lift, End.next]
      cases (sizeOk.tryRoom (n * each) w).val <;> simp [view_pure]
    cases yes : (sizeOk.tryRoom (n * each) w).val
    · obtain ⟨t, stop, _⟩ := memory_ends (after (sizeOk.tryRoom (n * each)) w) (α := Unit)
      exact .inr ⟨_, t, asks _ w pw, stop, by rw [run, yes]; exact stop⟩
    · exact .inl ⟨_, by rw [run, yes]; rfl, asks _ w pw⟩
variable (room : Roomy P)
include room
theorem does_textRoom (s : String) (n : Nat) : OrMemory P (textRoom s n) () P := fun w pw => by
  have run : view (textRoom s n) w = view (sizeOk (textGrowth s n.toUSize w).val) (after (textGrowth s n.toUSize) w) := by simp only [textRoom, view_bind, view_lift, End.next]
  rw [run]
  exact does_sizeOk room.asks _ 1 _ (room.grows _ _ w pw)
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

-- ------------------------------------------------------------
-- `s += t`
-- ------------------------------------------------------------

section
unseal Res M
/-- An outcome made a value, for a computation that ends. -/
theorem view_toBaseIO {α : Type} (x : M α) (w : World) : (∀ a t, view x w = .ok a t → view (liftM x.toBaseIO : M (Except Value α)) w = .ok (.ok a) t) ∧
    (∀ t, view x w = .err t → view (liftM x.toBaseIO : M (Except Value α)) w = .ok (.error (takeErr t).val) (takeErr t).state) := by
  have e : (x.toBaseIO w : ST.Out IO.RealWorld (Except Value α)) = (fun r : Out α => ((if h : Res.isErr (α := α) r.val then (do return .error (← takeErr)) else return .ok (Res.get r.val h) : BaseIO (Except Value α)) r.state)) (raw x w) := by
    with_unfolding_all rfl
  rw [view_lift, e]
  unfold view
  obtain ⟨_ | _ | a, u⟩ := (raw x w : Out α)
  · exact ⟨nofun, nofun⟩
  · exact ⟨nofun, fun _ h => by cases h; with_unfolding_all rfl⟩
  · exact ⟨fun _ _ h => by cases h; with_unfolding_all rfl, nofun⟩
end
/-- `a += b` by the general way: the same text as `a + b`. -/
theorem augment_text {a b : Value} {x y : String} (ha : a.text? = some x) (hb : b.text? = some y) (w : World) : view (augment .add a b) w = view (binop .add a b true) w := by
  rcases text_forms ha with rfl | ⟨_, rfl⟩ <;> rcases text_forms hb with rfl | ⟨_, rfl⟩ <;> simp [augment, augment.reflected]
theorem Vars.set_back {σ : Vars} {i : Nat} {v : Value} (u : Value) (is : σ i = v) : (σ.set i u).set i v = σ := by
  funext j; unfold Vars.set; by_cases h : j = i <;> simp [h, is]
/-- The end of `s += e`: the alert was read, and rarely says yes. -/
private theorem aug_end {fr : Frame} {i : Nat} (s : Bool) (t : World) : view (if s = true then (do seenLoc fr i; pure Flow.next) else pure Flow.next) t =
    if s = true then (view (seenLoc fr i) t).next .err fun _ t => .ok Flow.next t else .ok Flow.next t := by cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, view_bind, view_pure]
/-- **`s += e` for two texts**, `s` a variable: then it holds the one followed by the other. Or there is no room and `MemoryError` is raised, the one that `outOfMemory` makes, and **`s` still holds what it held**: the
evaluator lets go of the text first, so that nothing else holds it and it can grow in place, and puts it back if it must. No code of the program runs.
`memory`: what makes that exception changes nothing of what `P` tells, once the exception is taken; `carries`, `waits`: an exception waits, and is taken again. -/
theorem does_aug_text {fr : Frame} {Fit : Value → Prop} {P : Vars → World → Prop} (slots : Locals fr Fit P) {σ : Vars} (room : ∀ σ, Roomy (P σ)) {i back : Nat} {e : E} {a b : Value} {x y : String}
    (h : i < fr.code.info.slotNames.size) (ha : a.text? = some x) (hb : b.text? = some y) (var : σ i = a) (val : Does (P σ) (quick evalB fr e) b (P σ)) (fit_a : Fit a) (fit_none : Fit .none)
    (fit : ∀ c : Value, c.text? = some (x ++ y) → Fit c) (memory : ∀ σ u t, P σ u → view (outOfMemory : M Unit) u = .err t → P σ (after takeErr t)) (carries : ∀ σ e, Carries (P σ) e)
    (waits : ∀ e w, (takeErr (after (pendErr.set e) w)).val = e) :
    ∃ c : Value, c.text? = some (x ++ y) ∧ ∀ w, P σ w → (∃ t, view (execB fr (.aug (.loc i) .add e back)) w = .ok .next t ∧ P (σ.set i c) t) ∨
      ∃ u t s, view (outOfMemory : M Unit) u = .err t ∧ view (execB fr (.aug (.loc i) .add e back)) w = .err s ∧ (takeErr s).val = (takeErr t).val ∧ P σ (after takeErr s) := by
  have la : light a = true := by rcases text_forms ha with rfl | ⟨_, rfl⟩ <;> rfl
  have back_ (u : Value) : (σ.set i u).set i a = σ := Vars.set_back u var
  have twice (u v : Value) : (σ.set i u).set i v = σ.set i v := by funext j; unfold Vars.set; by_cases h : j = i <;> simp [h]
  -- the two operands; every world on the way still tells `σ`
  have start (w : World) (pw : P σ w) : ∃ w1 w2, view (rawLoc fr i) (after curPos.get w) = .ok a w1 ∧ view (quick evalB fr e) w1 = .ok b w2 ∧ P σ w2 := by
    have p1 := slots.place σ w pw
    obtain ⟨t, one, pt⟩ := val _ (slots.read_keeps σ i _ p1)
    exact ⟨_, t, (says_of _ _ _ ((slots.read σ i _ h p1).trans var)), one, pt⟩
  have write (τ : Vars) (v : Value) (l : light (τ i) = true) (f : Fit v) (w : World) (q : P τ w) : ∃ t, view (setLoc fr i v) w = .ok () t ∧ P (τ.set i v) t :=
    ⟨_, view_lift _ w, slots.put τ i v w h l f q⟩
  by_cases plain : (∃ px, a = .text ⟨x, px⟩) ∧ ∃ py, b = .text ⟨y, py⟩  -- one form: the other cases are below
  · obtain ⟨⟨px, rfl⟩, py, rfl⟩ := plain
    have yes : (BinOp.add == BinOp.add) = true := rfl
    -- what is written at once
    have done (c : Value) (is : c.text? = some (x ++ y))
        (run : ∀ w w1 w2, view (rawLoc fr i) (after curPos.get w) = .ok (.text ⟨x, px⟩) w1 → view (quick evalB fr e) w1 = .ok (.text ⟨y, py⟩) w2 →  -- one form: here both are plain
          view (execB fr (.aug (.loc i) .add e back)) w = (End.ok c w2).next .err fun v t => (view (setLoc fr i v) t).next .err fun _ t =>
            (says attending t).next .err fun s t => if s then (view (seenLoc fr i) t).next .err fun _ t => .ok .next t else .ok .next t) (w : World) (pw : P σ w) :
        ∃ t, view (execB fr (.aug (.loc i) .add e back)) w = .ok .next t ∧ P (σ.set i c) t := by
      obtain ⟨w1, w2, one, two, p2⟩ := start w pw
      obtain ⟨z, put, pz⟩ := write σ c (var ▸ la) (fit c is) w2 p2
      exact ⟨after attending z, by rw [run w w1 w2 one two]; simp only [End.next, put, says_of attending z false ((slots.still _).quiet z pz)]; rfl, (slots.still _).quiet_keeps z pz⟩
    by_cases ey : y.isEmpty = true
    · have e' : y = "" := by simpa using ey
      have is : (Value.text ⟨x, px⟩).text? = some (x ++ y) := by rw [ha, e']; simp  -- one form: the other is above
      refine ⟨_, is, fun w pw => .inl (done _ is (fun w w1 w2 one two => ?_) w pw)⟩
      rw [execB.eq_def]
      simp only [view_bind, view_lift curPos.get, getLoc, one, two, ey, says, aug_end, End.next, ↓reduceIte, view_pure]
    by_cases ex : x.isEmpty = true
    · have e' : x = "" := by simpa using ex
      have is : (Value.text ⟨y, py⟩).text? = some (x ++ y) := by rw [hb, e']; simp  -- one form: the other is above
      refine ⟨_, is, fun w pw => .inl (done _ is (fun w w1 w2 one two => ?_) w pw)⟩
      rw [execB.eq_def]
      simp only [view_bind, view_lift curPos.get, getLoc, one, two, ey, ex, says, aug_end, Bool.false_eq_true, End.next, ↓reduceIte, view_pure]
    have is : (Value.str (x ++ y) (h := px.append py)).text? = some (x ++ y) := rfl
    refine ⟨_, is, fun w pw => ?_⟩
    obtain ⟨w1, w2, one, two, p2⟩ := start w pw
    obtain ⟨w3, gone, p3⟩ := write σ .none (var ▸ la) fit_none w2 p2
    have empty : light (σ.set i .none i) = true := by simp [Vars.set, light]
    have finish (w4 : World) (p4 : P (σ.set i .none) w4) : ∃ t, (view (setLoc fr i (.str (x ++ y) (h := px.append py))) w4).next .err (fun _ t =>
        (view (liftM attending : M Bool) t).next .err fun s t => view (if s = true then seenLoc fr i >>= fun _ => pure Flow.next else pure Flow.next) t) = .ok Flow.next t ∧ P (σ.set i (.str (x ++ y) (h := px.append py))) t := by
      obtain ⟨z, put, pz⟩ := write _ (.str (x ++ y) (h := px.append py)) empty (fit _ is) w4 p4
      rw [twice] at pz
      have quiet := says_of attending z false ((slots.still _).quiet z pz)
      exact ⟨after attending z, by simp only [says] at quiet; simp only [put, End.next, quiet, Bool.false_eq_true, ↓reduceIte, view_pure], (slots.still _).quiet_keeps z pz⟩
    by_cases large : x.utf8ByteSize + y.utf8ByteSize > 0x40000
    · rcases does_textRoom (room _) x y.utf8ByteSize w3 p3 with ⟨t, ok, pt⟩ | ⟨u, t, pu, stop, err⟩
      · obtain ⟨z, run, pz⟩ := finish t pt
        refine .inl ⟨z, ?_, pz⟩
        rw [execB.eq_def]
        simp only [view_bind, view_lift curPos.get, getLoc, one, two, gone, ey, ex, large, (view_toBaseIO _ _).1 _ _ ok, Bool.false_eq_true, End.next, ↓reduceIte, view_pure]
        simpa only [End.next] using run
      · obtain ⟨z, put, pz⟩ := write _ (.text ⟨x, px⟩) empty fit_a _ (memory _ u t pu stop)  -- one form: here both are plain
        rw [back_] at pz
        have put' : view (setLoc fr i (.str x (h := px))) (takeErr t).state = .ok () z := put
        refine .inr ⟨u, t, after (pendErr.set (takeErr t).val) z, stop, ?_, waits _ _, carries σ _ z pz⟩
        rw [execB.eq_def]
        simp only [view_bind, view_lift curPos.get, getLoc, one, two, gone, ey, ex, large, (view_toBaseIO _ _).2 _ err, put', Bool.false_eq_true, End.next, ↓reduceIte, view_pure, view_throw]
    · obtain ⟨z, run, pz⟩ := finish w3 p3
      refine .inl ⟨z, ?_, pz⟩
      rw [execB.eq_def]
      simp only [view_bind, view_lift curPos.get, getLoc, one, two, gone, ey, ex, large, Bool.false_eq_true, End.next, ↓reduceIte, view_pure]
      simpa only [End.next] using run
  · obtain ⟨c, is, adds⟩ := does_add_text (room σ) ha hb true
    refine ⟨c, is, fun w pw => ?_⟩
    obtain ⟨w1, w2, one, two, p2⟩ := start w pw
    have run : view (execB fr (.aug (.loc i) .add e back)) w = (view (binop .add a b true) (after (setPos (curPos.get w).val) w2)).next .err fun v t => (view (setLoc fr i v) t).next .err fun _ t =>
        (says attending t).next .err fun s t => if s then (view (seenLoc fr i) t).next .err fun _ t => .ok .next t else .ok .next t := by
      rw [execB.eq_def]
      have general := augment_text ha hb (after (setPos (curPos.get w).val) w2)
      rcases text_forms ha with rfl | ⟨px, rfl⟩ <;> rcases text_forms hb with rfl | ⟨py, rfl⟩
      case inr.inr => exact absurd ⟨⟨px, rfl⟩, py, rfl⟩ plain
      all_goals
        simp only [view_bind, view_lift curPos.get, getLoc, one, two, End.next, view_lift (setPos _), general, says, aug_end, view_pure]
    have p3 := (slots.still σ).pos_keeps (curPos.get w).val _ p2
    rcases adds _ p3 with ⟨t, ok, pt⟩ | ⟨u, t, pu, stop, err⟩
    · obtain ⟨z, put, pz⟩ := write σ c (var ▸ la) (fit c is) t pt
      exact .inl ⟨after attending z, by rw [run, ok]; simp only [End.next, put, says_of attending z false ((slots.still _).quiet z pz)]; rfl, (slots.still _).quiet_keeps z pz⟩
    · exact .inr ⟨u, t, t, stop, by rw [run, err]; rfl, rfl, memory σ u t pu stop⟩
end LeanPython.VM.Kernel
