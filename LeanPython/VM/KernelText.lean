/- `==` and `!=` of two texts, in either form (`docs/texts.md`): what `compareOp` answers, and a comparison in a program, as a value and as a condition. After `KernelInt.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelInt
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open M
open LeanPython.AST (CmpOp)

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
end LeanPython.VM.Kernel
