/- Recursion in `M` that the kernel can follow.
A `partial def` is a name without a meaning in the logic. With the order below, a function of `M` that calls itself (a loop, an evaluator) may end with `partial_fixpoint`:
its code is the one of a `partial def`, and the kernel has its equation. The order is flat: from one state, a computation that never ends is below all others.
That is why `Res` tells it from an exception: a `try` around a call that never ends does not end either, and does not run its handler. `docs/kernel.md` -/
import LeanPython.VM.Value
set_option autoImplicit false

namespace LeanPython.VM
open Lean.Order

/-- What the runtime keeps outside of Lean's values: memory, files, time. Opaque. -/
abbrev World := ST.Internal.Void IO.RealWorld

/-- How a computation may end, and the world after it. -/
inductive End (α : Type) where
  | never
  | err (w : World)
  | ok (a : α) (w : World)

/-- What follows a computation: nothing, if it never ends. -/
def End.next {α β : Type} (e : End α) (err : World → End β) (ok : α → World → End β) : End β :=
  match e with | .never => .never | .err w => err w | .ok a w => ok a w

namespace M
variable {α β : Type}
unseal Res M

abbrev Out (α : Type) := ST.Out IO.RealWorld (Option (Option α))
/-- From every state, the same outcome: Lean's type wants a world here, any will do. -/
noncomputable def bot (α : Type) : Out α := ⟨none, Classical.choice inferInstance⟩
def raw (x : M α) : World → FlatOrder (bot α) := x
def Out.view : Out α → End α
  | ⟨none, _⟩ => .never
  | ⟨some none, t⟩ => .err t
  | ⟨some (some a), t⟩ => .ok a t
/-- What a computation does, from the world where it begins. All theorems about programs are said with it. -/
def view (x : M α) (w : World) : End α := Out.view (raw x w)

instance : CCPO (M α) where
  rel x y := PartialOrder.rel (raw x) (raw y)
  rel_refl := PartialOrder.rel_refl (α := World → FlatOrder (bot α))
  rel_trans := PartialOrder.rel_trans (α := World → FlatOrder (bot α))
  rel_antisymm := PartialOrder.rel_antisymm (α := World → FlatOrder (bot α))
  has_csup hc := CCPO.has_csup (α := World → FlatOrder (bot α)) hc

private def after (f : α → M β) (h : World → Out β) : Out α → Out β
  | ⟨none, t⟩ => ⟨none, t⟩
  | ⟨some none, t⟩ => h t
  | ⟨some (some a), t⟩ => raw (f a) t
private theorem raw_bind (x : M α) (f : α → M β) (w : World) : raw (x >>= f) w = after f (fun t => ⟨some none, t⟩) (raw x w) := by
  have e : raw (x >>= f) w = (fun r : Out α => ((if h : Res.isErr (α := α) r.val then (fun t => (⟨Res.fail r.val h, t⟩ : Out β)) else raw (f (Res.get r.val h))) : World → Out β) r.state) (raw x w) := by
    with_unfolding_all rfl
  rw [e]; obtain ⟨_ | _ | _, t⟩ := (raw x w : Out α) <;> rfl

private theorem raw_cases (x : M α) (f : α → M β) (h : Value → M β) (w : World) : raw (x.cases f h) w = after f (fun t => raw (h (takeErr t).val) (takeErr t).state) (raw x w) := by
  have e : raw (x.cases f h) w = (fun r : Out α => ((if g : Res.isErr (α := α) r.val then (if Res.never (α := α) r.val then (fun t => (⟨Res.fail r.val g, t⟩ : Out β))
      else fun t => raw (h (takeErr t).val) (takeErr t).state) else raw (f (Res.get r.val g))) : World → Out β) r.state) (raw x w) := by
    with_unfolding_all rfl
  rw [e]; obtain ⟨_ | _ | _, t⟩ := (raw x w : Out α) <;> rfl

private theorem raw_tryCatch (x : M α) (h : Value → M α) (w : World) : raw (tryCatchThe Value x h) w = after pure (fun t => raw (h (takeErr t).val) (takeErr t).state) (raw x w) := by
  have e : raw (tryCatchThe Value x h) w = (fun r : Out α => ((if Res.isErr (α := α) r.val then (if Res.never (α := α) r.val then (fun t => (⟨r.val, t⟩ : Out α))
      else fun t => raw (h (takeErr t).val) (takeErr t).state) else fun t => (⟨r.val, t⟩ : Out α)) : World → Out α) r.state) (raw x w) := by
    with_unfolding_all rfl
  rw [e]; obtain ⟨_ | _ | _, t⟩ := (raw x w : Out α) <;> with_unfolding_all rfl

-- The equations of `M`, for the kernel.
theorem view_pure (a : α) (w : World) : view (pure a : M α) w = .ok a w := by with_unfolding_all rfl
theorem view_bind (x : M α) (f : α → M β) (w : World) : view (x >>= f) w = (view x w).next .err fun a t => view (f a) t := by
  unfold view; rw [raw_bind]; obtain ⟨_ | _ | _, t⟩ := (raw x w : Out α) <;> rfl
theorem view_lift (x : BaseIO α) (w : World) : view (liftM x : M α) w = .ok (x w).val (x w).state := by with_unfolding_all rfl
theorem view_cases (x : M α) (f : α → M β) (h : Value → M β) (w : World) :
    view (x.cases f h) w = (view x w).next (fun t => view (h (takeErr t).val) (takeErr t).state) fun a t => view (f a) t := by
  unfold view; rw [raw_cases]; obtain ⟨_ | _ | _, t⟩ := (raw x w : Out α) <;> rfl
/-- `try x catch e => h e` -/
theorem view_tryCatch (x : M α) (h : Value → M α) (w : World) :
    view (tryCatchThe Value x h) w = (view x w).next (fun t => view (h (takeErr t).val) (takeErr t).state) .ok := by
  unfold view; rw [raw_tryCatch]; obtain ⟨_ | _ | _, t⟩ := (raw x w : Out α) <;> rfl
theorem view_throw (e : Value) (w : World) : view (throw e : M α) w = .err (pendErr.set e w).state := by with_unfolding_all rfl

private theorem flat {γ : Type} {b : γ} {p q : γ} (h : FlatOrder.rel (b := b) p q) : p = b ∨ p = q := by cases h <;> simp
private theorem after_mono {x y : M α} (hx : x ⊑ y) {f g : α → M β} (hf : ∀ a, f a ⊑ g a) {h k : World → Out β} (hh : ∀ t, FlatOrder.rel (b := bot β) (h t) (k t))
    (w : World) : FlatOrder.rel (b := bot β) (after f h (raw x w)) (after g k (raw y w)) := by
  rcases flat (hx w) with e | e
  · rw [show (raw x w : Out α) = bot α from e]; exact .bot
  · rw [show (raw x w : Out α) = raw y w from e]
    obtain ⟨_ | _ | v, t⟩ := (raw y w : Out α)
    · exact .refl
    · exact hh t
    · exact hf v t

instance : MonoBind M where
  bind_mono_left {_ β _ _ f} h := fun w => by
    show FlatOrder.rel (b := bot β) (raw _ w) (raw _ w)
    rw [raw_bind, raw_bind]; exact after_mono h (fun _ => PartialOrder.rel_refl) (fun _ => .refl) w
  bind_mono_right {_ β _ _ _} h := fun w => by
    show FlatOrder.rel (b := bot β) (raw _ w) (raw _ w)
    rw [raw_bind, raw_bind]; exact after_mono PartialOrder.rel_refl h (fun _ => .refl) w

variable {γ : Sort _} [PartialOrder γ]
@[partial_fixpoint_monotone] theorem monotone_cases (x : γ → M α) (f : γ → α → M β) (h : γ → Value → M β) (hx : monotone x) (hf : monotone f) (hh : monotone h) :
    monotone fun c => (x c).cases (f c) (h c) := fun c d le w => by
  show FlatOrder.rel (b := bot β) (raw _ w) (raw _ w)
  rw [raw_cases, raw_cases]; exact after_mono (hx c d le) (hf c d le) (fun _ => hh c d le _ _) w
@[partial_fixpoint_monotone] theorem monotone_tryCatch (x : γ → M α) (h : γ → Value → M α) (hx : monotone x) (hh : monotone h) :
    monotone fun c => tryCatchThe Value (x c) (h c) := fun c d le w => by
  show FlatOrder.rel (b := bot α) (raw _ w) (raw _ w)
  rw [raw_tryCatch, raw_tryCatch]; exact after_mono (hx c d le) (fun _ => PartialOrder.rel_refl) (fun _ => hh c d le _ _) w
@[partial_fixpoint_monotone] theorem monotone_tryCatch' (x : γ → M α) (h : γ → Value → M α) (hx : monotone x) (hh : monotone h) :
    monotone fun c => tryCatch (x c) (h c) := monotone_tryCatch x h hx hh
@[partial_fixpoint_monotone] theorem monotone_finally (x : γ → M α) (f : γ → Option α → M β) (hx : monotone x) (hf : monotone f) :
    monotone fun c => tryFinally' (x c) (f c) :=
  monotone_cases x (fun c a => do return (a, ← f c (some a))) (fun c e => do discard <| f c none; throw e) hx
    (fun c d le a => MonoBind.bind_mono_left (hf c d le (some a)))
    (fun c d le _ => MonoBind.bind_mono_left (MonoBind.bind_mono_left (hf c d le none)))
@[partial_fixpoint_monotone] theorem monotone_result (x : γ → M α) (hx : monotone x) : monotone fun c => (x c).result :=
  monotone_cases x _ _ hx (monotone_const _) (monotone_const _)
@[partial_fixpoint_monotone] theorem monotone_discard (x : γ → M α) (hx : monotone x) : monotone fun c => (discard (x c) : M Unit) :=
  fun c d le => show (x c >>= fun _ => pure ()) ⊑ (x d >>= fun _ => pure ()) from MonoBind.bind_mono_left (hx c d le)
@[partial_fixpoint_monotone] theorem monotone_withNum (x : BaseIO USize) (f : γ → USize → M β) (hf : monotone f) : monotone fun c => withNum x (f c) :=
  fun c d le w => hf c d le (x w).val (x w).state

/-- For `fixpoint_induct`: a property of all runs of `x` passes to the fixpoint, if it holds of a run that never ends. So what is proved this way says nothing of an end:
"it returns `a`" is not such a property, "if it returns, it returns `a`" is one. -/
theorem admissible_view (P : World → End α → Prop) (never : ∀ w, P w .never) : admissible fun x : M α => ∀ w, P w (view x w) := fun c hc h =>
  admissible_pi_apply (β := fun _ : World => FlatOrder (bot α)) (fun w (r : FlatOrder (bot α)) => P w (Out.view r)) (fun w => admissible_flatOrder _ (never w)) c hc h

theorem ext {x y : M α} (h : ∀ w, raw x w = raw y w) : x = y := funext h
instance : LawfulMonad M := .mk' M
  (id_map := fun x => ext fun w => by
    show raw (x >>= fun a => pure (id a)) w = _
    rw [raw_bind]; obtain ⟨_ | _ | _, t⟩ := (raw x w : Out _) <;> with_unfolding_all rfl)
  (pure_bind := fun _ _ => ext fun w => by rw [raw_bind]; with_unfolding_all rfl)
  (bind_assoc := fun x _ _ => ext fun w => by
    rw [raw_bind, raw_bind, raw_bind]; obtain ⟨_ | _ | _, t⟩ := (raw x w : Out _)
    · rfl
    · rfl
    · exact (raw_bind _ _ t).symm)

/-- `for i in [a:b] do …`: the library says it of lists and arrays only. -/
@[partial_fixpoint_monotone] theorem monotone_range' {γ : Type _} [PartialOrder γ] (r : Std.Legacy.Range) (init : β) (f : γ → (i : Nat) → i ∈ r → β → M (ForInStep β)) (hf : monotone f) :
    monotone fun c => forIn' r init (f c) := by
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact List.monotone_forIn' (List.range' r.start r.size r.step) init (fun c i h => f c i (Std.Legacy.Range.mem_of_mem_range' h)) fun c d le i h b => hf c d le i _ b
@[partial_fixpoint_monotone] theorem monotone_range {γ : Type _} [PartialOrder γ] (r : Std.Legacy.Range) (init : β) (f : γ → Nat → β → M (ForInStep β)) (hf : monotone f) :
    monotone fun c => forIn r init (f c) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact List.monotone_forIn (List.range' r.start r.size r.step) init f hf

end M
end LeanPython.VM
