import LeanPython.VM.KernelTextCall
set_option autoImplicit false
/-! **A reader of `checkCode` that can be trusted**: what it reads of a block is enough to make this very block again (the type of `readCheck`). So a theorem that supposes `body = checkCode …` may suppose that the reader answers, which a program can try on what the compiler made. `docs/text-loop.md`. -/
namespace LeanPython.VM.Kernel

/-- Two names are the same when their texts and their hashes are. -/
instance : DecidableEq Nm := fun a b =>
  if h : a.s = b.s ∧ a.h = b.h then .isTrue (by cases a; cases b; obtain ⟨rfl, rfl⟩ := h; rfl) else .isFalse fun e => h (by subst e; exact ⟨rfl, rfl⟩)

/-- All that a `checkCode` may choose, as data that can be compared and written down. -/
structure CheckTree where
  e : Nm
  n : Nm
  /-- The 26 positions. -/
  p : Array Nat
  /-- The names of the seven variables. -/
  v : Array String
  l0 : Array Nat
  l1 : Array Nat
  l2 : Array Nat
  l3 : Array Nat
  l4 : Array Nat
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  deriving DecidableEq
def CheckTree.code (q : CheckTree) : Block := checkCode q.e q.n (fun i => q.p[i]!) (fun i => q.v[i]!) q.l0 q.l1 q.l2 q.l3 q.l4 q.b0 q.b1 q.b2 q.b3 q.b4

/-- **What is read of a block, with the proof that it is the block**, in each of its parts: nothing is passed over, and a name that stands twice must be the same. -/
def readCheck (b : Block) : Option { q : CheckTree // b = q.code } := match b with
  | .mk #[.assign #[.loc 1, .loc 2] (.const (.int 0)),
      .assign #[.loc 3] (.sub p0 (.loc 0 v0 p1) (.slice (.const (.int (-2))) (.const .none) (.const (.int (-1))))),
      .for_ p2 (.seq p3 #[.loc 4, .loc 5] none) (.call p4 (.glob e p5) #[.loc 3 v3 p6])
        (.mk #[.ite (.cmp p7 (.bin p8 .mod (.loc 4 v4 p9) (.const (.int 2))) #[(.eq, .const (.int 0))])
          (.mk #[.aug (.loc 2) .add (.call p10 (.glob n p11) #[.loc 5 v5 p12]) p13] l1 b1)
          (.mk #[.aug (.loc 1) .add (.call p14 (.glob n' p15) #[.loc 5 v5' p16]) p17] l2 b2)] l3 b3)
        (.mk #[] l4 b4),
      .assign #[.loc 6] (.bin p18 .add (.bin p19 .mult (.loc 2 v2 p20) (.const (.int 3))) (.loc 1 v1 p21)),
      .ret (.bin p22 .mod (.bin p23 .sub (.const (.int 10)) (.bin p24 .mod (.loc 6 v6 p25) (.const (.int 10)))) (.const (.int 10)))] l0 b0 =>
    if same : n = n' ∧ v5 = v5' then
      some ⟨{ e, n, p := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25], v := #[v0, v1, v2, v3, v4, v5, v6], l0, l1, l2, l3, l4, b0, b1, b2, b3, b4 }, by
        obtain ⟨rfl, rfl⟩ := same; rfl⟩
    else none
  | _ => none

private theorem read_when {c : Prop} [Decidable c] {α : Type} (h : c) (f : c → α) : (if h : c then some (f h) else none).isSome := by rw [dite_eq_left h]; rfl
/-- And every `checkCode` is read. -/
theorem readCheck_all (e n : Nm) (p : Nat → Nat) (v : Nat → String) (l0 l1 l2 l3 l4 : Array Nat) (b0 b1 b2 b3 b4 : Bool) : (readCheck (checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4)).isSome := by
  exact read_when ⟨rfl, rfl⟩ _
/-- **What is refused is no `checkCode`**, whatever its names and positions. -/
theorem readCheck_none {b : Block} (h : (readCheck b).isNone) (e n : Nm) (p : Nat → Nat) (v : Nat → String) (l0 l1 l2 l3 l4 : Array Nat) (b0 b1 b2 b3 b4 : Bool) : b ≠ checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4 := by
  rintro rfl
  have := readCheck_all e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4
  cases r : readCheck (checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) <;> simp_all
end LeanPython.VM.Kernel
