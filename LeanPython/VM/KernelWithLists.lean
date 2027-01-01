import LeanPython.VM.KernelRuntime
import LeanPython.VM.KernelMemory
set_option autoImplicit false
/-! What is told of the lists, by the read of the interpreter and not by a law: that the other steps leave it, and that `append` and a new list give it. `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M

/-- **What is told, and of each list that is told: nothing is owed to C on it, and it holds these items.** `A` need say nothing of what lists hold. That nothing is owed on some cell is for a new list (`new_wrote`). -/
def WithLists (A : Life → World → Prop) (L : Life) (w : World) : Prop :=
  A L w ∧ (∃ c, dueC c w = false) ∧ ∀ r, L.isList r → dueC r w = false ∧ content (Array Value) r w = L.lists r

/-- **`A` follows a write in a list**, whatever is written: a hypothesis on `A`, not on a function. `A` need not tell what the lists hold; one that does may follow too. `Same`: what a write has to leave besides, for `A`. -/
def Blind (Same : World → World → Prop) (A : Life → World → Prop) : Prop :=
  ∀ (L : Life) (r : U) (a : Array Value) (w v : World), L.isList r → Wrote r a w v → Same w v → A L w → A (L.list r a) v

section
variable {A : Life → World → Prop} {L : Life} {w : World}
/-- The laws `holds` and `holds_keeps` of `Core`. -/
theorem WithLists.read (h : WithLists A L w) {r : U} (is : L.isList r) : (rdList r w).val = L.lists r ∧ (rdList r w).state = w :=
  let ⟨free, e⟩ := h.2.2 r is; let ⟨a, b⟩ := read_told r w free; ⟨a.trans e, b⟩
/-- **A step that leaves the lists leaves what is told of them**, whatever else is told after it. -/
theorem WithLists.step {P : U → Prop} {M : Life} {v : World} (h : WithLists A L w) (after : A M v) (same : ∀ r, M.isList r → L.isList r ∧ M.lists r = L.lists r) (s : VM.Lists P w v) (not : ∀ r, M.isList r → ¬ P r) : WithLists A M v :=
  let ⟨c, free⟩ := h.2.1
  ⟨after, ⟨c, (s c free).1⟩, fun r is =>
    let ⟨was, e⟩ := same r is; let ⟨f, i⟩ := h.2.2 r was; let ⟨g, k⟩ := s r f
    ⟨g, (k (not r is)).trans (i.trans e.symm)⟩⟩
/-- What a write in the cell of a list that is told leaves. -/
theorem WithLists.wrote {Same : World → World → Prop} (B : Blind Same A) (h : WithLists A L w) {r : U} (is : L.isList r) {a : Array Value} {v : World} (s : Wrote r a w v) (also : Same w v) : WithLists A (L.list r a) v :=
  let ⟨c, free⟩ := h.2.1
  ⟨B L r a w v is s also h.1, ⟨c, (s.2.1 c).trans free⟩, fun q is' =>
    let ⟨f, i⟩ := h.2.2 q is'
    ⟨(s.2.1 q).trans f, by
      by_cases e : q = r
      · subst e; simpa [Life.list, Heap.at] using s.1
      · exact (s.2.2 _ q e).trans (by simpa [Life.list, Heap.at, e] using i)⟩⟩
/-- **`append`, of a list that is told**: the law `push` of `Grows`. -/
theorem WithLists.append (M : WorldMemory) {Same : World → World → Prop} (B : Blind Same A) (h : WithLists A L w) {r : U} (is : L.isList r) (v : Value) (short : (L.lists r).size < 0x20000) :
    ∃ t, view (listPush r v) w = .ok () t ∧ (Same w t → WithLists A (L.list r ((L.lists r).push v)) t) := by
  obtain ⟨free, e⟩ := h.2.2 r is
  obtain ⟨t, run, s⟩ := push_wrote M r v w free (by rw [e]; exact short)
  rw [e] at s
  exact ⟨t, run, WithLists.wrote B h is s⟩
/-- **A new list**: what it holds, and that the others hold what they held. `fresh`: it is none of those that are told, a law still. -/
theorem WithLists.new (M : WorldMemory) (h : WithLists A L w) (a : Array Value) (small : a.size ≤ 0x20000) (fresh : ¬ L.isList (listNew a w).val)
    (after : A { L.list (listNew a w).val a with isList := fun u => L.isList u ∨ u = (listNew a w).val } (listNew a w).state) :
    WithLists A { L.list (listNew a w).val a with isList := fun u => L.isList u ∨ u = (listNew a w).val } (listNew a w).state := by
  obtain ⟨c, free⟩ := h.2.1
  obtain ⟨own, s⟩ := new_wrote M free a small
  refine ⟨after, ⟨c, (s.2.1 c).trans free⟩, fun q is => ?_⟩
  by_cases e : q = (listNew a w).val
  · subst e; exact ⟨(s.2.1 _).trans own, by simpa [Life.list, Heap.at] using s.1⟩
  · obtain ⟨f, i⟩ := h.2.2 q (is.resolve_right e)
    exact ⟨(s.2.1 q).trans f, (s.2.2 _ q e).trans (by simpa [Life.list, Heap.at, e] using i)⟩
end
/-- info: 'LeanPython.VM.Kernel.WithLists.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WithLists.append
/-- info: 'LeanPython.VM.Kernel.WithLists.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WithLists.new
end LeanPython.VM.Kernel
