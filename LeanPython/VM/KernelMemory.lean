import LeanPython.VM.Kernel
set_option autoImplicit false
/-! `append` and the read of a list, for the cells of the interpreter that runs, from what the types of three primitives say (`VM/Value.lean`) and one hypothesis on the memory. `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M

/-- **Worlds can hold the items of a list, whatever they are, with all other cells as they were.** A hypothesis on the memory: it speaks of no function, no length and no program. It cannot be asked of contents of every type (Cantor), nor if a `Value` held a function of the world: a test looks at its constructors.
Asked only where nothing is owed to C, and of lists as long as `listPush` writes in place. -/
def WorldMemory : Prop := ∀ (c : U) (a : Array Value) (w : World), dueC c w = false → a.size ≤ 0x20000 → ∃ v, Wrote c a w v

/-- What was written stands on what was written before, in the same cell. -/
theorem wrote_after {c : U} {a : Array Value} {w v t : World} (r : Rest c w v) (h : Wrote c a v t) : Wrote c a w t :=
  ⟨h.1, fun d => (h.2.1 d).trans (r.1 d), fun α _ d n => (h.2.2 α d n).trans (r.2 α d n)⟩

/-- **A list that is read**, on which nothing is owed to C: its items, and the same world. -/
theorem read_told (r : U) (w : World) (free : dueC r w = false) : (rdList r w).val = content (Array Value) r w ∧ (rdList r w).state = w :=
  Cell.read_free (r.ref (Array Value)) w free

/-- **A new list** holds what it was given, in a cell on which nothing is owed; no debt and no other cell changes. `c`: that nothing is owed on some cell. -/
theorem new_wrote (M : WorldMemory) {c : U} {w : World} (free : dueC c w = false) (a : Array Value) (small : a.size ≤ 0x20000) :
    dueC (listNew a w).val w = false ∧ Wrote (listNew a w).val a w (listNew a w).state :=
  let ⟨_, e⟩ := M c a w free small; listNew_wrote free e

/-- **`append`** writes the items with one more, and nothing else. -/
theorem push_wrote (M : WorldMemory) (r : U) (v : Value) (w : World) (free : dueC r w = false) (short : (content (Array Value) r w).size < 0x20000) :
    ∃ t, view (listPush r v) w = .ok () t ∧ Wrote r ((content (Array Value) r w).push v) w t := by
  obtain ⟨val, rest⟩ := Cell.take_free (r.ref (Array Value)) w free
  have free' : dueC r ((r.ref (Array Value)).take w).state = false := (rest.1 r).trans free
  refine ⟨(listSet r ((content (Array Value) r w).push v) ((r.ref (Array Value)).take w).state).state, ?_, ?_⟩
  · have small : (content (Array Value) r w).usize < 0x20000 := by
      have big : (0x20000 : USize).toNat = 0x20000 := by cases System.Platform.numBits_eq <;> simp_all [USize.toNat_ofNat]
      have := Nat.lt_of_le_of_lt (Nat.mod_le _ (2 ^ System.Platform.numBits)) short
      simpa [USize.lt_iff_toNat_lt, Array.usize, big] using this
    simp only [listPush, view_bind, view_lift, End.next]
    rw [val]
    exact (congrFun (congrArg view (ite_eq_left small)) _).trans (view_lift ..)
  · obtain ⟨u, e⟩ := M r ((content (Array Value) r w).push v) ((r.ref (Array Value)).take w).state free' (by rw [Array.size_push]; exact short)
    exact wrote_after rest (listSet_wrote free' e)
end LeanPython.VM.Kernel
