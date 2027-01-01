/- What `s[-2::-1]` does for an ASCII text of any length, by the two questions that the interpreter asks about memory. After `KernelTextLoop.lean`; nothing of the program imports this file (`docs/text-loop.md`). -/
import LeanPython.VM.KernelTextLoop
import LeanPython.VM.KernelGround
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

private theorem bind_ {α β : Type} (x : BaseIO α) (f : α → BaseIO β) (w : World) : (x >>= f) w = f (x w).val (x w).state := by with_unfolding_all rfl
private theorem pure_ {α : Type} (a : α) (w : World) : (pure a : BaseIO α) w = ⟨a, w⟩ := by with_unfolding_all rfl
/-- The answer to "is there room for `n` bytes", and the world that is left. Nothing is asked up to 2 MB. -/
def granted (n : Nat) (w : World) : Bool := if n ≤ 0x200000 then true else (sizeOk.tryRoom n w).val
def asked (n : Nat) (w : World) : World := if n ≤ 0x200000 then w else after (sizeOk.tryRoom n) w

/-- More than 64 GiB is refused in any world, without a question to the system. -/
theorem above_cap {n : Nat} (big : 0x1000000000 < n) (w : World) : (sizeOk.tryRoom n w).val = false := by
  unfold sizeOk.tryRoom
  rw [bind_]
  simp only [show n > 68719476736 from big, decide_true, Bool.true_or, ↓reduceIte, pure_]

theorem room_exact (n : Nat) (w : World) : view (sizeOk n 1) w = if granted n w then .ok () (asked n w) else view (outOfMemory : M Unit) (asked n w) := by
  by_cases small : n ≤ 0x200000
  · rw [sizeOk_small (by omega)]; simp [granted, asked, small]
  · unfold sizeOk granted asked
    simp only [Nat.mul_one, show n > 0x200000 by omega, small, ↓reduceIte, view_bind, view_lift, End.next]
    cases (sizeOk.tryRoom n w).val <;> simp [view_pure]

/-- The second question is for four times what is taken. -/
theorem price {s : String} (h : Ascii s.toList) (two : 2 ≤ s.toList.length) :
    sliceRoom s (((s.length - 2 : Nat) : Int), -1, s.length - 2 + 1) = sizeOk (4 * (s.toList.length - 1)) 1 := by
  have n : s.length = s.toList.length := String.length_toList.symm
  have step' : ((-1 : Int) == 1) = false := rfl
  unfold sliceRoom
  simp only [step', Bool.false_eq_true, ↓reduceIte, h.fits]
  congr 1
  have a : ((-1 : Int)).natAbs = 1 := rfl
  rw [a, h.length, n]
  split <;> omega

/-- The outcome, whole. -/
def sliced (s : String) (w : World) : End Value :=
  let n := s.toList.length
  let w1 := asked (n - 1) w
  if granted (n - 1) w then
    if granted (4 * (n - 1)) w1 then .ok (mkText (String.ofList s.toList.dropLast.reverse)) (asked (4 * (n - 1)) w1)
    else view outOfMemory (asked (4 * (n - 1)) w1)
  else view outOfMemory w1

theorem memory_stops {α β : Type} (w : World) (k : α → M β) : view ((outOfMemory : M α) >>= k) w = view (outOfMemory : M β) w := by
  obtain ⟨t, a, b⟩ := memory_ends w (α := α)
  obtain ⟨t', a', b'⟩ := memory_ends w (α := β)
  rw [a] at a'; cases a'
  rw [view_bind, b, b']; rfl

/-- `slice_back` leaves the rest of `getitem`: **the exact outcome of `s[-2::-1]`**, for every length. -/
theorem slice_exact (B : Backward) {s : String} (h : Ascii s.toList) (two : 2 ≤ s.toList.length) (fits : Ref.Fits s) (w : World) :
    view (getitem (mkText s) (.slice (.int (-2)) .none (.int (-1)))) w = sliced s w := by
  obtain ⟨p, text⟩ := h.text
  have n : s.length = s.toList.length := String.length_toList.symm
  have m : s.length - 2 + 1 = s.toList.length - 1 := by omega
  have all : s.toList.take (s.length - 2 + 1) = s.toList.dropLast := by rw [List.dropLast_eq_take, n]; congr 1; try omega
  have back (w : World) := slice_back B h fits (k := s.length - 2) (by omega) w
  simp only [all] at back
  have step (m : Nat) : ((-1 : Int) == 1 && m != 0) = false := rfl
  have cut (w : World) : view (liftM (Text.slice ⟨s, p⟩ (((s.length - 2 : Nat) : Int), -1, s.length - 2 + 1)) : M Value) w = .ok (mkText (String.ofList s.toList.dropLast.reverse)) w := by
    simp only [view_lift, Text.slice, step, Bool.false_eq_true, ↓reduceIte, bind_, pure_, back]
  have first := room_exact (s.toList.length - 1) w
  rw [← m] at first
  have stop (w : World) {β : Type} (k : Unit → M β) : (view (outOfMemory : M Unit) w).next .err (fun a t => view (k a) t) = view (outOfMemory : M β) w := by
    rw [← memory_stops w k, view_bind]
  rw [text, getitem.eq_def]
  simp only [view_bind, copySpan, span_back (n := s.length) (by omega) w, End.next, first]
  unfold sliced
  simp only [← m]
  cases g1 : granted (s.length - 2 + 1) w
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, a, b⟩ := memory_ends (asked (s.length - 2 + 1) w) (α := Value)
    rw [a, b]
  · simp only [↓reduceIte, view_pure]
    generalize asked (s.length - 2 + 1) w = w1
    by_cases big : s.utf8ByteSize > 0x40000
    · simp only [big, ↓reduceIte, view_bind, price h two, room_exact, ← m]
      cases g2 : granted (4 * (s.length - 2 + 1)) w1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨t, a, b⟩ := memory_ends (asked (4 * (s.length - 2 + 1)) w1) (α := Value)
        rw [a, b]; rfl
      · simp only [↓reduceIte, End.next]; exact cut _
    · have sm : 4 * (s.length - 2 + 1) ≤ 0x200000 := by rw [h.length] at big; omega
      simp only [big, ↓reduceIte, granted, asked, sm]; exact cut _

/-- **No question is asked up to 524289 characters**: the value, in the same world. -/
theorem slice_normal (B : Backward) {s : String} (h : Ascii s.toList) (two : 2 ≤ s.toList.length) (few : s.toList.length ≤ 524289) (w : World) :
    view (getitem (mkText s) (.slice (.int (-2)) .none (.int (-1)))) w = .ok (mkText (String.ofList s.toList.dropLast.reverse)) w := by
  have fits : Ref.Fits s := by unfold Ref.Fits; rw [h.length]; rcases USize.size_eq with e | e <;> rw [e] <;> omega
  rw [slice_exact B h two fits]
  have a : s.toList.length - 1 ≤ 0x200000 := by omega
  have b : 4 * (s.toList.length - 1) ≤ 0x200000 := by omega
  simp [sliced, granted, asked, a, b]

/-- **From 17179869186 characters on, `MemoryError` in any world.** `Backward` is not used: the copy is never made. -/
theorem slice_refused {s : String} (h : Ascii s.toList) (huge : 17179869186 ≤ s.toList.length) (w : World) :
    ∃ u t, view (outOfMemory : M Value) u = .err t ∧ view (getitem (mkText s) (.slice (.int (-2)) .none (.int (-1)))) w = .err t := by
  obtain ⟨p, text⟩ := h.text
  have n : s.length = s.toList.length := String.length_toList.symm
  have first := room_exact (s.length - 2 + 1) w
  have big : s.utf8ByteSize > 0x40000 := by rw [h.length]; omega
  have no (w : World) : granted (4 * (s.toList.length - 1)) w = false := by
    unfold granted; rw [ite_eq_right (by omega)]; exact above_cap (by omega) w
  rw [text, getitem.eq_def]
  simp only [view_bind, copySpan, span_back (n := s.length) (by omega) w, End.next, first]
  cases g1 : granted (s.length - 2 + 1) w
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, a, b⟩ := memory_ends (asked (s.length - 2 + 1) w) (α := Value)
    exact ⟨_, t, b, by rw [a]⟩
  · simp only [↓reduceIte, view_pure, big, view_bind, price h (by omega), room_exact, no, Bool.false_eq_true]
    obtain ⟨t, a, b⟩ := memory_ends (asked (4 * (s.toList.length - 1)) (asked (s.length - 2 + 1) w)) (α := Value)
    exact ⟨_, t, b, by rw [a]; rfl⟩

/-- And such a text is in the domain: digits only, and the machine can count its bytes. On 64 bits. -/
theorem in_domain (wide : USize.size = 2 ^ 64) : ∃ s : String, (2 ≤ s.toList.length ∧ ∀ c ∈ s.toList, '0' ≤ c ∧ c ≤ '9') ∧ Ascii s.toList ∧ Ref.Fits s ∧ 17179869186 ≤ s.toList.length := by
  have l : (String.ofList (List.replicate 17179869186 '0')).toList = List.replicate 17179869186 '0' := String.toList_ofList
  have size : (String.ofList (List.replicate 17179869186 '0')).toList.length = 17179869186 := by rw [l, List.length_replicate]
  have asc : Ascii (String.ofList (List.replicate 17179869186 '0')).toList := by rw [l]; intro c m; rw [List.eq_of_mem_replicate m]; decide
  refine ⟨String.ofList (List.replicate 17179869186 '0'), ⟨by rw [size]; omega, ?_⟩, asc, ?_, by rw [size]; exact Nat.le_refl _⟩
  · rw [l]; intro c m; rw [List.eq_of_mem_replicate m]; decide
  · unfold Ref.Fits; rw [asc.length, size, wide]; omega

-- ------------------------------------------------------------
-- The exception: its class, and the world that is left
-- ------------------------------------------------------------

/-- Both answers are yes, **each in the world where the question is put**: the second one after the first. -/
def allowed (n : Nat) (w : World) : Bool := granted (n - 1) w && granted (4 * (n - 1)) (asked (n - 1) w)

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {d : Nat} {me : U}
theorem asked_keeps {P : World → Prop} (asks : ∀ n, Keeps P (sizeOk.tryRoom n)) (n : Nat) {w : World} (h : P w) : P (asked n w) := by
  unfold asked; split
  · exact h
  · exact asks n w h
include G
/-- **What `outOfMemory` raises is a new instance of the class `MemoryError`**, without arguments: the object that is raised is `.obj (.cls me) …`, where `me` is the class that the interpreter has under this name. It is waiting to be caught, and the rest is as it was. -/
theorem told_memory {α : Type} (error : excT "MemoryError" = .cls me) (more : 0 < s.left) :
    Raised (Any.Told A s F d) (outOfMemory : M α) fun e t => Thrown (fun s => Any.Told A s F d) s me #[] e t := by
  unfold outOfMemory; rw [error]
  exact told_throw G more me nofun

/-- **`s[-2::-1]`, in a world of which something is told, for every length**: where both questions are answered yes, the text; where one is answered no, a new `MemoryError`. What is told stays told in both cases. -/
theorem told_sliced (B : Backward) (error : excT "MemoryError" = .cls me) (more : 0 < s.left) (asks : ∀ n, Keeps (Any.Told A s F d) (sizeOk.tryRoom n)) {x : String} (h : Ascii x.toList) (two : 2 ≤ x.toList.length) (fits : Ref.Fits x)
    (w : World) (hw : Any.Told A s F d w) :
    if allowed x.toList.length w then ∃ t, view (getitem (mkText x) (.slice (.int (-2)) .none (.int (-1)))) w = .ok (mkText (String.ofList x.toList.dropLast.reverse)) t ∧ Any.Told A s F d t
    else ∃ t, view (getitem (mkText x) (.slice (.int (-2)) .none (.int (-1)))) w = .err t ∧ Thrown (fun s => Any.Told A s F d) s me #[] (raised t) (after takeErr t) := by
  have h1 := asked_keeps asks (x.toList.length - 1) hw
  have h2 := asked_keeps asks (4 * (x.toList.length - 1)) h1
  rw [slice_exact B h two fits]
  by_cases g1 : granted (x.toList.length - 1) w = true
  · by_cases g2 : granted (4 * (x.toList.length - 1)) (asked (x.toList.length - 1) w) = true
    · simp only [allowed, sliced, g1, g2, Bool.and_self, ↓reduceIte]; exact ⟨_, rfl, h2⟩
    · simp only [allowed, sliced, g1, g2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact told_memory G error more _ h2
  · simp only [allowed, sliced, g1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact told_memory G error more _ h1
end
/-- Up to 524289 characters nothing is asked, so nothing is refused. -/
theorem allowed_few {n : Nat} (few : n ≤ 524289) (w : World) : allowed n w = true := by
  simp [allowed, granted, show n - 1 ≤ 0x200000 by omega, show 4 * (n - 1) ≤ 0x200000 by omega]
/-- From 17179869186 on, the second question is refused, whatever the world. -/
theorem allowed_huge {n : Nat} (huge : 17179869186 ≤ n) (w : World) : allowed n w = false := by
  have : granted (4 * (n - 1)) (asked (n - 1) w) = false := by unfold granted; rw [ite_eq_right (by omega)]; exact above_cap (by omega) _
  simp [allowed, this]
end LeanPython.VM.Kernel
