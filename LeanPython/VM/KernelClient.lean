import LeanPython.VM.KernelLenCall
import LeanPython.VM.KernelWithLists
set_option autoImplicit false
/-! A call that appends to a list and counts one, `def f(xs, ys, x): xs.append(x); return len(ys)`, from `callFunc`: no law says what a read of a list gives, or what `append` leaves. `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M

-- ------------------------------------------------------------
-- The laws that a call of this kind uses
-- ------------------------------------------------------------

/-- A frame is told: one runs. -/
def Running (L : Life) : Prop := ∃ fr, L.frames fr ≠ none
/-- **The laws that the proof of such a call uses**, and no other: of a call by a value, of the read of a variable and of a name, of what stands around `append`. None says what the cell of a list holds, none speaks of a dict that is told. -/
structure CallLaws (X : Facts) (A : Life → World → Prop) : Prop where
  quiet : ∀ L w, A L w → (attending w).val = false
  quiet_keeps : ∀ L, Keeps (A L) attending
  untraced : ∀ L w, A L w → (tracing.get w).val = false
  plain : ∀ (L : Life) fr w, L.frames fr ≠ none → A L w → (hasFrameObj fr w).val = false
  pos : ∀ L p, Keeps (A L) (setPos p)
  empty : ∀ L f n w, Running L → A L w → (argArr f n w).val = #[]
  empty_keeps : ∀ L f n, Running L → Keeps (A L) (argArr f n)
  room : ∀ L w, Running L → A L w → (stackLow w).val = false
  room_keeps : ∀ L, Running L → Keeps (A L) stackLow
  -- a call
  usual : ∀ (L : Life) r fd args w, X.funcs r = some fd → Usual fd.code.info args.size → A L w → (usualCall r args #[] tracing.ref Mon.watching.ref w).val = true
  opens : ∀ (L : Life) r fd args w, X.funcs r = some fd → Usual fd.code.info args.size → (∀ v ∈ args, X.quiet L.isList L.isDict v) → A L w → let o := openFrame r args curFrame.ref curPos.ref w
    L.frames o.val = none ∧ o.val.code = fd.code ∧ o.val.globals = fd.globals ∧ o.val.builtins = fd.builtins ∧ A (L.frame o.val (Vars.of args)) o.state
  deep : ∀ L w, A L w → (depth.get w).val = L.depth
  limit : ∀ L w, A L w → (recLimit.get w).val = X.limit
  deepen : ∀ (L : Life) d w, A L w → A { L with depth := d } (after (setPosPrim depth.ref d) w)
  enter : ∀ (L : Life) fr, L.frames fr ≠ none → L.host = none → L.begun = none → L.now = none → Keeps (A L) (enterFrame curFrame.ref fr)
  leave : ∀ (L : Life) fr, L.frames fr ≠ none → L.now = none → Keeps (A L) (leaveFrame curFrame.ref fr)
  dropped : ∀ (L : Life) fr w, L.frames fr ≠ none → A L w → (dropFrame fr w).val = .clean ∧ A L (dropFrame fr w).state
  forget : ∀ (L : Life) fr w, A L w → A { L with frames := closed L.frames fr } w
  -- variables, names
  var : ∀ (L : Life) fr σ i w, L.frames fr = some σ → i < fr.code.info.slotNames.size → A L w → (slotGetPrim fr.locals.ref i w).val = σ i
  glob : ∀ L (fr : Frame) n v w, X.names fr.globals n = some v → A L w → (dictStr fr.globals n.h n.s w).val = v
  glob_keeps : ∀ L (fr : Frame) (n : Nm), Keeps (A L) (dictStr fr.globals n.h n.s)
  built : ∀ L (fr : Frame) n v w, X.names fr.builtins n = some v → A L w → (dictStr fr.builtins n.h n.s w).val = v
  built_keeps : ∀ L (fr : Frame) (n : Nm), Keeps (A L) (dictStr fr.builtins n.h n.s)
  record : ∀ L r f w, X.records r = some f → A L w → (rdFn r w).val = f
  -- around `append`, of a list `r` that is told
  unopened : ∀ (L : Life) r w, Running L → L.isList r → A L w → (listOpen.get w).val = false
  calm : ∀ (L : Life) r w, Running L → L.isList r → A L w → (hailed w).val = false
  calm_keeps : ∀ (L : Life) r, Running L → L.isList r → Keeps (A L) hailed
  let_go : ∀ (L : Life) r, Running L → L.isList r → Keeps (A L) (letEnd .none)

/-- **What is said of the lists that are told**: the read of the interpreter gives these items, and `append` leaves them with one more. In `Core` these are laws (`holds`, `holds_keeps`, `Grows.push`). -/
structure Shelves (X : Facts) (A : Life → World → Prop) : Prop where
  holds : ∀ (L : Life) r w, L.isList r → A L w → (rdList r w).val = L.lists r
  holds_keeps : ∀ (L : Life) r, L.isList r → Keeps (A L) (rdList r)
  push : ∀ (L : Life) r v w, L.isList r → X.quiet L.isList L.isDict v → (L.lists r).size < 0x20000 → A L w → ∃ t, view (listPush r v) w = .ok () t ∧ A (L.list r ((L.lists r).push v)) t

theorem Life.list_self (L : Life) (r : U) : L.list r (L.lists r) = L := by
  have : L.lists.at r (L.lists r) = L.lists := by funext u; by_cases h : u = r <;> simp [Heap.at, h]
  simp only [Life.list, this]

-- ------------------------------------------------------------
-- The same laws, with what the lists hold told by the read
-- ------------------------------------------------------------

/-- **No list that is told is a cell that such a call writes**: the depth, the frame that runs, the position, the variables of a frame that is told. Of the handles alone: no world is spoken of. -/
def Apart (L : Life) : Prop := ∀ r, L.isList r → r ≠ depth.ref ∧ r ≠ curFrame.ref ∧ r ≠ curPos.ref ∧ ∀ fr, L.frames fr ≠ none → r ≠ fr.locals.ref
/-- What is told, with the lists (`WithLists`), none of them such a cell. -/
def Shelved (A : Life → World → Prop) (L : Life) (w : World) : Prop := Apart L ∧ WithLists A L w

/-- **The flag `attention` is as it was**, and says for what it is raised as it did. -/
def FlagStays (w t : World) : Prop := (attending t).val = (attending w).val ∧ (hailed t).val = (hailed w).val
/-- **`A` follows an `append`**: of the world that this `append` leads to, and of no other, where the items of the told list stand with one more, which is a value that is told, no other cell changed, and the flag is as it was: `A` holds of what is told then. A choice of `A`, which may tell what the lists hold and need not.
Of the interpreter it asks more than it seems: what `A` says by other primitives (the stack, a trace, an object for a frame) has to be true after the write too, and no type says that these do not look at a list. In `Core` that is in `grows`. -/
def Follows (X : Facts) (A : Life → World → Prop) : Prop :=
  ∀ (L : Life) r v w t, L.isList r → X.quiet L.isList L.isDict v → (L.lists r).size < 0x20000 → Shelved A L w → view (listPush r v) w = .ok () t → Wrote r ((L.lists r).push v) w t → FlagStays w t → A (L.list r ((L.lists r).push v)) t
/-- **The variables of a new frame are no list that is told.** A law of a new cell, as `Core.list_new`, but not one of `Ground`: of an `A` that tells only of lists that live. -/
def NewFrame (X : Facts) (A : Life → World → Prop) : Prop := ∀ (L : Life) r fd args w, X.funcs r = some fd → Usual fd.code.info args.size → (∀ v ∈ args, X.quiet L.isList L.isDict v) → A L w →
  ¬ L.isList (openFrame r args curFrame.ref curPos.ref w).val.locals.ref
/-- **`append` does not raise the flag `attention`**: the operation itself, of a value that is told, on a short list. Where something else came between the two worlds (`Outside`: a signal, another thread, a callback, a finalizer) it says nothing. Not proved, and no part of `WorldMemory`: a hypothesis by itself. -/
def Spares (X : Facts) (Outside : World → World → Prop) (A : Life → World → Prop) : Prop :=
  ∀ (L : Life) r v w t, L.isList r → X.quiet L.isList L.isDict v → (L.lists r).size < 0x20000 → Shelved A L w → view (listPush r v) w = .ok () t → ¬ Outside w t → FlagStays w t
/-- **Nothing else comes during that `append`.** A hypothesis on the run, not on the C of `append`: as `quiet` of the steps before it. -/
def Undisturbed (X : Facts) (Outside : World → World → Prop) (A : Life → World → Prop) : Prop :=
  ∀ (L : Life) r v w t, L.isList r → X.quiet L.isList L.isDict v → (L.lists r).size < 0x20000 → Shelved A L w → view (listPush r v) w = .ok () t → ¬ Outside w t

section
variable {A : Life → World → Prop} {X : Facts}
theorem Shelved.stays {L : Life} {P : U → Prop} {w v : World} (h : Shelved A L w) (now : A L v) (s : VM.Lists P w v) (not : ∀ r, L.isList r → ¬ P r) : Shelved A L v :=
  ⟨h.1, h.2.step now (fun _ is => ⟨is, rfl⟩) s not⟩
theorem Shelved.same {L : Life} {w v : World} (h : Shelved A L w) (e : v = w) : Shelved A L v := e ▸ h

/-- **The laws of such a call hold with the lists told, if they hold without them.** Nothing more is supposed of a step: that it leaves the lists is in the type of its primitive. -/
theorem CallLaws.shelved (R : CallLaws X A) (fresh : NewFrame X A) : CallLaws X (Shelved A) where
  quiet L w h := R.quiet L w h.2.1
  quiet_keeps L w h := h.stays (R.quiet_keeps L w h.2.1) (attending_still w).lists fun _ _ => id
  untraced L w h := R.untraced L w h.2.1
  plain L fr w on h := R.plain L fr w on h.2.1
  pos L p w h := h.stays (R.pos L p w h.2.1) (setPosPrim_lists _ _ w) fun r is => (h.1 r is).2.2.1
  empty L f n w on h := R.empty L f n w on h.2.1
  empty_keeps L f n on w h := h.stays (R.empty_keeps L f n on w h.2.1) (argArr_still f n w).lists fun _ _ => id
  room L w on h := R.room L w on h.2.1
  room_keeps L on w h := h.stays (R.room_keeps L on w h.2.1) (stackLow_still w).lists fun _ _ => id
  usual L r fd args w fn us h := R.usual L r fd args w fn us h.2.1
  opens L r fd args w fn us fits h := by
    obtain ⟨no, c, g, b, a⟩ := R.opens L r fd args w fn us fits h.2.1
    refine ⟨no, c, g, b, fun q is => ⟨(h.1 q is).1, (h.1 q is).2.1, (h.1 q is).2.2.1, fun fr on => ?_⟩, h.2.step a (fun _ is => ⟨is, rfl⟩) (openFrame_lists r args curFrame.ref curPos.ref w) fun q is e => fresh L r fd args w fn us fits h.2.1 (e ▸ is)⟩
    by_cases e : fr = (openFrame r args curFrame.ref curPos.ref w).val
    · subst e; exact fun e => fresh L r fd args w fn us fits h.2.1 (e ▸ is)
    · exact (h.1 q is).2.2.2 fr (by simpa [Life.frame, Kernel.opened, e] using on)
  deep L w h := R.deep L w h.2.1
  limit L w h := R.limit L w h.2.1
  deepen L d w h := ⟨h.1, h.2.step (R.deepen L d w h.2.1) (fun _ is => ⟨is, rfl⟩) (setPosPrim_lists _ _ w) fun r is => (h.1 r is).1⟩
  enter L fr on a b c w h := h.stays (R.enter L fr on a b c w h.2.1) (enterFrame_lists _ _ w) fun r is => (h.1 r is).2.1
  leave L fr on a w h := h.stays (R.leave L fr on a w h.2.1) (leaveFrame_lists _ _ w) fun r is => (h.1 r is).2.1
  dropped L fr w on h := let ⟨c, a⟩ := R.dropped L fr w on h.2.1; ⟨c, h.stays a (dropFrame_lists fr w) fun r is => (h.1 r is).2.2.2 fr on⟩
  forget L fr w h := ⟨fun r is => ⟨(h.1 r is).1, (h.1 r is).2.1, (h.1 r is).2.2.1, fun g on => (h.1 r is).2.2.2 g fun e => on (by simp [closed, e])⟩,
    h.2.step (P := fun _ => False) (R.forget L fr w h.2.1) (fun _ is => ⟨is, rfl⟩) (.refl _ w) fun _ _ => id⟩
  var L fr σ i w on size h := R.var L fr σ i w on size h.2.1
  glob L fr n v w f h := R.glob L fr n v w f h.2.1
  glob_keeps L fr n w h := h.stays (R.glob_keeps L fr n w h.2.1) (dictStr_still _ _ _ w).lists fun _ _ => id
  built L fr n v w f h := R.built L fr n v w f h.2.1
  built_keeps L fr n w h := h.stays (R.built_keeps L fr n w h.2.1) (dictStr_still _ _ _ w).lists fun _ _ => id
  record L r f w e h := R.record L r f w e h.2.1
  unopened L r w on is h := R.unopened L r w on is h.2.1
  calm L r w on is h := R.calm L r w on is h.2.1
  calm_keeps L r on is w h := h.stays (R.calm_keeps L r on is w h.2.1) (hailed_still w).lists fun _ _ => id
  let_go L r on is w h := h.stays (R.let_go L r on is w h.2.1) (letEnd_lists _ w) fun _ _ => id

/-- **What the laws said of the lists, as theorems**: `holds` by the read, `append` from `WorldMemory`. -/
theorem shelves_told (M : WorldMemory) {Outside : World → World → Prop} (follows : Follows X A) (spares : Spares X Outside A) (alone : Undisturbed X Outside A) : Shelves X (Shelved A) where
  holds _ _ _ is h := (h.2.read is).1
  holds_keeps _ _ is _ h := h.same (h.2.read is).2
  push L r v w is fits short h := by
    obtain ⟨free, holds⟩ := h.2.2.2 r is
    obtain ⟨t, run, wrote⟩ := push_wrote M r v w free (by rw [holds]; exact short)
    rw [holds] at wrote
    refine ⟨t, run, h.1, follows L r v w t is fits short h run wrote (spares L r v w t is fits short h run (alone L r v w t is fits short h run)), ⟨r, (wrote.2.1 r).trans free⟩, fun q iq => ⟨(wrote.2.1 q).trans (h.2.2.2 q iq).1, ?_⟩⟩
    by_cases e : q = r
    · subst e; exact wrote.1.trans (Heap.at_same ..).symm
    · exact (wrote.2.2 _ q e).trans ((h.2.2.2 q iq).2.trans (Heap.at_other _ _ e).symm)
end

-- ------------------------------------------------------------
-- The call
-- ------------------------------------------------------------

section
variable {X : Facts} {B : Life → World → Prop} (R : CallLaws X B) {s t : Stock} {F : Frame → Option Vars} {d : Nat} {fr : Frame}
include R
theorem CallLaws.calls (on : F fr ≠ none) : Calls fr (Any.Told B s F d) where
  quiet := Any.held_is fun _ w a => R.quiet _ w a
  untraced := Any.held_is fun _ w a => R.untraced _ w a
  plain := Any.held_is fun _ w a => R.plain _ fr w on a
  quiet_keeps := Any.held_keeps R.quiet_keeps
  untraced_keeps := get_keeps _ _
  plain_keeps w h := as_was (hasFrameObj_state fr w) h
  pos_keeps p := Any.held_keeps fun L => R.pos L p
  empty f n := Any.held_is fun _ w a => R.empty _ f n w ⟨fr, on⟩ a
  empty_keeps f n := fun w ⟨c, a, o⟩ => ⟨c, R.empty_keeps _ f n ⟨fr, on⟩ w a, o⟩
  room := Any.held_is fun _ w a => R.room _ w ⟨fr, on⟩ a
  room_keeps := fun w ⟨c, a, o⟩ => ⟨c, R.room_keeps _ ⟨fr, on⟩ w a, o⟩
theorem CallLaws.named {n : Nm} {v : Value} (f : X.Finds fr.globals fr.builtins n v) : Named fr n v (Any.Told B s F d) where
  there w h := by
    obtain ⟨c, a, _⟩ := h
    rcases f with f | ⟨f, g⟩
    · exact .inl (R.glob _ fr n v w f a)
    · exact .inr ⟨R.glob _ fr n _ w f a, Any.held_is fun _ w a => R.built _ fr n v w g a⟩
  keeps := Any.held_keeps fun L => R.glob_keeps L fr n
  keeps' := Any.held_keeps fun L => R.built_keeps L fr n
theorem CallLaws.loc {σ : Vars} {j p : Nat} {n : String} {v : Value} (size : j < fr.code.info.slotNames.size) (is : σ j = v) (bound : v ≠ .unbound) :
    Does (Any.Told B s (opened F fr σ) d) (quick evalB fr (.loc j n p)) v (Any.Told B s (opened F fr σ) d) := fun w h =>
  ⟨_, quick_loc fr j p n w _ _ (says_of _ w v (by obtain ⟨c, a, _⟩ := h; exact (R.var _ fr σ j w (opened_same F fr σ) size a).trans is)) bound, as_was (slotGet_state ..) h⟩
variable (V : Shelves X B)
include V
theorem CallLaws.grows (on : F fr ≠ none) {r : U} (is : s.isList r) : Grows fr r (X.quiet s.isList s.isDict) fun l => Any.Told B { s with lists := s.lists.at r l } F d where
  still l := (R.calls on).toStill
  closed l := Any.held_is fun _ w a => R.unopened _ r w ⟨fr, on⟩ is a
  closed_keeps l := get_keeps _ _
  calm l := Any.held_is fun _ w a => R.calm _ r w ⟨fr, on⟩ is a
  calm_keeps l := fun w ⟨c, a, o⟩ => ⟨c, R.calm_keeps _ r ⟨fr, on⟩ is w a, o⟩
  let_go l := fun w ⟨c, a, o⟩ => ⟨c, R.let_go _ r ⟨fr, on⟩ is w a, o⟩
  push l v w short fits h := by
    obtain ⟨c, a, o⟩ := h
    obtain ⟨t, run, b⟩ := V.push _ r v w is fits (by simpa [Stock.life, Heap.at] using short) a
    refine ⟨t, run, c, ?_, o⟩
    simpa [Stock.life, Life.list, Heap.at_at, Heap.at] using b
/-- **`len(e)`**, of a list that is told. -/
theorem CallLaws.len (on : F fr ≠ none) {r : U} (is : s.isList r) {lenN : Nm} (len : X.Len fr.globals fr.builtins lenN) {e : E} (p q : Nat) (arg : Does (Any.Told B s F d) (quick evalB fr e) (.list r) (Any.Told B s F d)) :
    Does (Any.Told B s F d) (quick evalB fr (.call p (.glob lenN q) #[e])) (.int (s.lists r).size) (Any.Told B s F d) := by
  obtain ⟨tag, c, f, general, finds, rec, one⟩ := len
  exact does_size (does_glob rfl (R.named finds)) (fun w ⟨_, a, _⟩ => by rw [R.record _ c f w rec a]; exact one) (get_keeps _ _) arg (R.calls on) (fun w ⟨_, a, _⟩ => by rw [V.holds _ r w is a])
    fun w ⟨c, a, o⟩ => ⟨c, V.holds_keeps _ r is w a, o⟩
omit V in
/-- **A call whose body ends by a value.** -/
theorem CallLaws.call {f : U} {fd : FuncData} {args : Array Value} {v : Value} (fn : X.funcs f = some fd) (usual : Usual fd.code.info args.size) (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (room : d < X.limit)
    (body : ∀ fr, F fr = none → fr.code = fd.code → fr.globals = fd.globals → fr.builtins = fd.builtins →
      Does (Any.Told B s (opened F fr (Vars.of args)) (d + 1)) (bodyFrom fr fr.code.body 0) v (Any.Told B t (opened F fr (Vars.of args)) (d + 1))) :
    Does (Any.Told B s F d) (callFunc f args #[]) v (Any.Told B t F d) := by
  intro w ⟨c, a, o⟩
  have a1 := R.usual _ f fd args w fn usual a
  obtain ⟨no, fc, fg, fb, a2⟩ := R.opens _ f fd args _ fn usual fits (as_was (usualCall_state f args #[] tracing.ref Mon.watching.ref w) a)
  generalize e : openFrame f args curFrame.ref curPos.ref (after (usualCall f args #[] tracing.ref Mon.watching.ref) w) = made at no fc fg fb a2
  obtain ⟨fr, w2⟩ := made
  simp only at no fc fg fb a2
  have on : opened F fr (Vars.of args) fr ≠ none := Any.on_ F fr _
  have a3 := as_was (depth.get_state w2) a2
  have a4 := as_was (recLimit.get_state (after depth.get w2)) a3
  have a5 := R.enter _ fr on rfl rfl rfl _ (R.deepen _ (d + 1) _ a4)
  obtain ⟨u, run, c', b, o'⟩ := body fr no fc fg fb _ (as_was (tracing.get_state _) (⟨c, a5, o⟩ : Any.Told B s (opened F fr (Vars.of args)) (d + 1) _))
  have b1 := R.quiet_keeps _ _ b
  have b2 := R.deepen _ d _ b1
  have all := run_ok fr d _ v w2 _ _ _ _ (says_of depth.get w2 d (R.deep _ _ a2)) (says_of recLimit.get _ _ rfl) (by rw [R.limit _ _ a3]; exact room)
    (value_ok fr _ _ _ _ _ (says_of tracing.get _ _ (R.untraced _ _ a5)) run (says_of attending _ _ (R.quiet _ _ b))) (says_of (hasFrameObj fr) _ _ (R.plain _ fr _ on b2))
  have b3 := R.leave _ fr on rfl _ (R.pos _ fr.callPos _ (as_was (hasFrameObj_state fr _) b2))
  obtain ⟨clean, b4⟩ := R.dropped _ fr _ on b3
  have b5 := R.forget _ fr _ b4
  have ended : after (endFrame fr) (left fr (after (hasFrameObj fr) (after (setPosPrim depth.ref d) (after attending u)))) =
      (dropFrame fr (left fr (after (hasFrameObj fr) (after (setPosPrim depth.ref d) (after attending u))))).state := by
    show ((match (dropFrame fr _).val with | .clean => pure () | e => endMore e : BaseIO Unit) (dropFrame fr _).state).state = _
    rw [clean]; rfl
  have last : Any.Told B t F d (after (endFrame fr) (left fr (after (hasFrameObj fr) (after (setPosPrim depth.ref d) (after attending u))))) := by
    rw [ended]; exact ⟨c', by simpa [Stock.life, closed_opened _ no] using b5, o'⟩
  refine ⟨_, ?_, last⟩
  rw [call_usual f args #[] fr w _ w2 (says_of _ w true a1) (by rw [says, view_lift, e]), all]
  rfl

include V in
/-- **`def f(xs, ys, x): xs.append(x); return len(ys)`, from its call.** The two may be one list. -/
theorem CallLaws.append_and_count {f xs ys : U} {fd : FuncData} {v : Value} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3) (size : fd.code.info.slotNames.size = 3) (room : d < X.limit) (isx : s.isList xs) (isy : s.isList ys)
    (fits : X.quiet s.isList s.isDict v) (bound : v ≠ .unbound) (short : (s.lists xs).size < 0x20000) {app lenN : Nm} (name : app.h = appendH) (len : X.Len fd.globals fd.builtins lenN) {p1 p2 p3 p4 p5 p6 p7 : Nat} {na nb nx : String} {l : Array Nat} {q : Bool}
    (code : fd.code.body = .mk #[.expr (.meth p1 p2 (.loc 0 na p3) app #[.loc 2 nx p4]), .ret (.call p5 (.glob lenN p6) #[.loc 1 nb p7])] l q) :
    let now := s.lists.at xs ((s.lists xs).push v)
    Does (Any.Told B s F d) (callFunc f #[.list xs, .list ys, v] #[]) (.int (now ys).size) (Any.Told B { s with lists := now } F d) := by
  intro now
  refine R.call fn usual (fun u m => ?_) room fun fr no fc fg fb => ?_
  · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact .list isx
    · exact .list isy
    · exact fits
  have on := Any.on_ F fr (Vars.of #[.list xs, .list ys, v])
  have slot {k : Nat} (h : k < 3) : k < fr.code.info.slotNames.size := by rw [fc, size]; exact h
  have self : { s with lists := s.lists.at xs (s.lists xs) } = s := by
    have : s.lists.at xs (s.lists xs) = s.lists := by funext u; by_cases h : u = xs <;> simp [Heap.at, h]
    rw [this]
  have push := append_after fr xs _ _ (R.grows V (s := s) (d := d + 1) on isx) p1 p2 (.loc 0 na p3) (.loc 2 nx p4) app v (s.lists xs) (s.lists xs) name short fits
    (by rw [self]; exact R.loc (slot (k := 0) (by omega)) rfl nofun) (by rw [self]; exact R.loc (slot (k := 2) (by omega)) rfl bound)
  rw [self] at push
  have count := R.len V (s := { s with lists := now }) (d := d + 1) on isy (fg ▸ fb ▸ len) p5 p6 (R.loc (j := 1) (n := nb) (p := p7) (slot (by omega)) rfl nofun)
  rw [fc, code]
  refine goes_after (o := some _) (E := fun _ _ => True) (by simp) (R.calls on).toStill (fun _ => nofun) push fun w h => ?_
  have still := (R.calls (s := { s with lists := now }) (d := d + 1) on).toStill
  obtain ⟨t, run, ht⟩ := count _ (still.pos_keeps l[1]! _ (still.quiet_keeps _ h))
  exact ⟨_, body_ret fr _ l q 1 (by simp) _ rfl w _ t _ _ (says_of attending _ _ (still.quiet _ h)) run (says_of attending _ _ (still.quiet _ ht)), still.quiet_keeps _ ht⟩
end

/-- **The same call, with no law on what a list holds**: what is told of the lists is told by the read of the interpreter (`Shelved`). Supposed: `CallLaws`, `NewFrame`, `WorldMemory`, `Follows`, `Spares` and `Undisturbed`, of an `A` that need not tell what a list holds. In the world where it begins: nothing is owed to C on the lists that are told, and none of
them is a cell that the call writes (`Apart`). Of these, `CallLaws` alone is a part of `Ground`. -/
theorem append_and_count_shelved {X : Facts} {A : Life → World → Prop} (R : CallLaws X A) (fresh : NewFrame X A) (M : WorldMemory) {Outside : World → World → Prop} (follows : Follows X A) (spares : Spares X Outside A) (alone : Undisturbed X Outside A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
    {f xs ys : U} {fd : FuncData} {v : Value} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3) (size : fd.code.info.slotNames.size = 3) (room : d < X.limit) (isx : s.isList xs) (isy : s.isList ys)
    (fits : X.quiet s.isList s.isDict v) (bound : v ≠ .unbound) (short : (s.lists xs).size < 0x20000) {app lenN : Nm} (name : app.h = appendH) (len : X.Len fd.globals fd.builtins lenN) {p1 p2 p3 p4 p5 p6 p7 : Nat} {na nb nx : String} {l : Array Nat} {q : Bool}
    (code : fd.code.body = .mk #[.expr (.meth p1 p2 (.loc 0 na p3) app #[.loc 2 nx p4]), .ret (.call p5 (.glob lenN p6) #[.loc 1 nb p7])] l q) :
    let now := s.lists.at xs ((s.lists xs).push v)
    Does (Any.Told (Shelved A) s F d) (callFunc f #[.list xs, .list ys, v] #[]) (.int (now ys).size) (Any.Told (Shelved A) { s with lists := now } F d) :=
  (R.shelved fresh).append_and_count (shelves_told M follows spares alone) fn usual size room isx isy fits bound short name len code
/-- info: 'LeanPython.VM.Kernel.append_and_count_shelved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append_and_count_shelved

-- ------------------------------------------------------------
-- `CallLaws` asks nothing that `Ground` did not
-- ------------------------------------------------------------

/-- **`CallLaws` is a part of `Ground`**, the laws of today. -/
theorem call_laws {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) : CallLaws X A where
  quiet := G.quiet
  quiet_keeps := G.quiet_keeps
  untraced := G.untraced
  plain L fr w on h := (G.calls L fr on).plain w h
  pos := G.pos
  empty := fun L f n w ⟨fr, on⟩ h => (G.calls L fr on).empty f n w h
  empty_keeps := fun L f n ⟨fr, on⟩ => (G.calls L fr on).empty_keeps f n
  room := fun L w ⟨fr, on⟩ h => (G.calls L fr on).room w h
  room_keeps := fun L ⟨fr, on⟩ => (G.calls L fr on).room_keeps
  usual := G.usual
  opens L r fd args w fn us fits h := G.toCore.open_ L r fd args w fn us fits h
  deep := G.deep
  limit := G.limit
  deepen := G.deepen
  enter L fr on a b c w h := by
    have := G.unhost _ _ (G.enter L fr w on h)
    cases L; simp only at a b c; subst a b c; exact this
  leave := G.leave
  dropped := G.dropped
  forget := G.forget
  var L fr σ i w on size h := by
    have e : L.frame fr σ = L := by simp only [Life.frame, opened_self on]
    exact (G.locals L fr (by rw [on]; nofun)).read σ i w size (by rw [e]; exact h)
  glob := G.glob
  glob_keeps := G.glob_keeps
  built := G.built
  built_keeps := G.built_keeps
  record := G.record
  unopened := fun L r w ⟨fr, on⟩ is h => (G.grows L fr r on is).closed (L.lists r) w (by rw [Life.list_self]; exact h)
  calm := fun L r w ⟨fr, on⟩ is h => (G.grows L fr r on is).calm (L.lists r) w (by rw [Life.list_self]; exact h)
  calm_keeps := fun L r ⟨fr, on⟩ is w h => by have := (G.grows L fr r on is).calm_keeps (L.lists r) w (by rw [Life.list_self]; exact h); rw [Life.list_self] at this; exact this
  let_go := fun L r ⟨fr, on⟩ is w h => by have := (G.grows L fr r on is).let_go (L.lists r) w (by rw [Life.list_self]; exact h); rw [Life.list_self] at this; exact this
end LeanPython.VM.Kernel
