import LeanPython.VM.KernelClientSeen
set_option autoImplicit false
/-! A call that appends to a list and counts one, and **what is asked of its own steps only**: each answer of C that it reads from the frame that is opened to its drop, once, in the world where it reads it. That the call is usual, and the frame's code and cell, are premises beside these; the read of `ys` is not asked, it is proved. No predicate on worlds, no law about any other step; `WorldMemory` alone speaks of every world. `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M

-- ------------------------------------------------------------
-- A run, step by step
-- ------------------------------------------------------------

/-- One thing in a run: something is asked of the world where it stands, a primitive leads to the next world, an `append` does. -/
inductive Act where
  | ask (q : World → Prop)
  | go (x : World → World)
  | append (r : U) (v : Value)
/-- **What is asked along a run that begins in `w` is true**, each of the world that the steps before it have led to; of an `append`, every world that it ends in with `.ok`. So `Along` alone is true where an `append` fails: under the premises of `RunStatement` there is exactly one such world (`append_one`). -/
def Along : List Act → World → Prop
  | [], _ => True
  | .ask q :: l, w => q w ∧ Along l w
  | .go x :: l, w => Along l (x w)
  | .append r v :: l, w => ∀ t, view (listPush r v) w = .ok () t → Along l t

/-- What a name gives, and the world after: in the globals, and if it is not there, among the built-in names. -/
noncomputable def found (globals builtins : U) (n : Nm) (w : World) : Value × World :=
  match dictStr globals n.h n.s w with
  | ⟨.unbound, t⟩ => ((dictStr builtins n.h n.s t).val, (dictStr builtins n.h n.s t).state)
  | ⟨v, t⟩ => (v, t)

/-- The flag `attention` is looked at, and is not raised. -/
noncomputable def calm : List Act := [.ask fun w => (attending w).val = false, .go (after attending)]
/-- **The steps of `xs.append(x); return len(ys)` in the frame `fr`, in their order**, from the frame that is opened to its drop: what the evaluator does for these two statements. The drop itself is asked (`.clean`), the last step. `d`: the depth. `p2 p5 l`: positions. `tag q g`: `len`, and its record. **No step says what a list holds**; the read of `ys` is not in it. -/
noncomputable def steps (fr : Frame) (xs ys : U) (v : Value) (d : Nat) (lenN : Nm) (tag : String) (q : U) (g : Array Value → Kw → M Value) (p2 p5 : Nat) (l : Array Nat) : List Act :=
  -- the depth, the frame that runs, tracing
  [.ask fun w => (depth.get w).val = d, .ask fun w => d < (recLimit.get w).val, .go (after (setPosPrim depth.ref (d + 1))), .go (after (enterFrame curFrame.ref fr)), .ask fun w => (tracing.get w).val = false]
  -- `xs.append(x)`
  ++ calm ++ [.go (after (setPos l[0]!)), .ask fun w => (slotGetPrim fr.locals.ref 0 w).val = .list xs, .go (after (setPos p2))]
  ++ calm ++ [.ask fun w => (listOpen.get w).val = false, .ask fun w => (slotGetPrim fr.locals.ref 2 w).val = v, .append xs v, .go (after (letEnd .none)), .ask fun w => (hailed w).val = false, .go (after hailed)]
  -- `return len(ys)`
  ++ calm ++ [.go (after (setPos l[1]!)), .ask fun w => (found fr.globals fr.builtins lenN w).1 = .bi tag 0 q, .go fun w => (found fr.globals fr.builtins lenN w).2, .ask fun w => (rdFn q w).val.one = some (lenOne g),
    .ask fun w => (slotGetPrim fr.locals.ref 1 w).val = .list ys, .go (after (setPos p5))]
  ++ calm ++ [.ask fun w => (stackLow w).val = false, .go (after stackLow)]
  -- the value is there; the frame ends
  ++ calm ++ calm ++ [.go (after (setPosPrim depth.ref d)), .ask fun w => (hasFrameObj fr w).val = false, .go (after (setPos fr.callPos)), .go (after (leaveFrame curFrame.ref fr)), .ask fun w => (dropFrame fr w).val = .clean]

/-- The frame that the call makes, and the world after. -/
noncomputable def made (f : U) (args : Array Value) (w : World) : Frame × World := ((openFrame f args curFrame.ref curPos.ref w).val, (openFrame f args curFrame.ref curPos.ref w).state)

/-- **The lists that are told hold these items, and nothing is owed to C on them.** -/
def ListsAre (S : U → Prop) (H : Heap) (w : World) : Prop := ∀ r, S r → dueC r w = false ∧ content (Array Value) r w = H r

/-- **`def f(xs, ys, x): xs.append(x); return len(ys)`, from its call.** The two may be one list. Supposed, and not in `steps`: `WorldMemory`; where the call begins, that the told lists are as told and nothing is owed on them (`ListsAre`); that none of them is `depth`, `curFrame`, `curPos` or the variables of the new frame.
That the flag is down after the `append` is asked as an answer, where `Spares` (the C of `append`) and `Undisturbed` (what comes from outside) stood: this does not say which of the two is believed. -/
def RunStatement : Prop :=
  WorldMemory → ∀ {S : U → Prop} {H : Heap} {w : World} {f xs ys : U} {v : Value} {d : Nat} {app lenN : Nm} {tag : String} {q : U} {g : Array Value → Kw → M Value} {p1 p2 p3 p4 p5 p6 p7 : Nat} {na nb nx : String} {l : Array Nat} {susp : Bool},
  -- the lists
  ListsAre S H w → S xs → S ys → (H xs).size < 0x20000 → (∀ r, S r → r ≠ depth.ref ∧ r ≠ curFrame.ref ∧ r ≠ curPos.ref) →
  -- the program
  v ≠ .unbound → app.h = appendH →
  -- the call, and the frame that it makes
  let args := #[.list xs, .list ys, v]; let fr := (made f args w).1
  (usualCall f args #[] tracing.ref Mon.watching.ref w).val = true →
  fr.code.body = .mk #[.expr (.meth p1 p2 (.loc 0 na p3) app #[.loc 2 nx p4]), .ret (.call p5 (.glob lenN p6) #[.loc 1 nb p7])] l susp → ¬ S fr.locals.ref →
  -- its steps
  Along (steps fr xs ys v d lenN tag q g p2 p5 l) (made f args w).2 →
  let now := H.at xs ((H xs).push v)
  ∃ t, view (callFunc f args #[]) w = .ok (.int (now ys).size) t ∧ ListsAre S now t

-- ------------------------------------------------------------
-- The proof
-- ------------------------------------------------------------

section
variable {S P : U → Prop} {H : Heap} {w t : World}
theorem ListsAre.step (h : ListsAre S H w) (s : VM.Lists P w t) (no : ∀ r, S r → ¬ P r) : ListsAre S H t := fun r is => let ⟨a, b⟩ := h r is; let ⟨c, e⟩ := s r a; ⟨c, (e (no r is)).trans b⟩
theorem ListsAre.still (h : ListsAre S H w) (s : VM.Still w t) : ListsAre S H t := h.step (P := fun _ => False) s.lists fun _ _ => id
theorem ListsAre.same (h : ListsAre S H w) (e : t = w) : ListsAre S H t := e ▸ h
theorem ListsAre.grown (h : ListsAre S H w) {r : U} {a : Array Value} (e : Wrote r a w t) : ListsAre S (H.at r a) t := fun q is => by
  obtain ⟨free, holds⟩ := h q is
  refine ⟨(e.2.1 q).trans free, ?_⟩
  by_cases same : q = r
  · subst same; exact e.1.trans (Heap.at_same ..).symm
  · exact (e.2.2 _ q same).trans (holds.trans (Heap.at_other _ _ same).symm)
end
theorem found_here {a b : U} {n : Nm} {w : World} (no : (dictStr a n.h n.s w).val ≠ .unbound) : found a b n w = ((dictStr a n.h n.s w).val, after (dictStr a n.h n.s) w) := by
  unfold found after; generalize dictStr a n.h n.s w = o at no; obtain ⟨u, t⟩ := o; cases u <;> first | rfl | exact absurd rfl no
theorem found_there {a b : U} {n : Nm} {w : World} (no : (dictStr a n.h n.s w).val = .unbound) : found a b n w = ((dictStr b n.h n.s (after (dictStr a n.h n.s) w)).val, after (dictStr b n.h n.s) (after (dictStr a n.h n.s) w)) := by
  unfold found after; generalize dictStr a n.h n.s w = o at no; obtain ⟨u, t⟩ := o; simp only at no; subst no; rfl
/-- A name that is found, in the globals or among the built-in names. -/
theorem quick_found (fr : Frame) (n : Nm) (p : Nat) (v : Value) (is : callable v = true) (w : World) (there : (found fr.globals fr.builtins n w).1 = v) :
    view (quick evalB fr (.glob n p)) w = .ok v (found fr.globals fr.builtins n w).2 := by
  show view (evalB fr (.glob n p)) w = _
  rw [evalB.eq_def]
  by_cases no : (dictStr fr.globals n.h n.s w).val = .unbound
  · rw [found_there no] at there ⊢
    simp only at there
    simp only [lookupGlobal, view_bind, view_lift (dictStr _ _ _), no, there, End.next]
    cases v <;> first | exact view_pure _ _ | exact absurd is nofun
  · rw [found_here no] at there ⊢
    simp only at there
    simp only [lookupGlobal, view_bind, view_lift (dictStr _ _ _), there, End.next]
    cases v <;> first | exact view_pure _ _ | exact absurd is nofun
/-- A primitive that leaves the world, and what it answers. -/
theorem says_same {α : Type} (x : BaseIO α) (w : World) (a : α) (h : (x w).val = a) (same : (x w).state = w) : says x w = .ok a w := by rw [says, view_lift, h, same]
theorem found_still (a b : U) (n : Nm) (w : World) : VM.Still w (found a b n w).2 := by
  have one := dictStr_still a n.h n.s w
  have two := dictStr_still b n.h n.s (dictStr a n.h n.s w).state
  unfold found
  generalize dictStr a n.h n.s w = o at one two
  obtain ⟨u, t⟩ := o
  cases u <;> first | exact one | exact ⟨fun d => (two.1 d).trans (one.1 d), fun α i d => (two.2 α d).trans (one.2 α d)⟩

theorem len_told {S : U → Prop} {H : Heap} {w : World} (h : ListsAre S H w) {r : U} (is : S r) : (.ok (.int (rdList r w).val.size) (rdList r w).state : End Value) = .ok (.int (H r).size) w := by
  obtain ⟨a, b⟩ := read_told r w (h r is).1; rw [a, b, (h r is).2]
theorem end_clean (fr : Frame) (w : World) (h : (dropFrame fr w).val = .clean) : after (endFrame fr) w = (dropFrame fr w).state := by
  show ((match (dropFrame fr w).val with | .clean => pure () | e => endMore e : BaseIO Unit) (dropFrame fr w).state).state = _
  rw [h]; rfl
theorem push_next (r : U) (v : Value) (w t : World) (h : view (listPush r v) w = .ok () t) : ((view (listPush r v) w).next .err fun _ t => .ok .none t : End Value) = .ok .none t := by rw [h]; rfl

theorem append_and_count_run : RunStatement := by
  intro M S H w f xs ys v d app lenN tag q g p1 p2 p3 p4 p5 p6 p7 na nb nx l susp lists sx sy short own bound name args fr usual code fresh run now
  have h0 := lists.step (openFrame_lists f args curFrame.ref curPos.ref w) fun r is e => fresh (e ▸ is)
  generalize e : openFrame f args curFrame.ref curPos.ref w = o at h0
  have efr : fr = o.val := by show (openFrame f args curFrame.ref curPos.ref w).val = _; rw [e]
  have est : (made f args w).2 = o.state := by show (openFrame f args curFrame.ref curPos.ref w).state = _; rw [e]
  rw [est] at run
  clear_value fr
  simp only [steps, calm, List.cons_append, List.nil_append, Along] at run
  obtain ⟨deep, limit, untraced, q1, x0, q2, closed, x2, run⟩ := run
  -- to the `append`
  have dp := fun r is => (own r is).1
  have cp := fun r is => (own r is).2.1
  have pp := fun r is => (own r is).2.2
  have h1 := h0.step (setPosPrim_lists depth.ref (d + 1) _) dp
  have h2 := h1.step (enterFrame_lists curFrame.ref fr _) cp
  have h3 := h2.still (attending_still _)
  have h4 := h3.step (setPosPrim_lists curPos.ref l[0]! _) pp
  have h5 := h4.step (setPosPrim_lists curPos.ref p2 _) pp
  have h6 := h5.still (attending_still _)
  obtain ⟨t, pushed, wrote⟩ := push_wrote M xs v _ (h6 xs sx).1 (by rw [(h6 xs sx).2]; exact short)
  rw [(h6 xs sx).2] at wrote
  have h7 := h6.grown wrote
  obtain ⟨gone, q3, there, one, x1, q4, room, q5, q6, plain, clean⟩ := run t pushed
  -- to the end
  have h8 := h7.step (letEnd_lists .none t) fun _ _ => id
  have h9 := h8.still (hailed_still _)
  have h10 := h9.still (attending_still _)
  have h11 := h10.step (setPosPrim_lists curPos.ref l[1]! _) pp
  have h12 := h11.still (found_still fr.globals fr.builtins lenN _)
  have h13 := h12.step (setPosPrim_lists curPos.ref p5 _) pp
  have h14 := h13.still (attending_still _)
  have h15 := h14.still (stackLow_still _)
  have h16 := (h15.still (attending_still _)).still (attending_still _)
  have h17 := h16.step (setPosPrim_lists depth.ref d _) dp
  have h18 := (h17.step (setPosPrim_lists curPos.ref fr.callPos _) pp).step (leaveFrame_lists curFrame.ref fr _) cp
  have h19 := h18.step (dropFrame_lists fr _) fun r is e => fresh (e ▸ is)
  have slot (i p : Nat) (n : String) (w : World) (v : Value) (is : (slotGetPrim fr.locals.ref i w).val = v) (b : v ≠ .unbound) : view (quick evalB fr (.loc i n p)) w = .ok v w :=
    quick_loc fr i p n w w v (says_same (slotGetPrim fr.locals.ref i) w v is (slotGet_state ..)) b
  -- the first statement
  have first_ := expr_eq fr (.meth p1 p2 (.loc 0 na p3) app #[.loc 2 nx p4]) _ t _ .none
    (by rw [eval.eq_1, append_eq fr p1 p2 _ _ app _ _ _ _ _ xs v name (slot 0 p3 na _ _ x0 nofun) (says_of attending _ _ q2) (says_same listOpen.get _ _ closed (listOpen.get_state _)) (slot 2 p4 nx _ _ x2 bound)]; exact push_next xs v _ t pushed)
    (says_of hailed _ _ gone)
  -- the second
  have second := (call_one_eq fr p5 (.glob lenN p6) (.loc 1 nb p7) _ _ _ _ _ _ tag q (.list ys) _ _ (quick_found fr lenN p6 (.bi tag 0 q) rfl _ there) (says_same (rdFn q) _ _ rfl ((q.ref NFn).get_state _)) one
    (slot 1 p7 nb _ _ x1 nofun) (says_of attending _ _ q4) (says_of stackLow _ _ room)).trans ((len_list g ys _).trans (len_told h15 sy))
  have body := (body_next fr #[.expr (.meth p1 p2 (.loc 0 na p3) app #[.loc 2 nx p4]), .ret (.call p5 (.glob lenN p6) #[.loc 1 nb p7])] l susp 0 (by simp) _ _ _ (fun _ => nofun) (says_of attending _ _ q1) first_).trans
    (body_ret fr #[.expr (.meth p1 p2 (.loc 0 na p3) app #[.loc 2 nx p4]), .ret (.call p5 (.glob lenN p6) #[.loc 1 nb p7])] l susp 1 (by simp) (.call p5 (.glob lenN p6) #[.loc 1 nb p7]) rfl _ _ _ _ _ (says_of attending _ _ q3) second (says_of attending _ _ q5))
  rw [← code] at body
  have whole := run_ok fr d _ _ o.state _ _ _ _ (says_same depth.get _ _ deep (depth.get_state _)) (says_same recLimit.get _ _ rfl (recLimit.get_state _)) limit
    (value_ok fr _ _ _ _ _ (says_same tracing.get _ _ untraced (tracing.get_state _)) body (says_of attending _ _ q6)) (says_same (hasFrameObj fr) _ _ plain (hasFrameObj_state fr _))
  refine ⟨_, ?_, h19⟩
  rw [call_usual f args #[] fr w w o.state (says_same _ w true usual (usualCall_state ..)) (by rw [says, view_lift, e, efr]), whole]
  exact congrArg (End.ok _) (end_clean fr _ clean.1)
/-- info: 'LeanPython.VM.Kernel.append_and_count_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append_and_count_run

-- ------------------------------------------------------------
-- It asks nothing that was not asked. That its premises can be true together: `KernelClientRunModel.lean`.
-- ------------------------------------------------------------

theorem found_finds {X : Facts} {A : Life → World → Prop} (R : CallLaws X A) {L : Life} {fr : Frame} {n : Nm} {v : Value} {w : World} (bound : v ≠ .unbound) (h : A L w) (f : X.Finds fr.globals fr.builtins n v) :
    (found fr.globals fr.builtins n w).1 = v ∧ A L (found fr.globals fr.builtins n w).2 := by
  have k := R.glob_keeps L fr n w h
  rcases f with f | ⟨f, f'⟩
  · have e := R.glob L fr n v w f h
    rw [found_here (by rw [e]; exact bound)]; exact ⟨e, k⟩
  · rw [found_there (R.glob L fr n _ w f h)]; exact ⟨R.built L fr n v _ f' k, R.built_keeps L fr n _ k⟩
/-- **What is asked of the steps follows from what `append_and_count_shelved` supposes**, in every world that it speaks of: the frame, and each answer. So the theorem above applies wherever that one does (`shelved_by_run`), and gives the value and the lists; not the rest of what `A` tells (the depth, the frames of the callers, the dicts), so that it does not chain. -/
theorem run_asked {X : Facts} {A : Life → World → Prop} (R : CallLaws X A) (new_ : NewFrame X A) (memory : WorldMemory) {Outside : World → World → Prop} (follows : Follows X A) (spares : Spares X Outside A) (alone : Undisturbed X Outside A)
    {L : Life} {w : World} (told : Shelved A L w) (h0 : L.host = none) (h1 : L.begun = none) (h2 : L.now = none)
    {f xs ys : U} {fd : FuncData} {v : Value} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3) (size : fd.code.info.slotNames.size = 3) (room : L.depth < X.limit) (isx : L.isList xs) (isy : L.isList ys)
    (fits : X.quiet L.isList L.isDict v) (short : (L.lists xs).size < 0x20000) {lenN : Nm} {tag : String} {q : U} {r : NFn} {g : Array Value → Kw → M Value} (finds : X.Finds fd.globals fd.builtins lenN (.bi tag 0 q)) (rec : X.records q = some r) (one : r.one = some (lenOne g)) (p2 p5 : Nat) (l : Array Nat) :
    let args := #[.list xs, .list ys, v]; let fr := (made f args w).1
    (usualCall f args #[] tracing.ref Mon.watching.ref w).val = true ∧ fr.code = fd.code ∧ ¬ L.isList fr.locals.ref ∧ Along (steps fr xs ys v L.depth lenN tag q g p2 p5 l) (made f args w).2 := by
  intro args fr
  have B := R.shelved new_
  have V := shelves_told memory follows spares alone
  have all : ∀ u ∈ args, X.quiet L.isList L.isDict u := fun u m => by
    simp only [args, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact .list isx
    · exact .list isy
    · exact fits
  obtain ⟨no, fc, fg, fb, a0⟩ := B.opens L f fd args w fn usual all told
  refine ⟨R.usual L f fd args w fn usual told.2.1, fc, new_ L f fd args w fn usual all told.2.1, ?_⟩
  change Shelved A (L.frame fr (Vars.of args)) (made f args w).2 at a0
  change fr.code = fd.code at fc; change fr.globals = fd.globals at fg; change fr.builtins = fd.builtins at fb
  generalize (made f args w).2 = w0 at a0 ⊢
  have on : (L.frame fr (Vars.of args)).frames fr = some (Vars.of args) := opened_same ..
  have some_ : (L.frame fr (Vars.of args)).frames fr ≠ none := by rw [on]; nofun
  have runs : Running (L.frame fr (Vars.of args)) := ⟨fr, some_⟩
  have slot {k : Nat} (h : k < 3) : k < fr.code.info.slotNames.size := by rw [fc, size]; exact h
  simp only [steps, calm, List.cons_append, List.nil_append, Along]
  have a1 := B.deepen _ (L.depth + 1) _ a0
  generalize e : ({ L.frame fr (Vars.of args) with depth := L.depth + 1 } : Life) = N at a1
  have on' : N.frames fr = some (Vars.of args) := by subst e; exact on
  have some' : N.frames fr ≠ none := by rw [on']; nofun
  have runs' : Running N := ⟨fr, some'⟩
  have ix : N.isList xs := by subst e; exact isx
  have iy : N.isList ys := by subst e; exact isy
  have hN : N.host = none ∧ N.begun = none ∧ N.now = none := by subst e; exact ⟨h0, h1, h2⟩
  have fitN : X.quiet N.isList N.isDict v := by subst e; exact fits
  have shortN : (N.lists xs).size < 0x20000 := by subst e; exact short
  have a2 := B.enter N fr some' hN.1 hN.2.1 hN.2.2 _ a1
  have a3 := B.quiet_keeps N _ a2
  have a4 := B.pos N l[0]! _ a3
  have a5 := B.pos N p2 _ a4
  have a6 := B.quiet_keeps N _ a5
  refine ⟨B.deep (L.frame fr (Vars.of args)) w0 a0, by rw [B.limit (L.frame fr (Vars.of args)) w0 a0]; exact room, B.untraced N _ a2, B.quiet N _ a2, B.var N fr _ 0 _ on' (slot (by omega)) a4, B.quiet N _ a5, B.unopened N xs _ runs' ix a6, B.var N fr _ 2 _ on' (slot (by omega)) a6, fun t pushed => ?_⟩
  obtain ⟨t', pushed', b0⟩ := V.push N xs v _ ix fitN shortN a6
  obtain rfl : t = t' := by have := pushed.symm.trans pushed'; cases this; rfl
  have runK : Running (N.list xs ((N.lists xs).push v)) := runs'
  have onK : (N.list xs ((N.lists xs).push v)).frames fr = some (Vars.of args) := on'
  have ixK : (N.list xs ((N.lists xs).push v)).isList xs := ix
  have nowK : (N.list xs ((N.lists xs).push v)).now = none := hN.2.2
  generalize N.list xs ((N.lists xs).push v) = K at b0 runK onK ixK nowK
  have someK : K.frames fr ≠ none := by rw [onK]; nofun
  have b1 := B.let_go K xs runK ixK _ b0
  have b2 := B.calm_keeps K xs runK ixK _ b1
  have b3 := B.quiet_keeps K _ b2
  have b4 := B.pos K l[1]! _ b3
  obtain ⟨f1, f2⟩ := found_finds B (fr := fr) (n := lenN) (v := .bi tag 0 q) nofun b4 (by rw [fg, fb]; exact finds)
  have b5 := B.pos K p5 _ f2
  have b6 := B.quiet_keeps K _ b5
  have b7 := B.room_keeps K runK _ b6
  have b8 := B.quiet_keeps K _ b7
  have b9 := B.quiet_keeps K _ b8
  have c1 := B.deepen K L.depth _ b9
  have c2 := B.pos _ fr.callPos _ c1
  have c3 := B.leave _ fr (by exact someK) (by exact nowK) _ c2
  exact ⟨B.calm K xs _ runK ixK b1, B.quiet K _ b2, f1, (congrArg NFn.one (B.record K q r _ rec f2)).trans one, B.var K fr _ 1 _ onK (slot (by omega)) f2, B.quiet K _ b5, B.room K _ runK b6, B.quiet K _ b7, B.quiet K _ b8,
    B.plain _ fr _ (by exact someK) c1, (B.dropped _ fr _ (by exact someK) c3).1, trivial⟩
/-- info: 'LeanPython.VM.Kernel.run_asked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_asked
/-- From the premises of `append_and_count_shelved`, word for word, by the run theorem and `run_asked` alone: the value, and the lists. -/
theorem shelved_by_run {X : Facts} {A : Life → World → Prop} (R : CallLaws X A) (fresh : NewFrame X A) (M : WorldMemory) {Outside : World → World → Prop} (follows : Follows X A) (spares : Spares X Outside A) (alone : Undisturbed X Outside A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
    {f xs ys : U} {fd : FuncData} {v : Value} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3) (size : fd.code.info.slotNames.size = 3) (room : d < X.limit) (isx : s.isList xs) (isy : s.isList ys)
    (fits : X.quiet s.isList s.isDict v) (bound : v ≠ .unbound) (short : (s.lists xs).size < 0x20000) {app lenN : Nm} (name : app.h = appendH) (len : X.Len fd.globals fd.builtins lenN) {p1 p2 p3 p4 p5 p6 p7 : Nat} {na nb nx : String} {l : Array Nat} {q : Bool}
    (code : fd.code.body = .mk #[.expr (.meth p1 p2 (.loc 0 na p3) app #[.loc 2 nx p4]), .ret (.call p5 (.glob lenN p6) #[.loc 1 nb p7])] l q) :
    let now := s.lists.at xs ((s.lists xs).push v)
    Does (Any.Told (Shelved A) s F d) (callFunc f #[.list xs, .list ys, v] #[]) (.int (now ys).size) (ListsAre s.isList now) := by
  intro now w ⟨c, told, _⟩
  obtain ⟨tag, u, r, g, finds, rec, one⟩ := len
  obtain ⟨us, fc, no, along⟩ := run_asked R fresh M follows spares alone (L := s.life c F d) told rfl rfl rfl fn usual size room isx isy fits short finds rec one p2 p5 l
  exact append_and_count_run M (S := s.isList) (H := s.lists) told.2.2.2 isx isy short (fun r is => ⟨(told.1 r is).1, (told.1 r is).2.1, (told.1 r is).2.2.1⟩) bound name us (by rw [fc]; exact code) no along
/-- An `append` in a told list ends in one world, and that is the one that is asked of. -/
theorem append_one (M : WorldMemory) {S : U → Prop} {H : Heap} {w : World} (h : ListsAre S H w) {xs : U} (sx : S xs) (v : Value) (short : (H xs).size < 0x20000) (l : List Act) :
    Along (.append xs v :: l) w ↔ ∃ t, view (listPush xs v) w = .ok () t ∧ Along l t := by
  obtain ⟨t, run, _⟩ := push_wrote M xs v w (h xs sx).1 (by rw [(h xs sx).2]; exact short)
  constructor
  · intro a; exact ⟨t, run, a t run⟩
  · rintro ⟨u, r, a⟩ t' r'; have := r.symm.trans r'; cases this; exact a
/-- info: 'LeanPython.VM.Kernel.shelved_by_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shelved_by_run
/-- info: 'LeanPython.VM.Kernel.append_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append_one
end LeanPython.VM.Kernel
