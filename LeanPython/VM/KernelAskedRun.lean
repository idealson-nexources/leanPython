import LeanPython.VM.KernelAsked
set_option autoImplicit false
/-! The proof of `CallStatement` (`KernelAsked.lean`): one induction on the expression, one on the body, one on the module. No program is named in it. `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M
namespace Asked
local notation "R" => realPrims

section
variable {C : Ctx} {h : Lists} {w t : World} {P : U → Prop}
theorem Told.step (a : Told R C h w) (s : VM.Lists P w t) (no : ∀ i < C.n, ¬ P (C.ρ i)) : Told R C h t := fun i lt => let ⟨x, y⟩ := a i lt; let ⟨c, e⟩ := s _ x; ⟨c, (e (no i lt)).trans y⟩
theorem Told.still (a : Told R C h w) (s : VM.Still w t) : Told R C h t := a.step (P := fun _ => False) s.lists fun _ _ => id
theorem Told.grown (a : Told R C h w) (own : C.Own) {i : Nat} (lt : i < C.n) {v : Item} (e : Wrote (C.ρ i) (((h i).map (·.value C.ρ)).push (v.value C.ρ)) w t) : Told R C (h.push i v) t := fun j lj => by
  obtain ⟨free, holds⟩ := a j lj
  refine ⟨(e.2.1 _).trans free, ?_⟩
  unfold Lists.push
  by_cases same : j = i
  · subst same; simp only [↓reduceIte, Array.map_push]; exact e.1
  · simp only [same, ↓reduceIte]; exact (e.2.2 _ _ fun q => same (own.once j lj i lt q)).trans holds
theorem Told.pos (a : Told R C h w) (own : C.Own) (n : Nat) : Told R C h (Move.after R w (.pos n)) := a.step (setPosPrim_lists curPos.ref n w) fun i lt => (own.none_ i lt).2.2
theorem Told.quiet (a : Told R C h w) : Told R C h (Move.after R w .quiet) := a.still (attending_still w)
theorem Told.stack (a : Told R C h w) : Told R C h (Move.after R w .stack) := a.still (stackLow_still w)
theorem Told.down (a : Told R C h w) : Told R C h (Move.after R w .down) := a.still (hailed_still w)
theorem Told.none (a : Told R C h w) : Told R C h (Move.after R w .none) := a.step (letEnd_lists .none w) fun _ _ => id
theorem Told.args (a : Told R C h w) (f : Value) (n : Nat) : Told R C h (Move.after R w (.args f n)) := a.still (argArr_still f n w)
theorem Told.name (a : Told R C h w) (fr : Frame) (n : Nm) : Told R C h (Move.after R w (.name fr n)) := a.still (by show VM.Still w (Any.found R fr.globals fr.builtins n w).2; rw [found_real]; exact found_still ..)
theorem Told.size (a : Told R C h w) {i : Nat} (lt : i < C.n) : (rdList (C.ρ i) w).val = (h i).map (·.value C.ρ) ∧ (rdList (C.ρ i) w).state = w := by
  obtain ⟨x, y⟩ := read_told (C.ρ i) w (a i lt).1; exact ⟨x.trans (a i lt).2, y⟩
end

theorem along_quiet {k : Acts} {w : World} (a : Along R (quiet k) w) : says attending w = .ok false (Move.after R w .quiet) ∧ Along R k (Move.after R w .quiet) := ⟨says_of attending _ _ a.1, a.2⟩
/-- What stands before a call. -/
theorem along_ready {C : Ctx} {h : Lists} {p : Nat} {k : Acts} {w : World} (own : C.Own) (b : Told R C h w) (a : Along R (ready p k) w) :
    ∃ t u, says attending (after (setPos p) w) = .ok false t ∧ says stackLow t = .ok false u ∧ Told R C h u ∧ Along R k u := by
  obtain ⟨q, s, r⟩ := a
  exact ⟨_, _, says_of attending _ _ q, says_of stackLow _ _ s, ((b.pos own p).quiet).stack, r⟩

theorem value_bound (ρ : Nat → U) (x : Item) : x.value ρ ≠ .unbound := by cases x <;> simp [Item.value]
/-- What is proved of a function that may be called. -/
def Entry.Right (C : Ctx) (f : Entry) : Prop := ∀ (d : Nat) (vs : List Item) (h : Lists) (k : Item → Lists → Acts) (w : World), Told R C h w → Along R (f.asks d vs h k) w →
  ∃ x h' t, f.means vs h = some (x, h') ∧ view (callFunc f.ref (vs.map (·.value C.ρ)).toArray #[]) w = .ok (x.value C.ρ) t ∧ Told R C h' t ∧ Along R (k x h') t

section
variable {C : Ctx} (own : C.Own) {T : Nm → Option Entry} (right : ∀ n f, T n = some f → f.Right C) (fr : Frame) (d : Nat) (env : List Item)
include own right
theorem tm_runs (a : Tm) :
    (∀ h (k : Item → Lists → Acts) w, Told R C h w → Along R (a.asks C T fr d env h k) w →
      ∃ x h' t, a.run C.n (fun n => (T n).map Entry.means) env h = some (x, h') ∧ view (quick evalB fr a.code) w = .ok (x.value C.ρ) t ∧ Told R C h' t ∧ Along R (k x h') t) ∧
    (∀ h (k : List Item → Lists → Acts) w, Told R C h w → Along R (a.allAsks C T fr d env h k) w →
      ∃ vs h' t, a.runs C.n (fun n => (T n).map Entry.means) env h = some (vs, h') ∧ Runs fr a.codes w (vs.map (·.value C.ρ)) t ∧ Told R C h' t ∧ Along R (k vs h') t) := by
  induction a with
  | int m => exact ⟨fun h k w b a => ⟨_, h, w, rfl, view_pure .., b, a⟩, fun _ _ _ _ a => a.elim⟩
  | loc i n p =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    unfold Tm.asks at a
    cases e : env[i]? with
    | none => rw [e] at a; exact a.elim
    | some x =>
      rw [e] at a
      exact ⟨x, h, w, by simp only [Tm.run, e, Option.map_some], quick_loc fr i p n w w _ (says_same (slotGetPrim fr.locals.ref i) w _ a.1 (slotGet_state ..)) (value_bound C.ρ x), b, a.2⟩
  | add p x y ix iy =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := ix.1 _ _ _ b a
    obtain ⟨u, h2, t', r2, e2, b2, a2⟩ := iy.1 _ _ _ b1 a1
    cases v <;> cases u <;> first | exact a2.elim | skip
    rename_i i j
    refine ⟨.int (i + j), h2, t', by simp only [Tm.run, r1, r2, Option.bind_some], ?_, b2, a2⟩
    show view (evalB fr (.bin p .add x.code y.code)) w = _
    rw [evalB.eq_def]
    simp only [view_bind, e1, e2, End.next, Item.value, view_pure]
  | len p n q x ix =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    obtain ⟨there, ⟨g, one⟩, a⟩ := a
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := ix.1 _ _ _ (b.name fr n) a
    cases v with
    | int _ => exact a1.elim
    | list i =>
      by_cases lt : i < C.n
      · simp only [lt, ↓reduceIte] at a1
        obtain ⟨t1, t2, q1, s1, b2, a2⟩ := along_ready own b1 a1
        obtain ⟨val, same⟩ := b2.size lt
        refine ⟨_, h1, t2, by simp only [Tm.run, r1, Option.bind_some, lt, ↓reduceIte], ?_, b2, a2⟩
        have there' : (found fr.globals fr.builtins n w).1 = .bi C.tag 0 C.len := by rw [← found_real]; exact there
        have e1' : view (quick evalB fr x.code) (found fr.globals fr.builtins n w).2 = .ok (.list (C.ρ i)) t := by rw [← found_real]; exact e1
        have one' : (rdFn C.len (found fr.globals fr.builtins n w).2).val.one = some (lenOne g) := by rw [← found_real]; exact one
        have := (call_one_eq fr p (.glob n q) x.code w _ _ _ _ _ C.tag C.len (.list (C.ρ i)) _ _ (quick_found fr n q (.bi C.tag 0 C.len) rfl _ there') (says_same (rdFn C.len) _ _ rfl ((C.len.ref NFn).get_state _)) one' e1' q1 s1).trans (len_list g _ _)
        rw [val, same] at this
        rw [Array.size_map] at this
        exact this
      · simp only [lt, ↓reduceIte] at a1; exact a1.elim
  | item p x y ix iy =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := ix.1 _ _ _ b a
    obtain ⟨u, h2, t', r2, e2, b2, a2⟩ := iy.1 _ _ _ b1 a1
    cases v <;> cases u <;> first | exact a2.elim | skip
    rename_i i j
    by_cases lt : i < C.n
    case neg => simp only [lt, ↓reduceIte] at a2; exact a2.elim
    simp only [lt, ↓reduceIte] at a2
    cases at_ : spot j (h2 i).size with
    | none => rw [at_] at a2; exact a2.elim
    | some m =>
      rw [at_] at a2
      obtain ⟨val, same⟩ := b2.size lt
      have lm : m < (h2 i).size := by obtain ⟨z, rfl⟩ := spot_some at_; omega
      have run : (Tm.item p x y).run C.n (fun n => (T n).map Entry.means) env h = some ((h2 i)[m]!, h2) := by simp only [Tm.run, r1, r2, Option.bind_some, lt, ↓reduceIte, at_, Option.map_some]
      by_cases pos : 0 ≤ j
      · simp only [pos, ↓reduceIte] at a2
        refine ⟨_, h2, t', run, ?_, b2, a2⟩
        obtain ⟨z, e⟩ := spot_some at_
        obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le pos
        have mj : m = j := by simp only [show ¬((j : Int) < 0) by omega, ↓reduceIte] at e; omega
        subst mj
        have := item_eq fr p x.code y.code (C.ρ i) m ((h2 i)[m]!.value C.ρ) w t t' e1 e2 (by rw [val]; simp [lm])
        exact this.trans (congrArg (End.ok _) same)
      · simp only [pos, ↓reduceIte] at a2
        have b3 := b2.pos own p
        obtain ⟨val, same⟩ := b3.size lt
        refine ⟨_, h2, _, run, ?_, b3, a2⟩
        show view (evalB fr (.sub p x.code y.code)) w = _
        rw [evalB.eq_def]
        simp only [view_bind, e1, e2, End.next, Item.value, pos, ↓reduceIte, view_lift (setPos p)]
        rw [getitem.eq_def]
        simp only [needIdx, view_bind, view_pure, End.next, view_lift (rdList _)]
        rw [show (rdList (C.ρ i) (after (setPos p) t')).val = _ from val, show (rdList (C.ρ i) (after (setPos p) t')).state = _ from same]
        have at' : spot j ((h2 i).map (·.value C.ρ)).size = some m := by rw [Array.size_map]; exact at_
        simp only [normIdx_some _ at']
        rw [getElem!_pos ((h2 i).map (·.value C.ρ)) m (by rw [Array.size_map]; exact lm), getElem!_pos (h2 i) m lm, Array.getElem_map]; rfl
  | call p g q as ias =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    unfold Tm.asks at a
    cases e : T g with
    | none => rw [e] at a; exact a.elim
    | some f =>
      rw [e] at a
      obtain ⟨there, arr, a⟩ := a
      obtain ⟨vs, h1, t, r1, e1, b1, a1⟩ := ias.2 _ _ _ ((b.name fr g).args (.func f.ref) _) a
      obtain ⟨t1, t2, q1, s1, b2, a2⟩ := along_ready own b1 a1
      obtain ⟨x, h2, t3, r2, e2, b3, a3⟩ := right g f e d vs h1 k t2 b2 a2
      refine ⟨x, h2, t3, by simp only [Tm.run, e, Option.map_some, Option.bind_some, r1, r2], ?_, b3, a3⟩
      have there' : (found fr.globals fr.builtins g w).1 = .func f.ref := by rw [← found_real]; exact there
      refine (call_expr fr p (.glob g q) as.codes.toArray f.ref _ w _ _ _ _ _ (quick_found fr g q (.func f.ref) rfl _ there') ?_ e1 q1 s1).trans e2
      rw [← found_real]; exact says_of (argArr (.func f.ref) (as.codes.length + 4)) _ _ arr
  | nil => exact ⟨fun _ _ _ _ a => a.elim, fun h k w b a => ⟨[], h, w, rfl, .nil w, b, a⟩⟩
  | cons x r ix ir =>
    refine ⟨fun _ _ _ _ a => a.elim, fun h k w b a => ?_⟩
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := ix.1 _ _ _ b a
    obtain ⟨vs, h2, t', r2, e2, b2, a2⟩ := ir.2 _ _ _ b1 a1
    exact ⟨v :: vs, h2, t', by simp only [Tm.runs, r1, r2, Option.bind_some], .cons e1 e2, b2, a2⟩

variable (M : WorldMemory)
include M
/-- The statements, from the one of number `i`. -/
theorem body_runs (lines : Array Nat) (susp : Bool) (ss : Array S) : ∀ (b : Body) (i : Nat) (h : Lists) (k : Item → Lists → Acts) (w : World), ss.toList.drop i = b.codes → Told R C h w →
    Along R (b.asks C T fr d env lines i h k) w →
    ∃ x h' t, b.run C.n (fun n => (T n).map Entry.means) env h = some (x, h') ∧ view (bodyFrom fr (.mk ss lines susp) i) w = .ok (x.value C.ρ) t ∧ Told R C h' t ∧ Along R (k x h') t := by
  intro b
  induction b with
  | ret a =>
    intro i h k w at_ b run
    have lt : i < ss.size := by
      refine Nat.lt_of_not_le fun le => ?_
      rw [List.drop_eq_nil_of_le (by simpa using le)] at at_; cases at_
    rw [List.drop_eq_getElem_cons (by simpa using lt)] at at_
    have is : ss[i] = .ret a.code := (List.cons.inj at_).1
    obtain ⟨q1, run⟩ := along_quiet run
    obtain ⟨x, h1, t, r1, e1, b1, a1⟩ := (tm_runs own right fr d env a).1 _ _ _ (b.quiet.pos own _) run
    obtain ⟨q2, a2⟩ := along_quiet a1
    exact ⟨x, h1, _, r1, body_ret fr ss lines susp i lt a.code is _ _ _ _ _ q1 e1 q2, b1.quiet, a2⟩
  | push p q xs app a rest ih =>
    intro i h k w at_ b run
    have lt : i < ss.size := by
      refine Nat.lt_of_not_le fun le => ?_
      rw [List.drop_eq_nil_of_le (by simpa using le)] at at_; cases at_
    rw [List.drop_eq_getElem_cons (by simpa using lt)] at at_
    obtain ⟨is, more⟩ := List.cons.inj at_
    have is : ss[i] = .expr (.meth p q xs.code app #[a.code]) := is
    obtain ⟨q1, run⟩ := along_quiet run
    obtain ⟨x, h1, t, r1, e1, b1, a1⟩ := (tm_runs own right fr d env xs).1 _ _ _ (b.quiet.pos own _) run
    obtain ⟨q2, closed, a1⟩ := along_quiet (k := .look .closed _) a1
    obtain ⟨v, h2, t2, r2, e2, b2, a2⟩ := (tm_runs own right fr d env a).1 _ _ _ (b1.pos own q).quiet a1
    cases x with
    | int _ => exact a2.elim
    | list j =>
      by_cases ok : j < C.n ∧ (h2 j).size < 0x20000 ∧ app.h = appendH
      case neg => simp only [ok, ↓reduceIte] at a2; exact a2.elim
      simp only [ok, and_self, ↓reduceIte] at a2
      obtain ⟨lj, short, name⟩ := ok
      obtain ⟨u, pushed, wrote⟩ := push_wrote M (C.ρ j) (v.value C.ρ) t2 (b2 j lj).1 (by rw [show content (Array Value) (C.ρ j) t2 = _ from (b2 j lj).2, Array.size_map]; exact short)
      rw [show content (Array Value) (C.ρ j) t2 = _ from (b2 j lj).2] at wrote
      obtain ⟨gone, a3⟩ := a2 u pushed
      obtain ⟨y, h3, t3, r3, e3, b3, a4⟩ := ih (i + 1) _ k _ more ((b2.grown own lj wrote).none.down) a3
      refine ⟨y, h3, t3, by simp only [Body.run, r1, r2, Option.bind_some, lj, short, name, and_self, ↓reduceIte, r3], ?_, b3, a4⟩
      have first_ : view (execB fr ss[i]) (after (setPos lines[i]!) (after attending w)) = .ok .next (after hailed (after (letEnd .none) u)) := by
        rw [is]
        refine expr_eq fr _ _ u _ .none ?_ (says_of hailed _ _ gone)
        rw [eval.eq_1]
        exact (append_eq fr p q _ _ app _ _ _ _ _ (C.ρ j) (v.value C.ρ) name e1 q2 (says_same listOpen.get _ _ closed (listOpen.get_state _)) e2).trans (push_next _ _ _ _ pushed)
      exact (body_next fr ss lines susp i lt _ _ _ (fun e he => by rw [is] at he; cases he) q1 first_).trans e3

/-- **A call**, from the question whether it is a usual one to the end of its frame. -/
theorem fun_right (f : Fun) (r : U) : Entry.Right C ⟨r, f.asks C T r, fun vs h => f.body.run C.n (fun n => (T n).map Entry.means) vs h⟩ := by
  intro d vs h k w b run
  obtain ⟨usual, run⟩ := run
  simp only [Along, Look.true_, Move.after] at run
  generalize ea : (vs.map (·.value C.ρ)).toArray = args at usual run
  have b0 : (realPrims.opened r args w).1.locals.ref ∉ C.lists → Told R C h (realPrims.opened r args w).2 := fun new_ =>
    b.step (openFrame_lists r args curFrame.ref curPos.ref w) fun i lt e => new_ (List.mem_map.2 ⟨i, List.mem_range.2 lt, e⟩)
  obtain ⟨new_, run⟩ := run
  replace b0 := b0 new_
  have whole := call_usual r args #[] (realPrims.opened r args w).1 w w (realPrims.opened r args w).2 (says_same _ w true usual (usualCall_state ..)) (view_lift ..)
  generalize (realPrims.opened r args w).1 = fr at run b0 new_ whole
  generalize (realPrims.opened r args w).2 = w0 at run b0 whole
  obtain ⟨code, deep, limit, untraced, run⟩ := run
  have b1 : Told R C h (after (enterFrame curFrame.ref fr) (after (setPosPrim depth.ref (d + 1)) w0)) :=
    (b0.step (setPosPrim_lists depth.ref (d + 1) _) fun i lt => (own.none_ i lt).1).step (enterFrame_lists curFrame.ref fr _) fun i lt => (own.none_ i lt).2.1
  obtain ⟨x, h', t, r1, e1, b2, a2⟩ := body_runs own right fr (d + 1) vs M f.lines f.susp f.body.codes.toArray f.body 0 h
    (fun x h => quiet (.move (.depth d) (.look (.plain fr) (.move (.pos fr.callPos) (.move (.leave fr) (.look (.clean fr) (.move (.drop fr) (k x h)))))))) _ rfl b1 run
  obtain ⟨q1, plain, clean, a3⟩ := along_quiet a2
  have e1' := e1
  rw [show Block.mk f.body.codes.toArray f.lines f.susp = fr.code.body from Eq.symm code] at e1'
  have b3 := ((((b2.quiet).step (setPosPrim_lists depth.ref d _) fun i lt => (own.none_ i lt).1).pos own fr.callPos).step (leaveFrame_lists curFrame.ref fr _) fun i lt => (own.none_ i lt).2.1).step (dropFrame_lists fr _)
    fun i lt e => new_ (List.mem_map.2 ⟨i, List.mem_range.2 lt, e⟩)
  have ran := run_ok fr d _ _ w0 _ _ _ _ (says_same depth.get _ _ deep (depth.get_state _)) (says_same recLimit.get _ _ rfl (recLimit.get_state _)) limit
    (value_ok fr _ _ _ _ _ (says_same tracing.get _ _ untraced (tracing.get_state _)) e1' q1) (says_same (hasFrameObj fr) _ _ plain (hasFrameObj_state fr _))
  refine ⟨x, h', _, r1, ?_, b3, a3⟩
  rw [ran] at whole
  exact whole.trans (congrArg (End.ok _) (end_clean fr _ clean))
end

theorem table_right (M : WorldMemory) {C : Ctx} (own : C.Own) : ∀ (fs : List (Fun × U)) (n : Nm) (f : Entry), table C fs n = some f → f.Right C
  | [], _, _, h => by cases h
  | (g, r) :: l, n, f, h => by
    unfold table at h
    split at h
    · cases h; exact fun_right own (table_right M own l) M g r
    · exact table_right M own l n f h
/-- **`CallStatement`.** -/
theorem call_runs : CallStatement := fun M _ _ _ _ _ _ _ _ own is told run =>
  let ⟨x, h', t, a, b, c, _⟩ := table_right M own _ _ _ is _ _ _ _ _ told run
  ⟨x, h', t, a, b, c⟩
/-- info: 'LeanPython.VM.Kernel.Asked.call_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_runs
end Asked
end LeanPython.VM.Kernel
