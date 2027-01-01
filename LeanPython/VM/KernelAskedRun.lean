import LeanPython.VM.KernelAsked
set_option autoImplicit false
/-! The proof of `CallStatement` (`KernelAsked.lean`): one induction on the expression, one on the body, one on the module. No program is named in it. `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M
open LeanPython.AST (BinOp CmpOp UnaryOp)
namespace Asked
local notation "R" => real

section
variable {C : Ctx} {h : Lists} {w t : World} {P : U → Prop}
/-- What is known of the lists at each step: they are so many cells of their own, and they hold these items. -/
structure Kept (C : Ctx) (h : Lists) (w : World) : Prop where
  own : C.Own h
  some_ : ∃ c, dueC c w = false
  all : ∀ i < h.n, dueC (C.ρ i) w = false ∧ content (Array Value) (C.ρ i) w = (h i).map (·.value C.ρ)
theorem Kept.step (a : Kept C h w) (s : VM.Lists P w t) (no : ∀ i < h.n, ¬ P (C.ρ i)) : Kept C h t :=
  ⟨a.own, let ⟨c, e⟩ := a.some_; ⟨c, (s c e).1⟩, fun i lt => let ⟨x, y⟩ := a.all i lt; let ⟨c, e⟩ := s _ x; ⟨c, (e (no i lt)).trans y⟩⟩
theorem Kept.still (a : Kept C h w) (s : VM.Still w t) : Kept C h t := a.step (P := fun _ => False) s.lists fun _ _ => id
theorem Kept.grown (a : Kept C h w) {i : Nat} (lt : i < h.n) {v : Item} (e : Wrote (C.ρ i) (((h i).map (·.value C.ρ)).push (v.value C.ρ)) w t) : Kept C (h.push i v) t := by
  refine ⟨⟨a.own.once, a.own.none_⟩, let ⟨c, f⟩ := a.some_; ⟨c, (e.2.1 c).trans f⟩, fun j lj => ?_⟩
  obtain ⟨free, holds⟩ := a.all j lj
  refine ⟨(e.2.1 _).trans free, ?_⟩
  unfold Lists.push
  by_cases same : j = i
  · subst same; simp only [↓reduceIte, Array.map_push]; exact e.1
  · simp only [same, ↓reduceIte]; exact (e.2.2 _ _ fun q => same (a.own.once j lj i lt q)).trans holds
/-- **A new list**, in a cell that is none of the others. -/
theorem Kept.new (M : WorldMemory) (a : Kept C h w) (xs : List Item) (small : xs.length ≤ 0x20000) (is : (listNew (xs.map (·.value C.ρ)).toArray w).val = C.ρ h.n) (fresh : C.ρ h.n ∉ C.lists h)
    (no : C.ρ h.n ≠ depth.ref ∧ C.ρ h.n ≠ curFrame.ref ∧ C.ρ h.n ≠ curPos.ref) : Kept C (h.new xs) (after (listNew (xs.map (·.value C.ρ)).toArray) w) := by
  obtain ⟨c, free⟩ := a.some_
  obtain ⟨due, e⟩ := new_wrote M free (xs.map (·.value C.ρ)).toArray (by simpa using small)
  rw [is] at due e
  have apart : ∀ i < h.n, C.ρ i ≠ C.ρ h.n := fun i lt q => fresh (q ▸ List.mem_map.2 ⟨i, List.mem_range.2 lt, rfl⟩)
  have cases_ : ∀ i < (h.new xs).n, i < h.n ∨ i = h.n := fun i lt => Nat.lt_succ_iff_lt_or_eq.1 lt
  refine ⟨⟨fun i li j lj q => ?_, fun i li => ?_⟩, ⟨c, (e.2.1 c).trans free⟩, fun i li => ?_⟩
  · rcases cases_ i li with li | rfl <;> rcases cases_ j lj with lj | rfl
    · exact a.own.once i li j lj q
    · exact absurd q (apart i li)
    · exact absurd q.symm (apart j lj)
    · rfl
  · rcases cases_ i li with li | rfl
    · exact a.own.none_ i li
    · exact no
  · rcases cases_ i li with li | rfl
    · refine ⟨(e.2.1 _).trans (a.all i li).1, (e.2.2 _ _ (apart i li)).trans ((a.all i li).2.trans ?_)⟩
      simp only [Lists.new, Nat.ne_of_lt li, ↓reduceIte]
    · refine ⟨(e.2.1 _).trans due, (show content (Array Value) (C.ρ h.n) _ = _ from e.1).trans ?_⟩
      simp only [Lists.new, ↓reduceIte, List.map_toArray]
theorem tick_lists (w : World) : VM.Lists (fun _ => False) w (after (Gc.tick 0) w) := by
  unfold after Gc.tick; exact Subtype.property (p := fun o : ST.Out IO.RealWorld USize => VM.Lists (fun _ => False) w o.state) _
theorem Kept.pos (a : Kept C h w) (n : Nat) : Kept C h (Move.after R w (.pos n)) := a.step (setPosPrim_lists curPos.ref n w) fun i lt => (a.own.none_ i lt).2.2
theorem Kept.quiet (a : Kept C h w) : Kept C h (Move.after R w .quiet) := a.still (attending_still w)
theorem Kept.stack (a : Kept C h w) : Kept C h (Move.after R w .stack) := a.still (stackLow_still w)
theorem Kept.down (a : Kept C h w) : Kept C h (Move.after R w .down) := a.still (hailed_still w)
theorem Kept.none (a : Kept C h w) : Kept C h (Move.after R w .none) := a.step (letEnd_lists .none w) fun _ _ => id
theorem Kept.args (a : Kept C h w) (f : Value) (n : Nat) : Kept C h (Move.after R w (.args f n)) := a.still (argArr_still f n w)
theorem Kept.name (a : Kept C h w) (fr : Frame) (n : Nm) : Kept C h (Move.after R w (.name fr n)) := a.still (by show VM.Still w (Any.found realPrims fr.globals fr.builtins n w).2; rw [found_real]; exact found_still ..)
theorem Kept.size (a : Kept C h w) {i : Nat} (lt : i < h.n) : (rdList (C.ρ i) w).val = (h i).map (·.value C.ρ) ∧ (rdList (C.ρ i) w).state = w := by
  obtain ⟨x, y⟩ := read_told (C.ρ i) w (a.all i lt).1; exact ⟨x.trans (a.all i lt).2, y⟩
end

theorem along_quiet {k : Acts} {w : World} (a : Along R (quiet k) w) : says attending w = .ok false (Move.after R w .quiet) ∧ Along R k (Move.after R w .quiet) := ⟨says_of attending _ _ a.1, a.2⟩
/-- What stands before a call. -/
theorem along_ready {C : Ctx} {h : Lists} {p : Nat} {k : Acts} {w : World} (b : Kept C h w) (a : Along R (ready p k) w) :
    ∃ t u, says attending (after (setPos p) w) = .ok false t ∧ says stackLow t = .ok false u ∧ Kept C h u ∧ Along R k u := by
  obtain ⟨q, s, r⟩ := a
  exact ⟨_, _, says_of attending _ _ q, says_of stackLow _ _ s, ((b.pos p).quiet).stack, r⟩

/-- What the write of a variable does to the lists, as the types of the two primitives say. -/
theorem slotSet_lists (c : U) (i : Nat) (v : Value) (w : World) : VM.Lists (fun d => d = c ∨ (content (Array Value) c w)[i]? = some (.cell d)) w (after (slotSet c i v) w) := by
  unfold after slotSet; exact Subtype.property (p := fun o : ST.Out IO.RealWorld Unit => VM.Lists (fun d => d = c ∨ (content (Array Value) c w)[i]? = some (.cell d)) w o.state) _
theorem slotInt_lists (c : U) (i : Nat) (n : Int) (w : World) : VM.Lists (· = c) w (after (slotIntPrim c i n) w) := by
  unfold after slotIntPrim; exact Subtype.property (p := fun o : ST.Out IO.RealWorld Bool => VM.Lists (· = c) w o.state) _
/-- The value of an expression, where `eval` is called and not `quick`: a variable that has a value and a constant give the same. -/
theorem eval_quick {fr : Frame} {e : E} {w t : World} {v : Value} (run : view (quick evalB fr e) w = .ok v t) : view (eval fr e) w = .ok v t := by
  rw [eval.eq_1]
  cases e <;> first | exact run | skip
  · rw [evalB.eq_def]; exact run
  · rename_i i n p
    have read : view (rawLoc fr i) w = .ok (slotGetPrim fr.locals.ref i w).val w := says_same (slotGetPrim fr.locals.ref i) w _ rfl (slotGet_state ..)
    by_cases none_ : (slotGetPrim fr.locals.ref i w).val = .unbound
    · rw [none_] at read; rw [quick_unbound fr i p n w w read] at run; exact run
    · rw [quick_loc fr i p n w w _ read none_] at run
      rw [evalB.eq_def]
      simp only [getLoc, view_bind, read, End.next]
      generalize (slotGetPrim fr.locals.ref i w).val = x at none_ run ⊢
      cases x <;> first | exact absurd rfl none_ | exact (view_pure ..).trans run

/-- What `evalStar` does with one item. -/
private abbrev itemStep (fr : Frame) (e : E) (r : Array Value) : M (ForInStep (Array Value)) := do
  match e with
  | .star p x =>
    let v ← eval fr x
    setPos p
    if !(← iterable v) then typeError s!"Value after * must be an iterable, not {← typeName v}"
    pure (.yield (r ++ (← toArr v r.size)))
  | _ => pure (.yield (r.push (← eval fr e)))
theorem code_step (fr : Frame) (a : Tm) (r : Array Value) : itemStep fr a.code r = (do let v ← eval fr a.code; pure (.yield (r.push v)) : M _) := by cases a <;> rfl
/-- The items of `[a, b, …]`, from the first to the last. -/
theorem items_run {fr : Frame} (a : Tm) : ∀ {vs : List Value} {w t : World} (r : Array Value), Runs fr a.codes w vs t → view (forIn a.codes r (itemStep fr)) w = .ok (r ++ vs.toArray) t := by
  induction a with
  | cons x l _ ih =>
    intro vs w t r run
    cases run with
    | cons e more =>
      show view (forIn (x.code :: l.codes) r (itemStep fr)) w = _
      rw [List.forIn_cons, view_bind, code_step]
      simp only [view_bind, eval_quick e, End.next, view_pure]
      rw [ih _ more]; simp
  | _ => intro vs w t r run; cases run; simp [Tm.codes, view_pure]
theorem star_run {fr : Frame} {a : Tm} {vs : List Value} {w t : World} (run : Runs fr a.codes w vs t) : view (evalStar fr a.codes.toArray) w = .ok vs.toArray t := by
  have e : evalStar fr a.codes.toArray = (forIn a.codes #[] (itemStep fr) >>= fun r => pure r) := by rw [evalStar.eq_def]; simp only [List.forIn_toArray]; rfl
  rw [e, view_bind, items_run a _ run]; simp [End.next, view_pure]

theorem value_bound (ρ : Nat → U) (x : Item) : x.value ρ ≠ .unbound := by cases x <;> simp [Item.value]
/-- What is proved of a function that may be called. -/
def Entry.Right (C : Ctx) (f : Entry) : Prop := ∀ (d : Nat) (vs : List Item) (h : Lists) (k : Item → Lists → Acts) (w : World), Kept C h w → Along R (f.asks d vs h k) w →
  ∃ x h' t, f.means vs h = some (x, h') ∧ view (callFunc f.ref (vs.map (·.value C.ρ)).toArray #[]) w = .ok (x.value C.ρ) t ∧ Kept C h' t ∧ Along R (k x h') t

section
variable {C : Ctx} (mem : WorldMemory) {T : Nm → Option Entry} (right : ∀ n f, T n = some f → f.Right C) (fr : Frame) (d : Nat) (env : Env)
include mem right
theorem tm_runs (a : Tm) :
    (∀ h (k : Item → Lists → Acts) w, Kept C h w → Along R (a.asks C T fr d env h k) w →
      ∃ x h' t, a.run (fun n => (T n).map Entry.means) env h = some (x, h') ∧ view (quick evalB fr a.code) w = .ok (x.value C.ρ) t ∧ Kept C h' t ∧ Along R (k x h') t) ∧
    (∀ h (k : List Item → Lists → Acts) w, Kept C h w → Along R (a.allAsks C T fr d env h k) w →
      ∃ vs h' t, a.runs (fun n => (T n).map Entry.means) env h = some (vs, h') ∧ Runs fr a.codes w (vs.map (·.value C.ρ)) t ∧ Kept C h' t ∧ Along R (k vs h') t) := by
  induction a with
  | int m => exact ⟨fun h k w b a => ⟨_, h, w, rfl, view_pure .., b, a⟩, fun _ _ _ _ a => a.elim⟩
  | loc i n p =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    unfold Tm.asks at a
    cases e : env i with
    | none => rw [e] at a; exact a.elim
    | some x =>
      rw [e] at a
      exact ⟨x, h, w, by simp only [Tm.run, e, Option.map_some], quick_loc fr i p n w w _ (says_same (slotGetPrim fr.locals.ref i) w _ a.1 (slotGet_state ..)) (value_bound C.ρ x), b, a.2⟩
  | arith p op x y ix iy =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := ix.1 _ _ _ b a
    obtain ⟨u, h2, t', r2, e2, b2, a2⟩ := iy.1 _ _ _ b1 a1
    cases v <;> cases u <;> first | exact a2.elim | skip
    rename_i i j
    by_cases three : threeOps op = true
    case neg => simp only [three] at a2; exact a2.elim
    simp only [three, ↓reduceIte] at a2
    exact ⟨.int (intArith op i j), h2, t', by simp only [Tm.run, r1, r2, Option.bind_some, three, ↓reduceIte], value_arith fr p op _ _ i j w t t' three e1 e2, b2, a2⟩
  | div p op x y ix iy =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := ix.1 _ _ _ b a
    obtain ⟨u, h2, t', r2, e2, b2, a2⟩ := iy.1 _ _ _ b1 a1
    cases v <;> cases u <;> first | exact a2.elim | skip
    rename_i i j
    by_cases ok : divides op = true ∧ j ≠ 0
    case neg => simp only [ok] at a2; exact a2.elim
    simp only [ok, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at a2
    obtain ⟨q, a3⟩ := along_quiet a2
    refine ⟨.int (divArith op i j), h2, _, by simp only [Tm.run, r1, r2, Option.bind_some, ok, ne_eq, not_false_eq_true, and_self, ↓reduceIte], ?_, (b2.pos p).quiet, a3⟩
    refine (value_div ok.1 w t t' e1 e2).trans ?_
    rw [binop_div ok.1 i ok.2]
    replace q : view (liftM attending : M Bool) (after (setPos p) t') = _ := q
    simp only [view_bind, End.next, q, Bool.false_eq_true, ↓reduceIte, view_pure]
    rfl
  | neg p x ix =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := ix.1 _ _ _ b a
    cases v <;> first | exact a1.elim | skip
    rename_i i
    exact ⟨.int (-i), h1, _, by simp only [Tm.run, r1, Option.bind_some], value_neg fr p _ i w t (eval_quick e1), b1.pos p, a1⟩
  | cmp p op x y ix iy =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := ix.1 _ _ _ b a
    obtain ⟨u, h2, t', r2, e2, b2, a2⟩ := iy.1 _ _ _ b1 a1
    cases v <;> cases u <;> first | exact a2.elim | skip
    rename_i i j
    by_cases six : ordered op = true
    case neg => simp only [six] at a2; exact a2.elim
    simp only [six, ↓reduceIte] at a2
    have run : (Tm.cmp p op x y).run (fun n => (T n).map Entry.means) env h = some (.bool (intTest op i j), h2) := by simp only [Tm.run, r1, r2, Option.bind_some, six, ↓reduceIte]
    by_cases now : atOnce op = true
    · simp only [now, ↓reduceIte] at a2
      exact ⟨_, h2, t', run, value_cmp_quick fr p op _ _ i j w t t' (by cases op <;> simp [atOnce] at now ⊢) e1 e2, b2, a2⟩
    · simp only [now] at a2
      exact ⟨_, h2, _, run, value_cmp_general fr p op _ _ i j w t t' (by cases op <;> simp [atOnce, ordered] at now six ⊢) e1 e2, b2.pos p, a2⟩
  | len p n q x ix =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    obtain ⟨there, ⟨g, one⟩, a⟩ := a
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := ix.1 _ _ _ (b.name fr n) a
    cases v with
    | int _ | bool _ => exact a1.elim
    | list i =>
      by_cases lt : i < h1.n
      · simp only [lt, ↓reduceIte] at a1
        obtain ⟨t1, t2, q1, s1, b2, a2⟩ := along_ready b1 a1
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
    by_cases lt : i < h2.n
    case neg => simp only [lt, ↓reduceIte] at a2; exact a2.elim
    simp only [lt, ↓reduceIte] at a2
    cases at_ : spot j (h2 i).size with
    | none => rw [at_] at a2; exact a2.elim
    | some m =>
      rw [at_] at a2
      obtain ⟨val, same⟩ := b2.size lt
      have lm : m < (h2 i).size := by obtain ⟨z, rfl⟩ := spot_some at_; omega
      have run : (Tm.item p x y).run (fun n => (T n).map Entry.means) env h = some ((h2 i)[m]!, h2) := by simp only [Tm.run, r1, r2, Option.bind_some, lt, ↓reduceIte, at_, Option.map_some]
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
        have b3 := b2.pos p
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
      obtain ⟨t1, t2, q1, s1, b2, a2⟩ := along_ready b1 a1
      obtain ⟨x, h2, t3, r2, e2, b3, a3⟩ := right g f e d vs h1 k t2 b2 a2
      refine ⟨x, h2, t3, by simp only [Tm.run, e, Option.map_some, Option.bind_some, r1, r2], ?_, b3, a3⟩
      have there' : (found fr.globals fr.builtins g w).1 = .func f.ref := by rw [← found_real]; exact there
      refine (call_expr fr p (.glob g q) as.codes.toArray f.ref _ w _ _ _ _ _ (quick_found fr g q (.func f.ref) rfl _ there') ?_ e1 q1 s1).trans e2
      rw [← found_real]; exact says_of (argArr (.func f.ref) (as.codes.length + 4)) _ _ arr
  | list as ias =>
    refine ⟨fun h k w b a => ?_, fun _ _ _ _ a => a.elim⟩
    obtain ⟨vs, h1, t, r1, e1, b1, a1⟩ := ias.2 _ _ _ b a
    by_cases small : vs.length ≤ 0x20000
    case neg => simp only [small] at a1; exact a1.elim
    simp only [small, ↓reduceIte] at a1
    obtain ⟨⟨is, fresh, no⟩, a2⟩ := a1
    have b2 := b1.step (tick_lists t) fun _ _ => id
    refine ⟨.list h1.n, h1.new vs, _, by simp only [Tm.run, r1, Option.bind_some, small, ↓reduceIte], ?_, b2.new mem vs small is fresh no, a2⟩
    show view (evalB fr (.list as.codes.toArray)) w = _
    rw [evalB.eq_def]; simp only; rw [evalRare.eq_def]
    simp only [view_bind, star_run e1, End.next]
    replace is : (listNew (vs.map (·.value C.ρ)).toArray (after (Gc.tick 0) t)).val = C.ρ h1.n := is
    refine (view_lift ..).trans ?_
    show End.ok (Value.list (listNew (vs.map (·.value C.ρ)).toArray (after (Gc.tick 0) t)).val) _ = _
    rw [is]; rfl
  | nil => exact ⟨fun _ _ _ _ a => a.elim, fun h k w b a => ⟨[], h, w, rfl, .nil w, b, a⟩⟩
  | cons x r ix ir =>
    refine ⟨fun _ _ _ _ a => a.elim, fun h k w b a => ?_⟩
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := ix.1 _ _ _ b a
    obtain ⟨vs, h2, t', r2, e2, b2, a2⟩ := ir.2 _ _ _ b1 a1
    exact ⟨v :: vs, h2, t', by simp only [Tm.runs, r1, r2, Option.bind_some], .cons e1 e2, b2, a2⟩

/-- How a block ends: it returned, or not. -/
def flow (ρ : Nat → U) : Option Item → Flow | none => .next | some x => .ret (x.value ρ)
omit mem right in
/-- What the statements from number `i` on give: as a block within another, and as the body of a function (`top`). Of a body that ends without `return` nothing is said: such a call has no list of steps. -/
def Gives (C : Ctx) (fr : Frame) (b : Block) (i : Nat) (w : World) (x : Option Item) (t : World) : Bool → Prop
  | false => view (execFrom fr b i) w = .ok (flow C.ρ x) t
  | true => match x with | some v => view (bodyFrom fr b i) w = .ok (v.value C.ρ) t | none => True
section
variable {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} (lt : i < ss.size) {w wa u t : World} {x : Option Item} (other : ∀ e, ss[i] ≠ .ret e) (q : says attending w = .ok false wa)
omit mem right
include lt other q
theorem gives_next (run : view (execB fr ss[i]) (after (setPos lines[i]!) wa) = .ok .next u) : ∀ top, Gives C fr (.mk ss lines susp) (i + 1) u x t top → Gives C fr (.mk ss lines susp) i w x t top
  | false => fun g => (block_next fr ss lines susp i lt w wa u q run).trans g
  | true => fun g => by
    cases x with
    | none => trivial
    | some v => exact (body_next fr ss lines susp i lt w wa u other q run).trans g
theorem gives_left {v : Item} (run : view (execB fr ss[i]) (after (setPos lines[i]!) wa) = .ok (.ret (v.value C.ρ)) u) : ∀ top, Gives C fr (.mk ss lines susp) i w (some v) u top
  | false => block_ret fr ss lines susp i lt w wa u _ q run
  | true => body_left fr ss lines susp i lt w wa u _ other q run
end
omit mem right in
theorem first_code {ss : Array S} {i : Nat} {s : S} {l : List S} (at_ : ss.toList.drop i = s :: l) : ∃ lt : i < ss.size, ss[i] = s ∧ ss.toList.drop (i + 1) = l := by
  have lt : i < ss.size := by
    refine Nat.lt_of_not_le fun le => ?_
    rw [List.drop_eq_nil_of_le (by simpa using le)] at at_; cases at_
  rw [List.drop_eq_getElem_cons (by simpa using lt)] at at_
  exact ⟨lt, (List.cons.inj at_).1, (List.cons.inj at_).2⟩

section
omit mem right
theorem Kept.put {h : Lists} {w : World} (b : Kept C h w) (new_ : fr.locals.ref ∉ C.lists h) (i : Nat) (v : Value) (free : ∀ r ∈ C.lists h, (content (Array Value) fr.locals.ref w)[i]? ≠ some (.cell r)) :
    Kept C h (after (slotSet fr.locals.ref i v) w) := b.step (slotSet_lists _ i v w) fun j lt e => by
  have m : C.ρ j ∈ C.lists h := List.mem_map.2 ⟨j, List.mem_range.2 lt, rfl⟩
  rcases e with e | e
  · exact new_ (e ▸ m)
  · exact free _ m e
theorem put_goes {h : Lists} {w : World} {i : Nat} {v : Value} {k : Acts} (b : Kept C h w) (go : Along R (.look (.free fr i (C.lists h)) (.move (.put fr i v) k)) w) :
    Kept C h (after (slotSet fr.locals.ref i v) w) ∧ Along R k (after (slotSet fr.locals.ref i v) w) := ⟨b.put fr go.1.1 i v fun r m => go.1.2 r m, go.2⟩
include mem right
/-- **`v = a`**: the value, and the write by the one of three ways that the evaluator takes for it. -/
theorem put_runs (i : Nat) (a : Tm) (h : Lists) (k : Item → Lists → Acts) (w : World) (b : Kept C h w) (run : Along R (a.asks C T fr d env h fun x h => a.puts C fr i x h (k x h)) w) :
    ∃ x h' u, a.run (fun n => (T n).map Entry.means) env h = some (x, h') ∧ view (execB fr (.assign #[.loc i] a.code)) w = .ok .next u ∧ Kept C h' u ∧ Along R (k x h') u := by
  have all := tm_runs mem right fr d env
  -- after any other value: the flag, then the write
  have plain (no : ∀ p op x y, a.code ≠ .bin p op x y) (same : ∀ x h k, a.puts C fr i x h k = quiet (.look (.free fr i (C.lists h)) (.move (.put fr i (x.value C.ρ)) k))) :
      ∃ x h' u, a.run (fun n => (T n).map Entry.means) env h = some (x, h') ∧ view (execB fr (.assign #[.loc i] a.code)) w = .ok .next u ∧ Kept C h' u ∧ Along R (k x h') u := by
    obtain ⟨x, h1, t, r1, e1, b1, a1⟩ := (all a).1 _ _ _ b run
    rw [same] at a1
    obtain ⟨q, a1⟩ := along_quiet a1
    obtain ⟨b2, a2⟩ := put_goes fr b1.quiet a1
    refine ⟨x, h1, _, r1, (assign_eq fr i a.code _ w t _ no e1 q).trans ?_, b2, a2⟩
    simp only [setLoc, view_bind, view_lift (slotSet _ _ _), End.next, view_pure]
  cases a with
  | arith p op x y =>
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := (all x).1 _ _ _ b run
    obtain ⟨u, h2, t', r2, e2, b2, a2⟩ := (all y).1 _ _ _ b1 a1
    cases v <;> cases u <;> first | exact a2.elim | skip
    rename_i m n
    by_cases three : threeOps op = true
    case neg => simp only [three] at a2; exact a2.elim
    simp only [three, ↓reduceIte] at a2
    obtain ⟨⟨new_, free⟩, a3⟩ := a2
    have b3 : Kept C h2 (after (slotIntPrim fr.locals.ref i (intArith op m n)) t') := b2.step (slotInt_lists _ i _ t') fun j lt e => new_ (e ▸ List.mem_map.2 ⟨j, List.mem_range.2 lt, rfl⟩)
    have run3 : (Tm.arith p op x y).run (fun n => (T n).map Entry.means) env h = some (.int (intArith op m n), h2) := by simp only [Tm.run, r1, r2, Option.bind_some, three, ↓reduceIte]
    have did := fun u put => assign_arith fr i p op x.code y.code m n w t t' u three e1 e2 put
    replace a3 : Along R _ (if (slotIntPrim fr.locals.ref i (intArith op m n) t').val = true then _ else _) := a3
    cases said : (slotIntPrim fr.locals.ref i (intArith op m n) t').val
    · simp only [said] at a3
      exact ⟨_, h2, _, run3, did _ (setInt_new fr i _ t' _ (says_of _ _ _ said)), b3.put fr new_ i _ fun r m => free said r m, a3⟩
    · simp only [said, ↓reduceIte] at a3
      exact ⟨_, h2, _, run3, did _ (setInt_in_place fr i _ t' _ (says_of _ _ _ said)), b3, a3⟩
  | div p op x y =>
    obtain ⟨v, h1, t, r1, e1, b1, a1⟩ := (all x).1 _ _ _ b run
    obtain ⟨u, h2, t', r2, e2, b2, a2⟩ := (all y).1 _ _ _ b1 a1
    cases v <;> cases u <;> first | exact a2.elim | skip
    rename_i m n
    by_cases ok : divides op = true ∧ n ≠ 0
    case neg => simp only [ok] at a2; exact a2.elim
    simp only [ok, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at a2
    obtain ⟨q, a3⟩ := along_quiet a2
    obtain ⟨b4, a4⟩ := put_goes fr (b2.pos p).quiet a3
    refine ⟨.int (divArith op m n), h2, _, by simp only [Tm.run, r1, r2, Option.bind_some, ok, ne_eq, not_false_eq_true, and_self, ↓reduceIte], ?_, b4, a4⟩
    replace q : view (liftM attending : M Bool) (after (setPos p) t') = _ := q
    obtain ⟨two, some_⟩ := ok
    show view (execB fr (.assign #[.loc i] (.bin p op x.code y.code))) w = _
    rw [execB.eq_def]
    cases op <;> first | exact absurd two (by decide) | (
      simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero, view_bind, e1, e2, Item.value, End.next, view_lift (setPos p), binop_div two m some_,
        q, Bool.false_eq_true, ↓reduceIte, view_pure, setLoc, view_lift (slotSet _ _ _)])
  | _ => exact plain (fun _ _ _ _ e => by cases e) fun _ _ _ => rfl
end
/-- The statements of a block, from the one of number `i`. -/
theorem body_runs : ∀ (b : Body) (ss : Array S) (lines : Array Nat) (susp top : Bool) (i : Nat) (env : Env) (h : Lists) (k : Option Item → Env → Lists → Acts) (w : World), ss.toList.drop i = b.codes → Kept C h w →
    Along R (b.asks C T fr d lines i env h k) w →
    ∃ x e h' t, b.run (fun n => (T n).map Entry.means) env h = some (x, e, h') ∧ Gives C fr (.mk ss lines susp) i w x t top ∧ Kept C h' t ∧ Along R (k x e h') t := by
  intro b
  induction b with
  | done =>
    intro ss lines susp top i env h k w at_ b run
    refine ⟨none, env, h, w, rfl, ?_, b, run⟩
    cases top with
    | true => trivial
    | false => exact block_end fr ss lines susp i (by have := List.drop_eq_nil_iff.1 at_; simpa using this) w
  | ret a =>
    intro ss lines susp top i env h k w at_ b run
    obtain ⟨lt, is, _⟩ := first_code at_
    obtain ⟨q1, run⟩ := along_quiet run
    obtain ⟨x, h1, t, r1, e1, b1, a1⟩ := (tm_runs mem right fr d env a).1 _ _ _ (b.quiet.pos _) run
    obtain ⟨q2, a2⟩ := along_quiet a1
    refine ⟨some x, env, h1, _, by simp only [Body.run, r1, Option.map_some], ?_, b1.quiet, a2⟩
    cases top with
    | true => exact body_ret fr ss lines susp i lt a.code is _ _ _ _ _ q1 e1 q2
    | false => exact block_ret fr ss lines susp i lt w _ _ _ q1 (by rw [is]; exact ret_eq fr a.code _ _ _ _ e1 q2)
  | push p q xs app a rest ih =>
    intro ss lines susp top i env h k w at_ b run
    obtain ⟨lt, is, more⟩ := first_code at_
    obtain ⟨q1, run⟩ := along_quiet run
    obtain ⟨x, h1, t, r1, e1, b1, a1⟩ := (tm_runs mem right fr d env xs).1 _ _ _ (b.quiet.pos _) run
    obtain ⟨q2, closed, a1⟩ := along_quiet (k := .look .closed _) a1
    obtain ⟨v, h2, t2, r2, e2, b2, a2⟩ := (tm_runs mem right fr d env a).1 _ _ _ (b1.pos q).quiet a1
    cases x with
    | int _ | bool _ => exact a2.elim
    | list j =>
      by_cases ok : j < h2.n ∧ (h2 j).size < 0x20000 ∧ app.h = appendH
      case neg => simp only [ok, ↓reduceIte] at a2; exact a2.elim
      simp only [ok, and_self, ↓reduceIte] at a2
      obtain ⟨lj, short, name⟩ := ok
      obtain ⟨u, pushed, wrote⟩ := push_wrote mem (C.ρ j) (v.value C.ρ) t2 (b2.all j lj).1 (by rw [show content (Array Value) (C.ρ j) t2 = _ from (b2.all j lj).2, Array.size_map]; exact short)
      rw [show content (Array Value) (C.ρ j) t2 = _ from (b2.all j lj).2] at wrote
      obtain ⟨gone, a3⟩ := a2 u pushed
      obtain ⟨y, v3, h3, t3, r3, e3, b3, a4⟩ := ih ss lines susp top (i + 1) _ _ k _ more ((b2.grown lj wrote).none.down) a3
      refine ⟨y, v3, h3, t3, by simp only [Body.run, r1, r2, Option.bind_some, lj, short, name, and_self, ↓reduceIte, r3], ?_, b3, a4⟩
      have first_ : view (execB fr ss[i]) (after (setPos lines[i]!) (after attending w)) = .ok .next (after hailed (after (letEnd .none) u)) := by
        rw [is]
        refine expr_eq fr _ _ u _ .none ?_ (says_of hailed _ _ gone)
        rw [eval.eq_1]
        exact (append_eq fr p q _ _ app _ _ _ _ _ (C.ρ j) (v.value C.ρ) name e1 q2 (says_same listOpen.get _ _ closed (listOpen.get_state _)) e2).trans (push_next _ _ _ _ pushed)
      exact gives_next fr lt (fun e he => by rw [is] at he; cases he) q1 first_ top e3
  | put j a rest ih =>
    intro ss lines susp top i env h k w at_ b run
    obtain ⟨lt, is, more⟩ := first_code at_
    obtain ⟨q1, run⟩ := along_quiet run
    obtain ⟨x, h1, u, r1, run', b2, a2⟩ := put_runs mem right fr d env j a _ _ _ (b.quiet.pos _) run
    obtain ⟨y, v3, h3, t3, r3, e3, b3, a4⟩ := ih ss lines susp top (i + 1) _ _ k _ more b2 a2
    exact ⟨y, v3, h3, t3, by simp only [Body.run, r1, Option.bind_some, r3], gives_next fr lt (fun e he => by rw [is] at he; cases he) q1 (by rw [is]; exact run') top e3, b3, a4⟩
  | cond p op a b' yes ys yu no ns nu rest iy inn ir =>
    intro ss lines susp top i env h k w at_ b run
    obtain ⟨lt, is, more⟩ := first_code at_
    have other : ∀ e, ss[i] ≠ .ret e := fun e he => by rw [is] at he; cases he
    obtain ⟨q1, run⟩ := along_quiet run
    obtain ⟨q2, run⟩ := along_quiet run
    obtain ⟨v, h1, t1, r1, e1, b1, a1⟩ := (tm_runs mem right fr d env a).1 _ _ _ (b.quiet.pos _).quiet run
    obtain ⟨u, h2, t2, r2, e2, b2, a2⟩ := (tm_runs mem right fr d env b').1 _ _ _ b1 a1
    cases v <;> cases u <;> first | exact a2.elim | skip
    rename_i m n
    by_cases six : ordered op = true
    case neg => simp only [six] at a2; exact a2.elim
    simp only [six, ↓reduceIte] at a2
    have test := cond_int fr p op a.code b'.code m n _ _ _ six e1 e2
    have one := if_eq fr (.cmp p a.code #[(op, b'.code)]) (.mk yes.codes.toArray ys yu) (.mk no.codes.toArray ns nu) _ _ _ _ q2 test
    -- the block that is chosen, and then the rest
    have both : ∃ x v3 h3 t3, (if intTest op m n then yes.run (fun n => (T n).map Entry.means) env h2 else no.run (fun n => (T n).map Entry.means) env h2) = some (x, v3, h3) ∧
        view (execB fr ss[i]) (after (setPos lines[i]!) (after attending w)) = .ok (flow C.ρ x) t3 ∧ Kept C h3 t3 ∧
        Along R (match x with | some v => k (some v) v3 h3 | none => rest.asks C T fr d lines (i + 1) v3 h3 k) t3 := by
      rw [is]
      cases c : intTest op m n
      · simp only [c] at a2 one
        obtain ⟨x, v3, h3, t3, r3, e3, b3, a3⟩ := inn no.codes.toArray ns nu false 0 _ _ _ _ rfl b2 a2
        exact ⟨x, v3, h3, t3, r3, one.trans e3, b3, by cases x <;> exact a3⟩
      · simp only [c, ↓reduceIte] at a2 one
        obtain ⟨x, v3, h3, t3, r3, e3, b3, a3⟩ := iy yes.codes.toArray ys yu false 0 _ _ _ _ rfl b2 a2
        exact ⟨x, v3, h3, t3, r3, one.trans e3, b3, by cases x <;> exact a3⟩
    obtain ⟨x, v3, h3, t3, r3, e3, b3, a3⟩ := both
    cases x with
    | some v => exact ⟨some v, v3, h3, t3, by simp only [Body.run, r1, r2, Option.bind_some, six, ↓reduceIte, r3], gives_left fr lt other q1 e3 top, b3, a3⟩
    | none =>
      obtain ⟨y, v4, h4, t4, r4, e4, b4, a4⟩ := ir ss lines susp top (i + 1) v3 h3 k t3 more b3 a3
      exact ⟨y, v4, h4, t4, by simp only [Body.run, r1, r2, Option.bind_some, six, ↓reduceIte, r3, r4], gives_next fr lt other q1 e3 top e4, b4, a4⟩

/-- **A call**, from the question whether it is a usual one to the end of its frame. -/
theorem fun_right (f : Fun) (r : U) : Entry.Right C ⟨r, f.asks C T r, f.run fun n => (T n).map Entry.means⟩ := by
  intro d vs h k w b run
  obtain ⟨usual, run⟩ := run
  simp only [Along, Look.true_, Move.after] at run
  generalize ea : (vs.map (·.value C.ρ)).toArray = args at usual run
  have b0 : (real.opened r args w).1.locals.ref ∉ C.lists h → Kept C h (real.opened r args w).2 := fun new_ =>
    b.step (openFrame_lists r args curFrame.ref curPos.ref w) fun i lt e => new_ (List.mem_map.2 ⟨i, List.mem_range.2 lt, e⟩)
  obtain ⟨new_, run⟩ := run
  replace b0 := b0 new_
  have whole := call_usual r args #[] (real.opened r args w).1 w w (real.opened r args w).2 (says_same _ w true usual (usualCall_state ..)) (view_lift ..)
  generalize (real.opened r args w).1 = fr at run b0 new_ whole
  generalize (real.opened r args w).2 = w0 at run b0 whole
  obtain ⟨code, deep, limit, untraced, run⟩ := run
  have b1 : Kept C h (after (enterFrame curFrame.ref fr) (after (setPosPrim depth.ref (d + 1)) w0)) :=
    (b0.step (setPosPrim_lists depth.ref (d + 1) _) fun i lt => (b.own.none_ i lt).1).step (enterFrame_lists curFrame.ref fr _) fun i lt => (b.own.none_ i lt).2.1
  obtain ⟨y, _, h', t, r1, e1, b2, a2⟩ := body_runs mem right fr (d + 1) f.body f.body.codes.toArray f.lines f.susp true 0 _ h _ _ rfl b1 run
  cases y with
  | none => exact a2.elim
  | some x =>
  replace e1 : view (bodyFrom fr (.mk f.body.codes.toArray f.lines f.susp) 0) _ = .ok (x.value C.ρ) t := e1
  obtain ⟨q1, plain, clean, gone, a3⟩ := along_quiet a2
  have e1' := e1
  rw [show Block.mk f.body.codes.toArray f.lines f.susp = fr.code.body from Eq.symm code] at e1'
  have b3 := ((((b2.quiet).step (setPosPrim_lists depth.ref d _) fun i lt => (b2.own.none_ i lt).1).pos fr.callPos).step (leaveFrame_lists curFrame.ref fr _) fun i lt => (b2.own.none_ i lt).2.1).step (dropFrame_lists fr _)
    fun i lt e => gone (List.mem_map.2 ⟨i, List.mem_range.2 lt, e⟩)
  have ran := run_ok fr d _ _ w0 _ _ _ _ (says_same depth.get _ _ deep (depth.get_state _)) (says_same recLimit.get _ _ rfl (recLimit.get_state _)) limit
    (value_ok fr _ _ _ _ _ (says_same tracing.get _ _ untraced (tracing.get_state _)) e1' q1) (says_same (hasFrameObj fr) _ _ plain (hasFrameObj_state fr _))
  refine ⟨x, h', _, by simp only [Fun.run, r1, Option.bind_some, Option.map_some], ?_, b3, a3⟩
  rw [ran] at whole
  exact whole.trans (congrArg (End.ok _) (end_clean fr _ clean))
end

theorem table_right (M : WorldMemory) {C : Ctx} : ∀ (fs : List (Fun × U)) (n : Nm) (f : Entry), table C fs n = some f → f.Right C
  | [], _, _, h => by cases h
  | (g, r) :: l, n, f, h => by
    unfold table at h
    split at h
    · cases h; exact fun_right M (table_right M l) g r
    · exact table_right M l n f h
-- ------------------------------------------------------------
-- Positions and hashes do not matter
-- ------------------------------------------------------------

section
variable {T : Nm → Option Meaning} (T_ : ∀ a b : Nm, a.s = b.s → T a = T b) (env : Env)
include T_
theorem Tm.bare_run (a : Tm) : (∀ h, a.bare.run T env h = a.run T env h) ∧ ∀ h, a.bare.runs T env h = a.runs T env h := by
  induction a with
  | call p g q as ias => exact ⟨fun h => by simp only [Tm.bare, Tm.run, ias.2, T_ ⟨g.s, 0⟩ g rfl], fun _ => rfl⟩
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons a r ia ir => exact ⟨fun _ => rfl, fun h => by simp only [Tm.bare, Tm.runs, ia.1, ir.2]⟩
  | _ => constructor <;> intro h <;> simp only [Tm.bare, Tm.run, Tm.runs, *]
omit env in
theorem Body.bare_run : ∀ (b : Body) env h, b.bare.run T env h = b.run T env h := by
  intro b
  induction b with
  | _ => intro env h; simp only [Body.bare, Body.run, (Tm.bare_run T_ env _).1, *]
end
/-- **Two functions that differ only by positions and hashes mean the same.** -/
theorem Fun.bare_run {T : Nm → Option Meaning} (T_ : ∀ a b : Nm, a.s = b.s → T a = T b) (f : Fun) : f.bare.run T = f.run T := by
  funext vs h; simp only [Fun.run, Fun.bare, Body.bare_run T_]
theorem table_text {C : Ctx} (fs : List (Fun × U)) (a b : Nm) (same : a.s = b.s) : table C fs a = table C fs b := by
  induction fs with
  | nil => rfl
  | cons x l ih => simp only [table, same, ih]

/-- **`CallStatement`.** -/
theorem call_runs : CallStatement := fun M _ _ _ _ _ _ _ _ own is told run =>
  let ⟨x, h', t, a, b, c, _⟩ := table_right M _ _ _ is _ _ _ _ _ ⟨own, told.1, told.2⟩ run
  ⟨x, h', t, a, b, c.own, c.some_, c.all⟩
/-- info: 'LeanPython.VM.Kernel.Asked.call_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_runs
end Asked
end LeanPython.VM.Kernel
