import LeanPython.VM.KernelAskedRun
set_option autoImplicit false
/-! **The answers that `Entry.asks` lists can all be given at once**, for every module of these functions, every function of it and every call that has a meaning: in the small machine of `KernelClientModel.lean`, as long as the recursion limit leaves room (the machine does not count arguments, so calls that the interpreter refuses are among them). Of the interpreter it is not shown. `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M
namespace Asked
open Model

/-- Every `len` of the expression is the name `len`: what `read` gives. -/
def Tm.plain : Tm → Prop
  | .len _ n _ a => n.s = "len" ∧ a.plain
  | .neg _ a | .list a => a.plain
  | .arith _ _ a b | .div _ _ a b | .cmp _ _ a b | .item _ a b | .cons a b => a.plain ∧ b.plain
  | .call _ g _ a => g.s ≠ "len" ∧ a.plain
  | _ => True
def Body.plain : Body → Prop
  | .done => True
  | .ret a => a.plain
  | .push _ _ xs _ a rest => xs.plain ∧ a.plain ∧ rest.plain
  | .put _ a rest => a.plain ∧ rest.plain
  | .cond _ _ a b yes _ _ no _ _ rest => a.plain ∧ b.plain ∧ yes.plain ∧ no.plain ∧ rest.plain
theorem readAll_plain {f : E → Option Tm} (right : ∀ e t, f e = some t → t.plain) : ∀ {l : List E} {t : Tm}, readAll f l = some t → t.plain
  | [], _, h => by cases h; trivial
  | e :: l, t, h => by
    simp only [readAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, one, r, more, rfl⟩ := h
    exact ⟨right e a one, readAll_plain right more⟩
theorem read_plain : ∀ (k : Nat) (e : E) (t : Tm), read k e = some t → t.plain
  | 0, _, _, h => by cases h
  | k + 1, e, t, h => by
    have ih := read_plain k
    unfold read at h
    split at h
    · cases h; trivial
    · cases h; trivial
    · split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨a, one, b, two, rfl⟩ := h
        exact ⟨ih _ _ one, ih _ _ two⟩
      · split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨a, one, b, two, rfl⟩ := h
          exact ⟨ih _ _ one, ih _ _ two⟩
        · cases h
    · obtain ⟨a, one, rfl⟩ := Option.map_eq_some_iff.1 h; exact ih _ a one
    · split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨a, one, b, two, rfl⟩ := h
        exact ⟨ih _ _ one, ih _ _ two⟩
      · cases h
    · split at h
      · rename_i name
        split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨a, one, rfl⟩ := h
          exact ⟨name, ih _ _ one⟩
        · cases h
      · rename_i name
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨a, all, rfl⟩ := h
        exact ⟨name, readAll_plain ih all⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, one, b, two, rfl⟩ := h
      exact ⟨ih _ _ one, ih _ _ two⟩
    · obtain ⟨a, all, rfl⟩ := Option.map_eq_some_iff.1 h; exact readAll_plain (t := a) ih all
    · cases h
/-- What the reader gives is such a body. -/
theorem readBody_plain : ∀ (k : Nat) (l : List S) (b : Body), readBody k l = some b → b.plain
  | 0, _, _, h => by cases h
  | k + 1, l, b, h => by
    have ih := readBody_plain k
    unfold readBody at h
    split at h
    · cases h; trivial
    · obtain ⟨t, one, rfl⟩ := Option.map_eq_some_iff.1 h; exact read_plain k _ _ one
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, one, y, two, r, more, rfl⟩ := h
      exact ⟨read_plain k _ _ one, read_plain k _ _ two, ih _ _ more⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, one, r, more, rfl⟩ := h
      exact ⟨read_plain k _ _ one, ih _ _ more⟩
    · split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, one, y, two, c, three, d, four, r, more, rfl⟩ := h
        exact ⟨read_plain k _ _ one, read_plain k _ _ two, ih _ _ three, ih _ _ four, ih _ _ more⟩
      · cases h
    · cases h
/-- And it does not depend on positions and hashes. -/
theorem Tm.bare_plain (a : Tm) : a.bare.plain ↔ a.plain := by induction a <;> simp only [Tm.bare, Tm.plain, *]
theorem Body.bare_plain (b : Body) : b.bare.plain ↔ b.plain := by induction b <;> simp only [Body.bare, Body.plain, Tm.bare_plain, *]
/-- **A module**: its functions have names and cells of their own, and none is called `len`. -/
structure Whole (fs : List (Fun × U)) : Prop where
  named : ∀ a ∈ fs, ∀ b ∈ fs, a.1.name = b.1.name → a = b
  cells : ∀ a ∈ fs, ∀ b ∈ fs, a.2 = b.2 → a = b
  len : ∀ a ∈ fs, a.1.name ≠ "len" ∧ a.1.body.plain

section
open Classical
/-- The facts of this module: its functions, its names and `len`, in every dict. -/
noncomputable def moduleFacts (C : Ctx) (fs : List (Fun × U)) (limit : Nat) : Facts :=
  let fd : FuncData := Classical.ofNonempty
  { funcs := fun r => if e : ∃ a ∈ fs, a.2 = r then some { fd with code := .mk fd.code.info (.pure e.choose.1.code) .none } else none
    names := fun _ n => if n.s = "len" then some (.bi C.tag 0 C.len) else if e : ∃ a ∈ fs, a.1.name = n.s then some (.func e.choose.2) else none
    records := fun _ => some { (default : NFn) with one := some (lenOne fun _ _ => pure .none) }
    classes := fun _ => none, props := fun _ => none, limit, mild := fun _ => False, tame := fun _ => False }
variable {C : Ctx} {fs : List (Fun × U)} {limit : Nat} (whole : Whole fs)
include whole
theorem moduleFacts_funcs {f : Fun} {r : U} (is : (f, r) ∈ fs) : ∃ fd, (moduleFacts C fs limit).funcs r = some fd ∧ fd.code.body = f.code := by
  have e : ∃ a ∈ fs, a.2 = r := ⟨_, is, rfl⟩
  have same : e.choose = (f, r) := whole.cells _ e.choose_spec.1 _ is e.choose_spec.2
  refine ⟨_, by simp only [moduleFacts, e, ↓reduceDIte]; rfl, ?_⟩
  show e.choose.1.code = _; rw [same]
theorem moduleFacts_names {f : Fun} {r g : U} {n : Nm} (is : (f, r) ∈ fs) (name : n.s = f.name) : (moduleFacts C fs limit).names g n = some (.func r) := by
  have e : ∃ a ∈ fs, a.1.name = n.s := ⟨_, is, name.symm⟩
  have same : e.choose = (f, r) := whole.named _ e.choose_spec.1 _ is (e.choose_spec.2.trans name)
  have no : n.s ≠ "len" := name ▸ (whole.len _ is).1
  simp only [moduleFacts, no, ↓reduceIte, e, ↓reduceDIte, same]
end

section
variable {C : Ctx} {φ : Nat → U} {fs : List (Fun × U)} {limit : Nat}
open Classical in
/-- The machine. -/
noncomputable abbrev tiny (C : Ctx) (φ : Nat → U) (fs : List (Fun × U)) (limit : Nat) : Machine Small where
  toCallPrims := small .none φ (moduleFacts C fs limit)
  put c i v w := { w with vars := fun u => if u = c then (w.vars u).set i v else w.vars u }
  tryInt _ _ _ w := (false, w)
  shared _ _ _ _ := False
  tick w := w
  made a w := (C.ρ w.next, { w with lists := w.lists.at (C.ρ w.next) a, next := w.next + 1 })
/-- The cells that the machine has: those of the lists and those of the frames, without end, all different, and none of the three where the interpreter writes at each call. -/
structure Cells (C : Ctx) (φ : Nat → U) : Prop where
  once : ∀ i j, C.ρ i = C.ρ j → i = j
  frames : ∀ i j, φ i = φ j → i = j
  other : ∀ i j, φ i ≠ C.ρ j
  none_ : ∀ i, C.ρ i ≠ depth.ref ∧ C.ρ i ≠ curFrame.ref ∧ C.ρ i ≠ curPos.ref
/-- A world where a call may begin: the lists as told, nothing owed, no signal on its way. -/
structure Ready (C : Ctx) (h : Lists) (w : Small) : Prop where
  next : w.next = h.n
  flag : w.flag = false
  coming : w.coming = false
  owed : ∀ r, w.owed r = false
  lists : ∀ i < h.n, w.lists (C.ρ i) = (h i).map (·.value C.ρ)
/-- What the steps of a call leave as it was: the depth, and the variables of the frames that were there. -/
def Later (φ : Nat → U) (w v : Small) : Prop := v.depth = w.depth ∧ w.made ≤ v.made ∧ ∀ j < w.made, v.vars (φ j) = w.vars (φ j)
theorem Later.refl (w : Small) : Later φ w w := ⟨rfl, Nat.le_refl _, fun _ _ => rfl⟩
theorem Later.trans {u v w : Small} (a : Later φ u v) (b : Later φ v w) : Later φ u w := ⟨b.1.trans a.1, Nat.le_trans a.2.1 b.2.1, fun j l => (b.2.2 j (Nat.lt_of_lt_of_le l a.2.1)).trans (a.2.2 j l)⟩
/-- And the steps of a function, which may write the variables of its own frame, in the cell of number `o`. -/
def Inside (φ : Nat → U) (o : Nat) (w v : Small) : Prop := v.depth = w.depth ∧ w.made ≤ v.made ∧ ∀ j < w.made, j ≠ o → v.vars (φ j) = w.vars (φ j)
theorem Later.inside {o : Nat} {w v : Small} (a : Later φ w v) : Inside φ o w v := ⟨a.1, a.2.1, fun j l _ => a.2.2 j l⟩
theorem Inside.trans {o : Nat} {u v w : Small} (a : Inside φ o u v) (b : Inside φ o v w) : Inside φ o u w :=
  ⟨b.1.trans a.1, Nat.le_trans a.2.1 b.2.1, fun j l ne => (b.2.2 j (Nat.lt_of_lt_of_le l a.2.1) ne).trans (a.2.2 j l ne)⟩
/-- The frame `fr` is there, its variables are in the cell of number `j`, and these are they. -/
def There (C : Ctx) (φ : Nat → U) (fr : Frame) (j : Nat) (env : Env) (w : Small) : Prop := j < w.made ∧ fr.locals.ref = φ j ∧ w.vars (φ j) = fun i => ((env i).map (·.value C.ρ)).getD .unbound
theorem There.later {fr : Frame} {o : Nat} {env : Env} {w v : Small} (a : There C φ fr o env w) (l : Later φ w v) : There C φ fr o env v := ⟨Nat.lt_of_lt_of_le a.1 l.2.1, a.2.1, (l.2.2 o a.1).trans a.2.2⟩
/-- What is shown of a function that may be called, where `room` calls may still stand in one another. -/
def Entry.Given (C : Ctx) (φ : Nat → U) (fs : List (Fun × U)) (limit room : Nat) (f : Entry) : Prop := ∀ (d : Nat) (vs : List Item) (h : Lists) (k : Item → Lists → Acts) (w : Small) (x : Item) (h' : Lists), Ready C h w → w.depth = d → d + room ≤ limit →
  f.means vs h = some (x, h') → (∀ v, Ready C h' v → Later φ w v → Along (tiny C φ fs limit) (k x h') v) → Along (tiny C φ fs limit) (f.asks d vs h k) w

theorem tiny_quiet {k : Acts} {h : Lists} {w : Small} (a : Ready C h w) (run : Along (tiny C φ fs limit) k w) : Along (tiny C φ fs limit) (quiet k) w := ⟨a.flag, run⟩
theorem tiny_ready {k : Acts} {h : Lists} {w : Small} {p : Nat} (a : Ready C h w) (run : Along (tiny C φ fs limit) k w) : Along (tiny C φ fs limit) (ready p k) w := ⟨a.flag, rfl, run⟩
theorem tiny_found {g b : U} {n : Nm} {v : Value} (w : Small) (is : (moduleFacts C fs limit).names g n = some v) (no : v ≠ .unbound) : Any.found (tiny C φ fs limit).toCallPrims g b n w = (v, w) := by
  have e : (tiny C φ fs limit).look g n w = (v, w) := by simp only [small, is, Option.getD_some]
  unfold Any.found; rw [e]; cases v <;> first | rfl | exact absurd rfl no

section
variable {T : Nm → Option Entry} {room d : Nat} (fr : Frame) {o : Nat} (env : Env)
  (right : ∀ n f, n.s ≠ "len" → T n = some f → f.Given C φ fs limit room ∧ ∀ g, (moduleFacts C fs limit).names g n = some (.func f.ref)) (deep : d + room ≤ limit)
variable (cells : Cells C φ)
include right deep cells
theorem tm_given (a : Tm) : a.plain →
    (∀ h k w x h', Ready C h w → w.depth = d → There C φ fr o env w → a.run (fun n => (T n).map Entry.means) env h = some (x, h') → (∀ v, Ready C h' v → Later φ w v → Along (tiny C φ fs limit) (k x h') v) →
      Along (tiny C φ fs limit) (a.asks C T fr d env h k) w) ∧
    (∀ h k w vs h', Ready C h w → w.depth = d → There C φ fr o env w → a.runs (fun n => (T n).map Entry.means) env h = some (vs, h') → (∀ v, Ready C h' v → Later φ w v → Along (tiny C φ fs limit) (k vs h') v) →
      Along (tiny C φ fs limit) (a.allAsks C T fr d env h k) w) := by
  induction a with
  | int m => exact fun _ => ⟨fun h k w x h' a _ _ run go => by cases run; exact go w a (.refl w), fun _ _ _ _ _ _ _ _ run _ => by cases run⟩
  | loc i n p =>
    refine fun _ => ⟨fun h k w x h' a _ t run go => ?_, fun _ _ _ _ _ _ _ _ run _ => by cases run⟩
    obtain ⟨y, e, same⟩ := Option.map_eq_some_iff.1 run
    cases same
    unfold Tm.asks; simp only [e]
    obtain ⟨lt, is, vars⟩ := t
    refine ⟨?_, go w a (.refl w)⟩
    show w.vars fr.locals.ref i = _
    rw [is, vars]; simp [e]
  | arith p op x y ix iy =>
    intro pl
    refine ⟨fun h k w z h' a dw t run go => ?_, fun _ _ _ _ _ _ _ _ run _ => by cases run⟩
    simp only [Tm.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, r1, ⟨u, h2⟩, r2, e⟩ := run
    refine (ix pl.1).1 h _ w v h1 a dw t r1 fun w1 a1 l1 => (iy pl.2).1 h1 _ w1 u h2 a1 (l1.1.trans dw) (t.later l1) r2 fun w2 a2 l2 => ?_
    cases v <;> cases u <;> first | (cases e; done) | skip
    by_cases ok : threeOps op = true
    case neg => simp only [ok] at e; cases e
    simp only [ok, ↓reduceIte] at e ⊢
    cases e
    exact go w2 a2 (l1.trans l2)
  | div p op x y ix iy =>
    intro pl
    refine ⟨fun h k w z h' a dw t run go => ?_, fun _ _ _ _ _ _ _ _ run _ => by cases run⟩
    simp only [Tm.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, r1, ⟨u, h2⟩, r2, e⟩ := run
    refine (ix pl.1).1 h _ w v h1 a dw t r1 fun w1 a1 l1 => (iy pl.2).1 h1 _ w1 u h2 a1 (l1.1.trans dw) (t.later l1) r2 fun w2 a2 l2 => ?_
    cases v <;> cases u <;> first | (cases e; done) | skip
    rename_i m n
    by_cases ok : divides op = true ∧ n ≠ 0
    case neg => simp only [ok] at e; cases e
    simp only [ok, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at e ⊢
    cases e
    exact tiny_quiet (w := w2) a2 (go w2 a2 (l1.trans l2))
  | neg p x ix =>
    intro pl
    refine ⟨fun h k w z h' a dw t run go => ?_, fun _ _ _ _ _ _ _ _ run _ => by cases run⟩
    simp only [Tm.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, r1, e⟩ := run
    refine (ix pl).1 h _ w v h1 a dw t r1 fun w1 a1 l1 => ?_
    cases v <;> first | (cases e; done) | skip
    cases e
    exact go w1 a1 l1
  | cmp p op x y ix iy =>
    intro pl
    refine ⟨fun h k w z h' a dw t run go => ?_, fun _ _ _ _ _ _ _ _ run _ => by cases run⟩
    simp only [Tm.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, r1, ⟨u, h2⟩, r2, e⟩ := run
    refine (ix pl.1).1 h _ w v h1 a dw t r1 fun w1 a1 l1 => (iy pl.2).1 h1 _ w1 u h2 a1 (l1.1.trans dw) (t.later l1) r2 fun w2 a2 l2 => ?_
    cases v <;> cases u <;> first | (cases e; done) | skip
    by_cases ok : ordered op = true
    case neg => simp only [ok] at e; cases e
    simp only [ok, ↓reduceIte] at e ⊢
    cases e
    split
    · exact go w2 a2 (l1.trans l2)
    · exact go w2 a2 (l1.trans l2)
  | len p n q x ix =>
    intro pl
    refine ⟨fun h k w z h' a dw t run go => ?_, fun _ _ _ _ _ _ _ _ run _ => by cases run⟩
    simp only [Tm.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, r1, e⟩ := run
    have nm := tiny_found (φ := φ) (b := fr.builtins) w (show (moduleFacts C fs limit).names fr.globals n = some (.bi C.tag 0 C.len) by simp only [moduleFacts, pl.1, ↓reduceIte]) nofun
    unfold Tm.asks
    refine ⟨congrArg Prod.fst nm, ?_⟩
    show Along _ _ (Any.found (tiny C φ fs limit).toCallPrims fr.globals fr.builtins n w).2
    rw [nm]
    refine ⟨⟨_, rfl⟩, (ix pl.2).1 h _ w v h1 a dw t r1 fun w1 a1 l1 => ?_⟩
    cases v with
    | int _ | bool _ => cases e
    | list i =>
      by_cases lt : i < h1.n
      · simp only [lt, ↓reduceIte] at e ⊢
        cases e; exact tiny_ready a1 (go w1 a1 l1)
      · simp only [lt, ↓reduceIte] at e; cases e
  | item p x y ix iy =>
    intro pl
    refine ⟨fun h k w z h' a dw t run go => ?_, fun _ _ _ _ _ _ _ _ run _ => by cases run⟩
    simp only [Tm.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, r1, ⟨u, h2⟩, r2, e⟩ := run
    refine (ix pl.1).1 h _ w v h1 a dw t r1 fun w1 a1 l1 => (iy pl.2).1 h1 _ w1 u h2 a1 (l1.1.trans dw) (t.later l1) r2 fun w2 a2 l2 => ?_
    cases v <;> cases u <;> first | (cases e; done) | skip
    rename_i i j
    by_cases lt : i < h2.n
    case neg => simp only [lt, ↓reduceIte] at e; cases e
    simp only [lt, ↓reduceIte] at e ⊢
    obtain ⟨m, at_, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    simp only [at_]
    split
    · exact go w2 a2 (l1.trans l2)
    · exact go w2 a2 (l1.trans l2)
  | call p g q as ias =>
    intro pl
    refine ⟨fun h k w z h' a dw t run go => ?_, fun _ _ _ _ _ _ _ _ run _ => by cases run⟩
    simp only [Tm.run, Option.bind_eq_some_iff] at run
    obtain ⟨m, e, ⟨vs, h1⟩, r1, r2⟩ := run
    obtain ⟨f, is, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨ok, name⟩ := right g f pl.1 is
    have nm := tiny_found (φ := φ) (b := fr.builtins) w (name fr.globals) nofun
    unfold Tm.asks; simp only [is]
    refine ⟨congrArg Prod.fst nm, ?_⟩
    show Along _ _ (Any.found (tiny C φ fs limit).toCallPrims fr.globals fr.builtins g w).2
    rw [nm]
    refine ⟨rfl, (ias pl.2).2 h _ w vs h1 a dw t r1 fun w1 a1 l1 => tiny_ready a1 (ok d vs h1 k w1 z h' a1 (l1.1.trans dw) deep r2 fun v av lv => go v av (l1.trans lv))⟩
  | list as ias =>
    intro pl
    refine ⟨fun h k w z h' a dw t run go => ?_, fun _ _ _ _ _ _ _ _ run _ => by cases run⟩
    simp only [Tm.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨vs, h1⟩, r1, e⟩ := run
    refine (ias pl).2 h _ w vs h1 a dw t r1 fun w1 a1 l1 => ?_
    by_cases small : vs.length ≤ 0x20000
    case neg => simp only [small] at e; cases e
    simp only [small, ↓reduceIte] at e ⊢
    cases e
    refine ⟨⟨congrArg C.ρ a1.next, fun m => ?_, cells.none_ _⟩, go _ ⟨congrArg (· + 1) a1.next, a1.flag, a1.coming, a1.owed, fun i lt => ?_⟩ (l1.trans ⟨rfl, Nat.le_refl _, fun _ _ => rfl⟩)⟩
    · obtain ⟨j, lt, e⟩ := List.mem_map.1 m
      exact absurd (cells.once _ _ e) (Nat.ne_of_lt (List.mem_range.1 lt))
    · show (w1.lists.at (C.ρ w1.next) _) (C.ρ i) = _
      rw [a1.next]
      by_cases same : i = h1.n
      · subst same; rw [Heap.at_same]; simp [Lists.new]
      · rw [Heap.at_other _ _ fun q => same (cells.once _ _ q), a1.lists i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 lt) same)]; simp [Lists.new, same]
  | nil => exact fun _ => ⟨fun _ _ _ _ _ _ _ _ run _ => (by cases run), fun h k w x h' a _ _ run go => by cases run; exact go w a (.refl w)⟩
  | cons x r ix ir =>
    intro pl
    refine ⟨fun _ _ _ _ _ _ _ _ run _ => (by cases run), fun h k w z h' a dw t run go => ?_⟩
    simp only [Tm.runs, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, r1, ⟨vs, h2⟩, r2, e⟩ := run
    cases e
    exact (ix pl.1).1 h _ w v h1 a dw t r1 fun w1 a1 l1 => (ir pl.2).2 h1 _ w1 vs h2 a1 (l1.1.trans dw) (t.later l1) r2 fun w2 a2 l2 => go w2 a2 (l1.trans l2)
omit right deep in
/-- A variable is written: whatever way the evaluator takes, this machine writes it. -/
theorem put_given {a : Tm} {x : Item} {h h0 : Lists} {i : Nat} {k : Acts} {w : Small} (run : a.run (fun n => (T n).map Entry.means) env h0 = some (x, h)) (aw : Ready C h w) (t : There C φ fr o env w)
    (go : ∀ v, Ready C h v → Inside φ o w v → There C φ fr o (env.put i x) v → Along (tiny C φ fs limit) k v) : Along (tiny C φ fs limit) (a.puts C fr i x h k) w := by
  have done_ := go ((tiny C φ fs limit).put fr.locals.ref i (x.value C.ρ) w) ⟨aw.next, aw.flag, aw.coming, aw.owed, aw.lists⟩
    ⟨rfl, Nat.le_refl _, fun j _ ne => ite_eq_right fun e => ne (cells.frames _ _ (e.trans t.2.1))⟩
    ⟨t.1, t.2.1, by
      refine (ite_eq_left t.2.1.symm).trans ?_
      rw [t.2.2]; funext j
      by_cases e : j = i
      · subst e; simp [Vars.set, Env.put]
      · simp [Vars.set, Env.put, e]⟩
  have out : fr.locals.ref ∉ C.lists h := fun m => let ⟨j, _, e⟩ := List.mem_map.1 m; cells.other _ _ (e.trans t.2.1).symm
  have free : fr.locals.ref ∉ C.lists h ∧ ∀ d ∈ C.lists h, ¬ (tiny C φ fs limit).shared fr.locals.ref i d w := ⟨out, fun _ _ => id⟩
  cases a with
  | arith p op a b =>
    simp only [Tm.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, _, ⟨u, h2⟩, _, e⟩ := run
    cases v <;> cases u <;> first | (cases e; done) | skip
    by_cases ok : threeOps op = true
    case neg => simp only [ok] at e; cases e
    simp only [ok, ↓reduceIte] at e
    cases e
    exact ⟨⟨out, fun _ _ _ => id⟩, done_⟩
  | div p op a b => exact ⟨free, done_⟩
  | _ => exact tiny_quiet aw ⟨free, done_⟩
theorem body_given : ∀ (b : Body) (lines : Array Nat) (i : Nat) env h k w x e' h', b.plain → Ready C h w → w.depth = d → There C φ fr o env w → b.run (fun n => (T n).map Entry.means) env h = some (x, e', h') →
    (∀ v, Ready C h' v → Inside φ o w v → There C φ fr o e' v → Along (tiny C φ fs limit) (k x e' h') v) → Along (tiny C φ fs limit) (b.asks C T fr d lines i env h k) w := by
  intro b
  induction b with
  | done => exact fun lines i env h k w x e' h' _ a' _ t run go => by cases run; exact go w a' (Later.refl w).inside t
  | ret a =>
    intro lines i env h k w x e' h' pl a' dw t run go
    obtain ⟨⟨y, h1⟩, r1, e⟩ := Option.map_eq_some_iff.1 run
    cases e
    exact tiny_quiet a' ((tm_given fr env right deep cells a pl).1 h _ w y h' a' dw t r1 fun v av lv => tiny_quiet av (go v av lv.inside (t.later lv)))
  | cond p op a b yes ys yu no ns nu rest iy inn ir =>
    intro lines i env h k w x e' h' pl aw dw t run go
    simp only [Body.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, r1, ⟨u, h2⟩, r2, e⟩ := run
    refine tiny_quiet aw (tiny_quiet (w := w) aw ((tm_given fr env right deep cells a pl.1).1 h _ w v h1 aw dw t r1 fun w1 a1 l1 => (tm_given fr env right deep cells b pl.2.1).1 h1 _ w1 u h2 a1 (l1.1.trans dw) (t.later l1) r2 fun w2 a2 l2 => ?_))
    cases v <;> cases u <;> first | (cases e; done) | skip
    rename_i m n
    by_cases six : ordered op = true
    case neg => simp only [six] at e; cases e
    simp only [six, ↓reduceIte, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨⟨y, e3, h3⟩, r3, e⟩ := e
    have l := l1.trans l2
    -- what follows the block that is chosen
    have next : ∀ v, Ready C h3 v → Inside φ o w2 v → There C φ fr o e3 v → Along (tiny C φ fs limit) (match y with | some v => k (some v) e3 h3 | none => rest.asks C T fr d lines (i + 1) e3 h3 k) v := fun v av lv tv => by
      cases y with
      | some z => cases e; exact go v av (l.inside.trans lv) tv
      | none => exact ir lines (i + 1) e3 h3 k v x e' h' pl.2.2.2.2 av ((l.inside.trans lv).1.trans dw) tv e fun u au lu => go u au ((l.inside.trans lv).trans lu)
    cases c : intTest op m n
    · simp only [c] at r3 ⊢
      exact inn ns 0 env h2 _ w2 y e3 h3 pl.2.2.2.1 a2 (l.1.trans dw) (t.later l) r3 (fun v av lv tv => by cases y <;> exact next v av lv tv)
    · simp only [c, ↓reduceIte] at r3 ⊢
      exact iy ys 0 env h2 _ w2 y e3 h3 pl.2.2.1 a2 (l.1.trans dw) (t.later l) r3 (fun v av lv tv => by cases y <;> exact next v av lv tv)
  | put j a rest ih =>
    intro lines i env h k w x e' h' pl aw dw t run go
    simp only [Body.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, r1, e⟩ := run
    exact tiny_quiet aw ((tm_given fr env right deep cells a pl.1).1 h _ w v h1 aw dw t r1 fun w1 a1 l1 => put_given fr env cells r1 a1 (t.later l1) fun w2 a2 l2 t2 =>
      ih lines (i + 1) _ h1 k w2 x e' h' pl.2 a2 ((l1.inside.trans l2).1.trans dw) t2 e fun v av lv => go v av ((l1.inside.trans l2).trans lv))
  | push p q xs app a rest ih =>
    intro lines i env h k w x e' h' pl aw dw t run go
    simp only [Body.run, Option.bind_eq_some_iff] at run
    obtain ⟨⟨v, h1⟩, r1, ⟨u, h2⟩, r2, e⟩ := run
    refine tiny_quiet aw ((tm_given fr env right deep cells xs pl.1).1 h _ w v h1 aw dw t r1 fun w1 a1 l1 => tiny_quiet (w := w1) a1 ⟨rfl, (tm_given fr env right deep cells a pl.2.1).1 h1 _ w1 u h2 a1 (l1.1.trans dw) (t.later l1) r2 fun w2 a2 l2 => ?_⟩)
    cases v with
    | int _ | bool _ => cases e
    | list j =>
      by_cases ok : j < h2.n ∧ (h2 j).size < 0x20000 ∧ app.h = appendH
      case neg => simp only [ok, ↓reduceIte] at e; cases e
      simp only [ok, and_self, ↓reduceIte] at e ⊢
      intro w3 pushed
      have is : w3 = _ := pushed.2
      have a3 : Ready C (h2.push j u) w3 := by
        subst is
        refine ⟨a2.next, by simp [a2.flag, a2.owed, a2.coming], rfl, a2.owed, fun i lt => ?_⟩
        show (w2.lists.grow (C.ρ j) (u.value C.ρ)) (C.ρ i) = _
        unfold Heap.grow Lists.push
        by_cases same : i = j
        · subst same; rw [Heap.at_same, a2.lists i lt]; simp
        · rw [Heap.at_other _ _ fun q => same (cells.once i j q), a2.lists i lt]; simp [same]
      have l3 : Later φ w2 w3 := by subst is; exact ⟨rfl, Nat.le_refl _, fun _ _ => rfl⟩
      have l := (l1.trans l2).trans l3
      exact ⟨a3.flag, ih lines (i + 1) env _ k w3 x e' h' pl.2.2 a3 (l.1.trans dw) (t.later l) e fun v av lv => go v av (l.inside.trans lv)⟩
end

variable (whole : Whole fs) (cells : Cells C φ)
include whole cells
theorem table_given : ∀ (l : List (Fun × U)), (∀ a ∈ l, a ∈ fs) → ∀ n f, table C l n = some f → f.Given C φ fs limit l.length ∧ ∀ g, (moduleFacts C fs limit).names g n = some (.func f.ref)
  | [], _, _, _, e => by cases e
  | (g, r) :: l, sub, n, f, e => by
    classical
    have before := table_given l fun a m => sub a (.tail _ m)
    have is := sub (g, r) (.head _)
    unfold table at e
    split at e
    · rename_i name
      cases e
      refine ⟨?_, fun _ => moduleFacts_names whole is name⟩
      intro d vs h k w x h' aw dw deep run go
      obtain ⟨fd, fn, code⟩ := moduleFacts_funcs (C := C) (limit := limit) whole is
      have cell := small_cell (names := φ) (moduleFacts C fs limit) .none r (vs.map (·.value C.ρ)).toArray w
      have code' : ((tiny C φ fs limit).opened r (vs.map (·.value C.ρ)).toArray w).1.code.body = g.code := by simp only [small, fn]; exact code
      have world : ((tiny C φ fs limit).opened r (vs.map (·.value C.ρ)).toArray w).2 = { w with vars := fun u => if u = φ w.made then Vars.of (vs.map (·.value C.ρ)).toArray else w.vars u, made := w.made + 1 } := by
        simp [small, frameCell]
      refine ⟨rfl, ?_⟩
      rw [Along]
      generalize ((tiny C φ fs limit).opened r (vs.map (·.value C.ρ)).toArray w).1 = fr at cell code' ⊢
      rw [world]
      have cell : fr.locals.ref = φ w.made := by simpa [frameCell] using cell
      refine ⟨?_, code', dw, (by show d < limit; simp at deep; omega), rfl, ?_⟩
      · intro m
        obtain ⟨i, lt, e⟩ := List.mem_map.1 m
        exact cells.other _ _ (e.trans cell).symm
      obtain ⟨⟨y, e1, h1⟩, run, e⟩ := Option.bind_eq_some_iff.1 run
      cases y with
      | none => cases e
      | some z =>
      cases e
      refine body_given (T := table C l) (room := l.length) (o := w.made) fr (fun n f _ e => before n f e) (by simp at deep; omega) cells g.body g.lines 0 _ h _ _ (some x) _ h' (whole.len _ is).2 ⟨aw.next, aw.flag, aw.coming, aw.owed, aw.lists⟩ rfl
        ⟨Nat.lt_succ_self _, cell, (ite_eq_left rfl).trans (by funext i; simp [Vars.of, Env.of])⟩ run fun v av lv _ => tiny_quiet av ⟨rfl, rfl, (fun m => let ⟨_, _, e⟩ := List.mem_map.1 m; cells.other _ _ (e.trans cell).symm), go _ ⟨av.next, av.flag, av.coming, av.owed, av.lists⟩ ⟨dw.symm, Nat.le_trans (Nat.le_succ _) lv.2.1, fun j lt => ?_⟩⟩
      have := lv.2.2 j (Nat.lt_succ_of_lt lt) (Nat.ne_of_lt lt)
      refine this.trans ?_
      have ne : φ j ≠ φ w.made := fun e => by have := cells.frames _ _ e; omega
      exact ite_eq_right ne
    · exact ⟨fun d vs h k w x h' aw dw deep => (before n f e).1 d vs h k w x h' aw dw (by simp at deep; omega), (before n f e).2⟩
/-- **For every module of these functions and every call that has a meaning, all that `CallStatement` supposes is true at once** in a machine: the memory, the lists at the start, and every answer that is listed. The machine does not count arguments: calls that the interpreter refuses are among them. Supposed of the cells: `Cells`. `_within` is not used: it is there because the answers, which this machine gives of other calls too, are true of no real one.
So the lists that `Entry.asks` makes have no contradiction in them. **It is not shown of the interpreter.** -/
theorem call_together {n : Nm} {f : Entry} (is : table C fs n = some f) {vs : List Item} {h h' : Lists} {x : Item} (means : f.means vs h = some (x, h')) {d : Nat} (deep : d + fs.length ≤ limit) (_within : h.Within vs) :
    ∃ w, Any.Memory (tiny C φ fs limit).toCallPrims ∧ Told (tiny C φ fs limit) C h w ∧ Along (tiny C φ fs limit) (f.asks d vs h fun _ _ => .done) w := by
  classical
  obtain ⟨H, pick⟩ : ∃ H : Heap, ∀ i, H (C.ρ i) = (h i).map (·.value C.ρ) := ⟨fun r => if e : ∃ i, C.ρ i = r then (h e.choose).map (·.value C.ρ) else #[], fun i => by
    have e : ∃ j, C.ρ j = C.ρ i := ⟨i, rfl⟩
    simp only [e, ↓reduceDIte, cells.once _ _ e.choose_spec]⟩
  refine ⟨⟨H, fun _ => false, fun _ => Vars.of #[], 0, d, false, false, h.n⟩, (small_given (names := φ) cells.frames (moduleFacts C fs limit) true .none).memory, ⟨⟨depth.ref, rfl⟩, fun i _ => ⟨rfl, pick i⟩⟩, ?_⟩
  exact (table_given whole cells fs (fun _ => id) n f is).1 d vs h _ _ x h' ⟨rfl, rfl, rfl, fun _ => rfl, fun i _ => pick i⟩ rfl deep means fun _ _ _ => trivial
/-- info: 'LeanPython.VM.Kernel.Asked.call_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_together
end
end Asked
end LeanPython.VM.Kernel
