/- Lists that hold lists: which cell `rows[i]` is, what a write through it changes, and which cells `[[], []]` and `[[]] * 2` make. After `KernelNewModel.lean`; nothing of the program
imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelNewModel
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp CmpOp)

-- ------------------------------------------------------------
-- `rows[i]`
-- ------------------------------------------------------------

/-- The place that the index `i` names in a list of `n` elements, if there is one. -/
def spot (i : Int) (n : Nat) : Option Nat := if (if i < 0 then i + n else i) < 0 ∨ (if i < 0 then i + n else i) ≥ (n : Int) then none else some (if i < 0 then i + n else i).toNat
theorem spot_some {i : Int} {n k : Nat} (h : spot i n = some k) : ¬((if i < 0 then i + n else i) < 0 ∨ (if i < 0 then i + n else i) ≥ (n : Int)) ∧ (if i < 0 then i + n else i).toNat = k := by
  unfold spot at h
  by_cases c : (if i < 0 then i + n else i) < 0 ∨ (if i < 0 then i + n else i) ≥ (n : Int)
  · rw [ite_eq_left c] at h; exact nomatch h
  · rw [ite_eq_right c] at h; exact ⟨c, Option.some.inj h⟩
theorem spot_none {i : Int} {n : Nat} (h : spot i n = none) : (if i < 0 then i + n else i) < 0 ∨ (if i < 0 then i + n else i) ≥ (n : Int) := by
  unfold spot at h
  by_cases c : (if i < 0 then i + n else i) < 0 ∨ (if i < 0 then i + n else i) ≥ (n : Int)
  · exact c
  · rw [ite_eq_right c] at h; exact nomatch h

section
variable {fr : Frame} {A B C : World → Prop}

theorem normIdx_some {i : Int} {n k : Nat} (what : String) (at_ : spot i n = some k) (w : World) : view (normIdx i n what) w = .ok k w := by
  obtain ⟨h, rfl⟩ := spot_some at_
  unfold normIdx
  simp only [Bool.or_eq_true, decide_eq_true_eq, h, ↓reduceIte, view_pure]

/-- **`o[i]` for any integer, negative or not**: the element itself, whatever way the code takes. -/
theorem does_at {p k : Nat} {i : Int} {o e : LeanPython.VM.E} {r : U} {l : Array Value} {v : Value} (list : Does A (quick evalB fr o) (.list r) B) (index : Does B (quick evalB fr e) (.int i) C)
    (holds : ∀ w, C w → (rdList r w).val = l) (keeps : Keeps C (rdList r)) (pos : Keeps C (setPos p)) (at_ : spot i l.size = some k) (there : l[k]? = some v) :
    Does A (quick evalB fr (.sub p o e)) v C := by
  by_cases neg : 0 ≤ i
  · have e' : i = (k : Int) := by
      have := spot_some at_; split at this <;> omega
    subst e'
    exact does_item list index (fun w cw => by rw [holds w cw]; exact there) keeps
  · intro w aw
    obtain ⟨t, one, bt⟩ := list w aw
    obtain ⟨u, two, cu⟩ := index t bt
    refine ⟨after (rdList r) (after (setPos p) u), ?_, keeps _ (pos _ cu)⟩
    show view (evalB fr (.sub p o e)) w = _
    rw [evalB.eq_def]
    simp only [view_bind, one, two, End.next, neg, ↓reduceIte, view_lift (setPos p)]
    rw [getitem.eq_def]
    simp only [needIdx, view_bind, view_pure, End.next, view_lift (rdList r), holds _ (pos _ cu), normIdx_some _ at_]
    rw [getElem!_def, there]

/-- **An index out of the list**: `IndexError`, made after the two operands; nothing else happens. -/
theorem out_at {p : Nat} {i : Int} {o e : LeanPython.VM.E} {r : U} {l : Array Value} (list : Does A (quick evalB fr o) (.list r) B) (index : Does B (quick evalB fr e) (.int i) C)
    (holds : ∀ w, C w → (rdList r w).val = l) (keeps : Keeps C (rdList r)) (pos : Keeps C (setPos p)) (at_ : spot i l.size = none) (narrow : tooWide i = false) (w : World) (aw : A w) :
    ∃ u, C u ∧ view (quick evalB fr (.sub p o e)) w = view (raise "IndexError" "list index out of range" : M Value) u := by
  obtain ⟨t, one, bt⟩ := list w aw
  obtain ⟨u, two, cu⟩ := index t bt
  have far := spot_none at_
  have slow (z : World) (cz : C z) : view (getitem (.list r) (.int i)) z = view (raise "IndexError" "list index out of range" : M Value) (after (rdList r) z) := by
    rw [getitem.eq_def]
    simp only [needIdx, view_bind, view_pure, End.next, view_lift (rdList r), holds _ cz]
    unfold normIdx
    simp only [Bool.or_eq_true, decide_eq_true_eq, far, ↓reduceIte, narrow, Bool.false_and, Bool.false_eq_true, view_bind, indexError]
    rw [raise_eq, raise_eq]; rfl
  by_cases neg : 0 ≤ i
  · have none_ : l[i.toNat]? = none := by rw [Array.getElem?_eq_none_iff]; split at far <;> omega
    refine ⟨_, keeps _ (pos _ (keeps _ cu)), ?_⟩
    show view (evalB fr (.sub p o e)) w = _
    rw [evalB.eq_def]
    simp only [view_bind, one, two, End.next, neg, ↓reduceIte, view_lift (rdList r), holds _ cu, none_, view_lift (setPos p)]
    exact slow _ (pos _ (keeps _ cu))
  · refine ⟨_, keeps _ (pos _ cu), ?_⟩
    show view (evalB fr (.sub p o e)) w = _
    rw [evalB.eq_def]
    simp only [view_bind, one, two, End.next, neg, ↓reduceIte, view_lift (setPos p)]
    exact slow _ (pos _ cu)
end

-- ------------------------------------------------------------
-- A write through `rows[i]`
-- ------------------------------------------------------------

/-- The worlds where the lists hold `h`, for each `h`: the frame runs, each list can be read and can grow. Nothing is asked of who holds whom: a list may be in two places, or in itself.
`Known`: the cells that are lists that live; of the others nothing is said (all of them, if it is left out). -/
structure Rows (fr : Frame) (Fit : Value → Prop) (W : Heap → World → Prop) (Known : U → Prop := fun _ => True) : Prop where
  grows : ∀ (h : Heap) r, Known r → Grows fr r Fit fun m => W (h.at r m)
  holds : ∀ h r w, Known r → W h w → (rdList r w).val = h r
  holds_keeps : ∀ h r, Keeps (W h) (rdList r)

section
variable {fr : Frame} {Fit : Value → Prop} {W : Heap → World → Prop} {Known : U → Prop} {h : Heap}

/-- **`o[i].append(e)`**, where `o` is the list `rows` and the place `i` has the list `a`: `a` holds one more, and **every other cell holds what it held**, `rows` among them unless it is `a`.
`v` may be any list, `rows` or `a` itself: this is how a cycle is made. -/
theorem row_append (rs : Rows fr Fit W Known) {rows a : U} {i : Int} {k p q p' : Nat} {o j e : LeanPython.VM.E} {n : Nm} {v : Value} (name : n.h = appendH)
    (list : Does (W h) (quick evalB fr o) (.list rows) (W h)) (index : Does (W h) (quick evalB fr j) (.int i) (W h)) (at_ : spot i (h rows).size = some k) (there : (h rows)[k]? = some (.list a))
    (arg : Does (W h) (quick evalB fr e) v (W h)) (short : (h a).size < 0x20000) (fits : Fit v)
    (kr : Known rows := by trivial) (ka : Known a := by trivial) :
    Does (W h) (execB fr (.expr (.meth p q (.sub p' o j) n #[e]))) .next (W (h.grow a v)) := by
  have still : Still fr (W h) := by have := (rs.grows h a ka).still (h a); rwa [Heap.at_self] at this
  have recv := does_at list index (fun w q => rs.holds h rows w kr q) (rs.holds_keeps h rows) (still.pos_keeps p') at_ there
  have := append_stmt fr a Fit (fun m => W (h.at a m)) (rs.grows h a ka) p q (.sub p' o j) e n v (h a) name short fits (by rw [Heap.at_self]; exact recv) (by rw [Heap.at_self]; exact arg)
  rw [Heap.at_self] at this
  exact this

/-- `Rows`, and the first variable of the frame is the list `rows`. -/
structure Held (fr : Frame) (rows : U) (Fit : Value → Prop) (W : Heap → World → Prop) (Known : U → Prop := fun _ => True) : Prop extends Rows fr Fit W Known where
  var : ∀ h w, W h w → (slotGetPrim fr.locals.ref 0 w).val = .list rows
  var_keeps : ∀ h, Keeps (W h) (slotGetPrim fr.locals.ref 0)

/-- **A write on the left, then a read on the right**: `rows[i].append(v); return rows[j]`, for any constants `i` and `j`, negative or not, and any list `rows` with the lists `a` and `b` at these
places. The value is the list `b` itself, and the lists hold `h.grow a v`: `row_other` says what this is for `b`. -/
theorem left_right {rows : U} (held : Held fr rows Fit W Known) {a b : U} {i j : Int} {k k' p1 p2 p3 p4 q1 q2 : Nat} {nr : String} {n : Nm} {v : Value} {lines : Array Nat} {susp : Bool}
    (name : n.h = appendH) (at_ : spot i (h rows).size = some k) (there : (h rows)[k]? = some (.list a)) (at' : spot j (h rows).size = some k') (there' : (h rows)[k']? = some (.list b))
    (apart : rows ≠ a) (short : (h a).size < 0x20000) (fits : Fit v) (kr : Known rows := by trivial) (ka : Known a := by trivial) :
    Does (W h) (bodyFrom fr (.mk #[.expr (.meth p1 p2 (.sub p3 (.loc 0 nr q1) (.const (.int i))) n #[.const v]), .ret (.sub p4 (.loc 0 nr q2) (.const (.int j)))] lines susp) 0) (.list b)
      (W (h.grow a v)) := by
  have still (h : Heap) : Still fr (W h) := by have := (held.grows h a ka).still (h a); rwa [Heap.at_self] at this
  have list (h : Heap) (q : Nat) : Does (W h) (quick evalB fr (.loc 0 nr q)) (.list rows) (W h) := does_var nofun (held.var h) (held.var_keeps h)
  refine does_body (by simp) (still h) (fun _ => nofun) (row_append held.toRows name (list h q1) (does_const _) at_ there (does_const v) short fits kr ka) ?_
  have same : h.grow a v rows = h rows := by rw [Heap.grow, Heap.at_other _ _ apart]
  exact does_return (by simp) rfl (still _) (still _)
    (does_at (list _ q2) (does_const _) (fun w q => held.holds _ rows w kr q) (held.holds_keeps _ rows) ((still _).pos_keeps p4) (by rw [same]; exact at') (by rw [same]; exact there'))

/-- **What the other place shows.** After `rows[i].append(v)`, `rows[j]` is the same object as before, and holds one element more exactly when both places have the same cell; what the lists hold
does not decide it: two empty lists are two. (`rows` is not one of its own elements.) -/
theorem row_other {rows a b : U} {v : Value} {j : Nat} (apart : rows ≠ a) (there : (h rows)[j]? = some (.list b)) :
    (h.grow a v rows)[j]? = some (.list b) ∧ (b = a → h.grow a v b = (h a).push v) ∧ (b ≠ a → h.grow a v b = h b) := by
  refine ⟨by rw [Heap.grow, Heap.at_other _ _ apart]; exact there, fun e => by subst e; exact Heap.at_same .., fun ne => Heap.at_other _ _ ne⟩
/-- `a.append(a)`: the list is its own last element. `a.append(b); b.append(a)`: each is the last element of the other. -/
theorem own_cycle (h : Heap) (a : U) : (h.grow a (.list a) a)[(h a).size]? = some (.list a) := by rw [Heap.grow, Heap.at_same]; simp
theorem two_cycle (h : Heap) {a b : U} (ne : a ≠ b) : let g := (h.grow a (.list b)).grow b (.list a)
    (g a)[(h a).size]? = some (.list b) ∧ (g b)[(h b).size]? = some (.list a) := by
  refine ⟨?_, ?_⟩
  · rw [Heap.grow, Heap.at_other _ _ ne, Heap.grow, Heap.at_same]; simp
  · rw [Heap.grow, Heap.at_same, Heap.grow, Heap.at_other _ _ (Ne.symm ne)]; simp
end

-- ------------------------------------------------------------
-- `[[], []]` and `[[]] * 2`
-- ------------------------------------------------------------

section
variable {fr : Frame} {T : Kinds Dict} {Fit : Kinds Value} {P : Stock → World → Prop} {s : Stock}

theorem makes_empty (news : News T Fit P) (more : 0 < s.left) : Makes P s (eval fr (.list #[])) fun v s' => ∃ r, v = .list r ∧ ¬s.live r ∧ s' = s.list r #[] := by
  rw [eval.eq_1]; exact makes_ints (fr := fr) [] news more

/-- **`[[], []]`**: three new cells; the two inner ones are not the same. -/
theorem makes_apart (news : News T Fit P) (lists : ∀ l d r, l r → Fit l d (.list r)) (more : 3 ≤ s.left) : Makes P s (quick evalB fr (.list #[.list #[], .list #[]])) fun v s' =>
    ∃ r a b, v = .list r ∧ ¬s.live r ∧ ¬s.live a ∧ ¬s.live b ∧ a ≠ b ∧ r ≠ a ∧ r ≠ b ∧ s' = ((s.list a #[]).list b #[]).list r #[.list a, .list b] := by
  show Makes P s (evalB fr _) _
  rw [evalB.eq_def]; simp only; rw [evalRare.eq_def]; simp only
  refine makes_bind (Φ := fun xs s' => ∃ a b, xs = #[.list a, .list b] ∧ ¬s.live a ∧ ¬s.live b ∧ a ≠ b ∧ s' = (s.list a #[]).list b #[]) ?_ ?_
  · intro w pw
    obtain ⟨_, _, t, one, ⟨a, rfl, na, rfl⟩, pt⟩ := makes_empty (fr := fr) news (by omega) w pw
    obtain ⟨_, _, u, two, ⟨b, rfl, nb, rfl⟩, pu⟩ := makes_empty (fr := fr) news (by show 0 < s.left - 1; omega) t pt
    refine ⟨_, _, u, ?_, ⟨a, b, rfl, na, fun l => nb ((Stock.live_list ..).2 (.inl l)), fun e => nb ((Stock.live_list ..).2 (.inr e.symm)), rfl⟩, pu⟩
    rw [evalStar.eq_def]
    simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil, view_bind, one, two, End.next, view_pure]
    rfl
  · rintro _ _ ⟨a, b, rfl, na, nb, ne, rfl⟩
    refine makes_weak (makes_list (s := (s.list a #[]).list b #[]) news (by show 0 < s.left - 1 - 1; omega) _ fun v m => ?_) ?_
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact lists _ _ _ (.inl (.inr rfl))
      · exact lists _ _ _ (.inr rfl)
    rintro _ _ ⟨r, rfl, nr, rfl⟩
    exact ⟨r, a, b, rfl, fun l => nr ((Stock.live_list ..).2 (.inl ((Stock.live_list ..).2 (.inl l)))), na, nb, ne, fun e => nr ((Stock.live_list ..).2 (.inl ((Stock.live_list ..).2 (.inr e)))), fun e => nr ((Stock.live_list ..).2 (.inr e)), rfl⟩

/-- **`[[]] * 2`**: the inner list is one cell, twice. (The first list of one element is a cell of its own, `m`.) -/
theorem makes_twice {p : Nat} (news : News T Fit P) (lists : ∀ l d r, l r → Fit l d (.list r)) (more : 3 ≤ s.left) (calls : ∀ s, Calls fr (P s)) (holds : ∀ s r w, P s w → s.isList r → (rdList r w).val = s.lists r) (holds_keeps : ∀ s r, Keeps (P s) (rdList r)) :
    Makes P s (quick evalB fr (.bin p .mult (.list #[.list #[]]) (.const (.int 2)))) fun v s' =>
    ∃ r m a, v = .list r ∧ ¬s.live r ∧ ¬s.live a ∧ ¬s.live m ∧ r ≠ a ∧ s' = ((s.list a #[]).list m #[.list a]).list r #[.list a, .list a] := by
  have inner : Makes P s (quick evalB fr (.list #[.list #[]])) fun v s' => ∃ m a, v = .list m ∧ ¬s.live a ∧ ¬s.live m ∧ s' = (s.list a #[]).list m #[.list a] := by
    show Makes P s (evalB fr _) _
    rw [evalB.eq_def]; simp only; rw [evalRare.eq_def]; simp only
    refine makes_bind (Φ := fun xs s' => ∃ a, xs = #[.list a] ∧ ¬s.live a ∧ s' = s.list a #[]) ?_ ?_
    · intro w pw
      obtain ⟨_, _, t, one, ⟨a, rfl, na, rfl⟩, pt⟩ := makes_empty (fr := fr) news (by omega) w pw
      refine ⟨_, _, t, ?_, ⟨a, rfl, na, rfl⟩, pt⟩
      rw [evalStar.eq_def]
      simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil, view_bind, one, End.next, view_pure]
      rfl
    · rintro _ _ ⟨a, rfl, na, rfl⟩
      refine makes_weak (makes_list (s := s.list a #[]) news (by show 0 < s.left - 1; omega) _ fun v m => by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m; subst m; exact lists _ _ _ (.inr rfl)) ?_
      rintro _ _ ⟨m, rfl, nm, rfl⟩
      exact ⟨m, a, rfl, na, fun l => nm ((Stock.live_list ..).2 (.inl l)), rfl⟩
  intro w pw
  obtain ⟨_, s1, t, one, ⟨m, a, rfl, na, nm, rfl⟩, pt⟩ := inner w pw
  have pt2 := (calls _).pos_keeps p t pt
  have live : ((s.list a #[]).list m #[.list a]).isList m := Or.inr rfl
  have held (z) (pz : P ((s.list a #[]).list m #[.list a]) z) : (rdList m z).val = #[.list a] := (holds _ m z pz live).trans (Heap.at_same ..)
  have pt3 := holds_keeps _ m _ (holds_keeps _ m _ pt2)
  obtain ⟨_, s2, u, two, ⟨r, rfl, nr, rfl⟩, pu⟩ := makes_list (s := (s.list a #[]).list m #[.list a]) news (by show 0 < s.left - 1 - 1; omega) #[.list a, .list a] (fun v h => by
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false, or_self] at h; subst h; exact lists _ _ _ (.inl (.inr rfl))) _ pt3
  refine ⟨.list r, _, after attending u, ?_, ⟨r, m, a, rfl, fun l => nr ((Stock.live_list ..).2 (.inl ((Stock.live_list ..).2 (.inl l)))), na, nm, fun e => nr ((Stock.live_list ..).2 (.inl ((Stock.live_list ..).2 (.inr e)))), rfl⟩, (calls _).quiet_keeps _ pu⟩
  have two' : view (liftM (mkList (if (#[Value.list a].size == 1) = true then Array.replicate (Int.toNat 2) #[Value.list a][0]! else repArr #[Value.list a] 2)) : M Value)
      (after (rdList m) (after (rdList m) (after (setPos p) t))) = .ok (.list r) u := two
  have long : (decide (#[Value.list a].size * Int.toNat 2 > 0x7FFFFFFFFFFFFFFF) && !("" : String).isEmpty) = false := by simp
  have small : ¬#[Value.list a].size * Int.toNat 2 * 8 > 0x200000 := by simp
  have rep : view (binop .mult (.list m) (.int 2)) (after (setPos p) t) = .ok (.list r) u := by
    unfold binop builtinOp primOp primOp.other
    simp only [isNum, Bool.and_false, Bool.false_and, view_bind, view_pure, End.next, Bool.false_eq_true, ↓reduceIte, view_lift (rdList m), held _ pt2, held _ (holds_keeps _ m _ pt2), Bool.not_false,
      Bool.and_self, show (BinOp.mult == BinOp.mult) = true from rfl, show (decide ((2 : Int) > 0x7FFFFFFFFFFFFFFF) || decide ((2 : Int) < -0x8000000000000000)) = false from rfl, long, sizeOk, small, two']
  show view (evalB fr _) w = _
  rw [evalB.eq_def]
  simp only [view_bind, one, End.next, quick_const, view_lift (setPos p), rep, view_lift attending, (calls _).quiet _ pu, Bool.false_eq_true, ↓reduceIte, view_pure]
end

-- ------------------------------------------------------------
-- The laws hold together somewhere
-- ------------------------------------------------------------

namespace Any
/-- `Held`, of any machine. -/
structure Held {W F R : Type} (m : Machine W F R) (fr : F) (rows : U) (Fit : Value → Prop) (V : Heap → W → Prop) (Known : U → Prop := fun _ => True) : Prop where
  grows : ∀ (h : Heap) r, Known r → Grows m fr r Fit fun k => V (h.at r k)
  holds : ∀ h r w, Known r → V h w → (m.rdList r w).1 = h r
  holds_keeps : ∀ h r, Stays (V h) (m.rdList r).next
  var : ∀ h w, V h w → (m.get fr 0 w).1 = .list rows
  var_keeps : ∀ h, Stays (V h) (m.get fr 0).next
end Any
theorem held_iff {fr : Frame} {rows : U} {Fit : Value → Prop} {W : Heap → World → Prop} {Known : U → Prop} : Held fr rows Fit W Known ↔ Any.Held python fr rows Fit W Known :=
  ⟨fun h => ⟨fun k r q => grows_iff.1 (h.grows k r q), h.holds, h.holds_keeps, h.var, h.var_keeps⟩, fun h => ⟨⟨fun k r q => grows_iff.2 (h.grows k r q), h.holds, h.holds_keeps⟩, h.var, h.var_keeps⟩⟩
/-- For any contents, cycles included, there is a world. -/
theorem Model.held_witness (rows : U) (h : Heap) : ∃ (m : Machine Model.Whole Nat Nat) (V : Heap → Model.Whole → Prop), Any.Held m 0 rows (fun _ => True) V ∧ ∃ w, V h w := by
  refine ⟨Model.whole ("f" : Nm) rows rows (fun _ => .none) fun _ => .mk #[] #[] false, fun h w => w.lists = h ∧ w.vars 0 = Vars.of #[.list rows], ⟨fun h r _ => ?_, ?_, fun _ _ _ h => h, ?_, fun _ _ h => h⟩, ?_⟩
  · exact Model.grows_whole (h := h) (fun w => w.vars 0 = Vars.of #[.list rows]) (fun _ _ => Iff.rfl) fun _ _ h => h
  · rintro h r w _ ⟨rfl, _⟩; rfl
  · rintro h w ⟨_, e⟩; exact congrFun e 0
  · exact ⟨⟨⟨fun _ => .empty, id, .none, false⟩, 0, fun _ => Vars.of #[.list rows], h, 0⟩, rfl, rfl⟩
end LeanPython.VM.Kernel
