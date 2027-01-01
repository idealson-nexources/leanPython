/- `for i, d in enumerate(s)` for a text `s` of ASCII characters, `int(d)` for a digit, `s[i::-1]`, and the assignments around them. What is proved from the definitions stands here; what C does is asked for, in the structures `Counted`, `IntClass`
and the propositions `Digits` and `Backward`: **candidates, which nothing else uses, adopted by nobody** (`docs/text-loop.md`). After `KernelIter.lean`; nothing of the program imports this file. -/
import LeanPython.VM.KernelIter
import LeanPython.VM.KernelText
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

-- ------------------------------------------------------------
-- Assignments
-- ------------------------------------------------------------

section
variable {fr : Frame} {A B C D : World → Prop}
theorem assign_loc (fr : Frame) (i : Nat) (v : Value) : assign fr (.loc i) v = setLoc fr i v := by rw [assign.eq_def]

/-- `i, j = v` where `v` is a tuple of two: the first is written first. -/
theorem does_assign_pair {p i j : Nat} {x y : Value} (place : Keeps A (setPos p)) (one : Does A (setLoc fr i x) () B) (two : Does B (setLoc fr j y) () C) :
    Does A (assign fr (.seq p #[.loc i, .loc j] none) (.tuple #[x, y])) () C := by
  intro w aw
  obtain ⟨t, a, bt⟩ := one _ (place w aw)
  obtain ⟨u, b, cu⟩ := two t bt
  refine ⟨u, ?_, cu⟩
  rw [assign.eq_def]
  simp only [view_bind, view_lift (setPos p), End.next, unpack]
  simp [view_pure, -bind_pure_comp]
  rw [assignAll.eq_def]
  simp [view_bind, End.next, -bind_pure_comp]
  rw [assign_loc, a]
  simp only
  rw [assignAll.eq_def]
  simp [view_bind, End.next, -bind_pure_comp]
  rw [assign_loc, b]
  simp only
  rw [assignAll.eq_def]
  simp [view_pure]

/-- `a = b = e`: the value is made once, and the targets have it from left to right. -/
theorem does_assign_both {i j : Nat} {e : E} {v : Value} (gives : Does A (quick evalB fr e) v B) (still : Still fr B) (one : Does B (setLoc fr i v) () C) (two : Does C (setLoc fr j v) () D) :
    Does A (execB fr (.assign #[.loc i, .loc j] e)) .next D := by
  intro w aw
  obtain ⟨s, run, bs⟩ := gives w aw
  obtain ⟨t, a, ct⟩ := one _ (still.quiet_keeps _ bs)
  obtain ⟨u, b, du⟩ := two t ct
  refine ⟨u, ?_, du⟩
  rw [execB.eq_def]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceDIte]
  simp only [view_bind, run, End.next, says_of attending _ _ (still.quiet _ bs), Bool.false_eq_true, ↓reduceIte, view_pure]
  rw [assignEach.eq_def]
  simp [view_bind, End.next, -bind_pure_comp]
  rw [assign_loc, a]
  simp only
  rw [assignEach.eq_def]
  simp [view_bind, End.next, -bind_pure_comp]
  rw [assign_loc, b]
  simp only
  rw [assignEach.eq_def]
  simp [view_pure]
end

-- ------------------------------------------------------------
-- A loop over an iterator, whatever the target
-- ------------------------------------------------------------

/-- The target has its item, and the body comes next. -/
theorem each_item (fr : Frame) (p : Nat) (g : T) (body : Block) (it v : Value) (w w1 w2 w3 : World) (item : view (nextV it) (after (setPos p) w) = .ok v w1) (is : v ≠ .unbound)
    (quiet : says attending w1 = .ok false w2) (put : view (assign fr g v) w2 = .ok () w3) :
    view (forLoop fr p g body it) w = view (do
      match ← execFrom fr body 0 with
      | .next | .cont =>
        if ← attending then if let some l ← attendJ fr p true then return .jump l
        forLoop fr p g body it
      | .jump l => if l == posLine p then forLoop fr p g body it else return .jump l
      | f => return f) w3 := by
  conv => lhs; rw [forLoop.eq_def]
  simp only [view_bind, view_lift (setPos p), item, End.next]
  cases v <;> first
    | exact absurd rfl is
    | (simp only [quiet, Bool.false_eq_true, ↓reduceIte]
       cases g with
       | loc i => rw [assign_loc] at put; simp only [view_bind, put, End.next]; rcases view (execFrom fr body 0) w3 with _ | _ | ⟨f, _⟩ <;> first | rfl | (cases f <;> rfl)
       | _ => show view (assign fr _ _ >>= _) w2 = _; simp only [view_bind, put, End.next]; rcases view (execFrom fr body 0) w3 with _ | _ | ⟨f, _⟩ <;> first | rfl | (cases f <;> rfl))
/-- `iter_goes` for any target. -/
theorem each_goes (fr : Frame) (p : Nat) (g : T) (body : Block) (it v : Value) (f : Flow) (w w1 w2 w3 t t1 : World) (item : view (nextV it) (after (setPos p) w) = .ok v w1) (is : v ≠ .unbound)
    (quiet : says attending w1 = .ok false w2) (put : view (assign fr g v) w2 = .ok () w3) (run : view (execFrom fr body 0) w3 = .ok f t) (goes : f = .next ∨ f = .cont)
    (still : says attending t = .ok false t1) : view (forLoop fr p g body it) w = view (forLoop fr p g body it) t1 := by
  rw [each_item fr p g body it v w w1 w2 w3 item is quiet put]
  rcases goes with rfl | rfl <;> simp only [view_bind, run, still, End.next, Bool.false_eq_true, ↓reduceIte]
/-- `iter_stops` for any target. -/
theorem each_stops (fr : Frame) (p : Nat) (g : T) (body : Block) (it v : Value) (w w1 w2 w3 : World) (r : End Flow) (item : view (nextV it) (after (setPos p) w) = .ok v w1) (is : v ≠ .unbound)
    (quiet : says attending w1 = .ok false w2) (put : view (assign fr g v) w2 = .ok () w3) (run : view (execFrom fr body 0) w3 = r) (stops : Stops r) :
    view (forLoop fr p g body it) w = r := by
  rw [each_item fr p g body it v w w1 w2 w3 item is quiet put]
  rcases r with _ | t | ⟨f, t⟩
  · simp only [view_bind, run, End.next]
  · simp only [view_bind, run, End.next]
  · cases f <;> first | exact stops.elim | simp only [view_bind, run, End.next, view_pure]

/-- **The rule of `for g in it`, whatever the iterator and the target `g`**: `iter_rule_any` is the case of a name. `I k`: before the turn `k`, where the iterator is asked; `N k v`: it gave `v`; `J k`: the variable has it. The loop ends after `n` turns at the most, in a world
of `E`, or with an outcome of which `Q` is true: that of the body, or the exception of the iterator. `Q`: as in `range_rule_any`. -/
theorem each_rule_any {fr : Frame} {p : Nat} {g : T} {body : Block} {it : Value} (Q : End Flow → Prop) {n : Nat} {I J : Nat → World → Prop} {N : Nat → Value → World → Prop} {E : World → Prop}
    (steady : ∀ k, Still fr (I k)) (quiet : ∀ k v w, N k v w → (attending w).val = false) (untraced : ∀ w, E w → (tracing.get w).val = false) (over_keeps : Keeps E tracing.get)
    (ask : ∀ k, k ≤ n → ∀ w, I k w → Asked it w (fun v t => k < n ∧ N k v t) E Q)
    (bind : ∀ k, k < n → ∀ v w, N k v w → ∃ t, view (assign fr g v) (after attending w) = .ok () t ∧ J k t)
    (turn : ∀ k, k < n → ∀ s, J k s → (∃ f t, view (execFrom fr body 0) s = .ok f t ∧ (f = .next ∨ f = .cont) ∧ I (k + 1) t) ∨ (∃ r, view (execFrom fr body 0) s = r ∧ Stops r ∧ Q r)) :
    ∀ m k, k + m = n → ∀ w, I k w → (∃ u, view (forLoop fr p g body it) w = .ok .next u ∧ E u) ∨ Q (view (forLoop fr p g body it) w) := by
  intro m
  induction m with
  | zero =>
    intro k e w iw
    rcases ask k (by omega) _ ((steady k).pos_keeps p _ iw) with ⟨v, t, run, is, lt, -⟩ | ⟨t, run, last⟩ | ⟨t, run, q⟩
    · omega
    · refine .inl ⟨_, ?_, over_keeps _ last⟩
      rw [forLoop.eq_def]
      simp only [view_bind, view_lift (setPos p), run, End.next, says_of tracing.get _ _ (untraced _ last), Bool.false_eq_true, ↓reduceIte, view_pure]
    · refine .inr ?_
      rw [forLoop.eq_def]
      simpa only [view_bind, view_lift (setPos p), run, End.next] using q
  | succ m ih =>
    intro k e w iw
    rcases ask k (by omega) _ ((steady k).pos_keeps p _ iw) with ⟨v, t, run, is, lt, nt⟩ | ⟨t, run, last⟩ | ⟨t, run, q⟩
    · obtain ⟨u, put, ju⟩ := bind k lt v t nt
      have calm := says_of attending _ _ (quiet k v t nt)
      rcases turn k lt u ju with ⟨f, z, go, goes, iz⟩ | ⟨r, go, stops, q⟩
      · rw [each_goes fr p g body it v f w t _ u z _ run is calm put go goes (says_of attending _ _ ((steady (k + 1)).quiet _ iz))]
        exact ih (k + 1) (by omega) _ ((steady (k + 1)).quiet_keeps _ iz)
      · rw [each_stops fr p g body it v w t _ u r run is calm put go stops]
        exact .inr q
    · refine .inl ⟨_, ?_, over_keeps _ last⟩
      rw [forLoop.eq_def]
      simp only [view_bind, view_lift (setPos p), run, End.next, says_of tracing.get _ _ (untraced _ last), Bool.false_eq_true, ↓reduceIte, view_pure]
    · refine .inr ?_
      rw [forLoop.eq_def]
      simpa only [view_bind, view_lift (setPos p), run, End.next] using q

-- ------------------------------------------------------------
-- `enumerate` over a text
-- ------------------------------------------------------------

/-- A text of ASCII characters. -/
def Ascii (l : List Char) : Prop := ∀ c ∈ l, c.toNat < 128
theorem Ascii.size {c : Char} {l : List Char} (h : Ascii l) (m : c ∈ l) : c.utf8Size = 1 := by
  have := h c m
  rw [Char.utf8Size_eq_one_iff]; show c.val.toNat ≤ 127; exact Nat.le_of_lt_succ this
theorem Ascii.length {s : String} (h : Ascii s.toList) : s.utf8ByteSize = s.toList.length := by
  rw [Ref.size_eq]
  have go : ∀ l : List Char, Ascii l → (l.map Char.utf8Size).sum = l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih => intro h; rw [List.map_cons, List.sum_cons, h.size List.mem_cons_self, ih fun c m => h c (List.mem_cons_of_mem _ m), List.length_cons, Nat.add_comm]
  exact go _ h
theorem Ascii.fits {s : String} (h : Ascii s.toList) : isAsciiS s = true := by simp [isAsciiS, h.length, String.length_toList]
/-- Character `k` of an ASCII text stands at the byte `k`. -/
theorem Ascii.get {s : String} (h : Ascii s.toList) {k : Nat} (lt : k < s.toList.length) : String.Pos.Raw.get s ⟨k⟩ = s.toList[k] := by
  have go : ∀ (l : List Char) (a k : Nat) (_ : Ascii l) (lt : k < l.length), String.Pos.Raw.utf8GetAux l ⟨a⟩ ⟨a + k⟩ = l[k] := by
    intro l
    induction l with
    | nil => intro a k _ lt; exact absurd lt (Nat.not_lt_zero _)
    | cons c l ih =>
      intro a k h lt
      rw [String.Pos.Raw.utf8GetAux]
      cases k with
      | zero => simp
      | succ k =>
        have one : (⟨a⟩ : String.Pos.Raw) + c = ⟨a + 1⟩ := by rw [String.Pos.Raw.ext_iff, String.Pos.Raw.byteIdx_add_char, h.size List.mem_cons_self]
        have ne : ¬ (⟨a⟩ : String.Pos.Raw) = ⟨a + (k + 1)⟩ := by rw [String.Pos.Raw.ext_iff]; show ¬ a = a + (k + 1); omega
        rw [ite_eq_right ne, one, show a + (k + 1) = a + 1 + k by omega, ih (a + 1) k (fun c m => h c (List.mem_cons_of_mem _ m)) (by simpa using lt)]
        rfl
  have := go s.toList 0 k h lt
  rwa [Nat.zero_add] at this
theorem Ascii.next {s : String} (h : Ascii s.toList) {k : Nat} (lt : k < s.toList.length) : String.Pos.Raw.next s ⟨k⟩ = ⟨k + 1⟩ := by
  rw [String.Pos.Raw.next, h.get lt, String.Pos.Raw.ext_iff, String.Pos.Raw.byteIdx_add_char, h.size (List.getElem_mem lt)]
theorem Ascii.plain {c : Char} (h : c.toNat < 128) : c ≠ escC := by rintro rfl; exact absurd h (by decide)
theorem mkText_one {c : Char} (h : c ≠ escC) : mkText (String.singleton c) = .str (String.singleton c) (h := .one h) := by
  unfold mkText; split
  · next e => exact absurd (Plain.one h) (by rw [hasEsc_eq, any_list] at e; intro p; simp only [Plain, List.all_eq_true, bne_iff_ne] at p; simp only [List.any_eq_true, beq_iff_eq] at e; obtain ⟨x, m, rfl⟩ := e; exact p _ m rfl)
  · rfl

/-- **What the iterator `enumerate(t)` is asked to do, for a text `s`.** `c` is its cell, `i` that of the iterator over the text, `last` the one with the tuple given last. `P q n`: the iterator of the text is at the byte `q`, or has ended (`none`), and
`n` turns were given. `quick` is the only law on what C does at each turn (`iterStep`): either it gives nothing and changes nothing that is told, and the way in Lean follows; or it gives what that way gives. The others say of the cells what `Walk` says of
those of a dict. Nothing is said of who holds the tuple given last: a tuple is a value, and what is given is the same whether C writes the new items over those of the last one, or makes a tuple. -/
structure Counted (c i : U) (name : String) (last : Cell (Array Value)) (s : String) (P : Option Nat → Nat → World → Prop) : Prop where
  quiet : ∀ q n w, P q n w → (attending w).val = false
  quiet_keeps : ∀ q n, Keeps (P q n) attending
  room : ∀ q n w, P q n w → (stackLow w).val = false
  room_keeps : ∀ q n, Keeps (P q n) stackLow
  quick : ∀ k w, P (some k) k w → (iterStep c w).val = .unbound ∧ P (some k) k (after (iterStep c) w) ∨
    ∃ h : k < s.toList.length, (iterStep c w).val = .tuple #[.int k, mkText (String.singleton s.toList[k])] ∧ P (some (k + 1)) (k + 1) (after (iterStep c) w)
  outer : ∀ q n w, P q n w → ((c.ref Iter).get w).val = .enum (.iter name i) n last
  inner : ∀ k n w, P (some k) n w → ((i.ref Iter).get w).val = .str s ⟨k⟩  -- one form: an iterator
  moves : ∀ k, k < s.toList.length → Leads (P (some k) k) ((i.ref Iter).set (.str s ⟨k + 1⟩)) (P (some (k + 1)) k)  -- one form: an iterator
  counts : ∀ k, k < s.toList.length → Leads (P (some (k + 1)) k) ((c.ref Iter).set (.enum (.iter name i) (k + 1) last)) (P (some (k + 1)) (k + 1))
  finish : Leads (P (some s.toList.length) s.toList.length) ((i.ref Iter).set .done) (P none s.toList.length)
  lends : ∀ k, k < s.toList.length → Keeps (P (some (k + 1)) (k + 1)) (lend last 2)
  puts : ∀ k (lt : k < s.toList.length), Keeps (P (some (k + 1)) (k + 1)) (last.set #[.int k, mkText (String.singleton s.toList[k])])

section
variable {c i : U} {name name' : String} {last : Cell (Array Value)} {s : String} {P : Option Nat → Nat → World → Prop}

/-- What `lend` gives has the places that were asked for, whoever holds the tuple given last. -/
theorem lend_size (last : Cell (Array Value)) (n : Nat) (w : World) : (lend last n w).val.1.size = n := by
  have bind_ {α β : Type} (x : BaseIO α) (f : α → BaseIO β) (w : World) : (x >>= f) w = f (x w).val (x w).state := by with_unfolding_all rfl
  have pure_ {α : Type} (a : α) (w : World) : ((pure a : BaseIO α) w).val = a := by with_unfolding_all rfl
  unfold lend
  simp only [bind_]
  split
  · simp [pure_]
  · next same =>
    simp only [bind_]
    split
    · simpa [pure_] using same
    · simp [bind_, pure_]
theorem pair_size {a : Array Value} (h : a.size = 2) (x y : Value) : (a.set! 0 x).set! 1 y = #[x, y] := by
  apply Array.ext
  · simpa using h
  · intro k lt _
    have : k < 2 := by simpa [h] using lt
    rcases k with _ | _ | k
    · simp [h]
    · simp
    · omega

/-- The iterator of the text, in Lean. -/
theorem more_text (h : Counted c i name last s P) (ascii : Ascii s.toList) (k : Nat) (le : k ≤ s.toList.length) (w : World) (pw : P (some k) k w) :
    if lt : k < s.toList.length then ∃ t, view (iterMore (.iter name i) i) w = .ok (some (mkText (String.singleton s.toList[k]))) t ∧ P (some (k + 1)) k t
    else ∃ t, view (iterMore (.iter name i) i) w = .ok none t ∧ P none k t := by
  have p1 := get_keeps (i.ref Iter) (P (some k) k) w pw
  have size := ascii.length
  split
  · next lt =>
    have un := Ascii.plain (ascii _ (List.getElem_mem lt))
    refine ⟨_, ?_, h.moves k lt _ p1⟩
    rw [iterMore.eq_def]
    have lt' : (⟨k⟩ : String.Pos.Raw).byteIdx < s.utf8ByteSize := by rw [size]; exact lt
    simp only [view_bind, view_lift (i.ref Iter).get, h.inner k k w pw, End.next, lt', ↓reduceIte, ascii.get lt, ascii.next lt, un, ↓reduceDIte, view_lift ((i.ref Iter).set _), view_pure, mkText_one un]
  · next ge =>
    have e : k = s.toList.length := by omega
    refine ⟨_, ?_, by have f := h.finish (after (i.ref Iter).get w); rw [← e] at f; exact f p1⟩
    rw [iterMore.eq_def]
    have ge' : ¬ (⟨k⟩ : String.Pos.Raw).byteIdx < s.utf8ByteSize := by rw [size]; exact ge
    simp only [view_bind, view_lift (i.ref Iter).get, h.inner k k w pw, End.next, ge', ↓reduceIte, view_lift ((i.ref Iter).set _), view_pure]

theorem calm_left (h : Counted c i name last s P) (q : Option Nat) (n : Nat) (w : World) (pw : P q n w) : view memoryLeft w = .ok () (after attending w) := by
  simp only [memoryLeft, view_bind, says_of attending _ _ (h.quiet q n w pw), End.next, Bool.false_eq_true, ↓reduceIte, view_pure]

/-- And `enumerate`, in Lean: it numbers the items, whether or not the program holds the tuple given last. -/
theorem more_counted (h : Counted c i name last s P) (ascii : Ascii s.toList) (k : Nat) (le : k ≤ s.toList.length) (w : World) (pw : P (some k) k w) :
    if lt : k < s.toList.length then ∃ t, view (iterMore (.iter name' c) c) w = .ok (some (.tuple #[.int k, mkText (String.singleton s.toList[k])])) t ∧ P (some (k + 1)) (k + 1) t
    else ∃ t, view (iterMore (.iter name' c) c) w = .ok none t ∧ P none k t := by
  have p1 := get_keeps (c.ref Iter) (P (some k) k) w pw
  have low := says_of stackLow _ _ (h.room _ _ _ p1)
  have p2 := h.room_keeps _ _ _ p1
  have calm := calm_left h _ _ _ p2
  have p3 := h.quiet_keeps _ _ _ p2
  have inner := more_text h ascii k le _ p3
  split at inner
  · next lt =>
    obtain ⟨t, run, pt⟩ := inner
    have p4 := get_keeps (c.ref Iter) (P (some (k + 1)) k) t pt
    have p5 := h.counts _ lt _ p4
    have p6 := h.lends _ lt _ p5
    have two := lend_size last 2 (after ((c.ref Iter).set (.enum (.iter name i) (k + 1) last)) (after (c.ref Iter).get t))
    rw [dite_eq_left lt]
    by_cases mine : (lend last 2 (after ((c.ref Iter).set (.enum (.iter name i) (k + 1) last)) (after (c.ref Iter).get t))).val.2 = true
    · refine ⟨_, ?_, h.puts _ lt _ p6⟩
      rw [iterMore.eq_def]
      simp only [view_bind, view_lift (c.ref Iter).get, h.outer _ _ w pw, End.next, askRoom, low, Bool.false_eq_true, ↓reduceIte, view_pure, innerNext?.eq_def, calm, run, h.outer _ _ t pt, view_lift ((c.ref Iter).set _), view_lift (lend last 2), mine, pair_size two, view_lift (last.set _)]
    · refine ⟨_, ?_, p6⟩
      rw [iterMore.eq_def]
      simp only [view_bind, view_lift (c.ref Iter).get, h.outer _ _ w pw, End.next, askRoom, low, Bool.false_eq_true, ↓reduceIte, view_pure, innerNext?.eq_def, calm, run, h.outer _ _ t pt, view_lift ((c.ref Iter).set _), view_lift (lend last 2), mine, pair_size two]
  · next ge =>
    obtain ⟨t, run, pt⟩ := inner
    rw [dite_eq_right ge]
    refine ⟨t, ?_, pt⟩
    rw [iterMore.eq_def]
    simp only [view_bind, view_lift (c.ref Iter).get, h.outer _ _ w pw, End.next, askRoom, low, Bool.false_eq_true, ↓reduceIte, view_pure, innerNext?.eq_def, calm, run]

/-- **The next item**, by either way, that of C and that of Lean: the number and the character. -/
theorem does_next_counted (h : Counted c i name last s P) (ascii : Ascii s.toList) {k : Nat} (lt : k < s.toList.length) :
    Does (P (some k) k) (nextV (.iter name' c)) (.tuple #[.int k, mkText (String.singleton s.toList[k])]) (P (some (k + 1)) (k + 1)) := by
  intro w pw
  rcases h.quick k w pw with ⟨none_, stay⟩ | ⟨lt', gives, moved⟩
  · have calm := calm_left h _ _ _ stay
    have more := more_counted (name' := name') h ascii k (Nat.le_of_lt lt) _ (h.quiet_keeps _ _ _ stay)
    rw [dite_eq_left lt] at more; obtain ⟨t, run, pt⟩ := more
    refine ⟨t, ?_, pt⟩
    unfold nextV nextLast
    rw [nextMore.eq_def]
    simp only [view_bind, view_lift (iterStep c), none_, End.next, view_try, calm, run, view_pure]
  · refine ⟨_, ?_, moved⟩
    unfold nextV
    simp only [view_bind, view_lift (iterStep c), gives, End.next, view_pure]
/-- **The end**, after the last character. -/
theorem does_next_counted_over (h : Counted c i name last s P) (ascii : Ascii s.toList) : Does (P (some s.toList.length) s.toList.length) (nextV (.iter name' c)) .unbound (P none s.toList.length) := by
  intro w pw
  rcases h.quick _ w pw with ⟨none_, stay⟩ | ⟨lt', -, -⟩
  · have calm := calm_left h _ _ _ stay
    have more := more_counted (name' := name') h ascii _ (Nat.le_refl _) _ (h.quiet_keeps _ _ _ stay)
    rw [dite_eq_right (Nat.lt_irrefl _)] at more; obtain ⟨t, run, pt⟩ := more
    refine ⟨t, ?_, pt⟩
    unfold nextV nextLast
    rw [nextMore.eq_def]
    simp only [view_bind, view_lift (iterStep c), none_, End.next, view_try, calm, run, view_pure]
  · exact absurd lt' (Nat.lt_irrefl _)
end

/-- **`for g in enumerate(s)`** for an ASCII text `s`, whose iterator is there. `P k q n`: after `k` turns of the body, with the iterator as `Counted` says; `J k`: the target has the number `k` and the character `k`. The loop gives all the characters
in their order, or ends with an outcome of which `Q` is true, that of the body. -/
theorem counted_rule {fr : Frame} {p : Nat} {g : T} {body : Block} {c i : U} {name name' : String} {last : Cell (Array Value)} {s : String} (Q : End Flow → Prop) {P : Nat → Option Nat → Nat → World → Prop} {J : Nat → World → Prop}
    (laws : ∀ k, Counted c i name last s (P k)) (ascii : Ascii s.toList) (still : ∀ k q n, Still fr (P k q n))
    (bind : ∀ k (lt : k < s.toList.length), Does (P k (some (k + 1)) (k + 1)) (assign fr g (.tuple #[.int k, mkText (String.singleton s.toList[k])])) () (J k))
    (turn : ∀ k, k < s.toList.length → ∀ w, J k w →
      (∃ f t, view (execFrom fr body 0) w = .ok f t ∧ (f = .next ∨ f = .cont) ∧ P (k + 1) (some (k + 1)) (k + 1) t) ∨ (∃ r, view (execFrom fr body 0) w = r ∧ Stops r ∧ Q r))
    (w : World) (pw : P 0 (some 0) 0 w) :
    (∃ u, view (forLoop fr p g body (.iter name' c)) w = .ok .next u ∧ P s.toList.length none s.toList.length u) ∨ Q (view (forLoop fr p g body (.iter name' c)) w) := by
  let N (k : Nat) (v : Value) (w : World) : Prop := ∃ lt : k < s.toList.length, v = .tuple #[.int k, mkText (String.singleton s.toList[k])] ∧ P k (some (k + 1)) (k + 1) w
  refine each_rule_any Q (n := s.toList.length) (I := fun k => P k (some k) k) (J := J) (N := N) (E := P s.toList.length none s.toList.length) (fun k => still k _ _) (fun k v w ⟨_, _, h⟩ => (still _ _ _).quiet w h)
    (fun w h => (still _ _ _).untraced w h) (still _ _ _).untraced_keeps ?_ ?_ turn s.toList.length 0 (by omega) w pw
  · intro k le w h
    by_cases lt : k < s.toList.length
    · obtain ⟨t, run, pt⟩ := does_next_counted (name' := name') (laws k) ascii lt w h
      exact .item _ t run nofun ⟨lt, lt, rfl, pt⟩
    · obtain rfl : k = s.toList.length := by omega
      obtain ⟨t, run, pt⟩ := does_next_counted_over (name' := name') (laws _) ascii w h
      exact .over t run pt
  · rintro k lt v w ⟨lt', rfl, h⟩
    exact bind k lt' _ ((still _ _ _).quiet_keeps w h)

/-- **What is asked of the call `enumerate(s)`**, the whole of it: an iterator as `Counted` tells of it, at the first character. Here it is a law, and not a theorem, for one reason: what `enumerate.__new__` holds (`mkEnum`, `Containers.lean`) is a local
function of an `initialize`, which no theorem can name; that of `range` has a name (`Containers.rangeNew`), and its call is followed (`range_instantiate`). With a name, what is left is the law of three new cells. `Start c`: the iterator is the cell `c`. -/
def Begins (enum : Value) (s : String) (A : World → Prop) (Start : U → World → Prop) : Prop := ∀ w, A w → ∃ c t, view (callAny enum #[mkText s] #[]) w = .ok (.iter "enumerate" c) t ∧ Start c t

/-- **`for g in e: body else: orelse`** where `e` gives an iterator, which one being known when the program runs, as `enumerate(s)` does: `iter` of it is itself. -/
theorem does_for_iter {fr : Frame} {A C D : World → Prop} {B : String → U → World → Prop} {p : Nat} {g : T} {it : E} {body orelse : Block} {f : Flow} (plain_ : onlyStarred it = false)
    (iter : ∀ w, A w → ∃ name c t, view (eval fr it) w = .ok (.iter name c) t ∧ B name c t) (place : ∀ name c, Keeps (B name c) (setPos p))
    (loop : ∀ name c w, B name c w → ∃ u, view (forLoop fr p g body (.iter name c)) w = .ok .next u ∧ C u) (last : Does C (execFrom fr orelse 0) f D) :
    Does A (execB fr (.for_ p g it body orelse)) f D := by
  intro w aw; obtain ⟨name, c, t1, one, b1⟩ := iter w aw; obtain ⟨u, two, cu⟩ := loop _ _ _ (place _ _ _ b1); obtain ⟨z, three, dz⟩ := last u cu
  refine ⟨z, ?_, dz⟩
  have made (w : World) : view (getIter (.iter name c)) w = .ok (.iter name c) w := by
    unfold getIter
    rw [iterOpt.eq_def]
    simp only [view_bind, view_pure, End.next]
  rw [execB.eq_def]
  simp only [view_bind, one, End.next, view_lift (setPos p), plain_, Bool.false_eq_true, ↓reduceIte, made, two, three]

-- ------------------------------------------------------------
-- `int(d)` for a digit
-- ------------------------------------------------------------

/-- **What is asked of the three functions behind `plainNat?`** (`digitsPrim`, `chunkPrim`, which are C, and `decNat`, which is `partial`): one digit is read as its number. -/
def Digits : Prop := ∀ d : Char, d.isDigit = true → plainNat? (String.singleton d) = some (d.toNat - 48)

/-- **What is read of the class `int`**, `c`, in the worlds of `P`. `noStr`, `noType`, `noBool`: the address of `int` is none of those of `str`, `type` and `bool`. -/
structure IntClass (c : U) (cd : ClassData) (P : World → Prop) : Prop where
  is : intT = .cls c
  noStr : isCls (.cls c) strT = false
  noType : isCls (.cls c) typeT = false
  noBool : isCls (.cls c) boolT = false
  meta_ : cd.mcls = .unbound
  native : cd.native = false
  cls : ∀ w, P w → (rdCls c w).val = cd
  cls_keeps : Keeps P (rdCls c)

theorem digit_bounds {d : Char} (h : d.isDigit = true) : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩
/-- The short way is the one that runs: neither `int.__new__` nor the reader of numbers (`intParse`) does. -/
theorem int_quick {c : U} (D : Digits) (is : intT = .cls c) (noStr : isCls (.cls c) strT = false) {d : Char} (h : d.isDigit = true) :
    convQuick (.cls c) (mkText (String.singleton d)) = some (.int (d.toNat - 48 : Nat)) := by
  have b := digit_bounds h
  rw [mkText_one (Ascii.plain (by omega))]
  have size : (String.singleton d).utf8ByteSize ≤ 18 := by rw [String.utf8ByteSize_singleton]; have := Char.utf8Size_le_four d; omega
  have self : isCls (.cls c) intT = true := by rw [is]; simp [isCls]
  simp only [convQuick, noStr, self, size, D d h, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem int_any {c : U} {cd : ClassData} {P : World → Prop} (D : Digits) (h : IntClass c cd P) {d : Char} (digit : d.isDigit = true) :
    Does P (callAny (.cls c) #[mkText (String.singleton d)] #[]) (.int (d.toNat - 48 : Nat)) P := by
  have cls : Does P (liftM (rdCls c)) cd P := does_read h.cls h.cls_keeps
  unfold callAny
  simp [-bind_pure_comp]
  refine does_bind cls ?_
  simp [h.meta_, h.noType, callAny.make, -bind_pure_comp]
  refine does_bind cls ?_
  simp [h.native, -bind_pure_comp]
  unfold instantiate instantiate.ofOne
  simp [int_quick D h.is h.noStr digit, -bind_pure_comp]
  exact does_pure _

/-- **`int(e)`** where `e` gives one ASCII digit, from the name to the number. -/
theorem does_int {fr : Frame} {A P : World → Prop} {p : Nat} {f x : E} {c : U} {cd : ClassData} (D : Digits) (h : IntClass c cd P) (calls : Calls fr P) {d : Char} (digit : d.isDigit = true)
    (fn : Does A (quick evalB fr f) (.cls c) P) (arg : Does P (quick evalB fr x) (mkText (String.singleton d)) P) : Does A (eval fr (.call p f #[x])) (.int (d.toNat - 48 : Nat)) P := by
  rw [eval.eq_1, evalB.eq_def]
  simp only
  refine does_bind fn ?_
  simp [h.noType, h.noBool, -bind_pure_comp]
  refine does_bind (does_read (calls.empty _ _) (calls.empty_keeps _ _)) ?_
  rw [callArgs.eq_1]
  refine does_bind (a := #[mkText (String.singleton d)]) (B := P) ?_ ?_
  · intro w pw; obtain ⟨t, one, pt⟩ := arg w pw
    exact ⟨t, by rw [args_ok (l := [x]) (.cons one (.nil _)) 0 #[] rfl]; rfl, pt⟩
  refine does_bind (a := ()) (B := P) (fun w pw => ⟨_, view_lift (setPos p) w, calls.pos_keeps p w pw⟩) ?_
  rw [callV.eq_def]
  refine does_bind (does_read calls.quiet calls.quiet_keeps) ?_
  simp [-bind_pure_comp]
  refine does_bind (does_read calls.room calls.room_keeps) ?_
  simp [-bind_pure_comp]
  exact int_any D h digit

-- ------------------------------------------------------------
-- `s[-2::-1]`
-- ------------------------------------------------------------

/-- **What is asked of the two functions in C behind a slice with a step** (`pickPrim`, `latin1Prim`), for a text of ASCII characters: the bytes from `k` back to the first are the characters, in the other order. -/
def Backward : Prop := ∀ (s : String) (k : Nat), Ascii s.toList → Ref.Fits s → k < s.toList.length → latin1 (pickBytes s.toUTF8 k (-1) (k + 1)) = String.ofList (s.toList.take (k + 1)).reverse

theorem Ascii.take {l : List Char} (h : Ascii l) (k : Nat) : Ascii (l.take k) := fun c m => h c (List.mem_of_mem_take m)
theorem Ascii.reverse {l : List Char} (h : Ascii l) : Ascii l.reverse := fun c m => h c (List.mem_reverse.1 m)
theorem Ascii.text {s : String} (h : Ascii s.toList) : ∃ p : Plain s, mkText s = .text ⟨s, p⟩ := by  -- one form: an ASCII text
  have p : Plain s := by simp only [Plain, List.all_eq_true, bne_iff_ne]; exact fun c m => Ascii.plain (h c m)
  refine ⟨p, ?_⟩
  unfold mkText; split
  · next e => rw [hasEsc_eq, any_list] at e; simp only [List.any_eq_true, beq_iff_eq] at e; obtain ⟨x, m, rfl⟩ := e; exact absurd rfl (Ascii.plain (h _ m))
  · rfl

private theorem bind_ {α β : Type} (x : BaseIO α) (f : α → BaseIO β) (w : World) : (x >>= f) w = f (x w).val (x w).state := by with_unfolding_all rfl
private theorem pure_ {α : Type} (a : α) (w : World) : (pure a : BaseIO α) w = ⟨a, w⟩ := by with_unfolding_all rfl

/-- A part of an ASCII text is cut without touching anything. -/
theorem cut_state {s : String} (h : Ascii s.toList) (lo hi : Nat) (w : World) : (strCut s lo hi w).state = w := by
  unfold strCut
  split
  · rfl
  · simp only [bind_, offsetOf, offsetPast, h.fits, ↓reduceDIte, pure_]
theorem part_front (s : String) (k : Nat) : Ref.part s 0 k = String.ofList (s.toList.take k) := by simp [Ref.part]

/-- The characters from `k` back to the first. -/
theorem slice_back (B : Backward) {s : String} (h : Ascii s.toList) (fits : Ref.Fits s) {k : Nat} (lt : k < s.toList.length) (w : World) :
    strSlice s (k, -1, k + 1) w = ⟨String.ofList (s.toList.take (k + 1)).reverse, w⟩ := by
  have cut := (strCut s 0 (k + 1) w).val.2 fits (by rw [← String.length_toList]; omega)
  have st := cut_state h 0 (k + 1) w
  have last : (k : Int) + -1 * ((k + 1 - 1 : Nat) : Int) = 0 := by omega
  have low : min (k : Int) 0 = 0 := by omega
  have high : (max (k : Int) 0).toNat + 1 = k + 1 := by omega
  have len : (String.ofList (s.toList.take (k + 1))).toList = s.toList.take (k + 1) := String.toList_ofList
  have some_ : ((k + 1 : Nat) == 0) = false := rfl
  have step' : ((-1 : Int) == 1) = false := rfl
  unfold strSlice
  simp only [last, low, high, some_, step', Bool.false_eq_true, ↓reduceIte, Int.sub_zero, beq_self_eq_true, Bool.true_and, Bool.false_and]
  split
  · simp only [bind_, pure_, h.fits, ↓reduceIte, B s k h fits lt]
  · have small : Ref.Fits (String.ofList (s.toList.take (k + 1))) := by
      have a : (String.ofList (s.toList.take (k + 1))).utf8ByteSize ≤ s.utf8ByteSize := by
        rw [Ascii.length (s := String.ofList _) (by rw [len]; exact h.take _), len, h.length]; simp; omega
      unfold Ref.Fits at *; omega
    have same : (strPart s (0 : Int).toNat (k + 1) w) = ⟨String.ofList (s.toList.take (k + 1)), w⟩ := by
      unfold strPart
      simp only [bind_, pure_, Int.toNat_zero, cut, st, part_front]
    simp only [bind_]
    rw [same]
    have b := B (String.ofList (s.toList.take (k + 1))) k (by rw [len]; exact h.take _) small (by rw [len]; simp; omega)
    rw [len, List.take_take, Nat.min_self] at b
    have asc : isAsciiS (String.ofList (s.toList.take (k + 1))) = true := Ascii.fits (by rw [len]; exact h.take _)
    simp only [asc, ↓reduceIte, b, pure_]

/-- `slice(-2, None, -1)` in a text of `n` characters, two at the least. -/
theorem span_back {n : Nat} (two : 2 ≤ n) (w : World) : view (sliceSpan (.int (-2)) .none (.int (-1)) n) w = .ok (((n - 2 : Nat) : Int), -1, n - 2 + 1) w := by
  have a : max (-1 : Int) (min ((n : Int) - 1) (-2 + n)) = ((n - 2 : Nat) : Int) := by omega
  have b : rangeLen ((n - 2 : Nat) : Int) (-1) (-1) = n - 2 + 1 := by simp [rangeLen]
  simp only [sliceSpan, sliceEnds, index?, Value.prim]
  simp [view_pure, a, b, -bind_pure_comp]

/-- **`s[-2::-1]`**: all the characters but the last, from the last of them to the first. For a text of ASCII characters, two at the least, and no more than 256 KiB, below which no room is asked for. -/
theorem view_back (B : Backward) {s : String} (h : Ascii s.toList) (two : 2 ≤ s.toList.length) (few : s.toList.length ≤ 0x40000) (w : World) :
    view (getitem (mkText s) (.slice (.int (-2)) .none (.int (-1)))) w = .ok (mkText (String.ofList s.toList.dropLast.reverse)) w := by
  obtain ⟨p, text⟩ := h.text
  have n : s.length = s.toList.length := String.length_toList.symm
  have all : s.toList.take (s.length - 2 + 1) = s.toList.dropLast := by rw [List.dropLast_eq_take, n]; congr 1; omega
  have span := span_back (n := s.length) (by omega) w
  have small : (s.length - 2 + 1) * 1 ≤ 0x200000 := by omega
  have room : view (sizeOk (s.length - 2 + 1) 1) w = .ok () w := sizeOk_small small w
  have fits : Ref.Fits s := by unfold Ref.Fits; rw [h.length]; rcases USize.size_eq with e | e <;> rw [e] <;> omega
  have back := slice_back B h fits (k := s.length - 2) (by omega) w
  rw [all] at back
  have step (m : Nat) : ((-1 : Int) == 1 && m != 0) = false := rfl
  have spanned : view (copySpan (.int (-2)) .none (.int (-1)) s.length 1) w = .ok (((s.length - 2 : Nat) : Int), -1, s.length - 2 + 1) w := by
    unfold copySpan; rw [view_bind, span]; simp only [End.next]; rw [view_bind, room]; simp only [End.next, view_pure]
  rw [text, getitem.eq_def]
  simp only [view_bind, spanned, End.next, show ¬ s.utf8ByteSize > 0x40000 by rw [h.length]; omega, ↓reduceIte, view_lift, Text.slice, step, Bool.false_eq_true, bind_, pure_, back]

theorem or_bind {α β : Type} {A B C : World → Prop} {x : M α} {k : α → M β} {a : α} {b : β} (one : OrMemory A x a B) (two : OrMemory B (k a) b C) (less : ∀ w, B w → C w := by exact fun _ h => h) : OrMemory A (x >>= k) b C := by
  intro w aw
  rcases one w aw with ⟨t, run, bt⟩ | ⟨u, t, bu, stop, run⟩
  · rcases two t bt with ⟨z, more, cz⟩ | ⟨u, z, cu, stop, more⟩
    · exact .inl ⟨z, by simp only [view_bind, run, End.next, more], cz⟩
    · exact .inr ⟨u, z, cu, stop, by simp only [view_bind, run, End.next, more]⟩
  · exact .inr ⟨u, t, less u bu, stop, by simp only [view_bind, run, End.next]⟩
/-- **`s[-2::-1]` for an ASCII text of any length that fits in memory** (`Ref.Fits`: its bytes and the last one have a `USize`, so that the C can count them): the same text, or `MemoryError`, since the interpreter asks if there is room before it copies. No law of `tryRoom` but the one of
`KernelText.lean`, that the question leaves what is told. -/
theorem back_or_memory (B : Backward) {P : World → Prop} (asks : ∀ n, Keeps P (sizeOk.tryRoom n)) {s : String} (h : Ascii s.toList) (two : 2 ≤ s.toList.length) (fits : Ref.Fits s) :
    OrMemory P (getitem (mkText s) (.slice (.int (-2)) .none (.int (-1)))) (mkText (String.ofList s.toList.dropLast.reverse)) P := by
  intro w pw
  obtain ⟨p, text⟩ := h.text
  have n : s.length = s.toList.length := String.length_toList.symm
  have all : s.toList.take (s.length - 2 + 1) = s.toList.dropLast := by rw [List.dropLast_eq_take, n]; congr 1; omega
  have back (w : World) := slice_back B h fits (k := s.length - 2) (by omega) w
  simp only [all] at back
  have step (m : Nat) : ((-1 : Int) == 1 && m != 0) = false := rfl
  have step' : ((-1 : Int) == 1) = false := rfl
  have spanned : OrMemory P (copySpan (.int (-2)) .none (.int (-1)) s.length 1) (((s.length - 2 : Nat) : Int), -1, s.length - 2 + 1) P := by
    unfold copySpan
    exact or_bind (fun w pw => .inl ⟨w, span_back (n := s.length) (by omega) w, pw⟩) (or_bind (does_sizeOk asks _ 1) fun w pw => .inl ⟨w, view_pure _ w, pw⟩)
  have cut : OrMemory P (liftM (Text.slice ⟨s, p⟩ (((s.length - 2 : Nat) : Int), -1, s.length - 2 + 1)) : M Value) (mkText (String.ofList s.toList.dropLast.reverse)) P := fun w pw =>
    .inl ⟨w, by simp only [view_lift, Text.slice, step, Bool.false_eq_true, ↓reduceIte, bind_, pure_, back], pw⟩
  rw [text, getitem.eq_def]
  simp only
  refine or_bind spanned ?_ (fun _ h => h) w pw
  split
  · refine or_bind (a := ()) (B := P) ?_ cut
    unfold sliceRoom
    simp only [step', Bool.false_eq_true, ↓reduceIte, h.fits]
    exact does_sizeOk asks _ 1
  · exact cut

/-- `o[a:b:c]`: `o`, then the three parts from left to right, then the item. -/
theorem does_sub_slice {fr : Frame} {A B C D E' : World → Prop} {p : Nat} {o a b c : LeanPython.VM.E} {v x y z r : Value} (obj : Does A (quick evalB fr o) v B) (one : Does B (eval fr a) x C) (two : Does C (eval fr b) y D) (three : Does D (eval fr c) z E')
    (place : Keeps E' (setPos p)) (item : Does E' (getitem v (.slice x y z)) r E') : Does A (quick evalB fr (.sub p o (.slice a b c))) r E' := by
  intro w aw
  obtain ⟨t, r0, bt⟩ := obj w aw; obtain ⟨t1, r1, h1⟩ := one t bt; obtain ⟨t2, r2, h2⟩ := two t1 h1; obtain ⟨t3, r3, h3⟩ := three t2 h2
  obtain ⟨u, r4, hu⟩ := item _ (place _ h3)
  refine ⟨u, ?_, hu⟩
  have made : view (quick evalB fr (.slice a b c)) t = .ok (.slice x y z) t3 := by
    show view (evalB fr _) t = _
    rw [evalB.eq_def]; simp only; rw [evalRare.eq_def]
    simp only [view_bind, r1, r2, r3, End.next, view_pure]
  show view (evalB fr _) w = _
  rw [evalB.eq_def]
  simp only [view_bind, r0, made, End.next, view_lift (setPos p), r4]
end LeanPython.VM.Kernel
