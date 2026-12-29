/- `mixed(xs, d, gate)`, whole: a loop over a list of integers, a write in a list that a dict holds, a property that writes in the same list or in another one, or raises, and what the program
sees after it. After `KernelAttr.lean`; nothing of the program imports this file. `docs/kernel.md` says what the theorems rest on. -/
import LeanPython.VM.KernelAttr
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp CmpOp)

-- ------------------------------------------------------------
-- `while`, targets in a row, `x is y`, a tuple, `d[k]`
-- ------------------------------------------------------------

section
variable {fr : Frame} {A B C : World → Prop}

/-- **The rule of `while`**, for a loop that makes `n` turns: `I k` is true before the turn `k`, where the condition is `k < n`. It ends: by induction on the turns that are left. -/
theorem while_rule {p n : Nat} {c : E} {body orelse : Block} {f : Flow} {I : Nat → World → Prop} (steady : ∀ k, k ≤ n → Still fr (I k))
    (test : ∀ k, k ≤ n → Does (I k) (evalCond fr c) (decide (k < n)) (I k)) (turn : ∀ k, k < n → Does (I k) (execFrom fr body 0) .next (I (k + 1)))
    (last : Does (I n) (execFrom fr orelse 0) f B) : ∀ m k, k + m = n → Does (I k) (whileLoop fr p c body orelse) f B := by
  intro m
  induction m with
  | zero =>
    intro k e w iw
    obtain rfl : k = n := by omega
    obtain ⟨t, one, it⟩ := test k (Nat.le_refl _) w iw
    obtain ⟨u, two, bu⟩ := last _ ((steady k (Nat.le_refl _)).quiet_keeps _ it)
    refine ⟨u, ?_, bu⟩
    rw [whileLoop.eq_def]
    simp only [view_bind, one, End.next, says_of attending _ _ ((steady k (Nat.le_refl _)).quiet _ it), Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, two]
  | succ m ih =>
    intro k e w iw
    have s0 := steady k (by omega)
    have s1 := steady (k + 1) (by omega)
    obtain ⟨t, one, it⟩ := test k (by omega) w iw
    obtain ⟨u, two, iu⟩ := turn k (by omega) _ (s0.quiet_keeps _ it)
    obtain ⟨z, rest, bz⟩ := ih (k + 1) (by omega) _ (s1.pos_keeps p _ (s1.quiet_keeps _ iu))
    refine ⟨z, ?_, bz⟩
    rw [whileLoop.eq_def]
    simp only [view_bind, one, End.next, says_of attending _ _ (s0.quiet _ it), show k < n by omega, decide_true, Bool.false_eq_true, ↓reduceIte, two,
      says_of attending _ _ (s1.quiet _ iu), view_lift (setPos p), rest]
/-- The statement `while c: body else: orelse`. -/
theorem does_while {c : E} {body orelse : Block} {f : Flow} (place : Keeps A curPos.get) (loop : ∀ p, Does A (whileLoop fr p c body orelse) f B) :
    Does A (execB fr (.loop c body orelse)) f B := by
  intro w aw
  obtain ⟨t, run, bt⟩ := loop (curPos.get w).val _ (place w aw)
  refine ⟨t, ?_, bt⟩
  rw [execB.eq_def]
  simp only [view_bind, view_lift curPos.get, End.next, run]

/-- `v, u = x, y` for two constants, which the compiler makes one: the first is written first. -/
theorem does_assign_two {p i j : Nat} {x y : Value} (still : Still fr A) (one : Does A (setLoc fr i x) () B) (two : Does B (setLoc fr j y) () C) :
    Does A (execB fr (.assign #[.seq p #[.loc i, .loc j] none] (.const (.tuple #[x, y])))) .next C := by
  intro w aw
  obtain ⟨t, a, bt⟩ := one _ (still.pos_keeps p _ (still.quiet_keeps _ aw))
  obtain ⟨u, b, cu⟩ := two t bt
  refine ⟨u, ?_, cu⟩
  rw [execB.eq_def]
  simp only [List.size_toArray, List.length_singleton, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero]
  simp only [view_bind, quick_const, End.next, says_of attending _ _ (still.quiet _ aw), Bool.false_eq_true, ↓reduceIte, view_pure]
  rw [assign.eq_def]
  simp only [view_bind, view_lift (setPos p), End.next, unpack]
  simp [view_pure, -bind_pure_comp]
  rw [assignAll.eq_def]
  simp [view_bind, End.next, -bind_pure_comp]
  rw [assign.eq_def]
  simp only [a]
  rw [assignAll.eq_def]
  simp [view_bind, End.next, -bind_pure_comp]
  rw [assign.eq_def]
  simp only [b]
  rw [assignAll.eq_def]
  simp [view_pure]

/-- `x is y`: what the primitives say of the two values. -/
theorem does_is {p : Nat} {a b : E} {x y : Value} {t : Bool} (left : Does A (quick evalB fr a) x B) (right : Does B (quick evalB fr b) y C) (one : ∀ w, C w → (x.is y w).val = t)
    (keeps : Keeps C (x.is y)) : Does A (quick evalB fr (.cmp p a #[(.is_, b)])) (.bool t) C := by
  intro w aw; obtain ⟨u, r1, bu⟩ := left w aw; obtain ⟨z, r2, cz⟩ := right u bu
  refine ⟨_, ?_, keeps z cz⟩
  show view (evalB fr (.cmp p a #[(.is_, b)])) w = _
  rw [evalB.eq_def]
  simp only [List.size_toArray, List.length_singleton, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero]
  simp only [view_bind, r1, r2, End.next, says_of (x.is y) z t (one z cz), view_pure]
  cases t <;> rfl

/-- `(a, b)`: one after the other. -/
theorem does_two {a b : E} {x y : Value} (plain : ∀ p e, a ≠ .star p e) (plain' : ∀ p e, b ≠ .star p e) (one : Does A (eval fr a) x B) (two : Does B (eval fr b) y C) :
    Does A (quick evalB fr (.tuple #[a, b])) (.tuple #[x, y]) C := by
  intro w aw; obtain ⟨u, r1, bu⟩ := one w aw; obtain ⟨z, r2, cz⟩ := two u bu
  refine ⟨z, ?_, cz⟩
  show view (evalB fr (.tuple #[a, b])) w = _
  rw [evalB.eq_def]
  simp only
  rw [evalStar.eq_def]
  simp only [List.size_toArray, List.length_cons, List.length_nil, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  simp only [view_bind, r1, r2, view_pure, End.next]
  rfl

/-- `v = e` where `e` raises: nothing is written. -/
theorem raised_assign {i : Nat} {e : E} {X : Value → World → Prop} (other : ∀ p op a b, e ≠ .bin p op a b) (val : Raised A (quick evalB fr e) X) : Raised A (execB fr (.assign #[.loc i] e)) X := by
  intro w aw; obtain ⟨t, run, bt⟩ := val w aw
  refine ⟨t, ?_, bt⟩
  rw [execB.eq_def]
  cases e <;> first | exact absurd rfl (other _ _ _ _) | simp [view_bind, run, End.next, -bind_pure_comp]

/-- `d[k]`, in a program, for a key that is there. -/
theorem does_sub {p : Nat} {o i : E} {r : U} {T : Dict → Prop} {Fit Easy : Value → Prop} {D : Dict → World → Prop} {l : Pairs} {k v : Value} (ds : Dicts r T Fit Easy D) (pk : plain k = true)
    (there_ : look l k = some v) (dict : Does A (quick evalB fr o) (.dict r) B) (index : Does B (quick evalB fr i) k (Kept D l)) (pos : ∀ p, Keeps (Kept D l) (setPos p)) :
    Does A (quick evalB fr (.sub p o i)) v (Kept D l) := by
  intro w aw; obtain ⟨t, one, bt⟩ := dict w aw; obtain ⟨u, two, ku⟩ := index t bt
  obtain ⟨z, three, kz⟩ := does_getitem ds pk there_ _ (pos p _ ku)
  exact ⟨z, (sub_eq w t u one two).trans three, kz⟩
end

-- ------------------------------------------------------------
-- `weighted(xs)`
-- ------------------------------------------------------------

/-- What the first `k` turns of the loop add up to: `1 * ns[0] + 2 * ns[1] + …`. -/
def weight (ns : Array Int) : Nat → Int | 0 => 0 | k + 1 => weight ns k + (k + 1) * ns[k]!

/-- Three variables. -/
def three (a b c : Value) : Vars := fun | 0 => a | 1 => b | 2 => c | _ => .unbound

/-- **The body of `weighted`**, for a list `xs` of any integers and of any length:
```
i, acc = 0, 0
while i < len(xs):
    acc += (i + 1) * xs[i]
    i += 1
return acc
```
It **ends**, after one turn for each item, and gives the sum. `K σ`: the worlds where its frame runs, and its variables are `σ`. The list is not written there. -/
theorem weighted_ends {fr : Frame} {Fit : Value → Prop} {K : Vars → World → Prop} {xs : U} {ns : Array Int} {len : Nm} (locals : Locals fr Fit K) (size : fr.code.info.slotNames.size = 3)
    (calls : ∀ σ, Calls fr (K σ)) (length : ∀ σ, Length fr len (K σ)) (holds : ∀ σ w, K σ w → (rdList xs w).val = ns.map Value.int) (holds_keeps : ∀ σ, Keeps (K σ) (rdList xs))
    (turns : ∀ k : Nat, k ≤ ns.size → Fit (.int k)) (sums : ∀ k, k ≤ ns.size → Fit (.int (weight ns k)))
    {p0 p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 b1 b2 : Nat} {nx ni na : String} {l0 l1 l2 : Array Nat} {s0 s1 s2 : Bool} :
    Does (K (three (.list xs) .unbound .unbound)) (bodyFrom fr (.mk #[.assign #[.seq p0 #[.loc 1, .loc 2] none] (.const (.tuple #[.int 0, .int 0])),
      .loop (.cmp p1 (.loc 1 ni q1) #[(.lt, .call p2 (.glob len p3) #[.loc 0 nx q2])])
        (.mk #[.aug (.loc 2) .add (.bin p4 .mult (.bin p5 .add (.loc 1 ni q3) (.const (.int 1))) (.sub p6 (.loc 0 nx q4) (.loc 1 ni q5))) b1,
          .aug (.loc 1) .add (.const (.int 1)) b2] l1 s1) (.mk #[] l2 s2),
      .ret (.loc 2 na q6)] l0 s0) 0) (.int (weight ns ns.size)) (K (three (.list xs) (.int ns.size) (.int (weight ns ns.size)))) := by
  have st (σ) := locals.still σ
  have set1 (a b c v) : (three a b c).set 1 v = three a v c := by funext j; rcases j with _ | _ | _ | j <;> rfl
  have set2 (a b c v) : (three a b c).set 2 v = three a b v := by funext j; rcases j with _ | _ | _ | j <;> rfl
  have get0 (b c : Value) (q : Nat) : Does (K (three (.list xs) b c)) (quick evalB fr (.loc 0 nx q)) (.list xs) (K (three (.list xs) b c)) := does_loc locals (σ := three _ b c) (by omega) nofun
  have get1 (a c : Value) (n : Int) (q : Nat) : Does (K (three a (.int n) c)) (quick evalB fr (.loc 1 ni q)) (.int n) (K (three a (.int n) c)) :=
    does_loc locals (σ := three a (.int n) c) (by omega) nofun
  let I (k : Nat) : World → Prop := K (three (.list xs) (.int k) (.int (weight ns k)))
  have first : Does (K (three (.list xs) .unbound .unbound)) (execB fr (.assign #[.seq p0 #[.loc 1, .loc 2] none] (.const (.tuple #[.int 0, .int 0])))) .next (I 0) := by
    have a := does_setLoc locals (σ := three (.list xs) .unbound .unbound) (i := 1) (.int 0) (by omega) rfl (by simpa using turns 0 (Nat.zero_le _))
    have b := does_setLoc locals (σ := three (.list xs) (.int 0) .unbound) (i := 2) (.int 0) (by omega) rfl (by simpa [weight] using sums 0 (Nat.zero_le _))
    rw [set1] at a; rw [set2] at b
    exact does_assign_two (st _) a b
  have test (k : Nat) (_ : k ≤ ns.size) : Does (I k) (evalCond fr (.cmp p1 (.loc 1 ni q1) #[(.lt, .call p2 (.glob len p3) #[.loc 0 nx q2])])) (decide (k < ns.size)) (I k) := by
    obtain ⟨tag, r, general, len_, record, record_keeps⟩ := (length (three (.list xs) (.int k) (.int (weight ns k)))).named
    have := does_cmp (p := p1) (op := .lt) rfl (get1 _ _ k q1) (does_len (p := p2) (does_glob (p := p3) rfl len_) record record_keeps (get0 _ _ q2) (calls _) (holds _) (holds_keeps _))
    simpa [intTest, Array.size_map] using this
  have turn (k : Nat) (h : k < ns.size) : Does (I k) (execFrom fr (.mk #[.aug (.loc 2) .add (.bin p4 .mult (.bin p5 .add (.loc 1 ni q3) (.const (.int 1))) (.sub p6 (.loc 0 nx q4) (.loc 1 ni q5))) b1,
      .aug (.loc 1) .add (.const (.int 1)) b2] l1 s1) 0) .next (I (k + 1)) := by
    have item : Does (I k) (quick evalB fr (.sub p6 (.loc 0 nx q4) (.loc 1 ni q5))) (.int ns[k]!) (I k) :=
      does_item (k := k) (get0 _ _ q4) (get1 _ _ k q5) (fun w kw => by rw [holds _ w kw, Array.getElem?_map, Array.getElem?_eq_getElem h, getElem!_pos ns k h]; rfl) (holds_keeps _)
    have up : Does (I k) (quick evalB fr (.bin p5 .add (.loc 1 ni q3) (.const (.int 1)))) (.int (intArith .add k 1)) (I k) := does_arith rfl (get1 _ _ k q3) (does_const _)
    have product : Does (I k) (quick evalB fr (.bin p4 .mult (.bin p5 .add (.loc 1 ni q3) (.const (.int 1))) (.sub p6 (.loc 0 nx q4) (.loc 1 ni q5)))) (.int ((k + 1) * ns[k]!)) (I k) :=
      does_arith (op := .mult) rfl up item
    have a := does_setInt locals (σ := three (.list xs) (.int k) (.int (weight ns k))) (i := 2) (weight ns (k + 1)) (by omega) rfl (sums _ h)
    have b := does_setInt locals (σ := three (.list xs) (.int k) (.int (weight ns (k + 1)))) (i := 1) (intArith .add k 1) (by omega) rfl (by simpa [intArith] using turns _ h)
    rw [set2] at a; rw [set1] at b
    refine does_step (by simp) (st _) (does_aug locals (by omega) (.inl rfl) rfl product a) (does_step (by simp) (st _) (does_aug locals (by omega) (.inl rfl) rfl (does_const _) ?_) (does_end (by simp)))
    show Does _ _ _ (K (three _ (.int ((k + 1 : Nat) : Int)) _))
    exact b
  refine does_body (by simp) (st _) (fun _ => nofun) first (does_body (by simp) (st _) (fun _ => nofun)
    (does_while (locals.place _) fun p => while_rule (I := I) (fun k _ => st _) test turn (does_end (by simp)) ns.size 0 (by omega)) (does_return (by simp) rfl (st _) (st _) ?_))
  exact does_loc locals (σ := three (.list xs) (.int ns.size) (.int (weight ns ns.size))) (by omega) nofun

/-- `C` is of the worlds where the caller runs. From such a world `g`, called with the list `xs`, opens a frame whose variables are followed by `K`, whose body is the one of `weighted_ends`,
and where the list holds the integers `ns`; after it, the caller has its worlds again. -/
structure Summed (g xs : U) (d0 : Nat) (ns : Array Int) (C : World → Prop) (body : Block) (len : Nm) (fr : Frame) (Fit : Value → Prop) (K : Vars → World → Prop) (R : World → Prop)
    (w : World) : Prop extends Enters g #[.list xs] d0 fr (K (three (.list xs) .unbound .unbound)) (K (three (.list xs) (.int ns.size) (.int (weight ns ns.size)))) R w where
  code : fr.code.body = body
  size : fr.code.info.slotNames.size = 3
  locals : Locals fr Fit K
  calls : ∀ σ, Calls fr (K σ)
  length : ∀ σ, Length fr len (K σ)
  holds : ∀ σ w, K σ w → (rdList xs w).val = ns.map Value.int
  holds_keeps : ∀ σ, Keeps (K σ) (rdList xs)
  turns : ∀ k : Nat, k ≤ ns.size → Fit (.int k)
  sums : ∀ k, k ≤ ns.size → Fit (.int (weight ns k))
  held : ∀ t, K (three (.list xs) (.int ns.size) (.int (weight ns ns.size))) t → R t
  again : ∀ t, Reads depth d0 t → R t → C t

/-- The code of `weighted`. -/
abbrev sumBody (len : Nm) (p0 p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 b1 b2 : Nat) (nx ni na : String) (l0 l1 l2 : Array Nat) (s0 s1 s2 : Bool) : Block :=
  .mk #[.assign #[.seq p0 #[.loc 1, .loc 2] none] (.const (.tuple #[.int 0, .int 0])),
    .loop (.cmp p1 (.loc 1 ni q1) #[(.lt, .call p2 (.glob len p3) #[.loc 0 nx q2])])
      (.mk #[.aug (.loc 2) .add (.bin p4 .mult (.bin p5 .add (.loc 1 ni q3) (.const (.int 1))) (.sub p6 (.loc 0 nx q4) (.loc 1 ni q5))) b1,
        .aug (.loc 1) .add (.const (.int 1)) b2] l1 s1) (.mk #[] l2 s2),
    .ret (.loc 2 na q6)] l0 s0

/-- **The call of `weighted`** with the list alone: the sum, and the caller has its worlds as they were. -/
theorem weighted_call {g xs : U} {d0 : Nat} {ns : Array Int} {C : World → Prop} {len : Nm} {p0 p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 b1 b2 : Nat} {nx ni na : String} {l0 l1 l2 : Array Nat}
    {s0 s1 s2 : Bool} (taken : Waits) (written : Depths d0)
    (summed : ∀ w, C w → ∃ fr Fit K R, Summed g xs d0 ns C (sumBody len p0 p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 b1 b2 nx ni na l0 l1 l2 s0 s1 s2) len fr Fit K R w) :
    Does C (callFunc g #[.list xs] #[]) (.int (weight ns ns.size)) C := by
  refine ends_each (o := .ok (Value.int (weight ns ns.size))) fun w cw => ?_
  obtain ⟨fr, Fit, K, R, h⟩ := summed w cw
  refine (ends_enter (o := .ok (Value.int (weight ns ns.size))) h.toEnters taken written (fun _ => nofun) ?_ h.held).then_ fun u hu => h.again u hu.1 hu.2
  rw [h.code]
  exact weighted_ends h.locals h.size h.calls h.length h.holds h.holds_keeps h.turns h.sums

-- ------------------------------------------------------------
-- What the lists hold
-- ------------------------------------------------------------

/-- What each list holds: one name, one content. Two names of one list are one name here, so that a write by the one is seen by the other, whatever names are the same. -/
abbrev Heap := U → Array Value
open Classical in
noncomputable def Heap.at (h : Heap) (r : U) (m : Array Value) : Heap := fun u => if u = r then m else h u
/-- After `r.append(v)`. -/
noncomputable def Heap.grow (h : Heap) (r : U) (v : Value) : Heap := h.at r ((h r).push v)
theorem Heap.at_same (h : Heap) (r : U) (m : Array Value) : (h.at r m) r = m := ite_eq_left rfl
theorem Heap.at_other (h : Heap) {r u : U} (m : Array Value) (ne : u ≠ r) : (h.at r m) u = h u := ite_eq_right ne
theorem Heap.at_self (h : Heap) (r : U) : h.at r (h r) = h := by
  funext u; by_cases e : u = r
  · rw [e, Heap.at_same]
  · exact Heap.at_other h _ e
theorem Heap.at_at (h : Heap) (r : U) (m n : Array Value) : (h.at r m).at r n = h.at r n := by
  funext u; by_cases e : u = r
  · rw [e, Heap.at_same, Heap.at_same]
  · rw [Heap.at_other _ _ e, Heap.at_other _ _ e, Heap.at_other _ _ e]

-- ------------------------------------------------------------
-- `mixed(xs, d, gate)`
-- ------------------------------------------------------------

/-- `xs`, `d`, `gate`, `total`, `y`. -/
def five (a b c d e : Value) : Vars := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => .unbound

/-- `D σ l h e`: the frame `fr` of `mixed` runs, and its variables are `σ`; the attributes of the instance `.obj (.cls c) d p` are `l`; the lists hold `h`; the cell `dd` holds the dict `e`.
`M σ l h` is said for `e` with the pairs `items`. The program writes in the lists and in its variables only: `Known` are the lists that it knows, `Put` the values that it may put in them.
`same`: a list that is passed on is the same object (`Value.is`), which the compiler of Lean has to keep. -/
structure Mixes (fr : Frame) (c d dd : U) (p : Value) (items : Pairs) (Known : U → Prop) (T : Dict → Prop) (Fit Easy Put Var : Value → Prop) (len wn : Nm) (wf : U)
    (D : Vars → Pairs → Heap → Dict → World → Prop) : Prop where
  size : fr.code.info.slotNames.size = 5
  locals : ∀ l h, Locals fr Var fun σ => Kept (D σ l h) items
  calls : ∀ σ l h, Calls fr (Kept (D σ l h) items)
  dict : ∀ σ l h, Dicts dd T Fit Easy (D σ l h)
  grows : ∀ σ l (h : Heap) r, Known r → Grows fr r Put fun m => Kept (D σ l (h.at r m)) items
  holds : ∀ σ l (h : Heap) r w, Known r → Kept (D σ l h) items w → (rdList r w).val = h r
  holds_keeps : ∀ σ l h r, Keeps (Kept (D σ l h) items) (rdList r)
  length : ∀ σ l h, Length fr len (Kept (D σ l h) items)
  target : ∀ σ l h, Named fr wn (.func wf) (Kept (D σ l h) items)
  same : ∀ σ l h r w, Known r → Kept (D σ l h) items w → ((Value.list r).is (.list r) w).val = true
  same_keeps : ∀ σ l h r s, Keeps (Kept (D σ l h) items) ((Value.list r).is (.list s))

/-- What the program reads of `gate.value`: the class has a property by this name, with the getter `g`, and the instance has nothing by it. -/
structure Reader (c d : U) (p : Value) (n : Nm) (g : U) (P : World → Prop) : Prop where
  prop : Property c n g P
  hands : Hands P
  own : ∀ w, P w → (ownStr (.obj (.cls c) d p) n.h n.s w).val = .unbound
  own_keeps : Keeps P (ownStr (.obj (.cls c) d p) n.h n.s)

/-- The code of `mixed`. -/
abbrev mixedBody (wn app n len : Nm) (ka kb : Value) (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q1 q2 q3 q4 q5 q6 q7 : Nat) (nx nd ng nt ny : String) (lines : Array Nat) (susp : Bool) : Block :=
  .mk #[.assign #[.loc 3] (.call p1 (.glob wn p2) #[.loc 0 nx q1]),
    .expr (.meth p3 p4 (.sub p5 (.loc 1 nd q2) (.const ka)) app #[.loc 3 nt q3]),
    .assign #[.loc 4] (.attr p6 (.loc 2 ng q4) n),
    .ret (.tuple #[.call p7 (.glob len p8) #[.sub p9 (.loc 1 nd q5) (.const kb)], .cmp p10 (.loc 4 ny q6) #[(.is_, .sub p11 (.loc 1 nd q7) (.const kb))]])] lines susp

open Classical in
/-- What `mixed` gives, from what the property gives: the length of the list `b` at the end, and whether the property gave this very list; nothing if the property raises. -/
noncomputable def outcome (h : Heap) (b : U) : Option U → Option Value
  | some y => some (.tuple #[.int (h b).size, .bool (decide (y = b))])
  | none => none

section
variable {fr : Frame} {c d dd g wf xs a b : U} {p : Value} {items l l' : Pairs} {Known : U → Prop} {T : Dict → Prop} {Fit Easy Put Var : Value → Prop} {len wn app n : Nm}
  {D : Vars → Pairs → Heap → Dict → World → Prop} {h h' : Heap} {s : Int} {o : Option U} {ka kb : Value} {X : Value → World → Prop}

open Classical in
/-- `y is b` for two lists, where a list is itself: that two lists are one only if their cells are is proved of the primitive. -/
theorem same_or {y b : U} {w : World} (one : ((Value.list y).is (.list y) w).val = true) : ((Value.list y).is (.list b) w).val = decide (y = b) := by
  by_cases e : y = b
  · subst e; rw [one]; simp
  · rw [decide_eq_false e]
    cases q : ((Value.list y).is (.list b) w).val with
    | false => rfl
    | true =>
      refine absurd ?_ e
      rcases ((Value.list y).isSame (.list b) w).val.2 q with q | ⟨u, a, b⟩
      · injection q
      · injection a with a; injection b with b; exact a.trans b.symm

open Classical in
/-- **The body of `mixed`**, for any function `weighted` that gives an integer and changes nothing, and for any property that ends, by a list or by an exception, whatever it did to its object
and to the lists meanwhile (`l'`, `h'`):
```
total = weighted(xs)
d["a"].append(total)
y = gate.value
return len(d["b"]), y is d["b"]
```
No list is asked to be another one than `xs`, `a` or `b`. After an exception the lists and the attributes are what the property has left, and the append of `total` is there; which exception it is, the world decides, and `X` tells
of it what is known where the property ends. -/
theorem mixed_ends (mix : Mixes fr c d dd p items Known T Fit Easy Put Var len wn wf D) (pa : plain ka = true) (pb : plain kb = true) (at_a : look items ka = some (.list a))
    (at_b : look items kb = some (.list b)) (ra : Known a) (rb : Known b) (name : app.h = appendH) (short : (h a).size < 0x20000) (fits : Put (.int s)) (fits' : Var (.int s))
    (fits'' : ∀ y, o = some y → Var (.list y)) (taken : Waits)
    (sum : Does (Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) .unbound .unbound) l h) items) (callFunc wf #[.list xs] #[]) (.int s)
      (Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) .unbound .unbound) l h) items))
    (reader : Reader c d p n g (Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int s) .unbound) l (h.grow a (.int s))) items))
    (value : Goes (Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int s) .unbound) l (h.grow a (.int s))) items) (callFunc g #[.obj (.cls c) d p] #[]) (o.map .list)
      (Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int s) .unbound) l' h') items) X)
    (passes : o = none → ∀ e, Through e (X e)) (known : ∀ y, o = some y → Known y)
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q1 q2 q3 q4 q5 q6 q7 : Nat} {nx nd ng nt ny : String} {lines : Array Nat} {susp : Bool} :
    Goes (Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) .unbound .unbound) l h) items)
      (bodyFrom fr (mixedBody wn app n len ka kb p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q1 q2 q3 q4 q5 q6 q7 nx nd ng nt ny lines susp) 0) (outcome h' b o)
      (fun w => ∃ σ, Kept (D σ l' h') items w) X := by
  have size := mix.size
  have st (σ l h) : Still fr (Kept (D σ l h) items) := (mix.calls σ l h).toStill
  have set3 (a b c d e v) : (five a b c d e).set 3 v = five a b c v e := by funext j; rcases j with _ | _ | _ | _ | _ | j <;> rfl
  have set4 (a b c d e v) : (five a b c d e).set 4 v = five a b c d v := by funext j; rcases j with _ | _ | _ | _ | _ | j <;> rfl
  have var {σ : Vars} {l h} {i : Nat} (q : Nat) (n : String) (v : Value) (is : σ i = v) (i5 : i < 5) (real : v ≠ .unbound) :
      Does (Kept (D σ l h) items) (quick evalB fr (.loc i n q)) v (Kept (D σ l h) items) := by
    subst is; exact does_loc (mix.locals l h) (by omega) real
  have item {σ : Vars} {l h} {k v : Value} (q r : Nat) (pk : plain k = true) (there_ : look items k = some v) (is : σ 1 = .dict dd) :
      Does (Kept (D σ l h) items) (quick evalB fr (.sub q (.loc 1 nd r) (.const k))) v (Kept (D σ l h) items) :=
    does_sub (mix.dict σ l h) pk there_ (var r nd _ is (by omega) nofun) (does_const _) (st σ l h).pos_keeps
  have one := does_setLoc (mix.locals l h) (σ := five (.list xs) (.dict dd) (.obj (.cls c) d p) .unbound .unbound) (i := 3) (.int s) (by omega) rfl fits'
  rw [set3] at one
  refine goes_after (by simp) (st _ _ _) (fun _ => nofun) (does_assign (by simp) (st _ _ _)
    (ends_call (o := .ok (.int s)) (mix.calls _ _ _) (mix.calls _ _ _) (does_glob rfl (mix.target _ _ _)) (var q1 nx _ rfl (by omega) nofun) sum) one) ?_
  have self_ := h.at_self a
  have two := append_stmt fr a Put _ (mix.grows (five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int s) .unbound) l h a ra) p3 p4 (.sub p5 (.loc 1 nd q2) (.const ka)) (.loc 3 nt q3) app
    (.int s) (h a) name short fits (item p5 q2 pa at_a rfl) (var q3 nt _ rfl (by omega) nofun)
  rw [self_] at two
  refine goes_after (by simp) (st _ _ _) (fun _ => nofun) two ?_
  have read := goes_attr (q := p6) (var (σ := five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int s) .unbound) (i := 2) q4 ng _ rfl (by omega) nofun) reader.own reader.own_keeps (st _ _ _).pos_keeps
    reader.prop reader.hands taken value (fun q => passes (by cases o <;> first | rfl | cases q))
  rw [eval.eq_1] at read
  have read : Goes _ (quick evalB fr (.attr p6 (.loc 2 ng q4) n)) _ _ _ := read
  cases o with
  | none =>
    refine body_goes (o := none) (B := Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) .unbound .unbound) l h) items) (by simp) (st _ _ _) (fun _ => nofun)
      (raised_assign (by simp) read)
  | some y =>
    have three := does_setLoc (mix.locals l' h') (σ := five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int s) .unbound) (i := 4) (.list y) (by omega) rfl (fits'' y rfl)
    rw [set4] at three
    refine does_body (by simp) (st _ _ _) (fun _ => nofun) (does_assign (by simp) (st _ _ _) read three) ?_
    obtain ⟨tag, r, general, len_, record, record_keeps⟩ := (mix.length (five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int s) (.list y)) l' h').named
    have four := does_len (p := p7) (does_glob (p := p8) rfl len_) record record_keeps (item p9 q5 pb at_b rfl) (mix.calls _ _ _) (mix.holds _ _ _ b · rb) (mix.holds_keeps _ _ _ b)
    have five_ := does_is (p := p10) (t := decide (y = b))
      (var (σ := five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int s) (.list y)) (i := 4) (l := l') (h := h') q6 ny (.list y) rfl (by omega) nofun) (item p11 q7 pb at_b rfl) (fun w kw => same_or (mix.same _ _ _ y w (known y rfl) kw)) (mix.same_keeps _ _ _ y b)
    refine Ends.then_ (o := .ok _) (does_return (by simp) rfl (st _ _ _) (st _ _ _) (does_two (a := .call p7 _ _) (b := .cmp p10 _ _) nofun nofun (by rw [eval.eq_1]; exact four)
      (by rw [eval.eq_1]; exact five_))) fun t kt => ⟨_, kt⟩

/-- `W l h` is of the worlds where whoever calls `mixed` runs: the attributes of the instance are `l`, the lists hold `h`. From such a world `mixed`, called with `xs`, `d` and the instance, opens
the frame `fr`, whose worlds are those of `Mixes`; there `weighted` opens its own (`Summed`) and, once the list `a` has the sum, the getter opens its own (`Gated`), on the list `e` that the
instance holds. `d0` is the depth of the caller. If the getter raises, `E` tells of its exception in the worlds of `fr`, `RE` where the call of `mixed` ends, and `X` is what the caller knows. -/
structure Opened (f : U) (d0 : Nat) (W : Pairs → Heap → World → Prop) (fr : Frame) (c d dd g wf xs a e : U) (p : Value) (n : Nm) (items l l1 l2 : Pairs) (h : Heap) (ns : Array Int)
    (Known : U → Prop) (N : Nm → Prop) (T TI : Dict → Prop) (Fit Easy FitI EasyI Put PutI Var : Value → Prop) (len wn : Nm) (body sum get : Block) (exc : LeanPython.VM.E) (X : Value → World → Prop) (fail : Bool)
    (D : Vars → Pairs → Heap → Dict → World → Prop) (R : World → Prop) (E RE : Value → World → Prop) (w : World) : Prop
    extends Enters f #[.list xs, .dict dd, .obj (.cls c) d p] d0 fr (Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) .unbound .unbound) l h) items)
      (fun t => ∃ σ, Kept (D σ l2 ((h.grow a (.int (weight ns ns.size))).grow e (.int 7))) items t) R w where
  code : fr.code.body = body
  mixes : Mixes fr c d dd p items Known T Fit Easy Put Var len wn wf D
  summed : ∀ w, Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) .unbound .unbound) l h) items w → ∃ fr Fit K R,
    Summed wf xs (d0 + 1) ns (Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) .unbound .unbound) l h) items) sum len fr Fit K R w
  reader : Reader c d p n g (Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int (weight ns ns.size)) .unbound) l (h.grow a (.int (weight ns ns.size)))) items)
  gated : ∀ w, Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int (weight ns ns.size)) .unbound) l (h.grow a (.int (weight ns ns.size)))) items w → ∃ fr S R F RF,
    Gated g (d0 + 1) c d e p N TI FitI EasyI PutI (fun l m => Kept (D (five (.list xs) (.dict dd) (.obj (.cls c) d p) (.int (weight ns ns.size)) .unbound) l
      ((h.grow a (.int (weight ns ns.size))).at e m)) items) get len exc E fail l l1 l2 ((h.grow a (.int (weight ns ns.size))) e) (((h.grow a (.int (weight ns ns.size))) e).push (.int 7)) fr S R F RF w
  /-- The exception goes through the reading of the attribute, and through the frame. -/
  passes : fail = true → ∀ e, Through e (E e)
  quits : fail = true → ∀ e, Quits fr d0 e (E e) (RE e)
  held : ∀ t σ, Kept (D σ l2 ((h.grow a (.int (weight ns ns.size))).grow e (.int 7))) items t → R t
  again : ∀ t, Reads depth d0 t → R t → W l2 ((h.grow a (.int (weight ns ns.size))).grow e (.int 7)) t
  again' : fail = true → ∀ e t, Reads depth d0 t → RE e t → X e t

/-- The code of the getter, as in `value_ends`. -/
abbrev getBody (calls seen cell fail len app : Nm) (exc : LeanPython.VM.E) (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 q1 q2 q3 q4 q5 q6 back : Nat) (self : String) (lines lines' lines0 : Array Nat)
    (susp susp' susp0 : Bool) : Block :=
  .mk #[.aug (.attr p1 (.loc 0 self q1) calls) .add (.const (.int 1)) back,
    .assign #[.attr p2 (.loc 0 self q2) seen] (.call p3 (.glob len p4) #[.attr p5 (.loc 0 self q3) cell]),
    .expr (.meth p6 p7 (.attr p8 (.loc 0 self q4) cell) app #[.const (.int 7)]),
    .ite (.attr p9 (.loc 0 self q5) fail) (.mk #[.raise (some exc) none] lines' susp') (.mk #[] lines0 susp0),
    .ret (.attr p10 (.loc 0 self q6) cell)] lines susp

/-- **The whole program**, `mixed(xs, d, gate)`, from its call: the loop over any list of integers, the write in the list `a` that the dict holds, the property, which counts itself, notes the
length of the list `e` that the instance holds, writes in it and gives it or raises, and what `mixed` reads after it. It **ends**, by `(len(d["b"]), y is d["b"])` or by the exception of the
property, whichever the world makes it, of which `X` tells. Either way `a` has one integer more, the sum, `e` has a 7 more after that, and the attributes are `counted`: one call more, and the length that `e` had then.
**Nothing is asked of `xs`, `a`, `b` and `e` but what they hold at the start**: they may be one list, two, three or four. -/
theorem mixed_call {W : Pairs → Heap → World → Prop} {f e : U} {d0 : Nat} {N : Nm → Prop} {TI : Dict → Prop} {FitI EasyI PutI : Value → Prop} {ns : Array Int} {calls noted cell fail : Nm}
    {k : Int} {bad : Bool} {X : Value → World → Prop} {exc : LeanPython.VM.E} (names : Names N calls noted cell fail) (has : Before l FitI EasyI calls noted cell fail e k bad)
    (pa : plain ka = true) (pb : plain kb = true) (at_a : look items ka = some (.list a)) (at_b : look items kb = some (.list b)) (ra : Known a) (rb : Known b) (re : Known e)
    (name : app.h = appendH) (short : (h a).size < 0x20000) (short' : (h.grow a (.int (weight ns ns.size)) e).size < 0x20000) (fits : Put (.int (weight ns ns.size)))
    (fits' : Var (.int (weight ns ns.size))) (fits'' : Var (.list e)) (seven : PutI (.int 7)) (taken : Waits) (written : ∀ d, Depths d)
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q1 q2 q3 q4 q5 q6 q7 : Nat} {nx nd ng nt ny : String} {lines : Array Nat} {susp : Bool}
    {w0 w1 w2 w3 w4 w5 w6 u1 u2 u3 u4 u5 u6 b1 b2 : Nat} {mx mi ma : String} {l0 l1 l2 : Array Nat} {s0 s1 s2 : Bool}
    {g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 r1 r2 r3 r4 r5 r6 back : Nat} {self : String} {m0 m1 m2 : Array Nat} {t0 t1 t2 : Bool}
    (opened : ∀ w, W l h w → ∃ fr D R E RE, Opened f d0 W fr c d dd g wf xs a e p n items l (put l (key calls) (.int (k + 1))) (counted l calls noted k (h.grow a (.int (weight ns ns.size)) e)) h ns Known N T TI Fit Easy FitI EasyI Put
      PutI Var len wn
      (mixedBody wn app n len ka kb p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q1 q2 q3 q4 q5 q6 q7 nx nd ng nt ny lines susp)
      (sumBody len w0 w1 w2 w3 w4 w5 w6 u1 u2 u3 u4 u5 u6 b1 b2 mx mi ma l0 l1 l2 s0 s1 s2)
      (getBody calls noted cell fail len app exc g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 r1 r2 r3 r4 r5 r6 back self m0 m1 m2 t0 t1 t2) exc X bad D R E RE w) :
    Goes (W l h) (callFunc f #[.list xs, .dict dd, .obj (.cls c) d p] #[]) (outcome ((h.grow a (.int (weight ns ns.size))).grow e (.int 7)) b (if bad then none else some e))
      (W (counted l calls noted k (h.grow a (.int (weight ns ns.size)) e)) ((h.grow a (.int (weight ns ns.size))).grow e (.int 7))) X := by
  refine goes_each fun w cw => ?_
  obtain ⟨fr, D, R, E, RE, o⟩ := opened w cw
  have yes (q : outcome ((h.grow a (.int (weight ns ns.size))).grow e (.int 7)) b (if bad then none else some e) = none) : bad = true := by cases bad <;> first | rfl | cases q
  refine (goes_enter o.toEnters taken (written d0) (fun q => o.quits (yes q)) ?_ fun t ⟨σ, kt⟩ => o.held t σ kt).then_ (fun _ _ u hu => o.again u hu.1 hu.2) fun q e u hu => o.again' (yes q) e u hu.1 hu.2
  rw [o.code]
  have value := value_call (g := g) (d0 := d0 + 1) names has name short' seven taken (written _) (fun t kt => o.gated t (by rw [Heap.at_self] at kt; exact kt))
  simp only [Heap.at_self] at value
  refine mixed_ends o.mixes pa pb at_a at_b ra rb name short fits fits' (fun y q => ?_) taken (weighted_call taken (written _) o.summed) o.reader ?_
    (fun q => ?_) (fun y q => ?_)
  · cases bad <;> cases q; exact fits''
  · cases bad <;> exact value
  · cases bad <;> cases q; exact o.passes rfl
  · cases bad <;> cases q; exact re

-- ------------------------------------------------------------
-- What that says, by the lists that are the same
-- ------------------------------------------------------------

/-- What the lists hold after `mixed`, and what it gives. -/
noncomputable abbrev Heap.last (h : Heap) (a e : U) (s : Int) : Heap := (h.grow a (.int s)).grow e (.int 7)
variable {e : U} {bad : Bool}

/-- `a = b = [1]`, and the instance holds it: `a` has the sum, then 7; the instance has seen two items; `(3, True)`. -/
theorem mixed_shared (at_ : h a = #[.int 1]) : (h.last a a s) a = #[.int 1, .int s, .int 7] ∧ ((h.grow a (.int s)) a).size = 2 ∧
    outcome (h.last a a s) a (if bad then none else some a) = if bad then none else some (.tuple #[.int 3, .bool true]) := by
  have one : (h.grow a (.int s)) a = #[.int 1, .int s] := by rw [Heap.grow, Heap.at_same, at_]; rfl
  have two : (h.last a a s) a = #[.int 1, .int s, .int 7] := by rw [Heap.last, Heap.grow, Heap.at_same, one]; rfl
  refine ⟨two, by rw [one]; rfl, ?_⟩
  cases bad <;> simp [outcome, two]
/-- `a = [1]`, `b = [1]`, and the instance holds `a`: `a` is the same, `b` has not changed; `(1, False)`. -/
theorem mixed_apart (ne : b ≠ a) (at_ : h a = #[.int 1]) (at' : h b = #[.int 1]) : (h.last a a s) a = #[.int 1, .int s, .int 7] ∧ (h.last a a s) b = #[.int 1] ∧
    ((h.grow a (.int s)) a).size = 2 ∧ outcome (h.last a a s) b (if bad then none else some a) = if bad then none else some (.tuple #[.int 1, .bool false]) := by
  obtain ⟨one, two, -⟩ := mixed_shared (s := s) (bad := true) at_
  have three : (h.last a a s) b = #[.int 1] := by rw [Heap.last, Heap.grow, Heap.at_other _ _ ne, Heap.grow, Heap.at_other _ _ ne, at']
  refine ⟨one, three, two, ?_⟩
  cases bad <;> simp [outcome, three, Ne.symm ne]
/-- `a = [1]`, `b = [1]`, and the instance holds `b`: `a` has the sum, `b` has the 7; the instance has seen one item; `(2, True)`. -/
theorem mixed_beside (ne : b ≠ a) (at_ : h a = #[.int 1]) (at' : h b = #[.int 1]) : (h.last a b s) a = #[.int 1, .int s] ∧ (h.last a b s) b = #[.int 1, .int 7] ∧
    ((h.grow a (.int s)) b).size = 1 ∧ outcome (h.last a b s) b (if bad then none else some b) = if bad then none else some (.tuple #[.int 2, .bool true]) := by
  have one : (h.grow a (.int s)) b = #[.int 1] := by rw [Heap.grow, Heap.at_other _ _ ne, at']
  have two : (h.last a b s) b = #[.int 1, .int 7] := by rw [Heap.last, Heap.grow, Heap.at_same, one]; rfl
  refine ⟨by rw [Heap.last, Heap.grow, Heap.at_other _ _ (Ne.symm ne), Heap.grow, Heap.at_same, at_]; rfl, two, by rw [one]; rfl, ?_⟩
  cases bad <;> simp [outcome, two]
/-- **The list of the loop is the list that is written**: the sum is the one of what it held at the start. -/
theorem mixed_own {ns : Array Int} (at_ : h a = ns.map Value.int) : (h.last a a s) a = ns.map Value.int ++ #[.int s, .int 7] ∧
    outcome (h.last a a s) a (if bad then none else some a) = if bad then none else some (.tuple #[.int (ns.size + 2), .bool true]) := by
  have two : (h.last a a s) a = ns.map Value.int ++ #[.int s, .int 7] := by rw [Heap.last, Heap.grow, Heap.at_same, Heap.grow, Heap.at_same, at_]; apply Array.toList_inj.1; simp only [Array.toList_push, Array.toList_append, List.append_assoc]; rfl
  refine ⟨two, ?_⟩
  cases bad <;> simp [outcome, two]
end

-- ------------------------------------------------------------
-- The same program, translated to Lean, which hands the property to the interpreter
-- ------------------------------------------------------------

/-- The effects and the reads of `mixed`, for a translation that has the sum already: `append` and `size` are what it does of `l.append(x)` and `len(l)`, `read` how it asks the interpreter for
`gate.value`. -/
def handed (total d ka kb : Value) (append : Value → Value → M Unit) (size : Value → M Value) (read : M Answer) : M Value := do
  append (← getitem d ka) total
  let y ← (← read).back
  return .tuple #[← size (← getitem d kb), .bool (← y.is (← getitem d kb))]

/-- What is known where such a translation runs: the dict of the program holds `items`, the instance has the attributes `l`, the lists hold `h`. No frame and no variable here. -/
structure Around (dd : U) (items : Pairs) (Known : U → Prop) (T : Dict → Prop) (Fit Easy Put : Value → Prop) (V : Pairs → Heap → Dict → World → Prop) : Prop where
  dict : ∀ l h, Dicts dd T Fit Easy (V l h)
  push : ∀ l h r v, Known r → (h r).size < 0x20000 → Put v → Does (Kept (V l h) items) (listPush r v) () (Kept (V l (h.grow r v)) items)
  holds : ∀ l h r w, Known r → Kept (V l h) items w → (rdList r w).val = h r
  holds_keeps : ∀ l h r, Keeps (Kept (V l h) items) (rdList r)
  same : ∀ l h r w, Known r → Kept (V l h) items w → ((Value.list r).is (.list r) w).val = true
  same_keeps : ∀ l h r s, Keeps (Kept (V l h) items) ((Value.list r).is (.list s))

open Classical in
/-- **The translation ends as `mixed` does** (`mixed_ends`, `mixed_call`): the same `outcome`, the same lists, the same attributes, whichever way the property ends and whatever it did
(`l'`, `h'`). -/
theorem handed_ends {dd a b : U} {items l l' : Pairs} {Known : U → Prop} {T : Dict → Prop} {Fit Easy Put : Value → Prop} {V : Pairs → Heap → Dict → World → Prop} {h h' : Heap} {s : Int}
    {o : Option U} {X : Value → World → Prop} {ka kb : Value} {append : Value → Value → M Unit} {size : Value → M Value} {read : M Answer} (at_ : Around dd items Known T Fit Easy Put V)
    (pa : plain ka = true) (pb : plain kb = true) (at_a : look items ka = some (.list a)) (at_b : look items kb = some (.list b)) (ra : Known a) (rb : Known b)
    (short : (h a).size < 0x20000) (fits : Put (.int s)) (taken : Waits) (append_ : ∀ r x, append (.list r) x = listPush r x) (size_ : ∀ r, size (.list r) = do return .int (← rdList r).size)
    (reads : Yields (Kept (V l (h.grow a (.int s))) items) read (Answered (o.map .list) (Kept (V l' h') items) X)) (known : ∀ y, o = some y → Known y)
    (wait : o = none → ∀ e, Keeps (X e) (pendErr.set e)) :
    Goes (Kept (V l h) items) (handed (.int s) (.dict dd) ka kb append size read) (outcome h' b o) (Kept (V l' h') items) X := by
  unfold handed
  refine goes_then (does_getitem (at_.dict l h) pa at_a) (goes_then (by rw [append_]; exact at_.push l h a _ ra short fits) (goes_bind reads fun r => ?_))
  have back := goes_back (o := o.map .list) taken (A := Kept (V l' h') items) (fun q => wait (by cases o <;> first | rfl | cases q)) r
  cases o with
  | none => exact raised_bind back
  | some y =>
    refine does_bind back (does_bind (does_getitem (at_.dict l' h') pb at_b) (does_bind (B := Kept (V l' h') items) (a := .int (h' b).size) ?_
      (does_bind (does_getitem (at_.dict l' h') pb at_b) (does_bind (a := decide (y = b)) (does_read (fun w kw => ?_) (at_.same_keeps l' h' y b)) (does_pure _)))))
    · rw [size_]; exact does_bind (does_read (fun w kw => at_.holds l' h' b w rb kw) (at_.holds_keeps l' h' b)) (does_pure _)
    · exact same_or (at_.same l' h' y w (known y rfl) kw)

/-- What is known besides where the translation runs, at the depth `d0`, so that `gate.value` can be asked of the interpreter: the property, that the thread may run Python, the frame that the
getter opens **from these very worlds**, and that its exception, of which `X` tells here, goes through. `l` are the attributes, `h` the lists once the sum is there. -/
structure Asks (dd c d g e : U) (d0 : Nat) (p : Value) (n : Nm) (items l l1 l2 : Pairs) (h : Heap) (Known : U → Prop) (N : Nm → Prop) (T TI : Dict → Prop)
    (Fit Easy FitI EasyI Put PutI : Value → Prop) (len : Nm) (get : Block) (exc : LeanPython.VM.E) (X : Value → World → Prop) (fail : Bool) (V : Pairs → Heap → Dict → World → Prop) : Prop
    extends Around dd items Known T Fit Easy Put V where
  prop : Property c n g (Kept (V l h) items)
  hands : Hands (Kept (V l h) items)
  gated : ∀ w, Kept (V l h) items w → ∃ fr S R F RF, Gated g d0 c d e p N TI FitI EasyI PutI (fun l m => Kept (V l (h.at e m)) items) get len exc X fail l l1 l2 (h e) ((h e).push (.int 7)) fr S R F RF w
  passes : fail = true → ∀ e, Through e (X e)

/-- **The translation, with its call to the interpreter**: `mixed_call`, word for word, for the program in Lean. `note` is what it writes for itself before it asks (a counter). -/
theorem handed_call {dd c d g a b e : U} {d0 : Nat} {p : Value} {n : Nm} {items l : Pairs} {Known : U → Prop} {N : Nm → Prop} {T TI : Dict → Prop} {Fit Easy FitI EasyI Put PutI : Value → Prop}
    {V : Pairs → Heap → Dict → World → Prop} {h : Heap} {s k : Int} {ka kb : Value} {X : Value → World → Prop} {bad : Bool} {calls noted cell fail len app : Nm} {exc : LeanPython.VM.E}
    {append : Value → Value → M Unit} {size : Value → M Value} {note : BaseIO Unit} (names : Names N calls noted cell fail) (has : Before l FitI EasyI calls noted cell fail e k bad)
    (pa : plain ka = true) (pb : plain kb = true) (at_a : look items ka = some (.list a)) (at_b : look items kb = some (.list b)) (ra : Known a) (rb : Known b) (re : Known e)
    (name : app.h = appendH) (short : (h a).size < 0x20000) (short' : (h.grow a (.int s) e).size < 0x20000) (fits : Put (.int s)) (seven : PutI (.int 7)) (taken : Waits) (written : Depths d0)
    (append_ : ∀ r x, append (.list r) x = listPush r x) (size_ : ∀ r, size (.list r) = do return .int (← rdList r).size) (notes : Keeps (Kept (V l (h.grow a (.int s))) items) note)
    {g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 r1 r2 r3 r4 r5 r6 back : Nat} {self : String} {m0 m1 m2 : Array Nat} {t0 t1 t2 : Bool}
    (asks : Asks dd c d g e d0 p n items l (put l (key calls) (.int (k + 1))) (counted l calls noted k (h.grow a (.int s) e)) (h.grow a (.int s)) Known N T TI Fit Easy FitI EasyI Put PutI len
      (getBody calls noted cell fail len app exc g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 r1 r2 r3 r4 r5 r6 back self m0 m1 m2 t0 t1 t2) exc X bad V) :
    Goes (Kept (V l h) items) (handed (.int s) (.dict dd) ka kb append size do note; handRead (.obj (.cls c) d p) n) (outcome ((h.grow a (.int s)).grow e (.int 7)) b (if bad then none else some e))
      (Kept (V (counted l calls noted k (h.grow a (.int s) e)) ((h.grow a (.int s)).grow e (.int 7))) items) X := by
  have value := value_call (g := g) (d0 := d0) names has name short' seven taken written (fun t kt => asks.gated t (by rw [Heap.at_self] at kt; exact kt))
  simp only [Heap.at_self] at value
  have read := value_read asks.prop asks.hands taken value asks.passes
  refine handed_ends asks.toAround pa pb at_a at_b ra rb short fits taken append_ size_ (X := X) ?_ (fun y q => ?_) (fun q => ?_)
  · intro w kw
    obtain ⟨r, t, run, is⟩ := read _ (notes w kw)
    exact ⟨r, t, by simp only [view_bind, view_lift note, End.next]; exact run, by cases bad <;> exact is⟩
  · cases bad <;> cases q; exact re
  · cases bad <;> cases q; exact fun x => (asks.passes rfl x).wait
end LeanPython.VM.Kernel
