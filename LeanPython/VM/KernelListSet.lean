/- `xs[i] = v` on a list: the statement, `setitem`, and the write in the cell; the index that is negative, `True`, or out of the list; two names for one list; the end of what stood there. The laws of
this write (`Any.Writes`) stand beside `Any.Ground`, and hold with them (`Model.writes`). After `KernelHost.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelHost
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp CmpOp)

-- ------------------------------------------------------------
-- `setitem`, for a list
-- ------------------------------------------------------------

/-- What `setitem` does to the cell of a list, once the place `k` is found. -/
def putItem (r : U) (k : Nat) (v : Value) : BaseIO Unit := (r.ref (Array Value)).modify (·.set! k v)

/-- `xs[a:b]`: another way, of which nothing is said here. -/
def isSlice : Value → Bool | .slice .. => true | _ => false

/-- `P l`: the list `r` holds `l`. The laws of a write in it: `Fit` are the values that may go in, `Ends` those that may be written over.
**The end of what stood there may run a program** (`__del__`, a weak reference with a callback), which may change this very list: so `write` and `let_go` speak only of old values of `Ends`. -/
structure Sets (r : U) (Fit Ends : Value → Prop) (P : Array Value → World → Prop) : Prop where
  holds : ∀ l w, P l w → (rdList r w).val = l
  holds_keeps : ∀ l, Keeps (P l) (rdList r)
  order_keeps : ∀ l, Keeps (P l) orderly
  write : ∀ (l : Array Value) k v w, k < l.size → Ends l[k]! → Fit v → P l w → P (l.set! k v) (after (putItem r k v) w)
  let_go : ∀ l v, Ends v → Keeps (P l) (letEnd v)
  easy : Ends .unbound

/-- The message of CPython for an index that is not in the list. -/
def farText (i : Int) : String := if tooWide i then "cannot fit 'int' into an index-sized integer" else "list assignment index out of range"

theorem spot_lt {i : Int} {n k : Nat} (h : spot i n = some k) : k < n := by have := spot_some h; split at this <;> omega

theorem normIdx_none {i : Int} {n : Nat} (at_ : spot i n = none) (w : World) : view (normIdx i n "list assignment") w = view (raise "IndexError" (farText i) : M Nat) w := by
  have h := spot_none at_
  unfold normIdx farText
  by_cases wide : tooWide i = true
  · simp only [Bool.or_eq_true, decide_eq_true_eq, h, ↓reduceIte, wide, Bool.true_and, show ("list assignment" != "range object") = true from rfl, view_bind, indexError]
    rw [raise_eq]; rfl
  · simp only [Bool.not_eq_true] at wide
    simp only [Bool.or_eq_true, decide_eq_true_eq, h, ↓reduceIte, wide, Bool.false_and, Bool.false_eq_true, view_bind, indexError]
    rw [raise_eq, raise_eq]; rfl

/-- An integer is its own index; `True` is 1 and `False` is 0. What `__index__` gives, `needIdx` finds by a call of it: whoever knows what the call does has the hypothesis `index` of the theorems below. -/
theorem index_int {P : World → Prop} (i : Int) : Does P (needIdx (.int i) "list") i P := fun w pw => ⟨w, by simp only [needIdx, view_pure], pw⟩
theorem index_bool {P : World → Prop} (b : Bool) : Does P (needIdx (.bool b) "list") (if b then 1 else 0) P := fun w pw => ⟨w, by
  cases b <;> simp [needIdx, index?, Value.prim, view_pure, tooWide, -bind_pure_comp], pw⟩

section
variable {r : U} {Fit Ends : Value → Prop} {P : Array Value → World → Prop} {A : World → Prop} {l : Array Value} {i : Int} {j v : Value}

/-- **`xs[j] = v` where the place is in the list.** The index is found first, and only then the list is read: `l` is what it holds **after** that (an `__index__` may have changed it). The place `k` has the
new value, every other one what it had, the length is as it was. -/
theorem does_setitem_list (sets : Sets r Fit Ends P) (one : isSlice j = false) (index : Does A (needIdx j "list") i (P l)) {k : Nat} (at_ : spot i l.size = some k) (old : Ends l[k]!) (fits : Fit v) :
    Does A (setitem (.list r) j v) () (P (l.set! k v)) := by
  intro w aw
  obtain ⟨t, idx, pt⟩ := index w aw
  have lt := spot_lt at_
  have p1 := sets.holds_keeps l t pt
  have p2 := sets.order_keeps l _ p1
  have there : l[k]?.getD .unbound = l[k]! := by rw [getElem!_def, Array.getElem?_eq_getElem lt]; rfl
  have start : view (setitem (.list r) j v) w = view (do
      let old ← if ← orderly then pure ((← rdList r)[k]?.getD .unbound) else pure .unbound
      putItem r k v
      letEnd old : M Unit) (after (rdList r) t) := by
    rw [setitem.eq_def]
    cases j <;> first | (cases one; done) | simp only [view_bind, idx, End.next, view_lift (rdList r), sets.holds l t pt, normIdx_some _ at_, putItem]
  by_cases o : (orderly (after (rdList r) t)).val = true
  · have p3 := sets.holds_keeps l _ p2
    refine ⟨_, ?_, sets.let_go _ l[k]! old _ (sets.write l k v _ lt old fits p3)⟩
    rw [start]
    simp only [view_bind, view_lift orderly, End.next, o, ↓reduceIte, view_lift (rdList r), sets.holds l _ p2, view_pure, view_lift (putItem r k v), there, view_lift (letEnd _)]
  · simp only [Bool.not_eq_true] at o
    refine ⟨_, ?_, sets.let_go _ .unbound sets.easy _ (sets.write l k v _ lt old fits p2)⟩
    rw [start]
    simp only [view_bind, view_lift orderly, End.next, o, Bool.false_eq_true, ↓reduceIte, view_pure, view_lift (putItem r k v), view_lift (letEnd _)]

/-- **Out of the list**: an `IndexError` with the message of CPython, made before anything is written: the list holds what it held. -/
theorem out_setitem_list (sets : Sets r Fit Ends P) (one : isSlice j = false) (index : Does A (needIdx j "list") i (P l)) (at_ : spot i l.size = none) (w : World) (aw : A w) :
    ∃ t, P l t ∧ view (setitem (.list r) j v) w = view (raise "IndexError" (farText i) : M Unit) t := by
  obtain ⟨t, idx, pt⟩ := index w aw
  refine ⟨_, sets.holds_keeps l t pt, ?_⟩
  rw [setitem.eq_def]
  cases j <;> first | (cases one; done) | simp only [view_bind, idx, End.next, view_lift (rdList r), sets.holds l t pt, normIdx_none at_]; rw [raise_eq, raise_eq]
end

-- ------------------------------------------------------------
-- The statement
-- ------------------------------------------------------------

section
variable {fr : Frame} {A B C D : World → Prop} {p : Nat} {o ie ex : LeanPython.VM.E} {r : U} {j v : Value}
/-- **`o[ie] = ex`**: `ex` first, then `o`, then `ie`, then `setitem`. -/
theorem assign_at_eq (still : Still fr B) (val : Does A (quick evalB fr ex) v B) (obj : Does B (quick evalB fr o) (.list r) C) (index : Does C (quick evalB fr ie) j D) (pos : Keeps D (setPos p)) (w : World) (aw : A w) :
    ∃ t, D t ∧ view (execB fr (.assign #[.sub p o ie] ex)) w = (view (setitem (.list r) j v) t).next .err fun _ u => .ok .next u := by
  obtain ⟨t1, one, b1⟩ := val w aw
  obtain ⟨t2, two, c2⟩ := obj _ (still.quiet_keeps _ b1)
  obtain ⟨t3, three, d3⟩ := index _ c2
  refine ⟨_, pos _ d3, ?_⟩
  rw [execB.eq_def]
  simp only [List.size_toArray, List.length_singleton, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero]
  simp only [view_bind, one, End.next, says_of attending _ _ (still.quiet _ b1), Bool.false_eq_true, ↓reduceIte, view_pure]
  rw [assign.eq_def]
  simp only [view_bind, two, three, End.next, view_lift (setPos p)]
theorem does_assign_at {A' : World → Prop} (still : Still fr B) (val : Does A (quick evalB fr ex) v B) (obj : Does B (quick evalB fr o) (.list r) C) (index : Does C (quick evalB fr ie) j D) (pos : Keeps D (setPos p))
    (write : Does D (setitem (.list r) j v) () A') : Does A (execB fr (.assign #[.sub p o ie] ex)) .next A' := by
  intro w aw
  obtain ⟨t, dt, eq⟩ := assign_at_eq still val obj index pos w aw
  obtain ⟨u, run, au⟩ := write t dt
  exact ⟨u, by rw [eq, run]; rfl, au⟩
theorem raised_assign_at {X : Value → World → Prop} (still : Still fr B) (val : Does A (quick evalB fr ex) v B) (obj : Does B (quick evalB fr o) (.list r) C) (index : Does C (quick evalB fr ie) j D) (pos : Keeps D (setPos p))
    (bad : Raised D (setitem (.list r) j v) X) : Raised A (execB fr (.assign #[.sub p o ie] ex)) X := by
  intro w aw
  obtain ⟨t, dt, eq⟩ := assign_at_eq still val obj index pos w aw
  obtain ⟨u, run, au⟩ := bad t dt
  exact ⟨u, by rw [eq, run]; rfl, au⟩
end

-- ------------------------------------------------------------
-- The laws, beside those of `Ground`
-- ------------------------------------------------------------

/-- **The laws of a write in a list**, besides `Any.Ground`: of a list that is told, at a place that it has, **where what stood there is of the values whose end runs no code**, and so is what goes in. Which other
cells hold the list does not matter: `L.lists` is a function of the cell. `put`: `putItem`. -/
structure Any.Writes {W : Type} (m : Machine W Frame U) (put : U → Nat → Value → W → W) (X : Facts) (A : Life → W → Prop) : Prop where
  put_ : ∀ (L : Life) r k v w, L.isList r → k < (L.lists r).size → X.quiet L.isList L.isDict (L.lists r)[k]! → X.quiet L.isList L.isDict v → A L w → A (L.list r ((L.lists r).set! k v)) (put r k v w)
  /-- `orderly`: a read of a word that C keeps. -/
  order_keeps : ∀ (L : Life), Stays (A L) (Step.next m.mem.order)
/-- The laws, of the interpreter. -/
abbrev Writes (X : Facts) (A : Life → World → Prop) : Prop := Any.Writes python (fun r k v => after (putItem r k v)) X A

/-- The memory after `r[k] = v`: only the list `r` is another. -/
noncomputable def Stock.put (s : Stock) (r : U) (k : Nat) (v : Value) : Stock := { s with lists := s.lists.at r ((s.lists r).set! k v) }
/-- **Two names of one list see the same write.** -/
theorem Stock.put_same (s : Stock) (r : U) (k : Nat) (v : Value) : (s.put r k v).lists r = (s.lists r).set! k v := Heap.at_same ..
/-- **Another list holds what it held**, the same values or not. -/
theorem Stock.put_other (s : Stock) {r q : U} (k : Nat) (v : Value) (ne : q ≠ r) : (s.put r k v).lists q = s.lists q := Heap.at_other _ _ ne
open Classical in
/-- What any list shows at any place after the write. -/
theorem Stock.put_at (s : Stock) (r q : U) {k : Nat} (n : Nat) (v : Value) (lt : k < (s.lists r).size) :
    ((s.put r k v).lists q)[n]? = if q = r ∧ n = k then some v else (s.lists q)[n]? := by
  by_cases e : q = r
  · subst e
    rw [put_same, Array.set!_eq_setIfInBounds]
    by_cases f : n = k
    · subst f; simp [lt]
    · simp [f, Array.getElem?_setIfInBounds_ne (Ne.symm f)]
  · rw [put_other _ _ _ e]; simp [e]

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (H : Writes X A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G H
/-- **`Sets`, of a list that is told**: from the laws. -/
theorem told_sets {r : U} (is : s.isList r) : Sets r (X.quiet s.isList s.isDict) (X.quiet s.isList s.isDict) fun l => Any.Told A { s with lists := s.lists.at r l } F d where
  holds := fun l w ⟨c, a, _⟩ => (G.holds _ r w is a).trans (Heap.at_same ..)
  holds_keeps := fun l => Any.held_keeps (s := { s with lists := s.lists.at r l }) fun L => G.holds_keeps L r
  order_keeps := fun l => Any.held_keeps (s := { s with lists := s.lists.at r l }) fun L => H.order_keeps L
  write := fun l k v w lt old fits ⟨c, a, o⟩ => by
    have e : (s.lists.at r l) r = l := Heap.at_same ..
    have := H.put_ (Stock.life { s with lists := s.lists.at r l } c F d) r k v w is (by show k < ((s.lists.at r l) r).size; rw [e]; exact lt) (by show X.quiet _ _ ((s.lists.at r l) r)[k]!; rw [e]; exact old) fits a
    simp only [Life.list, e, Heap.at_at] at this
    exact ⟨c, this, o⟩
  let_go := fun l v q => told_ends G (s := { s with lists := s.lists.at r l }) q
  easy := .small rfl
theorem told_setitem {r : U} {j v : Value} {i : Int} {k : Nat} {B : World → Prop} (is : s.isList r) (one : isSlice j = false) (index : Does B (needIdx j "list") i (Any.Told A s F d))
    (at_ : spot i (s.lists r).size = some k) (old : X.quiet s.isList s.isDict (s.lists r)[k]!) (fits : X.quiet s.isList s.isDict v) : Does B (setitem (.list r) j v) () (Any.Told A (s.put r k v) F d) := by
  have e : ({ s with lists := s.lists.at r (s.lists r) } : Stock) = s := by rw [Heap.at_self]
  exact does_setitem_list (told_sets G H (F := F) (d := d) is) (l := s.lists r) one (by rw [e]; exact index) at_ old fits
/-- **Out of the list: a new `IndexError`, and the memory is as it was.** `error`: which class `excT` finds by this name. One object is made, the exception. -/
theorem told_far {r : U} {j v : Value} {i : Int} {ie : U} {B : World → Prop} (error : excT "IndexError" = .cls ie) (more : 0 < s.left) (is : s.isList r) (one : isSlice j = false)
    (index : Does B (needIdx j "list") i (Any.Told A s F d)) (at_ : spot i (s.lists r).size = none) :
    Raised B (setitem (.list r) j v) fun e t => Thrown (fun s => Any.Told A s F d) s ie #[mkText (farText i)] e t := by
  intro w bw
  have e : ({ s with lists := s.lists.at r (s.lists r) } : Stock) = s := by rw [Heap.at_self]
  obtain ⟨t, pt, eq⟩ := out_setitem_list (told_sets G H (F := F) (d := d) is) (l := s.lists r) (v := v) one (by rw [e]; exact index) at_ w bw
  rw [e] at pt
  obtain ⟨u, run, new⟩ := told_throw G (α := Unit) more ie (Any.one_fit (.small (light_text (farText i)))) t pt
  exact ⟨u, by rw [eq, raise, error]; exact run, new⟩

/-- **The statement `o[ie] = ex` in a frame that is told**, by what each part gives. -/
theorem told_assign_at {fr : Frame} {p : Nat} {o ie ex : LeanPython.VM.E} {r : U} {j v : Value} {i : Int} {k : Nat} {B B' : World → Prop} (still : Still fr B) (is : s.isList r)
    (val : Does B' (quick evalB fr ex) v B) (obj : Does B (quick evalB fr o) (.list r) (Any.Told A s F d)) (sub : Does (Any.Told A s F d) (quick evalB fr ie) j (Any.Told A s F d)) (one : isSlice j = false)
    (index : Does (Any.Told A s F d) (needIdx j "list") i (Any.Told A s F d)) (at_ : spot i (s.lists r).size = some k) (old : X.quiet s.isList s.isDict (s.lists r)[k]!) (fits : X.quiet s.isList s.isDict v) :
    Does B' (execB fr (.assign #[.sub p o ie] ex)) .next (Any.Told A (s.put r k v) F d) :=
  does_assign_at still val obj sub (Any.held_keeps fun L => G.pos L p) (told_setitem G H is one index at_ old fits)
theorem told_assign_far {fr : Frame} {p : Nat} {o ie ex : LeanPython.VM.E} {r err : U} {j v : Value} {i : Int} {B B' : World → Prop} (error : excT "IndexError" = .cls err) (more : 0 < s.left) (still : Still fr B)
    (is : s.isList r) (val : Does B' (quick evalB fr ex) v B) (obj : Does B (quick evalB fr o) (.list r) (Any.Told A s F d)) (sub : Does (Any.Told A s F d) (quick evalB fr ie) j (Any.Told A s F d))
    (one : isSlice j = false) (index : Does (Any.Told A s F d) (needIdx j "list") i (Any.Told A s F d)) (at_ : spot i (s.lists r).size = none) :
    Raised B' (execB fr (.assign #[.sub p o ie] ex)) fun e t => Thrown (fun s => Any.Told A s F d) s err #[mkText (farText i)] e t :=
  raised_assign_at still val obj sub (Any.held_keeps fun L => G.pos L p) (told_far G H error more is one index at_)
end

-- ------------------------------------------------------------
-- Whole calls
-- ------------------------------------------------------------

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} {s t : Stock} {F : Frame → Option Vars} {d : Nat}
/-- **A call, from what its body does**: by the value `v`, or by a new exception. The body starts with the arguments in its variables, and leaves the memory `t` and whatever it wants in them; the caller has its frames and its depth
again. An exception costs one object more, its traceback. -/
theorem told_goes (R : Runtime X T Easy A) {f : U} {fd : FuncData} {args : Array Value} {o : Option Value} {ve : U} {given : Array Value} (fn : X.funcs f = some fd) (usual : Usual fd.code.info args.size)
    (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (room : d < X.limit) (throws : o = none → 2 ≤ t.left ∧ X.mild ve)
    (body : ∀ fr, F fr = none → fr.code = fd.code → fr.globals = fd.globals → fr.builtins = fd.builtins → ∃ σ : Vars, Goes (Any.Told A s (opened F fr (Vars.of args)) (d + 1)) (bodyFrom fr fr.code.body 0) o
      (Any.Told A t (opened F fr σ) (d + 1)) fun e u => Thrown (fun s => Any.Told A s (opened F fr σ) (d + 1)) t ve given e u) :
    Goes (Any.Told A s F d) (callFunc f args #[]) o (Any.Told A t F d) fun e u => Thrown (fun s => Any.Told A s F d) (t.less 1) ve given e u := by
  refine goes_each fun w hw => ?_
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := Any.held_enters R fn usual fits hw room
  obtain ⟨σ, run⟩ := body fr no fc fg fb
  have e := enters_iff.2 (enters t (Any.Told A t (opened F fr σ) (d + 1)) (fun u h => ⟨_, h⟩) (Any.held_calls R (Any.on_ F fr σ)).toStill)
  have all := goes_enter (RE := Thrown (fun s => Any.Past A s F fr) (t.less 1) ve given) e R.taken ⟨fun w => (R.written d w).1, fun w => (R.written d w).2⟩
    (fun h x => quits_iff.2 (Any.held_quits R (F := F) (d0 := d) (fr := fr) (σ := σ) (args := given) (throws h).1 (throws h).2 x)) run fun u h => ⟨_, _, h⟩
  cases o with
  | some v => intro w e; obtain ⟨u, run, deep, back⟩ := all w e; exact ⟨u, run, Any.held_again R no deep back⟩
  | none =>
    intro w e; obtain ⟨u, run, deep, a, x, is, na, nx, ⟨w0, old⟩, new⟩ := all w e
    exact ⟨u, run, a, x, is, na, nx, Any.held_before R no old, Any.held_again R no deep new⟩
end

/-- The variables that a body reads and does not write. -/
theorem of_three {a b c : Value} : Vars.of #[a, b, c] 0 = a ∧ Vars.of #[a, b, c] 1 = b ∧ Vars.of #[a, b, c] 2 = c := ⟨rfl, rfl, rfl⟩

/-- `def pair(xs, ys, v): xs[i] = v; return ys[j]`, for two constants. -/
def pairCode (i j : Int) (p1 p2 q1 q2 q3 : Nat) (n0 n1 n2 : String) (lines : Array Nat) (susp : Bool) : Block :=
  .mk #[.assign #[.sub p1 (.loc 0 n0 q1) (.const (.int i))] (.loc 2 n2 q2), .ret (.sub p2 (.loc 1 n1 q3) (.const (.int j)))] lines susp
/-- `def store(xs, i, v): xs[i] = v; return xs`. -/
def storeCode (p q1 q2 q3 q4 : Nat) (n0 n1 n2 : String) (lines : Array Nat) (susp : Bool) : Block :=
  .mk #[.assign #[.sub p (.loc 0 n0 q1) (.loc 1 n1 q2)] (.loc 2 n2 q3), .ret (.loc 0 n0 q4)] lines susp
/-- `def apply(xs, i, f): xs[i] = f(xs[i]); return xs`. -/
def applyCode (p1 p2 p3 q1 q2 q3 q4 q5 q6 : Nat) (n0 n1 n2 : String) (lines : Array Nat) (susp : Bool) : Block :=
  .mk #[.assign #[.sub p1 (.loc 0 n0 q1) (.loc 1 n1 q2)] (.call p2 (.loc 2 n2 q3) #[.sub p3 (.loc 0 n0 q4) (.loc 1 n1 q5)]), .ret (.loc 0 n0 q6)] lines susp

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (H : Writes X A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G H

/-- **An alias, from the call to the value**: `pair(xs, ys, v)` for two lists that live, **one or two**, and any two constants that name places in them. What is read in `ys` is what the memory after the write has there
(`pair_same`, `pair_apart`). What stood at `xs[i]` ends without code: `old`. -/
theorem pair_call {f xs ys : U} {fd : FuncData} {v z : Value} {i j : Int} {k n p1 p2 q1 q2 q3 : Nat} {n0 n1 n2 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3)
    (slots : 2 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = pairCode i j p1 p2 q1 q2 q3 n0 n1 n2 lines susp) (lx : s.isList xs) (ly : s.isList ys) (some_ : v ≠ .unbound)
    (fits : X.quiet s.isList s.isDict v) (at_ : spot i (s.lists xs).size = some k) (old : X.quiet s.isList s.isDict (s.lists xs)[k]!) (at' : spot j (s.lists ys).size = some n) (there : ((s.put xs k v).lists ys)[n]? = some z) :
    Does (Any.Told A s F d) (callFunc f #[.list xs, .list ys, v] #[]) z (Any.Told A (s.put xs k v) F d) := by
  have R := runtime_of G
  refine told_goes R (o := some z) (ve := f) (given := #[]) fn usual (Any.three_fit (.list lx) (.list ly) fits) room nofun fun fr _ fc _ _ => ⟨Vars.of #[.list xs, .list ys, v], ?_⟩
  have on := Any.on_ F fr (Vars.of #[.list xs, .list ys, v])
  have still (s : Stock) : Still fr (Any.Told A s (opened F fr (Vars.of #[.list xs, .list ys, v])) (d + 1)) := (calls_iff.2 (Any.held_calls R on)).toStill
  have var (s : Stock) {m p : Nat} {nm : String} (lt : m < 3) (real : Vars.of #[.list xs, .list ys, v] m ≠ .unbound) := does_loc (n := nm) (p := p) (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1)))
    (σ := Vars.of #[.list xs, .list ys, v]) (i := m) (by rw [fc]; omega) real
  have size : ((s.put xs k v).lists ys).size = (s.lists ys).size := by
    by_cases e : ys = xs
    · subst e; rw [Stock.put_same]; simp
    · rw [Stock.put_other _ _ _ e]
  rw [fc, code]
  refine does_body (by simp) (still s) (fun e h => by cases h)
    (told_assign_at G H (still s) lx (var s (by omega) some_) (var s (m := 0) (by omega) nofun) (does_const _) rfl (index_int i) at_ old fits) ?_
  exact does_return (by simp) rfl (still _) (still _) (does_at (l := (s.put xs k v).lists ys) (var _ (m := 1) (by omega) nofun) (does_const _) (fun w ⟨_, a, _⟩ => G.holds _ ys w ly a) (Any.held_keeps fun L => G.holds_keeps L ys) (Any.held_keeps fun L => G.pos L p2)
    (by rw [size]; exact at') there)

/-- **Any index, from the call to its end**: `store(xs, i, v)` for any integer `i` (negative, or beyond 64 bits). If it names a place, the call gives `xs`, whose place has `v`; else it raises a **new** `IndexError` with the
message of CPython, and the memory is as it was: nothing was written. -/
theorem store_call {f xs err : U} {fd : FuncData} {v : Value} {i : Int} {p q1 q2 q3 q4 : Nat} {n0 n1 n2 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3)
    (slots : 2 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = storeCode p q1 q2 q3 q4 n0 n1 n2 lines susp) (lx : s.isList xs) (some_ : v ≠ .unbound) (fits : X.quiet s.isList s.isDict v)
    (old : ∀ k, spot i (s.lists xs).size = some k → X.quiet s.isList s.isDict (s.lists xs)[k]!) (error : excT "IndexError" = .cls err) (bad : spot i (s.lists xs).size = none → 2 ≤ s.left ∧ X.mild err) :
    match spot i (s.lists xs).size with
    | some k => Does (Any.Told A s F d) (callFunc f #[.list xs, .int i, v] #[]) (.list xs) (Any.Told A (s.put xs k v) F d)
    | none => Raised (Any.Told A s F d) (callFunc f #[.list xs, .int i, v] #[]) fun e u => Thrown (fun s => Any.Told A s F d) (s.less 1) err #[mkText (farText i)] e u := by
  have R := runtime_of G
  have var (fr : Frame) (fc : fr.code = fd.code) (s : Stock) {m p : Nat} {nm : String} (lt : m < 3) (real : Vars.of #[.list xs, .int i, v] m ≠ .unbound) := does_loc (n := nm) (p := p)
    (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of #[.list xs, .int i, v]) (i := m) (by rw [fc]; omega) real
  have still (fr : Frame) (s : Stock) : Still fr (Any.Told A s (opened F fr (Vars.of #[.list xs, .int i, v])) (d + 1)) := (calls_iff.2 (Any.held_calls R (Any.on_ F fr _))).toStill
  have three := Any.three_fit (Q := X.quiet s.isList s.isDict) (.list lx) (.small (v := .int i) rfl) fits
  cases h : spot i (s.lists xs).size with
  | some k =>
    refine told_goes R (o := some (.list xs)) (ve := f) (given := #[]) fn usual three room nofun fun fr _ fc _ _ => ⟨Vars.of #[.list xs, .int i, v], ?_⟩
    rw [fc, code]
    exact does_body (by simp) (still fr s) (fun e h => by cases h)
      (told_assign_at G H (still fr s) lx (var fr fc s (m := 2) (by omega) some_) (var fr fc s (m := 0) (by omega) nofun) (var fr fc s (m := 1) (by omega) nofun) rfl (index_int i) h (old k h) fits)
      (does_return (by simp) rfl (still fr _) (still fr _) (var fr fc _ (m := 0) (by omega) nofun))
  | none =>
    obtain ⟨more, mild⟩ := bad h
    refine told_goes R (o := none) (t := s) fn usual three room (fun _ => ⟨more, mild⟩) fun fr _ fc _ _ => ⟨Vars.of #[.list xs, .int i, v], ?_⟩
    rw [fc, code]
    exact body_goes (o := none) (B := fun _ => False) (by simp) (still fr s) (fun e h => by cases h)
      (told_assign_far G H error (by omega) (still fr s) lx (var fr fc s (m := 2) (by omega) some_) (var fr fc s (m := 0) (by omega) nofun) (var fr fc s (m := 1) (by omega) nofun) rfl (index_int i) h)

/-- **A function given as an argument, and called**: `apply(xs, i, g)` for a function `g` that something else keeps (`Facts.kept`), and that gives `v` for the item of `xs` at `i`. `g` may change the memory, from `s` to `t`, **`xs` too**:
the place that is written is that of `i` in the list as `g` leaves it. `callee`: what a call of `g` does, whatever frames run. -/
theorem apply_call {f xs g : U} {fd : FuncData} {t : Stock} {x v : Value} {i : Int} {k n p1 p2 p3 q1 q2 q3 q4 q5 q6 : Nat} {n0 n1 n2 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3)
    (slots : 2 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = applyCode p1 p2 p3 q1 q2 q3 q4 q5 q6 n0 n1 n2 lines susp) (lx : s.isList xs) (kept : X.kept g)
    (at_ : spot i (s.lists xs).size = some k) (there : (s.lists xs)[k]? = some x) (callee : ∀ F', Does (Any.Told A s F' (d + 1)) (callFunc g #[x] #[]) v (Any.Told A t F' (d + 1)))
    (lx' : t.isList xs) (at' : spot i (t.lists xs).size = some n) (old : X.quiet t.isList t.isDict (t.lists xs)[n]!) (fits : X.quiet t.isList t.isDict v) :
    Does (Any.Told A s F d) (callFunc f #[.list xs, .int i, .func g] #[]) (.list xs) (Any.Told A (t.put xs n v) F d) := by
  have R := runtime_of G
  refine told_goes R (o := some (.list xs)) (ve := f) (given := #[]) fn usual (Any.three_fit (.list lx) (.small (v := .int i) rfl) (.func kept)) room nofun fun fr _ fc _ _ => ⟨Vars.of #[.list xs, .int i, .func g], ?_⟩
  have calls (s : Stock) : Calls fr (Any.Told A s (opened F fr (Vars.of #[.list xs, .int i, .func g])) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr _))
  have still (s : Stock) := (calls s).toStill
  have var (s : Stock) {m p : Nat} {nm : String} (lt : m < 3) (real : Vars.of #[.list xs, .int i, .func g] m ≠ .unbound) := does_loc (n := nm) (p := p) (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1)))
    (σ := Vars.of #[.list xs, .int i, .func g]) (i := m) (by rw [fc]; omega) real
  rw [fc, code]
  have item := does_at (l := s.lists xs) (p := p3) (var s (m := 0) (p := q4) (nm := n0) (by omega) nofun) (var s (m := 1) (p := q5) (nm := n1) (by omega) nofun) (fun w ⟨_, a, _⟩ => G.holds _ xs w lx a)
    (Any.held_keeps fun L => G.holds_keeps L xs) (Any.held_keeps fun L => G.pos L p3) at_ there
  have value := ends_call (o := .ok v) (p := p2) (calls s) (calls s) (var s (m := 2) (p := q3) (nm := n2) (by omega) nofun) item (callee _)
  exact does_body (by simp) (still s) (fun e h => by cases h) (told_assign_at G H (still t) lx' value (var t (m := 0) (by omega) nofun) (var t (m := 1) (by omega) nofun) rfl (index_int i) at' old fits)
    (does_return (by simp) rfl (still _) (still _) (var _ (m := 0) (by omega) nofun))
omit H in
/-- `def twice(v): return v * 2`, for any integer, whatever frames run. -/
theorem twice_call {g : U} {fd : FuncData} {m : Int} {p q : Nat} {n0 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs g = some fd) (usual : Usual fd.code.info 1) (slots : 0 < fd.code.info.slotNames.size) (room : d < X.limit)
    (code : fd.code.body = .mk #[.ret (.bin p .mult (.loc 0 n0 q) (.const (.int 2)))] lines susp) : Does (Any.Told A s F d) (callFunc g #[.int m] #[]) (.int (m * 2)) (Any.Told A s F d) := by
  have R := runtime_of G
  refine told_goes R (o := some (.int (m * 2))) (ve := g) (given := #[]) fn usual (Any.one_fit (.small rfl)) room nofun fun fr _ fc _ _ => ⟨Vars.of #[.int m], ?_⟩
  have still := (calls_iff.2 (Any.held_calls R (s := s) (d0 := d + 1) (Any.on_ F fr (Vars.of #[.int m])))).toStill
  rw [fc, code]
  exact does_return (by simp) rfl still still (does_arith (op := .mult) rfl (does_loc (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of #[.int m]) (i := 0) (by rw [fc]; exact slots) nofun) (does_const _))
/-- The two together: `apply(xs, i, twice)`, with no hypothesis on a call. -/
theorem apply_twice {f xs g : U} {fd gd : FuncData} {m i : Int} {k p1 p2 p3 q1 q2 q3 q4 q5 q6 p q : Nat} {n0 n1 n2 n3 : String} {lines lines' : Array Nat} {susp susp' : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3)
    (slots : 2 < fd.code.info.slotNames.size) (room : d + 1 < X.limit) (code : fd.code.body = applyCode p1 p2 p3 q1 q2 q3 q4 q5 q6 n0 n1 n2 lines susp) (gn : X.funcs g = some gd) (usual' : Usual gd.code.info 1)
    (slots' : 0 < gd.code.info.slotNames.size) (code' : gd.code.body = .mk #[.ret (.bin p .mult (.loc 0 n3 q) (.const (.int 2)))] lines' susp') (kept : X.kept g) (lx : s.isList xs)
    (at_ : spot i (s.lists xs).size = some k) (there : (s.lists xs)[k]? = some (.int m)) :
    Does (Any.Told A s F d) (callFunc f #[.list xs, .int i, .func g] #[]) (.list xs) (Any.Told A (s.put xs k (.int (m * 2))) F d) :=
  apply_call G H fn usual slots (by omega) code lx kept at_ there (fun _ => twice_call G gn usual' slots' room code') lx at_ (.small (by rw [getElem!_def, there]; rfl)) (.small rfl)
end
/-- `pair(xs, xs, v)` with one index: the new value. -/
theorem pair_same (s : Stock) (xs : U) {k : Nat} (v : Value) (lt : k < (s.lists xs).size) : ((s.put xs k v).lists xs)[k]? = some v := by rw [Stock.put_at _ _ _ _ _ lt]; simp
/-- Two lists: what the other one had, though both may have held the same values. -/
theorem pair_apart (s : Stock) {xs ys : U} (k n : Nat) (v : Value) (ne : ys ≠ xs) : ((s.put xs k v).lists ys)[n]? = (s.lists ys)[n]? := by rw [Stock.put_other _ _ _ ne]

-- ------------------------------------------------------------
-- The laws hold with those of `Ground`
-- ------------------------------------------------------------

namespace Model
/-- The write in the machine `running`: what stood there ends, and gives the alert if a finalizer runs. -/
noncomputable def puts (X : Facts) (r : U) (k : Nat) (v : Value) (w : Store) : Store := { w.ends X (· = (w.lists r)[k]!) with lists := w.lists.at r ((w.lists r).set! k v) }

/-- **All the laws of `Writes` hold with those of `Ground`** (`Model.ground`), of `Hosts` (`Model.hosts`) and of `Stands` (`Model.stands`): the same machine, the same worlds. -/
theorem writes (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) : Any.Writes (running X names ve args) (puts X) X (Tells X names) where
  put_ L r k v w is lt old fits h := by
    have same : w.lists = L.lists := h.1.1.1
    have quiet : w.ends X (· = (w.lists r)[k]!) = w := h.2.alone (h.2.quiet (by rw [same]; exact old))
    unfold puts
    rw [quiet]
    refine ⟨⟨⟨by show w.lists.at r _ = _; rw [same]; rfl, h.1.1.2⟩, h.1.2⟩, ?_⟩
    obtain ⟨p, il, id, ix, calm, ⟨a, b, c⟩, rest⟩ := h.2
    refine ⟨p, il, id, ix, ⟨fun u hu x m => ?_, calm.dicts, calm.excs⟩, ⟨a, b, c⟩, rest⟩
    dsimp only at m
    by_cases e : u = r
    · subst e
      rw [Heap.at_same, Array.set!_eq_setIfInBounds] at m
      rcases Array.mem_or_eq_of_mem_setIfInBounds m with m | rfl
      · exact calm.lists u hu x m
      · exact fits.mono a b
    · rw [Heap.at_other _ _ e] at m; exact calm.lists u hu x m
  order_keeps L w h := h

/-- **The law without its word on what stood there is refused.** Any value may go in, and any may be written over: then no world has anything told of a list that is not empty. `loud`: a class of which nothing is told, whose
instances may have `__del__`. -/
theorem old_write_refused (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (c : U) (loud : ¬X.tame c) (loud' : ¬X.mild c) (A : Life → Store → Prop)
    (quiet : ∀ L w, A L w → ((running X names ve args).attending w).1 = false) (holds : ∀ (L : Life) r w, L.isList r → A L w → w.lists r = L.lists r)
    (write : ∀ (L : Life) r k v w, L.isList r → k < (L.lists r).size → A L w → A (L.list r ((L.lists r).set! k v)) (puts X r k v w))
    (L : Life) (r : U) (is : L.isList r) (some_ : 0 < (L.lists r).size) (w : Store) : ¬A L w := fun h => by
  have one := write L r 0 (.obj (.cls c) c .unbound) w is some_ h
  have here := holds (L.list r _) r _ is one
  have two := quiet _ _ (write (L.list r _) r 0 .none _ is (by simp only [Life.list, Heap.at_same]; simpa using some_) one)
  have alert : (puts X r 0 .none (puts X r 0 (.obj (.cls c) c .unbound) w)).alert = true := by
    refine Store.ends_some (v := .obj (.cls c) c .unbound) ?_ (.inst loud loud')
    rw [here]; simp [Life.list, Heap.at_same, some_]
  have : (_ || _) = false := two
  rw [alert] at this; cases this
/-- **So is one where every list sees the write**, as if two lists that hold the same values were one: the machine has a world for two lists, and the other one holds what it held. -/
theorem copied_refused (X : Facts) {xs ys : U} (ne : ys ≠ xs) (k : Nat) (v : Value) (w : Store) (lt : k < (w.lists xs).size) (new : (w.lists xs)[k]! ≠ v) (alike : w.lists ys = w.lists xs) :
    (puts X xs k v w).lists ys ≠ (puts X xs k v w).lists xs := by
  show w.lists.at xs _ ys ≠ w.lists.at xs _ xs
  rw [Heap.at_same, Heap.at_other _ _ ne, alike]
  intro e
  have := congrArg (·[k]!) e
  simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_self_of_lt lt] at this
  exact new (by rw [getElem!_def]; exact this)
end Model
end LeanPython.VM.Kernel
