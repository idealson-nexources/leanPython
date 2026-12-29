/- New cells: lists and dicts written out, an instance made by its class, and `run`, which makes all that `mixed` is given. After `KernelInit.lean`; nothing of the program imports this
file. `docs/kernel.md`. -/
import LeanPython.VM.KernelInit
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp CmpOp)

/-- What a program can tell of the memory: the variables of its frame, what the lists and the dicts hold, by their names, which cells are lists and dicts that live, and the arguments of the exceptions
that live (`none`: nothing is said). `left`: at least so many objects can be made before the interpreter looks up from the program: it counts them (`Gc.tick`), and every 1024 of them it has something
to do between two statements (`attending`), of which these theorems say nothing. **No world has quiet for ever**: what makes an object takes one off, and asks that there be one. Of any other cell, `lists` and `dicts` say nothing. `handled`: the exception that is handled there, `None` outside of every clause. -/
structure Stock where
  vars : Vars
  lists : Heap
  dicts : U → Pairs
  isList : U → Prop
  isDict : U → Prop
  excs : U → Option (Array Value)
  left : Nat
  handled : Value := .none
def Stock.live (s : Stock) (u : U) : Prop := s.isList u ∨ s.isDict u ∨ s.excs u ≠ none

/-- `f`, but for `r`. -/
noncomputable def under {α : Type} (f : U → α) (r : U) (x : α) : U → α := by classical exact fun u => if u = r then x else f u
theorem under_same {α : Type} (f : U → α) (r : U) (x : α) : under f r x r = x := by simp [under]
theorem under_other {α : Type} (f : U → α) {r u : U} (x : α) (ne : u ≠ r) : under f r x u = f u := by simp [under, ne]

namespace Stock
def set (s : Stock) (i : Nat) (v : Value) : Stock := { s with vars := s.vars.set i v }
/-- `n` objects more were made, of which nothing is said. -/
def less (s : Stock) (n : Nat) : Stock := { s with left := s.left - n }
/-- The exception `e` is handled: a clause has taken it. -/
def catch_ (s : Stock) (e : Value) : Stock := { s with handled := e }
/-- One cell more, `r`, that holds this list; this dict. It is one object. -/
noncomputable def list (s : Stock) (r : U) (a : Array Value) : Stock := { s with lists := s.lists.at r a, isList := fun u => s.isList u ∨ u = r, left := s.left - 1 }
noncomputable def dict (s : Stock) (r : U) (l : Pairs) : Stock := { s with dicts := under s.dicts r l, isDict := fun u => s.isDict u ∨ u = r, left := s.left - 1 }
/-- The cell `x` holds the arguments `a` of an exception. -/
noncomputable def said (s : Stock) (x : U) (a : Array Value) : Stock := { s with excs := under s.excs x (some a) }
/-- One exception more, whose arguments are `args`: what the cell `x` holds of it, and its attributes, the dict `a`, where nothing is. It is one object: its attributes are what is counted. -/
noncomputable def thrown (s : Stock) (a x : U) (args : Array Value) : Stock := (s.said x args).dict a []
/-- The dict `r`, which lived already, holds `l` now, and the lists `h`. -/
noncomputable def now (s : Stock) (h : Heap) (r : U) (l : Pairs) : Stock := { s with lists := h, dicts := under s.dicts r l }

theorem live_list (s : Stock) (r u : U) (a : Array Value) : (s.list r a).live u ↔ s.live u ∨ u = r := by simp only [live, list]; exact or_right_comm
theorem live_dict (s : Stock) (r u : U) (l : Pairs) : (s.dict r l).live u ↔ s.live u ∨ u = r := by simp only [live, dict]; grind
theorem live_said (s : Stock) (x u : U) (a : Array Value) : (s.said x a).live u ↔ s.live u ∨ u = x := by
  simp only [live, said]; by_cases h : u = x <;> simp [under, h]
theorem live_thrown (s : Stock) (a x u : U) (args : Array Value) : (s.thrown a x args).live u ↔ s.live u ∨ u = x ∨ u = a := by
  rw [thrown, live_dict, live_said, or_assoc]
/-- **The cells that lived keep what they held**: a new one is none of them. -/
theorem list_old (s : Stock) {r u : U} (a : Array Value) (new : ¬s.live r) (old : s.live u) : (s.list r a).lists u = s.lists u ∧ (s.list r a).dicts u = s.dicts u :=
  ⟨Heap.at_other _ _ fun e => new (e ▸ old), rfl⟩
theorem dict_old (s : Stock) {r u : U} (l : Pairs) (new : ¬s.live r) (old : s.live u) : (s.dict r l).lists u = s.lists u ∧ (s.dict r l).dicts u = s.dicts u :=
  ⟨rfl, under_other _ _ fun e => new (e ▸ old)⟩
end Stock

/-- **A new exception**: an instance of the class `ve`, and none of its cells is one of those that live. Which one it is, the memory chooses, each time that one is made. -/
def Fresh (s : Stock) (ve : U) (e : Value) : Prop := ∃ a x, e = .obj (.cls ve) a (.exc x) ∧ ¬s.live a ∧ ¬s.live x
/-- An exception of the class `ve` whose cells are told: its attributes, and its arguments. **Only such a one can be let go of** without a program that runs: of another one, nobody says what ends with it. -/
def Stock.Met (s : Stock) (ve : U) (e : Value) : Prop := ∃ a x, e = .obj (.cls ve) a (.exc x) ∧ s.isDict a ∧ s.excs x ≠ none
/-- What `s` tells of dicts and of exceptions, `t` tells too, and the same exception is handled there. -/
def Stock.Under (s t : Stock) : Prop := (∀ u, s.isDict u → t.isDict u) ∧ (∀ u, s.excs u ≠ none → t.excs u ≠ none) ∧ s.handled = t.handled
/-- What `s` tells of dicts and of exceptions, `t` tells, and no more; the same one is handled. -/
def Stock.Alike (s t : Stock) : Prop := s.dicts = t.dicts ∧ s.isList = t.isList ∧ s.isDict = t.isDict ∧ s.excs = t.excs ∧ s.handled = t.handled
/-- `e` is new and of the class `ve`, its arguments are `args` (its text, if they are one text), and the world is as `P` says: what lived is as it was, the exceptions made earlier too.
**There was a world of `s` before**: what the dicts hold there is of what `s` tells, not of the new cells, so that these can be forgotten. -/
def Thrown {W : Type} (P : Stock → W → Prop) (s : Stock) (ve : U) (args : Array Value) (e : Value) (w : W) : Prop :=
  ∃ a x, e = .obj (.cls ve) a (.exc x) ∧ ¬s.live a ∧ ¬s.live x ∧ (∃ w0, P s w0) ∧ P (s.thrown a x args) w
theorem Thrown.fresh {W : Type} {P : Stock → W → Prop} {s : Stock} {ve : U} {args : Array Value} {e : Value} {w : W} (h : Thrown P s ve args e w) : Fresh s ve e :=
  let ⟨a, x, is, na, nx, _⟩ := h; ⟨a, x, is, na, nx⟩

theorem Stock.met_thrown (s : Stock) (ve a x : U) (args : Array Value) : (s.thrown a x args).Met ve (.obj (.cls ve) a (.exc x)) :=
  ⟨a, x, rfl, .inr rfl, by simp [Stock.thrown, Stock.said, Stock.dict, under]⟩

/-- What depends on which cells are lists and which are dicts: the values that a program may put somewhere, the dicts that it may make (`Quiet`, `KernelRuntime.lean`). -/
abbrev Kinds (α : Type) : Type := (U → Prop) → (U → Prop) → α → Prop

/-- From the worlds of `s`, `x` ends by a value, in the worlds of some `s'`, and `Φ` says what these two are. For a value that is not known beforehand: which cell is new, the memory
chooses. -/
def Makes {α : Type} (P : Stock → World → Prop) (s : Stock) (x : M α) (Φ : α → Stock → Prop) : Prop := ∀ w, P s w → ∃ a s' t, view x w = .ok a t ∧ Φ a s' ∧ P s' t

section
variable {α β : Type} {P : Stock → World → Prop} {s : Stock}
theorem makes_bind {x : M α} {f : α → M β} {Φ : α → Stock → Prop} {Ψ : β → Stock → Prop} (one : Makes P s x Φ) (more : ∀ a s', Φ a s' → Makes P s' (f a) Ψ) : Makes P s (x >>= f) Ψ := by
  intro w pw; obtain ⟨a, s1, t, run, h, pt⟩ := one w pw; obtain ⟨b, s2, u, run', h', pu⟩ := more a s1 h t pt
  exact ⟨b, s2, u, by simp only [view_bind, run, End.next, run'], h', pu⟩
theorem makes_does {x : M α} {a : α} {s' : Stock} {Φ : α → Stock → Prop} (one : Does (P s) x a (P s')) (is : Φ a s') : Makes P s x Φ := fun w pw => by
  obtain ⟨t, run, pt⟩ := one w pw; exact ⟨a, s', t, run, is, pt⟩
theorem makes_then {x : M α} {f : α → M β} {a : α} {s' : Stock} {Ψ : β → Stock → Prop} (one : Does (P s) x a (P s')) (more : Makes P s' (f a) Ψ) : Makes P s (x >>= f) Ψ :=
  makes_bind (Φ := fun b t => b = a ∧ t = s') (makes_does one ⟨rfl, rfl⟩) fun _ _ ⟨e, e'⟩ => by subst e e'; exact more
theorem makes_weak {x : M α} {Φ Ψ : α → Stock → Prop} (one : Makes P s x Φ) (weak : ∀ a s', Φ a s' → Ψ a s') : Makes P s x Ψ := fun w pw => by
  obtain ⟨a, s', t, run, h, pt⟩ := one w pw; exact ⟨a, s', t, run, weak _ _ h, pt⟩
end

/-- **What a new cell is.** `tick` counts an object: one less can be made after it. `mkU` gives a cell that is none of those that live, and holds what it was given; the others are as they were, and so is the rest of what `P` tells.
`mkList`, `newDict` and `newAttrsOf` run `Gc.tick`, then `mkU`. `T`: the dicts whose table is right. **`Fit`: the values whose end runs no code**, in a world with these lists and these dicts: a new list with others
would run one when it is let go of. -/
structure News (T : Kinds Dict) (Fit : Kinds Value) (P : Stock → World → Prop) : Prop where
  tick : ∀ s : Stock, 0 < s.left → Leads (P s) (Gc.tick 0) (P (s.less 1))
  list_new : ∀ s (a : Array Value) w, P s w → ¬s.live (mkU a w).val
  list_ : ∀ (s : Stock) (a : Array Value) w, P (s.less 1) w → (∀ v ∈ a, Fit s.isList s.isDict v) → P (s.list (mkU a w).val a) (after (mkU a) w)
  dict_new : ∀ s (d : Dict) w, P s w → T s.isList s.isDict d → Cols d → Keyed (pairs d) → ¬s.live (mkU d w).val
  dict_ : ∀ (s : Stock) (d : Dict) w, P (s.less 1) w → T s.isList s.isDict d → Cols d → Keyed (pairs d) → P (s.dict (mkU d w).val (pairs d)) (after (mkU d) w)
  light : ∀ l d v, light v = true → Fit l d v

section
variable {T : Kinds Dict} {Fit : Kinds Value} {P : Stock → World → Prop} (news : News T Fit P) {s : Stock} (more : 0 < s.left)
include news more
theorem makes_list (a : Array Value) (fits : ∀ v ∈ a, Fit s.isList s.isDict v) : Makes P s (liftM (mkList a)) fun v s' => ∃ r, v = .list r ∧ ¬s.live r ∧ s' = s.list r a := fun w pw =>
  ⟨_, _, _, view_lift (mkList a) w, ⟨_, rfl, news.list_new (s.less 1) a _ (news.tick s more w pw), rfl⟩, news.list_ s a _ (news.tick s more w pw) fits⟩
theorem makes_newDict (d : Dict) (t : T s.isList s.isDict d) (c : Cols d) (k : Keyed (pairs d)) : Makes P s (liftM (newDict d)) fun v s' => ∃ r, v = .dict r ∧ ¬s.live r ∧ s' = s.dict r (pairs d) := fun w pw =>
  ⟨_, _, _, view_lift (newDict d) w, ⟨_, rfl, news.dict_new (s.less 1) d _ (news.tick s more w pw) t c k, rfl⟩, news.dict_ s d _ (news.tick s more w pw) t c k⟩
end

/-- The empty dict that has room for `n` and begins with the keys of `t`. -/
theorem like_bare (t : Dict) (n : Nat) : Cols (t.like n) ∧ pairs (t.like n) = [] := by
  have e : pairs (t.like n) = [] := by simp [pairs, zipped, Dict.like]
  exact ⟨⟨⟨by simp [Dict.like], by rw [e]; rfl, fun i _ h => absurd h (by simp [Dict.like])⟩, by simp [Dict.like]⟩, e⟩
theorem keyed_nil : Keyed [] := ⟨by simp [keys], by simp [keys]⟩

-- ------------------------------------------------------------
-- `[…]` and `{…}` in a program
-- ------------------------------------------------------------

/-- What the display of a dict asks besides: `Dict.begin` gives an empty dict, `odd`: where the first look at the table is `unsure`, the loop of `find` compares each key with the same hash
and finds the same place (a `partial` loop, opaque to the kernel; `Shows.find` proves the rest of `find`), and the rest leaves `P` alone. -/
structure Shows (T : Dict → Prop) (Fit : Value → Prop) (P : World → Prop) : Prop where
  tables : Tables T Fit
  begin_ : ∀ h n w, P w → T (Dict.begin h n w).val
  begin_keeps : ∀ h n, Keeps P (Dict.begin h n)
  /-- Of a right dict: the next one takes its keys, without a look at them. -/
  finish_keeps : ∀ d h n, T d → Keeps P (Dict.finish d h n)
  more_keeps : ∀ k, Keeps P (oneMore k)
  held_keeps : ∀ k, Keeps P (held k)
  next_keeps : ∀ (d : Dict) h s, Keeps P (d.nextIs h s)
  fill : ∀ d s (h : Plain s) v w, P w → T d → Keyed (pairs d) → place d (.str s (h := h)) = none → (d.nextIs (hashStr s) s w).val = true → v ≠ .unbound → Fit v → d.vals.size < 0x10000 → T (d.fill v)
  odd : ∀ d k, T d → Keyed (pairs d) → plain k = true → d.findFast (hashOf k) k = Dict.unsure → Does P (d.find (hashOf k) k eqv) (place d k) P

/-- **`Dict.find` finds**, with its equation: a dict whose table is right, a key that is a text or an integer. -/
theorem Shows.find {T : Dict → Prop} {Fit : Value → Prop} {P : World → Prop} (shows : Shows T Fit P) (d : Dict) (k : Value) (t : T d) (ke : Keyed (pairs d)) (pk : plain k = true) :
    Does P (d.find (hashOf k) k eqv) (place d k) P := by
  by_cases odd : d.findFast (hashOf k) k = Dict.unsure
  · exact shows.odd d k t ke pk odd
  have q := (shows.tables.find d k t ke pk).resolve_left odd
  intro w pw
  refine ⟨w, ?_, pw⟩
  rw [Dict.find.eq_def]; simp only [q]
  cases at_ : place d k with
  | none => simp only [nowhere_is, ↓reduceIte, view_pure]
  | some i =>
    obtain ⟨a, b⟩ := index_small i (Nat.lt_trans (place_there d k i at_).1 (shows.tables.small d t))
    simp only [a, b, ↓reduceIte, view_pure]

/-- `raise` where no exception is handled: `setContext` does nothing. (Else its loop `cut` walks the chain of the contexts: `partial`, opaque to the kernel.) -/
theorem context_none (e : Value) : setContext e .none = pure () := by unfold setContext; rfl

section
variable {T : Dict → Prop} {Fit : Value → Prop} {P : World → Prop}

theorem view_test {α : Type} (x : BaseIO Bool) (a b : M α) (t : Bool) (w : World) (e : (x w).val = t) :
    view (do if ← x then a else b) w = view (if t = true then a else b) (after x w) := by simp only [← e, view_bind, view_lift, End.next]
theorem begin_bare (h : UInt64) (n : Nat) (w : World) : Cols (Dict.begin h n w).val ∧ pairs (Dict.begin h n w).val = [] := like_bare ..

/-- `d[k] = v` for a text that is not there, in a dict that nobody has yet: the pair goes last, whichever way the code takes. -/
theorem does_dictSet (shows : Shows T Fit P) {d : Dict} {k v : Value} (t : T d) (c : Cols d) (ke : Keyed (pairs d)) (pk : plain k = true) (new : look (pairs d) k = none) (is : v ≠ .unbound)
    (fits : Fit k) (fits' : Fit v) (small : d.vals.size < 0x10000) : ∀ w, P w → ∃ e u, view (dictSet d k v) w = .ok e u ∧ (T e ∧ Cols e ∧ pairs e = pairs d ++ [(k, v)]) ∧ P u := by
  have none_ : place d k = none := (place_none _ _).2 new
  have hash : Does P (hashKey k) (hashOf k) P := by
    unfold hashKey
    intro w pw
    refine ⟨after (held (oneMore k w).val) (after (oneMore k) w), ?_, shows.held_keeps _ _ (shows.more_keeps _ _ pw)⟩
    simp only [view_bind, view_lift, hashV_eq k pk, view_pure, End.next]
  have rest : Does P (do match ← d.find (hashOf k) k eqv with | some i => return d.setAt i v | none => return d.push (hashOf k) k v) (d.push (hashOf k) k v) P := by
    refine does_bind (shows.find d k t ke pk) ?_
    rw [none_]; exact does_pure _
  have pushed := push_pairs d c (hashOf k) k v is
  have last : T (d.push (hashOf k) k v) := shows.tables.push d k v t ke pk none_ is fits fits' small
  intro w pw
  unfold dictSet
  obtain ⟨u, run, pu⟩ := hash w pw
  simp only [view_bind, run, End.next]
  split
  · next s ps =>
    cases q : (d.nextIs (hashOf (.str s (h := ps))) s u).val with
    | true =>
      have at_ := nextIs_key d _ s u q
      rw [mkText_plain ps] at at_
      have f := fill_pairs d c _ v at_ is
      refine ⟨d.fill v, _, ?_, ⟨shows.fill d s ps v u pu t ke none_ q is fits' small, f.2, f.1⟩, shows.next_keeps d (hashOf (.str s (h := ps))) s u pu⟩
      exact (view_test _ _ _ _ _ q).trans (view_pure ..)
    | false =>
      obtain ⟨z, more, pz⟩ := rest _ (shows.next_keeps d (hashOf (.str s (h := ps))) s u pu)
      refine ⟨_, z, ?_, ⟨last, pushed.2, pushed.1⟩, pz⟩
      exact (view_test _ _ _ _ _ q).trans more
  · obtain ⟨z, more, pz⟩ := rest _ pu
    exact ⟨_, z, more, ⟨last, pushed.2, pushed.1⟩, pz⟩

theorem keyed_snoc {l : Pairs} {k v : Value} (ke : Keyed l) (pk : plain k = true) (new : look l k = none) : Keyed (l ++ [(k, v)]) := by
  have out := (look_none ke pk).1 new
  refine ⟨fun x m => ?_, ?_⟩
  · simp only [keys, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at m
    rcases m with m | rfl
    · exact ke.all x m
    · exact pk
  · simp only [keys, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨ke.once, by simp, fun a m b n => ?_⟩
    simp only [List.mem_singleton] at n
    exact fun e => out (by rw [← n, ← e]; exact m)
end

section
variable {fr : Frame} {T : Kinds Dict} {Fit : Kinds Value} {P : Stock → World → Prop} {s : Stock}

theorem const_eval (fr : Frame) (v : Value) (w : World) : view (eval fr (.const v)) w = .ok v w := by rw [eval.eq_1, evalB.eq_def]; exact view_pure ..
theorem each_const (l : List Int) (f : LeanPython.VM.E → Array Value → M (ForInStep (Array Value)))
    (h : ∀ n r w, view (f (.const (.int n)) r) w = .ok (.yield (r.push (.int n))) w) : ∀ (a : Array Value) w,
    view (forIn (l.map fun n => LeanPython.VM.E.const (.int n)) a f) w = .ok (a ++ (l.map Value.int).toArray) w := by
  induction l with
  | nil => intro a w; simp [view_pure]
  | cons n l ih => intro a w; simp only [List.map_cons, List.forIn_cons, view_bind, h, End.next]; rw [ih]; simp
/-- **`[1]`, `[2, -1, 4]`**: a new cell, with these integers. -/
theorem makes_ints (ns : List Int) (news : News T Fit P) (more : 0 < s.left) :
    Makes P s (quick evalB fr (.list (ns.map fun n => LeanPython.VM.E.const (.int n)).toArray)) fun x s' => ∃ r, x = .list r ∧ ¬s.live r ∧ s' = s.list r (ns.map Value.int).toArray := by
  show Makes P s (evalB fr _) _
  rw [evalB.eq_def]
  simp only
  rw [evalRare.eq_def]
  simp only
  refine makes_then (a := (ns.map Value.int).toArray) (s' := s) (fun w pw => ⟨w, ?_, pw⟩) (makes_list news more _ fun v m => ?_)
  rotate_left
  · simp only [List.mem_toArray, List.mem_map] at m
    obtain ⟨n, -, rfl⟩ := m; exact news.light _ _ _ rfl
  rw [evalStar.eq_def]
  simp only [List.forIn_toArray, view_bind]
  rw [each_const ns _ (fun n r w => ?_)]
  · simp [End.next, view_pure]
  · rw [view_bind, const_eval]; exact view_pure ..

/-- **`{k1: x, k2: y}`** with texts as keys, all different: a new cell, with these pairs in this order. -/
theorem makes_two {p : Nat} {k1 k2 : String} {h1 : Plain k1} {h2 : Plain k2} {e1 e2 : LeanPython.VM.E} {x y : Value} (news : News T Fit P) (more : 0 < s.left) (shows : Shows (T s.isList s.isDict) (Fit s.isList s.isDict) (P s))
    (pos : ∀ q, Keeps (P s) (setPos q)) (ne : same (.str k1 (h := h1)) (.str k2 (h := h2)) = false) (is : x ≠ .unbound) (is' : y ≠ .unbound)
    (fits : ∀ v ∈ [.str k1 (h := h1), .str k2 (h := h2), x, y], Fit s.isList s.isDict v)
    (one : Does (P s) (eval fr e1) x (P s)) (two : Does (P s) (eval fr e2) y (P s)) :
    Makes P s (quick evalB fr (.dict p #[(some (.const (.str k1 (h := h1))), e1), (some (.const (.str k2 (h := h2))), e2)])) fun v s' =>
      ∃ r, v = .dict r ∧ ¬s.live r ∧ s' = s.dict r [(.str k1 (h := h1), x), (.str k2 (h := h2), y)] := by
  show Makes P s (evalB fr _) _
  rw [evalB.eq_def]
  simp only
  rw [evalRare.eq_def]
  simp only [List.getElem?_toArray, List.getElem?_cons_zero]
  intro w pw
  generalize ha : (p.toUInt64 * 0x9E3779B97F4A7C15 : UInt64) >>> 40 = h
  generalize hn : (#[(some (LeanPython.VM.E.const (.str k1 (h := h1))), e1), (some (LeanPython.VM.E.const (.str k2 (h := h2))), e2)]).size = n
  have t0 := shows.begin_ h n w pw
  have p0 := shows.begin_keeps h n w pw
  obtain ⟨c0, b0⟩ := begin_bare h n w
  obtain ⟨w1, r1, p1⟩ := one _ p0
  obtain ⟨d1, w2, r2, ⟨t1, c1, b1⟩, p2⟩ := does_dictSet shows (k := .str k1 (h := h1)) t0 c0 (by rw [b0]; exact keyed_nil) rfl (by rw [b0]; rfl) is (fits _ (by simp)) (fits _ (by simp))
    (Nat.lt_of_le_of_lt c0.tight (by rw [c0.live, b0]; decide)) _ (pos p _ p1)
  have k_1 : Keyed (pairs d1) := by rw [b1, b0]; exact keyed_snoc keyed_nil rfl rfl
  obtain ⟨w3, r3, p3⟩ := two _ p2
  obtain ⟨d2, w4, r4, ⟨t2, c2, b2⟩, p4⟩ := does_dictSet shows (k := .str k2 (h := h2)) t1 c1 k_1 rfl (by rw [b1, b0]; simp [look, ne]) is' (fits _ (by simp)) (fits _ (by simp))
    (Nat.lt_of_le_of_lt c1.tight (by rw [c1.live, b1, b0]; simp)) _ (pos p _ p3)
  have k_2 : Keyed (pairs d2) := by rw [b2]; exact keyed_snoc k_1 rfl (by rw [b1, b0]; simp [look, ne])
  have pairs_ : view (evalPairs p #[(some (.const (.str k1 (h := h1))), e1), (some (.const (.str k2 (h := h2))), e2)] 0 (Dict.begin h n w).val fr) (after (Dict.begin h n) w) = .ok d2 w4 := by
    rw [evalPairs.eq_def]
    simp only [List.getElem?_toArray, List.getElem?_cons_zero]
    simp only [view_bind, const_eval, r1, End.next, view_lift (setPos p), r2]
    rw [evalPairs.eq_def]
    simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero]
    simp only [view_bind, const_eval, r3, End.next, view_lift (setPos p), r4]
    rw [evalPairs.eq_def]
    simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_nil, view_pure]
  obtain ⟨v, s', u, r5, h5, p5⟩ := makes_newDict news more d2 t2 c2 k_2 _ (shows.finish_keeps d2 h n t2 _ p4)
  refine ⟨v, s', u, ?_, by simpa [b2, b1, b0] using h5, p5⟩
  simp only [view_bind, view_lift (Dict.begin h n), pairs_, End.next, view_lift (Dict.finish d2 h n)]
  simpa only [view_bind, view_pure] using r5
end

-- ------------------------------------------------------------
-- `C(x, y)`, for a class written in Python with an `__init__` and no `__new__`
-- ------------------------------------------------------------

/-- The record of a class with no metaclass, no `__slots__`, no `__del__`, not abstract. Its `keys` are the names that its instances had, and no value: the first instance teaches them, so
the record is not one and the same all along. -/
structure Ordinary (T : Dict → Prop) (cd : ClassData) : Prop where
  meta_ : cd.mcls = .unbound
  native : cd.native = false
  noNew : cd.noNew = false
  tpNew : cd.tpNew = .unbound
  hasDel : cd.hasDel = false
  nslots : cd.nslots = 0
  abstract_ : cd.abstract = false
  hadNew : cd.hadNew = false
  bare : cd.keys.vals = #[] ∧ cd.keys.live = 0
  /-- The table that the dict of a new instance begins with. -/
  keys_ : T (if cd.keys.ks.isEmpty then cd.keys else cd.keys.like cd.keys.ks.size)
/-- What the interpreter finds of the class `c`: its record, the `__new__` of `object` and its own `__init__`, `f`. -/
structure Classes (c f q : U) (qD : NFn) (T : Dict → Prop) (P : World → Prop) : Prop where
  hook : ∀ w, P w → (callHook.get w).val = callAny
  hook_keeps : Keeps P callHook.get
  cls : ∀ w, P w → Ordinary T (rdCls c w).val
  cls_keeps : Keeps P (rdCls c)
  new_ : ∀ w, P w → (lookupMro (.cls c) "__new__" w).val = some (.bi "__new__" 0 q)
  new_keeps : Keeps P (lookupMro (.cls c) "__new__")
  init_ : ∀ w, P w → (lookupMro (.cls c) "__init__" w).val = some (.func f)
  init_keeps : Keeps P (lookupMro (.cls c) "__init__")
  newD_ : ∀ w, P w → (rdFn q w).val = qD
  newD_keeps : Keeps P (rdFn q)
  owner : isCls qD.owner objectT = true
  others : isCls (.cls c) typeT = false

/-- What `newAttrsOf` does once it has the keys of the class. -/
def attrsFrom (t : Dict) : BaseIO U := mkU (if t.ks.isEmpty then t else t.like t.ks.size)

section
variable {fr : Frame} {T : Kinds Dict} {Fit : Kinds Value} {P : Stock → World → Prop} {s : Stock} {c f q : U} {qD : NFn}

theorem Ordinary.first {T : Dict → Prop} {cd : ClassData} (k : Ordinary T cd) : let d := if cd.keys.ks.isEmpty then cd.keys else cd.keys.like cd.keys.ks.size
    pairs d = [] ∧ Cols d ∧ Keyed (pairs d) := by
  have e : pairs (if cd.keys.ks.isEmpty then cd.keys else cd.keys.like cd.keys.ks.size) = [] ∧ Cols (if cd.keys.ks.isEmpty then cd.keys else cd.keys.like cd.keys.ks.size) := by
    split
    · have e : pairs cd.keys = [] := by simp [pairs, zipped, k.bare.1]
      exact ⟨e, ⟨⟨by simp [k.bare.1], by rw [e, k.bare.2]; rfl, fun i _ h => absurd h (by simp [k.bare.1])⟩, by simp [k.bare.1]⟩⟩
    · exact ⟨(like_bare ..).2, (like_bare ..).1⟩
  have ke : Keyed (pairs (if cd.keys.ks.isEmpty then cd.keys else cd.keys.like cd.keys.ks.size)) := by rw [e.1]; exact keyed_nil
  exact ⟨e.1, e.2, ke⟩

theorem newAttrs_eq (c : U) (w : World) :
    newAttrsOf c w = attrsFrom (rdCls c (after (Gc.tick 0) w)).val.keys (after (rdCls c) (after (Gc.tick 0) w)) := rfl

/-- To go on with what a primitive gives, of which only `Q` is known. -/
theorem makes_from {α β : Type} {x : BaseIO α} {Q : α → Prop} {g : α → M β} {Φ : β → Stock → Prop} (val : ∀ w, P s w → Q (x w).val) (keeps : Keeps (P s) x)
    (more : ∀ a, Q a → Makes P s (g a) Φ) : Makes P s (liftM x >>= g) Φ := fun w pw => by
  obtain ⟨b, s', t, run, h, pt⟩ := more _ (val w pw) _ (keeps w pw)
  refine ⟨b, s', t, ?_, h, pt⟩
  simp only [view_bind, view_lift, End.next]; exact run

/-- **A new instance has a new dict, and nothing in it.** `newAttrsOf` counts, reads the class, then asks for the cell. -/
theorem makes_newObj (news : News T Fit P) (more : 0 < s.left) (k : Classes c f q qD (T s.isList s.isDict) (P s)) (k' : Classes c f q qD (T s.isList s.isDict) (P (s.less 1))) :
    Makes P s (newObj (.cls c) .unbound) fun v s' => ∃ d, v = .obj (.cls c) d .unbound ∧ ¬s.live d ∧ s' = s.dict d [] := by
  have attrs : Makes P s (liftM (newAttrsOf c)) fun d s' => ¬s.live d ∧ s' = s.dict d [] := by
    intro w pw
    have p0 := news.tick s more w pw
    have p1 := k'.cls_keeps _ p0
    have cd := k'.cls _ p0
    obtain ⟨e, cols, ke⟩ := cd.first
    have one := news.dict_new (s.less 1) _ _ p1 cd.keys_ cols ke
    have two := news.dict_ s _ _ p1 cd.keys_ cols ke
    rw [e] at two
    refine ⟨_, _, _, ?_, ⟨one, rfl⟩, two⟩
    rw [view_lift]
    simp only [newAttrs_eq]; rfl
  unfold newObj
  refine makes_from k.cls k.cls_keeps fun cd k' => ?_
  simp [k'.nslots, k'.hasDel, -bind_pure_comp]
  refine makes_bind attrs fun d s' ⟨new, e⟩ => ?_
  exact fun w pw => ⟨_, s', w, view_pure _ w, ⟨d, rfl, new, e⟩, pw⟩

/-- **`C(x, y)`**: a new instance, which `__init__` gets first, and which is the value. `init`: what `__init__` does of it. -/
theorem makes_instance {x y : Value} {s2 : U → Stock} (news : News T Fit P) (more : 0 < s.left) (k : ∀ s : Stock, Classes c f q qD (T s.isList s.isDict) (P s)) (calls : ∀ s, Calls fr (P s))
    (init : ∀ d, ¬s.live d → Does (P (s.dict d [])) (callFunc f #[.obj (.cls c) d .unbound, x, y] #[]) .none (P (s2 d))) :
    Makes P s (callV fr (.cls c) #[x, y]) fun v s' => ∃ d, v = .obj (.cls c) d .unbound ∧ ¬s.live d ∧ s' = s2 d := by
  have k0 := k s
  have quiet : Does (P s) (liftM attending) false (P s) := does_read (calls s).quiet (calls s).quiet_keeps
  have low : Does (P s) (liftM stackLow) false (P s) := does_read (calls s).room (calls s).room_keeps
  rw [callV.eq_def]
  refine makes_then quiet ?_
  simp [-bind_pure_comp]
  refine makes_then low ?_
  simp [-bind_pure_comp]
  unfold callKw
  refine makes_then low ?_
  simp [-bind_pure_comp]
  refine makes_then (does_read k0.hook k0.hook_keeps) ?_
  unfold callAny
  simp [-bind_pure_comp]
  refine makes_from k0.cls k0.cls_keeps fun _ k1 => ?_
  simp [k1.meta_, callAny.make, -bind_pure_comp]
  refine makes_from k0.cls k0.cls_keeps fun _ k1 => ?_
  simp [k1.native, -bind_pure_comp]
  unfold instantiate
  simp [k0.others, -bind_pure_comp]
  refine makes_then (does_read k0.new_ k0.new_keeps) ?_
  simp [-bind_pure_comp]
  refine makes_then (objectFn _ _ _ _ _ k0.newD_ k0.newD_keeps) ?_
  simp [k0.owner, -bind_pure_comp]
  refine makes_from k0.cls k0.cls_keeps fun _ k1 => ?_
  simp [k1.noNew, k1.hasDel, k1.tpNew, -bind_pure_comp]
  refine makes_then (does_read k0.init_ k0.init_keeps) ?_
  simp [-bind_pure_comp]
  have abs_ : Does (P s) (liftM (instantiate.isAbstract (.cls c)) : M Bool) false (P s) := by
    refine does_read (fun w pw => ?_) fun w pw => k0.cls_keeps w pw
    show ((rdCls c w).val.abstract || (rdCls c w).val.hadNew) = _
    rw [(k0.cls w pw).abstract_, (k0.cls w pw).hadNew]; rfl
  refine makes_then abs_ ?_
  simp [-bind_pure_comp]
  refine makes_then quiet ?_
  simp [-bind_pure_comp]
  refine makes_bind (makes_newObj news more k0 (k (s.less 1))) fun o s' ⟨d, e, new, e'⟩ => ?_
  subst e e'
  have run := init d new
  rw [callFunc.eq_1] at run
  rw [consArr_eq]
  refine makes_then run ?_
  simp [instantiate.finish, -bind_pure_comp]
  exact fun w pw => ⟨_, _, w, view_pure _ w, ⟨d, rfl, new, rfl⟩, pw⟩
end

-- ------------------------------------------------------------
-- `ValueError("…")`, for an exception that only keeps its arguments
-- ------------------------------------------------------------

/-- **The cell of a new exception**, which is not counted: its attributes are. `mkU` gives one that is none of those that live, and holds the arguments. -/
structure Errors (Fit : Kinds Value) (P : Stock → World → Prop) : Prop where
  exc_new : ∀ s (a : Array Value) w, P s w → ¬s.live (mkU ({ args := a } : ExcData) w).val
  exc_ : ∀ s (a : Array Value) w, P s w → (∀ v ∈ a, Fit s.isList s.isDict v) → P (s.said (mkU ({ args := a } : ExcData) w).val a) (after (mkU ({ args := a } : ExcData)) w)
/-- The classes for which `instantiate` has a way of its own. -/
abbrev Shortcuts : List Value := [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT]
/-- What the interpreter finds of `c`, a class of exceptions whose `__new__` and `__init__` are those of `BaseException`: its record, `__new__` (the record `q`) and `__init__` (`g`). `first`:
`instantiate` compares the function of this `__init__` with the one that it kept when the interpreter started (`excInit`). -/
structure Keeping (c g q : U) (gD qD : NFn) (T : Dict → Prop) (P : World → Prop) : Prop where
  hook : ∀ w, P w → (callHook.get w).val = callAny
  hook_keeps : Keeps P callHook.get
  cls : ∀ w, P w → Ordinary T (rdCls c w).val
  cls_keeps : Keeps P (rdCls c)
  new_ : ∀ w, P w → (lookupMro (.cls c) "__new__" w).val = some (.bi "__new__" 0 q)
  new_keeps : Keeps P (lookupMro (.cls c) "__new__")
  init_ : ∀ w, P w → (lookupMro (.cls c) "__init__" w).val = some (.bi "__init__" 2 g)
  init_keeps : Keeps P (lookupMro (.cls c) "__init__")
  newD_ : ∀ w, P w → (rdFn q w).val = qD
  newD_keeps : Keeps P (rdFn q)
  initD_ : ∀ w, P w → (rdFn g w).val = gD
  initD_keeps : Keeps P (rdFn g)
  first : ∀ w, P w → (samePtr gD.fn (excInit.get w).val (after excInit.get w)).val = true
  first_keeps : Keeps P (do samePtr gD.fn (← excInit.get))
  keeps : qD.keeps = true
  owner : isCls qD.owner objectT = false
  others : ∀ t ∈ Shortcuts, isCls (.cls c) t = false

section
variable {fr : Frame} {T : Kinds Dict} {Fit : Kinds Value} {P : Stock → World → Prop} {s : Stock} {c g q : U} {gD qD : NFn}

/-- `newObj` for an exception whose cell is made: its attributes are a new dict, and nothing in it. -/
theorem makes_error_obj (news : News T Fit P) (more : 0 < s.left) (k : ∀ s : Stock, Keeping c g q gD qD (T s.isList s.isDict) (P s)) (x : Value) :
    Makes P s (newObj (.cls c) x) fun v s' => ∃ a, v = .obj (.cls c) a x ∧ ¬s.live a ∧ s' = s.dict a [] := by
  have attrs : Makes P s (liftM (newAttrsOf c)) fun d s' => ¬s.live d ∧ s' = s.dict d [] := by
    intro w pw
    have p1 := (k _).cls_keeps _ (news.tick s more w pw)
    have cd := (k _).cls _ (news.tick s more w pw)
    obtain ⟨e, cols, ke⟩ := cd.first
    have two := news.dict_ s _ _ p1 cd.keys_ cols ke
    rw [e] at two
    refine ⟨_, _, _, ?_, ⟨news.dict_new (s.less 1) _ _ p1 cd.keys_ cols ke, rfl⟩, two⟩
    rw [view_lift]
    simp only [newAttrs_eq]; rfl
  unfold newObj
  refine makes_from (k s).cls (k s).cls_keeps fun cd k' => ?_
  simp [k'.nslots, k'.hasDel, -bind_pure_comp]
  refine makes_bind attrs fun d s' ⟨new, e⟩ => ?_
  exact fun w pw => ⟨_, s', w, view_pure _ w, ⟨d, rfl, new, e⟩, pw⟩

/-- `convQuick` is for `int`, `float` and `str`. -/
theorem convQuick_none (o : ∀ t ∈ Shortcuts, isCls (.cls c) t = false) (v : Value) : convQuick (.cls c) v = none := by
  have i := o intT (by simp); have f := o floatT (by simp); have t := o strT (by simp)
  unfold convQuick; split <;> simp [i, f, t]

/-- **`ValueError(v)`**, from the call to the object: neither `__new__` nor `__init__` is called, a new cell has the arguments, and what lived is as it was. -/
theorem makes_error (news : News T Fit P) (errors : Errors Fit P) (more : 0 < s.left) (k : ∀ s : Stock, Keeping c g q gD qD (T s.isList s.isDict) (P s)) (calls : ∀ s, Calls fr (P s)) (v : Value) (fits : Fit s.isList s.isDict v) :
    Makes P s (callV fr (.cls c) #[v]) fun e s' => ∃ a x, e = .obj (.cls c) a (.exc x) ∧ ¬s.live a ∧ ¬s.live x ∧ s' = s.thrown a x #[v] := by
  have k0 := k s
  have o (t : Value) (m : t ∈ Shortcuts) : isCls (.cls c) t = false := k0.others t m
  have quiet : Does (P s) (liftM attending) false (P s) := does_read (calls s).quiet (calls s).quiet_keeps
  have low : Does (P s) (liftM stackLow) false (P s) := does_read (calls s).room (calls s).room_keeps
  rw [callV.eq_def]
  refine makes_then quiet ?_
  simp [-bind_pure_comp]
  refine makes_then low ?_
  simp [-bind_pure_comp]
  unfold callKw
  refine makes_then low ?_
  simp [-bind_pure_comp]
  refine makes_then (does_read k0.hook k0.hook_keeps) ?_
  unfold callAny
  simp [-bind_pure_comp]
  refine makes_from k0.cls k0.cls_keeps fun _ k1 => ?_
  simp [k1.meta_, o typeT (by simp), callAny.make, -bind_pure_comp]
  refine makes_from k0.cls k0.cls_keeps fun _ k1 => ?_
  simp [k1.native, -bind_pure_comp]
  unfold instantiate
  simp [convQuick_none k0.others, o, -bind_pure_comp]
  refine makes_then (does_read k0.new_ k0.new_keeps) ?_
  simp [-bind_pure_comp]
  refine makes_then (objectFn _ _ _ _ _ k0.newD_ k0.newD_keeps) ?_
  simp [k0.owner, -bind_pure_comp]
  refine makes_from k0.cls k0.cls_keeps fun _ k1 => ?_
  simp [k1.noNew, k1.tpNew, -bind_pure_comp]
  refine makes_then (does_read k0.init_ k0.init_keeps) ?_
  simp [-bind_pure_comp]
  refine makes_then (does_read k0.newD_ k0.newD_keeps) ?_
  simp [k0.keeps, -bind_pure_comp]
  refine makes_then (does_read k0.initD_ k0.initD_keeps) ?_
  have rest : Makes P s (do newObj (.cls c) (.exc (← mkU ({ args := #[v] } : ExcData)))) fun e s' => ∃ a x, e = .obj (.cls c) a (.exc x) ∧ ¬s.live a ∧ ¬s.live x ∧ s' = s.thrown a x #[v] := by
    refine makes_bind (Φ := fun x s' => ¬s.live x ∧ s' = s.said x #[v]) (fun w pw => ⟨_, _, _, view_lift _ w, ⟨errors.exc_new s _ w pw, rfl⟩, errors.exc_ s _ w pw (by simpa using fits)⟩) fun x s' ⟨nx, e⟩ => ?_
    subst e
    exact makes_weak (makes_error_obj (s := s.said x #[v]) news more k (.exc x)) fun e s' ⟨a, is, na, e'⟩ => ⟨a, x, is, fun q => na ((s.live_said (a := #[v]) ..).2 (.inl q)), nx, e'⟩
  intro w pw
  obtain ⟨e, s', t, run, h, pt⟩ := rest _ (k0.first_keeps w pw)
  refine ⟨e, s', t, ?_, h, pt⟩
  simp only [view_bind, view_lift, End.next, k0.first w pw, ↓reduceIte]
  simp only [view_bind, view_lift, End.next] at run
  exact run

/-- **`ValueError("…")` in a program**, a name and a constant: a new exception, `Thrown`. -/
theorem makes_raised (news : News T Fit P) (errors : Errors Fit P) (more : 0 < s.left) (k : ∀ s : Stock, Keeping c g q gD qD (T s.isList s.isDict) (P s)) (calls : ∀ s, Calls fr (P s)) {n : Nm} {p p' : Nat} (named : Named fr n (.cls c) (P s)) (v : Value) (fits : Fit s.isList s.isDict v) (w : World)
    (pw : P s w) : ∃ e t, view (eval fr (.call p (.glob n p') #[.const v])) w = .ok e t ∧ Thrown P s c #[v] e t := by
  have o (t : Value) (m : t ∈ Shortcuts) : isCls (.cls c) t = false := (k s).others t m
  have all : Makes P s (eval fr (.call p (.glob n p') #[.const v])) fun e s' => ∃ a x, e = .obj (.cls c) a (.exc x) ∧ ¬s.live a ∧ ¬s.live x ∧ s' = s.thrown a x #[v] := by
    rw [eval.eq_1, evalB.eq_def]
    simp only
    refine makes_then (does_glob rfl named) ?_
    simp [o, -bind_pure_comp]
    refine makes_then (does_read ((calls s).empty _ _) ((calls s).empty_keeps _ _)) ?_
    rw [callArgs.eq_1]
    refine makes_then (a := #[v]) (s' := s) (fun w pw => ⟨w, ?_, pw⟩) ?_
    · rw [args_ok (l := [.const v]) (.cons (quick_const fr v w) (.nil _)) 0 #[] rfl]; rfl
    refine makes_then (a := ()) (s' := s) (fun w pw => ⟨_, view_lift (setPos p) w, (calls s).pos_keeps p w pw⟩) ?_
    exact makes_error news errors more k calls v fits
  obtain ⟨e, s', t, run, ⟨a, x, is, na, nx, e'⟩, pt⟩ := all w pw
  exact ⟨e, t, run, a, x, is, na, nx, ⟨w, pw⟩, by rw [← e']; exact pt⟩
end

-- ------------------------------------------------------------
-- `run(shared, fail)`
-- ------------------------------------------------------------

/-- The frame of `run`, and the interpreter around it, in the worlds of `P`. `Fit`: what the program may put in its variables, in its lists and in its dicts (`News`): texts, numbers, `None`, tuples of
such, **the lists and the dicts that are told, the instances of `Gate` whose dict is told**. `ve`: `ValueError`; the interpreter does with an instance of it that is told what a clause asks (`handles`,
`drops`; its traceback is one object more), and an exception of which nobody speaks any more need not be told of (`forget`): it was made all the same.
`s0`: what was told before it was made. -/
structure Runner (fr : Frame) (P : Stock → World → Prop) (T : Kinds Dict) (Fit : Kinds Value) (c f q g ve : U) (qD : NFn) (gate mix value : Nm) : Prop where
  size : fr.code.info.slotNames.size = 7
  news : News T Fit P
  locals : ∀ s : Stock, Locals fr (Fit s.isList s.isDict) fun σ => P { s with vars := σ }
  tuple_ : ∀ l d a, (∀ v ∈ a, Fit l d v) → Fit l d (.tuple a)
  list_ : ∀ l d r, l r → Fit l d (.list r)
  inst : ∀ (l d : U → Prop) r, d r → Fit l d (.obj (.cls c) r .unbound)
  calls : ∀ s, Calls fr (P s)
  shows : ∀ s : Stock, Shows (T s.isList s.isDict) (Fit s.isList s.isDict) (P s)
  classes : ∀ s : Stock, Classes c f q qD (T s.isList s.isDict) (P s)
  gate_ : ∀ s, Named fr gate (.cls c) (P s)
  mixed_ : ∀ s, Named fr mix (.func g) (P s)
  value_ : ∀ s, Named fr value (.cls ve) (P s)
  handles : ∀ (s : Stock) e, 0 < s.left → s.Met ve e → Handles fr e (P s) (P (s.less 1)) (P ((s.less 1).catch_ e))
  drops : ∀ (s s' : Stock) e, s.Met ve e → s.Under s' → Drops e (P s) (P s') (P (s'.catch_ e))
  forget : ∀ (s0 s : Stock) a x args w0 w, P s0 w0 → s0.Alike s → ¬s.live a → ¬s.live x → P (s.thrown a x args) w → P (s.less 1) w

/-- The code of `run`. -/
abbrev runBody (gate mix value : Nm) (ka kb : String) (ha : Plain ka) (hb : Plain kb) (p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : Nat) (ns nf na nb ng nr no : String)
    (l0 l1 l2 l3 l4 : Array Nat) (s0 s1 s2 s3 s4 : Bool) : Block :=
  .mk #[.assign #[.loc 2] (.list #[.const (.int 1)]),
    .assign #[.loc 3] (.ite (.loc 0 ns q1) (.loc 2 na q2) (.list #[.const (.int 1)])),
    .assign #[.loc 4] (.call p1 (.glob gate p2) #[.loc 2 na q3, .loc 1 nf q4]),
    .assign #[.loc 5] (.const (.bool false)),
    .try_ (.mk #[.assign #[.loc 6] (.call p3 (.glob mix p4) #[.list #[.const (.int 2), .const (.int (-1)), .const (.int 4)],
        .dict p5 #[(some (.const (.str ka (h := ha))), .loc 2 na q5), (some (.const (.str kb (h := hb))), .loc 3 nb q6)], .loc 4 ng q7])] l1 s1)
      #[.mk p6 (some (.glob value p7)) none (.mk #[.assign #[.loc 5] (.const (.bool true)), .assign #[.loc 6] (.const .none)] l2 s2)] (.mk #[] l3 s3) (.mk #[] l4 s4) false,
    .ret (.tuple #[.loc 6 no q8, .loc 5 nr q9, .loc 2 na q10, .loc 3 nb q11])] l0 s0

section
variable {fr : Frame} {T : Kinds Dict} {Fit : Kinds Value} {P : Stock → World → Prop} {s : Stock} {α : Type}

/-- `v = e`, a statement of a body, where the value of `e` is not known beforehand. -/
theorem makes_body {ss : Array S} {lines : Array Nat} {susp : Bool} {i k : Nat} {e : LeanPython.VM.E} {Φ Ψ : Value → Stock → Prop} (locals : ∀ s : Stock, Locals fr (Fit s.isList s.isDict) fun σ => P { s with vars := σ })
    (h : i < ss.size) (at_ : ss[i] = .assign #[.loc k] e) (in_ : k < fr.code.info.slotNames.size) (other : ∀ p op a b, e ≠ .bin p op a b) (val : Makes P s (quick evalB fr e) Φ)
    (lay : ∀ v s', Φ v s' → light (s'.vars k) = true ∧ Fit s'.isList s'.isDict v) (rest : ∀ v s', Φ v s' → Makes P (s'.set k v) (bodyFrom fr (.mk ss lines susp) (i + 1)) Ψ) :
    Makes P s (bodyFrom fr (.mk ss lines susp) i) Ψ := by
  intro w pw
  have still (s : Stock) : Still fr (P s) := (locals s).still s.vars
  obtain ⟨v, s', t, run, is, pt⟩ := val _ ((still s).pos_keeps lines[i]! _ ((still s).quiet_keeps _ pw))
  have one : Does (· = after (setPos lines[i]!) (after attending w)) (execB fr ss[i]) .next (P (s'.set k v)) := by
    rw [at_]
    exact does_assign (B := P s') other (still s') (by rintro _ rfl; exact ⟨t, run, pt⟩) (does_setLoc (locals s') (σ := s'.vars) v in_ (lay v s' is).1 (lay v s' is).2)
  obtain ⟨u, two, pu⟩ := one _ rfl
  obtain ⟨a, s2, z, more, h2, pz⟩ := rest v s' is u pu
  exact ⟨a, s2, z, (body_next fr ss lines susp i h w _ u (by rw [at_]; exact fun _ => nofun) (says_of attending _ _ ((still s).quiet _ pw)) two).trans more, h2, pz⟩

/-- `a if c else b`. -/
theorem makes_ite {c a b : LeanPython.VM.E} {t : Bool} {Φ : Value → Stock → Prop} (test : Does (P s) (evalCond fr c) t (P s)) (run : Makes P s (eval fr (if t then a else b)) Φ) :
    Makes P s (quick evalB fr (.ite c a b)) Φ := by
  show Makes P s (evalB fr (.ite c a b)) Φ
  rw [evalB.eq_def]
  exact makes_then test (by cases t <;> exact run)
theorem does_cond_bool {A B : World → Prop} {i p : Nat} {n : String} {t : Bool} (val : Does A (quick evalB fr (.loc i n p)) (.bool t) B) : Does A (evalCond fr (.loc i n p)) t B := by
  rw [evalCond.eq_def]
  exact does_bind val (by simp only [truthy]; exact does_pure t)
/-- The call of a class with two arguments. -/
theorem makes_call_class {p : Nat} {o a b : LeanPython.VM.E} {c : U} {x y : Value} {Φ : Value → Stock → Prop} (calls : ∀ s, Calls fr (P s)) (fn : Does (P s) (quick evalB fr o) (.cls c) (P s))
    (one : Does (P s) (quick evalB fr a) x (P s)) (two : Does (P s) (quick evalB fr b) y (P s)) (run : Makes P s (callV fr (.cls c) #[x, y]) Φ) : Makes P s (quick evalB fr (.call p o #[a, b])) Φ := by
  show Makes P s (evalB fr (.call p o #[a, b])) Φ
  rw [evalB.eq_def]
  simp only
  refine makes_then fn ?_
  simp [-bind_pure_comp]
  refine makes_then (does_read ((calls s).empty _ _) ((calls s).empty_keeps _ _)) ?_
  rw [callArgs.eq_1]
  refine makes_then (a := #[x, y]) (s' := s) ?_ ?_
  · intro w pw; obtain ⟨t, r1, pt⟩ := one w pw; obtain ⟨u, r2, pu⟩ := two t pt
    exact ⟨u, by rw [args_ok (l := [a, b]) (.cons r1 (.cons r2 (.nil _))) 0 #[] rfl]; rfl, pu⟩
  exact makes_then (a := ()) (s' := s) (fun w pw => ⟨_, view_lift (setPos p) w, (calls s).pos_keeps p w pw⟩) run

/-- What `Gate.__init__` does of an instance `d` that has nothing: `init_call`. -/
def Fills (P : Stock → World → Prop) (c f : U) (calls noted cell fail : Nm) (bad : Bool) : Prop := ∀ (s : Stock) (d a : U), s.isDict d → s.isList a → s.dicts d = [] →
  Does (P s) (callFunc f #[.obj (.cls c) d .unbound, .list a, .bool bad] #[]) .none (P (s.now s.lists d (fresh calls noted cell fail a bad)))
/-- What `mixed([2, -1, 4], {"a": a, "b": b}, gate)` does, where `gate` holds `a`: `mixed_call`. The sum is 2 - 2 + 12. **It makes no object** if it does not raise; if it raises, three:
the exception, a new `ve` with the arguments `args`, and its traceback, twice, for the frame of the property and that of `mixed`. -/
def Mixing (P : Stock → World → Prop) (c g : U) (calls noted cell fail : Nm) (bad : Bool) (ve : U) (args : Array Value) (ka kb : Value) : Prop := ∀ (s : Stock) (xs dd d a b : U),
  s.isList xs → s.isDict dd → s.isDict d → s.isList a → s.isList b → s.lists xs = #[.int 2, .int (-1), .int 4] → s.dicts dd = [(ka, .list a), (kb, .list b)] → s.dicts d = fresh calls noted cell fail a bad →
  (s.lists a).size < 0x10000 → (if bad then 3 else 0) ≤ s.left →
  let t := s.now ((s.lists.grow a (.int 12)).grow a (.int 7)) d (counted (fresh calls noted cell fail a bad) calls noted 0 (s.lists.grow a (.int 12) a))
  Goes (P s) (callFunc g #[.list xs, .dict dd, .obj (.cls c) d .unbound] #[]) (outcome ((s.lists.grow a (.int 12)).grow a (.int 7)) b (if bad then none else some a)) (P t) (Thrown P (t.less 2) ve args)

theorem Stock.now_self (s : Stock) (d : U) : s.now s.lists d (s.dicts d) = s := by
  have e : under s.dicts d (s.dicts d) = s.dicts := by funext u; by_cases h : u = d <;> simp [under, h]
  simp only [Stock.now, e]
/-- `init_call` says it. -/
theorem fills_call {c f : U} {d0 : Nat} {N : Nm → Prop} {Easy : Value → Prop} {calls noted cell fail : Nm} {bad : Bool} (names : Names N calls noted cell fail)
    (small : ∀ l d v, light v = true → Fit l d v) (lists : ∀ l d r, l r → Fit l d (.list r)) (taken : Waits) (written : Depths d0)
    {q p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 : Nat} {self nc nf : String} {lines : Array Nat} {susp : Bool}
    (inits : ∀ (s : Stock) (d a : U), s.isDict d → s.isList a → ∀ w, P (s.now s.lists d []) w → ∃ fr S R, Inits f d0 (fun l => P (s.now s.lists d l)) c d .unbound (.list a) (.bool bad) N (T s.isList s.isDict) (Fit s.isList s.isDict) Easy
      (initBody calls noted cell fail q p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 self nc nf lines susp) (fresh calls noted cell fail a bad) fr S R w) : Fills P c f calls noted cell fail bad := by
  intro s d a ld la none
  have run := init_call (C := fun l => P (s.now s.lists d l)) (d := d) names (lists _ _ a la) (small _ _ _ rfl) (small _ _ _ rfl) (small _ _ _ rfl) taken written (inits s d a ld la)
  rw [← none, Stock.now_self] at run
  exact run
/-- `mixed_call` says it. -/
theorem mixing_call {c f g wf : U} {d0 : Nat} {N : Nm → Prop} {Easy : Value → Prop} {calls noted cell fail len wn app n : Nm} {bad : Bool}
    {ka kb : Value} {ve : U} {args : Array Value} {exc : LeanPython.VM.E} (names : Names N calls noted cell fail) (has : ∀ l d a, Before (fresh calls noted cell fail a bad) (Fit l d) Easy calls noted cell fail a 0 bad)
    (pa : plain ka = true) (pb : plain kb = true) (ne : same ka kb = false) (name : app.h = appendH)
    (small : ∀ l d v, light v = true → Fit l d v) (lists : ∀ l d r, l r → Fit l d (.list r)) (taken : Waits) (written : ∀ d, Depths d)
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q1 q2 q3 q4 q5 q6 q7 : Nat} {nx nd ng nt ny : String} {lines : Array Nat} {susp : Bool}
    {w0 w1 w2 w3 w4 w5 w6 u1 u2 u3 u4 u5 u6 b1 b2 : Nat} {mx mi ma : String} {l0 l1 l2 : Array Nat} {s0 s1 s2 : Bool}
    {g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 r1 r2 r3 r4 r5 r6 back : Nat} {self : String} {m0 m1 m2 : Array Nat} {t0 t1 t2 : Bool}
    (opened : ∀ (s : Stock) (xs dd d a b : U), s.isList xs → s.isDict dd → s.isDict d → s.isList a → s.isList b → s.dicts dd = [(ka, .list a), (kb, .list b)] → s.lists xs = #[.int 2, .int (-1), .int 4] →
      s.dicts d = fresh calls noted cell fail a bad → (s.lists a).size < 0x10000 → (if bad then 3 else 0) ≤ s.left → ∀ w, P (s.now s.lists d (fresh calls noted cell fail a bad)) w → ∃ fr D R E RE, Opened f d0 (fun l h => P (s.now h d l)) fr c d dd g wf xs a a .unbound n [(ka, .list a), (kb, .list b)]
        (fresh calls noted cell fail a bad) (put (fresh calls noted cell fail a bad) (key calls) (.int (0 + 1))) (counted (fresh calls noted cell fail a bad) calls noted 0 (s.lists.grow a (.int 12) a))
        s.lists #[2, -1, 4] s.isList N (T s.isList s.isDict) (T s.isList s.isDict) (Fit s.isList s.isDict) Easy (Fit s.isList s.isDict) Easy (Fit s.isList s.isDict) (Fit s.isList s.isDict) (Fit s.isList s.isDict) len wn (mixedBody wn app n len ka kb p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q1 q2 q3 q4 q5 q6 q7 nx nd ng nt ny lines susp)
        (sumBody len w0 w1 w2 w3 w4 w5 w6 u1 u2 u3 u4 u5 u6 b1 b2 mx mi ma l0 l1 l2 s0 s1 s2)
        (getBody calls noted cell fail len app exc g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 r1 r2 r3 r4 r5 r6 back self m0 m1 m2 t0 t1 t2) exc
        (Thrown P ((s.now ((s.lists.grow a (.int 12)).grow a (.int 7)) d (counted (fresh calls noted cell fail a bad) calls noted 0 (s.lists.grow a (.int 12) a))).less 2) ve args) bad D R E RE w) : Mixing P c f calls noted cell fail bad ve args ka kb := by
  intro s xs dd d a b lx ldd ld la lb three_ two_ one_ short enough
  have twelve : weight #[2, -1, 4] (#[2, -1, 4] : Array Int).size = 12 := by decide
  have size : (s.lists.grow a (.int 12) a).size < 0x20000 := by rw [Heap.grow, Heap.at_same, Array.size_push]; omega
  have run := mixed_call (W := fun l h => P (s.now h d l))
    (X := Thrown P ((s.now ((s.lists.grow a (.int 12)).grow a (.int 7)) d (counted (fresh calls noted cell fail a bad) calls noted 0 (s.lists.grow a (.int 12) a))).less 2) ve args) (b := b) (ns := #[2, -1, 4]) (items := [(ka, .list a), (kb, .list b)]) (Put := Fit s.isList s.isDict) (Var := Fit s.isList s.isDict) names (has _ _ a) pa pb (by simp [look, (same_iff pa pa).2 rfl]) (by simp [look, ne, (same_iff pb pb).2 rfl]) la
    lb la name (Nat.lt_trans short (by omega)) (by rw [twelve]; exact size) (by rw [twelve]; exact small _ _ _ rfl) (by rw [twelve]; exact small _ _ _ rfl) (lists _ _ a la) (small _ _ _ rfl) taken written
    (by rw [twelve]; exact opened s xs dd d a b lx ldd ld la lb two_ three_ one_ short enough)
  rw [twelve, ← one_, Stock.now_self, one_] at run
  exact run

/-- What `run` has made before the call of `mixed`. -/
structure Ready (s0 s : Stock) (a b d : U) (l : Pairs) (shared bad : Bool) : Prop where
  new : ¬s0.live a ∧ ¬s0.live d ∧ if shared then b = a else b ≠ a ∧ ¬s0.live b
  live : s.isList a ∧ s.isList b ∧ s.isDict d
  a_ : s.lists a = #[.int 1]
  b_ : s.lists b = #[.int 1]
  d_ : s.dicts d = l
  still : ∀ u, s0.live u → s.live u
  old : ∀ u, s0.live u → s.lists u = s0.lists u ∧ s.dicts u = s0.dicts u
  excs : s.excs = s0.excs
  handled : s.handled = s0.handled
  left : s.left + (if shared then 2 else 3) = s0.left

/-- The objects that `run` makes: `a`, `b` if it is another list, the instance (its attributes), `[2, -1, 4]` and `{…}`; and, when the property raises, the exception and three tracebacks, one for each
frame (`value`, `mixed`, `run`). As the interpreter counts them: `LeanPythonTest/Runtime.lean`. -/
def runCost (shared bad : Bool) : Nat := (if shared then 4 else 5) + if bad then 4 else 0

/-- **The body of `run`**, from any memory:
```
a = [1]
b = a if shared else [1]
gate = Gate(a, fail)
raised = False
try:
    out = mixed([2, -1, 4], {"a": a, "b": b}, gate)
except ValueError:
    raised = True
    out = None
return out, raised, a, b
```
It ends, for each of the four pairs of arguments, and what it gives and leaves is told **with no condition**: the cells that it makes are new, so that `a` and `b` are one list if and only if
`shared` says so, and what the caller had is as it was. It asks that `runCost` objects can be made before something is due, and tells how many can be after it. The exception is a new one each time (`Thrown`); nothing speaks of it after the clause. -/
theorem run_ends {c f q g ve : U} {args : Array Value} {qD : NFn} {gate mix value calls noted cell fail : Nm} {bad shared : Bool} {ka kb : String} {ha : Plain ka} {hb : Plain kb}
    (r : Runner fr P T Fit c f q g ve qD gate mix value) (ne : same (.str ka (h := ha)) (.str kb (h := hb)) = false)
    (fills : Fills P c f calls noted cell fail bad) (mixing : Mixing P c g calls noted cell fail bad ve args (.str ka (h := ha)) (.str kb (h := hb)))
    (start : s.vars = Vars.of #[.bool shared, .bool bad]) (enough : runCost shared bad ≤ s.left)
    {p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : Nat} {ns nf na nb ng nr no : String} {l0 l1 l2 l3 l4 : Array Nat} {s0 s1 s2 s3 s4 : Bool} :
    Makes P s (bodyFrom fr (runBody gate mix value ka kb ha hb p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 ns nf na nb ng nr no l0 l1 l2 l3 l4 s0 s1 s2 s3 s4) 0) fun v t =>
      ∃ a b d, (¬s.live a ∧ ¬s.live d ∧ if shared then b = a else b ≠ a ∧ ¬s.live b) ∧
        v = .tuple #[if bad then .none else .tuple #[.int (if shared then 3 else 1), .bool shared], .bool bad, .list a, .list b] ∧
        t.lists a = #[.int 1, .int 12, .int 7] ∧ t.lists b = (if shared then #[.int 1, .int 12, .int 7] else #[.int 1]) ∧
        t.dicts d = counted (fresh calls noted cell fail a bad) calls noted 0 #[.int 1, .int 12] ∧ t.excs = s.excs ∧ t.handled = s.handled ∧ (∀ u, s.live u → t.lists u = s.lists u ∧ t.dicts u = s.dicts u) ∧ t.left + runCost shared bad = s.left := by
  unfold runCost at *
  have more : 5 ≤ s.left + (if shared then 1 else 0) := by split <;> simp_all <;> omega
  have loc (t : Stock) (i p : Nat) (n : String) (v : Value) (h : i < 7) (is : t.vars i = v) (nn : v ≠ .unbound) : Does (P t) (quick evalB fr (.loc i n p)) v (P t) := by
    subst is; exact does_loc (r.locals t) (σ := t.vars) (by rw [r.size]; exact h) nn
  have loc' (t : Stock) (i p : Nat) (n : String) (v : Value) (h : i < 7) (is : t.vars i = v) (nn : v ≠ .unbound) : Does (P t) (eval fr (.loc i n p)) v (P t) := by
    subst is; exact does_loc_eval (r.locals t) (σ := t.vars) (by rw [r.size]; exact h) nn
  have seven {i} (h : i < 7) : i < fr.code.info.slotNames.size := by rw [r.size]; exact h
  -- `a = [1]`
  refine makes_body r.locals (by simp) rfl (seven (by omega)) nofun (makes_ints [1] r.news (by split at more <;> omega)) ?_ ?_
  · rintro _ _ ⟨a, rfl, -, rfl⟩; exact ⟨by show light (s.vars 2) = true; rw [start]; rfl, r.list_ _ _ _ (.inr rfl)⟩
  rintro _ _ ⟨a, rfl, newa, rfl⟩
  -- `b = a if shared else [1]`
  refine makes_body (Φ := fun v t => ∃ b, v = .list b ∧ (if shared then b = a else b ≠ a ∧ ¬s.live b) ∧ t.vars = (s.vars.set 2 (.list a)) ∧ (t.excs = s.excs ∧ t.handled = s.handled) ∧ t.lists a = #[.int 1] ∧ t.lists b = #[.int 1] ∧
      t.isList a ∧ t.isList b ∧ (∀ u, s.live u → t.live u) ∧ (∀ u, s.live u → t.lists u = s.lists u ∧ t.dicts u = s.dicts u) ∧ t.left + (if shared then 1 else 2) = s.left)
    r.locals (by simp) rfl (seven (by omega)) nofun (makes_ite (t := shared) (does_cond_bool (loc _ _ _ _ _ (by omega) (by show s.vars 0 = _; rw [start]; rfl) nofun)) ?_) ?_ ?_
  · cases shared with
    | true =>
      refine makes_does (loc' _ 2 _ _ (.list a) (by omega) rfl nofun) ⟨a, rfl, rfl, rfl, ⟨rfl, rfl⟩, Heap.at_same .., Heap.at_same .., .inr rfl, .inr rfl, fun u h => (Stock.live_list (a := #[.int 1]) ..).2 (.inl h), fun u h => ?_, Nat.sub_add_cancel (by simp at more; omega)⟩
      exact s.list_old _ newa h
    | false =>
      show Makes P _ (eval fr (.list _)) _
      rw [eval.eq_1]
      refine makes_weak (makes_ints [1] r.news (by show 0 < s.left - 1; simp at more; omega)) ?_
      rintro _ _ ⟨b, rfl, newb, rfl⟩
      have ne : b ≠ a := fun e => newb ((Stock.live_list (a := #[.int 1]) ..).2 (.inr e))
      refine ⟨b, rfl, ⟨ne, fun h => newb ((Stock.live_list (a := #[.int 1]) ..).2 (.inl h))⟩, rfl, ⟨rfl, rfl⟩, ?_, Heap.at_same .., .inl (.inr rfl), .inr rfl, fun u h => (Stock.live_list (a := #[.int 1]) ..).2 (.inl ((Stock.live_list (a := #[.int 1]) ..).2 (.inl h))), fun u h => ?_, by show s.left - 1 - 1 + 2 = s.left; simp at more; omega⟩
      · exact (Heap.at_other _ _ (Ne.symm ne)).trans (Heap.at_same ..)
      · have one := s.list_old #[.int 1] newa h
        exact ⟨((Heap.at_other _ _ fun e => newb ((Stock.live_list (a := #[.int 1]) ..).2 (Or.inl (by rw [← e]; exact h))))).trans one.1, one.2⟩
  · rintro _ _ ⟨b, rfl, -, vars, -, -, -, -, lb, -⟩; exact ⟨by rw [vars, start]; rfl, r.list_ _ _ _ lb⟩
  rintro _ t1 ⟨b, rfl, apart, vars1, excs1, a1, b1, la, lb, still1, old1, left1⟩
  have v1 : (t1.set 3 (.list b)).vars = (s.vars.set 2 (.list a)).set 3 (.list b) := by simp only [Stock.set, vars1]
  -- `gate = Gate(a, fail)`
  refine makes_body (Φ := fun v t => ∃ d, v = .obj (.cls c) d .unbound ∧ t.vars = (s.vars.set 2 (.list a)).set 3 (.list b) ∧ Ready s t a b d (fresh calls noted cell fail a bad) shared bad)
    r.locals (by simp) rfl (seven (by omega)) nofun (makes_call_class r.calls (does_glob rfl (r.gate_ _)) (loc _ _ _ _ (.list a) (by omega) (by rw [v1]; rfl) nofun)
      (loc _ _ _ _ (.bool bad) (by omega) (by rw [v1, start]; rfl) nofun)
      (makes_weak (makes_instance r.news (by show 0 < t1.left; split at left1 <;> split at more <;> simp_all <;> omega) r.classes r.calls fun d new => fills _ d a (.inr rfl) la (under_same ..)) ?_)) ?_ ?_
  · rintro _ _ ⟨d, rfl, new, rfl⟩
    refine ⟨d, rfl, v1, ⟨newa, fun h => new (still1 d h), apart⟩, ⟨la, lb, .inr rfl⟩, a1, b1, under_same .., fun u h => (Stock.live_dict (l := []) ..).2 (.inl (still1 u h)), fun u h => ?_, excs1.1, excs1.2, ?_⟩
    · have nd : u ≠ d := fun e => new (by rw [← e]; exact still1 u h)
      exact ⟨(old1 u h).1, by show under (under _ _ _) _ _ u = _; rw [under_other _ _ nd, under_other _ _ nd]; exact (old1 u h).2⟩
    · show t1.left - 1 + _ = s.left; cases shared <;> simp at left1 more ⊢ <;> omega
  · rintro _ _ ⟨d, rfl, vars, ready⟩; exact ⟨by rw [vars, start]; rfl, r.inst _ _ _ ready.live.2.2⟩
  rintro _ t2 ⟨d, rfl, vars2, ready⟩
  -- `raised = False`
  refine makes_body r.locals (by simp) rfl (seven (by omega)) nofun (makes_does (does_const _) (Φ := fun v t => v = .bool false ∧ t = _) ⟨rfl, rfl⟩) ?_ ?_
  · rintro _ _ ⟨rfl, rfl⟩; exact ⟨by simp only [Stock.set, vars2, start]; rfl, r.news.light _ _ _ rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  have ready : Ready s ((t2.set 4 (.obj (.cls c) d .unbound)).set 5 (.bool false)) a b d (fresh calls noted cell fail a bad) shared bad :=
    ⟨ready.new, ready.live, ready.a_, ready.b_, ready.d_, ready.still, ready.old, ready.excs, ready.handled, ready.left⟩
  have vars3 : ((t2.set 4 (.obj (.cls c) d .unbound)).set 5 (.bool false)).vars = (((s.vars.set 2 (.list a)).set 3 (.list b)).set 4 (.obj (.cls c) d .unbound)).set 5 (.bool false) := by
    simp only [Stock.set, vars2]
  generalize (t2.set 4 (.obj (.cls c) d .unbound)).set 5 (.bool false) = t3 at ready vars3
  have still (t : Stock) : Still fr (P t) := (r.calls t).toStill
  -- what the call leaves
  let after_ (t4 : Stock) : Prop := t4.vars = t3.vars ∧ t4.lists a = #[.int 1, .int 12, .int 7] ∧ t4.lists b = (if shared then #[.int 1, .int 12, .int 7] else #[.int 1]) ∧
        t4.dicts d = counted (fresh calls noted cell fail a bad) calls noted 0 #[.int 1, .int 12] ∧ (t4.excs = s.excs ∧ t4.handled = s.handled) ∧ t3.Under t4 ∧ (∀ u, s.live u → t4.lists u = s.lists u ∧ t4.dicts u = s.dicts u) ∧ t4.left + (if shared then 4 else 5) + (if bad then 2 else 0) = s.left
  have call : ∀ w, P t3 w → ∃ t4, after_ t4 ∧ Goes (· = w) (quick evalB fr (.call p3 (.glob mix p4) #[.list #[.const (.int 2), .const (.int (-1)), .const (.int 4)],
        .dict p5 #[(some (.const (.str ka (h := ha))), .loc 2 na q5), (some (.const (.str kb (h := hb))), .loc 3 nb q6)], .loc 4 ng q7]))
      (if bad then none else some (.tuple #[.int (if shared then 3 else 1), .bool shared])) (P t4) (Thrown P t4 ve args) := by
    intro w pw
    have left3 := ready.left
    have five3 : (if bad then 5 else 2) ≤ t3.left := by cases shared <;> cases bad <;> simp at left3 enough ⊢ <;> omega
    have two3 : 2 ≤ t3.left := by cases bad <;> simp at five3 <;> omega
    obtain ⟨w1, fn, u1⟩ := does_glob (p := p4) rfl (r.mixed_ t3) w pw
    have u2 := (r.calls t3).empty_keeps (.func g) 7 _ u1
    obtain ⟨_, _, w3, r1, ⟨xs, rfl, newx, rfl⟩, u3⟩ := makes_ints (fr := fr) [2, -1, 4] r.news (by omega) _ u2
    have fit : ∀ v ∈ [.str ka (h := ha), .str kb (h := hb), .list a, .list b], Fit (t3.list xs #[.int 2, .int (-1), .int 4]).isList (t3.list xs #[.int 2, .int (-1), .int 4]).isDict v := by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl <;> first | exact r.news.light _ _ _ rfl | exact r.list_ _ _ _ (.inl ready.live.1) | exact r.list_ _ _ _ (.inl ready.live.2.1)
    obtain ⟨_, _, w4, r2, ⟨dd, rfl, newd, rfl⟩, u4⟩ := makes_two (fr := fr) (p := p5) (h1 := ha) (h2 := hb) (x := .list a) (y := .list b) r.news (by show 0 < t3.left - 1; omega) (r.shows (t3.list xs #[.int 2, .int (-1), .int 4])) (still _).pos_keeps ne nofun nofun
      fit (loc' _ 2 q5 na (.list a) (by omega) (by show t3.vars 2 = _; rw [vars3]; rfl) nofun) (loc' _ 3 q6 nb (.list b) (by omega) (by show t3.vars 3 = _; rw [vars3]; rfl) nofun) _ u3
    obtain ⟨w5, r3, u5⟩ := loc _ 4 q7 ng (.obj (.cls c) d .unbound) (by omega) (by show t3.vars 4 = _; rw [vars3]; rfl) nofun _ u4
    have u6 := (still _).pos_keeps p3 _ u5
    have u7 := (r.calls _).room_keeps _ ((still _).quiet_keeps _ u6)
    have eq := call_expr fr p3 (.glob mix p4) #[.list #[.const (.int 2), .const (.int (-1)), .const (.int 4)],
        .dict p5 #[(some (.const (.str ka (h := ha))), .loc 2 na q5), (some (.const (.str kb (h := hb))), .loc 3 nb q6)], .loc 4 ng q7] g [_, _, _] w w1 _ w5 _ _ fn (says_of _ _ _ ((r.calls t3).empty _ _ _ u1)) (.cons r1 (.cons r2 (.cons r3 (.nil _))))
      (says_of attending _ _ ((still _).quiet _ u6)) (says_of stackLow _ _ ((r.calls _).room _ ((still _).quiet_keeps _ u6)))
    have ax : a ≠ xs := fun e => newx (by rw [← e]; exact .inl ready.live.1)
    have bx : b ≠ xs := fun e => newx (by rw [← e]; exact .inl ready.live.2.1)
    have dn : d ≠ dd := fun e => newd ((Stock.live_list ..).2 (.inl (by rw [← e]; exact .inr (.inl ready.live.2.2))))
    have la : ((t3.list xs #[.int 2, .int (-1), .int 4]).dict dd [(.str ka (h := ha), .list a), (.str kb (h := hb), .list b)]).lists a = #[.int 1] := (Heap.at_other _ _ ax).trans ready.a_
    have lb : ((t3.list xs #[.int 2, .int (-1), .int 4]).dict dd [(.str ka (h := ha), .list a), (.str kb (h := hb), .list b)]).lists b = #[.int 1] := (Heap.at_other _ _ bx).trans ready.b_
    have run := mixing ((t3.list xs #[.int 2, .int (-1), .int 4]).dict dd [(.str ka (h := ha), .list a), (.str kb (h := hb), .list b)]) xs dd d a b (.inr rfl) (.inr rfl) (.inl ready.live.2.2) (.inl ready.live.1) (.inl ready.live.2.1) (Heap.at_same ..) (under_same ..)
      ((under_other _ _ dn).trans ready.d_) (by rw [la]; simp) (by show _ ≤ t3.left - 1 - 1; cases bad <;> simp at five3 ⊢ <;> omega)
    -- the four cases of `mixed_shared` and `mixed_apart`
    have most : ∃ L : Heap, L = ((t3.list xs #[.int 2, .int (-1), .int 4]).dict dd [(.str ka (h := ha), .list a), (.str kb (h := hb), .list b)]).lists := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ := most
    rw [← hL] at la lb run
    have told : (L.last a a 12) a = #[.int 1, .int 12, .int 7] ∧ (L.last a a 12) b = (if shared then #[.int 1, .int 12, .int 7] else #[.int 1]) ∧
        outcome (L.last a a 12) b (if bad then none else some a) =
          if bad then none else some (.tuple #[.int (if shared then 3 else 1), .bool shared]) := by
      cases shared with
      | true =>
        have e : b = a := by simpa using ready.new.2.2
        subst e; have m := mixed_shared (s := 12) (bad := bad) la
        exact ⟨m.1, m.1, m.2.2⟩
      | false =>
        have e : b ≠ a := (by simpa using ready.new.2.2 : b ≠ a ∧ _).1
        have m := mixed_apart (s := 12) (bad := bad) e la lb
        exact ⟨m.1, m.2.1, m.2.2.2⟩
    have seen : L.grow a (.int 12) a = #[.int 1, .int 12] := by rw [Heap.grow, Heap.at_same, la]; rfl
    rw [seen, show (L.grow a (.int 12)).grow a (.int 7) = L.last a a 12 from rfl, told.2.2] at run
    refine ⟨(((t3.list xs #[.int 2, .int (-1), .int 4]).dict dd [(.str ka (h := ha), .list a), (.str kb (h := hb), .list b)]).now (L.last a a 12) d
      (counted (fresh calls noted cell fail a bad) calls noted 0 #[.int 1, .int 12])).less (if bad then 2 else 0), ⟨?_, ?_, ?_, ?_, ⟨ready.excs, ready.handled⟩, ⟨fun _ h => .inl h, fun _ h => h, rfl⟩, ?_, ?_⟩, ?_⟩
    rotate_left 6
    · cases bad with
      | true => rintro _ rfl; obtain ⟨u, two, pu⟩ := run _ u7; exact ⟨u, eq.trans two, pu⟩
      | false => rintro _ rfl; obtain ⟨u, two, pu⟩ := run _ u7; exact ⟨u, eq.trans two, pu⟩
    · rfl
    · exact told.1
    · exact told.2.1
    · exact under_same ..
    · intro u h
      have ux : u ≠ xs := fun e => newx (by rw [← e]; exact ready.still u h)
      have ua : u ≠ a := fun e => newa (by rw [← e]; exact h)
      have ud : u ≠ d := fun e => ready.new.2.1 (by rw [← e]; exact h)
      have udd : u ≠ dd := fun e => newd ((Stock.live_list ..).2 (.inl (by rw [← e]; exact ready.still u h)))
      refine ⟨?_, ((under_other _ _ ud).trans (under_other _ _ udd)).trans (ready.old u h).2⟩
      show L.last a a 12 u = _
      rw [Heap.last, Heap.grow, Heap.at_other _ _ ua, Heap.grow, Heap.at_other _ _ ua, hL]
      exact (Heap.at_other _ _ ux).trans (ready.old u h).1
    · show t3.left - 1 - 1 - _ + _ + _ = s.left; cases shared <;> cases bad <;> simp at left3 enough ⊢ <;> omega
  -- the statement `try`
  generalize hE : (LeanPython.VM.E.call p3 (.glob mix p4) #[.list #[.const (.int 2), .const (.int (-1)), .const (.int 4)],
        .dict p5 #[(some (.const (.str ka (h := ha))), .loc 2 na q5), (some (.const (.str kb (h := hb))), .loc 3 nb q6)], .loc 4 ng q7]) = callE at call ⊢
  have odd : ∀ p op a b, callE ≠ .bin p op a b := by rw [← hE]; nofun
  intro w pw
  let w1 := after (setPos l0[4]!) (after attending w)
  let w2 := after (setPos l1[0]!) (after attending w1)
  have q1 : P t3 w1 := (still _).pos_keeps _ _ ((still _).quiet_keeps _ pw)
  have q2 : P t3 w2 := (still _).pos_keeps _ _ ((still _).quiet_keeps _ q1)
  obtain ⟨t4, ⟨vars4, a4, b4, d4, excs4, under4, old4, left4⟩, run⟩ := call w2 q2
  have put (t : Stock) (k : Nat) (v : Value) (e : LeanPython.VM.E) (h : k < 7) (l : light (t.vars k) = true) (fits : Fit t.isList t.isDict v) {A : World → Prop} (other : ∀ p op a b, e ≠ .bin p op a b)
      (val : Does A (quick evalB fr e) v (P t)) : Does A (execB fr (.assign #[.loc k] e)) .next (P (t.set k v)) :=
    does_assign other (still t) val (does_setLoc (r.locals t) (σ := t.vars) v (seven h) l fits)
  have tried : ∃ t5 : Stock, t5.lists = t4.lists ∧ t5.dicts = t4.dicts ∧ (t5.excs = t4.excs ∧ t5.handled = t4.handled) ∧ t5.vars 2 = .list a ∧ t5.vars 3 = .list b ∧ t5.vars 5 = .bool bad ∧
      t5.vars 6 = (if bad then .none else .tuple #[.int (if shared then 3 else 1), .bool shared]) ∧ t5.left + (if bad then 2 else 0) = t4.left ∧
      Does (· = w1) (execB fr (.try_ (.mk #[.assign #[.loc 6] callE] l1 s1)
      #[.mk p6 (some (.glob value p7)) none (.mk #[.assign #[.loc 5] (.const (.bool true)), .assign #[.loc 6] (.const .none)] l2 s2)] (.mk #[] l3 s3) (.mk #[] l4 s4) false)) .next (P t5) := by
    have six : t4.vars 6 = .unbound := by rw [vars4, vars3, start]; rfl
    have five_ : t4.vars 5 = .bool false := by rw [vars4, vars3]; rfl
    have two_ : t4.vars 2 = .list a := by rw [vars4, vars3]; rfl
    have three_ : t4.vars 3 = .list b := by rw [vars4, vars3]; rfl
    cases bad with
    | false =>
      refine ⟨t4.set 6 (.tuple #[.int (if shared then 3 else 1), .bool shared]), rfl, rfl, ⟨rfl, rfl⟩, two_, three_, five_, rfl, rfl, ?_⟩
      rw [try_eq _ _ _ _ _ _ rfl]
      refine try_through (o := .ok .next) ?_ (ends_block (o := .ok .next) (does_end (by simp)))
      refine ends_block (o := .ok .next) ?_
      rintro _ rfl
      obtain ⟨u, one, pu⟩ := put t4 6 (.tuple #[.int (if shared then 3 else 1), .bool shared]) callE (by omega) (by rw [six]; rfl) (r.tuple_ _ _ _ fun v m => by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> exact r.news.light _ _ _ rfl) odd run _ rfl
      refine ⟨u, ?_, pu⟩
      exact (block_next fr #[.assign #[.loc 6] callE] l1 s1 0 (by simp) w1 _ u (says_of attending _ _ ((still _).quiet _ q1)) one).trans (block_end fr _ l1 s1 _ (by simp) u)
    | true =>
      have two4 : 2 ≤ t4.left := by cases shared <;> simp at left4 enough <;> omega
      refine ⟨((t4.less 2).set 5 (.bool true)).set 6 .none, rfl, rfl, ⟨rfl, rfl⟩, two_, three_, rfl, rfl, by show t4.left - 2 + 2 = _; omega, ?_⟩
      rw [try_eq _ _ _ _ _ _ rfl]
      rintro _ rfl
      obtain ⟨t, one, new⟩ := raised_assign (i := 6) (X := Thrown P t4 ve args) odd run _ rfl
      have body : view (execBlock fr (.mk #[.assign #[.loc 6] callE] l1 s1)) w1 = .err t := by
        rw [execBlock.eq_1]; exact block_err fr #[.assign #[.loc 6] callE] l1 s1 0 (by simp) w1 _ t (says_of attending _ _ ((still _).quiet _ q1)) one
      obtain ⟨xa, x, is, na, nx, ⟨w0, was⟩, there⟩ := new
      -- the exception is told until its clause has ended: it is let go of there
      let th := t4.thrown xa x args
      have met : th.Met ve (raised t) := is ▸ t4.met_thrown ve xa x args
      refine Exists.imp (fun u h => ⟨h.1, r.forget t4 (((t4.less 1).set 5 (.bool true)).set 6 .none) xa x args _ u was ⟨rfl, rfl, rfl, rfl, rfl⟩ na nx h.2⟩) (try_once fr _ _ _ _ p6 _ .next (P th) (P (th.less 1)) (P (((th.less 1).set 5 (.bool true)).set 6 .none))
        (P ((th.less 1).catch_ (raised t))) (P ((((th.less 1).set 5 (.bool true)).set 6 .none).catch_ (raised t))) (by simp) rfl (still _) (still _) w1 t
        (r.handles th _ (by show 0 < t4.left - 1; omega) met) (r.drops (th.less 1) (((th.less 1).set 5 (.bool true)).set 6 .none) _ met ⟨fun _ h => h, fun _ h => h, rfl⟩) body there (fun z pz => ?_) ?_)
      · obtain ⟨u, one, pu⟩ := does_glob (p := p7) rfl (r.value_ _) z pz
        exact ⟨.cls ve, u, u, by rw [eval.eq_1]; exact one, by rw [is, matches_same]; exact view_pure .., pu⟩
      · refine ends_block (o := .ok .next) (does_step (by simp) (still _) (put ((th.less 1).catch_ (raised t)) 5 (.bool true) _ (by omega) (by show light (t4.vars 5) = true; rw [five_]; rfl) (r.news.light _ _ _ rfl) nofun (does_const _)) ?_)
        exact does_step (by simp) (still _) (put _ 6 .none _ (by omega) (by show light (t4.vars 6) = true; rw [six]; rfl) (r.news.light _ _ _ rfl) nofun (does_const _)) (does_end (by simp))
  obtain ⟨t5, e1, e2, e3, two_, three_, five_, six_, left5, done⟩ := tried
  obtain ⟨w3, one, p3_⟩ := done _ rfl
  have out : (if bad then .none else .tuple #[.int (if shared then 3 else 1), .bool shared] : Value) ≠ .unbound := by cases bad <;> nofun
  have last : Does (P t5) (quick evalB fr (.tuple #[.loc 6 no q8, .loc 5 nr q9, .loc 2 na q10, .loc 3 nb q11]))
      (.tuple #[if bad then .none else .tuple #[.int (if shared then 3 else 1), .bool shared], .bool bad, .list a, .list b]) (P t5) := by
    intro w pw
    obtain ⟨x1, r1, y1⟩ := loc' t5 6 q8 no _ (by omega) six_ out w pw
    obtain ⟨x2, r2, y2⟩ := loc' t5 5 q9 nr _ (by omega) five_ nofun _ y1
    obtain ⟨x3, r3, y3⟩ := loc' t5 2 q10 na _ (by omega) two_ nofun _ y2
    obtain ⟨x4, r4, y4⟩ := loc' t5 3 q11 nb _ (by omega) three_ nofun _ y3
    refine ⟨x4, ?_, y4⟩
    show view (evalB fr (.tuple _)) w = _
    rw [evalB.eq_def]
    simp only
    rw [evalStar.eq_def]
    simp only [List.size_toArray, List.length_cons, List.length_nil, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
    simp only [view_bind, r1, r2, r3, r4, view_pure, End.next]
    rfl
  obtain ⟨w4, two, p4_⟩ := does_return (ss := #[_, _, _, _, _, _]) (lines := l0) (susp := s0) (i := 5) (by simp) rfl (still t5) (still t5) last w3 p3_
  refine ⟨_, t5, w4, Eq.trans ?_ two, ⟨a, b, d, ready.new, rfl, ?_⟩, p4_⟩
  · exact body_next fr #[_, _, _, _, _, _] l0 s0 4 (by simp) w _ w3 (by simp) (says_of attending _ _ ((still _).quiet _ pw)) one
  rw [e1, e2, e3.1, e3.2]; exact ⟨a4, b4, d4, excs4.1, excs4.2, old4, by cases shared <;> cases bad <;> simp at left4 left5 ⊢ <;> omega⟩
end
end LeanPython.VM.Kernel
