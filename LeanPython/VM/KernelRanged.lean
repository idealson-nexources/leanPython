/- `range` found by a run: the class behind the name, and what is read of it. From `Any.Ground` and five values that are read (`Ranged`) come all the hypotheses of `Ranges`, in every world that is told; and they hold together with
`Any.Ground`, `Any.Hosts` and `Any.Writes`, of one machine (`Model.joint`). `for i in range(len(xs)): xs[i] = xs[i] * 2`, from the call. After `KernelListSet.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelListSet
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp CmpOp)

-- ------------------------------------------------------------
-- `Ranges`, of any machine
-- ------------------------------------------------------------

/-- What is true of the class `range` whatever the world: its record `cd`, its `__new__` and its `__init__`. -/
structure RangeRecords (c : U) (cd : ClassData) (newD initD : NFn) : Prop where
  meta_ : cd.mcls = .unbound
  native : cd.native = false
  noNew : cd.noNew = false
  tpNew : cd.tpNew = .unbound
  mixed : cd.mixed = false
  builtin : cd.builtin = true
  keeps : newD.keeps = false
  owner : isCls newD.owner objectT = false
  owner' : isCls initD.owner objectT = true
  others : ∀ t ∈ [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT], isCls (.cls c) t = false
  fn : newD.fn = checkedNew rangeT Containers.rangeNew

/-- **`Ranges`, of any machine**: `ranges_iff` for the interpreter. -/
structure Any.Ranges {W F R : Type} (m : Machine W F R) (k : Shop W) (b : Base W) (c : U) (cd : ClassData) (new init : U) (newD initD : NFn) (n : Nat) (P : W → Prop) : Prop extends RangeRecords c cd newD initD where
  hook : ∀ w, P w → (k.hook w).1 = callAny
  hook_keeps : Stays P k.hook.next
  room : ∀ w, P w → (m.stackLow w).1 = false
  room_keeps : Stays P m.stackLow.next
  cls : ∀ w, P w → (k.cls c w).1 = cd
  cls_keeps : Stays P (k.cls c).next
  new_ : ∀ w, P w → (k.new_ c w).1 = some (.bi "__new__" 0 new)
  new_keeps : Stays P (k.new_ c).next
  init_ : ∀ w, P w → (k.init_ c w).1 = some (.bi "__init__" n init)
  init_keeps : Stays P (k.init_ c).next
  newD_ : ∀ w, P w → (m.rdFn new w).1 = newD
  newD_keeps : Stays P (m.rdFn new).next
  initD_ : ∀ w, P w → (m.rdFn init w).1 = initD
  initD_keeps : Stays P (m.rdFn init).next
  sub : ∀ w, P w → (b.sub (.cls c) rangeT w).1 = true
  sub_keeps : Stays P (b.sub (.cls c) rangeT).next

theorem ranges_iff {c : U} {cd : ClassData} {new init : U} {newD initD : NFn} {n : Nat} {P : World → Prop} : Ranges c cd new init newD initD n P ↔ Any.Ranges python shop base c cd new init newD initD n P :=
  ⟨fun h => { meta_ := h.meta_, native := h.native, noNew := h.noNew, tpNew := h.tpNew, mixed := h.mixed, builtin := h.builtin, keeps := h.keeps, owner := h.owner, owner' := h.owner', others := h.others, fn := h.fn
              hook := h.hook, hook_keeps := h.hook_keeps, room := h.room, room_keeps := h.room_keeps, cls := h.cls, cls_keeps := h.cls_keeps, new_ := h.new_, new_keeps := h.new_keeps, init_ := h.init_, init_keeps := h.init_keeps
              newD_ := h.newD_, newD_keeps := h.newD_keeps, initD_ := h.initD_, initD_keeps := h.initD_keeps, sub := h.sub, sub_keeps := h.sub_keeps },
   fun h => { meta_ := h.meta_, native := h.native, noNew := h.noNew, tpNew := h.tpNew, mixed := h.mixed, builtin := h.builtin, keeps := h.keeps, owner := h.owner, owner' := h.owner', others := h.others, fn := h.fn
              hook := h.hook, hook_keeps := h.hook_keeps, room := h.room, room_keeps := h.room_keeps, cls := h.cls, cls_keeps := h.cls_keeps, new_ := h.new_, new_keeps := h.new_keeps, init_ := h.init_, init_keeps := h.init_keeps
              newD_ := h.newD_, newD_keeps := h.newD_keeps, initD_ := h.initD_, initD_keeps := h.initD_keeps, sub := h.sub, sub_keeps := h.sub_keeps }⟩

/-- **What a run must know of `range`, besides `Ground`**: five values, read wherever something is told. That these reads change nothing that is told, that the stack has room, and what the two records are, `Ground` says. -/
structure Any.Ranged {W : Type} (k : Shop W) (b : Base W) (X : Facts) (A : Life → W → Prop) (c : U) (cd : ClassData) (new init : U) (newD initD : NFn) (n : Nat) : Prop extends RangeRecords c cd newD initD where
  newR : X.records new = some newD
  initR : X.records init = some initD
  hook : ∀ (L : Life) w, A L w → (k.hook w).1 = callAny
  cls : ∀ (L : Life) w, A L w → (k.cls c w).1 = cd
  new_ : ∀ (L : Life) w, A L w → (k.new_ c w).1 = some (.bi "__new__" 0 new)
  init_ : ∀ (L : Life) w, A L w → (k.init_ c w).1 = some (.bi "__init__" n init)
  sub : ∀ (L : Life) w, A L w → (b.sub (.cls c) rangeT w).1 = true
/-- `sub` is no hypothesis where `c` is the class `range`: it is its own subclass. And there is such a `c` (`range_class`). -/
theorem sub_range {c : U} (is : rangeT = .cls c) (w : World) : (base.sub (.cls c) rangeT w).1 = true := by rw [← is]; exact isSubclassRaw_self rangeC w
theorem range_class : ∃ c, rangeT = .cls c := rangeC.2
/-- The same, of the interpreter. -/
abbrev Ranged (X : Facts) (A : Life → World → Prop) : U → ClassData → U → U → NFn → NFn → Nat → Prop := Any.Ranged shop base X A

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {d : Nat} {c : U} {cd : ClassData} {new init : U} {newD initD : NFn} {n : Nat}
include G
/-- To look for a name along the classes of `c` changes nothing that is told, whatever is found. -/
theorem told_look (c : U) (n : Nm) : Keeps (Any.Told A s F d) (lookupMro (.cls c) n) := by
  refine Keeps.bind (x := mroStr c n.h n.s) (Any.held_keeps fun L => G.sought_keeps L c c .unbound n) fun v => ?_
  cases v <;> exact Keeps.pure _
/-- **All of `Ranges`, wherever something is told**, from `Ground` and the five values. So one class, with one record, serves every call of `range` in a run. -/
theorem told_ranges (H : Ranged X A c cd new init newD initD n) (s : Stock) (F : Frame → Option Vars) (d : Nat) : Ranges c cd new init newD initD n (Any.Told A s F d) := ranges_iff.2 {
  H.toRangeRecords with
  hook := Any.held_is fun _ => H.hook _, hook_keeps := Any.held_keeps fun L => G.read L callHook
  room := Any.held_is fun _ => (G.hands _).room, room_keeps := Any.held_keeps fun L => (G.hands L).room_keeps
  cls := Any.held_is fun _ => H.cls _, cls_keeps := Any.held_keeps fun L => G.read L (c.ref ClassData)
  new_ := Any.held_is fun _ => H.new_ _, new_keeps := told_look G c "__new__"
  init_ := Any.held_is fun _ => H.init_ _, init_keeps := told_look G c "__init__"
  newD_ := Any.held_is fun _ w a => G.record _ _ _ w H.newR a, newD_keeps := Any.held_keeps fun L => G.record_keeps L new
  initD_ := Any.held_is fun _ w a => G.record _ _ _ w H.initR a, initD_keeps := Any.held_keeps fun L => G.record_keeps L init
  sub := Any.held_is fun _ => H.sub _, sub_keeps := Any.held_keeps fun L => G.sub_keeps L (.cls c) rangeT }
end

-- ------------------------------------------------------------
-- A loop that writes: from the call
-- ------------------------------------------------------------

/-- `def double(xs): for i in range(len(xs)): xs[i] = xs[i] * 2; return xs`; `range` and `len` by any name. -/
def doubleCode (rn len : Nm) (p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 : Nat) (n0 n1 : String) (l1 l2 l3 : Array Nat) (b1 b2 b3 : Bool) : Block :=
  .mk #[.for_ p1 (.loc 1) (.call p2 (.glob rn p3) #[.call p4 (.glob len p5) #[.loc 0 n0 p6]])
      (.mk #[.assign #[.sub p7 (.loc 0 n0 q1) (.loc 1 n1 q2)] (.bin q3 .mult (.sub q4 (.loc 0 n0 q5) (.loc 1 n1 q6)) (.const (.int 2)))] l2 b2) (.mk #[] l3 b3),
    .ret (.loc 0 n0 q7)] l1 b1
/-- The list after `k` turns: the first `k` numbers are doubled. -/
def doubled (ns : Array Int) (k : Nat) : Array Value := ns.mapIdx fun i n => .int (if i < k then n * 2 else n)
theorem doubled_size (ns : Array Int) (k : Nat) : (doubled ns k).size = ns.size := by simp [doubled]
theorem doubled_zero (ns : Array Int) : doubled ns 0 = ns.map .int := by apply Array.ext <;> simp [doubled]
theorem doubled_all (ns : Array Int) : doubled ns ns.size = ns.map (.int <| · * 2) := by
  apply Array.ext <;> simp +contextual [doubled]
theorem doubled_at (ns : Array Int) (j k : Nat) (h : j < ns.size) : (doubled ns k)[j]? = some (.int (if j < k then ns[j] * 2 else ns[j])) := by simp [doubled, h]
theorem doubled_next (ns : Array Int) (k : Nat) (h : k < ns.size) : (doubled ns k).set! k (.int (ns[k] * 2)) = doubled ns (k + 1) := by
  apply Array.ext
  · simp [doubled]
  intro i a b
  simp only [Array.set!_eq_setIfInBounds, doubled]
  rw [Array.getElem_setIfInBounds (by simpa [doubled] using b)]
  simp only [Array.getElem_mapIdx]
  by_cases e : k = i
  · subst e; simp
  · have : (i < k + 1) = (i < k) := by apply propext; omega
    simp [e, this]
theorem spot_nat {k n : Nat} (h : k < n) : spot (k : Int) n = some k := by
  have : ¬(k : Int) < 0 := by omega
  unfold spot; rw [ite_eq_right this, ite_eq_right (show ¬((k : Int) < 0 ∨ (k : Int) ≥ n) by omega)]; rfl

/-- Less is asked of the end. -/
theorem Does.weaken {α : Type} {A B C : World → Prop} {x : M α} {a : α} (h : Does A x a B) (less : ∀ w, B w → C w) : Does A x a C := fun w aw => let ⟨t, run, bt⟩ := h w aw; ⟨t, run, less t bt⟩

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (H : Writes X A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
  {c : U} {cd : ClassData} {new init : U} {newD initD : NFn} {n : Nat} (Rg : Ranged X A c cd new init newD initD n)
include G H Rg

/-- **`double(xs)`, from the call to the value**: for every list of integers, of any length and any size, the call gives the list that it was given, whose numbers are doubled. `Ground`, `Writes` and `Ranged` are used together, on the same
worlds. -/
theorem double_call {f xs : U} {fd : FuncData} {ns : Array Int} {rn len : Nm} {p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 : Nat} {n0 n1 : String} {l1 l2 l3 : Array Nat} {b1 b2 b3 : Bool} (fn : X.funcs f = some fd)
    (usual : Usual fd.code.info 1) (slots : 1 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = doubleCode rn len p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 n0 n1 l1 l2 l3 b1 b2 b3)
    (range_ : X.Finds fd.globals fd.builtins rn (.cls c)) (len_ : X.Len fd.globals fd.builtins len) (is : s.isList xs) (holds : s.lists xs = ns.map .int) :
    Does (Any.Told A s F d) (callFunc f #[.list xs] #[]) (.list xs) (Any.Told A { s with lists := s.lists.at xs (ns.map (.int <| · * 2)) } F d) := by
  have R := runtime_of G
  let σ0 : Vars := Vars.of #[.list xs]
  let σ (k : Nat) : Vars := match k with | 0 => σ0 | k + 1 => σ0.set 1 (.int k)
  let S (k : Nat) : Stock := { s with lists := s.lists.at xs (doubled ns k) }
  have S0 : S 0 = s := by show ({ s with lists := s.lists.at xs (doubled ns 0) } : Stock) = s; rw [doubled_zero, ← holds, Heap.at_self]
  have at_xs (k) : (S k).lists xs = doubled ns k := Heap.at_same ..
  have zero (k) : σ k 0 = .list xs := by cases k <;> rfl
  have light_ (k) : light (σ k 1) = true := by cases k <;> rfl
  have next (k) : (σ k).set 1 (.int k) = σ (k + 1) := by
    cases k with
    | zero => rfl
    | succ k => funext j; simp only [σ, Vars.set]; split <;> rfl
  have one_ : ∀ v ∈ #[Value.list xs], X.quiet s.isList s.isDict v := Any.one_fit (.list is)
  refine told_goes R (o := some (.list xs)) (ve := f) (given := #[]) fn usual one_ room nofun fun fr _ fc fg fb => ⟨σ ns.size, ?_⟩
  have on (τ : Vars) := Any.on_ F fr τ
  have size : 1 < fr.code.info.slotNames.size := by rw [fc]; exact slots
  let P (k j : Nat) : World → Prop := Any.Told A (S k) (opened F fr (σ j)) (d + 1)
  have still (k j) : Still fr (P k j) := (calls_iff.2 (Any.held_calls R (on _))).toStill
  have slot (k) := locals_iff.2 (Any.held_locals R (s := S k) (F := F) (fr := fr) (d0 := d + 1))
  have list_ (k j p) : Does (P k j) (quick evalB fr (.loc 0 n0 p)) (.list xs) (P k j) := by
    have := does_loc (n := n0) (p := p) (slot k) (σ := σ j) (i := 0) (by omega) (by rw [zero]; nofun); rw [zero] at this; exact this
  have index_ (k p) : Does (P k (k + 1)) (quick evalB fr (.loc 1 n1 p)) (.int k) (P k (k + 1)) :=
    does_loc (n := n1) (p := p) (slot k) (σ := σ (k + 1)) (i := 1) (by omega) (by simp [σ, Vars.set])
  have len' : Length fr len (P 0 0) := length_iff.2 (Any.held_length R fg fb len_)
  rw [fc, code]
  refine does_body (B := P ns.size ns.size) (by simp) (by have := still 0 0; simp only [P, S0] at this; exact this) (fun e h => by cases h) ?_
    (Does.weaken (does_return (by simp) rfl (still _ _) (still _ _) (list_ ns.size ns.size q7)) fun w h => by
      simp only [P, S, doubled_all] at h; exact h)
  have iter : Does (P 0 0) (eval fr (.call p2 (.glob rn p3) #[.call p4 (.glob len p5) #[.loc 0 n0 p6]])) (.range 0 ns.size 1) (P 0 0) := by
    refine does_range (told_ranges G Rg _ _ _) (calls_iff.2 (Any.held_calls R (on _))) ns.size (does_glob rfl (named_iff.2 (Any.held_named R fg fb range_))) ?_
    obtain ⟨tag, r, general, named, rec_, rec_keeps⟩ := len'
    have := does_len (p := p4) (does_glob (p := p5) rfl named) rec_ rec_keeps (list_ 0 0 p6) (calls_iff.2 (Any.held_calls R (on _))) (l := doubled ns 0) (fun w h => by
      obtain ⟨_, a, _⟩ := h; exact (G.holds _ xs w is a).trans (at_xs 0)) (Any.held_keeps fun L => G.holds_keeps L xs)
    rw [doubled_size] at this; exact this
  refine does_for_range (B := P 0 0) (C := P ns.size ns.size) (by simp only [P, S0] at iter; simp only [P, S0]; exact iter) ?_ (does_end (by simp))
  rw [rangeLen_one, Int.toNat_natCast]
  refine range_rule (I := fun k => P k k) (J := fun k => P k (k + 1)) (fun k _ => still k k) (fun k _ => ?_) fun k h => ?_
  · have := does_setInt (slot k) (σ := σ k) (i := 1) (k : Int) size (light_ k) (.small rfl)
    rw [next] at this
    simpa using this
  · refine does_only (still k (k + 1)) nofun ?_
    have item : (doubled ns k)[k]? = some (.int ns[k]) := by rw [doubled_at _ _ _ h]; simp
    have place_ : spot (k : Int) ((S k).lists xs).size = some k := by rw [at_xs, doubled_size]; exact spot_nat h
    have value : Does (P k (k + 1)) (quick evalB fr (.bin q3 .mult (.sub q4 (.loc 0 n0 q5) (.loc 1 n1 q6)) (.const (.int 2)))) (.int (ns[k] * 2)) (P k (k + 1)) :=
      does_arith (op := .mult) rfl (does_at (l := doubled ns k) (list_ k (k + 1) q5) (index_ k q6) (fun w ⟨_, a, _⟩ => (G.holds _ xs w is a).trans (at_xs k)) (Any.held_keeps fun L => G.holds_keeps L xs) (Any.held_keeps fun L => G.pos L q4)
        (by rw [doubled_size]; exact spot_nat h) item) (does_const _)
    have := told_assign_at G H (p := p7) (still k (k + 1)) (s := S k) is value (list_ k (k + 1) q1) (index_ k q2) rfl (index_int k) place_
      (.small (by rw [at_xs, getElem!_def, item]; rfl)) (.small (v := .int (ns[k] * 2)) rfl)
    refine Does.weaken this fun w hw => ?_
    have e : (S k).put xs k (.int (ns[k] * 2)) = S (k + 1) := by
      simp only [Stock.put, S, Heap.at_same, doubled_next ns k h, Heap.at_at]
    rw [e] at hw; exact hw
end

-- ------------------------------------------------------------
-- They hold together
-- ------------------------------------------------------------

namespace Model
open Classical in
/-- The shop of `makes`, where one class more, `c`, is read: `range`. What is told of the classes of a module (`X.classes`) says nothing of it: these are written in Python, or keep their arguments. -/
noncomputable def selling (X : Facts) (names : Nat → U) (c : U) (cd : ClassData) (new init : U) (n : Nat) : Shop Store := { makes X names with
  cls := fun u w => if u = c then (cd, w) else (makes X names).cls u w
  new_ := fun u w => if u = c then (some (.bi "__new__" 0 new), w) else (makes X names).new_ u w
  init_ := fun u w => if u = c then (some (.bi "__init__" n init), w) else (makes X names).init_ u w }

section
variable (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) (c : U) (cd : ClassData) (new init : U) (n : Nat)
include apart
/-- One class more changes no law, if nothing else is told of it. -/
theorem ground_selling (none_ : X.classes c = none) :
    Any.Ground (running X names ve args) (selling X names c cd new init n) (member X) (fun _ _ w => (false, w)) (fun _ => id) (idle X names ve args) X Right (light · = true) (Tells X names) :=
  let G := ground names apart X ve args
  have ne {u : U} {ci : ClassFacts} (h : X.classes u = some ci) : u ≠ c := fun e => by subst e; rw [none_] at h; cases h
  have cls {u : U} (e : u ≠ c) : (selling X names c cd new init n).cls u = (makes X names).cls u := by funext w; simp [selling, e]
  have new' {u : U} (e : u ≠ c) : (selling X names c cd new init n).new_ u = (makes X names).new_ u := by funext w; simp [selling, e]
  have init' {u : U} (e : u ≠ c) : (selling X names c cd new init n).init_ u = (makes X names).init_ u := by funext w; simp [selling, e]
  { G with
    classes := fun L u ci qD h a b r o => by
      have g := G.classes L u ci qD h a b r o; have e := ne h
      exact { hook := g.hook, cls := by rw [cls e]; exact g.cls, new_ := by rw [new' e]; exact g.new_, new_keeps := by rw [new' e]; exact g.new_keeps
              init_ := by rw [init' e]; exact g.init_, init_keeps := by rw [init' e]; exact g.init_keeps, newD_ := g.newD_, owner := g.owner, others := g.others }
    keeping := fun L u ci qD gD h a b r r' k o s => by
      have g := G.keeping L u ci qD gD h a b r r' k o s; have e := ne h
      exact { hook := g.hook, cls := by rw [cls e]; exact g.cls, new_ := by rw [new' e]; exact g.new_, new_keeps := by rw [new' e]; exact g.new_keeps
              init_ := by rw [init' e]; exact g.init_, init_keeps := by rw [init' e]; exact g.init_keeps, newD_ := g.newD_, initD_ := g.initD_
              first := g.first, first_keeps := g.first_keeps, keeps := g.keeps, owner := g.owner, others := g.others }
    class_ := fun L u ci w h a => by rw [cls (ne h)]; exact G.class_ L u ci w h a }

/-- **`Ground`, `Hosts`, `Writes`, `Ranged` and `Ranges` hold together, of one machine and of the same worlds**, for any facts that tell nothing of the class `c` but the records of its two functions. `spare`: a cell of no record. -/
theorem joint (none_ : X.classes c = none) (spare : U) (free : X.records spare = none) {newD initD : NFn} (newR : X.records new = some newD) (initR : X.records init = some initD) (is : RangeRecords c cd newD initD) :
    Any.Ground (running X names ve args) (selling X names c cd new init n) (member X) (fun _ _ w => (false, w)) (fun _ => id) (idle X names ve args) X Right (light · = true) (Tells X names) ∧
    Any.Hosts (running X names ve args) (waits spare) (begins X) (lodge spare) (fun w => (w.current, w)) X (Tells X names) ∧
    Any.Writes (running X names ve args) (puts X) X (Tells X names) ∧
    Any.Ranged (selling X names c cd new init n) (idle X names ve args) X (Tells X names) c cd new init newD initD n ∧
    ∀ s F d, Any.Ranges (running X names ve args) (selling X names c cd new init n) (idle X names ve args) c cd new init newD initD n (Any.Told (Tells X names) s F d) := by
  have cls : (selling X names c cd new init n).cls c = fun w => (cd, w) := by funext w; simp [selling]
  have new' : (selling X names c cd new init n).new_ c = fun w => (some (.bi "__new__" 0 new), w) := by funext w; simp [selling]
  have init' : (selling X names c cd new init n).init_ c = fun w => (some (.bi "__init__" n init), w) := by funext w; simp [selling]
  have G := ground_selling names apart X ve args c cd new init n none_
  refine ⟨G, hosts names X ve args spare free, writes names X ve args, { is with newR, initR, hook := fun _ _ _ => rfl, cls := fun _ _ _ => by rw [cls], new_ := fun _ _ _ => by rw [new'], init_ := fun _ _ _ => by rw [init'], sub := fun _ _ _ => rfl },
    fun s F d => { is with
      hook := fun _ _ => rfl, hook_keeps := fun _ h => h, room := fun _ _ => rfl, room_keeps := fun _ h => h, cls := fun _ _ => by rw [cls], cls_keeps := by rw [cls]; exact fun _ h => h
      new_ := fun _ _ => by rw [new'], new_keeps := by rw [new']; exact fun _ h => h, init_ := fun _ _ => by rw [init'], init_keeps := by rw [init']; exact fun _ h => h
      newD_ := Any.held_is fun _ w a => G.record _ _ _ w newR a, newD_keeps := fun _ h => h, initD_ := Any.held_is fun _ w a => G.record _ _ _ w initR a, initD_keeps := fun _ h => h
      sub := fun _ _ => rfl, sub_keeps := fun _ h => h }⟩
end

/-- The machine `makes`, which knows no class but those that are told, has no `range`: `Ranges` asks of the record that it says `builtin`. So `Ranges` is refused of it, and `selling` is needed. -/
theorem unsold (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (c : U) (cd : ClassData) (new init : U) (newD initD : NFn) (n : Nat) (P : Store → Prop)
    (h : Any.Ranges (running X names ve args) (makes X names) (idle X names ve args) c cd new init newD initD n P) (w : Store) : ¬P w := fun p => by
  have a := h.cls w p; have b := h.builtin
  subst a; simp [makes, recorded] at b

open Classical in
/-- **All that `double_call`, `store_call` and `pair_call` ask of a module and of its memory can be had together**: a machine with the laws of `joint`, where the names `range` and `len` are found, the three functions are there, `IndexError` is a class whose
instances may be made, and a world to begin with, of which it is told that the list `xs` holds the numbers `ns`; 1023 objects can be made. Three things are asked of constants that the kernel does not see into: `object` is a class that is `object`; the class of
`range` is none of eight others. -/
theorem joint_world (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (args : Array Value) (object : Value) (isObj : isCls object objectT = true)
    (others : ∀ t ∈ [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT], isCls (.cls (names 7)) t = false) (ns : Array Int) (i j : Int) (d : Nat) :
    ∃ (X : Facts) (c new init double store pair err xs : U) (cd : ClassData) (newD initD : NFn) (rn len : Nm) (fd fs fp : FuncData),
      X.funcs double = some fd ∧ Usual fd.code.info 1 ∧ 1 < fd.code.info.slotNames.size ∧ (∃ l1 l2 l3, fd.code.body = doubleCode rn len 0 0 0 0 0 0 0 0 0 0 0 0 0 0 "xs" "i" l1 l2 l3 false false false) ∧
      X.Finds fd.globals fd.builtins rn (.cls c) ∧ X.Len fd.globals fd.builtins len ∧
      X.funcs store = some fs ∧ Usual fs.code.info 3 ∧ 2 < fs.code.info.slotNames.size ∧ (∃ l, fs.code.body = storeCode 0 0 0 0 0 "xs" "i" "v" l false) ∧
      X.funcs pair = some fp ∧ Usual fp.code.info 3 ∧ 2 < fp.code.info.slotNames.size ∧ (∃ l, fp.code.body = pairCode i j 0 0 0 0 0 "xs" "ys" "v" l false) ∧ X.mild err ∧ d < X.limit ∧
      ∃ (m : Machine Store Frame U) (k : Shop Store) (b : Base Store) (put : U → Nat → Value → Store → Store) (A : Life → Store → Prop) (s : Stock) (w : Store),
        (∃ i learn share T Easy, Any.Ground m k i learn share b X T Easy A) ∧ (∃ wait taken native current, Any.Hosts m wait taken native current X A) ∧ Any.Writes m put X A ∧ (∃ n, Any.Ranged k b X A c cd new init newD initD n) ∧
        s.isList xs ∧ s.lists xs = ns.map .int ∧ s.left = 1023 ∧ Any.Told A s (fun _ => none) d w := by
  have ne {i j : Nat} (h : i ≠ j) : names i ≠ names j := fun e => h (apart i j e)
  let nm := Nm.plain
  let bD : Block := doubleCode (nm "range") (nm "len") 0 0 0 0 0 0 0 0 0 0 0 0 0 0 "xs" "i" #[] #[] #[] false false false
  let bS : Block := storeCode 0 0 0 0 0 "xs" "i" "v" #[] false
  let bP : Block := pairCode i j 0 0 0 0 0 "xs" "ys" "v" #[] false
  let newD : NFn := { fn := checkedNew rangeT Containers.rangeNew }
  let initD : NFn := { fn := fun _ _ => pure .none, owner := object }
  let cd : ClassData := { recorded (names 1) none with name := "range", builtin := true }
  let X : Facts := {
    funcs := fun u => if u = names 2 then some (func (names 0) (names 1) 1 2 bD) else if u = names 3 then some (func (names 0) (names 1) 3 3 bS) else if u = names 4 then some (func (names 0) (names 1) 3 3 bP) else none
    names := fun u n => some (if u = names 0 then .unbound else if n.s = "range" then .cls (names 7) else if n.s = "len" then .bi "len" 0 (names 5) else .unbound)
    records := fun u => if u = names 5 then some { fn := fun _ _ => pure .none, one := some (lenOne fun _ _ => pure .none) } else if u = names 8 then some newD else if u = names 9 then some initD else none
    classes := fun _ => none, props := fun _ => none, limit := d + 1, mild := (· = names 10), tame := fun _ => False }
  have is : RangeRecords (names 7) cd newD initD := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, isObj, others, rfl⟩
  obtain ⟨G, H, Wr, Rg, _⟩ := joint names apart X (names 10) args (names 7) cd (names 8) (names 9) 2 rfl (names 11) (by simp [X, ne]) (newD := newD) (initD := initD) (by simp [X, ne]) (by simp [X, ne]) is
  refine ⟨X, names 7, names 8, names 9, names 2, names 3, names 4, names 10, names 6, cd, newD, initD, nm "range", nm "len", func (names 0) (names 1) 1 2 bD, func (names 0) (names 1) 3 3 bS, func (names 0) (names 1) 3 3 bP,
    by simp only [X, ↓reduceIte], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [func, Code.info], ⟨_, _, _, rfl⟩, .inr ⟨by simp [X, func], by simp [X, func, nm, Nm.plain, ne]⟩,
    ⟨"len", names 5, { fn := fun _ _ => pure .none, one := some (lenOne fun _ _ => pure .none) }, _, .inr ⟨by simp [X, func], by simp [X, func, nm, Nm.plain, ne]⟩, by simp only [X, ↓reduceIte], rfl⟩,
    by simp [X, ne], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [func, Code.info], ⟨_, rfl⟩,
    by simp [X, ne], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [func, Code.info], ⟨_, rfl⟩, rfl, Nat.lt_succ_self d,
    _, _, _, _, _, ⟨Vars.of #[], fun _ => ns.map .int, fun _ => [], (· = names 6), fun _ => False, fun _ => none, 1023, .none⟩,
    { lists := fun _ => ns.map .int, cells := fun _ => .empty, held := fun _ => .none, vars := fun _ => Vars.of #[], made := 12, frames := 0, depth := d, pending := .none, handled := .none, excs := fun _ => none, ticks := 0, alert := false },
    ⟨_, _, _, _, _, G⟩, ⟨_, _, _, _, H⟩, Wr, ⟨_, Rg⟩, rfl, rfl, rfl,
    ⟨fun _ => .empty, ⟨⟨⟨rfl, fun _ _ => rfl, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h), fun u h => h.elim (fun h => ⟨6, show 6 < 12 by omega, h⟩) (·.elim False.elim fun h => absurd rfl h), fun _ h => h.elim, fun _ _ h => nomatch h⟩,
      ⟨rfl, rfl, rfl, .inl rfl⟩, (· = names 6), fun _ => False, fun _ => False, ⟨fun u _ v m => ?_, fun _ h => h.elim, fun _ _ h => h.elim⟩, ⟨fun _ h => h, fun _ h => h, fun _ h => absurd rfl h⟩, fun u h => h.elim (fun h => ⟨6, show 6 < 12 by omega, h⟩) (·.elim False.elim False.elim),
      fun _ _ h => (nomatch h), fun _ h => h.elim, (fun _ h => nomatch h), nofun, nofun⟩, fun _ h => h.elim⟩⟩
  obtain ⟨n, _, rfl⟩ := Array.mem_map.1 m
  exact .small rfl
end Model
end LeanPython.VM.Kernel
