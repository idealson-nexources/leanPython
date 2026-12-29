/- One bundle of laws for all that a program of plain functions rests on: what C does with frames, variables, lists, dicts, new cells, classes and exceptions (`Any.Runtime`), said once, of worlds of
which `Life` tells the content. From it and from what the module holds at the start (`Facts`), the hypotheses on frames of the other files are theorems: `Enters`, `Gated`, `Summed`, `Mixes`,
`Opened`, `Inits`, `Runner`. After `KernelNewModel.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelNewModel
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

/-- What is told of a world: what the lists hold, what the cells of the dicts hold, which cells are lists and dicts that live, the variables of the frames that run, and the depth. -/
structure Life where
  lists : Heap
  cells : U → Dict
  isList : U → Prop
  isDict : U → Prop
  frames : Frame → Option Vars
  depth : Nat

/-- A frame more, or other variables for one that was there; a frame less. -/
noncomputable def opened (F : Frame → Option Vars) (fr : Frame) (σ : Vars) : Frame → Option Vars := by classical exact fun f => if f = fr then some σ else F f
noncomputable def closed (F : Frame → Option Vars) (fr : Frame) : Frame → Option Vars := by classical exact fun f => if f = fr then none else F f
theorem opened_same (F : Frame → Option Vars) (fr : Frame) (σ : Vars) : opened F fr σ fr = some σ := by simp [opened]
theorem opened_other (F : Frame → Option Vars) {fr g : Frame} (σ : Vars) (ne : g ≠ fr) : opened F fr σ g = F g := by simp [opened, ne]
theorem opened_opened (F : Frame → Option Vars) (fr : Frame) (σ τ : Vars) : opened (opened F fr σ) fr τ = opened F fr τ := by funext g; by_cases h : g = fr <;> simp [opened, h]
theorem closed_opened {F : Frame → Option Vars} {fr : Frame} (σ : Vars) (no : F fr = none) : closed (opened F fr σ) fr = F := by
  funext g; by_cases h : g = fr <;> simp [closed, opened, h, no]

namespace Life
def isLive (L : Life) (u : U) : Prop := L.isList u ∨ L.isDict u
noncomputable def cell (L : Life) (r : U) (d : Dict) : Life := { L with cells := under L.cells r d }
noncomputable def list (L : Life) (r : U) (a : Array Value) : Life := { L with lists := L.lists.at r a }
noncomputable def frame (L : Life) (fr : Frame) (σ : Vars) : Life := { L with frames := opened L.frames fr σ }
end Life

/-- What the program has made before and leaves as it is: functions, names of the module and built-in names, records of functions in C, classes, properties. `none`: nothing is said. -/
structure ClassFacts where
  /-- `clsKind`. -/
  kind : UInt8
  /-- What a name of the class or of its bases has; `.unbound`: nothing. -/
  has : Nm → Option Value
  new_ : U
  init : U
structure Facts where
  funcs : U → Option FuncData
  names : U → Nm → Option Value
  records : U → Option NFn
  classes : U → Option ClassFacts
  props : U → Option PropData
  /-- The recursion limit. -/
  limit : Nat
  /-- The exceptions of this run: no `AttributeError`, and their end runs no code of the program. -/
  mild : Value → Prop

/-- A function of positional parameters only, none captured, no generator, called with as many arguments: what `usualPrim` tests. -/
def Usual (i : CodeInfo) (n : Nat) : Prop := i.simple = true ∧ i.kind = .plain ∧ i.useNs = false ∧ i.coded = false ∧ i.tracer = false ∧ i.npos = n
/-- `n` is found by a function whose globals and built-in names are these dicts. -/
def Facts.Finds (X : Facts) (globals builtins : U) (n : Nm) (v : Value) : Prop := X.names globals n = some v ∨ (X.names globals n = some .unbound ∧ X.names builtins n = some v)
/-- `len`, a built-in name with its own record. -/
def Facts.Len (X : Facts) (globals builtins : U) (n : Nm) : Prop := ∃ tag r f general, X.Finds globals builtins n (.bi tag 0 r) ∧ X.records r = some f ∧ f.one = some (lenOne general)
/-- The names that an instance of the class may have as attributes: nothing of the class stands there. -/
def ClassFacts.free (ci : ClassFacts) (n : Nm) : Prop := n.h = hashOf (key n) ∧ ci.has n = some .unbound
/-- An ordinary class: a `__dict__` for its instances, and none of `__getattribute__`, `__getattr__`, `__setattr__`. -/
def ClassFacts.Simple (ci : ClassFacts) : Prop := (ci.kind &&& 1 == 1) = false ∧ (ci.kind &&& 2 == 0) = false ∧ (ci.kind &&& 4 != 0) = false ∧ (ci.kind &&& 8 == 0) = true
/-- The class has at `n` a property whose getter is `g`. -/
def ClassFacts.Getter (ci : ClassFacts) (X : Facts) (isProp : Value → Bool) (n : Nm) (g : U) : Prop :=
  ∃ ac aa pr pd, ci.has n = some (.obj ac aa (.prop pr)) ∧ X.props pr = some pd ∧ pd.get = .func g ∧ isProp ac = true

namespace Any
/-- **The laws of the runtime.** `A L`: the worlds of which `L` tells. A law of a primitive says what it gives there and what `L` becomes. `T`: the dicts whose table is right, `Easy`: values whose
end runs no code. `learn` and `share` are what a class and a dict do of the keys of an instance. No frame of the program, no name of it and no value stand here: `Facts` and the code do. -/
structure Runtime {W : Type} (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (X : Facts) (T : Dict → Prop) (Easy : Value → Prop)
    (A : Life → W → Prop) : Prop where
  body : ∀ fr, m.body fr = fr.code.body
  size : ∀ fr, m.size fr = fr.code.info.slotNames.size
  -- frames
  calls : ∀ (L : Life) fr, L.frames fr ≠ none → Calls m fr (A L)
  quiet_keeps : ∀ (L : Life), Stays (A L) m.attending.next
  untraced_keeps : ∀ (L : Life), Stays (A L) m.tracing.next
  usual : ∀ (L : Life) r fd args w, X.funcs r = some fd → Usual fd.code.info args.size → A L w → (m.usual r args w).1 = true
  usual_keeps : ∀ (L : Life) r args, Stays (A L) (m.usual r args).next
  open_ : ∀ (L : Life) r fd args w, X.funcs r = some fd → Usual fd.code.info args.size → A L w → L.frames (m.opened r args w).1 = none ∧ (m.opened r args w).1.code = fd.code ∧
    (m.opened r args w).1.globals = fd.globals ∧ (m.opened r args w).1.builtins = fd.builtins ∧ A (L.frame (m.opened r args w).1 (Vars.of args)) (m.opened r args w).2
  enter : ∀ (L : Life) fr, Stays (A L) (m.enter fr)
  forget : ∀ (L : Life) fr w, A L w → A { L with frames := closed L.frames fr } w
  leaves : ∀ (L : Life) fr, L.frames fr = none → Leaves m fr (A L)
  thrown : ∀ (L : Life) fr, Stays (A L) fun w => m.goOn (m.back fr (m.callPos fr w))
  alone : ∀ (L : Life) w, A L w → (m.traceErr w).1 = none
  -- the depth
  deep : ∀ (L : Life) w, A L w → (m.deep w).1 = L.depth
  deep_keeps : ∀ (L : Life), Stays (A L) m.deep.next
  limit : ∀ (L : Life) w, A L w → (m.limit w).1 = X.limit
  limit_keeps : ∀ (L : Life), Stays (A L) m.limit.next
  deepen : ∀ (L : Life) d w, A L w → A { L with depth := d } (m.deepen d w)
  depth : ∀ (L : Life) d w, A L w → A { L with depth := d } (m.depth d w)
  calm : ∀ fr d, Leaves m fr (Deep m d)
  written : ∀ d w, Deep m d (m.deepen d w) ∧ Deep m d (m.depth d w)
  -- variables, names
  locals : ∀ (L : Life) fr, L.frames fr ≠ none → Locals m fr (fun _ => True) fun σ => A (L.frame fr σ)
  glob : ∀ (L : Life) fr n v w, X.names fr.globals n = some v → A L w → (m.glob fr n w).1 = v
  glob_keeps : ∀ (L : Life) fr n, Stays (A L) (m.glob fr n).next
  built : ∀ (L : Life) fr n v w, X.names fr.builtins n = some v → A L w → (m.built fr n w).1 = v
  built_keeps : ∀ (L : Life) fr n, Stays (A L) (m.built fr n).next
  record : ∀ (L : Life) r f w, X.records r = some f → A L w → (m.rdFn r w).1 = f
  record_keeps : ∀ (L : Life) r, Stays (A L) (m.rdFn r).next
  -- lists
  grows : ∀ (L : Life) fr r, L.frames fr ≠ none → L.isList r → Grows m fr r (fun _ => True) fun l => A (L.list r l)
  holds : ∀ (L : Life) r w, L.isList r → A L w → (m.rdList r w).1 = L.lists r
  holds_keeps : ∀ (L : Life) r, Stays (A L) (m.rdList r).next
  same : ∀ (L : Life) r w, L.isList r → A L w → (m.is (.list r) (.list r) w).1 = true
  same_keeps : ∀ (L : Life) r s, Stays (A L) (m.is (.list r) (.list s)).next
  -- new cells
  tick : ∀ (L : Life), Stays (A L) k.tick
  list_new : ∀ (L : Life) a w, A L w → ¬L.isLive (k.cell a w).1
  list_ : ∀ (L : Life) a w, A L w → A { L.list (k.cell a w).1 a with isList := fun u => L.isList u ∨ u = (k.cell a w).1 } (k.cell a w).2
  dict_new : ∀ (L : Life) d w, A L w → T d → ¬L.isLive (k.cellD d w).1
  dict_ : ∀ (L : Life) d w, A L w → T d → A { L.cell (k.cellD d w).1 d with isDict := fun u => L.isDict u ∨ u = (k.cellD d w).1 } (k.cellD d w).2
  -- dicts, attributes
  tables : Tables m T fun _ => True
  bare : ∀ d, T d → d.fwd = none
  dicts : ∀ (L : Life) r, L.isDict r → Laws m.mem r T (fun _ => True) Easy fun e => A (L.cell r e)
  easy : ∀ v, light v = true → Easy v
  adds : ∀ (L : Life) c d p ci, X.classes c = some ci → ci.Simple → L.isDict d → Adds m (i c d p) (learn c d) (share d) d ci.free T (fun _ => True) Easy fun e => A (L.cell d e)
  shows : ∀ (L : Life), Shows m k T (fun _ => True) (A L)
  -- classes, properties
  classes : ∀ (L : Life) c ci qD, X.classes c = some ci → ci.Simple → X.records ci.new_ = some qD → k.isObject qD.owner = true → Classes m k c ci.init ci.new_ qD T (A L)
  kind : ∀ (L : Life) c d p ci w, X.classes c = some ci → A L w → ((i c d p).kind w).1 = ci.kind
  kind_keeps : ∀ (L : Life) c d p, Stays (A L) (Step.next (i c d p).kind)
  sought : ∀ (L : Life) c d p ci n v w, X.classes c = some ci → ci.has n = some v → A L w → ((i c d p).sought n w).1 = v
  sought_keeps : ∀ (L : Life) c d p n, Stays (A L) (Step.next ((i c d p).sought n))
  own : ∀ (L : Life) c d p n w, L.isDict d → look (pairs (L.cells d)) (key n) = none → A L w → ((i c d p).own n w).1 = .unbound
  own_keeps : ∀ (L : Life) c d p n, Stays (A L) (Step.next ((i c d p).own n))
  prop : ∀ (L : Life) pr pd w, X.props pr = some pd → A L w → (m.rdProp pr w).1 = pd
  prop_keeps : ∀ (L : Life) pr, Stays (A L) (m.rdProp pr).next
  hands : ∀ (L : Life), Hands m (A L)
  -- exceptions
  taken : ∀ e w, (m.mem.take (m.mem.wait e w)).1 = e
  handles : ∀ (L : Life) fr e, X.mild e → Handles m k fr e (A L)
  through : ∀ (L : Life) e, X.mild e → Through m e (A L)
  linked : ∀ (L : Life) e c, X.mild e → Stays (A L) (m.context e c)
  handled : ∀ (L : Life), Stays (A L) m.handled.next

-- ------------------------------------------------------------
-- What the program tells of its dicts: their pairs
-- ------------------------------------------------------------

/-- The columns of `e` are in order, its keys are texts and integers, and its pairs are `l`. -/
def Has (e : Dict) (l : Pairs) : Prop := Cols e ∧ Keyed (pairs e) ∧ pairs e = l
/-- The worlds where the lists and the dicts hold what `s` says, the frames of `F` run, and the depth is `d`. -/
def Held {W : Type} (A : Life → W → Prop) (s : Stock) (F : Frame → Option Vars) (d : Nat) (w : W) : Prop :=
  ∃ c : U → Dict, A ⟨s.lists, c, s.isList, s.isDict, F, d⟩ w ∧ ∀ u, s.isDict u → Has (c u) (s.dicts u)
/-- The same, but the cell `r` holds the dict `e`. -/
def Raw {W : Type} (A : Life → W → Prop) (s : Stock) (F : Frame → Option Vars) (d : Nat) (r : U) (e : Dict) (w : W) : Prop :=
  ∃ c : U → Dict, A (Life.cell ⟨s.lists, c, s.isList, s.isDict, F, d⟩ r e) w ∧ ∀ u, s.isDict u → u ≠ r → Has (c u) (s.dicts u)

section
variable {W : Type} {A : Life → W → Prop} {s : Stock} {F : Frame → Option Vars} {d : Nat} {r : U}
theorem under_self {α : Type} (f : U → α) (r : U) : under f r (f r) = f := by funext u; by_cases h : u = r <;> simp [under, h]
theorem under_under {α : Type} (f : U → α) (r : U) (x y : α) : under (under f r x) r y = under f r y := by funext u; by_cases h : u = r <;> simp [under, h]
theorem kept_raw (is : s.isDict r) (l : Pairs) : Kept (Raw A s F d r) l = Held A { s with dicts := under s.dicts r l } F d := by
  funext w; apply propext; constructor
  · rintro ⟨e, ⟨c, a, o⟩, h⟩
    refine ⟨under c r e, a, fun u hu => ?_⟩
    by_cases q : u = r
    · subst q; simp only [under_same]; exact h
    · simp only [under_other _ _ q]; exact o u hu q
  · rintro ⟨c, a, o⟩
    refine ⟨c r, ⟨c, by simp only [Life.cell, under_self]; exact a, fun u hu q => ?_⟩, ?_⟩
    · have := o u hu; simp only [under_other _ _ q] at this; exact this
    · have := o r is; simp only [under_same] at this; exact this

theorem held_keeps {f : W → W} (h : ∀ L, Stays (A L) f) : Stays (Held A s F d) f := fun w ⟨c, a, o⟩ => ⟨c, h _ w a, o⟩
theorem raw_keeps {f : W → W} (h : ∀ L, Stays (A L) f) (e : Dict) : Stays (Raw A s F d r e) f := fun w ⟨c, a, o⟩ => ⟨c, h _ w a, o⟩
theorem held_is {p : W → Prop} (h : ∀ c, ∀ w, A ⟨s.lists, c, s.isList, s.isDict, F, d⟩ w → p w) : ∀ w, Held A s F d w → p w := fun w ⟨c, a, _⟩ => h c w a
theorem on_ (F : Frame → Option Vars) (fr : Frame) (σ : Vars) : opened F fr σ fr ≠ none := by rw [opened_same]; nofun
end

section
variable {W : Type} {m : Machine W Frame U} {k : Shop W} {i : U → U → Value → Instance W} {learn : U → U → Step W Bool} {share : U → W → W} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop}
  {A : Life → W → Prop} (R : Runtime m k i learn share X T Easy A) {s : Stock} {F : Frame → Option Vars} {d0 : Nat} {fr : Frame}
include R

theorem held_calls (on : F fr ≠ none) : Calls m fr (Held A s F d0) where
  quiet := held_is fun _ w a => (R.calls _ fr on).quiet w a
  untraced := held_is fun _ w a => (R.calls _ fr on).untraced w a
  plain := held_is fun _ w a => (R.calls _ fr on).plain w a
  quiet_keeps := held_keeps R.quiet_keeps
  untraced_keeps := held_keeps R.untraced_keeps
  plain_keeps := fun w ⟨c, a, o⟩ => ⟨c, (R.calls _ fr on).plain_keeps w a, o⟩
  pos_keeps p := fun w ⟨c, a, o⟩ => ⟨c, (R.calls _ fr on).pos_keeps p w a, o⟩
  empty f n := held_is fun _ w a => (R.calls _ fr on).empty f n w a
  empty_keeps f n := fun w ⟨c, a, o⟩ => ⟨c, (R.calls _ fr on).empty_keeps f n w a, o⟩
  room := held_is fun _ w a => (R.calls _ fr on).room w a
  room_keeps := fun w ⟨c, a, o⟩ => ⟨c, (R.calls _ fr on).room_keeps w a, o⟩

theorem held_locals : Locals m fr (fun _ => True) fun σ => Held A s (opened F fr σ) d0 := by
  have l (c) := R.locals ⟨s.lists, c, s.isList, s.isDict, opened F fr fun _ => .unbound, d0⟩ fr (on_ F fr _)
  simp only [Life.frame, opened_opened] at l
  exact {
    still := fun σ => (held_calls R (on_ F fr σ)).toStill
    place := fun σ w ⟨c, a, o⟩ => ⟨c, (l c).place σ w a, o⟩
    read := fun σ j w h ⟨c, a, _⟩ => (l c).read σ j w h a
    read_keeps := fun σ j w ⟨c, a, o⟩ => ⟨c, (l c).read_keeps σ j w a, o⟩
    put := fun σ j v w h q t ⟨c, a, o⟩ => ⟨c, (l c).put σ j v w h q t a, o⟩
    int := fun σ j n w h t ⟨c, a, o⟩ => by have := (l c).int σ j n w h t a; exact ⟨c, this, o⟩ }
theorem held_grows {r : U} (on : F fr ≠ none) (is : s.isList r) : Grows m fr r (fun _ => True) fun l => Held A { s with lists := s.lists.at r l } F d0 := by
  have g (c) := R.grows ⟨s.lists, c, s.isList, s.isDict, F, d0⟩ fr r on is
  simp only [Life.list] at g
  exact {
    still := fun l => (held_calls R on).toStill
    closed := fun l w ⟨c, a, _⟩ => (g c).closed l w a
    closed_keeps := fun l w ⟨c, a, o⟩ => ⟨c, (g c).closed_keeps l w a, o⟩
    calm := fun l w ⟨c, a, _⟩ => (g c).calm l w a
    calm_keeps := fun l w ⟨c, a, o⟩ => ⟨c, (g c).calm_keeps l w a, o⟩
    let_go := fun l w ⟨c, a, o⟩ => ⟨c, (g c).let_go l w a, o⟩
    push := fun l v w h t ⟨c, a, o⟩ => by obtain ⟨t, e, a⟩ := (g c).push l v w h t a; exact ⟨t, e, c, a, o⟩ }
theorem held_named {n : Nm} {v : Value} {gl bu : U} (g : fr.globals = gl) (b : fr.builtins = bu) (f : X.Finds gl bu n v) : Named m fr n v (Held A s F d0) := by
  subst g b
  refine ⟨fun w ⟨c, a, _⟩ => ?_, held_keeps fun L => R.glob_keeps L fr n, held_keeps fun L => R.built_keeps L fr n⟩
  rcases f with f | ⟨f, g⟩
  · exact .inl (R.glob _ fr n v w f a)
  · exact .inr ⟨R.glob _ fr n _ w f a, held_is fun _ w a => R.built _ fr n v w g a⟩
theorem held_length {n : Nm} {gl bu : U} (g : fr.globals = gl) (b : fr.builtins = bu) (f : X.Len gl bu n) : Length m fr n (Held A s F d0) := by
  obtain ⟨tag, r, f, general, l, rec, one⟩ := f
  exact ⟨tag, r, general, held_named R g b l, held_is fun _ w a => by rw [R.record _ r f w rec a]; exact one, held_keeps fun L => R.record_keeps L r⟩

/-- The laws of a dict where only the pairs of the others are told. -/
theorem raw_dicts {r : U} (is : s.isDict r) : Laws m.mem r T (fun _ => True) Easy (Raw A s F d0 r) := by
  have l (c) := R.dicts ⟨s.lists, c, s.isList, s.isDict, F, d0⟩ r is
  exact {
    small := R.tables.small, find := R.tables.find, push := R.tables.push, set := R.tables.set, erase := R.tables.erase
    right := fun e w ⟨c, a, _⟩ => (l c).right e w a
    reads := fun e w ⟨c, a, _⟩ => (l c).reads e w a
    reads_keeps := fun e w ⟨c, a, o⟩ => ⟨c, (l c).reads_keeps e w a, o⟩
    write := fun e f w ⟨c, a, o⟩ t => ⟨c, (l c).write e f w a t, o⟩
    odd := fun e v ke p u w ⟨c, a, o⟩ => by obtain ⟨t, h, a⟩ := (l c).odd e v ke p u w a; exact ⟨t, h, c, a, o⟩
    room := fun e h w ⟨c, a, o⟩ => by obtain ⟨t, h, a⟩ := (l c).room e h w a; exact ⟨t, h, c, a, o⟩
    has := fun e j v w ⟨c, a, _⟩ => (l c).has e j v w a
    has_keeps := fun e j v w ⟨c, a, o⟩ => ⟨c, (l c).has_keeps e j v w a, o⟩
    order_keeps := fun e w ⟨c, a, o⟩ => ⟨c, (l c).order_keeps e w a, o⟩
    let_go := fun e v h w ⟨c, a, o⟩ => ⟨c, (l c).let_go e v h w a, o⟩
    easy := R.easy _ rfl
    make := fun e v w ⟨c, a, o⟩ => ⟨c, (l c).make e v w a, o⟩
    wait := fun e v w ⟨c, a, o⟩ => ⟨c, (l c).wait e v w a, o⟩ }
theorem raw_adds {c d : U} {p : Value} {ci : ClassFacts} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict d) :
    Adds m (i c d p) (learn c d) (share d) d ci.free T (fun _ => True) Easy (Raw A s F d0 d) := by
  have l (q) := R.adds ⟨s.lists, q, s.isList, s.isDict, F, d0⟩ c d p ci cls simple is
  exact {
    dict := raw_dicts R is
    kind := ⟨ci.kind, simple.1, simple.2.1, simple.2.2.1, fun e w ⟨q, a, _⟩ => R.kind _ c d p ci w cls a⟩
    kind_keeps := raw_keeps fun L => R.kind_keeps L c d p
    bare := fun e n w h ⟨q, a, _⟩ => (l q).bare e n w h a
    bare_keeps := fun e n => raw_keeps (fun L => R.sought_keeps L c d p n) e
    own := fun e n v w h ⟨q, a, _⟩ => (l q).own e n v w h a
    own_keeps := fun e n => raw_keeps (fun L => R.own_keeps L c d p n) e
    here := R.bare
    find := fun e n v w h ⟨q, a, _⟩ => (l q).find e n v w h a
    find_keeps := fun e n w ⟨q, a, o⟩ => ⟨q, (l q).find_keeps e n w a, o⟩
    next := fun e n w h ⟨q, a, _⟩ => (l q).next e n w h a
    next_keeps := fun e n w ⟨q, a, o⟩ => ⟨q, (l q).next_keeps e n w a, o⟩
    put := fun e n j v w h ⟨q, a, o⟩ ke at_ ea is fi => by
      rcases (l q).put e n j v w h a ke at_ ea is fi with ⟨x, y⟩ | ⟨x, y⟩
      · exact .inl ⟨x, q, y, o⟩
      · exact .inr ⟨x, q, y, o⟩
    more_keeps := fun e w ⟨q, a, o⟩ => ⟨q, (l q).more_keeps e w a, o⟩
    held_keeps := fun e v w ⟨q, a, o⟩ => ⟨q, (l q).held_keeps e v w a, o⟩
    hash := fun n h => h.1
    name := fun _ _ => trivial
    fill := fun e n v w h ⟨q, a, _⟩ => (l q).fill e n v w h a
    none_ := fun e n v w h ⟨q, a, _⟩ => (l q).none_ e n v w h a
    none_keeps := fun e n v h pl w ⟨q, a, o⟩ => ⟨q, (l q).none_keeps e n v h pl w a, o⟩
    learn_keeps := fun e w ⟨q, a, o⟩ => ⟨q, (l q).learn_keeps e w a, o⟩
    share_keeps := fun x w ⟨e, ⟨q, a, o⟩, h⟩ => by obtain ⟨e, a, h⟩ := (l q).share_keeps x w ⟨e, a, h⟩; exact ⟨e, ⟨q, a, o⟩, h⟩ }

theorem held_handles {e : Value} (mild : X.mild e) : Handles m k fr e (Held A s F d0) where
  wait := held_keeps fun L => (R.handles L fr e mild).wait
  take := held_keeps fun L => (R.handles L fr e mild).take
  caught := held_keeps fun L => (R.handles L fr e mild).caught
  enter := held_keeps fun L => (R.handles L fr e mild).enter
  leave v := held_keeps fun L => (R.handles L fr e mild).leave v
  let_go := held_keeps fun L => (R.handles L fr e mild).let_go
theorem held_through {e : Value} (mild : X.mild e) : Through m e (Held A s F d0) where
  take := held_keeps fun L => (R.through L e mild).take
  other := held_is fun _ w a => (R.through _ e mild).other w a
  other_keeps := held_keeps fun L => (R.through L e mild).other_keeps
  wait := held_keeps fun L => (R.through L e mild).wait
theorem held_hands : Hands m (Held A s F d0) where
  clear := held_is fun _ w a => (R.hands _).clear w a
  clear_keeps := held_keeps fun L => (R.hands L).clear_keeps
  room := held_is fun _ w a => (R.hands _).room w a
  room_keeps := held_keeps fun L => (R.hands L).room_keeps
  hook := held_is fun _ w a => (R.hands _).hook w a
  hook_keeps := held_keeps fun L => (R.hands L).hook_keeps
theorem held_shows : Shows m k T (fun _ => True) (Held A s F d0) where
  tables := R.tables
  begin_ h n := held_is fun _ w a => (R.shows _).begin_ h n w a
  begin_keeps h n := held_keeps fun L => (R.shows L).begin_keeps h n
  finish_keeps d h n := held_keeps fun L => (R.shows L).finish_keeps d h n
  more_keeps v := held_keeps fun L => (R.shows L).more_keeps v
  held_keeps v := held_keeps fun L => (R.shows L).held_keeps v
  next_keeps d h t := held_keeps fun L => (R.shows L).next_keeps d h t
  fill d t h v w := fun ⟨_, a, _⟩ => (R.shows _).fill d t h v w a
  find d v t ke p w := fun ⟨c, a, o⟩ => by obtain ⟨u, e, a⟩ := (R.shows _).find d v t ke p w a; exact ⟨u, e, c, a, o⟩
theorem held_classes {c : U} {ci : ClassFacts} {qD : NFn} (cls : X.classes c = some ci) (simple : ci.Simple) (rec : X.records ci.new_ = some qD) (owner : k.isObject qD.owner = true) :
    Classes m k c ci.init ci.new_ qD T (Held A s F d0) := by
  have l (L) := R.classes L c ci qD cls simple rec owner
  have L0 : Life := ⟨s.lists, fun _ => .empty, s.isList, s.isDict, F, d0⟩
  exact ⟨held_is fun _ w a => (l _).hook w a, held_keeps fun L => (l L).hook_keeps, held_is fun _ w a => (l _).cls w a, held_keeps fun L => (l L).cls_keeps, held_is fun _ w a => (l _).new_ w a,
    held_keeps fun L => (l L).new_keeps, held_is fun _ w a => (l _).init_ w a, held_keeps fun L => (l L).init_keeps, held_is fun _ w a => (l _).newD_ w a, held_keeps fun L => (l L).newD_keeps,
    (l L0).owner, (l L0).others⟩
theorem held_reader {c d g : U} {p : Value} {ci : ClassFacts} {n : Nm} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict d) (getter : ci.Getter X m.isProp n g)
    (no : look (s.dicts d) (key n) = none) : Reader m (i c d p) n g (Held A s F d0) := by
  obtain ⟨ac, aa, pr, pd, has, props, get, isP⟩ := getter
  exact {
    prop := {
      look := ⟨ci.kind, ac, aa, pr, pd, simple.1, simple.2.2.2, isP, get, held_is fun _ w a => R.kind _ c d p ci w cls a, held_is fun _ w a => R.sought _ c d p ci n _ w cls has a,
        held_is fun _ w a => R.prop _ pr pd w props a, held_keeps fun L => R.prop_keeps L pr⟩
      kind_keeps := held_keeps fun L => R.kind_keeps L c d p
      found_keeps := held_keeps fun L => R.sought_keeps L c d p n }
    hands := held_hands R
    own := fun w ⟨q, a, o⟩ => R.own _ c d p n w is (by rw [(o d is).2.2]; exact no) a
    own_keeps := held_keeps fun L => R.own_keeps L c d p n }
theorem held_news {G : Vars → Frame → Option Vars} : News k T fun s => Held A s (G s.vars) d0 where
  tick := fun s => held_keeps R.tick
  list_new := fun s a w ⟨c, h, _⟩ => R.list_new _ a w h
  list_ := fun s a w ⟨c, h, o⟩ => ⟨c, R.list_ _ a w h, o⟩
  dict_new := fun s d w ⟨c, h, _⟩ t _ _ => R.dict_new _ d w h t
  dict_ := fun s d w ⟨c, h, o⟩ t co ke => by
    have new : ¬s.isDict (k.cellD d w).1 := fun q => R.dict_new _ d w h t (.inr q)
    refine ⟨under c (k.cellD d w).1 d, R.dict_ _ d w h t, fun u hu => ?_⟩
    by_cases q : u = (k.cellD d w).1
    · rw [q]; simp only [Stock.dict, under_same]; exact ⟨co, ke, rfl⟩
    · simp only [Stock.dict, under_other _ _ q]; exact o u (hu.resolve_right q)

/-- **The frame of a call.** From a world where the caller runs, a function of positional parameters opens a frame that was not there, with its code and its names, whose variables are the arguments and
then nothing; and after the body, wherever it ends (`t`, what the memory holds then), the caller has its frames and its depth again. -/
theorem held_enters {r : U} {fd : FuncData} {args : Array Value} {w : W} (fn : X.funcs r = some fd) (usual : Usual fd.code.info args.size) (hw : Held A s F d0 w) (room : d0 < X.limit) :
    ∃ fr, F fr = none ∧ fr.code = fd.code ∧ fr.globals = fd.globals ∧ fr.builtins = fd.builtins ∧ ∀ (t : Stock) (K' : W → Prop), (∀ u, K' u → ∃ σ, Held A t (opened F fr σ) (d0 + 1) u) →
      Still m fr K' → Enters m r args d0 fr (Held A s (opened F fr (Vars.of args)) (d0 + 1)) K' (fun u => ∃ n, Held A t F n u) w := by
  obtain ⟨c, a, o⟩ := hw
  have a1 := R.usual_keeps _ r args w a
  obtain ⟨no, code, gl, bu, a2⟩ := R.open_ _ r fd args _ fn usual a1
  have lv (L : Life) (e : L.frames = F) := R.leaves L _ (by rw [e]; exact no)
  refine ⟨_, no, code, gl, bu, fun t K' ends still => ?_⟩
  exact {
    opened := ⟨R.usual _ r fd args w fn usual a, rfl, R.deep _ _ a2, by rw [R.limit _ _ (R.deep_keeps _ _ a2)]; exact room,
      c, R.enter _ _ _ (R.deepen _ (d0 + 1) _ (R.limit_keeps _ _ (R.deep_keeps _ _ a2))), o⟩
    still := (held_calls R (on_ F _ _)).toStill
    still' := still
    ended := fun u ku => by obtain ⟨σ, c, a, _⟩ := ends u ku; exact (R.calls _ _ (on_ F _ σ)).plain _ (R.deepen _ d0 _ a)
    alone := fun u ku => by obtain ⟨σ, c, a, _⟩ := ends u ku; exact R.alone _ _ (R.thrown _ _ _ (R.depth _ d0 _ a))
    calm := R.calm _ d0
    look := fun u ⟨n, h⟩ => ⟨n, held_keeps R.quiet_keeps u h⟩
    traced := fun u ⟨n, h⟩ => ⟨n, held_keeps R.untraced_keeps u h⟩
    back := fun u ⟨_, c, a, o⟩ => ⟨d0, c, R.deepen _ d0 _ a, o⟩
    back' := fun u ⟨_, c, a, o⟩ => ⟨d0, c, R.depth _ d0 _ a, o⟩
    kept := {
      look := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).look u a, o⟩
      pos := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).pos u a, o⟩
      leave := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).leave u a, o⟩
      drop := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).drop u a, o⟩
      back := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).back u a, o⟩
      go := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).go u a, o⟩
      other := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).other u a, o⟩
      wait := fun e u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).wait e u a, o⟩ } }
/-- What the callee leaves is of the caller: its frame is told no more. -/
theorem held_back {σ : Vars} {n : Nat} {w : W} (no : F fr = none) (h : Held A s (opened F fr σ) n w) : ∃ n, Held A s F n w := by
  obtain ⟨c, a, o⟩ := h
  have := R.forget _ fr w a
  simp only [closed_opened σ no] at this
  exact ⟨n, c, this, o⟩
theorem held_again {w : W} (deep : Deep m d0 w) (h : ∃ n, Held A s F n w) : Held A s F d0 w := by
  obtain ⟨n, c, a, o⟩ := h
  have e : n = d0 := (R.deep _ w a).symm.trans deep
  subst e; exact ⟨c, a, o⟩

/-- `r` is a function of the module whose dicts are `gl` and `bu`, with this number of parameters and of variables, and a code that has this form. -/
def _root_.LeanPython.VM.Kernel.Facts.Func (X : Facts) (gl bu r : U) (params slots : Nat) (code : Block → Prop) : Prop :=
  ∃ fd, X.funcs r = some fd ∧ fd.globals = gl ∧ fd.builtins = bu ∧ Usual fd.code.info params ∧ fd.code.info.slotNames.size = slots ∧ code fd.code.body
/-- `raise ex` in a function of the module: `ex` has a value, which makes the exception `x`, and neither changes what is told. -/
def Raising (m : Machine W Frame U) (A : Life → W → Prop) (gl bu : U) (ex : LeanPython.VM.E) (x : Value) : Prop := ∀ (s : Stock) F d fr, F fr ≠ none → fr.globals = gl → fr.builtins = bu →
  ∃ v, (∀ w, Held A s F d w → ∃ t, m.eval fr ex w = some (v, t) ∧ Held A s F d t) ∧ ∀ w, Held A s F d w → ∃ t, m.toExc v w = some (x, t) ∧ Held A s F d t

/-- **`Gate.__init__` opens its frame** as `init_call` asks. -/
theorem held_inits {c d : U} {p x y : Value} {ci : ClassFacts} {gl bu : U} {code : Block → Prop} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict d)
    (fn : X.Func gl bu ci.init 3 3 code) (room : d0 < X.limit) (l : Pairs) (w : W) (hw : Held A (s.now s.lists d []) F d0 w) : ∃ b, code b ∧ ∃ fr S Q,
      Inits m (i c d p) (learn c d) (share d) d ci.init d0 (fun l => Held A (s.now s.lists d l) F d0) (.obj (.cls c) d p) x y ci.free T (fun _ => True) Easy b l fr S Q w := by
  obtain ⟨fd, fn, -, -, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, -, -, enters⟩ := held_enters R (args := #[.obj (.cls c) d p, x, y]) fn usual hw room
  refine ⟨_, body, ?_⟩
  let F' := opened F fr (Vars.of #[.obj (.cls c) d p, x, y])
  have on : F' fr ≠ none := on_ F fr _
  have K (l) : Kept (Raw A s F' (d0 + 1) d) l = Held A (s.now s.lists d l) F' (d0 + 1) := kept_raw is l
  have e := enters (s.now s.lists d l) (Held A (s.now s.lists d l) F' (d0 + 1)) (fun u h => ⟨_, h⟩) (held_calls R on).toStill
  have three (j) (h : j < 3) : j < m.size fr := by rw [R.size, fc, slots]; exact h
  have var (l j w) (h : j < 3) (q : Kept (Raw A s F' (d0 + 1) d) l w) : (m.get fr j w).1 = Vars.of #[.obj (.cls c) d p, x, y] j := by
    rw [K] at q; exact (held_locals R (s := s.now s.lists d l) (F := F) (d0 := d0 + 1) (fr := fr)).read _ j w (three j h) q
  refine ⟨fr, Raw A s F' (d0 + 1) d, fun u => ∃ n, Held A (s.now s.lists d l) F n u, ?_⟩
  exact {
    toEnters := by rw [K, K]; exact e
    code := by rw [R.body, fc]
    making := {
      adds := raw_adds R cls simple is
      still := fun l => by rw [K]; exact (held_calls R on).toStill
      self_ := fun l w q => var l 0 w (by omega) q
      one := fun l w q => var l 1 w (by omega) q
      two := fun l w q => var l 2 w (by omega) q
      var_keeps := fun l j h => by rw [K]; exact (held_locals R (F := F) (fr := fr)).read_keeps _ j }
    held := fun t q => by rw [K] at q; exact held_back R no q
    again := fun t deep q => held_again R deep q }

/-- **The getter opens its frame** as `value_call` asks, from any memory `h`. -/
theorem held_gated {c d g e gl bu : U} {p x : Value} {ci : ClassFacts} {code : Block → Prop} {len : Nm} {ex : LeanPython.VM.E} {bad : Bool} (cls : X.classes c = some ci) (simple : ci.Simple)
    (is : s.isDict d) (known : s.isList e) (fn : X.Func gl bu g 1 1 code) (len_ : X.Len gl bu len) (room : d0 < X.limit) (mild : bad = true → X.mild x)
    (raises : bad = true → Raising m A gl bu ex x) (h : Heap) (l l1 l2 : Pairs) (k' : Array Value) (w : W) (hw : Held A (s.now h d l) F d0 w) : ∃ b, code b ∧ ∃ fr S Q,
      Gated m (i c d p) d g d0 (.obj (.cls c) d p) e ci.free T (fun _ => True) Easy (fun _ => True) (fun l k => Held A (s.now (h.at e k) d l) F d0) b len ex x bad l l1 l2 (h e) k' fr S Q w := by
  obtain ⟨fd, fn, glo, bui, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := held_enters R (args := #[.obj (.cls c) d p]) fn usual hw room
  refine ⟨_, body, ?_⟩
  let F' := opened F fr (Vars.of #[.obj (.cls c) d p])
  have on : F' fr ≠ none := on_ F fr _
  let S (u : Dict) (k : Array Value) := Raw A { s with lists := h.at e k } F' (d0 + 1) d u
  have K (l k) : Kept (S · k) l = Held A (s.now (h.at e k) d l) F' (d0 + 1) := kept_raw (s := { s with lists := h.at e k }) is l
  have z := enters (s.now (h.at e k') d l2) (Held A (s.now (h.at e k') d l2) F' (d0 + 1)) (fun u h => ⟨_, h⟩) (held_calls R on).toStill
  have K0 : Kept (S · (h e)) l = Held A (s.now h d l) F' (d0 + 1) := by rw [K, Heap.at_self]
  have one : 0 < m.size fr := by rw [R.size, fc, slots]; decide
  refine ⟨fr, S, fun u => ∃ n, Held A (s.now (h.at e k') d l2) F n u, ?_⟩
  exact {
    toEnters := by rw [K0, K]; exact z
    code := by rw [R.body, fc]
    inside := {
      fields := fun k => (raw_adds R (s := { s with lists := h.at e k }) cls simple is).toAttrs
      grows := fun l => by
        have := held_grows R (s := s.now h d l) (F := F') (d0 := d0 + 1) on (r := e) known
        simp only [K]; exact this
      calls := fun l k => by rw [K]; exact held_calls R on
      place := fun l k => by rw [K]; exact (held_locals R (F := F) (fr := fr)).place _
      var := fun l k w q => by rw [K] at q; exact (held_locals R (F := F) (fr := fr)).read _ 0 w one q
      var_keeps := fun l k => by rw [K]; exact (held_locals R (F := F) (fr := fr)).read_keeps _ 0
      holds := fun l k w q => by rw [K] at q; obtain ⟨c, a, _⟩ := q; exact (R.holds _ e w known a).trans (Heap.at_same ..)
      holds_keeps := fun l k => by rw [K]; exact held_keeps fun L => R.holds_keeps L e }
    length := by rw [K]; exact held_length R (fg.trans glo) (fb.trans bui) len_
    throws := fun b => by
      rw [K]
      exact {
        toUnwinds := (held_handles R (mild b)).toUnwinds
        val := raises b _ F' (d0 + 1) fr on (fg.trans glo) (fb.trans bui)
        linked := fun c => held_keeps fun L => R.linked L x c (mild b)
        handled := held_keeps R.handled }
    held := fun t q => by rw [K] at q; exact held_back R no q
    again := fun t deep q => held_again R deep q }

/-- **`weighted` opens its frame** as `weighted_call` asks. -/
theorem held_summed {g xs gl bu : U} {code : Block → Prop} {len : Nm} {ns : Array Int} (known : s.isList xs) (is : s.lists xs = ns.map Value.int) (fn : X.Func gl bu g 1 3 code)
    (len_ : X.Len gl bu len) (room : d0 < X.limit) (w : W) (hw : Held A s F d0 w) : ∃ b, code b ∧ ∃ fr Fit K Q, Summed m g xs d0 ns (Held A s F d0) b len fr Fit K Q w := by
  obtain ⟨fd, fn, glo, bui, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := held_enters R (args := #[.list xs]) fn usual hw room
  refine ⟨_, body, ?_⟩
  have on (σ) : opened F fr σ fr ≠ none := on_ F fr σ
  have three_ : Vars.of #[.list xs] = three (.list xs) .unbound .unbound := by funext j; rcases j with _ | _ | _ | j <;> rfl
  have z := enters s (Held A s (opened F fr (three (.list xs) (.int ns.size) (.int (weight ns ns.size)))) (d0 + 1)) (fun u h => ⟨_, h⟩) (held_calls R (on _)).toStill
  rw [three_] at z
  refine ⟨fr, fun _ => True, fun σ => Held A s (opened F fr σ) (d0 + 1), fun u => ∃ n, Held A s F n u, ?_⟩
  exact {
    toEnters := z
    code := by rw [R.body, fc]
    size := by rw [R.size, fc, slots]
    locals := held_locals R
    calls := fun σ => held_calls R (on σ)
    length := fun σ => held_length R (fg.trans glo) (fb.trans bui) len_
    holds := fun σ => held_is fun _ w a => (R.holds _ xs w known a).trans is
    holds_keeps := fun σ => held_keeps fun L => R.holds_keeps L xs
    turns := fun _ _ => trivial
    sums := fun _ _ => trivial
    held := fun t q => held_back R no q
    again := fun t deep q => held_again R deep q }

/-- **`mixed` opens its frame** as `mixed_call` asks, and in it `weighted` and the getter open theirs. -/
theorem held_opened {f c d dd g wf xs a e gl bu : U} {p x : Value} {ci : ClassFacts} {code codeS codeG : Block → Prop} {n len wn : Nm} {ex : LeanPython.VM.E} {bad : Bool} {items l : Pairs}
    {h : Heap} {ns : Array Int} (cls : X.classes c = some ci) (simple : ci.Simple) (getter : ci.Getter X m.isProp n g) (is : s.isDict d) (is' : s.isDict dd) (ne : d ≠ dd) (kx : s.isList xs)
    (ke : s.isList e) (hx : h xs = ns.map Value.int) (at_ : s.dicts dd = items) (no_ : look l (key n) = none)
    (fn : X.Func gl bu f 3 5 code) (fnS : X.Func gl bu wf 1 3 codeS) (fnG : X.Func gl bu g 1 1 codeG) (len_ : X.Len gl bu len) (target : X.Finds gl bu wn (.func wf)) (room : d0 + 1 < X.limit)
    (mild : bad = true → X.mild x) (raises : bad = true → Raising m A gl bu ex x) (l1 l2 : Pairs) (w : W) (hw : Held A (s.now h d l) F d0 w) : ∃ b bS bG, (code b ∧ codeS bS ∧ codeG bG) ∧ ∃ fr D Q,
      Opened m (i c d p) d dd f d0 (fun l h => Held A (s.now h d l) F d0) fr dd g wf xs a e (.obj (.cls c) d p) n items l l1 l2 h ns s.isList ci.free T T (fun _ => True) Easy (fun _ => True) Easy
        (fun _ => True) (fun _ => True) (fun _ => True) len wn b bS bG ex x bad D Q w := by
  obtain ⟨fd, fn, glo, bui, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := held_enters R (args := #[.list xs, .dict dd, .obj (.cls c) d p]) fn usual hw (by omega)
  obtain ⟨fS, fnS, gS, bS, uS, sS, bodyS⟩ := fnS
  obtain ⟨fG, fnG, gG, bG, uG, sG, bodyG⟩ := fnG
  refine ⟨_, fS.code.body, fG.code.body, ⟨body, bodyS, bodyG⟩, ?_⟩
  have on (σ) : opened F fr σ fr ≠ none := on_ F fr σ
  let obj := Value.obj (.cls c) d p
  let D (σ : Vars) (l : Pairs) (h : Heap) (u : Dict) := Raw A (s.now h d l) (opened F fr σ) (d0 + 1) dd u
  have K (σ l h) : Kept (D σ l h) items = Held A (s.now h d l) (opened F fr σ) (d0 + 1) := by
    refine (kept_raw (s := s.now h d l) is' items).trans ?_
    have : under (under s.dicts d l) dd items = under s.dicts d l := by
      funext u; by_cases q : u = dd
      · subst q; rw [under_same, under_other _ _ (Ne.symm ne), at_]
      · rw [under_other _ _ q]
    simp only [Stock.now, this]
  have five_ : Vars.of #[.list xs, .dict dd, obj] = five (.list xs) (.dict dd) obj .unbound .unbound := by funext j; rcases j with _ | _ | _ | _ | _ | j <;> rfl
  let last := (h.grow a (.int (weight ns ns.size))).grow e (.int 7)
  have z := enters (s.now last d l2) (fun t => ∃ σ, Held A (s.now last d l2) (opened F fr σ) (d0 + 1) t) (fun u h => h)
    ⟨fun w ⟨σ, q⟩ => (held_calls R (on σ)).quiet w q, fun w ⟨σ, q⟩ => (held_calls R (on σ)).untraced w q, fun w ⟨σ, q⟩ => (held_calls R (on σ)).plain w q,
      fun w ⟨σ, q⟩ => ⟨σ, (held_calls R (on σ)).quiet_keeps w q⟩, fun w ⟨σ, q⟩ => ⟨σ, (held_calls R (on σ)).untraced_keeps w q⟩, fun w ⟨σ, q⟩ => ⟨σ, (held_calls R (on σ)).plain_keeps w q⟩,
      fun p w ⟨σ, q⟩ => ⟨σ, (held_calls R (on σ)).pos_keeps p w q⟩⟩
  rw [five_] at z
  refine ⟨fr, D, fun u => ∃ n, Held A (s.now last d l2) F n u, ?_⟩
  exact {
    toEnters := by simp only [K]; exact z
    code := by rw [R.body, fc]
    mixes := {
      size := by rw [R.size, fc, slots]
      locals := fun l h => by simp only [K]; exact held_locals R
      calls := fun σ l h => by rw [K]; exact held_calls R (on σ)
      dict := fun σ l h => raw_dicts R (s := s.now h d l) is'
      grows := fun σ l h r q => by simp only [K]; exact held_grows R (s := s.now h d l) (on σ) q
      holds := fun σ l h r w q z => by rw [K] at z; obtain ⟨_, a, _⟩ := z; exact R.holds _ r w q a
      holds_keeps := fun σ l h r => by rw [K]; exact held_keeps fun L => R.holds_keeps L r
      length := fun σ l h => by rw [K]; exact held_length R (fg.trans glo) (fb.trans bui) len_
      target := fun σ l h => by rw [K]; exact held_named R (fg.trans glo) (fb.trans bui) target
      same := fun σ l h r w q z => by rw [K] at z; obtain ⟨_, a, _⟩ := z; exact R.same _ r w q a
      same_keeps := fun σ l h r t => by rw [K]; exact held_keeps fun L => R.same_keeps L r t }
    summed := fun w q => by
      rw [K] at q ⊢
      obtain ⟨b, eq, rest⟩ := held_summed R (s := s.now h d l) (code := (· = fS.code.body)) kx hx ⟨fS, fnS, gS, bS, uS, sS, rfl⟩ len_ room w q
      subst eq; exact rest
    reader := by rw [K]; exact held_reader R cls simple is getter (by simp only [Stock.now, under_same]; exact no_)
    gated := fun w q => by
      rw [K] at q
      obtain ⟨b, eq, rest⟩ := held_gated R (code := (· = fG.code.body)) (p := p) cls simple is ke ⟨fG, fnG, gG, bG, uG, sG, rfl⟩ len_ room mild raises _ l l1 l2
        (((h.grow a (.int (weight ns ns.size))) e).push (.int 7)) w q
      subst eq
      simp only [K]; exact rest
    passes := fun b σ => by rw [K]; exact ⟨held_through R (mild b), (held_handles R (mild b)).toUnwinds⟩
    held := fun t σ q => by rw [K] at q; exact held_back R no q
    again := fun t deep q => held_again R deep q }
end
end Any
end LeanPython.VM.Kernel
