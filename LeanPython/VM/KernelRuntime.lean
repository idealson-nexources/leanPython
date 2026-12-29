/- One bundle of laws for all that a program of plain functions rests on: what C does with frames, variables, lists, dicts, new cells, classes and exceptions (`Any.Runtime`), said once, of worlds of
which `Life` tells the content. From it and from what the module holds at the start (`Facts`), the hypotheses on frames of the other files are theorems: `Enters`, `Gated`, `Summed`, `Mixes`,
`Opened`, `Inits`, `Runner`. After `KernelNewModel.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelRows
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

/-- What is told of a world: what the lists hold, what the cells of the dicts hold, which cells are lists and dicts that live, the variables of the frames that run, the depth, the
arguments of the exceptions that live (`none`: nothing is said), and how many objects can be made, at least, before the interpreter looks up from the program (`Stock.left`). -/
structure Life where
  lists : Heap
  cells : U → Dict
  isList : U → Prop
  isDict : U → Prop
  excs : U → Option (Array Value)
  frames : Frame → Option Vars
  depth : Nat
  left : Nat

/-- A frame more, or other variables for one that was there; a frame less. -/
noncomputable def opened (F : Frame → Option Vars) (fr : Frame) (σ : Vars) : Frame → Option Vars := by classical exact fun f => if f = fr then some σ else F f
noncomputable def closed (F : Frame → Option Vars) (fr : Frame) : Frame → Option Vars := by classical exact fun f => if f = fr then none else F f
theorem opened_same (F : Frame → Option Vars) (fr : Frame) (σ : Vars) : opened F fr σ fr = some σ := by simp [opened]
theorem opened_other (F : Frame → Option Vars) {fr g : Frame} (σ : Vars) (ne : g ≠ fr) : opened F fr σ g = F g := by simp [opened, ne]
theorem opened_opened (F : Frame → Option Vars) (fr : Frame) (σ τ : Vars) : opened (opened F fr σ) fr τ = opened F fr τ := by funext g; by_cases h : g = fr <;> simp [opened, h]
theorem closed_opened {F : Frame → Option Vars} {fr : Frame} (σ : Vars) (no : F fr = none) : closed (opened F fr σ) fr = F := by
  funext g; by_cases h : g = fr <;> simp [closed, opened, h, no]

namespace Life
def isLive (L : Life) (u : U) : Prop := L.isList u ∨ L.isDict u ∨ L.excs u ≠ none
noncomputable def cell (L : Life) (r : U) (d : Dict) : Life := { L with cells := under L.cells r d }
noncomputable def list (L : Life) (r : U) (a : Array Value) : Life := { L with lists := L.lists.at r a }
noncomputable def frame (L : Life) (fr : Frame) (σ : Vars) : Life := { L with frames := opened L.frames fr σ }
/-- `n` objects more were made. -/
def less (L : Life) (n : Nat) : Life := { L with left := L.left - n }
/-- One exception more, whose arguments are `a`. -/
noncomputable def exc (L : Life) (x : U) (a : Array Value) : Life := { L with excs := under L.excs x (some a) }
/-- `e` is an instance of the class `ve`, and its cells are none of the lists and dicts that live: no write in `e` is a write in one of them. -/
def Apart (L : Life) (ve : U) (e : Value) : Prop := ∃ a x, e = .obj (.cls ve) a (.exc x) ∧ ¬(L.isList a ∨ L.isDict a) ∧ ¬(L.isList x ∨ L.isDict x)
theorem live_exc (L : Life) (x u : U) (a : Array Value) : (L.exc x a).isLive u ↔ L.isLive u ∨ u = x := by
  simp only [isLive, exc]; by_cases h : u = x <;> simp [under, h]
/-- And nothing speaks of it. -/
def New (L : Life) (ve : U) (e : Value) : Prop := ∃ a x, e = .obj (.cls ve) a (.exc x) ∧ ¬L.isLive a ∧ ¬L.isLive x
theorem New.apart {L : Life} {ve : U} {e : Value} (h : L.New ve e) : L.Apart ve e :=
  let ⟨a, x, is, na, nx⟩ := h; ⟨a, x, is, fun q => na (q.imp_right .inl), fun q => nx (q.imp_right .inl)⟩
end Life

/-- What the program has made before and leaves as it is: functions, names of the module and built-in names, records of functions in C, classes, properties. `none`: nothing is said. -/
structure ClassFacts where
  /-- `clsKind`. -/
  kind : UInt8
  /-- What a name of the class or of its bases has; `.unbound`: nothing. -/
  has : Nm → Option Value
  new_ : U
  init : U
  /-- An exception that only keeps its arguments: `__new__` and `__init__` are those of `BaseException`, functions in C. Else `init` is a function in Python. -/
  keeps : Bool := false
structure Facts where
  funcs : U → Option FuncData
  names : U → Nm → Option Value
  records : U → Option NFn
  classes : U → Option ClassFacts
  props : U → Option PropData
  /-- The recursion limit. -/
  limit : Nat
  /-- The classes of the exceptions of this run: exceptions, no `AttributeError`, and the end of an instance runs no code of the program. -/
  mild : U → Prop

/-- A function of positional parameters only, none captured, no generator, called with as many arguments: what `usualPrim` tests. -/
def Usual (i : CodeInfo) (n : Nat) : Prop := i.simple = true ∧ i.kind = .plain ∧ i.useNs = false ∧ i.coded = false ∧ i.tracer = false ∧ i.npos = n
/-- `n` is found by a function whose globals and built-in names are these dicts. -/
def Facts.Finds (X : Facts) (globals builtins : U) (n : Nm) (v : Value) : Prop := X.names globals n = some v ∨ (X.names globals n = some .unbound ∧ X.names builtins n = some v)
/-- `len`, a built-in name with its own record. -/
def Facts.Len (X : Facts) (globals builtins : U) (n : Nm) : Prop := ∃ tag r f general, X.Finds globals builtins n (.bi tag 0 r) ∧ X.records r = some f ∧ f.one = some (lenOne general)
/-- The names that an instance of the class may have as attributes: nothing of the class stands there. -/
def ClassFacts.free (ci : ClassFacts) (n : Nm) : Prop := n.h = hashOf (key n) ∧ ci.has n = some .unbound
/-- An ordinary class: a `__dict__` for its instances, and none of `__getattribute__`, `__getattr__`, `__setattr__`. -/
def ClassFacts.Simple (ci : ClassFacts) : Prop := (ci.kind &&& 1 == 1) = false ∧ (ci.kind &&& 2 == 0) = false ∧ (ci.kind &&& 4 != 0) = false ∧ (ci.kind &&& 8 == 0) = true ∧ ci.keeps = false
/-- `ve` is a class of exceptions that only keep their arguments, as `ValueError`, and none of the classes that a call makes in another way. -/
def Facts.Keeps (X : Facts) (ve : U) : Prop := ∃ ci qD gD, X.classes ve = some ci ∧ ci.keeps = true ∧ X.records ci.new_ = some qD ∧ X.records ci.init = some gD ∧ qD.keeps = true ∧
  isCls qD.owner objectT = false ∧ ∀ t ∈ Shortcuts, isCls (.cls ve) t = false
/-- The class has at `n` a property whose getter is `g`. -/
def ClassFacts.Getter (ci : ClassFacts) (X : Facts) (isProp : Value → Bool) (n : Nm) (g : U) : Prop :=
  ∃ ac aa pr pd, ci.has n = some (.obj ac aa (.prop pr)) ∧ X.props pr = some pd ∧ pd.get = .func g ∧ isProp ac = true

namespace Any
/-- **The laws of the runtime**, the part that is not derived from others (`Any.Ground` has what the rest is derived from). `A L`: the worlds of which `L` tells. A law of a primitive says what it gives there and what `L` becomes. `T`: the dicts whose table is right, `Easy`: values whose
end runs no code. `learn` and `share` are what a class and a dict do of the keys of an instance. No frame of the program, no name of it and no value stand here: `Facts` and the code do. -/
structure Core {W : Type} (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (X : Facts) (T : Dict → Prop) (Easy : Value → Prop)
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
  alone : ∀ (L : Life) w, A L w → (m.traceErr w).1 = none
  -- the depth
  deep : ∀ (L : Life) w, A L w → (m.deep w).1 = L.depth
  deep_keeps : ∀ (L : Life), Stays (A L) m.deep.next
  limit : ∀ (L : Life) w, A L w → (m.limit w).1 = X.limit
  limit_keeps : ∀ (L : Life), Stays (A L) m.limit.next
  deepen : ∀ (L : Life) d w, A L w → A { L with depth := d } (m.deepen d w)
  depth : ∀ (L : Life) d w, A L w → A { L with depth := d } (m.depth d w)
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
  tick : ∀ (L : Life), ∀ w, 0 < L.left → A L w → A (L.less 1) (k.tick w)
  /-- Fewer can be told than there are. -/
  less : ∀ (L : Life) n w, A L w → A (L.less n) w
  list_new : ∀ (L : Life) a w, A L w → ¬L.isLive (k.cell a w).1
  list_ : ∀ (L : Life) a w, A L w → A { L.list (k.cell a w).1 a with isList := fun u => L.isList u ∨ u = (k.cell a w).1 } (k.cell a w).2
  dict_new : ∀ (L : Life) d w, A L w → T d → ¬L.isLive (k.cellD d w).1
  dict_ : ∀ (L : Life) d w, A L w → T d → A { L.cell (k.cellD d w).1 d with isDict := fun u => L.isDict u ∨ u = (k.cellD d w).1 } (k.cellD d w).2
  exc_new : ∀ (L : Life) a w, A L w → ¬L.isLive (k.cellE a w).1
  exc_ : ∀ (L : Life) a w, A L w → A (L.exc (k.cellE a w).1 a) (k.cellE a w).2
  aside : ∀ (L : Life) d, Stays (A L) (k.cellD d).next
  -- dicts, attributes
  tables : Tables m T fun _ => True
  bare : ∀ d, T d → d.fwd = none
  easy : ∀ v, light v = true → Easy v
  -- classes, properties
  classes : ∀ (L : Life) c ci qD, X.classes c = some ci → ci.Simple → X.records ci.new_ = some qD → k.isObject qD.owner = true → Classes m k c ci.init ci.new_ qD T (A L)
  keeping : ∀ (L : Life) c ci qD gD, X.classes c = some ci → ci.keeps = true → X.records ci.new_ = some qD → X.records ci.init = some gD → qD.keeps = true → k.isObject qD.owner = false →
    (∀ t ∈ Shortcuts, isCls (.cls c) t = false) → Keeping m k c ci.init ci.new_ gD qD T (A L)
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
  through : ∀ (L : Life) ve e, X.mild ve → L.Apart ve e → Through m e (A L)
  unsaid : ∀ (L : Life) x a w, ¬L.isLive x → A (L.exc x a) w → A L w
  handled : ∀ (L : Life), Stays (A L) m.handled.next
/-- All the laws. Those that stand here are theorems for the interpreter: `runtime_of`. -/
structure Runtime {W : Type} (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (X : Facts) (T : Dict → Prop) (Easy : Value → Prop)
    (A : Life → W → Prop) : Prop extends Core m k i learn share X T Easy A where
  dicts : ∀ (L : Life) r, L.isDict r → Laws m.mem r T (fun _ => True) Easy fun e => A (L.cell r e)
  adds : ∀ (L : Life) c d p ci, X.classes c = some ci → ci.Simple → L.isDict d → Adds m (i c d p) (learn c d) (share d) d ci.free T (fun _ => True) Easy fun e => A (L.cell d e)
  leaves : ∀ (L : Life) fr, L.frames fr = none → Leaves m fr (A L)
  thrown : ∀ (L : Life) fr, Stays (A L) fun w => m.goOn (m.back fr (m.callPos fr w))
  shows : ∀ (L : Life), Shows m k T (fun _ => True) (A L)
  unwinds : ∀ (L : Life) fr ve e, 0 < L.left → X.mild ve → L.Apart ve e → Unwinds m fr e (A L) (A (L.less 1))
  linked : ∀ (L : Life) ve e c, X.mild ve → L.Apart ve e → Stays (A L) (m.context e c)
  is_exc : ∀ (L : Life) ve e w, X.mild ve → L.Apart ve e → A L w → ∃ t, m.toExc e w = some (e, t) ∧ A L t
  handles : ∀ (L : Life) fr ve e, 0 < L.left → X.mild ve → L.New ve e → Handles m k fr e (A L) (A (L.less 1))

-- ------------------------------------------------------------
-- What the program tells of its dicts: their pairs
-- ------------------------------------------------------------

/-- The columns of `e` are in order, its keys are texts and integers, and its pairs are `l`. -/
def Has (e : Dict) (l : Pairs) : Prop := Cols e ∧ Keyed (pairs e) ∧ pairs e = l
/-- The worlds where the lists and the dicts hold what `s` says, the frames of `F` run, and the depth is `d`. -/
def Told {W : Type} (A : Life → W → Prop) (s : Stock) (F : Frame → Option Vars) (d : Nat) (w : W) : Prop :=
  ∃ c : U → Dict, A ⟨s.lists, c, s.isList, s.isDict, s.excs, F, d, s.left⟩ w ∧ ∀ u, s.isDict u → Has (c u) (s.dicts u)
/-- The same, but the cell `r` holds the dict `e`. -/
def Raw {W : Type} (A : Life → W → Prop) (s : Stock) (F : Frame → Option Vars) (d : Nat) (r : U) (e : Dict) (w : W) : Prop :=
  ∃ c : U → Dict, A (Life.cell ⟨s.lists, c, s.isList, s.isDict, s.excs, F, d, s.left⟩ r e) w ∧ ∀ u, s.isDict u → u ≠ r → Has (c u) (s.dicts u)

section
variable {W : Type} {A : Life → W → Prop} {s : Stock} {F : Frame → Option Vars} {d : Nat} {r : U}
theorem under_self {α : Type} (f : U → α) (r : U) : under f r (f r) = f := by funext u; by_cases h : u = r <;> simp [under, h]
theorem under_under {α : Type} (f : U → α) (r : U) (x y : α) : under (under f r x) r y = under f r y := by funext u; by_cases h : u = r <;> simp [under, h]
theorem kept_raw (is : s.isDict r) (l : Pairs) : Kept (Raw A s F d r) l = Told A { s with dicts := under s.dicts r l } F d := by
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

theorem held_keeps {f : W → W} (h : ∀ L, Stays (A L) f) : Stays (Told A s F d) f := fun w ⟨c, a, o⟩ => ⟨c, h _ w a, o⟩
theorem raw_keeps {f : W → W} (h : ∀ L, Stays (A L) f) (e : Dict) : Stays (Raw A s F d r e) f := fun w ⟨c, a, o⟩ => ⟨c, h _ w a, o⟩
theorem held_is {p : W → Prop} (h : ∀ c, ∀ w, A ⟨s.lists, c, s.isList, s.isDict, s.excs, F, d, s.left⟩ w → p w) : ∀ w, Told A s F d w → p w := fun w ⟨c, a, _⟩ => h c w a
theorem on_ (F : Frame → Option Vars) (fr : Frame) (σ : Vars) : opened F fr σ fr ≠ none := by rw [opened_same]; nofun
end

section
variable {W : Type} {m : Machine W Frame U} {k : Shop W} {i : U → U → Value → Instance W} {learn : U → U → Step W Bool} {share : U → W → W} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop}
  {A : Life → W → Prop} (R : Runtime m k i learn share X T Easy A) {s : Stock} {F : Frame → Option Vars} {d0 : Nat} {fr : Frame}
include R

theorem held_calls (on : F fr ≠ none) : Calls m fr (Told A s F d0) where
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

theorem held_locals : Locals m fr (fun _ => True) fun σ => Told A s (opened F fr σ) d0 := by
  have l (c) := R.locals ⟨s.lists, c, s.isList, s.isDict, s.excs, opened F fr fun _ => .unbound, d0, s.left⟩ fr (on_ F fr _)
  simp only [Life.frame, opened_opened] at l
  exact {
    still := fun σ => (held_calls R (on_ F fr σ)).toStill
    place := fun σ w ⟨c, a, o⟩ => ⟨c, (l c).place σ w a, o⟩
    read := fun σ j w h ⟨c, a, _⟩ => (l c).read σ j w h a
    read_keeps := fun σ j w ⟨c, a, o⟩ => ⟨c, (l c).read_keeps σ j w a, o⟩
    put := fun σ j v w h q t ⟨c, a, o⟩ => ⟨c, (l c).put σ j v w h q t a, o⟩
    int := fun σ j n w h t ⟨c, a, o⟩ => by have := (l c).int σ j n w h t a; exact ⟨c, this, o⟩ }
theorem held_grows {r : U} (on : F fr ≠ none) (is : s.isList r) : Grows m fr r (fun _ => True) fun l => Told A { s with lists := s.lists.at r l } F d0 := by
  have g (c) := R.grows ⟨s.lists, c, s.isList, s.isDict, s.excs, F, d0, s.left⟩ fr r on is
  simp only [Life.list] at g
  exact {
    still := fun l => (held_calls R on).toStill
    closed := fun l w ⟨c, a, _⟩ => (g c).closed l w a
    closed_keeps := fun l w ⟨c, a, o⟩ => ⟨c, (g c).closed_keeps l w a, o⟩
    calm := fun l w ⟨c, a, _⟩ => (g c).calm l w a
    calm_keeps := fun l w ⟨c, a, o⟩ => ⟨c, (g c).calm_keeps l w a, o⟩
    let_go := fun l w ⟨c, a, o⟩ => ⟨c, (g c).let_go l w a, o⟩
    push := fun l v w h t ⟨c, a, o⟩ => by obtain ⟨t, e, a⟩ := (g c).push l v w h t a; exact ⟨t, e, c, a, o⟩ }
theorem held_named {n : Nm} {v : Value} {gl bu : U} (g : fr.globals = gl) (b : fr.builtins = bu) (f : X.Finds gl bu n v) : Named m fr n v (Told A s F d0) := by
  subst g b
  refine ⟨fun w ⟨c, a, _⟩ => ?_, held_keeps fun L => R.glob_keeps L fr n, held_keeps fun L => R.built_keeps L fr n⟩
  rcases f with f | ⟨f, g⟩
  · exact .inl (R.glob _ fr n v w f a)
  · exact .inr ⟨R.glob _ fr n _ w f a, held_is fun _ w a => R.built _ fr n v w g a⟩
theorem held_length {n : Nm} {gl bu : U} (g : fr.globals = gl) (b : fr.builtins = bu) (f : X.Len gl bu n) : Length m fr n (Told A s F d0) := by
  obtain ⟨tag, r, f, general, l, rec, one⟩ := f
  exact ⟨tag, r, general, held_named R g b l, held_is fun _ w a => by rw [R.record _ r f w rec a]; exact one, held_keeps fun L => R.record_keeps L r⟩

/-- The laws of a dict where only the pairs of the others are told. -/
theorem raw_dicts {r : U} (is : s.isDict r) : Laws m.mem r T (fun _ => True) Easy (Raw A s F d0 r) := by
  have l (c) := R.dicts ⟨s.lists, c, s.isList, s.isDict, s.excs, F, d0, s.left⟩ r is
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
    easy := R.easy _ rfl }
theorem raw_adds {c d : U} {p : Value} {ci : ClassFacts} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict d) :
    Adds m (i c d p) (learn c d) (share d) d ci.free T (fun _ => True) Easy (Raw A s F d0 d) := by
  have l (q) := R.adds ⟨s.lists, q, s.isList, s.isDict, s.excs, F, d0, s.left⟩ c d p ci cls simple is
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

theorem held_handles {ve : U} {e : Value} (more : 0 < s.left) (mild : X.mild ve) (new : Fresh s ve e) : Handles m k fr e (Told A s F d0) (Told A (s.less 1) F d0) := by
  have h (c) := R.handles ⟨s.lists, c, s.isList, s.isDict, s.excs, F, d0, s.left⟩ fr ve e more mild new
  exact ⟨⟨fun w ⟨c, a, o⟩ => ⟨c, (h c).take w a, o⟩, fun w ⟨c, a, o⟩ => ⟨c, (h c).caught w a, o⟩⟩, fun w ⟨c, a, o⟩ => ⟨c, (h c).enter w a, o⟩,
    fun v w ⟨c, a, o⟩ => ⟨c, (h c).leave v w a, o⟩, fun w ⟨c, a, o⟩ => ⟨c, (h c).let_go w a, o⟩⟩
theorem held_unsaid {x : U} {args : Array Value} {w : W} (new : ¬s.live x) (h : Told A (s.exc x args) F d0 w) : Told A (s.less 1) F d0 w := by
  obtain ⟨c, a, o⟩ := h
  exact ⟨c, R.unsaid ⟨s.lists, c, s.isList, s.isDict, s.excs, F, d0, s.left - 1⟩ x args w new a, o⟩
omit R in
theorem held_apart {ve a x : U} {args : Array Value} (na : ¬s.live a) (nx : ¬s.live x) (c : U → Dict) :
    Life.Apart ⟨s.lists, c, s.isList, s.isDict, (s.exc x args).excs, F, d0, (s.exc x args).left⟩ ve (.obj (.cls ve) a (.exc x)) :=
  ⟨a, x, rfl, fun q => na (q.imp_right .inl), fun q => nx (q.imp_right .inl)⟩
/-- What unwinds a frame, and what passes a property, leave a new exception what it is, and what is told of the rest; the traceback is one object more. -/
theorem held_unwinds {ve : U} {args : Array Value} (more : 2 ≤ s.left) (mild : X.mild ve) (e : Value) :
    Unwinds m fr e (Thrown (fun s => Told A s F d0) s ve args e) (Thrown (fun s => Told A s F d0) (s.less 1) ve args e) := by
  constructor <;> (rintro w ⟨a, x, rfl, na, nx, c, h, o⟩; have u := R.unwinds _ fr ve _ (Nat.sub_pos_of_lt more) mild (held_apart (args := args) (F := F) (d0 := d0) na nx c); refine ⟨a, x, rfl, na, nx, c, ?_, o⟩)
  · exact u.take w h
  · exact u.caught w h
theorem held_through {ve : U} {args : Array Value} (mild : X.mild ve) (e : Value) : Through m e (Thrown (fun s => Told A s F d0) s ve args e) where
  take := by rintro w ⟨a, x, rfl, na, nx, c, h, o⟩; exact ⟨a, x, rfl, na, nx, c, (R.through _ ve _ mild (held_apart na nx c)).take w h, o⟩
  other := by rintro w ⟨a, x, rfl, na, nx, c, h, o⟩; exact (R.through _ ve _ mild (held_apart na nx c)).other w h
  other_keeps := by rintro w ⟨a, x, rfl, na, nx, c, h, o⟩; exact ⟨a, x, rfl, na, nx, c, (R.through _ ve _ mild (held_apart na nx c)).other_keeps w h, o⟩
  wait := by rintro w ⟨a, x, rfl, na, nx, c, h, o⟩; exact ⟨a, x, rfl, na, nx, c, (R.through _ ve _ mild (held_apart na nx c)).wait w h, o⟩
theorem held_hands : Hands m (Told A s F d0) where
  clear := held_is fun _ w a => (R.hands _).clear w a
  clear_keeps := held_keeps fun L => (R.hands L).clear_keeps
  room := held_is fun _ w a => (R.hands _).room w a
  room_keeps := held_keeps fun L => (R.hands L).room_keeps
  hook := held_is fun _ w a => (R.hands _).hook w a
  hook_keeps := held_keeps fun L => (R.hands L).hook_keeps
theorem held_shows : Shows m k T (fun _ => True) (Told A s F d0) where
  tables := R.tables
  begin_ h n := held_is fun _ w a => (R.shows _).begin_ h n w a
  begin_keeps h n := held_keeps fun L => (R.shows L).begin_keeps h n
  finish_keeps d h n t := held_keeps fun L => (R.shows L).finish_keeps d h n t
  more_keeps v := held_keeps fun L => (R.shows L).more_keeps v
  held_keeps v := held_keeps fun L => (R.shows L).held_keeps v
  next_keeps d h t := held_keeps fun L => (R.shows L).next_keeps d h t
  fill d t h v w := fun ⟨_, a, _⟩ => (R.shows _).fill d t h v w a
  odd d v t ke p q w := fun ⟨c, a, o⟩ => by obtain ⟨u, e, a⟩ := (R.shows _).odd d v t ke p q w a; exact ⟨u, e, c, a, o⟩
theorem held_classes {c : U} {ci : ClassFacts} {qD : NFn} (cls : X.classes c = some ci) (simple : ci.Simple) (rec : X.records ci.new_ = some qD) (owner : k.isObject qD.owner = true) :
    Classes m k c ci.init ci.new_ qD T (Told A s F d0) := by
  have l (L) := R.classes L c ci qD cls simple rec owner
  have L0 : Life := ⟨s.lists, fun _ => .empty, s.isList, s.isDict, s.excs, F, d0, s.left⟩
  exact ⟨held_is fun _ w a => (l _).hook w a, held_keeps fun L => (l L).hook_keeps, held_is fun _ w a => (l _).cls w a, held_keeps fun L => (l L).cls_keeps, held_is fun _ w a => (l _).new_ w a,
    held_keeps fun L => (l L).new_keeps, held_is fun _ w a => (l _).init_ w a, held_keeps fun L => (l L).init_keeps, held_is fun _ w a => (l _).newD_ w a, held_keeps fun L => (l L).newD_keeps,
    (l L0).owner, (l L0).others⟩
theorem held_reader {c d g : U} {p : Value} {ci : ClassFacts} {n : Nm} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict d) (getter : ci.Getter X m.isProp n g)
    (no : look (s.dicts d) (key n) = none) : Reader m (i c d p) n g (Told A s F d0) := by
  obtain ⟨ac, aa, pr, pd, has, props, get, isP⟩ := getter
  exact {
    prop := {
      look := ⟨ci.kind, ac, aa, pr, pd, simple.1, simple.2.2.2.1, isP, get, held_is fun _ w a => R.kind _ c d p ci w cls a, held_is fun _ w a => R.sought _ c d p ci n _ w cls has a,
        held_is fun _ w a => R.prop _ pr pd w props a, held_keeps fun L => R.prop_keeps L pr⟩
      kind_keeps := held_keeps fun L => R.kind_keeps L c d p
      found_keeps := held_keeps fun L => R.sought_keeps L c d p n }
    hands := held_hands R
    own := fun w ⟨q, a, o⟩ => R.own _ c d p n w is (by rw [(o d is).2.2]; exact no) a
    own_keeps := held_keeps fun L => R.own_keeps L c d p n }
theorem held_news {G : Vars → Frame → Option Vars} : News k T fun s => Told A s (G s.vars) d0 where
  tick := fun s more w ⟨c, h, o⟩ => ⟨c, R.tick _ w more h, o⟩
  list_new := fun s a w ⟨c, h, _⟩ => R.list_new _ a w h
  list_ := fun s a w ⟨c, h, o⟩ => ⟨c, R.list_ _ a w h, o⟩
  dict_new := fun s d w ⟨c, h, _⟩ t _ _ => R.dict_new _ d w h t
  dict_ := fun s d w ⟨c, h, o⟩ t co ke => by
    have new : ¬s.isDict (k.cellD d w).1 := fun q => R.dict_new _ d w h t (.inr (.inl q))
    refine ⟨under c (k.cellD d w).1 d, R.dict_ _ d w h t, fun u hu => ?_⟩
    by_cases q : u = (k.cellD d w).1
    · rw [q]; simp only [Stock.dict, under_same]; exact ⟨co, ke, rfl⟩
    · simp only [Stock.dict, under_other _ _ q]; exact o u (hu.resolve_right q)

theorem held_errors : Errors k fun s => Told A s F d0 where
  exc_new := fun _ a w ⟨_, h, _⟩ => R.exc_new _ a w h
  exc_ := fun _ a w ⟨c, h, o⟩ => ⟨c, R.exc_ _ a w h, o⟩
  aside := fun _ d => held_keeps fun L => R.aside L d
theorem held_keeping {c : U} {ci : ClassFacts} {gD qD : NFn} (cls : X.classes c = some ci) (keeps : ci.keeps = true) (rec : X.records ci.new_ = some qD) (rec' : X.records ci.init = some gD)
    (arg : qD.keeps = true) (owner : k.isObject qD.owner = false) (others : ∀ t ∈ Shortcuts, isCls (.cls c) t = false) : Keeping m k c ci.init ci.new_ gD qD T (Told A s F d0) := by
  have l (L) := R.keeping L c ci qD gD cls keeps rec rec' arg owner others
  exact ⟨held_is fun _ w a => (l _).hook w a, held_keeps fun L => (l L).hook_keeps, held_is fun _ w a => (l _).cls w a, held_keeps fun L => (l L).cls_keeps, held_is fun _ w a => (l _).new_ w a,
    held_keeps fun L => (l L).new_keeps, held_is fun _ w a => (l _).init_ w a, held_keeps fun L => (l L).init_keeps, held_is fun _ w a => (l _).newD_ w a, held_keeps fun L => (l L).newD_keeps,
    held_is fun _ w a => (l _).initD_ w a, held_keeps fun L => (l L).initD_keeps, held_is fun _ w a => (l _).first w a, held_keeps fun L => (l L).first_keeps, arg, owner, others⟩

/-- What the end of a call does with a frame that is not told. -/
theorem held_left (no : F fr = none) : Leaves m fr fun u => ∃ n, Told A s F n u := by
  have lv (L : Life) (e : L.frames = F) := R.leaves L fr (by rw [e]; exact no)
  exact {
    look := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).look u a, o⟩
    pos := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).pos u a, o⟩
    leave := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).leave u a, o⟩
    drop := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).drop u a, o⟩
    back := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).back u a, o⟩
    go := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).go u a, o⟩
    other := fun u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).other u a, o⟩
    wait := fun e u ⟨n, c, a, o⟩ => ⟨n, c, (lv _ rfl).wait e u a, o⟩ }
/-- And of a world whose depth is known: what tells of the world tells the depth. -/
theorem held_calm (no : F fr = none) : Leaves m fr fun u => Deep m d0 u ∧ ∃ n, Told A s F n u := by
  have lv (c) := R.leaves ⟨s.lists, c, s.isList, s.isDict, s.excs, F, d0, s.left⟩ fr no
  have step {f : W → W} (h : ∀ c, Stays (A ⟨s.lists, c, s.isList, s.isDict, s.excs, F, d0, s.left⟩) f) : Stays (fun u => Deep m d0 u ∧ ∃ n, Told A s F n u) f := by
    rintro u ⟨deep, n, c, a, o⟩
    have e : n = d0 := (R.deep _ u a).symm.trans deep
    subst e
    exact ⟨R.deep _ _ (h c u a), n, c, h c u a, o⟩
  exact ⟨step fun c => (lv c).look, step fun c => (lv c).pos, step fun c => (lv c).leave, step fun c => (lv c).drop, step fun c => (lv c).back, step fun c => (lv c).go, step fun c => (lv c).other,
    fun e => step fun c => (lv c).wait e⟩
/-- **The frame of a call.** From a world where the caller runs, a function of positional parameters opens a frame that was not there, with its code and its names, whose variables are the arguments and
then nothing; and after the body, wherever it ends (`t`, what the memory holds then), the caller has its frames and its depth again. -/
theorem held_enters {r : U} {fd : FuncData} {args : Array Value} {w : W} (fn : X.funcs r = some fd) (usual : Usual fd.code.info args.size) (hw : Told A s F d0 w) (room : d0 < X.limit) :
    ∃ fr, F fr = none ∧ fr.code = fd.code ∧ fr.globals = fd.globals ∧ fr.builtins = fd.builtins ∧ ∀ (t : Stock) (K' : W → Prop), (∀ u, K' u → ∃ σ, Told A t (opened F fr σ) (d0 + 1) u) →
      Still m fr K' → Enters m r args d0 fr (Told A s (opened F fr (Vars.of args)) (d0 + 1)) K' (fun u => ∃ n, Told A t F n u) w := by
  obtain ⟨c, a, o⟩ := hw
  have a1 := R.usual_keeps _ r args w a
  obtain ⟨no, code, gl, bu, a2⟩ := R.open_ _ r fd args _ fn usual a1
  refine ⟨_, no, code, gl, bu, fun t K' ends still => ?_⟩
  exact {
    opened := ⟨R.usual _ r fd args w fn usual a, rfl, R.deep _ _ a2, by rw [R.limit _ _ (R.deep_keeps _ _ a2)]; exact room,
      c, R.enter _ _ _ (R.deepen _ (d0 + 1) _ (R.limit_keeps _ _ (R.deep_keeps _ _ a2))), o⟩
    still := (held_calls R (on_ F _ _)).toStill
    still' := still
    ended := fun u ku => by obtain ⟨σ, c, a, _⟩ := ends u ku; exact (R.calls _ _ (on_ F _ σ)).plain _ (R.deepen _ d0 _ a)
    alone := fun u ku => by obtain ⟨σ, c, a, _⟩ := ends u ku; exact R.alone _ _ (R.thrown _ _ _ (R.depth _ d0 _ a))
    calm := held_calm R no
    look := fun u ⟨n, h⟩ => ⟨n, held_keeps R.quiet_keeps u h⟩
    traced := fun u ⟨n, h⟩ => ⟨n, held_keeps R.untraced_keeps u h⟩
    back := fun u ⟨_, c, a, o⟩ => ⟨d0, c, R.deepen _ d0 _ a, o⟩
    back' := fun u ⟨_, c, a, o⟩ => ⟨d0, c, R.depth _ d0 _ a, o⟩
    kept := held_left R no }
/-- What the callee leaves is of the caller: its frame is told no more. -/
theorem held_back {σ : Vars} {n : Nat} {w : W} (no : F fr = none) (h : Told A s (opened F fr σ) n w) : ∃ n, Told A s F n w := by
  obtain ⟨c, a, o⟩ := h
  have := R.forget _ fr w a
  simp only [closed_opened σ no] at this
  exact ⟨n, c, this, o⟩
theorem held_again {w : W} (deep : Deep m d0 w) (h : ∃ n, Told A s F n w) : Told A s F d0 w := by
  obtain ⟨n, c, a, o⟩ := h
  have e : n = d0 := (R.deep _ w a).symm.trans deep
  subst e; exact ⟨c, a, o⟩

/-- **A frame ends by a new exception**: its arguments are told all along, and the caller has its frames again. -/
theorem held_quits {ve : U} {args : Array Value} {σ : Vars} (more : 2 ≤ s.left) (mild : X.mild ve) (no : F fr = none) (e : Value) :
    Quits m fr d0 e (Thrown (fun s => Told A s (opened F fr σ) (d0 + 1)) s ve args e) (Thrown (fun s u => ∃ n, Told A s F n u) (s.less 1) ve args e) := by
  have on := on_ F fr σ
  have still (t : Stock) : Still m fr (Told A t (opened F fr σ) (d0 + 1)) := (held_calls R on).toStill
  exact {
    unwinds := ⟨Thrown (fun s => Told A s (opened F fr σ) (d0 + 1)) (s.less 1) ve args e, held_unwinds R more mild e, {
      quiet := fun w ⟨_, _, _, _, _, h⟩ => (still _).quiet w h
      untraced := fun w ⟨_, _, _, _, _, h⟩ => (still _).untraced w h
      plain := fun w ⟨_, _, _, _, _, h⟩ => (still _).plain w h
      quiet_keeps := fun w ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (still _).quiet_keeps w h⟩
      untraced_keeps := fun w ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (still _).untraced_keeps w h⟩
      plain_keeps := fun w ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (still _).plain_keeps w h⟩
      pos_keeps := fun p w ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (still _).pos_keeps p w h⟩ },
      fun u ⟨_, _, _, _, _, c, a, _⟩ => R.alone _ _ (R.thrown _ _ _ (R.depth _ d0 _ a)), fun u ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, held_back R no h⟩⟩
    traced := fun u ⟨a, x, is, na, nx, n, h⟩ => ⟨a, x, is, na, nx, n, held_keeps R.untraced_keeps u h⟩
    back := fun u ⟨a, x, is, na, nx, _, c, h, o⟩ => ⟨a, x, is, na, nx, d0, c, R.depth _ d0 _ h, o⟩
    calm := {
      look := fun u ⟨q, a, x, is, na, nx, h⟩ => let ⟨q, h⟩ := (held_calm R no).look u ⟨q, h⟩; ⟨q, a, x, is, na, nx, h⟩
      pos := fun u ⟨q, a, x, is, na, nx, h⟩ => let ⟨q, h⟩ := (held_calm R no).pos u ⟨q, h⟩; ⟨q, a, x, is, na, nx, h⟩
      leave := fun u ⟨q, a, x, is, na, nx, h⟩ => let ⟨q, h⟩ := (held_calm R no).leave u ⟨q, h⟩; ⟨q, a, x, is, na, nx, h⟩
      drop := fun u ⟨q, a, x, is, na, nx, h⟩ => let ⟨q, h⟩ := (held_calm R no).drop u ⟨q, h⟩; ⟨q, a, x, is, na, nx, h⟩
      back := fun u ⟨q, a, x, is, na, nx, h⟩ => let ⟨q, h⟩ := (held_calm R no).back u ⟨q, h⟩; ⟨q, a, x, is, na, nx, h⟩
      go := fun u ⟨q, a, x, is, na, nx, h⟩ => let ⟨q, h⟩ := (held_calm R no).go u ⟨q, h⟩; ⟨q, a, x, is, na, nx, h⟩
      other := fun u ⟨q, a, x, is, na, nx, h⟩ => let ⟨q, h⟩ := (held_calm R no).other u ⟨q, h⟩; ⟨q, a, x, is, na, nx, h⟩
      wait := fun e u ⟨q, a, x, is, na, nx, h⟩ => let ⟨q, h⟩ := (held_calm R no).wait e u ⟨q, h⟩; ⟨q, a, x, is, na, nx, h⟩ }
    kept := {
      look := fun u ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (held_left R no).look u h⟩
      pos := fun u ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (held_left R no).pos u h⟩
      leave := fun u ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (held_left R no).leave u h⟩
      drop := fun u ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (held_left R no).drop u h⟩
      back := fun u ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (held_left R no).back u h⟩
      go := fun u ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (held_left R no).go u h⟩
      other := fun u ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (held_left R no).other u h⟩
      wait := fun e u ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (held_left R no).wait e u h⟩ } }

/-- `r` is a function of the module whose dicts are `gl` and `bu`, with this number of parameters and of variables, and a code that has this form. -/
def _root_.LeanPython.VM.Kernel.Facts.Func (X : Facts) (gl bu r : U) (params slots : Nat) (code : Block → Prop) : Prop :=
  ∃ fd, X.funcs r = some fd ∧ fd.globals = gl ∧ fd.builtins = bu ∧ Usual fd.code.info params ∧ fd.code.info.slotNames.size = slots ∧ code fd.code.body
/-- **`raise ex` in a function of the module**: `ex` makes a new exception of the class `ve`, with the arguments `args`, and what is told of the rest stays, the exceptions that lived among it. In
another world it is another one: no value is named here. One object is made. -/
def Raising (m : Machine W Frame U) (A : Life → W → Prop) (gl bu : U) (ex : LeanPython.VM.E) (ve : U) (args : Array Value) : Prop := ∀ (s : Stock) F d fr, F fr ≠ none → fr.globals = gl →
  fr.builtins = bu → 0 < s.left → ∀ w, Told A s F d w → ∃ e t, m.eval fr ex w = some (e, t) ∧ Thrown (fun s => Told A s F d) s ve args e t
theorem held_throws {gl bu ve : U} {ex : LeanPython.VM.E} {args : Array Value} (more : 0 < s.left) (mild : X.mild ve) (raises : Raising m A gl bu ex ve args) (on : F fr ≠ none) (g : fr.globals = gl) (b : fr.builtins = bu) :
    Throws m fr ex (Told A s F d0) (Thrown (fun s => Told A s F d0) s ve args) where
  made := ⟨Thrown (fun s => Told A s F d0) s ve args, raises s F d0 fr on g b more, fun _ p w ⟨a, x, is, na, nx, h⟩ => ⟨a, x, is, na, nx, (held_calls R on).pos_keeps p w h⟩, by
    rintro v w ⟨a, x, rfl, na, nx, c, h, o⟩
    obtain ⟨t, run, h⟩ := R.is_exc _ ve _ w mild (held_apart (args := args) na nx c) h
    exact ⟨_, t, run, a, x, rfl, na, nx, c, h, o⟩⟩
  wait := by rintro e w ⟨a, x, rfl, na, nx, c, h, o⟩; exact ⟨a, x, rfl, na, nx, c, (R.through _ ve _ mild (held_apart na nx c)).wait w h, o⟩
  linked := by rintro e q w ⟨a, x, rfl, na, nx, c, h, o⟩; exact ⟨a, x, rfl, na, nx, c, R.linked _ ve _ q mild (held_apart na nx c) w h, o⟩
  handled := by rintro e w ⟨a, x, rfl, na, nx, c, h, o⟩; exact ⟨a, x, rfl, na, nx, c, R.handled _ w h, o⟩

/-- **`Gate.__init__` opens its frame** as `init_call` asks. -/
theorem held_inits {c d : U} {p x y : Value} {ci : ClassFacts} {gl bu : U} {code : Block → Prop} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict d)
    (fn : X.Func gl bu ci.init 3 3 code) (room : d0 < X.limit) (l : Pairs) (w : W) (hw : Told A (s.now s.lists d []) F d0 w) : ∃ b, code b ∧ ∃ fr S Q,
      Inits m (i c d p) (learn c d) (share d) d ci.init d0 (fun l => Told A (s.now s.lists d l) F d0) (.obj (.cls c) d p) x y ci.free T (fun _ => True) Easy b l fr S Q w := by
  obtain ⟨fd, fn, -, -, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, -, -, enters⟩ := held_enters R (args := #[.obj (.cls c) d p, x, y]) fn usual hw room
  refine ⟨_, body, ?_⟩
  let F' := opened F fr (Vars.of #[.obj (.cls c) d p, x, y])
  have on : F' fr ≠ none := on_ F fr _
  have K (l) : Kept (Raw A s F' (d0 + 1) d) l = Told A (s.now s.lists d l) F' (d0 + 1) := kept_raw is l
  have e := enters (s.now s.lists d l) (Told A (s.now s.lists d l) F' (d0 + 1)) (fun u h => ⟨_, h⟩) (held_calls R on).toStill
  have three (j) (h : j < 3) : j < m.size fr := by rw [R.size, fc, slots]; exact h
  have var (l j w) (h : j < 3) (q : Kept (Raw A s F' (d0 + 1) d) l w) : (m.get fr j w).1 = Vars.of #[.obj (.cls c) d p, x, y] j := by
    rw [K] at q; exact (held_locals R (s := s.now s.lists d l) (F := F) (d0 := d0 + 1) (fr := fr)).read _ j w (three j h) q
  refine ⟨fr, Raw A s F' (d0 + 1) d, fun u => ∃ n, Told A (s.now s.lists d l) F n u, ?_⟩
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
theorem held_gated {c d g e gl bu ve : U} {p : Value} {args : Array Value} {ci : ClassFacts} {code : Block → Prop} {len : Nm} {ex : LeanPython.VM.E} {bad : Bool} (cls : X.classes c = some ci) (simple : ci.Simple)
    (is : s.isDict d) (known : s.isList e) (fn : X.Func gl bu g 1 1 code) (len_ : X.Len gl bu len) (room : d0 < X.limit) (more : bad = true → 2 ≤ s.left) (mild : bad = true → X.mild ve)
    (raises : bad = true → Raising m A gl bu ex ve args) (h : Heap) (l l1 l2 : Pairs) (k' : Array Value) (w : W) (hw : Told A (s.now h d l) F d0 w) : ∃ b, code b ∧ ∃ fr S Q E EQ,
      Gated m (i c d p) d g d0 (.obj (.cls c) d p) e ci.free T (fun _ => True) Easy (fun _ => True) (fun l k => Told A (s.now (h.at e k) d l) F d0) b len ex
        (Thrown (fun s => Told A s F d0) ((s.now (h.at e k') d l2).less 1) ve args) bad l l1 l2 (h e) k' fr S Q E EQ w := by
  obtain ⟨fd, fn, glo, bui, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := held_enters R (args := #[.obj (.cls c) d p]) fn usual hw room
  refine ⟨_, body, ?_⟩
  let F' := opened F fr (Vars.of #[.obj (.cls c) d p])
  have on : F' fr ≠ none := on_ F fr _
  let S (u : Dict) (k : Array Value) := Raw A { s with lists := h.at e k } F' (d0 + 1) d u
  have K (l k) : Kept (S · k) l = Told A (s.now (h.at e k) d l) F' (d0 + 1) := kept_raw (s := { s with lists := h.at e k }) is l
  have z := enters (s.now (h.at e k') d l2) (Told A (s.now (h.at e k') d l2) F' (d0 + 1)) (fun u h => ⟨_, h⟩) (held_calls R on).toStill
  have K0 : Kept (S · (h e)) l = Told A (s.now h d l) F' (d0 + 1) := by rw [K, Heap.at_self]
  have one : 0 < m.size fr := by rw [R.size, fc, slots]; decide
  refine ⟨fr, S, fun u => ∃ n, Told A (s.now (h.at e k') d l2) F n u, Thrown (fun s => Told A s F' (d0 + 1)) (s.now (h.at e k') d l2) ve args,
    Thrown (fun s u => ∃ n, Told A s F n u) ((s.now (h.at e k') d l2).less 1) ve args, ?_⟩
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
    throws := fun b => by rw [K]; exact held_throws R (Nat.lt_of_succ_lt (more b)) (mild b) (raises b) on (fg.trans glo) (fb.trans bui)
    quits := fun b e => held_quits R (s := s.now (h.at _ k') d l2) (more b) (mild b) no e
    again' := fun _ e t deep ⟨a, x, is, na, nx, q⟩ => ⟨a, x, is, na, nx, held_again R deep q⟩
    held := fun t q => by rw [K] at q; exact held_back R no q
    again := fun t deep q => held_again R deep q }

/-- **`weighted` opens its frame** as `weighted_call` asks. -/
theorem held_summed {g xs gl bu : U} {code : Block → Prop} {len : Nm} {ns : Array Int} (known : s.isList xs) (is : s.lists xs = ns.map Value.int) (fn : X.Func gl bu g 1 3 code)
    (len_ : X.Len gl bu len) (room : d0 < X.limit) (w : W) (hw : Told A s F d0 w) : ∃ b, code b ∧ ∃ fr Fit K Q, Summed m g xs d0 ns (Told A s F d0) b len fr Fit K Q w := by
  obtain ⟨fd, fn, glo, bui, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := held_enters R (args := #[.list xs]) fn usual hw room
  refine ⟨_, body, ?_⟩
  have on (σ) : opened F fr σ fr ≠ none := on_ F fr σ
  have three_ : Vars.of #[.list xs] = three (.list xs) .unbound .unbound := by funext j; rcases j with _ | _ | _ | j <;> rfl
  have z := enters s (Told A s (opened F fr (three (.list xs) (.int ns.size) (.int (weight ns ns.size)))) (d0 + 1)) (fun u h => ⟨_, h⟩) (held_calls R (on _)).toStill
  rw [three_] at z
  refine ⟨fr, fun _ => True, fun σ => Told A s (opened F fr σ) (d0 + 1), fun u => ∃ n, Told A s F n u, ?_⟩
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
theorem held_opened {f c d dd g wf xs a e gl bu ve : U} {p : Value} {args : Array Value} {ci : ClassFacts} {code codeS codeG : Block → Prop} {n len wn : Nm} {ex : LeanPython.VM.E} {bad : Bool} {items l : Pairs}
    {h : Heap} {ns : Array Int} (cls : X.classes c = some ci) (simple : ci.Simple) (getter : ci.Getter X m.isProp n g) (is : s.isDict d) (is' : s.isDict dd) (ne : d ≠ dd) (kx : s.isList xs)
    (ke : s.isList e) (hx : h xs = ns.map Value.int) (at_ : s.dicts dd = items) (no_ : look l (key n) = none)
    (fn : X.Func gl bu f 3 5 code) (fnS : X.Func gl bu wf 1 3 codeS) (fnG : X.Func gl bu g 1 1 codeG) (len_ : X.Len gl bu len) (target : X.Finds gl bu wn (.func wf)) (room : d0 + 1 < X.limit) (more : bad = true → 3 ≤ s.left)
    (mild : bad = true → X.mild ve) (raises : bad = true → Raising m A gl bu ex ve args) (l1 l2 : Pairs) (w : W) (hw : Told A (s.now h d l) F d0 w) : ∃ b bS bG, (code b ∧ codeS bS ∧ codeG bG) ∧ ∃ fr D Q E EQ,
      Opened m (i c d p) d dd f d0 (fun l h => Told A (s.now h d l) F d0) fr dd g wf xs a e (.obj (.cls c) d p) n items l l1 l2 h ns s.isList ci.free T T (fun _ => True) Easy (fun _ => True) Easy
        (fun _ => True) (fun _ => True) (fun _ => True) len wn b bS bG ex
        (Thrown (fun s => Told A s F d0) ((s.now ((h.grow a (.int (weight ns ns.size))).grow e (.int 7)) d l2).less 2) ve args) bad D Q E EQ w := by
  obtain ⟨fd, fn, glo, bui, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := held_enters R (args := #[.list xs, .dict dd, .obj (.cls c) d p]) fn usual hw (by omega)
  obtain ⟨fS, fnS, gS, bS, uS, sS, bodyS⟩ := fnS
  obtain ⟨fG, fnG, gG, bG, uG, sG, bodyG⟩ := fnG
  refine ⟨_, fS.code.body, fG.code.body, ⟨body, bodyS, bodyG⟩, ?_⟩
  have on (σ) : opened F fr σ fr ≠ none := on_ F fr σ
  let obj := Value.obj (.cls c) d p
  let D (σ : Vars) (l : Pairs) (h : Heap) (u : Dict) := Raw A (s.now h d l) (opened F fr σ) (d0 + 1) dd u
  have K (σ l h) : Kept (D σ l h) items = Told A (s.now h d l) (opened F fr σ) (d0 + 1) := by
    refine (kept_raw (s := s.now h d l) is' items).trans ?_
    have : under (under s.dicts d l) dd items = under s.dicts d l := by
      funext u; by_cases q : u = dd
      · subst q; rw [under_same, under_other _ _ (Ne.symm ne), at_]
      · rw [under_other _ _ q]
    simp only [Stock.now, this]
  have five_ : Vars.of #[.list xs, .dict dd, obj] = five (.list xs) (.dict dd) obj .unbound .unbound := by funext j; rcases j with _ | _ | _ | _ | _ | j <;> rfl
  let last := (h.grow a (.int (weight ns ns.size))).grow e (.int 7)
  have z := enters (s.now last d l2) (fun t => ∃ σ, Told A (s.now last d l2) (opened F fr σ) (d0 + 1) t) (fun u h => h)
    ⟨fun w ⟨σ, q⟩ => (held_calls R (on σ)).quiet w q, fun w ⟨σ, q⟩ => (held_calls R (on σ)).untraced w q, fun w ⟨σ, q⟩ => (held_calls R (on σ)).plain w q,
      fun w ⟨σ, q⟩ => ⟨σ, (held_calls R (on σ)).quiet_keeps w q⟩, fun w ⟨σ, q⟩ => ⟨σ, (held_calls R (on σ)).untraced_keeps w q⟩, fun w ⟨σ, q⟩ => ⟨σ, (held_calls R (on σ)).plain_keeps w q⟩,
      fun p w ⟨σ, q⟩ => ⟨σ, (held_calls R (on σ)).pos_keeps p w q⟩⟩
  rw [five_] at z
  refine ⟨fr, D, fun u => ∃ n, Told A (s.now last d l2) F n u, Thrown (fun s => Told A s (opened F fr (five (.list xs) (.dict dd) obj (.int (weight ns ns.size)) .unbound)) (d0 + 1)) ((s.now last d l2).less 1) ve args,
    Thrown (fun s u => ∃ n, Told A s F n u) ((s.now last d l2).less 2) ve args, ?_⟩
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
      obtain ⟨b, eq, rest⟩ := held_gated R (code := (· = fG.code.body)) (p := p) cls simple is ke ⟨fG, fnG, gG, bG, uG, sG, rfl⟩ len_ room (fun b => Nat.lt_of_succ_lt (more b)) mild raises _ l l1 l2
        (((h.grow a (.int (weight ns ns.size))) e).push (.int 7)) w q
      subst eq
      simp only [K]; exact rest
    passes := fun b e => held_through R (mild b) e
    quits := fun b e => held_quits R (Nat.le_sub_of_add_le (more b)) (mild b) no e
    again' := fun _ e t deep ⟨a, x, is, na, nx, q⟩ => ⟨a, x, is, na, nx, held_again R deep q⟩
    held := fun t σ q => by rw [K] at q; exact held_back R no q
    again := fun t deep q => held_again R deep q }
end
end Any

-- ------------------------------------------------------------
-- The interpreter
-- ------------------------------------------------------------

/-- The laws, of the interpreter. -/
abbrev Runtime (X : Facts) (T : Dict → Prop) (Easy : Value → Prop) (A : Life → World → Prop) : Prop :=
  Any.Runtime python shop instanceOf (fun c d => act (learn c d)) (fun d => after (Dict.shareIn d)) X T Easy A

/-- `call_in` for a body that is followed from the one world where it begins. -/
theorem call_in_at (r : U) (args : Array Value) (kw : Kw) (fr : Frame) (d : Nat) (v : Value) (P P' R : World → Prop) (still : Still fr P) (still' : Still fr P')
    (w w1 w2 : World) (usual : says (usualCall r args kw tracing.ref Mon.watching.ref) w = .ok true w1) (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val) (start : P (entered fr d (after recLimit.get (after depth.get w2)))) (t : World)
    (run : view (bodyFrom fr fr.code.body 0) (after tracing.get (entered fr d (after recLimit.get (after depth.get w2)))) = .ok v t) (pt : P' t) (rt : R t)
    (ended : ∀ t, P' t → (hasFrameObj fr (after (setPosPrim depth.ref d) t)).val = false) (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w))
    (look : Keeps R attending) (back : Keeps R (setPosPrim depth.ref d)) (calm : Leaves fr fun w => Reads depth d w ∧ R w) : ∃ u, view (callFunc r args kw) w = .ok v u ∧ Reads depth d u ∧ R u := by
  have plain := says_of (hasFrameObj fr) _ _ (ended _ (still'.quiet_keeps _ pt))
  have all := run_ok fr d _ v w2 _ _ _ _ (says_of depth.get _ _ deep) (says_of recLimit.get _ _ rfl) room
    (value_ok fr _ _ _ _ _ (says_of tracing.get _ _ (still.untraced _ start)) run (says_of attending _ _ (still'.quiet _ pt))) plain
  refine ⟨_, ?_, calm.drop _ (calm.leave _ (calm.pos _ (calm.look _ ⟨written _, back _ (look _ rt)⟩)))⟩
  rw [call_usual r args kw fr w w1 w2 usual opened, all]
  rfl

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (R : Runtime X T Easy A) {s : Stock} {F : Frame → Option Vars} {d0 : Nat}
include R
/-- **`raise ValueError("…")` makes a new exception**, a theorem: from the laws of the runtime, the name that finds the class, and what the class is. -/
theorem raising_of {gl bu ve : U} {n : Nm} (keeps : X.Keeps ve) (finds : X.Finds gl bu n (.cls ve)) (p p' : Nat) (v : Value) :
    Any.Raising python A gl bu (.call p (.glob n p') #[.const v]) ve #[v] := by
  intro s F d fr on g b more w hw
  obtain ⟨ci, qD, gD, cls, only, rec, rec', arg, owner, others⟩ := keeps
  obtain ⟨e, t, run, new⟩ := makes_raised (fr := fr) (news_iff.2 (Any.held_news R (G := fun _ => F))) (errors_iff.2 (Any.held_errors R (F := F) (d0 := d))) more
    (fun s => keeping_iff.2 (Any.held_keeping R cls only rec rec' arg owner others)) (fun s => calls_iff.2 (Any.held_calls R on)) (p := p) (p' := p') (named_iff.2 (Any.held_named R g b finds)) v w hw
  exact ⟨e, t, by rw [← got_iff] at run; simp only [python]; exact run, new⟩
/-- **A call whose body makes what its caller cannot name beforehand**: what the body gives, the call gives, and the caller has its frames and its depth again. -/
theorem makes_call {r : U} {fd : FuncData} {args : Array Value} {Φ : Value → Stock → Prop} (fn : X.funcs r = some fd) (usual : Usual fd.code.info args.size) (room : d0 < X.limit)
    (body : ∀ fr, F fr = none → fr.code = fd.code → fr.globals = fd.globals → fr.builtins = fd.builtins →
      Makes (fun s => Any.Told A s (opened F fr s.vars) (d0 + 1)) { s with vars := Vars.of args } (bodyFrom fr fr.code.body 0) Φ) :
    Makes (fun s => Any.Told A s F d0) s (callFunc r args #[]) Φ := by
  intro w hw
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := Any.held_enters R fn usual hw room
  have on (σ) : opened F fr σ fr ≠ none := Any.on_ F fr σ
  have still (t : Stock) : Any.Still python fr (Any.Told A t (opened F fr t.vars) (d0 + 1)) := (Any.held_calls R (on _)).toStill
  have e0 := enters_iff.2 (enters s (Any.Told A s (opened F fr s.vars) (d0 + 1)) (fun u h => ⟨_, h⟩) (still s))
  obtain ⟨w1, w2, us, op, deep, lim, start⟩ := e0.opened
  obtain ⟨v, t, u, run, is, ut⟩ := body fr no fc fg fb _ (e0.still.untraced_keeps _ start)
  have e := enters_iff.2 (enters t (Any.Told A t (opened F fr t.vars) (d0 + 1)) (fun u h => ⟨_, h⟩) (still t))
  obtain ⟨z, all, deep', back⟩ := call_in_at r args #[] fr d0 v _ _ (fun u => ∃ n, Any.Told A t F n u) e.still e.still' w w1 w2 us op deep lim start u run ut (Any.held_back R no ut) e.ended
    (fun w => (R.written d0 w).1) e.look e.back e.calm
  exact ⟨v, t, z, all, is, Any.held_again R deep' back⟩
end

/-- The forms of the five functions, whatever the positions and the names of the variables are. -/
def InitCode (calls noted cell fail : Nm) (b : Block) : Prop := ∃ q p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 self nc nf lines susp,
  b = initBody calls noted cell fail q p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 self nc nf lines susp
def SumCode (len : Nm) (b : Block) : Prop := ∃ w0 w1 w2 w3 w4 w5 w6 u1 u2 u3 u4 u5 u6 b1 b2 mx mi ma l0 l1 l2 s0 s1 s2,
  b = sumBody len w0 w1 w2 w3 w4 w5 w6 u1 u2 u3 u4 u5 u6 b1 b2 mx mi ma l0 l1 l2 s0 s1 s2
def GetCode (calls noted cell fail len app : Nm) (exc : LeanPython.VM.E) (b : Block) : Prop := ∃ g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 r1 r2 r3 r4 r5 r6 back self m0 m1 m2 t0 t1 t2,
  b = getBody calls noted cell fail len app exc g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 r1 r2 r3 r4 r5 r6 back self m0 m1 m2 t0 t1 t2
def MixedCode (wn app n len : Nm) (ka kb : Value) (b : Block) : Prop := ∃ p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q1 q2 q3 q4 q5 q6 q7 nx nd ng nt ny lines susp,
  b = mixedBody wn app n len ka kb p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q1 q2 q3 q4 q5 q6 q7 nx nd ng nt ny lines susp
def RunCode (gate mix value : Nm) (ka kb : String) (ha : Plain ka) (hb : Plain kb) (b : Block) : Prop := ∃ p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 ns nf na nb ng nr no l0 l1 l2 l3 l4 s0 s1 s2 s3 s4,
  b = runBody gate mix value ka kb ha hb p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 ns nf na nb ng nr no l0 l1 l2 l3 l4 s0 s1 s2 s3 s4

/-- **What the module holds once it has run**, and the interpreter around it: the five functions and their code, the class and its property, the names. All of it is looked at, never assumed of a
later moment: that it stays is in the laws, which speak of `Facts`. `c`: `Gate`, `r`: `run`, `f`: `mixed`, `wf`: `weighted`, `g`: the getter, `ve`: `ValueError`. -/
structure Module (X : Facts) (gl bu r f wf g c ve : U) (ci : ClassFacts) (gate mix error wn len app n calls noted cell fail : Nm) (ka kb : String) (ha : Plain ka) (hb : Plain kb) (exc : LeanPython.VM.E) : Prop where
  run_ : X.Func gl bu r 2 7 (RunCode gate mix error ka kb ha hb)
  mixed_ : X.Func gl bu f 3 5 (MixedCode wn app n len (.str ka (h := ha)) (.str kb (h := hb)))
  weighted_ : X.Func gl bu wf 1 3 (SumCode len)
  init_ : X.Func gl bu ci.init 3 3 (InitCode calls noted cell fail)
  getter_ : X.Func gl bu g 1 1 (GetCode calls noted cell fail len app exc)
  class_ : X.classes c = some ci
  simple : ci.Simple
  new_ : ∃ qD, X.records ci.new_ = some qD ∧ isCls qD.owner objectT = true
  property_ : ci.Getter X (exactly · propT) n g
  names : Names ci.free calls noted cell fail
  other : key n ∉ [key calls, key noted, key cell, key fail]
  append_ : app.h = appendH
  keys : same (.str ka (h := ha)) (.str kb (h := hb)) = false
  gate_ : X.Finds gl bu gate (.cls c)
  mix_ : X.Finds gl bu mix (.func f)
  error_ : X.Finds gl bu error (.cls ve)
  weigh_ : X.Finds gl bu wn (.func wf)
  len_ : X.Len gl bu len

/-- **`mixed([2, -1, 4], {"a": a, "b": b}, gate)`, called from any frame** (`G`: the frames that run, `s.vars`: the variables of the last), with no hypothesis on a frame: its value, and no object is made, or, where
`gate.fail` is true, **an exception that is new**, of the class `ve`, with the arguments that `raise` gave it; what lived and is not written is as it was, the exceptions made earlier too. -/
theorem mixed_told {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (R : Runtime X T Easy A) {gl bu r f wf g c ve : U} {args : Array Value} {ci : ClassFacts}
    {gate mix error wn len app n calls noted cell fail : Nm} {ka kb : String} {ha : Plain ka} {hb : Plain kb} {exc : LeanPython.VM.E}
    (M : Module X gl bu r f wf g c ve ci gate mix error wn len app n calls noted cell fail ka kb ha hb exc) {G : Vars → Frame → Option Vars} {d0 : Nat} (room : d0 + 1 < X.limit) {bad : Bool}
    (mild : X.mild ve) (raises : bad = true → Any.Raising python A gl bu exc ve args) :
    Mixing (fun s => Any.Told A s (G s.vars) d0) c f calls noted cell fail bad ve args (.str ka (h := ha)) (.str kb (h := hb)) := by
  have taken : Waits := R.taken
  have written (d) : Depths d := ⟨fun w => (R.written d w).1, fun w => (R.written d w).2⟩
  obtain ⟨fd, fn, a, b, us, sl, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, q1, q2, q3, q4, q5, q6, q7, nx, nd, ng, nt, ny, lines, susp, code⟩ := M.mixed_
  obtain ⟨fd', fn', a', b', us', sl', w0, w1, w2, w3, w4, w5, w6, u1, u2, u3, u4, u5, u6, z1, z2, mx, mi, ma, l0, l1, l2, s0, s1, s2, code'⟩ := M.weighted_
  obtain ⟨fd'', fn'', a'', b'', us'', sl'', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, r1, r2, r3, r4, r5, r6, back, self, m0, m1, m2, t0, t1, t2, code''⟩ := M.getter_
  refine mixing_call (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) (p5 := p5) (p6 := p6) (p7 := p7) (p8 := p8) (p9 := p9) (p10 := p10) (p11 := p11) (q1 := q1) (q2 := q2) (q3 := q3) (q4 := q4) (q5 := q5) (q6 := q6) (q7 := q7) (nx := nx) (nd := nd) (ng := ng) (nt := nt) (ny := ny) (lines := lines) (susp := susp)
    (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) (w6 := w6) (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) (u5 := u5) (u6 := u6) (b1 := z1) (b2 := z2) (mx := mx) (mi := mi) (ma := ma) (l0 := l0) (l1 := l1) (l2 := l2) (s0 := s0) (s1 := s1) (s2 := s2)
    (g1 := g1) (g2 := g2) (g3 := g3) (g4 := g4) (g5 := g5) (g6 := g6) (g7 := g7) (g8 := g8) (g9 := g9) (g10 := g10) (r1 := r1) (r2 := r2) (r3 := r3) (r4 := r4) (r5 := r5) (r6 := r6) (back := back) (self := self) (m0 := m0) (m1 := m1) (m2 := m2) (t0 := t0) (t1 := t1) (t2 := t2)
    (exc := exc) (len := len) (wn := wn) (app := app) (n := n) (wf := wf) (g := g) (d0 := d0) (T := T) (TI := T) (Easy := Easy) (EasyI := Easy) (Fit' := fun _ => True) (FitI := fun _ => True) (Put' := fun _ => True) (PutI := fun _ => True) (Var := fun _ => True) M.names
    (fun e => fresh_before M.names e bad (R.easy _ rfl) (R.easy _ rfl)) rfl rfl M.keys M.append_ trivial trivial (fun _ => trivial) trivial taken written
    fun s xs dd d a1 b1 lx ldd ld la lb two one three _ enough w hw => ?_
  have ne : d ≠ dd := fun e => by rw [e, two] at three; simp [fresh] at three
  have no_ : look (fresh calls noted cell fail a1 bad) (key n) = none := by
    have h := M.other
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    have ne {j : Nm} (h : key n ≠ key j) : same (key j) (key n) = false := by rw [Bool.eq_false_iff]; exact fun e => h ((same_iff (plain_key j) (plain_key n)).1 e).symm
    simp [look, ne h.1, ne h.2.1, ne h.2.2.1, ne h.2.2.2]
  obtain ⟨b, bS, bG, ⟨e1, e2, e3⟩, fr, D, Q, E, EQ, h⟩ := Any.held_opened R (code := (· = fd.code.body)) (codeS := (· = fd'.code.body)) (codeG := (· = fd''.code.body)) (p := .unbound) (a := a1) (e := a1) (h := s.lists) (ns := #[2, -1, 4]) M.class_ M.simple M.property_ ld ldd ne lx la
    (by rw [one]; simp) two no_ ⟨fd, fn, a, b, us, sl, rfl⟩ ⟨fd', fn', a', b', us', sl', rfl⟩ ⟨fd'', fn'', a'', b'', us'', sl'', rfl⟩ M.len_ M.weigh_ room (fun b => by simp only [b, ↓reduceIte] at enough; exact enough) (fun _ => mild) raises
    (put (fresh calls noted cell fail a1 bad) (key calls) (.int (0 + 1))) (counted (fresh calls noted cell fail a1 bad) calls noted 0 (s.lists.grow a1 (.int 12) a1)) w hw
  rw [e1, e2, e3, code, code', code''] at h; exact ⟨fr, D, Q, E, EQ, opened_iff.2 h⟩

/-- **`run(shared, fail)`, from its call to its value**, with no hypothesis on a frame, a variable or a call: the laws of the runtime, what the module holds, room for three calls, as many
objects before the next alert as `runCost` says (at most 9; it tells how many are left after), and, where `fail` is true, that the expression after `raise` makes a new `ValueError` each time. The four cases. The lists `a` and `b` are new, and what lived before is as it was, exceptions too. -/
theorem run_call {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (R : Runtime X T Easy A) {gl bu r f wf g c ve : U} {args : Array Value} {ci : ClassFacts}
    {gate mix error wn len app n calls noted cell fail : Nm} {ka kb : String} {ha : Plain ka} {hb : Plain kb} {exc : LeanPython.VM.E}
    (M : Module X gl bu r f wf g c ve ci gate mix error wn len app n calls noted cell fail ka kb ha hb exc) {s : Stock} {F : Frame → Option Vars} {d0 : Nat} (room : d0 + 2 < X.limit) (shared bad : Bool)
    (enough : runCost shared bad ≤ s.left) (mild : X.mild ve) (raises : bad = true → Any.Raising python A gl bu exc ve args) :
    Makes (fun s => Any.Told A s F d0) s (callFunc r #[.bool shared, .bool bad] #[]) fun v t => ∃ a b d, (¬s.live a ∧ ¬s.live d ∧ if shared then b = a else b ≠ a ∧ ¬s.live b) ∧
      v = .tuple #[if bad then .none else .tuple #[.int (if shared then 3 else 1), .bool shared], .bool bad, .list a, .list b] ∧
      t.lists a = #[.int 1, .int 12, .int 7] ∧ t.lists b = (if shared then #[.int 1, .int 12, .int 7] else #[.int 1]) ∧
      t.dicts d = counted (fresh calls noted cell fail a bad) calls noted 0 #[.int 1, .int 12] ∧ t.excs = s.excs ∧ (∀ u, s.live u → t.lists u = s.lists u ∧ t.dicts u = s.dicts u) ∧ t.left + runCost shared bad = s.left := by
  obtain ⟨fd, fn, glo, bui, usual, slots, code⟩ := M.run_
  refine makes_call R fn usual (by omega) fun fr no fc fg fb => ?_
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, ns, nf, na, nb, ng, nr, na', l0, l1, l2, l3, l4, s0, s1, s2, s3, s4, code⟩ := code
  rw [fc, code]
  obtain ⟨qD, rec, owner⟩ := M.new_
  have taken : Waits := R.taken
  have written (d) : Depths d := ⟨fun w => (R.written d w).1, fun w => (R.written d w).2⟩
  have on (σ) : opened F fr σ fr ≠ none := Any.on_ F fr σ
  have globals := fg.trans glo
  have builtins := fb.trans bui
  let P (s : Stock) := Any.Told A s (opened F fr s.vars) (d0 + 1)
  have runner : Any.Runner python shop fr P T (fun _ => True) (fun _ => True) c ci.init ci.new_ f ve qD gate mix error := {
    size := by rw [R.size, fc, slots]
    news := Any.held_news R (G := fun σ => opened F fr σ)
    locals := fun s => Any.held_locals R (s := s)
    fits := fun _ _ => trivial
    calls := fun s => Any.held_calls R (on _)
    shows := fun s => Any.held_shows R
    puts := ⟨fun _ => trivial, fun _ _ => trivial⟩
    classes := fun s => Any.held_classes R M.class_ M.simple rec owner
    gate_ := fun s => Any.held_named R globals builtins M.gate_
    mixed_ := fun s => Any.held_named R globals builtins M.mix_
    value_ := fun s => Any.held_named R globals builtins M.error_
    handles := fun s e more new => Any.held_handles R more mild new
    forget := fun s x a w new h => Any.held_unsaid R new h }
  have fills : Fills P c ci.init calls noted cell fail bad := by
    obtain ⟨fd, fn, a, b, us, sl, q, p1, p2, p3, p4, q1, q2, q3, q4, q5, q6, self, nc, nf, lines, susp, code⟩ := M.init_
    refine fills_call (q := q) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) (q1 := q1) (q2 := q2) (q3 := q3) (q4 := q4) (q5 := q5) (q6 := q6) (self := self) (nc := nc) (nf := nf) (lines := lines) (susp := susp) (T := T) (Easy := Easy) (Fit' := fun _ => True) M.names (fun _ => trivial) trivial trivial trivial taken (written (d0 + 1)) fun s d a' ld _ w hw => ?_
    obtain ⟨b, eq, fr, S, Q, h⟩ := Any.held_inits R (code := (· = fd.code.body)) (x := .list a') (y := .bool bad) (p := .unbound) M.class_ M.simple ld ⟨fd, fn, a, b, us, sl, rfl⟩ (by omega) (fresh calls noted cell fail a' bad) w hw
    rw [eq, code] at h; exact ⟨fr, S, Q, inits_iff.2 h⟩
  have mixing : Mixing P c f calls noted cell fail bad ve args (.str ka (h := ha)) (.str kb (h := hb)) := mixed_told R M (by omega) mild raises
  exact run_ends (runner_iff.2 runner) (s := { s with vars := Vars.of #[.bool shared, .bool bad] }) M.keys fills mixing rfl enough

/-- `run_call` where `value` raises `ValueError(v)`, `v` a constant: nothing is asked of `raise`, only what the class is (`Facts.Keeps`). -/
theorem run_call_error {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (R : Runtime X T Easy A) {gl bu r f wf g c ve : U} {v : Value} {p p' : Nat} {ci : ClassFacts}
    {gate mix error wn len app n calls noted cell fail : Nm} {ka kb : String} {ha : Plain ka} {hb : Plain kb}
    (M : Module X gl bu r f wf g c ve ci gate mix error wn len app n calls noted cell fail ka kb ha hb (.call p (.glob error p') #[.const v])) (keeps : X.Keeps ve) (mild : X.mild ve) {s : Stock}
    {F : Frame → Option Vars} {d0 : Nat} (room : d0 + 2 < X.limit) (shared bad : Bool) (enough : runCost shared bad ≤ s.left) :
    Makes (fun s => Any.Told A s F d0) s (callFunc r #[.bool shared, .bool bad] #[]) fun v t => ∃ a b d, (¬s.live a ∧ ¬s.live d ∧ if shared then b = a else b ≠ a ∧ ¬s.live b) ∧
      v = .tuple #[if bad then .none else .tuple #[.int (if shared then 3 else 1), .bool shared], .bool bad, .list a, .list b] ∧
      t.lists a = #[.int 1, .int 12, .int 7] ∧ t.lists b = (if shared then #[.int 1, .int 12, .int 7] else #[.int 1]) ∧
      t.dicts d = counted (fresh calls noted cell fail a bad) calls noted 0 #[.int 1, .int 12] ∧ t.excs = s.excs ∧ (∀ u, s.live u → t.lists u = s.lists u ∧ t.dicts u = s.dicts u) ∧ t.left + runCost shared bad = s.left :=
  run_call R M room shared bad enough mild fun _ => raising_of R keeps M.error_ p p' v

-- ------------------------------------------------------------
-- Lists that hold lists
-- ------------------------------------------------------------

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (R : Runtime X T Easy A) {s : Stock} {F : Frame → Option Vars} {d0 : Nat}
include R
/-- What `left_right` and `row_append` ask, of the lists that live. -/
theorem told_rows {fr : Frame} {σ : Vars} {rows : U} (var : σ 0 = .list rows) (size : 0 < fr.code.info.slotNames.size) :
    Held fr rows (fun _ => True) (fun h => Any.Told A { s with lists := h } (opened F fr σ) d0) s.isList :=
  held_iff.2 {
    grows := fun h r is => Any.held_grows R (s := { s with lists := h }) (Any.on_ F fr σ) is
    holds := fun h r w is ⟨_, a, _⟩ => R.holds _ r w is a
    holds_keeps := fun h r => Any.held_keeps (s := { s with lists := h }) fun L => R.holds_keeps L r
    var := fun h w q => ((Any.held_locals R (s := { s with lists := h }) (F := F) (fr := fr)).read σ 0 w (by rw [R.size]; exact size) q).trans var
    var_keeps := fun h => (Any.held_locals R (s := { s with lists := h }) (F := F) (fr := fr)).read_keeps σ 0 }

/-- What `makes_twice` and `makes_apart` ask, in a frame that runs: `[[]] * 2` makes a list that holds one new list twice. -/
theorem told_twice {fr : Frame} (on : F fr ≠ none) {p : Nat} (more : 3 ≤ s.left) : Makes (fun s => Any.Told A s F d0) s (quick evalB fr (.bin p .mult (.list #[.list #[]]) (.const (.int 2)))) fun v s' =>
    ∃ r m a, v = .list r ∧ ¬s.live r ∧ ¬s.live a ∧ ¬s.live m ∧ r ≠ a ∧ s' = ((s.list a #[]).list m #[.list a]).list r #[.list a, .list a] :=
  makes_twice (news_iff.2 (Any.held_news R (G := fun _ => F))) more (fun _ => calls_iff.2 (Any.held_calls R on)) (fun _ _ w ⟨_, a, _⟩ is => R.holds _ _ w is a)
    fun _ _ => Any.held_keeps fun L => R.holds_keeps L _

/-- **`def f(rows): rows[i].append(v); return rows[j]`, called**, with no hypothesis on a frame: the list `rows`, `a` and what they hold live; the call gives the list `b`, and the lists hold
`s.lists.grow a v`. -/
theorem left_right_call {r rows a b : U} {fd : FuncData} {i j : Int} {k k' p1 p2 p3 p4 q1 q2 : Nat} {nr : String} {n : Nm} {v : Value} {lines : Array Nat} {susp : Bool} (fn : X.funcs r = some fd)
    (usual : Usual fd.code.info 1) (slots : 0 < fd.code.info.slotNames.size) (room : d0 < X.limit)
    (code : fd.code.body = .mk #[.expr (.meth p1 p2 (.sub p3 (.loc 0 nr q1) (.const (.int i))) n #[.const v]), .ret (.sub p4 (.loc 0 nr q2) (.const (.int j)))] lines susp)
    (name : n.h = appendH) (at_ : spot i (s.lists rows).size = some k) (there : (s.lists rows)[k]? = some (.list a)) (at' : spot j (s.lists rows).size = some k')
    (there' : (s.lists rows)[k']? = some (.list b)) (apart : rows ≠ a) (short : (s.lists a).size < 0x20000) (kr : s.isList rows) (ka : s.isList a) :
    Makes (fun s => Any.Told A s F d0) s (callFunc r #[.list rows] #[]) fun x t => x = .list b ∧ t = { s with vars := Vars.of #[.list rows], lists := s.lists.grow a v } := by
  refine makes_call R fn usual room fun fr _ fc _ _ => ?_
  intro w hw
  rw [fc, code]
  obtain ⟨u, run, pu⟩ := left_right (told_rows R (s := { s with vars := Vars.of #[.list rows] }) (F := F) (d0 := d0 + 1) (fr := fr) (σ := Vars.of #[.list rows]) rfl (by rw [fc]; exact slots)) name at_ there at' there' apart short
    trivial kr ka (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) (q1 := q1) (q2 := q2) (nr := nr) (lines := lines) (susp := susp) w hw
  exact ⟨_, _, u, run, ⟨rfl, rfl⟩, pu⟩
end

-- ------------------------------------------------------------
-- The laws hold together
-- ------------------------------------------------------------

namespace Model
/-- A world: what the lists, the dicts and the variables of the frames are, how many cells and frames were made, the depth, the exception that waits, the
arguments of the exceptions, and how many objects were counted. -/
structure Store where
  lists : Heap
  cells : U → Dict
  vars : Frame → Vars
  made : Nat
  frames : Nat
  depth : Nat
  pending : Value
  excs : U → Option (Array Value)
  ticks : Nat := 0

namespace Store
noncomputable def cell (w : Store) (r : U) (d : Dict) : Store := { w with cells := under w.cells r d }
noncomputable def var (w : Store) (fr : Frame) (σ : Vars) : Store := by classical exact { w with vars := fun f => if f = fr then σ else w.vars f }
end Store

open Classical in
noncomputable def storage : Memory Store U where
  find := machine.find
  push := Dict.push
  set d i v := { d with vals := d.vals.set! i v }
  erase := Dict.eraseAt
  read r w := (w.cells r, w)
  modify r f w := w.cell r (f (w.cells r))
  loop r _ k w := some (place (w.cells r) k, w)
  room r w := if (w.cells r).vals.size < 0x20000 then some w else none
  has r i v w := (decide (i < (w.cells r).vals.size ∧ (w.cells r).vals[i]! = v), w)
  order w := (true, w)
  letGo v w := match v with | .obj .. => { w with cells := fun _ => Dict.empty } | _ => w
  wait e w := { w with pending := e }
  take w := (w.pending, { w with pending := .none })

open Classical in
/-- A machine that finds what `X` says. The frame that a call opens has a number, the count of the frames, so it is none of those before. A variable whose value is no light one is not written over
in peace: every list is emptied then, as a finalizer may. A frame that ends has no variables left.
**What `raise` has makes a new exception each time**, an instance of `ve` in two cells that are taken from `names`, and those made earlier keep their arguments.
**It counts as the interpreter does**: from the 1024th object on, `attending`. -/
noncomputable def running (X : Facts) (names : Nat → U) (ve : U) (args : Array Value) : Machine Store Frame U where
  mem := storage
  attending w := (decide (1024 ≤ w.ticks), w)
  tracing w := (false, w)
  stackLow w := (false, w)
  listOpen w := (false, w)
  hailed w := (false, w)
  frameObj _ w := (false, w)
  setPos _ w := w
  getPos w := (0, w)
  args _ _ w := (#[], w)
  get f i w := (w.vars f i, w)
  set f i v w := if light (w.vars f i) then w.var f ((w.vars f).set i v) else { w with lists := fun _ => #[] }
  setInt f i n w := if number (w.vars f i) then (true, w.var f ((w.vars f).set i (.int n))) else (false, w)
  rdList r w := (w.lists r, w)
  push r v w := if (w.lists r).size < 0x20000 then some { w with lists := w.lists.grow r v } else none
  glob f n w := ((X.names f.globals n).getD .unbound, w)
  built f n w := ((X.names f.builtins n).getD .unbound, w)
  rdFn r w := ((X.records r).getD { fn := fun _ _ => pure .none }, w)
  is a b w := (decide (a = b), w)
  refusal w := (none, w)
  hook w := (callFunc, w)
  isProp := (exactly · propT)
  rdProp r w := ((X.props r).getD {}, w)
  noAttr _ w := (false, w)
  caught _ _ w := { w with ticks := w.ticks + 1 }
  context _ _ w := w
  handled w := (.none, w)
  eval _ _ w := some (.obj (.cls ve) (names w.made) (.exc (names (w.made + 1))), { w with made := w.made + 2, ticks := w.ticks + 1, excs := under w.excs (names (w.made + 1)) (some args) })
  toExc v w := some (v, w)
  usual _ _ w := (true, w)
  opened r a w := match X.funcs r with
    | some fd =>
      let fr : Frame := { locals := Classical.choice inferInstance, globals := fd.globals, ns := none, code := fd.code, builtins := fd.builtins, callPos := w.frames }
      (fr, { w.var fr (Vars.of a) with frames := w.frames + 1 })
    | none => (Classical.choice inferInstance, w)
  deep w := (w.depth, w)
  limit w := (X.limit, w)
  deepen d w := { w with depth := d }
  depth d w := { w with depth := d }
  enter _ w := w
  leave _ w := w
  drop f w := w.var f fun _ => .unbound
  back _ w := w
  callPos _ w := w
  goOn w := w
  traceErr w := (none, w)
  body f := f.code.body
  size f := f.code.info.slotNames.size

open Classical in
/-- The instance whose attributes are in the cell `d`. -/
noncomputable def member (X : Facts) (c d : U) (_ : Value) : Instance Store where
  kind w := (((X.classes c).map (·.kind)).getD 0, w)
  sought n w := (((X.classes c).bind (·.has n)).getD .unbound, w)
  own n w := ((look (pairs (w.cells d)) (key n)).getD .unbound, w)
  find n w := ((look (pairs (w.cells d)) (key n)).getD .unbound, w)
  next e n w := (decide (place e (key n) = none ∧ e.vals.size < e.ks.size ∧ e.ks[e.vals.size]! = key n), w)
  put n v w := match place (w.cells d) (key n) with
    | some i => ((0 : USize) - 3, w.cell d { w.cells d with vals := (w.cells d).vals.set! i v })
    | none => (Dict.nowhere, w)
  more w := w
  held _ w := w

/-- New cells are taken from `names`, in turn. -/
noncomputable def makes (X : Facts) (names : Nat → U) : Shop Store where
  tick w := { w with ticks := w.ticks + 1 }
  cell a w := (names w.made, { w with made := w.made + 1, lists := w.lists.at (names w.made) a })
  cellD d w := (names w.made, { w.cell (names w.made) d with made := w.made + 1 })
  cellE a w := (names w.made, { w with made := w.made + 1, excs := under w.excs (names w.made) (some a) })
  begin_ _ _ w := (.empty, w)
  finish _ _ _ := id
  more _ := id
  held _ := id
  next _ _ _ w := (false, w)
  find d v w := some (place d v, w)
  hook w := (callAny, w)
  cls _ w := ({ name := "", bases := #[], mro := #[], ns := names 0, mcls := .unbound }, w)
  new_ c w := ((X.classes c).map fun ci => .bi "__new__" 0 ci.new_, w)
  init_ c w := ((X.classes c).map fun ci => if ci.keeps then .bi "__init__" 2 ci.init else .func ci.init, w)
  first _ w := (true, w)
  isObject c := isCls c objectT
  isType _ := false
  enter _ := id
  leave _ := id
  letGo _ := id
  call _ _ _ := none

/-- `L` tells the truth of `w`: every told frame has a number that was given, every told cell a name that was given, the tables of the dicts are right, and the told exceptions have the arguments
that are told, and so many objects can be made before the 1024th. -/
def Tells (names : Nat → U) (L : Life) (w : Store) : Prop := (w.lists = L.lists ∧ (∀ u, L.isDict u → w.cells u = L.cells u) ∧ w.depth = L.depth ∧ L.left + w.ticks < 1024) ∧ (∀ fr σ, L.frames fr = some σ → w.vars fr = σ ∧ fr.callPos < w.frames) ∧
  (∀ u, L.isLive u → ∃ i, i < w.made ∧ u = names i) ∧ (∀ u, L.isDict u → Right (L.cells u)) ∧ ∀ u a, L.excs u = some a → w.excs u = some a

/-- **All the laws of `Runtime` hold together**, whatever the facts are, if there are cells enough (`names`, all different: the kernel knows of `U` only that it is not empty). -/
theorem runtime (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) :
    Any.Runtime (running X names ve args) (makes X names) (member X) (fun _ _ w => (false, w)) (fun _ => id) X Right Easy (Tells names) := by
  classical
  have b0 := laws 0 id fun _ => Dict.empty
  have empty_ : Right .empty := ⟨cols_empty.1, by simp [Dict.empty], rfl⟩
  have tables : Any.Tables (running X names ve args) Right fun _ => True := ⟨b0.small, b0.find, b0.push, b0.set, b0.erase⟩
  have still (fr L) : Any.Still (running X names ve args) fr (Tells names L) := ⟨fun w h => decide_eq_false (by have := h.1.2.2.2; omega), fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h⟩
  have calls (fr L) : Any.Calls (running X names ve args) fr (Tells names L) := ⟨still _ _, fun _ _ _ _ => rfl, fun _ _ _ h => h, fun _ _ => rfl, fun _ h => h⟩
  have tick (L : Life) (w) (more : 0 < L.left) (h : Tells names L w) : Tells names (L.less 1) { w with ticks := w.ticks + 1 } :=
    ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by have := h.1.2.2.2; show L.left - 1 + (w.ticks + 1) < 1024; omega⟩, h.2⟩
  have wait (L : Life) (e : Value) : Stays (Tells names L) (storage.wait e) := fun _ h => h
  have take (L : Life) : Stays (Tells names L) (Step.next storage.take) := fun _ h => h
  have free (L : Life) (w) (h : Tells names L w) : ¬L.isLive (names w.made) := fun q => by
    obtain ⟨i, lt, e⟩ := h.2.2.1 _ q; have := apart _ _ e; omega
  -- a write in a dict that is told
  have write (L : Life) (r : U) (e f : Dict) (w) (h : Tells names (L.cell r e) w) (t : Right f) : Tells names (L.cell r f) (w.cell r f) := by
    obtain ⟨⟨a, b, c⟩, d, g, i, q⟩ := h
    refine ⟨⟨a, fun u hu => ?_, c⟩, d, g, fun u hu => ?_, q⟩
    · by_cases q : u = r
      · subst q; simp only [Store.cell, Life.cell, under_same]
      · have := b u hu; simp only [Store.cell, Life.cell, under_other _ _ q] at this ⊢; exact this
    by_cases q : u = r
    · subst q; simp only [Life.cell, under_same]; exact t
    · have := i u hu; simp only [Life.cell, under_other _ _ q] at this ⊢; exact this
  have there (L : Life) (r : U) (is : L.isDict r) (e : Dict) (w) (h : Tells names (L.cell r e) w) : w.cells r = e := by rw [h.1.2.1 r is]; simp only [Life.cell, under_same]
  have right (L : Life) (r : U) (is : L.isDict r) (e : Dict) (w) (h : Tells names (L.cell r e) w) : Right e := by have := h.2.2.2.1 r is; simpa only [Life.cell, under_same] using this
  have dicts (L : Life) (r : U) (is : L.isDict r) : Laws storage r Right (fun _ => True) Easy fun e => Tells names (L.cell r e) := {
    small := b0.small, find := b0.find, push := b0.push, set := b0.set, erase := b0.erase, easy := trivial
    right := right L r is
    reads := there L r is
    reads_keeps := fun _ _ h => h
    write := fun e f w h t => by have q := there L r is e w h; show Tells names _ (w.cell r (f (w.cells r))); rw [q]; exact write L r e _ w h t
    odd := fun e v _ _ _ w h => ⟨w, by simp [storage, there L r is e w h], h⟩
    room := fun e s w h => ⟨w, by simp only [storage, there L r is e w h]; rw [ite_eq_left (by omega)], h⟩
    has := fun e j v w h _ q => by simp only [storage, decide_eq_true_eq, there L r is e w h] at q; exact q.2
    has_keeps := fun _ _ _ _ h => h
    order_keeps := fun _ _ h => h
    let_go := fun e v z w h => by
      simp only [storage]; split
      · exact z.elim
      · exact h }
  exact {
    body := fun _ => rfl
    size := fun _ => rfl
    calls := fun _ _ _ => calls _ _
    quiet_keeps := fun _ _ h => h
    untraced_keeps := fun _ _ h => h
    usual := fun _ _ _ _ _ _ _ _ => rfl
    usual_keeps := fun _ _ _ _ h => h
    open_ := fun L r fd args w fn _ h => by
      simp only [running, fn]
      let fr : Frame := { locals := Classical.choice inferInstance, globals := fd.globals, ns := none, code := fd.code, builtins := fd.builtins, callPos := w.frames }
      have new : L.frames fr = none := by
        cases q : L.frames fr with
        | none => rfl
        | some σ => exact absurd (h.2.1 fr σ q).2 (Nat.lt_irrefl _)
      refine ⟨new, trivial, trivial, trivial, h.1, fun g σ q => ?_, h.2.2⟩
      show (if g = fr then Vars.of args else w.vars g) = σ ∧ g.callPos < w.frames + 1
      by_cases e : g = fr
      · subst e
        have : opened L.frames fr (Vars.of args) fr = some σ := q
        rw [opened_same] at this; injection this with this
        exact ⟨by rw [ite_eq_left rfl]; exact this, Nat.lt_succ_self _⟩
      · have : opened L.frames fr (Vars.of args) g = some σ := q
        rw [opened_other _ _ e] at this
        exact ⟨by rw [ite_eq_right e]; exact (h.2.1 g σ this).1, Nat.lt_succ_of_lt (h.2.1 g σ this).2⟩
    enter := fun _ _ _ h => h
    forget := fun L fr w h => ⟨h.1, fun g σ q => by
      by_cases e : g = fr
      · subst e; simp [closed] at q
      · exact h.2.1 g σ (by simpa [closed, e] using q), h.2.2⟩
    leaves := fun L fr no => ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun w h => ⟨h.1, fun g σ q => by
      have ne : g ≠ fr := fun e => by rw [e, no] at q; cases q
      exact ⟨by show (if g = fr then _ else w.vars g) = σ; rw [ite_eq_right ne]; exact (h.2.1 g σ q).1, (h.2.1 g σ q).2⟩, h.2.2⟩, fun _ h => h, fun _ h => h, fun _ h => h, wait L⟩
    thrown := fun _ _ _ h => h
    alone := fun _ _ _ => rfl
    deep := fun _ _ h => h.1.2.2.1
    deep_keeps := fun _ _ h => h
    limit := fun _ _ _ => rfl
    limit_keeps := fun _ _ h => h
    deepen := fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1, rfl, h.1.2.2.2⟩, h.2⟩
    depth := fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1, rfl, h.1.2.2.2⟩, h.2⟩
    written := fun _ _ => ⟨rfl, rfl⟩
    locals := fun L fr on => by
      have var (σ τ : Vars) (w) (h : Tells names (L.frame fr σ) w) : Tells names (L.frame fr τ) (w.var fr τ) := ⟨h.1, fun g ρ q => by
        show (if g = fr then τ else w.vars g) = ρ ∧ _
        by_cases e : g = fr
        · subst e
          have : opened L.frames g τ g = some ρ := q
          rw [opened_same] at this; injection this with this
          exact ⟨by rw [ite_eq_left rfl]; exact this, (h.2.1 g σ (opened_same ..)).2⟩
        · have : opened L.frames fr τ g = some ρ := q
          rw [opened_other _ _ e] at this
          have := h.2.1 g ρ (by show opened L.frames fr σ g = _; rw [opened_other _ _ e]; exact this)
          exact ⟨by rw [ite_eq_right e]; exact this.1, this.2⟩, h.2.2⟩
      have is (σ : Vars) (w) (h : Tells names (L.frame fr σ) w) : w.vars fr = σ := (h.2.1 fr σ (opened_same ..)).1
      exact {
        still := fun _ => still _ _
        place := fun _ _ h => h
        read := fun σ j w _ h => congrFun (is σ w h) j
        read_keeps := fun _ _ _ h => h
        put := fun σ j v w _ old _ h => by
          simp only [running, is σ w h, old, ↓reduceIte]; exact var σ _ w h
        int := fun σ j n w _ _ h => by
          simp only [running, is σ w h]
          by_cases q : number (σ j) = true
          · simp only [q, ↓reduceIte]; exact var σ _ w h
          · simp only [q, Bool.false_eq_true, ↓reduceIte]; exact h }
    glob := fun _ _ _ _ _ f _ => by simp [running, f]
    glob_keeps := fun _ _ _ _ h => h
    built := fun _ _ _ _ _ f _ => by simp [running, f]
    built_keeps := fun _ _ _ _ h => h
    record := fun _ _ _ _ f _ => by simp [running, f]
    record_keeps := fun _ _ _ h => h
    grows := fun L fr r _ _ => {
      still := fun _ => still _ _
      closed := fun _ _ _ => rfl
      closed_keeps := fun _ _ h => h
      calm := fun _ _ _ => rfl
      calm_keeps := fun _ _ h => h
      let_go := fun _ _ h => h
      push := fun l v w small _ h => by
        have at_ : w.lists r = l := by rw [h.1.1]; exact Heap.at_same ..
        refine ⟨{ w with lists := w.lists.grow r v }, by simp only [running, at_, ite_eq_left small], ⟨?_, h.1.2⟩, h.2⟩
        show w.lists.grow r v = L.lists.at r (l.push v)
        rw [Heap.grow, at_, h.1.1]; exact Heap.at_at .. }
    holds := fun _ r _ _ h => congrFun h.1.1 r
    holds_keeps := fun _ _ _ h => h
    same := fun _ _ _ _ _ => by simp [running]
    same_keeps := fun _ _ _ _ h => h
    tick := tick
    less := fun L n w h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by have := h.1.2.2.2; show L.left - n + w.ticks < 1024; omega⟩, h.2⟩
    list_new := fun L _ w h => free L w h
    list_ := fun L a w h => ⟨⟨by show w.lists.at _ _ = _; rw [h.1.1]; rfl, h.1.2⟩, h.2.1, fun u q => by
      rcases q with (q | rfl) | q
      · obtain ⟨j, lt, e⟩ := h.2.2.1 u (.inl q); exact ⟨j, Nat.lt_succ_of_lt lt, e⟩
      · exact ⟨_, Nat.lt_succ_self _, rfl⟩
      · obtain ⟨j, lt, e⟩ := h.2.2.1 u (.inr q); exact ⟨j, Nat.lt_succ_of_lt lt, e⟩, h.2.2.2⟩
    dict_new := fun L _ w h _ => free L w h
    dict_ := fun L d w h t => ⟨⟨h.1.1, fun u q => by
        by_cases e : u = names w.made
        · subst e; simp only [Life.cell, makes, Store.cell, under_same]
        · simp only [Life.cell, makes, Store.cell, under_other _ _ e]; exact h.1.2.1 u (q.resolve_right e), h.1.2.2⟩, h.2.1, fun u q => by
      rcases q with q | (q | rfl) | q
      · obtain ⟨j, lt, e⟩ := h.2.2.1 u (.inl q); exact ⟨j, Nat.lt_succ_of_lt lt, e⟩
      · obtain ⟨j, lt, e⟩ := h.2.2.1 u (.inr (.inl q)); exact ⟨j, Nat.lt_succ_of_lt lt, e⟩
      · exact ⟨_, Nat.lt_succ_self _, rfl⟩
      · obtain ⟨j, lt, e⟩ := h.2.2.1 u (.inr (.inr q)); exact ⟨j, Nat.lt_succ_of_lt lt, e⟩, fun u q => by
      by_cases e : u = names w.made
      · subst e; simp only [Life.cell, makes, under_same]; exact t
      · simp only [Life.cell, makes, under_other _ _ e]; exact h.2.2.2.1 u (q.resolve_right e), h.2.2.2.2⟩
    exc_new := fun L _ w h => free L w h
    exc_ := fun L a w h => ⟨h.1, h.2.1, fun u q => by
      rcases (L.live_exc ..).1 q with q | rfl
      · obtain ⟨j, lt, e⟩ := h.2.2.1 u q; exact ⟨j, Nat.lt_succ_of_lt lt, e⟩
      · exact ⟨_, Nat.lt_succ_self _, rfl⟩, h.2.2.2.1, fun u b q => by
      by_cases e : u = names w.made
      · subst e; exact (under_same ..).trans ((under_same ..).symm.trans q)
      · exact (under_other _ _ e).trans (h.2.2.2.2 u b ((under_other _ _ e).symm.trans q))⟩
    aside := fun L d w h => ⟨⟨h.1.1, fun u q => by
      have e : u ≠ names w.made := fun e => free L w h (by rw [← e]; exact .inr (.inl q))
      simp only [Step.next, makes, Store.cell, under_other _ _ e]; exact h.1.2.1 u q, h.1.2.2⟩, h.2.1, fun u q => (h.2.2.1 u q).imp fun _ z => ⟨Nat.lt_succ_of_lt z.1, z.2⟩, h.2.2.2⟩
    tables := tables
    bare := fun _ t => t.2.2
    dicts := dicts
    easy := fun v h => by cases v <;> first | trivial | cases h
    adds := fun L c d p ci cls simple is => {
      dict := dicts L d is
      kind := ⟨ci.kind, simple.1, simple.2.1, simple.2.2.1, fun _ _ _ => by simp [member, cls]⟩
      kind_keeps := fun _ _ h => h
      bare := fun _ n _ h _ => by simp [member, cls, h.2]
      bare_keeps := fun _ _ _ h => h
      own := fun e n v w _ h _ l => .inl (by simp [member, there L d is e w h, l])
      own_keeps := fun _ _ _ h => h
      here := fun _ t => t.2.2
      find := fun e n v w _ h _ l => by simp [member, there L d is e w h, l]
      find_keeps := fun _ _ _ h => h
      next := fun _ _ _ _ _ _ q => by simp [member, q]
      next_keeps := fun _ _ _ h => h
      put := fun e n j v w _ h _ at_ _ is' _ => by
        have q := there L d is e w h
        simp only [member, q, at_]
        have t := right L d is e w h
        exact .inl ⟨trivial, write L d e _ w h ⟨(set_pairs _ t.1 _ v j at_ is').2, by simpa using t.2⟩⟩
      more_keeps := fun _ _ h => h
      held_keeps := fun _ _ _ h => h
      hash := fun _ h => h.1
      name := fun _ _ => trivial
      fill := fun e n v w _ h _ _ next is' _ small => by
        simp only [member, decide_eq_true_eq] at next
        exact fill_right (right L d is e w h) next.2 is' small
      none_ := fun e n v w _ h _ pl => by simp [member, there L d is e w h, pl]
      none_keeps := fun e n v _ pl w h => by simpa [member, there L d is e w h, pl] using h
      learn_keeps := fun _ _ h => h
      share_keeps := fun _ _ h => h }
    shows := fun _ => ⟨tables, fun _ _ _ _ => empty_, fun _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ _ w h => ⟨w, rfl, h⟩⟩
    classes := fun _ c ci qD cls simple rec owner => ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, empty_⟩, fun _ h => h, fun _ _ => by simp [makes, cls], fun _ h => h,
      fun _ _ => by simp [makes, cls, simple.2.2.2.2], fun _ h => h, fun _ _ => by simp [running, rec], fun _ h => h, owner, rfl⟩
    keeping := fun _ c ci qD gD cls keeps rec rec' arg owner others => ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, empty_⟩, fun _ h => h, fun _ _ => by simp [makes, cls], fun _ h => h,
      fun _ _ => by simp [makes, cls, keeps], fun _ h => h, fun _ _ => by simp [running, rec], fun _ h => h, fun _ _ => by simp [running, rec'], fun _ h => h, fun _ _ => rfl, fun _ h => h, arg, owner, others⟩
    kind := fun _ _ _ _ _ _ cls _ => by simp [member, cls]
    kind_keeps := fun _ _ _ _ _ h => h
    sought := fun _ _ _ _ _ _ _ _ cls has _ => by simp [member, cls, has]
    sought_keeps := fun _ _ _ _ _ _ h => h
    own := fun _ _ d _ _ _ is no h => by simp [member, h.1.2.1 d is, no]
    own_keeps := fun _ _ _ _ _ _ h => h
    prop := fun _ _ _ _ f _ => by simp [running, f]
    prop_keeps := fun _ _ _ h => h
    hands := fun _ => ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ h => h⟩
    taken := fun _ _ => rfl
    unwinds := fun L _ _ _ more _ _ => ⟨take L, fun w h => tick L w more h⟩
    through := fun L _ e _ _ => ⟨take L, fun _ _ => rfl, fun _ h => h, wait L e⟩
    linked := fun _ _ _ _ _ _ _ h => h
    is_exc := fun _ _ _ w _ _ h => ⟨w, rfl, h⟩
    handles := fun L _ _ _ more _ _ => ⟨⟨take L, fun w h => tick L w more h⟩, fun _ h => h, fun _ _ h => h, fun _ h => h⟩
    unsaid := fun L x a w no h => ⟨h.1, h.2.1, fun u q => h.2.2.1 u ((L.live_exc ..).2 (.inl q)), h.2.2.2.1, fun u b q => h.2.2.2.2 u b (by
      show under L.excs x (some a) u = _; rw [under_other _ _ fun e => no (.inr (.inr (by rw [← e, q]; nofun)))]; exact q)⟩
    handled := fun _ _ h => h }

/-- In this machine `raise` does what `Raising` says, **each time with another exception**. -/
theorem raising (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve gl bu : U) (args : Array Value) (ex : LeanPython.VM.E) :
    Any.Raising (running X names ve args) (Tells names) gl bu ex ve args := by
  rintro s F d fr - - - more w ⟨c, h, o⟩
  have dead (n : Nat) : ¬s.live (names (w.made + n)) := fun q => by obtain ⟨i, lt, e⟩ := h.2.2.1 _ q; have := apart _ _ e; omega
  refine ⟨_, _, rfl, names w.made, names (w.made + 1), rfl, dead 0, dead 1, c, ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by have := h.1.2.2.2; show s.left - 1 + (w.ticks + 1) < 1024; simp only at this; omega⟩, h.2.1, fun u q => ?_, h.2.2.2.1, fun u b q => ?_⟩, o⟩
  · rcases (s.live_exc ..).1 q with q | rfl
    · obtain ⟨i, lt, e⟩ := h.2.2.1 u q; exact ⟨i, Nat.lt_add_right 2 lt, e⟩
    · exact ⟨_, Nat.lt_succ_self _, rfl⟩
  · by_cases e : u = names (w.made + 1)
    · subst e; exact (under_same ..).trans ((under_same ..).symm.trans q)
    · exact (under_other _ _ e).trans (h.2.2.2.2 u b ((under_other _ _ e).symm.trans q))
/-- **The law that these theorems asked before is false there**: wherever something is told of a world, no value `v` is the one that `raise` gets in every world of which the same is told. A cell may have
been made that nothing speaks of, and the next one is another. -/
theorem old_refused (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) (fr : Frame) (ex : LeanPython.VM.E) (s : Stock) (F : Frame → Option Vars) (d : Nat)
    (w : Store) (h : Any.Told (Tells names) s F d w) : ¬∃ v, ∀ w, Any.Told (Tells names) s F d w → ∃ t, (running X names ve args).eval fr ex w = some (v, t) := by
  rintro ⟨v, all⟩
  obtain ⟨c, q, o⟩ := h
  obtain ⟨_, e0⟩ := all w ⟨c, q, o⟩
  obtain ⟨_, e1⟩ := all { w with made := w.made + 1 } ⟨c, ⟨q.1, q.2.1, fun u l => (q.2.2.1 u l).imp fun _ z => ⟨Nat.lt_succ_of_lt z.1, z.2⟩, q.2.2.2⟩, o⟩
  simp only [running, Option.some.injEq, Prod.mk.injEq] at e0 e1
  have same := e0.1.trans e1.1.symm
  injection same with _ same
  have := apart _ _ same; omega

/-- **So is the pair that they asked before of the count**: `attending` is false wherever something is told, and every operation that makes an object keeps what is told, however many are made. Here, as in the
interpreter, the 1024th object is due, and so no world at all has something told of it. -/
theorem old_quiet_refused (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (A : Life → Store → Prop) (quiet : ∀ L w, A L w → ((running X names ve args).attending w).1 = false)
    (tick : ∀ L, Stays (A L) (makes X names).tick) (L : Life) (w : Store) : ¬A L w := by
  have all (n : Nat) (w : Store) : (Nat.repeat (makes X names).tick n w).ticks = w.ticks + n := by
    induction n with
    | zero => rfl
    | succ n ih => show (Nat.repeat (makes X names).tick n w).ticks + 1 = _; rw [ih]; rfl
  exact never_quiet (fun w => decide (1024 ≤ w.ticks)) (makes X names).tick (fun w => ⟨1024, decide_eq_true (by rw [all]; omega)⟩) (A L) (quiet L) (tick L) w

/-- A function whose body is `b`. -/
def func (gl bu : U) (params slots : Nat) (b : Block) : FuncData :=
  { code := .mk { name := "", qual := "", file := "", npos := params, simple := true, slotNames := Array.replicate slots "" } (.pure b) .none, defaults := #[], caps := #[], globals := gl, attrs := gl
    builtins := bu }
theorem func_is {X : Facts} {gl bu r : U} {params slots : Nat} {b : Block} {code : Block → Prop} (at_ : X.funcs r = some (func gl bu params slots b)) (is : code b) : X.Func gl bu r params slots code :=
  ⟨_, at_, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [func, Code.info], is⟩

open Classical in
/-- **`run_call` can be asked**, of a machine that looks up at the 1024th object and with 1023 to make: there are a module as `Module` says, a machine with all the laws of `Runtime`, a world of it where no list and no dict lives yet and where the caller may be at any
depth, room for the calls, `ve` is as `ValueError`, and `raise` makes a new exception each time. `other`, `object`, `prop`: a class that is `object`, one that is `property`, one that is none of nine others; the kernel knows none. -/
theorem run_model (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (args : Array Value) (object prop : Value) (other : ∀ t ∈ Shortcuts, isCls (.cls (names 10)) t = false)
    (isObj : isCls object objectT = true) (isProp : exactly prop propT = true)
    (exc : LeanPython.VM.E) (d0 : Nat) : ∃ (X : Facts) (r f wf g c ve : U) (ci : ClassFacts) (gate mix error wn len app n calls noted cell fail : Nm),
      Module X (names 0) (names 1) r f wf g c ve ci gate mix error wn len app n calls noted cell fail "a" "b" (by decide) (by decide) exc ∧ d0 + 2 < X.limit ∧ X.mild ve ∧ X.Keeps ve ∧
      ∃ (W : Type) (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (T : Dict → Prop) (Easy : Value → Prop)
        (A : Life → W → Prop) (s : Stock) (w0 : W), Any.Runtime m k i learn share X T Easy A ∧ Any.Raising m A (names 0) (names 1) exc ve args ∧ Any.Told A s (fun _ => none) d0 w0 ∧ s.left = 1023 := by
  have ne {i j : Nat} (h : i ≠ j) : names i ≠ names j := fun e => h (apart i j e)
  let nm := Nm.plain
  let ci : ClassFacts := { kind := 2, has := fun n => some (if n.s = "value" then .obj prop (names 0) (.prop (names 9)) else .unbound), new_ := names 8, init := names 5 }
  let bR : Block := runBody (nm "Gate") (nm "mixed") (nm "ValueError") "a" "b" (by decide) (by decide) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 "" "" "" "" "" "" "" #[] #[] #[] #[] #[] false false false false false
  let bM : Block := mixedBody (nm "weighted") (nm "append") (nm "value") (nm "len") (.str "a" (h := by decide)) (.str "b" (h := by decide)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 "" "" "" "" "" #[] false
  let bS : Block := sumBody (nm "len") 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 "" "" "" #[] #[] #[] false false false
  let bI : Block := initBody (nm "calls") (nm "seen") (nm "cell") (nm "fail") 0 0 0 0 0 0 0 0 0 0 0 "" "" "" #[] false
  let bG : Block := getBody (nm "calls") (nm "seen") (nm "cell") (nm "fail") (nm "len") (nm "append") exc 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 "" #[] #[] #[] false false false
  let X : Facts := {
    funcs := fun u =>
      if u = names 2 then some (func (names 0) (names 1) 2 7 bR)
      else if u = names 3 then some (func (names 0) (names 1) 3 5 bM)
      else if u = names 4 then some (func (names 0) (names 1) 1 3 bS)
      else if u = names 5 then some (func (names 0) (names 1) 3 3 bI)
      else if u = names 6 then some (func (names 0) (names 1) 1 1 bG)
      else none
    names := fun u n => some (if u = names 0 then (if n.s = "Gate" then .cls (names 7) else if n.s = "mixed" then .func (names 3) else if n.s = "weighted" then .func (names 4) else .unbound)
      else if n.s = "ValueError" then .cls (names 10) else if n.s = "len" then .bi "len" 0 (names 11) else .unbound)
    records := fun u => some { fn := fun _ _ => pure .none, one := some (lenOne fun _ _ => pure .none), owner := if u = names 12 then .none else object, keeps := decide (u = names 12) }
    classes := fun u => some (if u = names 10 then { kind := 0, has := fun _ => none, new_ := names 12, init := names 13, keeps := true } else ci)
    props := fun _ => some { get := .func (names 6) }
    limit := d0 + 3
    mild := fun _ => True }
  have key_ {a b : String} (h : a ≠ b) : key (nm a) ≠ key (nm b) := fun e => h ((mkText_inj a b).1 e)
  have hash (a : String) : (nm a).h = hashOf (key (nm a)) := by show hashStr a = hashOf (mkText a); unfold mkText; split <;> rfl
  refine ⟨X, names 2, names 3, names 4, names 6, names 7, names 10, ci, nm "Gate", nm "mixed", nm "ValueError", nm "weighted", nm "len", nm "append", nm "value", nm "calls", nm "seen", nm "cell", nm "fail",
    ?_, by show d0 + 2 < d0 + 3; omega, trivial,
    ⟨_, _, _, rfl, by simp, rfl, rfl, by simp, by simp [isCls], other⟩, Store, running X names (names 10) args, makes X names, member X, _, _, Right, Easy, Tells names, ⟨Vars.of #[], fun _ => #[], fun _ => [], fun _ => False, fun _ => False, fun _ => none, 1023⟩,
    ⟨fun _ => #[], fun _ => .empty, fun _ => Vars.of #[], 0, 0, d0, .none, fun _ => none, 0⟩, runtime names apart X _ args, raising names apart X _ _ _ args exc,
    ⟨fun _ => .empty, ⟨⟨rfl, fun _ _ => rfl, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h), fun _ h => h.elim False.elim (·.elim False.elim fun h => absurd rfl h), fun _ h => h.elim, fun _ _ h => nomatch h⟩, fun _ h => h.elim⟩, rfl⟩
  exact {
    run_ := func_is (b := bR) (by simp [X]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    mixed_ := func_is (b := bM) (by simp [X, ne]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    weighted_ := func_is (b := bS) (by simp [X, ne]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    init_ := func_is (b := bI) (by simp [X, ci, ne]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    getter_ := func_is (b := bG) (by simp [X, ne]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    class_ := by simp [X, ne]
    simple := by have : ci.kind = 2 := rfl; unfold ClassFacts.Simple; rw [this]; exact ⟨by decide, by decide, by decide, by decide, rfl⟩
    new_ := ⟨_, rfl, by simp [ci, ne, isObj]⟩
    property_ := ⟨prop, names 0, names 9, { get := .func (names 6) }, by simp [ci, nm, Nm.plain], rfl, rfl, isProp⟩
    names := {
      calls_ := ⟨hash _, by simp [ci, nm, Nm.plain]⟩, seen_ := ⟨hash _, by simp [ci, nm, Nm.plain]⟩
      cell_ := ⟨hash _, by simp [ci, nm, Nm.plain]⟩, fail_ := ⟨hash _, by simp [ci, nm, Nm.plain]⟩
      once := by simp [key_] }
    other := by simp [key_]
    append_ := rfl
    keys := by rw [Bool.eq_false_iff]; exact fun e => by have := (same_iff rfl rfl).1 e; injection this with this; exact absurd (congrArg Subtype.val this) (by decide)
    gate_ := .inl (by simp [X, nm, Nm.plain])
    mix_ := .inl (by simp [X, nm, Nm.plain])
    error_ := .inr ⟨by simp [X, nm, Nm.plain], by simp [X, nm, Nm.plain, ne]⟩
    weigh_ := .inl (by simp [X, nm, Nm.plain])
    len_ := ⟨"len", names 11, _, _, .inr ⟨by simp [X, nm, Nm.plain], by simp [X, nm, Nm.plain, ne]⟩, rfl, rfl⟩ }
end Model
end LeanPython.VM.Kernel
