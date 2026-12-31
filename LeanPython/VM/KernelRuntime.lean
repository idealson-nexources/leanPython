/- One bundle of laws for all that a program of plain functions rests on: what C does with frames, variables, lists, dicts, new cells, classes and exceptions (`Any.Runtime`), said once, of worlds of
which `Life` tells the content. From it and from what the module holds at the start (`Facts`), the hypotheses on frames of the other files are theorems: `Enters`, `Gated`, `Summed`, `Mixes`,
`Opened`, `Inits`, `Runner`. After `KernelNewModel.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelRows
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

/-- What is told of a world: what the lists hold, what the cells of the dicts hold, which cells are lists and dicts that live, the variables of the frames that run, the depth, the
arguments of the exceptions that live (`none`: nothing is said), how many objects can be made, at least, before the interpreter looks up from the program (`Stock.left`), the exception that is
handled, and other values whose end runs no code (`safe`: the traceback and the context of an exception that is told, while they are moved).
**What is told of a dict, of a list, of a variable is told of values whose end runs no code** (`Facts.quiet`): the laws let no other in. The names of cells and of frames are those of what was made, not
addresses: a cell that ended has not the name of a later one. -/
structure Life where
  lists : Heap
  cells : U → Dict
  isList : U → Prop
  isDict : U → Prop
  excs : U → Option (Array Value)
  frames : Frame → Option Vars
  depth : Nat
  left : Nat
  handled : Value := .none
  safe : Value → Prop := fun _ => False
  /-- A cell that holds a function in Lean, made during the run (`Any.Hosts`), and that function: the last one made, or none. -/
  host : Option (U × NFn) := none
  /-- A cell that holds a program in Lean which has not begun (`Any.Hosts`), and that program. -/
  begun : Option (U × (Frame → VM.M Value)) := none
  /-- The frame that runs, if it is told (`Any.Hosts`). `none`: nothing is said. -/
  now : Option Frame := none

/-- A frame more, or other variables for one that was there; a frame less. -/
noncomputable def opened (F : Frame → Option Vars) (fr : Frame) (σ : Vars) : Frame → Option Vars := by classical exact fun f => if f = fr then some σ else F f
noncomputable def closed (F : Frame → Option Vars) (fr : Frame) : Frame → Option Vars := by classical exact fun f => if f = fr then none else F f
theorem opened_same (F : Frame → Option Vars) (fr : Frame) (σ : Vars) : opened F fr σ fr = some σ := by simp [opened]
theorem opened_other (F : Frame → Option Vars) {fr g : Frame} (σ : Vars) (ne : g ≠ fr) : opened F fr σ g = F g := by simp [opened, ne]
theorem opened_opened (F : Frame → Option Vars) (fr : Frame) (σ τ : Vars) : opened (opened F fr σ) fr τ = opened F fr τ := by funext g; by_cases h : g = fr <;> simp [opened, h]
theorem opened_self {F : Frame → Option Vars} {fr : Frame} {σ : Vars} (is : F fr = some σ) : opened F fr σ = F := by funext g; by_cases h : g = fr <;> simp [opened, h, is]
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
/-- And its attributes, which are the cell `a`. -/
noncomputable def thrown (L : Life) (a : U) (d : Dict) (x : U) (args : Array Value) : Life := { (L.exc x args).cell a d with isDict := fun u => L.isDict u ∨ u = a }
/-- `e` is handled there. -/
def catch_ (L : Life) (e : Value) : Life := { L with handled := e }
/-- And the end of these values runs no code. -/
def save (L : Life) (p : Value → Prop) : Life := { L with safe := fun v => L.safe v ∨ p v }
/-- `e` is an instance of the class `ve`, and what it holds is told: its attributes, and its arguments. -/
def Met (L : Life) (ve : U) (e : Value) : Prop := ∃ a x, e = .obj (.cls ve) a (.exc x) ∧ L.isDict a ∧ L.excs x ≠ none
theorem live_exc (L : Life) (x u : U) (a : Array Value) : (L.exc x a).isLive u ↔ L.isLive u ∨ u = x := by
  simp only [isLive, exc]; by_cases h : u = x <;> simp [under, h]
/-- What `L` tells of dicts and of exceptions, `M` tells too, and the same exception is handled there. -/
def Under (L M : Life) : Prop := (∀ u, L.isDict u → M.isDict u) ∧ (∀ u, L.excs u ≠ none → M.excs u ≠ none) ∧ L.handled = M.handled
theorem Met.under {L M : Life} {ve : U} {e : Value} (h : L.Met ve e) (d : ∀ u, L.isDict u → M.isDict u) (x : ∀ u, L.excs u ≠ none → M.excs u ≠ none) : M.Met ve e :=
  let ⟨a, y, is, ha, hy⟩ := h; ⟨a, y, is, d a ha, x y hy⟩
end Life

/-- **The values whose end runs no code, and that a variable gives back as they are**: numbers, texts, `None`; the lists and the dicts that are told; tuples of such; the instances of the classes
`tame` whose attributes are told; the functions that something else keeps (`kept`). Not `.cell`: `slotGetPrim` reads through it, and gives what the cell holds. Nor what holds what nobody has told: an instance of a class with `__del__`, a weak reference with a
callback, a generator, a file, **a function that the variable alone may hold**: its defaults, what it captures and its attributes end with it (`Model.lone_function_refused`). Nor an exception, which has its own laws: a program that these laws follow does not put one in a variable. -/
inductive Quiet (tame kept isList isDict : U → Prop) : Value → Prop where
  | small {v : Value} : light v = true → Quiet tame kept isList isDict v
  | list {r : U} : isList r → Quiet tame kept isList isDict (.list r)
  | dict {r : U} : isDict r → Quiet tame kept isList isDict (.dict r)
  | tuple {a : Array Value} : (∀ v ∈ a, Quiet tame kept isList isDict v) → Quiet tame kept isList isDict (.tuple a)
  | inst {c d : U} : tame c → isDict d → Quiet tame kept isList isDict (.obj (.cls c) d .unbound)
  | func {r : U} : kept r → Quiet tame kept isList isDict (.func r)
theorem Quiet.not_cell {tame kept l d : U → Prop} {u : U} : ¬Quiet tame kept l d (.cell u) := by rintro (h | _); cases h
/-- More cells that are told, more such values. -/
theorem Quiet.mono {tame kept l d l' d' : U → Prop} (hl : ∀ u, l u → l' u) (hd : ∀ u, d u → d' u) {v : Value} (h : Quiet tame kept l d v) : Quiet tame kept l' d' v := by
  induction h with
  | small h => exact .small h
  | list h => exact .list (hl _ h)
  | dict h => exact .dict (hd _ h)
  | tuple _ ih => exact .tuple ih
  | inst t h => exact .inst t (hd _ h)
  | func k => exact .func k
/-- The table of `d` is right, all that it holds is of `Q`, and its keys are texts, numbers: also in the places that no pair has. -/
def Good (T : Dict → Prop) (Q : Value → Prop) (d : Dict) : Prop := T d ∧ (∀ v ∈ d.vals, Q v) ∧ ∀ k ∈ d.ks, light k = true
/-- A value that a dict holds is of a pair, or stands where a key was erased. -/
theorem held_in (d : Dict) (size : d.vals.size ≤ d.ks.size) (v : Value) (m : v ∈ d.vals) : v = .unbound ∨ ∃ k, (k, v) ∈ pairs d := by
  by_cases e : v = .unbound
  · exact .inl e
  · obtain ⟨i, h, is⟩ := Array.getElem_of_mem m
    refine .inr ⟨d.ks[i], List.mem_filter.2 ⟨?_, (there_iff _ v).2 e⟩⟩
    have h1 : i < (d.ks.toList.zip d.vals.toList).length := by simp; omega
    have := List.getElem_mem h1
    rw [List.getElem_zip] at this
    simpa [is] using this
theorem in_held {d : Dict} {k v : Value} (m : (k, v) ∈ pairs d) : v ∈ d.vals := Array.mem_toList_iff.1 (List.of_mem_zip (List.mem_filter.1 m).1).2
theorem light_plain {k : Value} (h : plain k = true) : light k = true := by cases k <;> first | rfl | cases h
theorem good_fill {T : Dict → Prop} {Q : Value → Prop} {d : Dict} {v : Value} (h : Good T Q d) (q : Q v) (t : T (d.fill v)) : Good T Q (d.fill v) :=
  ⟨t, fun x m => (Array.mem_push.1 m).elim (h.2.1 x) fun e => e ▸ q, h.2.2⟩
/-- A machine that writes in dicts as the interpreter does keeps them good, if it keeps their tables. -/
theorem good_tables {W F R : Type} {m : Machine W F R} {T : Dict → Prop} {Q : Value → Prop} (cols : ∀ d, T d → Cols d) (small : ∀ v, light v = true → Q v) (push : m.mem.push = Dict.push)
    (erase : m.mem.erase = Dict.eraseAt) (t : Any.Tables m T fun _ => True) : Any.Tables m (Good T Q) Q where
  small d h := t.small d h.1
  find d k h := t.find d k h.1
  push d k v h ke pk no is _ fv s := by
    refine ⟨t.push d k v h.1 ke pk no is trivial trivial s, ?_⟩
    rw [push]
    obtain ⟨a, b⟩ := push_from d (cols d h.1) (hashOf k) k v
    exact ⟨fun x m => (a x m).elim (fun e => e ▸ fv) (h.2.1 x), fun x m => (b x m).elim (fun e => e ▸ light_plain pk) (h.2.2 x)⟩
  set d k v i h at_ is fv := by
    obtain ⟨a, b⟩ := t.set d k v i h.1 at_ is trivial
    refine ⟨a, b, fun x m => ?_, h.2.2⟩
    dsimp only at m
    rw [Array.set!_eq_setIfInBounds] at m
    exact (Array.mem_or_eq_of_mem_setIfInBounds m).elim (h.2.1 x) fun e => e ▸ fv
  erase d k i h at_ := by
    refine ⟨t.erase d k i h.1 at_, ?_⟩
    rw [erase]
    obtain ⟨a, b⟩ := erase_from d (cols d h.1) k i at_
    exact ⟨fun x m => (a x m).elim (fun e => e ▸ small _ rfl) (h.2.1 x), fun x m => (b x m).elim (fun e => e ▸ rfl) (h.2.2 x)⟩

/-- Neither the frame nor the one that called it is that of a generator that runs: a traceback keeps it as it is (`keptFrame`). -/
def Settled (fr : Frame) : Prop := (fr.gen matches .dview ..) = false ∧ (fr.back matches some { gen := .dview .., .. }) = false
/-- What the program has made before and leaves as it is: functions, names of the module and built-in names, records of functions in C, classes, properties. `none`: nothing is said. -/
structure ClassFacts where
  /-- `clsKind`. -/
  kind : UInt8
  /-- What a name of the class or of its bases has; `.unbound`: nothing. The descriptor of a slot is a `.desc` (`NoSlot`). -/
  has : Nm → Option Value
  new_ : U
  init : U
  /-- An exception that only keeps its arguments: `__new__` and `__init__` are those of `BaseException`, functions in C. Else `init` is a function in Python. -/
  keeps : Bool := false
  /-- What the text of an `AttributeError` calls the class (`tpName`), if it is told. -/
  name : Option String := none
  /-- Its record is that of a class made by a statement with nothing special, or of such a class of exceptions (`Ordinary`): no metaclass of its own, no `__slots__`, here or in a base, no `__del__`, not abstract, not of C. `false`: nothing is said. -/
  ordinary : Bool := false
/-- What a class has by a name is not the descriptor of a slot. **The value of a slot stands in the cell of the attributes, and no pair of the dict shows it**: `o.s` may be 7 where `vars(o)` is `{}`. -/
def NoSlot (v : Value) : Prop := (v matches .desc ..) = false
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
  /-- The other classes whose instances end without running any code: no `__del__`, and no weak reference to one of them, with a callback or without: its end gives the alert. What the slots of one hold is said of its dict (`Core.bare`). -/
  tame : U → Prop
  /-- The programs in Lean that run in the frame of a function (`Any.Hosts`): the end of one lets go of nothing whose end runs code. **Not all programs**: one that alone holds an instance with `__del__` is none
  of them. So a theorem asks it of the program that it speaks of, never of any. -/
  hosts : (Frame → VM.M Value) → Prop := fun _ => False
  /-- **The functions in Python that something else keeps for the whole run**: a name of a module that the run does not write, an attribute of a class, the caller. So a variable, a list or a dict may hold one and let go of it: only a count
  goes down. It is not said of every function of `funcs`: `funcs` says what the cell holds, not who holds it. **Of a function that only the variable holds it is false** (`g(lambda x=Loud(): 0)`, or `del f` in what `g` calls): its end is that of its
  defaults, of what it captures, of its attributes, and calls the callbacks of its weak references. None unless it is said. -/
  kept : U → Prop := fun _ => False
/-- What the program may put in a variable, a list, a dict; the dicts that it may make. -/
def Facts.quiet (X : Facts) : Kinds Value := Quiet X.tame X.kept
def Facts.good (X : Facts) (T : Dict → Prop) : Kinds Dict := fun l d => Good T (X.quiet l d)
/-- What may be put back as the exception that is handled: `None`, or one that is told. -/
def Life.Saved (X : Facts) (L : Life) (v : Value) : Prop := v = .none ∨ ∃ ve, X.mild ve ∧ L.Met ve v
theorem Life.Saved.under {X : Facts} {L M : Life} {v : Value} (h : L.Saved X v) (d : ∀ u, L.isDict u → M.isDict u) (x : ∀ u, L.excs u ≠ none → M.excs u ≠ none) : M.Saved X v :=
  h.imp_right fun ⟨ve, mild, met⟩ => ⟨ve, mild, met.under d x⟩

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
def Facts.Keeps (X : Facts) (ve : U) : Prop := ∃ ci qD gD, X.classes ve = some ci ∧ ci.keeps = true ∧ ci.ordinary = true ∧ X.records ci.new_ = some qD ∧ X.records ci.init = some gD ∧ qD.keeps = true ∧
  isCls qD.owner objectT = false ∧ ∀ t ∈ Shortcuts, isCls (.cls ve) t = false
/-- The class has at `n` a property whose getter is `g`. -/
def ClassFacts.Getter (ci : ClassFacts) (X : Facts) (isProp : Value → Bool) (n : Nm) (g : U) : Prop :=
  ∃ ac aa pr pd, ci.has n = some (.obj ac aa (.prop pr)) ∧ X.props pr = some pd ∧ pd.get = .func g ∧ isProp ac = true

/-- The code of `c`, but for its block, which only calls the function in Lean that the cell `u` holds, and returns what it gives. -/
def hostCode (n : String) (u : U) (p q : Nat) (c : Code) : Code := .mk c.info (.pure (.mk #[.ret (.call p (.const (.bi n 0 u)) #[])] #[q] false)) c.self
theorem recoded {f : Frame} {c : Code} (h : f.code = c) : { f with code := c } = f := by cases f; cases h; rfl
/-- What may be the code of the frame that a call of the function `fd` opens: its own, or one whose block calls the function in Lean that is told. **A frame is told by its variables, not by its block**: all that is read of its code
besides is in `info` (the number of the variables, whether one is captured, whether it is a generator), and in `self`, the code object. Not any other block: one lives as long as the frame, and what its constants hold ends with it. -/
inductive Loaned (fd : FuncData) (h : Option (U × NFn)) : Code → Prop where
  | own : Loaned fd h fd.code
  | host {u : U} {x : NFn} (n : String) (p q : Nat) : h = some (u, x) → Loaned fd h (hostCode n u p q fd.code)

namespace Any
/-- **The laws of the runtime**, the part that is not derived from others (`Any.Ground` has what the rest is derived from). `A L`: the worlds of which `L` tells. A law of a primitive says what it gives there and what `L` becomes, **of all the worlds of `A L`: also of those that other laws lead to**.
So a value goes in only if its end runs no code (`Facts.quiet`), what is written over or let go of is told, and a frame that ends is told until it has ended (`forget` comes after). `T`: the dicts whose table is right, `Easy`: values whose
end runs no code. `learn` and `share` are what a class and a dict do of the keys of an instance. No frame of the program, no name of it and no value stand here: `Facts` and the code do. -/
structure Core {W : Type} (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (X : Facts) (T : Dict → Prop) (Easy : Value → Prop)
    (A : Life → W → Prop) : Prop where
  body : ∀ fr, m.body fr = fr.code.body
  size : ∀ fr, m.size fr = fr.code.info.slotNames.size
  -- frames
  calls : ∀ (L : Life) fr, L.frames fr ≠ none → Calls m fr (A L)
  quiet_keeps : ∀ (L : Life), Stays (A L) m.attending.next
  usual : ∀ (L : Life) r fd args w, X.funcs r = some fd → Usual fd.code.info args.size → A L w → (m.usual r args w).1 = true
  /-- The frame that a call opens, with the code of the function or one that is lent (`Loaned`). `open_` is the first case. -/
  hosted : ∀ (L : Life) r fd c args w, X.funcs r = some fd → Usual fd.code.info args.size → Loaned fd L.host c → (∀ v ∈ args, X.quiet L.isList L.isDict v) → A L w → L.frames { (m.opened r args w).1 with code := c } = none ∧
    (m.opened r args w).1.code = fd.code ∧ (m.opened r args w).1.globals = fd.globals ∧ (m.opened r args w).1.builtins = fd.builtins ∧ A (L.frame { (m.opened r args w).1 with code := c } (Vars.of args)) (m.opened r args w).2
  enter : ∀ (L : Life) fr w, L.frames fr ≠ none → A L w → A { L with now := some fr } (m.enter fr w)
  /-- Less is told. -/
  unhost : ∀ (L : Life) w, A L w → A { L with host := none, begun := none, now := none } w
  forget : ∀ (L : Life) fr w, A L w → A { L with frames := closed L.frames fr } w
  alone : ∀ (L : Life) w, A L w → (m.traceErr w).1 = none
  -- the depth
  deep : ∀ (L : Life) w, A L w → (m.deep w).1 = L.depth
  limit : ∀ (L : Life) w, A L w → (m.limit w).1 = X.limit
  deepen : ∀ (L : Life) d w, A L w → A { L with depth := d } (m.deepen d w)
  depth : ∀ (L : Life) d w, A L w → A { L with depth := d } (m.depth d w)
  written : ∀ d w, Deep m d (m.deepen d w) ∧ Deep m d (m.depth d w)
  -- variables, names
  locals : ∀ (L : Life) fr, L.frames fr ≠ none → Locals m fr (X.quiet L.isList L.isDict) fun σ => A (L.frame fr σ)
  glob : ∀ (L : Life) fr n v w, X.names fr.globals n = some v → A L w → (m.glob fr n w).1 = v
  glob_keeps : ∀ (L : Life) fr n, Stays (A L) (m.glob fr n).next
  built : ∀ (L : Life) fr n v w, X.names fr.builtins n = some v → A L w → (m.built fr n w).1 = v
  built_keeps : ∀ (L : Life) fr n, Stays (A L) (m.built fr n).next
  record : ∀ (L : Life) r f w, X.records r = some f → A L w → (m.rdFn r w).1 = f
  -- lists
  grows : ∀ (L : Life) fr r, L.frames fr ≠ none → L.isList r → Grows m fr r (X.quiet L.isList L.isDict) fun l => A (L.list r l)
  holds : ∀ (L : Life) r w, L.isList r → A L w → (m.rdList r w).1 = L.lists r
  holds_keeps : ∀ (L : Life) r, Stays (A L) (m.rdList r).next
  same_keeps : ∀ (L : Life) r s, Stays (A L) (m.is (.list r) (.list s)).next
  -- new cells
  tick : ∀ (L : Life), ∀ w, 0 < L.left → A L w → A (L.less 1) (k.tick w)
  /-- Fewer can be told than there are. -/
  less : ∀ (L : Life) n w, A L w → A (L.less n) w
  list_new : ∀ (L : Life) a w, A L w → ¬L.isLive (k.cell a w).1
  list_ : ∀ (L : Life) a w, A L w → (∀ v ∈ a, X.quiet L.isList L.isDict v) → A { L.list (k.cell a w).1 a with isList := fun u => L.isList u ∨ u = (k.cell a w).1 } (k.cell a w).2
  dict_new : ∀ (L : Life) d w, A L w → X.good T L.isList L.isDict d → ¬L.isLive (k.cellD d w).1
  dict_ : ∀ (L : Life) d w, A L w → X.good T L.isList L.isDict d → A { L.cell (k.cellD d w).1 d with isDict := fun u => L.isDict u ∨ u = (k.cellD d w).1 } (k.cellD d w).2
  exc_new : ∀ (L : Life) a w, A L w → ¬L.isLive (k.cellE a w).1
  exc_ : ∀ (L : Life) a w, A L w → (∀ v ∈ a, X.quiet L.isList L.isDict v) → A (L.exc (k.cellE a w).1 a) (k.cellE a w).2
  aside : ∀ (L : Life) d, Stays (A L) (k.cellD d).next
  -- dicts, attributes
  tables : ∀ l d, Tables m (X.good T l d) (X.quiet l d)
  /-- **What is asked of every dict that is told**, besides its table: its pairs are its own (`fwd`: not an instance that was given the `__dict__` of another, nor one whose `__dict__` outlives it), and what
  its slots hold ends without code. The slots are not told otherwise: `own` asks of the class that the name is none. -/
  bare : ∀ d, T d → Model.Bare d
  easy : ∀ v, light v = true → Easy v
  -- classes, properties
  classes : ∀ (L : Life) c ci qD, X.classes c = some ci → ci.Simple → ci.ordinary = true → X.records ci.new_ = some qD → k.isObject qD.owner = true → Classes m k c ci.init ci.new_ qD (X.good T L.isList L.isDict) (A L)
  keeping : ∀ (L : Life) c ci qD gD, X.classes c = some ci → ci.keeps = true → ci.ordinary = true → X.records ci.new_ = some qD → X.records ci.init = some gD → qD.keeps = true → k.isObject qD.owner = false →
    (∀ t ∈ Shortcuts, isCls (.cls c) t = false) → Keeping m k c ci.init ci.new_ gD qD (X.good T L.isList L.isDict) (A L)
  kind : ∀ (L : Life) c d p ci w, X.classes c = some ci → A L w → ((i c d p).kind w).1 = ci.kind
  sought : ∀ (L : Life) c d p ci n v w, X.classes c = some ci → ci.has n = some v → A L w → ((i c d p).sought n w).1 = v
  sought_keeps : ∀ (L : Life) c d p n, Stays (A L) (Step.next ((i c d p).sought n))
  /-- The first look of `o.n`, in the slots and in the dict. **Of a class that is told, where the name is no slot**: with `__slots__ = ("s", "__dict__")`, `s` has a value that no pair of the dict has. -/
  own : ∀ (L : Life) c d p ci n v w, X.classes c = some ci → ci.has n = some v → NoSlot v → L.isDict d → Keyed (pairs (L.cells d)) → look (pairs (L.cells d)) (key n) = none → A L w → ((i c d p).own n w).1 = .unbound
  own_keeps : ∀ (L : Life) c d p n, Stays (A L) (Step.next ((i c d p).own n))
  prop : ∀ (L : Life) pr pd w, X.props pr = some pd → A L w → (m.rdProp pr w).1 = pd
  hands : ∀ (L : Life), Hands m (A L)
  -- exceptions
  taken : ∀ e w, (m.mem.take (m.mem.wait e w)).1 = e
  through : ∀ (L : Life) ve e, X.mild ve → L.Met ve e → Through m e (A L)
  /-- An exception of which nobody speaks any more need not be told of; not the one that is handled, nor one that a dict
  holds: what the dicts hold is of what stays told. -/
  unsaid : ∀ (L : Life) a d x args w, L.Saved X L.handled → (∀ r, L.isDict r → X.good T L.isList L.isDict (L.cells r)) → ¬L.isLive a → ¬L.isLive x → A (L.thrown a d x args) w → A L w
  handled : ∀ (L : Life) w, A L w → (m.handled w).1 = L.handled
  saved : ∀ (L : Life) w, A L w → L.Saved X L.handled
-- What a read of a cell of the interpreter leaves: no fields of `Core`, theorems (`Machine.Reads`), under the names that the fields had.
section
variable {W : Type} {m : Machine W Frame U} [m.Reads] {k : Shop W} {i : U → U → Value → Instance W} {learn : U → U → Step W Bool} {share : U → W → W} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → W → Prop}
theorem Core.untraced_keeps (_ : Core m k i learn share X T Easy A) (L : Life) : Stays (A L) m.tracing.next := fun w h => as_was (Machine.Reads.tracing (m := m) w) h
theorem Core.usual_keeps (_ : Core m k i learn share X T Easy A) (L : Life) (r : U) (a : Array Value) : Stays (A L) (m.usual r a).next := fun w h => as_was (Machine.Reads.usual (m := m) r a w) h
theorem Core.same (_ : Core m k i learn share X T Easy A) (L : Life) (r : U) (w : W) (_ : L.isList r) (_ : A L w) : (m.is (.list r) (.list r) w).1 = true := Machine.Reads.one (m := m) r w
theorem Core.kind_keeps [KindReads i] (_ : Core m k i learn share X T Easy A) (L : Life) (c d : U) (p : Value) : Stays (A L) (Step.next (i c d p).kind) := fun w h => as_was (KindReads.kind (i := i) c d p w) h
theorem Core.deep_keeps (_ : Core m k i learn share X T Easy A) (L : Life) : Stays (A L) m.deep.next := fun w h => as_was (Machine.Reads.deep (m := m) w) h
theorem Core.limit_keeps (_ : Core m k i learn share X T Easy A) (L : Life) : Stays (A L) m.limit.next := fun w h => as_was (Machine.Reads.limit (m := m) w) h
theorem Core.record_keeps (_ : Core m k i learn share X T Easy A) (L : Life) (r : U) : Stays (A L) (m.rdFn r).next := fun w h => as_was (Machine.Reads.rdFn (m := m) r w) h
theorem Core.prop_keeps (_ : Core m k i learn share X T Easy A) (L : Life) (r : U) : Stays (A L) (m.rdProp r).next := fun w h => as_was (Machine.Reads.rdProp (m := m) r w) h
theorem Core.handled_keeps (_ : Core m k i learn share X T Easy A) (L : Life) : Stays (A L) m.handled.next := fun w h => as_was (Machine.Reads.handled (m := m) w) h
end
/-- The frame of a function, with its own code. -/
theorem Core.open_ {W : Type} {m : Machine W Frame U} {k : Shop W} {i : U → U → Value → Instance W} {learn : U → U → Step W Bool} {share : U → W → W} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → W → Prop}
    (R : Core m k i learn share X T Easy A) (L : Life) (r : U) (fd : FuncData) (args : Array Value) (w : W) (fn : X.funcs r = some fd) (usual : Usual fd.code.info args.size) (fits : ∀ v ∈ args, X.quiet L.isList L.isDict v) (h : A L w) :
    L.frames (m.opened r args w).1 = none ∧ (m.opened r args w).1.code = fd.code ∧ (m.opened r args w).1.globals = fd.globals ∧ (m.opened r args w).1.builtins = fd.builtins ∧
      A (L.frame (m.opened r args w).1 (Vars.of args)) (m.opened r args w).2 := by
  obtain ⟨no, code, rest⟩ := R.hosted L r fd fd.code args w fn usual .own fits h
  have same : { (m.opened r args w).1 with code := fd.code } = (m.opened r args w).1 := recoded code
  rw [same] at no rest
  exact ⟨no, code, rest⟩
/-- All the laws. Those that stand here are theorems for the interpreter: `runtime_of`. -/
structure Runtime {W : Type} (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (X : Facts) (T : Dict → Prop) (Easy : Value → Prop)
    (A : Life → W → Prop) : Prop extends Core m k i learn share X T Easy A where
  dicts : ∀ (L : Life) r, L.isDict r → Laws m.mem r (X.good T L.isList L.isDict) (X.quiet L.isList L.isDict) Easy fun e => A (L.cell r e)
  adds : ∀ (L : Life) c d p ci, X.classes c = some ci → ci.Simple → L.isDict d → Adds m (i c d p) (learn c d) (share d) d ci.free (X.good T L.isList L.isDict) (X.quiet L.isList L.isDict) Easy fun e => A (L.cell d e)
  leaves : ∀ (L : Life) fr, L.frames fr ≠ none → L.now = none → Leaves m fr (A L)
  thrown : ∀ (L : Life) fr, L.frames fr ≠ none → L.now = none → Stays (A L) fun w => m.goOn (m.back fr (m.callPos fr w))
  shows : ∀ (L : Life), Shows m k (X.good T L.isList L.isDict) (X.quiet L.isList L.isDict) (A L)
  unwinds : ∀ (L : Life) fr ve e, L.frames fr ≠ none → 0 < L.left → X.mild ve → L.Met ve e → Unwinds m fr e (A L) (A (L.less 1))
  linked : ∀ (L : Life) ve e, X.mild ve → L.Met ve e → Stays (A L) (m.context e L.handled)
  is_exc : ∀ (L : Life) ve e w, X.mild ve → L.Met ve e → A L w → ∃ t, m.toExc e w = some (e, t) ∧ A L t
  handles : ∀ (L : Life) fr ve e, L.frames fr ≠ none → 0 < L.left → X.mild ve → L.Met ve e → Handles m k fr e (A L) (A (L.less 1)) (A ((L.less 1).catch_ e))
  drops : ∀ (L M : Life) ve e, X.mild ve → L.Met ve e → L.Under M → Drops k e (A L) (A M) (A (M.catch_ e))

-- ------------------------------------------------------------
-- What the program tells of its dicts: their pairs
-- ------------------------------------------------------------

/-- The columns of `e` are in order, its keys are texts and integers, and its pairs are `l`. -/
def Has (e : Dict) (l : Pairs) : Prop := Cols e ∧ Keyed (pairs e) ∧ pairs e = l
/-- What `s` tells, where the cells of the dicts hold `c`, the frames `F` run and the depth is `d`. -/
abbrev _root_.LeanPython.VM.Kernel.Stock.life (s : Stock) (c : U → Dict) (F : Frame → Option Vars) (d : Nat) : Life :=
  { lists := s.lists, cells := c, isList := s.isList, isDict := s.isDict, excs := s.excs, frames := F, depth := d, left := s.left, handled := s.handled }
/-- The worlds where the lists and the dicts hold what `s` says, the frames of `F` run, and the depth is `d`. -/
def Told {W : Type} (A : Life → W → Prop) (s : Stock) (F : Frame → Option Vars) (d : Nat) (w : W) : Prop :=
  ∃ c : U → Dict, A (s.life c F d) w ∧ ∀ u, s.isDict u → Has (c u) (s.dicts u)
/-- The same, but the cell `r` holds the dict `e`. -/
def Raw {W : Type} (A : Life → W → Prop) (s : Stock) (F : Frame → Option Vars) (d : Nat) (r : U) (e : Dict) (w : W) : Prop :=
  ∃ c : U → Dict, A (Life.cell (s.life c F d) r e) w ∧ ∀ u, s.isDict u → u ≠ r → Has (c u) (s.dicts u)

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
theorem held_is {p : W → Prop} (h : ∀ c, ∀ w, A (s.life c F d) w → p w) : ∀ w, Told A s F d w → p w := fun w ⟨c, a, _⟩ => h c w a
/-- The worlds where a call has ended whose frame was `fr`: what they tell, once `fr` is told no more, the caller may have. Until its end the frame is told: **what its variables hold ends with it**, and
only of values that are told it is known that no code runs then. -/
def Past {W : Type} (A : Life → W → Prop) (s : Stock) (F : Frame → Option Vars) (fr : Frame) (w : W) : Prop := ∃ n σ, Told A s (opened F fr σ) n w
theorem on_ (F : Frame → Option Vars) (fr : Frame) (σ : Vars) : opened F fr σ fr ≠ none := by rw [opened_same]; nofun
end

section
variable {W : Type} {m : Machine W Frame U} [m.Reads] {k : Shop W} [k.Reads] {i : U → U → Value → Instance W} {learn : U → U → Step W Bool} {share : U → W → W} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop}
  {A : Life → W → Prop} (R : Runtime m k i learn share X T Easy A) {s : Stock} {F : Frame → Option Vars} {d0 : Nat} {fr : Frame}
include R

omit [m.Reads] [k.Reads] in
theorem held_calls (on : F fr ≠ none) : Calls m fr (Told A s F d0) where
  quiet := held_is fun _ w a => (R.calls _ fr on).quiet w a
  untraced := held_is fun _ w a => (R.calls _ fr on).untraced w a
  plain := held_is fun _ w a => (R.calls _ fr on).plain w a
  quiet_keeps := held_keeps R.quiet_keeps
  pos_keeps p := fun w ⟨c, a, o⟩ => ⟨c, (R.calls _ fr on).pos_keeps p w a, o⟩
  empty f n := held_is fun _ w a => (R.calls _ fr on).empty f n w a
  empty_keeps f n := fun w ⟨c, a, o⟩ => ⟨c, (R.calls _ fr on).empty_keeps f n w a, o⟩
  room := held_is fun _ w a => (R.calls _ fr on).room w a
  room_keeps := fun w ⟨c, a, o⟩ => ⟨c, (R.calls _ fr on).room_keeps w a, o⟩

theorem held_locals : Locals m fr (X.quiet s.isList s.isDict) fun σ => Told A s (opened F fr σ) d0 := by
  have l (c) := R.locals (s.life c (opened F fr fun _ => .unbound) d0) fr (on_ F fr _)
  simp only [Life.frame, opened_opened] at l
  exact {
    still := fun σ => (held_calls R (on_ F fr σ)).toStill
    read := fun σ j w h ⟨c, a, _⟩ => (l c).read σ j w h a
    put := fun σ j v w h q t ⟨c, a, o⟩ => ⟨c, (l c).put σ j v w h q t a, o⟩
    int := fun σ j n w h t ⟨c, a, o⟩ => by have := (l c).int σ j n w h t a; exact ⟨c, this, o⟩ }
theorem held_grows {r : U} (on : F fr ≠ none) (is : s.isList r) : Grows m fr r (X.quiet s.isList s.isDict) fun l => Told A { s with lists := s.lists.at r l } F d0 := by
  have g (c) := R.grows (s.life c F d0) fr r on is
  simp only [Life.list] at g
  exact {
    still := fun l => (held_calls R on).toStill
    closed := fun l w ⟨c, a, _⟩ => (g c).closed l w a
    calm := fun l w ⟨c, a, _⟩ => (g c).calm l w a
    calm_keeps := fun l w ⟨c, a, o⟩ => ⟨c, (g c).calm_keeps l w a, o⟩
    let_go := fun l w ⟨c, a, o⟩ => ⟨c, (g c).let_go l w a, o⟩
    push := fun l v w h t ⟨c, a, o⟩ => by obtain ⟨t, e, a⟩ := (g c).push l v w h t a; exact ⟨t, e, c, a, o⟩ }
omit [m.Reads] [k.Reads] in
theorem held_named {n : Nm} {v : Value} {gl bu : U} (g : fr.globals = gl) (b : fr.builtins = bu) (f : X.Finds gl bu n v) : Named m fr n v (Told A s F d0) := by
  subst g b
  refine ⟨fun w ⟨c, a, _⟩ => ?_, held_keeps fun L => R.glob_keeps L fr n, held_keeps fun L => R.built_keeps L fr n⟩
  rcases f with f | ⟨f, g⟩
  · exact .inl (R.glob _ fr n v w f a)
  · exact .inr ⟨R.glob _ fr n _ w f a, held_is fun _ w a => R.built _ fr n v w g a⟩
theorem held_length {n : Nm} {gl bu : U} (g : fr.globals = gl) (b : fr.builtins = bu) (f : X.Len gl bu n) : Length m fr n (Told A s F d0) := by
  obtain ⟨tag, r, f, general, l, rec, one⟩ := f
  exact ⟨tag, r, general, held_named R g b l, held_is fun _ w a => by rw [R.record _ r f w rec a]; exact one, held_keeps fun L => R.record_keeps L r⟩

omit [m.Reads] [k.Reads] in
/-- The laws of a dict where only the pairs of the others are told. -/
theorem raw_dicts {r : U} (is : s.isDict r) : Laws m.mem r (X.good T s.isList s.isDict) (X.quiet s.isList s.isDict) Easy (Raw A s F d0 r) := by
  have l (c) := R.dicts (s.life c F d0) r is
  exact {
    small := (R.tables _ _).small, find := (R.tables _ _).find, push := (R.tables _ _).push, set := (R.tables _ _).set, erase := (R.tables _ _).erase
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
theorem raw_adds [KindReads i] {c d : U} {p : Value} {ci : ClassFacts} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict d) :
    Adds m (i c d p) (learn c d) (share d) d ci.free (X.good T s.isList s.isDict) (X.quiet s.isList s.isDict) Easy (Raw A s F d0 d) := by
  have l (q) := R.adds (s.life q F d0) c d p ci cls simple is
  exact {
    dict := raw_dicts R is
    kind := ⟨ci.kind, simple.1, simple.2.1, simple.2.2.1, fun e w ⟨q, a, _⟩ => R.kind _ c d p ci w cls a⟩
    kind_keeps := raw_keeps fun L => R.kind_keeps L c d p
    bare := fun e n w h ⟨q, a, _⟩ => (l q).bare e n w h a
    bare_keeps := fun e n => raw_keeps (fun L => R.sought_keeps L c d p n) e
    own := fun e n v w h ⟨q, a, _⟩ => (l q).own e n v w h a
    own_keeps := fun e n => raw_keeps (fun L => R.own_keeps L c d p n) e
    here := fun e t => (R.bare e t.1).1
    find := fun e n v w h ⟨q, a, _⟩ => (l q).find e n v w h a
    find_keeps := fun e n w ⟨q, a, o⟩ => ⟨q, (l q).find_keeps e n w a, o⟩
    next := fun e n w h ⟨q, a, _⟩ => (l q).next e n w h a
    next_keeps := fun e n w ⟨q, a, o⟩ => ⟨q, (l q).next_keeps e n w a, o⟩
    put := fun e n j v w h ⟨q, a, o⟩ ke at_ ea is fi => by
      rcases (l q).put e n j v w h a ke at_ ea is fi with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, hash, y⟩
      · exact .inl ⟨x, q, y, o⟩
      · exact .inr (.inl ⟨x, q, y, o⟩)
      · exact .inr (.inr ⟨x, hash, q, y, o⟩)
    asks := fun e w ⟨q, a, _⟩ => (l q).asks e w a
    asks_keeps := fun e w ⟨q, a, o⟩ => ⟨q, (l q).asks_keeps e w a, o⟩
    more_keeps := fun e w ⟨q, a, o⟩ => ⟨q, (l q).more_keeps e w a, o⟩
    held_keeps := fun e v w ⟨q, a, o⟩ => ⟨q, (l q).held_keeps e v w a, o⟩
    hash := fun n h => h.1
    name := fun n _ => .small (light_key n)
    fill := fun e n v w h ⟨q, a, _⟩ => (l q).fill e n v w h a
    none_ := fun e n v w h ⟨q, a, _⟩ => (l q).none_ e n v w h a
    none_keeps := fun e n v h pl w ⟨q, a, o⟩ => ⟨q, (l q).none_keeps e n v h pl w a, o⟩
    learn_keeps := fun e w ⟨q, a, o⟩ => ⟨q, (l q).learn_keeps e w a, o⟩
    share_keeps := fun x w ⟨e, ⟨q, a, o⟩, h⟩ => by obtain ⟨e, a, h⟩ := (l q).share_keeps x w ⟨e, a, h⟩; exact ⟨e, ⟨q, a, o⟩, h⟩ }

omit [m.Reads] [k.Reads] in
theorem held_handles {ve : U} {e : Value} (on : F fr ≠ none) (more : 0 < s.left) (mild : X.mild ve) (met : s.Met ve e) :
    Handles m k fr e (Told A s F d0) (Told A (s.less 1) F d0) (Told A ((s.less 1).catch_ e) F d0) := by
  have h (c) := R.handles (s.life c F d0) fr ve e on more mild met
  have h' (c) := R.drops ((s.less 1).life c F d0)
  exact ⟨⟨fun w ⟨c, a, o⟩ => ⟨c, (h c).caught w a, o⟩⟩, fun w ⟨c, a, o⟩ => ⟨c, (h c).enter w a, o⟩,
    fun w ⟨c, a, _⟩ u ⟨c', a', o'⟩ => ⟨c', (h' c ((s.less 1).life c' F d0) ve e mild met ⟨fun _ h => h, fun _ h => h, rfl⟩).leave w a u a', o'⟩, fun w ⟨c, a, o⟩ => ⟨c, (h c).let_go w a, o⟩⟩
omit [m.Reads] [k.Reads] in
theorem held_drops {ve : U} {e : Value} {s' : Stock} {F' : Frame → Option Vars} (mild : X.mild ve) (met : s.Met ve e) (under_ : s.Under s') :
    Drops k e (Told A s F d0) (Told A s' F' d0) (Told A (s'.catch_ e) F' d0) := by
  have h (c c') := R.drops (s.life c F d0) (s'.life c' F' d0) ve e mild met under_
  exact ⟨fun w ⟨c, a, _⟩ u ⟨c', a', o'⟩ => ⟨c', (h c c').leave w a u a', o'⟩, fun w ⟨c, a, o⟩ => ⟨c, (h c c).let_go w a, o⟩⟩
omit [m.Reads] [k.Reads] in
/-- What a dict that is told holds is of what is told. -/
theorem held_good {c : U → Dict} {F : Frame → Option Vars} {d : Nat} {w : W} (h : A (s.life c F d) w) {r : U} (is : s.isDict r) : X.good T s.isList s.isDict (c r) := by
  have e : (s.life c F d).cell r (c r) = s.life c F d := by simp only [Life.cell, under_self]
  exact (R.dicts (s.life c F d) r is).right (c r) w (by rw [e]; exact h)
theorem held_unsaid {a x : U} {args : Array Value} {s0 : Stock} {F0 : Frame → Option Vars} {w0 w : W} (h0 : Told A s0 F0 d0 w0) (alike : s0.Alike s) (na : ¬s.live a) (nx : ¬s.live x)
    (h : Told A (s.thrown a x args) F d0 w) : Told A (s.less 1) F d0 w := by
  obtain ⟨c, h, o⟩ := h
  obtain ⟨c0, a0, o0⟩ := h0
  obtain ⟨e1, e2, e3, e4, e5⟩ := alike
  have saved : ((s.less 1).life c F d0).Saved X s.handled := by
    have := (R.saved _ _ a0).under (M := (s.less 1).life c F d0) (fun u h => show s.isDict u from e3 ▸ h) (fun u h => show s.excs u ≠ none from e4 ▸ h)
    rw [← e5]; exact this
  refine ⟨c, R.unsaid ((s.less 1).life c F d0) a (c a) x args w saved (fun r is => ?_) na nx (by simp only [Life.thrown, Life.exc, Life.cell, under_self]; exact h), fun u hu => ?_⟩
  · -- what this dict holds, it held before
    have ne : r ≠ a := fun e => na (.inr (.inl (e ▸ is)))
    have now := held_good R h (r := r) (.inl is)
    have was := held_good R a0 (r := r) (e3 ▸ is)
    have p : pairs (c r) = pairs (c0 r) := by
      have := (o r (.inl is)).2.2
      simp only [Stock.thrown, Stock.dict, Stock.said, under_other _ _ ne] at this
      rw [this, ← e1, (o0 r (e3 ▸ is)).2.2]
    refine ⟨now.1, fun v m => ?_, now.2.2⟩
    rcases held_in _ (o r (.inl is)).1.size v m with e | ⟨k, m⟩
    · exact e ▸ .small rfl
    · rw [p] at m
      have := was.2.1 v (in_held m)
      rw [e2, e3] at this; exact this
  have ne : u ≠ a := fun e => na (.inr (.inl (e ▸ hu)))
  have := o u (.inl hu); simp only [Stock.thrown, Stock.dict, Stock.said, under_other _ _ ne] at this; exact this
omit R in
/-- A new exception is told: with its arguments, and its attributes, which are none. -/
theorem held_new {ve a x : U} {args : Array Value} (c : U → Dict) : ((s.thrown a x args).life c F d0).Met ve (.obj (.cls ve) a (.exc x)) := s.met_thrown ve a x args
omit [m.Reads] [k.Reads] in
/-- What unwinds a frame, and what passes a property, leave a new exception what it is, and what is told of the rest; the traceback is one object more. -/
theorem held_unwinds {ve : U} {args : Array Value} (on : F fr ≠ none) (more : 2 ≤ s.left) (mild : X.mild ve) (e : Value) :
    Unwinds m fr e (Thrown (fun s => Told A s F d0) s ve args e) (Thrown (fun s => Told A s F d0) (s.less 1) ve args e) := by
  refine ⟨?_⟩
  rintro w ⟨a, x, rfl, na, nx, was, c, h, o⟩
  refine ⟨a, x, rfl, na, nx, was.imp fun _ => fun ⟨c, a, o⟩ => ⟨c, R.less _ 1 _ a, o⟩, c, ?_, o⟩
  exact (R.unwinds _ fr ve _ on (Nat.sub_pos_of_lt more) mild (held_new c)).caught w h
omit [m.Reads] [k.Reads] in
theorem held_through {ve : U} {args : Array Value} (mild : X.mild ve) (e : Value) : Through m e (Thrown (fun s => Told A s F d0) s ve args e) where
  other := by rintro w ⟨a, x, rfl, na, nx, was, c, h, o⟩; exact (R.through _ ve _ mild (held_new c)).other w h
  other_keeps := by rintro w ⟨a, x, rfl, na, nx, was, c, h, o⟩; exact ⟨a, x, rfl, na, nx, was, c, (R.through _ ve _ mild (held_new c)).other_keeps w h, o⟩
  wait := by rintro w ⟨a, x, rfl, na, nx, was, c, h, o⟩; exact ⟨a, x, rfl, na, nx, was, c, (R.through _ ve _ mild (held_new c)).wait w h, o⟩
omit [m.Reads] [k.Reads] in
theorem held_hands : Hands m (Told A s F d0) where
  clear := held_is fun _ w a => (R.hands _).clear w a
  clear_keeps := held_keeps fun L => (R.hands L).clear_keeps
  room := held_is fun _ w a => (R.hands _).room w a
  room_keeps := held_keeps fun L => (R.hands L).room_keeps
  hook := held_is fun _ w a => (R.hands _).hook w a
omit [m.Reads] [k.Reads] in
theorem held_shows : Shows m k (X.good T s.isList s.isDict) (X.quiet s.isList s.isDict) (Told A s F d0) := by
  have q (c) := R.shows (s.life c F d0)
  exact {
    tables := R.tables _ _
    begin_ := fun h n => held_is fun c w a => (q c).begin_ h n w a
    begin_keeps := fun h n => held_keeps fun L => (R.shows L).begin_keeps h n
    finish_keeps := fun d h n t w ⟨c, a, o⟩ => ⟨c, (q c).finish_keeps d h n t w a, o⟩
    more_keeps := fun v => held_keeps fun L => (R.shows L).more_keeps v
    held_keeps := fun v => held_keeps fun L => (R.shows L).held_keeps v
    next_keeps := fun d h t => held_keeps fun L => (R.shows L).next_keeps d h t
    fill := fun d t h v w ⟨c, a, _⟩ => (q c).fill d t h v w a
    odd := fun d v t ke p z w ⟨c, a, o⟩ => by obtain ⟨u, e, a⟩ := (q c).odd d v t ke p z w a; exact ⟨u, e, c, a, o⟩ }
omit [m.Reads] [k.Reads] in
theorem held_classes {c : U} {ci : ClassFacts} {qD : NFn} (cls : X.classes c = some ci) (simple : ci.Simple) (made : ci.ordinary = true) (rec : X.records ci.new_ = some qD) (owner : k.isObject qD.owner = true) :
    Classes m k c ci.init ci.new_ qD (X.good T s.isList s.isDict) (Told A s F d0) := by
  have l (c') := R.classes (s.life c' F d0) c ci qD cls simple made rec owner
  exact ⟨held_is fun _ w a => (l _).cls w a,
    held_is fun _ w a => (l _).new_ w a, fun w ⟨c, a, o⟩ => ⟨c, (l c).new_keeps w a, o⟩, held_is fun _ w a => (l _).init_ w a, fun w ⟨c, a, o⟩ => ⟨c, (l c).init_keeps w a, o⟩,
    held_is fun _ w a => (l _).newD_ w a, (l fun _ => .empty).owner, (l fun _ => .empty).others⟩
theorem held_reader [KindReads i] {c d g : U} {p : Value} {ci : ClassFacts} {n : Nm} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict d) (getter : ci.Getter X m.isProp n g)
    (no : look (s.dicts d) (key n) = none) : Reader m (i c d p) n g (Told A s F d0) := by
  obtain ⟨ac, aa, pr, pd, has, props, get, isP⟩ := getter
  exact {
    prop := {
      look := ⟨ci.kind, ac, aa, pr, pd, simple.1, simple.2.2.2.1, isP, get, held_is fun _ w a => R.kind _ c d p ci w cls a, held_is fun _ w a => R.sought _ c d p ci n _ w cls has a,
        held_is fun _ w a => R.prop _ pr pd w props a, held_keeps fun L => R.prop_keeps L pr⟩
      kind_keeps := held_keeps fun L => R.kind_keeps L c d p
      found_keeps := held_keeps fun L => R.sought_keeps L c d p n }
    hands := held_hands R
    own := fun w ⟨q, a, o⟩ => R.own _ c d p ci n _ w cls has rfl is (o d is).2.1 (by rw [(o d is).2.2]; exact no) a
    own_keeps := held_keeps fun L => R.own_keeps L c d p n }
omit [m.Reads] [k.Reads] in
theorem held_news {G : Vars → Frame → Option Vars} : News k (X.good T) X.quiet fun s => Told A s (G s.vars) d0 where
  tick := fun s more w ⟨c, h, o⟩ => ⟨c, R.tick _ w more h, o⟩
  list_new := fun s a w ⟨c, h, _⟩ => R.list_new _ a w h
  list_ := fun s a w ⟨c, h, o⟩ fits => ⟨c, R.list_ ((s.less 1).life c _ d0) a w h fits, o⟩
  dict_new := fun s d w ⟨c, h, _⟩ t _ _ => R.dict_new (s.life c _ d0) d w h t
  dict_ := fun s d w ⟨c, h, o⟩ t co ke => by
    have new : ¬s.isDict (k.cellD d w).1 := fun q => R.dict_new ((s.less 1).life c _ d0) d w h t (.inr (.inl q))
    refine ⟨under c (k.cellD d w).1 d, R.dict_ ((s.less 1).life c _ d0) d w h t, fun u hu => ?_⟩
    by_cases q : u = (k.cellD d w).1
    · rw [q]; simp only [Stock.dict, under_same]; exact ⟨co, ke, rfl⟩
    · simp only [Stock.dict, under_other _ _ q]; exact o u (hu.resolve_right q)
  light := fun _ _ _ h => .small h

omit [m.Reads] [k.Reads] in
theorem held_errors : Errors k X.quiet fun s => Told A s F d0 where
  exc_new := fun _ a w ⟨_, h, _⟩ => R.exc_new _ a w h
  exc_ := fun s a w ⟨c, h, o⟩ fits => ⟨c, R.exc_ (s.life c F d0) a w h fits, o⟩
omit [m.Reads] [k.Reads] in
theorem held_keeping {c : U} {ci : ClassFacts} {gD qD : NFn} (cls : X.classes c = some ci) (keeps : ci.keeps = true) (made : ci.ordinary = true) (rec : X.records ci.new_ = some qD) (rec' : X.records ci.init = some gD)
    (arg : qD.keeps = true) (owner : k.isObject qD.owner = false) (others : ∀ t ∈ Shortcuts, isCls (.cls c) t = false) :
    Keeping m k c ci.init ci.new_ gD qD (X.good T s.isList s.isDict) (Told A s F d0) := by
  have l (c') := R.keeping (s.life c' F d0) c ci qD gD cls keeps made rec rec' arg owner others
  exact ⟨held_is fun _ w a => (l _).cls w a,
    held_is fun _ w a => (l _).new_ w a, fun w ⟨c, a, o⟩ => ⟨c, (l c).new_keeps w a, o⟩, held_is fun _ w a => (l _).init_ w a, fun w ⟨c, a, o⟩ => ⟨c, (l c).init_keeps w a, o⟩,
    held_is fun _ w a => (l _).newD_ w a, held_is fun _ w a => (l _).initD_ w a,
    held_is fun _ w a => (l _).first w a, fun w ⟨c, a, o⟩ => ⟨c, (l c).first_keeps w a, o⟩, arg, owner, others⟩

omit [m.Reads] [k.Reads] in
/-- What keeps each world where the frame is told keeps `Q`: then the end of the call does. -/
theorem leaves_from {Q : W → Prop} (h : ∀ f : W → W, (∀ L, L.frames fr ≠ none → L.now = none → Stays (A L) f) → Stays Q f) : Leaves m fr Q where
  pos := h _ fun L o z => (R.leaves L fr o z).pos
  leave := h _ fun L o z => (R.leaves L fr o z).leave
  drop := h _ fun L o z => (R.leaves L fr o z).drop
  back := h _ fun L o z => (R.leaves L fr o z).back
  go := h _ fun L o z => (R.leaves L fr o z).go
  wait := fun e => h _ fun L o z => (R.leaves L fr o z).wait e
omit R in
theorem past_stays {f : W → W} (h : ∀ L, L.frames fr ≠ none → L.now = none → Stays (A L) f) : Stays (Past A s F fr) f := fun _ ⟨n, σ, c, a, o⟩ => ⟨n, σ, c, h _ (on_ F fr σ) rfl _ a, o⟩
omit [m.Reads] [k.Reads] in
/-- The depth is told with the rest: what keeps the rest keeps the depth. -/
theorem past_calm {f : W → W} (h : ∀ L, L.frames fr ≠ none → L.now = none → Stays (A L) f) : Stays (fun u => Deep m d0 u ∧ Past A s F fr u) f := by
  rintro u ⟨deep, n, σ, c, a, o⟩
  have a' := h _ (on_ F fr σ) rfl u a
  exact ⟨(R.deep _ _ a').trans ((R.deep _ u a).symm.trans deep), n, σ, c, a', o⟩
/-- What the end of a call does with its frame. -/
theorem held_left : Leaves m fr (Past A s F fr) := leaves_from R fun _ => past_stays
/-- And of a world whose depth is known. -/
theorem held_calm : Leaves m fr fun u => Deep m d0 u ∧ Past A s F fr u := leaves_from R fun _ => past_calm R
/-- **The frame of a call.** From a world where the caller runs, a function of positional parameters opens a frame that was not there, with its code and its names, whose variables are the arguments and
then nothing; and after the body, wherever it ends (`t`, what the memory holds then), the caller has its frames and its depth again. -/
theorem held_enters {r : U} {fd : FuncData} {args : Array Value} {w : W} (fn : X.funcs r = some fd) (usual : Usual fd.code.info args.size) (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v)
    (hw : Told A s F d0 w) (room : d0 < X.limit) :
    ∃ fr, F fr = none ∧ fr.code = fd.code ∧ fr.globals = fd.globals ∧ fr.builtins = fd.builtins ∧ ∀ (t : Stock) (K' : W → Prop), (∀ u, K' u → ∃ σ, Told A t (opened F fr σ) (d0 + 1) u) →
      Still m fr K' → Enters m r args d0 fr (Told A s (opened F fr (Vars.of args)) (d0 + 1)) K' (Past A t F fr) w := by
  obtain ⟨c, a, o⟩ := hw
  have a1 := R.usual_keeps _ r args w a
  obtain ⟨no, code, gl, bu, a2⟩ := R.open_ _ r fd args _ fn usual fits a1
  refine ⟨_, no, code, gl, bu, fun t K' ends still => ?_⟩
  exact {
    opened := ⟨R.usual _ r fd args w fn usual a, rfl, R.deep _ _ a2, by rw [R.limit _ _ (R.deep_keeps _ _ a2)]; exact room,
      c, R.unhost _ _ (R.enter _ _ _ (on_ F _ _) (R.deepen _ (d0 + 1) _ (R.limit_keeps _ _ (R.deep_keeps _ _ a2)))), o⟩
    still := (held_calls R (on_ F _ _)).toStill
    still' := still
    ended := fun u ku => by obtain ⟨σ, c, a, _⟩ := ends u ku; exact (R.calls _ _ (on_ F _ σ)).plain _ (R.deepen _ d0 _ a)
    alone := fun u ku => by obtain ⟨σ, c, a, _⟩ := ends u ku; exact R.alone _ _ (R.thrown _ _ (on_ F _ σ) rfl _ (R.depth _ d0 _ a))
    calm := held_calm R
    look := past_stays fun L _ _ => R.quiet_keeps L
    traced := past_stays fun L _ _ => R.untraced_keeps L
    back := fun u ⟨_, σ, c, a, o⟩ => ⟨d0, σ, c, R.deepen _ d0 _ a, o⟩
    back' := fun u ⟨_, σ, c, a, o⟩ => ⟨d0, σ, c, R.depth _ d0 _ a, o⟩
    kept := held_left R }
omit [m.Reads] [k.Reads] in
/-- What the callee leaves is of the caller, whose frames are told as they were: the frame of the callee is told no more. -/
theorem held_again {w : W} (no : F fr = none) (deep : Deep m d0 w) (h : Past A s F fr w) : Told A s F d0 w := by
  obtain ⟨n, σ, c, a, o⟩ := h
  have e : n = d0 := (R.deep _ w a).symm.trans deep
  subst e
  have := R.forget _ fr w a
  simp only [closed_opened σ no] at this
  exact ⟨c, this, o⟩

/-- So there was a world of the caller too. -/
theorem held_before {w : W} (no : F fr = none) (h : Past A s F fr w) : ∃ u, Told A s F d0 u := by
  obtain ⟨n, σ, c, a, o⟩ := h
  exact ⟨_, held_again R no (R.deep _ _ (R.deepen _ d0 _ a)) ⟨d0, σ, c, R.deepen _ d0 _ a, o⟩⟩

/-- **A frame ends by a new exception**: its arguments are told all along, and the caller has its frames again. -/
theorem held_quits {ve : U} {args : Array Value} {σ : Vars} (more : 2 ≤ s.left) (mild : X.mild ve) (e : Value) :
    Quits m fr d0 e (Thrown (fun s => Told A s (opened F fr σ) (d0 + 1)) s ve args e) (Thrown (fun s => Past A s F fr) (s.less 1) ve args e) := by
  have on := on_ F fr σ
  have still (t : Stock) : Still m fr (Told A t (opened F fr σ) (d0 + 1)) := (held_calls R on).toStill
  exact {
    unwinds := ⟨Thrown (fun s => Told A s (opened F fr σ) (d0 + 1)) (s.less 1) ve args e, held_unwinds R on more mild e, {
      quiet := fun w ⟨_, _, _, _, _, _, h⟩ => (still _).quiet w h
      untraced := fun w ⟨_, _, _, _, _, _, h⟩ => (still _).untraced w h
      plain := fun w ⟨_, _, _, _, _, _, h⟩ => (still _).plain w h
      quiet_keeps := fun w ⟨a, x, is, na, nx, was, h⟩ => ⟨a, x, is, na, nx, was, (still _).quiet_keeps w h⟩
      pos_keeps := fun p w ⟨a, x, is, na, nx, was, h⟩ => ⟨a, x, is, na, nx, was, (still _).pos_keeps p w h⟩ },
      fun u ⟨_, _, _, _, _, _, c, a, _⟩ => R.alone _ _ (R.thrown _ _ on rfl _ (R.depth _ d0 _ a)), fun u ⟨a, x, is, na, nx, was, h⟩ => ⟨a, x, is, na, nx, was.imp fun _ q => ⟨_, _, q⟩, _, _, h⟩⟩
    traced := fun u ⟨a, x, is, na, nx, was, h⟩ => ⟨a, x, is, na, nx, was, past_stays (fun L _ _ => R.untraced_keeps L) u h⟩
    back := fun u ⟨a, x, is, na, nx, was, _, σ, c, h, o⟩ => ⟨a, x, is, na, nx, was, d0, σ, c, R.depth _ d0 _ h, o⟩
    calm := leaves_from R fun f h u ⟨q, a, x, is, na, nx, was, p⟩ => let ⟨q, p⟩ := past_calm R h u ⟨q, p⟩; ⟨q, a, x, is, na, nx, was, p⟩
    kept := leaves_from R fun f h u ⟨a, x, is, na, nx, was, p⟩ => ⟨a, x, is, na, nx, was, past_stays h u p⟩ }

/-- `r` is a function of the module whose dicts are `gl` and `bu`, with this number of parameters and of variables, and a code that has this form. -/
def _root_.LeanPython.VM.Kernel.Facts.Func (X : Facts) (gl bu r : U) (params slots : Nat) (code : Block → Prop) : Prop :=
  ∃ fd, X.funcs r = some fd ∧ fd.globals = gl ∧ fd.builtins = bu ∧ Usual fd.code.info params ∧ fd.code.info.slotNames.size = slots ∧ code fd.code.body
/-- **`raise ex` in a function of the module**: `ex` makes a new exception of the class `ve`, with the arguments `args`, and what is told of the rest stays, the exceptions that lived among it. In
another world it is another one: no value is named here. One object is made. -/
def Raising (m : Machine W Frame U) (A : Life → W → Prop) (gl bu : U) (ex : LeanPython.VM.E) (ve : U) (args : Array Value) : Prop := ∀ (s : Stock) F d fr, F fr ≠ none → fr.globals = gl →
  fr.builtins = bu → 0 < s.left → ∀ w, Told A s F d w → ∃ e t, m.eval fr ex w = some (e, t) ∧ Thrown (fun s => Told A s F d) s ve args e t
theorem held_throws {gl bu ve : U} {ex : LeanPython.VM.E} {args : Array Value} (more : 0 < s.left) (mild : X.mild ve) (raises : Raising m A gl bu ex ve args) (on : F fr ≠ none) (g : fr.globals = gl) (b : fr.builtins = bu) :
    Throws m fr ex (Told A s F d0) (Thrown (fun s => Told A s F d0) s ve args) where
  made := ⟨Thrown (fun s => Told A s F d0) s ve args, raises s F d0 fr on g b more, fun _ p w ⟨a, x, is, na, nx, was, h⟩ => ⟨a, x, is, na, nx, was, (held_calls R on).pos_keeps p w h⟩, by
    rintro v w ⟨a, x, rfl, na, nx, was, c, h, o⟩
    obtain ⟨t, run, h⟩ := R.is_exc _ ve _ w mild (held_new (args := args) c) h
    exact ⟨_, t, run, a, x, rfl, na, nx, was, c, h, o⟩⟩
  wait := by rintro e w ⟨a, x, rfl, na, nx, was, c, h, o⟩; exact ⟨a, x, rfl, na, nx, was, c, (R.through _ ve _ mild (held_new c)).wait w h, o⟩
  linked := by
    rintro e u ⟨a, x, rfl, na, nx, was, c, h, o⟩ w ⟨a', x', e, na', nx', -, c', h', o'⟩
    injection e with _ e1 e2; injection e2 with e2; subst e1 e2
    rw [R.handled _ _ h]
    exact ⟨a, x, rfl, na, nx, was, c', R.linked _ ve _ mild (held_new c') w h', o'⟩
  handled := by rintro e w ⟨a, x, rfl, na, nx, was, c, h, o⟩; exact ⟨a, x, rfl, na, nx, was, c, R.handled_keeps _ w h, o⟩

omit R in
theorem one_fit {Q : Value → Prop} {x : Value} (a : Q x) : ∀ v ∈ #[x], Q v := fun v m => by simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m; exact m ▸ a
omit R in
theorem two_fit {Q : Value → Prop} {x y : Value} (a : Q x) (b : Q y) : ∀ v ∈ #[x, y], Q v := fun v m => by
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> assumption
omit R in
theorem three_fit {Q : Value → Prop} {x y z : Value} (a : Q x) (b : Q y) (c : Q z) : ∀ v ∈ #[x, y, z], Q v := fun v m => by
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> assumption
/-- **`Gate.__init__` opens its frame** as `init_call` asks. -/
theorem held_inits [KindReads i] {c d : U} {x y : Value} {ci : ClassFacts} {gl bu : U} {code : Block → Prop} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict d)
    (tame : X.tame c) (fx : X.quiet s.isList s.isDict x) (fy : X.quiet s.isList s.isDict y) (fn : X.Func gl bu ci.init 3 3 code) (room : d0 < X.limit) (l : Pairs) (w : W) (hw : Told A (s.now s.lists d []) F d0 w) : ∃ b, code b ∧ ∃ fr S Q,
      Inits m (i c d .unbound) (learn c d) (share d) d ci.init d0 (fun l => Told A (s.now s.lists d l) F d0) (.obj (.cls c) d .unbound) x y ci.free (X.good T s.isList s.isDict) (X.quiet s.isList s.isDict) Easy b l fr S Q w := by
  obtain ⟨fd, fn, -, -, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, -, -, enters⟩ := held_enters R (s := s.now s.lists d []) (args := #[.obj (.cls c) d .unbound, x, y]) fn usual (three_fit (.inst tame is) fx fy) hw room
  refine ⟨_, body, ?_⟩
  let F' := opened F fr (Vars.of #[.obj (.cls c) d .unbound, x, y])
  have on : F' fr ≠ none := on_ F fr _
  have K (l) : Kept (Raw A s F' (d0 + 1) d) l = Told A (s.now s.lists d l) F' (d0 + 1) := kept_raw is l
  have e := enters (s.now s.lists d l) (Told A (s.now s.lists d l) F' (d0 + 1)) (fun u h => ⟨_, h⟩) (held_calls R on).toStill
  have three (j) (h : j < 3) : j < m.size fr := by rw [R.size, fc, slots]; exact h
  have var (l j w) (h : j < 3) (q : Kept (Raw A s F' (d0 + 1) d) l w) : (m.get fr j w).1 = Vars.of #[.obj (.cls c) d .unbound, x, y] j := by
    rw [K] at q; exact (held_locals R (s := s.now s.lists d l) (F := F) (d0 := d0 + 1) (fr := fr)).read _ j w (three j h) q
  refine ⟨fr, Raw A s F' (d0 + 1) d, Past A (s.now s.lists d l) F fr, ?_⟩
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
    held := fun t q => by rw [K] at q; exact ⟨_, _, q⟩
    again := fun t deep q => held_again R no deep q }

/-- **The getter opens its frame** as `value_call` asks, from any memory `h`. -/
theorem held_gated [KindReads i] {c d g e gl bu ve : U} {args : Array Value} {ci : ClassFacts} {code : Block → Prop} {len : Nm} {ex : LeanPython.VM.E} {bad : Bool} (cls : X.classes c = some ci) (simple : ci.Simple)
    (tame : X.tame c) (is : s.isDict d) (known : s.isList e) (fn : X.Func gl bu g 1 1 code) (len_ : X.Len gl bu len) (room : d0 < X.limit) (more : bad = true → 2 ≤ s.left) (mild : bad = true → X.mild ve)
    (raises : bad = true → Raising m A gl bu ex ve args) (h : Heap) (l l1 l2 : Pairs) (k' : Array Value) (w : W) (hw : Told A (s.now h d l) F d0 w) : ∃ b, code b ∧ ∃ fr S Q E EQ,
      Gated m (i c d .unbound) d g d0 (.obj (.cls c) d .unbound) e ci.free (X.good T s.isList s.isDict) (X.quiet s.isList s.isDict) Easy (X.quiet s.isList s.isDict) (fun l k => Told A (s.now (h.at e k) d l) F d0) b len ex
        (Thrown (fun s => Told A s F d0) ((s.now (h.at e k') d l2).less 1) ve args) bad l l1 l2 (h e) k' fr S Q E EQ w := by
  obtain ⟨fd, fn, glo, bui, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := held_enters R (s := s.now h d l) (args := #[.obj (.cls c) d .unbound]) fn usual (one_fit (.inst tame is)) hw room
  refine ⟨_, body, ?_⟩
  let F' := opened F fr (Vars.of #[.obj (.cls c) d .unbound])
  have on : F' fr ≠ none := on_ F fr _
  let S (u : Dict) (k : Array Value) := Raw A { s with lists := h.at e k } F' (d0 + 1) d u
  have K (l k) : Kept (S · k) l = Told A (s.now (h.at e k) d l) F' (d0 + 1) := kept_raw (s := { s with lists := h.at e k }) is l
  have z := enters (s.now (h.at e k') d l2) (Told A (s.now (h.at e k') d l2) F' (d0 + 1)) (fun u h => ⟨_, h⟩) (held_calls R on).toStill
  have K0 : Kept (S · (h e)) l = Told A (s.now h d l) F' (d0 + 1) := by rw [K, Heap.at_self]
  have one : 0 < m.size fr := by rw [R.size, fc, slots]; decide
  refine ⟨fr, S, Past A (s.now (h.at e k') d l2) F fr, Thrown (fun s => Told A s F' (d0 + 1)) (s.now (h.at e k') d l2) ve args,
    Thrown (fun s => Past A s F fr) ((s.now (h.at e k') d l2).less 1) ve args, ?_⟩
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
    quits := fun b e => held_quits R (s := s.now (h.at _ k') d l2) (more b) (mild b) e
    again' := fun _ e t deep ⟨a, x, is, na, nx, was, q⟩ => ⟨a, x, is, na, nx, was.elim fun _ => held_before R no, held_again R no deep q⟩
    held := fun t q => by rw [K] at q; exact ⟨_, _, q⟩
    again := fun t deep q => held_again R no deep q }

/-- **`weighted` opens its frame** as `weighted_call` asks. -/
theorem held_summed {g xs gl bu : U} {code : Block → Prop} {len : Nm} {ns : Array Int} (known : s.isList xs) (is : s.lists xs = ns.map Value.int) (fn : X.Func gl bu g 1 3 code)
    (len_ : X.Len gl bu len) (room : d0 < X.limit) (w : W) (hw : Told A s F d0 w) : ∃ b, code b ∧ ∃ fr Fit K Q, Summed m g xs d0 ns (Told A s F d0) b len fr Fit K Q w := by
  obtain ⟨fd, fn, glo, bui, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := held_enters R (args := #[.list xs]) fn usual (one_fit (.list known)) hw room
  refine ⟨_, body, ?_⟩
  have on (σ) : opened F fr σ fr ≠ none := on_ F fr σ
  have three_ : Vars.of #[.list xs] = three (.list xs) .unbound .unbound := by funext j; rcases j with _ | _ | _ | j <;> rfl
  have z := enters s (Told A s (opened F fr (three (.list xs) (.int ns.size) (.int (weight ns ns.size)))) (d0 + 1)) (fun u h => ⟨_, h⟩) (held_calls R (on _)).toStill
  rw [three_] at z
  refine ⟨fr, X.quiet s.isList s.isDict, fun σ => Told A s (opened F fr σ) (d0 + 1), Past A s F fr, ?_⟩
  exact {
    toEnters := z
    code := by rw [R.body, fc]
    size := by rw [R.size, fc, slots]
    locals := held_locals R
    calls := fun σ => held_calls R (on σ)
    length := fun σ => held_length R (fg.trans glo) (fb.trans bui) len_
    holds := fun σ => held_is fun _ w a => (R.holds _ xs w known a).trans is
    holds_keeps := fun σ => held_keeps fun L => R.holds_keeps L xs
    turns := fun _ _ => .small rfl
    sums := fun _ _ => .small rfl
    held := fun t q => ⟨_, _, q⟩
    again := fun t deep q => held_again R no deep q }

/-- **`mixed` opens its frame** as `mixed_call` asks, and in it `weighted` and the getter open theirs. -/
theorem held_opened [KindReads i] {f c d dd g wf xs a e gl bu ve : U} {args : Array Value} {ci : ClassFacts} {code codeS codeG : Block → Prop} {n len wn : Nm} {ex : LeanPython.VM.E} {bad : Bool} {items l : Pairs}
    {h : Heap} {ns : Array Int} (cls : X.classes c = some ci) (simple : ci.Simple) (getter : ci.Getter X m.isProp n g) (tame : X.tame c) (is : s.isDict d) (is' : s.isDict dd) (ne : d ≠ dd) (kx : s.isList xs)
    (ke : s.isList e) (hx : h xs = ns.map Value.int) (at_ : s.dicts dd = items) (no_ : look l (key n) = none)
    (fn : X.Func gl bu f 3 5 code) (fnS : X.Func gl bu wf 1 3 codeS) (fnG : X.Func gl bu g 1 1 codeG) (len_ : X.Len gl bu len) (target : X.Finds gl bu wn (.func wf)) (room : d0 + 1 < X.limit) (more : bad = true → 3 ≤ s.left)
    (mild : bad = true → X.mild ve) (raises : bad = true → Raising m A gl bu ex ve args) (l1 l2 : Pairs) (w : W) (hw : Told A (s.now h d l) F d0 w) : ∃ b bS bG, (code b ∧ codeS bS ∧ codeG bG) ∧ ∃ fr D Q E EQ,
      Opened m (i c d .unbound) d dd f d0 (fun l h => Told A (s.now h d l) F d0) fr dd g wf xs a e (.obj (.cls c) d .unbound) n items l l1 l2 h ns s.isList ci.free (X.good T s.isList s.isDict) (X.good T s.isList s.isDict) (X.quiet s.isList s.isDict) Easy (X.quiet s.isList s.isDict) Easy
        (X.quiet s.isList s.isDict) (X.quiet s.isList s.isDict) (X.quiet s.isList s.isDict) len wn b bS bG ex
        (Thrown (fun s => Told A s F d0) ((s.now ((h.grow a (.int (weight ns ns.size))).grow e (.int 7)) d l2).less 2) ve args) bad D Q E EQ w := by
  obtain ⟨fd, fn, glo, bui, usual, slots, body⟩ := fn
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := held_enters R (s := s.now h d l) (args := #[.list xs, .dict dd, .obj (.cls c) d .unbound]) fn usual (three_fit (.list kx) (.dict is') (.inst tame is)) hw (by omega)
  obtain ⟨fS, fnS, gS, bS, uS, sS, bodyS⟩ := fnS
  obtain ⟨fG, fnG, gG, bG, uG, sG, bodyG⟩ := fnG
  refine ⟨_, fS.code.body, fG.code.body, ⟨body, bodyS, bodyG⟩, ?_⟩
  have on (σ) : opened F fr σ fr ≠ none := on_ F fr σ
  let obj := Value.obj (.cls c) d .unbound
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
      fun w ⟨σ, q⟩ => ⟨σ, (held_calls R (on σ)).quiet_keeps w q⟩,
      fun p w ⟨σ, q⟩ => ⟨σ, (held_calls R (on σ)).pos_keeps p w q⟩⟩
  rw [five_] at z
  refine ⟨fr, D, Past A (s.now last d l2) F fr, Thrown (fun s => Told A s (opened F fr (five (.list xs) (.dict dd) obj (.int (weight ns ns.size)) .unbound)) (d0 + 1)) ((s.now last d l2).less 1) ve args,
    Thrown (fun s => Past A s F fr) ((s.now last d l2).less 2) ve args, ?_⟩
  exact {
    toEnters := by simp only [K]; exact z
    code := by rw [R.body, fc]
    mixes := {
      size := by rw [R.size, fc, slots]
      locals := fun l h => by simp only [K]; exact held_locals R (s := s.now h d l)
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
      obtain ⟨b, eq, rest⟩ := held_gated R (code := (· = fG.code.body)) cls simple tame is ke ⟨fG, fnG, gG, bG, uG, sG, rfl⟩ len_ room (fun b => Nat.lt_of_succ_lt (more b)) mild raises _ l l1 l2
        (((h.grow a (.int (weight ns ns.size))) e).push (.int 7)) w q
      subst eq
      simp only [K]; exact rest
    passes := fun b e => held_through R (mild b) e
    quits := fun b e => held_quits R (Nat.le_sub_of_add_le (more b)) (mild b) e
    again' := fun _ e t deep ⟨a, x, is, na, nx, was, q⟩ => ⟨a, x, is, na, nx, was.elim fun _ => held_before R no, held_again R no deep q⟩
    held := fun t σ q => by rw [K] at q; exact ⟨_, _, q⟩
    again := fun t deep q => held_again R no deep q }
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
theorem raising_of {gl bu ve : U} {n : Nm} (keeps : X.Keeps ve) (finds : X.Finds gl bu n (.cls ve)) (p p' : Nat) (v : Value) (small : light v = true) :
    Any.Raising python A gl bu (.call p (.glob n p') #[.const v]) ve #[v] := by
  intro s F d fr on g b more w hw
  have fits : X.quiet s.isList s.isDict v := .small small
  obtain ⟨ci, qD, gD, cls, only, made, rec, rec', arg, owner, others⟩ := keeps
  obtain ⟨e, t, run, new⟩ := makes_raised (fr := fr) (news_iff.2 (Any.held_news R (G := fun _ => F))) (errors_iff.2 (Any.held_errors R (F := F) (d0 := d))) more
    (fun s => keeping_iff.2 (Any.held_keeping R cls only made rec rec' arg owner others)) (fun s => calls_iff.2 (Any.held_calls R on)) (p := p) (p' := p') (named_iff.2 (Any.held_named R g b finds)) v fits w hw
  exact ⟨e, t, by rw [← got_iff] at run; simp only [python]; exact run, new⟩
/-- **A call whose body makes what its caller cannot name beforehand**: what the body gives, the call gives, and the caller has its frames and its depth again. -/
theorem makes_call {r : U} {fd : FuncData} {args : Array Value} {Φ : Value → Stock → Prop} (fn : X.funcs r = some fd) (usual : Usual fd.code.info args.size) (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (room : d0 < X.limit)
    (body : ∀ fr, F fr = none → fr.code = fd.code → fr.globals = fd.globals → fr.builtins = fd.builtins →
      Makes (fun s => Any.Told A s (opened F fr s.vars) (d0 + 1)) { s with vars := Vars.of args } (bodyFrom fr fr.code.body 0) Φ) :
    Makes (fun s => Any.Told A s F d0) s (callFunc r args #[]) Φ := by
  intro w hw
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := Any.held_enters R fn usual fits hw room
  have on (σ) : opened F fr σ fr ≠ none := Any.on_ F fr σ
  have still (t : Stock) : Any.Still python fr (Any.Told A t (opened F fr t.vars) (d0 + 1)) := (Any.held_calls R (on _)).toStill
  have e0 := enters_iff.2 (enters s (Any.Told A s (opened F fr s.vars) (d0 + 1)) (fun u h => ⟨_, h⟩) (still s))
  obtain ⟨w1, w2, us, op, deep, lim, start⟩ := e0.opened
  obtain ⟨v, t, u, run, is, ut⟩ := body fr no fc fg fb _ (e0.still.untraced_keeps _ start)
  have e := enters_iff.2 (enters t (Any.Told A t (opened F fr t.vars) (d0 + 1)) (fun u h => ⟨_, h⟩) (still t))
  obtain ⟨z, all, deep', back⟩ := call_in_at r args #[] fr d0 v _ _ (Any.Past A t F fr) e.still e.still' w w1 w2 us op deep lim start u run ut ⟨_, _, ut⟩ e.ended
    (fun w => (R.written d0 w).1) e.look e.back e.calm
  exact ⟨v, t, z, all, is, Any.held_again R no deep' back⟩
/-- **A callback leaves the frame of its caller.** `me` runs, and calls a value that is a function in Python. Whatever the body of this function is, if the laws can follow it to its end by a value (`Makes`, in its own frame), the call ends in a world where the variables of `me` are what they were, and so are those of every frame that is told;
`Φ` says what became of the lists. Nothing of the kind is asked of the callback: it follows, because a body is followed in a world that tells of all frames. Not here: a callback of which nothing is known, a built-in function, a class; one that raises; one that `Usual` leaves out (captured variables, a generator, arguments left to their defaults); and one that traces, whose body the laws do not follow. -/
theorem callback_spares {me : Frame} {σ : Vars} (runs : F me = some σ) {h : U} {fd : FuncData} {args : Array Value} {Φ : Value → Stock → Prop} (fn : X.funcs h = some fd) (usual : Usual fd.code.info args.size)
    (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (room : d0 < X.limit)
    (body : ∀ fr, F fr = none → fr.code = fd.code → fr.globals = fd.globals → fr.builtins = fd.builtins →
      Makes (fun s => Any.Told A s (opened F fr s.vars) (d0 + 1)) { s with vars := Vars.of args } (bodyFrom fr fr.code.body 0) Φ) {w : World} (hw : Any.Told A s F d0 w) :
    ∃ v s' t, view (callV me (.func h) args) w = .ok v t ∧ Φ v s' ∧ Any.Told A s' F d0 t ∧
      ∀ i (n : String) (p : Nat), i < me.code.info.slotNames.size → σ i ≠ .unbound → ∃ u, view (eval me (.loc i n p)) t = .ok (σ i) u ∧ Any.Told A s' F d0 u := by
  have on : F me ≠ none := by rw [runs]; nofun
  have st := calls_iff.2 (Any.held_calls R (s := s) (d0 := d0) on)
  have h1 := st.quiet_keeps _ hw
  obtain ⟨v, s', t, run, is, ht⟩ := makes_call R fn usual fits room body _ (st.room_keeps _ h1)
  refine ⟨v, s', t, ?_, is, ht, fun i n p lt some_ => ?_⟩
  · rw [callV.eq_def]
    simp only [view_bind, says_of attending _ _ (st.quiet _ hw), says_of stackLow _ _ (st.room _ h1), End.next, Bool.false_eq_true, ↓reduceIte]
    rw [callFunc.eq_1] at run; exact run
  · have same : opened F me σ = F := by funext f; unfold opened; split <;> simp_all
    have loc := does_loc_eval (locals_iff.2 (Any.held_locals R (F := F) (fr := me) (s := s') (d0 := d0))) (n := n) (p := p) lt some_ t (by rw [same]; exact ht)
    rw [same] at loc; exact loc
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

/-- **What a call of `mixed` finds in its module**, and in the interpreter around it: `mixed`, `weighted` and the getter with their code, the class and its property, the two names. All of it is looked at, never assumed
of a later moment: that it stays is in the laws, which speak of `Facts`. `c`: `Gate`, `f`: `mixed`, `wf`: `weighted`, `g`: the getter. -/
structure Callee (X : Facts) (gl bu f wf g c : U) (ci : ClassFacts) (wn len app n calls noted cell fail : Nm) (ka kb : String) (ha : Plain ka) (hb : Plain kb) (exc : LeanPython.VM.E) : Prop where
  mixed_ : X.Func gl bu f 3 5 (MixedCode wn app n len (.str ka (h := ha)) (.str kb (h := hb)))
  weighted_ : X.Func gl bu wf 1 3 (SumCode len)
  getter_ : X.Func gl bu g 1 1 (GetCode calls noted cell fail len app exc)
  class_ : X.classes c = some ci
  simple : ci.Simple
  tame : X.tame c
  property_ : ci.Getter X (exactly · propT) n g
  names : Names ci.free calls noted cell fail
  append_ : app.h = appendH
  weigh_ : X.Finds gl bu wn (.func wf)
  len_ : X.Len gl bu len
/-- **What the module holds once it has run**, for a call of `run`, which makes the lists, the dict and the instance, and calls `mixed`: `run` and `__init__` with their code besides, the names that `run` reads.
`r`: `run`, `ve`: `ValueError`. -/
structure Module (X : Facts) (gl bu r f wf g c ve : U) (ci : ClassFacts) (gate mix error wn len app n calls noted cell fail : Nm) (ka kb : String) (ha : Plain ka) (hb : Plain kb) (exc : LeanPython.VM.E) : Prop extends
    Callee X gl bu f wf g c ci wn len app n calls noted cell fail ka kb ha hb exc where
  run_ : X.Func gl bu r 2 7 (RunCode gate mix error ka kb ha hb)
  init_ : X.Func gl bu ci.init 3 3 (InitCode calls noted cell fail)
  ordinary : ci.ordinary = true
  new_ : ∃ qD, X.records ci.new_ = some qD ∧ isCls qD.owner objectT = true
  other : key n ∉ [key calls, key noted, key cell, key fail]
  keys : same (.str ka (h := ha)) (.str kb (h := hb)) = false
  gate_ : X.Finds gl bu gate (.cls c)
  mix_ : X.Finds gl bu mix (.func f)
  error_ : X.Finds gl bu error (.cls ve)

/-- **`mixed([2, -1, 4], {"a": a, "b": b}, gate)`, called from any frame** (`G`: the frames that run, `s.vars`: the variables of the last), with no hypothesis on a frame: its value, and no object is made, or, where
`gate.fail` is true, **an exception that is new**, of the class `ve`, with the arguments that `raise` gave it; what lived and is not written is as it was, the exceptions made earlier too. -/
theorem mixed_told {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (R : Runtime X T Easy A) {gl bu f wf g c ve : U} {args : Array Value} {ci : ClassFacts}
    {wn len app n calls noted cell fail : Nm} {ka kb : String} {ha : Plain ka} {hb : Plain kb} {exc : LeanPython.VM.E}
    (M : Callee X gl bu f wf g c ci wn len app n calls noted cell fail ka kb ha hb exc) (other : key n ∉ [key calls, key noted, key cell, key fail]) (keys : same (.str ka (h := ha)) (.str kb (h := hb)) = false) {G : Vars → Frame → Option Vars} {d0 : Nat} (room : d0 + 1 < X.limit) {bad : Bool}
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
    (exc := exc) (len := len) (wn := wn) (app := app) (n := n) (wf := wf) (g := g) (d0 := d0) (T := X.good T) (Fit := X.quiet) (Easy := Easy) M.names
    (fun _ _ e => fresh_before M.names e bad (fun _ h => .small h) (R.easy _ rfl) (R.easy _ rfl)) rfl rfl keys M.append_ (fun _ _ _ h => .small h) (fun _ _ _ h => .list h) taken written
    fun s xs dd d a1 b1 lx ldd ld la lb two one three _ enough w hw => ?_
  have ne : d ≠ dd := fun e => by rw [e, two] at three; simp [fresh] at three
  have no_ : look (fresh calls noted cell fail a1 bad) (key n) = none := by
    have h := other
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    have ne {j : Nm} (h : key n ≠ key j) : same (key j) (key n) = false := by rw [Bool.eq_false_iff]; exact fun e => h ((same_iff (plain_key j) (plain_key n)).1 e).symm
    simp [look, ne h.1, ne h.2.1, ne h.2.2.1, ne h.2.2.2]
  obtain ⟨b, bS, bG, ⟨e1, e2, e3⟩, fr, D, Q, E, EQ, h⟩ := Any.held_opened R (code := (· = fd.code.body)) (codeS := (· = fd'.code.body)) (codeG := (· = fd''.code.body)) (a := a1) (e := a1) (h := s.lists) (ns := #[2, -1, 4]) M.class_ M.simple M.property_ M.tame ld ldd ne lx la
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
      t.dicts d = counted (fresh calls noted cell fail a bad) calls noted 0 #[.int 1, .int 12] ∧ t.excs = s.excs ∧ t.handled = s.handled ∧ (∀ u, s.live u → t.lists u = s.lists u ∧ t.dicts u = s.dicts u) ∧ t.left + runCost shared bad = s.left := by
  obtain ⟨fd, fn, glo, bui, usual, slots, code⟩ := M.run_
  refine makes_call R fn usual (Any.two_fit (.small rfl) (.small rfl)) (by omega) fun fr no fc fg fb => ?_
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, ns, nf, na, nb, ng, nr, na', l0, l1, l2, l3, l4, s0, s1, s2, s3, s4, code⟩ := code
  rw [fc, code]
  obtain ⟨qD, rec, owner⟩ := M.new_
  have taken : Waits := R.taken
  have written (d) : Depths d := ⟨fun w => (R.written d w).1, fun w => (R.written d w).2⟩
  have on (σ) : opened F fr σ fr ≠ none := Any.on_ F fr σ
  have globals := fg.trans glo
  have builtins := fb.trans bui
  let P (s : Stock) := Any.Told A s (opened F fr s.vars) (d0 + 1)
  have runner : Any.Runner python shop fr P (X.good T) X.quiet c ci.init ci.new_ f ve qD gate mix error := {
    size := by rw [R.size, fc, slots]
    news := Any.held_news R (G := fun σ => opened F fr σ)
    locals := fun s => Any.held_locals R (s := s)
    tuple_ := fun _ _ _ h => .tuple h
    list_ := fun _ _ _ h => .list h
    inst := fun _ _ _ h => .inst M.tame h
    calls := fun s => Any.held_calls R (on _)
    shows := fun s => Any.held_shows R
    classes := fun s => Any.held_classes R M.class_ M.simple M.ordinary rec owner
    gate_ := fun s => Any.held_named R globals builtins M.gate_
    mixed_ := fun s => Any.held_named R globals builtins M.mix_
    value_ := fun s => Any.held_named R globals builtins M.error_
    handles := fun s e more met => Any.held_handles R (on _) more mild met
    drops := fun s s' e met under_ => Any.held_drops R mild met under_
    forget := fun s0 s a x args w0 w h0 under_ na nx h => Any.held_unsaid R h0 under_ na nx h }
  have fills : Fills P c ci.init calls noted cell fail bad := by
    obtain ⟨fd, fn, a, b, us, sl, q, p1, p2, p3, p4, q1, q2, q3, q4, q5, q6, self, nc, nf, lines, susp, code⟩ := M.init_
    refine fills_call (q := q) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) (q1 := q1) (q2 := q2) (q3 := q3) (q4 := q4) (q5 := q5) (q6 := q6) (self := self) (nc := nc) (nf := nf) (lines := lines) (susp := susp) (T := X.good T) (Fit := X.quiet) (Easy := Easy) M.names (fun _ _ _ h => .small h) (fun _ _ _ h => .list h) taken (written (d0 + 1)) fun s d a' ld la w hw => ?_
    obtain ⟨b, eq, fr, S, Q, h⟩ := Any.held_inits R (code := (· = fd.code.body)) (x := .list a') (y := .bool bad) M.class_ M.simple ld M.tame (.list la) (.small rfl) ⟨fd, fn, a, b, us, sl, rfl⟩ (by omega) (fresh calls noted cell fail a' bad) w hw
    rw [eq, code] at h; exact ⟨fr, S, Q, inits_iff.2 h⟩
  have mixing : Mixing P c f calls noted cell fail bad ve args (.str ka (h := ha)) (.str kb (h := hb)) := mixed_told R M.toCallee M.other M.keys (by omega) mild raises
  exact run_ends (runner_iff.2 runner) (s := { s with vars := Vars.of #[.bool shared, .bool bad] }) M.keys fills mixing rfl enough

/-- `run_call` where `value` raises `ValueError(v)`, `v` a constant: nothing is asked of `raise`, only what the class is (`Facts.Keeps`). -/
theorem run_call_error {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (R : Runtime X T Easy A) {gl bu r f wf g c ve : U} {v : Value} {p p' : Nat} {ci : ClassFacts}
    {gate mix error wn len app n calls noted cell fail : Nm} {ka kb : String} {ha : Plain ka} {hb : Plain kb}
    (M : Module X gl bu r f wf g c ve ci gate mix error wn len app n calls noted cell fail ka kb ha hb (.call p (.glob error p') #[.const v])) (keeps : X.Keeps ve) (mild : X.mild ve) (small : light v = true) {s : Stock}
    {F : Frame → Option Vars} {d0 : Nat} (room : d0 + 2 < X.limit) (shared bad : Bool) (enough : runCost shared bad ≤ s.left) :
    Makes (fun s => Any.Told A s F d0) s (callFunc r #[.bool shared, .bool bad] #[]) fun v t => ∃ a b d, (¬s.live a ∧ ¬s.live d ∧ if shared then b = a else b ≠ a ∧ ¬s.live b) ∧
      v = .tuple #[if bad then .none else .tuple #[.int (if shared then 3 else 1), .bool shared], .bool bad, .list a, .list b] ∧
      t.lists a = #[.int 1, .int 12, .int 7] ∧ t.lists b = (if shared then #[.int 1, .int 12, .int 7] else #[.int 1]) ∧
      t.dicts d = counted (fresh calls noted cell fail a bad) calls noted 0 #[.int 1, .int 12] ∧ t.excs = s.excs ∧ t.handled = s.handled ∧ (∀ u, s.live u → t.lists u = s.lists u ∧ t.dicts u = s.dicts u) ∧ t.left + runCost shared bad = s.left :=
  run_call R M room shared bad enough mild fun _ => raising_of R keeps M.error_ p p' v small

-- ------------------------------------------------------------
-- Lists that hold lists
-- ------------------------------------------------------------

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (R : Runtime X T Easy A) {s : Stock} {F : Frame → Option Vars} {d0 : Nat}
include R
/-- What `left_right` and `row_append` ask, of the lists that live. -/
theorem told_rows {fr : Frame} {σ : Vars} {rows : U} (var : σ 0 = .list rows) (size : 0 < fr.code.info.slotNames.size) :
    Held fr rows (X.quiet s.isList s.isDict) (fun h => Any.Told A { s with lists := h } (opened F fr σ) d0) s.isList :=
  held_iff.2 {
    grows := fun h r is => Any.held_grows R (s := { s with lists := h }) (Any.on_ F fr σ) is
    holds := fun h r w is ⟨_, a, _⟩ => R.holds _ r w is a
    holds_keeps := fun h r => Any.held_keeps (s := { s with lists := h }) fun L => R.holds_keeps L r
    var := fun h w q => ((Any.held_locals R (s := { s with lists := h }) (F := F) (fr := fr)).read σ 0 w (by rw [R.size]; exact size) q).trans var
    var_keeps := fun h => (Any.held_locals R (s := { s with lists := h }) (F := F) (fr := fr)).read_keeps σ 0 }

/-- What `makes_twice` and `makes_apart` ask, in a frame that runs: `[[]] * 2` makes a list that holds one new list twice. -/
theorem told_twice {fr : Frame} (on : F fr ≠ none) {p : Nat} (more : 3 ≤ s.left) : Makes (fun s => Any.Told A s F d0) s (quick evalB fr (.bin p .mult (.list #[.list #[]]) (.const (.int 2)))) fun v s' =>
    ∃ r m a, v = .list r ∧ ¬s.live r ∧ ¬s.live a ∧ ¬s.live m ∧ r ≠ a ∧ s' = ((s.list a #[]).list m #[.list a]).list r #[.list a, .list a] :=
  makes_twice (news_iff.2 (Any.held_news R (G := fun _ => F))) (fun _ _ _ h => .list h) more (fun _ => calls_iff.2 (Any.held_calls R on)) (fun _ _ w ⟨_, a, _⟩ is => R.holds _ _ w is a)
    fun _ _ => Any.held_keeps fun L => R.holds_keeps L _

/-- **`def f(rows): rows[i].append(v); return rows[j]`, called**, with no hypothesis on a frame: the list `rows`, `a` and what they hold live; the call gives the list `b`, and the lists hold
`s.lists.grow a v`. -/
theorem left_right_call {r rows a b : U} {fd : FuncData} {i j : Int} {k k' p1 p2 p3 p4 q1 q2 : Nat} {nr : String} {n : Nm} {v : Value} {lines : Array Nat} {susp : Bool} (fn : X.funcs r = some fd)
    (usual : Usual fd.code.info 1) (slots : 0 < fd.code.info.slotNames.size) (room : d0 < X.limit)
    (code : fd.code.body = .mk #[.expr (.meth p1 p2 (.sub p3 (.loc 0 nr q1) (.const (.int i))) n #[.const v]), .ret (.sub p4 (.loc 0 nr q2) (.const (.int j)))] lines susp)
    (name : n.h = appendH) (at_ : spot i (s.lists rows).size = some k) (there : (s.lists rows)[k]? = some (.list a)) (at' : spot j (s.lists rows).size = some k')
    (there' : (s.lists rows)[k']? = some (.list b)) (apart : rows ≠ a) (short : (s.lists a).size < 0x20000) (kr : s.isList rows) (ka : s.isList a) (fits : X.quiet s.isList s.isDict v) :
    Makes (fun s => Any.Told A s F d0) s (callFunc r #[.list rows] #[]) fun x t => x = .list b ∧ t = { s with vars := Vars.of #[.list rows], lists := s.lists.grow a v } := by
  refine makes_call R fn usual (Any.one_fit (.list kr)) room fun fr _ fc _ _ => ?_
  intro w hw
  rw [fc, code]
  obtain ⟨u, run, pu⟩ := left_right (told_rows R (s := { s with vars := Vars.of #[.list rows] }) (F := F) (d0 := d0 + 1) (fr := fr) (σ := Vars.of #[.list rows]) rfl (by rw [fc]; exact slots)) name at_ there at' there' apart short
    fits kr ka (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) (q1 := q1) (q2 := q2) (nr := nr) (lines := lines) (susp := susp) w hw
  exact ⟨_, _, u, run, ⟨rfl, rfl⟩, pu⟩
end

-- ------------------------------------------------------------
-- The laws hold together
-- ------------------------------------------------------------

namespace Model
/-- A world: what the lists, the dicts, the cells of captured variables and the variables of the frames are, how many cells and frames were made, the depth, the exception that waits, the one that is
handled, the arguments of the exceptions, how many objects were counted, and whether a finalizer has given the alert. -/
structure Store where
  lists : Heap
  cells : U → Dict
  held : U → Value
  vars : Frame → Vars
  made : Nat
  frames : Nat
  depth : Nat
  pending : Value
  handled : Value
  excs : U → Option (Array Value)
  ticks : Nat
  alert : Bool
  /-- The function in Lean that was made last, and its cell. -/
  native : Option (U × NFn) := none
  /-- The program that waits in a cell (`Model.lodge`). -/
  begun : Option (U × (Frame → VM.M Value)) := none
  /-- The frame that was entered last. -/
  current : Option Frame := none

/-- **The values whose end runs code there**: an instance of a class of which nothing is known, which may have `__del__`, and what holds such a one, wherever: a list, a dict, a tuple, the attributes of an
instance and what its slots hold, the arguments of an exception; and a function that nothing else keeps, of which nothing more is known. -/
inductive Loud (X : Facts) (lists : Heap) (cells : U → Dict) (excs : U → Option (Array Value)) : Value → Prop where
  | inst {c d : U} {p : Value} : ¬X.tame c → ¬X.mild c → Loud X lists cells excs (.obj (.cls c) d p)
  | attrs {c p v : Value} {d : U} : v ∈ (cells d).vals ∨ v ∈ (cells d).slots → Loud X lists cells excs v → Loud X lists cells excs (.obj c d p)
  | args {c v : Value} {d x : U} {a : Array Value} : excs x = some a → v ∈ a → Loud X lists cells excs v → Loud X lists cells excs (.obj c d (.exc x))
  | list {r : U} {v : Value} : v ∈ lists r → Loud X lists cells excs v → Loud X lists cells excs (.list r)
  | dict {r : U} {v : Value} : v ∈ (cells r).vals ∨ v ∈ (cells r).slots → Loud X lists cells excs v → Loud X lists cells excs (.dict r)
  | tuple {a : Array Value} {v : Value} : v ∈ a → Loud X lists cells excs v → Loud X lists cells excs (.tuple a)
  | func {r : U} : ¬X.kept r → Loud X lists cells excs (.func r)
/-- Some lists, dicts and exceptions that hold nothing but quiet values, of the same ones. -/
structure Calm (X : Facts) (lists : Heap) (cells : U → Dict) (excs : U → Option (Array Value)) (il id ix : U → Prop) : Prop where
  lists : ∀ r, il r → ∀ v ∈ lists r, X.quiet il id v
  dicts : ∀ r, id r → ∀ v, v ∈ (cells r).vals ∨ v ∈ (cells r).slots → X.quiet il id v
  excs : ∀ x a, ix x → excs x = some a → ∀ v ∈ a, X.quiet il id v
section
variable {X : Facts} {lists : Heap} {cells : U → Dict} {excs : U → Option (Array Value)} {il id ix : U → Prop}
/-- **The end of a quiet value runs no code**: `Quiet` is right, for this machine. -/
theorem Calm.quiet (k : Calm X lists cells excs il id ix) {v : Value} (l : Loud X lists cells excs v) : ¬X.quiet il id v := by
  induction l with
  | inst t _ => rintro (h | _ | _ | _ | ⟨h, _⟩ | _); cases h; exact t h
  | attrs m _ ih => rintro (h | _ | _ | _ | ⟨_, h⟩ | _); cases h; exact ih (k.dicts _ h _ m)
  | args _ _ _ _ => rintro (h | _); cases h
  | list m _ ih => rintro (h | h); cases h; exact ih (k.lists _ h _ m)
  | dict m _ ih => rintro (h | _ | h); cases h; exact ih (k.dicts _ h _ m)
  | tuple m _ ih => rintro (h | _ | _ | h); cases h; exact ih (h _ m)
  | func n => rintro (h | _ | _ | _ | _ | h); cases h; exact n h
/-- Nor does the end of an exception that is told. -/
theorem Calm.exc (k : Calm X lists cells excs il id ix) {ve a x : U} (mild : X.mild ve) (ha : id a) (hx : ix x) : ¬Loud X lists cells excs (.obj (.cls ve) a (.exc x)) := by
  rintro (⟨_, h⟩ | ⟨m, l⟩ | ⟨e, m, l⟩)
  · exact h mild
  · exact k.quiet l (k.dicts _ ha _ m)
  · exact k.quiet l (k.excs _ _ hx e _ m)
end

namespace Store
noncomputable def cell (w : Store) (r : U) (d : Dict) : Store := { w with cells := under w.cells r d }
noncomputable def var (w : Store) (fr : Frame) (σ : Vars) : Store := by classical exact { w with vars := fun f => if f = fr then σ else w.vars f }
def Loud (X : Facts) (w : Store) : Value → Prop := Model.Loud X w.lists w.cells w.excs
/-- A value of `p` ends: a finalizer gives the alert. -/
noncomputable def ends (X : Facts) (w : Store) (p : Value → Prop) : Store := by classical exact if ∃ v, p v ∧ w.Loud X v then { w with alert := true } else w
theorem ends_held (X : Facts) (w : Store) (p : Value → Prop) : (w.ends X p).held = w.held := by unfold ends; split <;> rfl
theorem ends_some {X : Facts} {w : Store} {p : Value → Prop} {v : Value} (h : p v) (l : w.Loud X v) : (w.ends X p).alert = true := by unfold ends; rw [ite_eq_left ⟨v, h, l⟩]
theorem ends_none {X : Facts} {w : Store} {p : Value → Prop} (h : ∀ v, p v → ¬w.Loud X v) : w.ends X p = w := by unfold ends; exact ite_eq_right fun ⟨v, a, b⟩ => h v a b
/-- What the dict held before may end. -/
noncomputable def write (X : Facts) (r : U) (d : Dict) (w : Store) : Store := (w.ends X (· ∈ (w.cells r).vals)).cell r d
end Store

open Classical in
noncomputable def storage (X : Facts) : Memory Store U where
  find := machine.find
  push := Dict.push
  set d i v := { d with vals := d.vals.set! i v }
  erase := Dict.eraseAt
  read r w := (w.cells r, w)
  modify r f w := w.write X r (f (w.cells r))
  loop r _ k w := some (place (w.cells r) k, w)
  room r w := if (w.cells r).vals.size < 0x20000 then some w else none
  has r i v w := (decide (i < (w.cells r).vals.size ∧ (w.cells r).vals[i]! = v), w)
  order w := (true, w)
  letGo v w := w.ends X (· = v)
  wait e w := { w.ends X (· = w.pending) with pending := e }
  take w := (w.pending, { w with pending := .none })

open Classical in
/-- A machine that finds what `X` says. The frame that a call opens has a number, the count of the frames, so it is none of those before.
**It has the parts whose laws were once asked wrongly.** A write lets go of what stood there, and the end of a frame of its variables: where a finalizer runs, `alert` is given (`Loud`, `Store.ends`). A variable
that is a cell gives what the cell holds. An exception that waits is seen by `refusal`. **What `raise` has makes a new exception each time**, an instance of `ve` in two cells that are taken from `names`, and those
made earlier keep their arguments. **It counts as the interpreter does**: from the 1024th object on, `attending`. -/
noncomputable def running (X : Facts) (names : Nat → U) (ve : U) (args : Array Value) : Machine Store Frame U where
  mem := storage X
  attending w := (w.alert || decide (1024 ≤ w.ticks), w)
  tracing w := (false, w)
  stackLow w := (false, w)
  listOpen w := (false, w)
  hailed w := (false, w)
  frameObj _ w := (false, w)
  setPos _ w := w
  getPos w := (0, w)
  args _ _ w := (#[], w)
  get f i w := (match w.vars f i with | .cell u => w.held u | v => v, w)
  set f i v w := (w.ends X (· = w.vars f i)).var f ((w.vars f).set i v)
  setInt f i n w := if number (w.vars f i) then (true, w.var f ((w.vars f).set i (.int n))) else (false, w)
  rdList r w := (w.lists r, w)
  push r v w := if (w.lists r).size < 0x20000 then some { w with lists := w.lists.grow r v } else none
  glob f n w := ((X.names f.globals n).getD .unbound, w)
  built f n w := ((X.names f.builtins n).getD .unbound, w)
  rdFn r w := ((X.records r).getD (match w.native with | some (u, x) => if u = r then x else { fn := fun _ _ => pure .none } | none => { fn := fun _ _ => pure .none }), w)
  is a b w := (decide (a = b), w)
  refusal w := (match w.pending with | .none => none | _ => some .pending, w)
  hook w := (callFunc, w)
  isProp := (exactly · propT)
  rdProp r w := ((X.props r).getD {}, w)
  noAttr _ w := (false, w)
  caught _ _ w := { w with ticks := w.ticks + 1 }
  context _ _ w := w
  handled w := (w.handled, w)
  eval _ _ w := some (.obj (.cls ve) (names w.made) (.exc (names (w.made + 1))),
    { w with made := w.made + 2, ticks := w.ticks + 1, cells := under w.cells (names w.made) .empty, excs := under w.excs (names (w.made + 1)) (some args) })
  toExc v w := some (v, w)
  usual r a w := (match X.funcs r with | some fd => a.size == fd.code.info.npos | none => true, w)
  opened r a w := match X.funcs r with
    | some fd =>
      let fr : Frame := { locals := Classical.choice inferInstance, globals := fd.globals, ns := none, code := fd.code, builtins := fd.builtins, callPos := w.frames }
      (fr, { w with vars := fun f => if f.callPos = w.frames then Vars.of a else w.vars f, frames := w.frames + 1 })
    | none => (Classical.choice inferInstance, w)
  deep w := (w.depth, w)
  limit w := (X.limit, w)
  deepen d w := { w with depth := d }
  depth d w := { w with depth := d }
  enter fr w := { w with current := some fr }
  leave _ w := w
  drop f w := w.ends X fun v => ∃ i, v = w.vars f i
  back _ w := w
  callPos _ w := w
  goOn w := w
  traceErr w := (none, w)
  body f := f.code.body
  size f := f.code.info.slotNames.size
instance running_reads (X : Facts) (names : Nat → U) (ve : U) (args : Array Value) : (running X names ve args).Reads where
  tracing _ := rfl
  deep _ := rfl
  limit _ := rfl
  handled _ := rfl
  traceErr _ := rfl
  listOpen _ := rfl
  getPos _ := rfl
  hook _ := rfl
  usual _ _ _ := rfl
  frameObj _ _ := rfl
  get _ _ _ := rfl
  one _ _ := by simp [running]
  rdFn _ _ := rfl
  rdProp _ _ := rfl

open Classical in
/-- The instance whose attributes are in the cell `d`. **Where an integer has the hash of the name, C gives up** (`Odd`), as in the interpreter.
**Where the class has a slot by the name, `own` gives what stands in it**, whatever the pairs are; one slot is enough here. -/
noncomputable def member (X : Facts) (c d : U) (_ : Value) : Instance Store where
  kind w := (((X.classes c).map (·.kind)).getD 0, w)
  sought n w := (((X.classes c).bind (·.has n)).getD .unbound, w)
  own n w := (match (X.classes c).bind (·.has n) with
    | some (.desc ..) => (w.cells d).slots[0]?.getD .unbound
    | _ => if Odd (w.cells d) n.h then .unbound else (look (pairs (w.cells d)) (key n)).getD .unbound, w)
  find n w := (if n.h = hashOf (key n) ∧ Odd (w.cells d) n.h then .dummy else (look (pairs (w.cells d)) (key n)).getD .unbound, w)
  next e n w := (decide (place e (key n) = none ∧ e.vals.size < e.ks.size ∧ e.ks[e.vals.size]! = key n), w)
  put n v w := if n.h = hashOf (key n) ∧ Odd (w.cells d) n.h then (Dict.unsure, w) else match place (w.cells d) (key n) with
    | some i => ((0 : USize) - 3, w.write X d { w.cells d with vals := (w.cells d).vals.set! i v })
    | none => (Dict.nowhere, w)
  asks w := (eqv, w)
  more w := w
  held _ w := w

instance member_kinds (X : Facts) : KindReads (member X) := ⟨fun _ _ _ _ => rfl⟩
/-- The record of a class of which this is told. -/
def recorded (ns : U) (ci : Option ClassFacts) : ClassData where
  name := (ci.bind (·.name)).getD ""
  bases := #[]
  mro := #[]
  ns := ns
  mcls := .unbound
  hasDict := ci.elim true fun c => !(c.kind &&& 2 == 0)
  hasSetattr := ci.elim false fun c => c.kind &&& 4 != 0
  hasGetattribute := ci.elim false fun c => c.kind &&& 1 == 1
  hasGetattr := ci.elim false fun c => !(c.kind &&& 8 == 0)

open Classical in
/-- New cells are taken from `names`, in turn. What was handled is let go of when another exception is. -/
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
  cls c w := (recorded (names 0) (X.classes c), w)
  new_ c w := ((X.classes c).map fun ci => .bi "__new__" 0 ci.new_, w)
  init_ c w := ((X.classes c).map fun ci => if ci.keeps then .bi "__init__" 2 ci.init else .func ci.init, w)
  first _ w := (true, w)
  isObject c := isCls c objectT
  isType _ := false
  enter e w := (if w.handled = .none then .unbound else w.handled, { w.ends X (· = w.handled) with handled := e })
  leave v w := { w.ends X (· = w.handled) with handled := match v with | .unbound => .none | v => v }
  letGo v w := w.ends X (· = v)
  call _ _ _ := none
instance makes_reads (X : Facts) (names : Nat → U) : (makes X names).Reads where
  cls _ _ := rfl

/-- `L` counts and names rightly: every told frame has a number that was given and is no generator's, every told cell a name that was given, the tables of the dicts are right, and the told exceptions have the arguments
that are told, and so many objects can be made before the 1024th. -/
def Counts (X : Facts) (names : Nat → U) (L : Life) (w : Store) : Prop := (w.lists = L.lists ∧ (∀ u, L.isDict u → w.cells u = L.cells u) ∧ w.depth = L.depth ∧ L.left + w.ticks < 1024) ∧ (∀ fr σ, L.frames fr = some σ → w.vars fr = σ ∧ fr.callPos < w.frames ∧ Settled fr) ∧
  (∀ u, L.isLive u → ∃ i, i < w.made ∧ u = names i) ∧ (∀ u, L.isDict u → X.good Right L.isList L.isDict (L.cells u)) ∧ ∀ u a, L.excs u = some a → w.excs u = some a
/-- Nothing waits, nobody has given the alert, and what is told holds only quiet values: what these hold is told, or was: so a world of which less is told stays one. -/
def Peace (X : Facts) (names : Nat → U) (L : Life) (w : Store) : Prop := (w.pending = .none ∧ w.alert = false ∧ w.handled = L.handled ∧ L.Saved X L.handled) ∧
  ∃ il id ix : U → Prop, Calm X w.lists w.cells w.excs il id ix ∧ ((∀ u, L.isList u → il u) ∧ (∀ u, L.isDict u → id u) ∧ ∀ u, L.excs u ≠ none → ix u) ∧
    (∀ u, il u ∨ id u ∨ ix u → ∃ i, i < w.made ∧ u = names i) ∧ (∀ fr σ, L.frames fr = some σ → ∀ i, X.quiet il id (σ i)) ∧ (∀ v, L.safe v → X.quiet il id v) ∧ (∀ h, L.host = some h → w.native = some h ∧ X.records h.1 = none) ∧ (∀ fr, L.now = some fr → w.current = some fr) ∧ ∀ h, L.begun = some h → w.begun = some h ∧ X.hosts h.2
/-- `L` tells the truth of `w`. -/
def Tells (X : Facts) (names : Nat → U) (L : Life) (w : Store) : Prop := Counts X names L w ∧ Peace X names L w

section
variable {X : Facts} {names : Nat → U} {L : Life} {w : Store}
/-- What is told and quiet ends in peace. -/
theorem Peace.quiet (h : Peace X names L w) {v : Value} (q : X.quiet L.isList L.isDict v) : ¬w.Loud X v := by
  obtain ⟨-, il, id, ix, k, ⟨a, b, -⟩, -⟩ := h
  exact fun l => k.quiet l (q.mono a b)
theorem Peace.met (h : Peace X names L w) {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) : ¬w.Loud X e := by
  obtain ⟨-, il, id, ix, k, ⟨-, b, c⟩, -⟩ := h
  obtain ⟨a, x, rfl, ha, hx⟩ := met
  exact k.exc mild (b a ha) (c x hx)
theorem Peace.saved (h : Peace X names L w) {v : Value} (s : L.Saved X v) : ¬w.Loud X v := by
  rcases s with rfl | ⟨ve, mild, met⟩
  · exact h.quiet (.small rfl)
  · exact h.met mild met
theorem Peace.alone (_ : Peace X names L w) {v : Value} (n : ¬w.Loud X v) : w.ends X (· = v) = w := Store.ends_none fun _ e => e ▸ n
theorem Peace.old (h : Peace X names L w) : w.ends X (· = w.handled) = w := h.alone (by rw [h.1.2.2.1]; exact h.saved h.1.2.2.2)
theorem Peace.wait (h : Peace X names L w) (e : Value) : ((storage X).take ((storage X).wait e w)).2 = w := by
  have p := h.1.1
  simp only [storage]
  rw [h.alone (by rw [p]; exact h.quiet (.small rfl)), ← p]
theorem Peace.kept (h : Peace X names L w) {r : U} (is : L.isDict r) : w.ends X (· ∈ (w.cells r).vals) = w := by
  obtain ⟨-, il, id, ix, k, ⟨-, b, -⟩, -⟩ := h
  exact Store.ends_none fun v m l => k.quiet l (k.dicts r (b r is) v (.inl m))
/-- A dict that is told holds other quiet values. -/
theorem Peace.cell (h : Peace X names L w) {r : U} (is : L.isDict r) {f : Dict} (q : ∀ v, v ∈ f.vals ∨ v ∈ f.slots → X.quiet L.isList L.isDict v) (e : Dict) : Peace X names (L.cell r e) (w.cell r f) := by
  obtain ⟨p, il, id, ix, k, ⟨a, b, c⟩, rest⟩ := h
  refine ⟨p, il, id, ix, ⟨k.lists, fun u hu v m => ?_, k.excs⟩, ⟨a, b, c⟩, rest⟩
  simp only [Store.cell] at m
  by_cases e : u = r
  · subst e; rw [under_same] at m; exact (q v m).mono a b
  · rw [under_other _ _ e] at m; exact k.dicts u hu v m
theorem Peace.list (h : Peace X names L w) {r : U} (is : L.isList r) {a : Array Value} (q : ∀ v ∈ a, X.quiet L.isList L.isDict v) (l : Array Value) :
    Peace X names (L.list r l) { w with lists := w.lists.at r a } := by
  obtain ⟨p, il, id, ix, k, ⟨a, b, c⟩, rest⟩ := h
  refine ⟨p, il, id, ix, ⟨fun u hu v m => ?_, k.dicts, k.excs⟩, ⟨a, b, c⟩, rest⟩
  dsimp only at m
  by_cases e : u = r
  · subst e; rw [Heap.at_same] at m; exact (q v m).mono a b
  · rw [Heap.at_other _ _ e] at m; exact k.lists u hu v m
/-- More is made, and is told: what was quiet stays so. -/
theorem Peace.more (h : Peace X names L w) (apart : ∀ i j, names i = names j → i = j) {M : Life} {w' : Store} (p : w'.pending = w.pending) (q : w'.alert = w.alert) (r : w'.handled = w.handled)
    (hh : M.handled = L.handled) (made : w.made < w'.made) (same : ∀ u, u ≠ names w.made → w'.lists u = w.lists u ∧ w'.cells u = w.cells u ∧ w'.excs u = w.excs u)
    (l : ∀ u, M.isList u ↔ L.isList u ∨ M.isList (names w.made) ∧ u = names w.made) (d : ∀ u, M.isDict u ↔ L.isDict u ∨ M.isDict (names w.made) ∧ u = names w.made)
    (x : ∀ u, M.excs u ≠ none ↔ L.excs u ≠ none ∨ M.excs (names w.made) ≠ none ∧ u = names w.made)
    (cl : M.isList (names w.made) → ∀ v ∈ w'.lists (names w.made), X.quiet L.isList L.isDict v) (cd : M.isDict (names w.made) → ∀ v, v ∈ (w'.cells (names w.made)).vals ∨ v ∈ (w'.cells (names w.made)).slots → X.quiet L.isList L.isDict v)
    (cx : M.excs (names w.made) ≠ none → ∀ a, w'.excs (names w.made) = some a → ∀ v ∈ a, X.quiet L.isList L.isDict v)
    (fr : M.frames = L.frames) (sf : M.safe = L.safe) (hm : (M.host, M.now, M.begun) = (L.host, L.now, L.begun) := by rfl)
    (nw : (w'.native, w'.current, w'.begun) = (w.native, w.current, w.begun) := by rfl) : Peace X names M w' := by
  obtain ⟨⟨h1, h2, h3, h4⟩, il, id, ix, k, ⟨a, b, c⟩, given, frames, safe, host⟩ := h
  have none_ : ¬(il (names w.made) ∨ id (names w.made) ∨ ix (names w.made)) := fun q => by obtain ⟨i, lt, e⟩ := given _ q; have := apart _ _ e; omega
  have up {v : Value} (q : X.quiet il id v) : X.quiet (fun u => il u ∨ M.isList u) (fun u => id u ∨ M.isDict u) v := q.mono (fun _ => .inl) fun _ => .inl
  have up' {v : Value} (q : X.quiet L.isList L.isDict v) : X.quiet (fun u => il u ∨ M.isList u) (fun u => id u ∨ M.isDict u) v := up (q.mono a b)
  have old {u : U} {S R : U → Prop} {Z : Prop} (q : S u ∨ (R u ∨ Z ∧ u = names w.made)) (to : R u → S u) : S u ∨ Z ∧ u = names w.made := q.elim .inl fun q => q.imp_left to
  refine ⟨⟨p.trans h1, q.trans h2, r.trans (h3.trans hh.symm), ?_⟩, fun u => il u ∨ M.isList u, fun u => id u ∨ M.isDict u, fun u => ix u ∨ M.excs u ≠ none, ⟨?_, ?_, ?_⟩,
    ⟨fun _ => .inr, fun _ => .inr, fun _ => .inr⟩, ?_, by rw [fr]; exact fun f σ e i => up (frames f σ e i), by rw [sf]; exact fun v s => up (safe v s), by
      rw [Prod.mk.injEq, Prod.mk.injEq] at hm nw; rw [hm.1, hm.2.1, hm.2.2, nw.1, nw.2.1, nw.2.2]; exact host⟩
  · rw [hh]; exact h4.under (fun u q => (d u).2 (.inl q)) fun u q => (x u).2 (.inl q)
  · intro u q v m
    rcases old (R := L.isList) (q.imp_right (l u).1) (a u) with q | ⟨z, rfl⟩
    · have ne : u ≠ names w.made := fun e => none_ (.inl (e ▸ q))
      rw [(same u ne).1] at m; exact up (k.lists u q v m)
    · exact up' (cl z v m)
  · intro u q v m
    rcases old (R := L.isDict) (q.imp_right (d u).1) (b u) with q | ⟨z, rfl⟩
    · have ne : u ≠ names w.made := fun e => none_ (.inr (.inl (e ▸ q)))
      rw [(same u ne).2.1] at m; exact up (k.dicts u q v m)
    · exact up' (cd z v m)
  · intro u ar q is v m
    rcases old (R := fun u => L.excs u ≠ none) (q.imp_right (x u).1) (c u) with q | ⟨z, rfl⟩
    · have ne : u ≠ names w.made := fun e => none_ (.inr (.inr (e ▸ q)))
      rw [(same u ne).2.2] at is; exact up (k.excs u ar q is v m)
    · exact up' (cx z ar is v m)
  · have ok (u : U) (q : (il u ∨ id u ∨ ix u) ∨ u = names w.made) : ∃ i, i < w'.made ∧ u = names i := by
      rcases q with q | rfl
      · obtain ⟨i, lt, e⟩ := given u q; exact ⟨i, Nat.lt_trans lt made, e⟩
      · exact ⟨_, made, rfl⟩
    rintro u (q | q | q)
    · exact ok u ((old (R := L.isList) (q.imp_right (l u).1) (a u)).imp .inl (·.2))
    · exact ok u ((old (R := L.isDict) (q.imp_right (d u).1) (b u)).imp (fun q => .inr (.inl q)) (·.2))
    · exact ok u ((old (R := fun u => L.excs u ≠ none) (q.imp_right (x u).1) (c u)).imp (fun q => .inr (.inr q)) (·.2))
/-- Less is told. -/
theorem Peace.less (h : Peace X names L w) {M : Life} (hh : M.handled = L.handled) (s : M.Saved X M.handled) (l : ∀ u, M.isList u → L.isList u) (d : ∀ u, M.isDict u → L.isDict u)
    (x : ∀ u, M.excs u ≠ none → L.excs u ≠ none) (fr : ∀ f σ, M.frames f = some σ → L.frames f = some σ) (sf : ∀ v, M.safe v → L.safe v)
    (hm : ∀ h, M.host = some h → L.host = some h := by exact fun _ q => q) (nn : ∀ fr, M.now = some fr → L.now = some fr := by exact fun _ q => q)
    (nb : ∀ h, M.begun = some h → L.begun = some h := by exact fun _ q => q) : Peace X names M w := by
  obtain ⟨⟨h1, h2, h3, h4⟩, il, id, ix, k, ⟨a, b, c⟩, given, frames, safe, host⟩ := h
  exact ⟨⟨h1, h2, h3.trans hh.symm, s⟩, il, id, ix, k, ⟨fun u q => a u (l u q), fun u q => b u (d u q), fun u q => c u (x u q)⟩, given, fun f σ e => frames f σ (fr f σ e), fun v s => safe v (sf v s), fun u q => host.1 u (hm u q), fun u q => host.2.1 u (nn u q), fun u q => host.2.2 u (nb u q)⟩
/-- More values are told whose end runs no code. -/
theorem Peace.save (h : Peace X names L w) {p : Value → Prop} (q : ∀ v, p v → X.quiet L.isList L.isDict v) : Peace X names (L.save p) w :=
  ⟨h.1, h.2.imp fun _ => .imp fun _ => .imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, ⟨fun v s => s.elim (z.2.2.2.2.1 v) fun s => (q v s).mono z.2.1.1 z.2.1.2.1, z.2.2.2.2.2⟩⟩⟩
/-- A frame that is told holds other quiet values, or it is a new one. -/
theorem Peace.frame (h : Peace X names L w) (fr : Frame) {σ : Vars} (q : ∀ i, X.quiet L.isList L.isDict (σ i)) (w' : Store) (e : w'.lists = w.lists ∧ w'.cells = w.cells ∧ w'.excs = w.excs ∧ w'.made = w.made ∧
    w'.pending = w.pending ∧ w'.alert = w.alert ∧ w'.handled = w.handled) (nw : (w'.native, w'.current, w'.begun) = (w.native, w.current, w.begun) := by rfl) : Peace X names (L.frame fr σ) w' := by
  obtain ⟨p, il, id, ix, k, ⟨a, b, c⟩, given, frames, safe⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  refine ⟨by rw [e5, e6, e7]; exact p, il, id, ix, by rw [e1, e2, e3]; exact k, ⟨a, b, c⟩, by rw [e4]; exact given, fun f τ is i => ?_, safe.1, by
    rw [Prod.mk.injEq, Prod.mk.injEq] at nw; rw [nw.1, nw.2.1, nw.2.2]; exact safe.2⟩
  have is : opened L.frames fr σ f = some τ := is
  by_cases s : f = fr
  · subst s; rw [opened_same] at is; injection is with is; exact is ▸ (q i).mono a b
  · rw [opened_other _ _ s] at is; exact frames f τ is i
/-- The variables of a frame that is told. -/
theorem Peace.var (h : Peace X names L w) {fr : Frame} {σ : Vars} (is : L.frames fr = some σ) (i : Nat) : ¬w.Loud X (σ i) ∧ ∀ u, σ i ≠ .cell u := by
  obtain ⟨-, il, id, ix, k, -, -, frames, -⟩ := h
  exact ⟨fun l => k.quiet l (frames fr σ is i), fun u e => (e ▸ frames fr σ is i).not_cell⟩
theorem Peace.catch_ (h : Peace X names L w) {v : Value} (s : L.Saved X v) : Peace X names (L.catch_ v) { w with handled := v } := ⟨⟨h.1.1, h.1.2.1, rfl, s⟩, h.2⟩
end

/-- **All the laws of `Runtime` hold together**, whatever the facts are, if there are cells enough (`names`, all different: the kernel knows of `U` only that it is not empty). -/
theorem runtime (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) :
    Any.Runtime (running X names ve args) (makes X names) (member X) (fun _ _ w => (false, w)) (fun _ => id) X Right (light · = true) (Tells X names) := by
  classical
  have b0 := laws 0 id fun _ => Dict.empty
  have empty_ : Right .empty := ⟨cols_empty.1, by simp [Dict.empty], bare_empty⟩
  have empty' (l d) : X.good Right l d .empty := ⟨empty_, by simp [Dict.empty], by simp [Dict.empty]⟩
  have tables (l d) : Any.Tables (running X names ve args) (X.good Right l d) (X.quiet l d) := good_tables (fun _ h => h.1) (fun _ h => .small h) rfl rfl ⟨b0.small, b0.find, b0.push, b0.set, b0.erase⟩
  have still (fr L) : Any.Still (running X names ve args) fr (Tells X names L) := ⟨fun w h => by
    have := h.1.1.2.2.2; show (w.alert || _) = false; rw [h.2.1.2.1]; exact decide_eq_false (by omega), fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ _ h => h⟩
  have calls (fr L) : Any.Calls (running X names ve args) fr (Tells X names L) := ⟨still _ _, fun _ _ _ _ => rfl, fun _ _ _ h => h, fun _ _ => rfl, fun _ h => h⟩
  have tick (L : Life) (w) (more : 0 < L.left) (h : Tells X names L w) : Tells X names (L.less 1) { w with ticks := w.ticks + 1 } :=
    ⟨⟨⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, by have := h.1.1.2.2.2; show L.left - 1 + (w.ticks + 1) < 1024; omega⟩, h.1.2⟩, h.2⟩
  have wait (L : Life) (e : Value) : Any.Carries (running X names ve args) (Tells X names L) e := fun w h => by
    show Tells X names L ((storage X).take ((storage X).wait e w)).2; rw [h.2.wait]; exact h
  have free (L : Life) (w) (h : Tells X names L w) : ¬L.isLive (names w.made) := fun q => by
    obtain ⟨i, lt, e⟩ := h.1.2.2.1 _ q; have := apart _ _ e; omega
  have there (L : Life) (r : U) (is : L.isDict r) (e : Dict) (w) (h : Tells X names (L.cell r e) w) : w.cells r = e := by rw [h.1.1.2.1 r is]; simp only [Life.cell, under_same]
  -- a write in a dict that is told
  have write (L : Life) (r : U) (is : L.isDict r) (e f : Dict) (w) (h : Tells X names (L.cell r e) w) (t : X.good Right L.isList L.isDict f) : Tells X names (L.cell r f) (w.write X r f) := by
    unfold Store.write
    rw [h.2.kept is]
    refine ⟨?_, by have := h.2.cell (r := r) is (fun v m => m.elim (t.2.1 v) fun m => .small (t.1.2.2.2 v m)) f; rw [show (L.cell r e).cell r f = L.cell r f by simp only [Life.cell, Any.under_under]] at this; exact this⟩
    obtain ⟨⟨a, b, c⟩, d, g, i, q⟩ := h.1
    refine ⟨⟨a, fun u hu => ?_, c⟩, d, g, fun u hu => ?_, q⟩
    · by_cases q : u = r
      · subst q; simp only [Store.cell, Life.cell, under_same]
      · have := b u hu; simp only [Store.cell, Life.cell, under_other _ _ q] at this ⊢; exact this
    by_cases q : u = r
    · subst q; simp only [Life.cell, under_same]; exact t
    · have := i u hu; simp only [Life.cell, under_other _ _ q] at this ⊢; exact this
  have good (L : Life) (r : U) (is : L.isDict r) (e : Dict) (w) (h : Tells X names (L.cell r e) w) : X.good Right L.isList L.isDict e := by have := h.1.2.2.2.1 r is; simpa only [Life.cell, under_same] using this
  have dicts (L : Life) (r : U) (is : L.isDict r) : Laws (storage X) r (X.good Right L.isList L.isDict) (X.quiet L.isList L.isDict) (light · = true) fun e => Tells X names (L.cell r e) := {
    small := (tables _ _).small, find := (tables _ _).find, push := (tables _ _).push, set := (tables _ _).set, erase := (tables _ _).erase, easy := rfl
    right := good L r is
    reads := there L r is
    reads_keeps := fun _ _ h => h
    write := fun e f w h t => by have q := there L r is e w h; show Tells X names _ (w.write X r (f (w.cells r))); rw [q]; exact write L r is e _ w h t
    odd := fun e v _ _ _ w h => ⟨w, by simp [storage, there L r is e w h], h⟩
    room := fun e s w h => ⟨w, by simp only [storage, there L r is e w h]; rw [ite_eq_left (by omega)], h⟩
    has := fun e j v w h _ q => by simp only [storage, decide_eq_true_eq, there L r is e w h] at q; exact q.2
    has_keeps := fun _ _ _ _ h => h
    order_keeps := fun _ _ h => h
    let_go := fun e v z w h => by show Tells X names _ (w.ends X (· = v)); rw [h.2.alone (h.2.quiet (.small z))]; exact h }
  have fresh_lt {L : Life} {w : Store} {n : Nat} (h : Tells X names L w) (u : U) (q : L.isLive u ∨ u = names w.made) (lt : w.made < n) : ∃ i, i < n ∧ u = names i := by
    rcases q with q | rfl
    · obtain ⟨j, l, e⟩ := h.1.2.2.1 u q; exact ⟨j, Nat.lt_trans l lt, e⟩
    · exact ⟨_, lt, rfl⟩
  have no3 {L : Life} {w : Store} (h : Tells X names L w) : ¬L.isList (names w.made) ∧ ¬L.isDict (names w.made) ∧ L.excs (names w.made) = none :=
    ⟨fun q => free L w h (.inl q), fun q => free L w h (.inr (.inl q)), Classical.not_not.1 fun q => free L w h (.inr (.inr q))⟩
  have enter {M : Life} {ve : U} {e : Value} (mild : X.mild ve) (met : M.Met ve e) (w) (h : Tells X names M w) : Tells X names (M.catch_ e) ((makes X names).enter e w).2 := by
    show Tells X names (M.catch_ e) { w.ends X (· = w.handled) with handled := e }
    rw [h.2.old]; exact ⟨h.1, h.2.catch_ (.inr ⟨ve, mild, met⟩)⟩
  have back {L M : Life} {e : Value} (same : L.handled = M.handled) (sv : M.Saved X M.handled) (w) (h : Tells X names L w) (u) (q : Tells X names (M.catch_ e) u) :
      Tells X names M ((makes X names).leave ((makes X names).enter e w).1 u) := by
    have at_ : w.handled = M.handled := h.2.1.2.2.1.trans same
    have is : (match ((makes X names).enter e w).1 with | .unbound => .none | v => v) = M.handled := by
      show (match (if w.handled = .none then Value.unbound else w.handled) with | .unbound => .none | v => v) = M.handled
      rw [at_]
      split
      · next i => split at i
                  · next o => exact o.symm
                  · rcases sv with z | ⟨_, _, _, _, z, _⟩ <;> rw [z] at i <;> cases i
      · next i => split at i
                  · exact absurd rfl i
                  · next o => rw [ite_eq_right o]
    show Tells X names M { u.ends X (· = u.handled) with handled := _ }
    rw [q.2.old, is]
    exact ⟨q.1, ⟨q.2.1.1, q.2.1.2.1, rfl, sv⟩, q.2.2⟩
  have let_go {L : Life} {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) : Stays (Tells X names L) ((makes X names).letGo e) := fun w h => by
    show Tells X names L (w.ends X (· = e)); rw [h.2.alone (h.2.met mild met)]; exact h
  exact {
    body := fun _ => rfl
    size := fun _ => rfl
    calls := fun _ _ _ => calls _ _
    quiet_keeps := fun _ _ h => h
    usual := fun _ _ _ _ _ fn u _ => by simp only [running, fn]; exact beq_iff_eq.2 u.2.2.2.2.2.symm
    hosted := fun L r fd c args w fn _ _ fits h => by
      simp only [running, fn]
      let fr : Frame := { locals := Classical.choice inferInstance, globals := fd.globals, ns := none, code := c, builtins := fd.builtins, callPos := w.frames }
      have new : L.frames fr = none := by
        cases q : L.frames fr with
        | none => rfl
        | some σ => exact absurd (h.1.2.1 fr σ q).2.1 (Nat.lt_irrefl _)
      refine ⟨new, trivial, trivial, trivial, ⟨h.1.1, fun g σ q => ?_, h.1.2.2⟩, h.2.frame fr (fun i => ?_) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · show (if g.callPos = w.frames then Vars.of args else w.vars g) = σ ∧ g.callPos < w.frames + 1 ∧ Settled g
        by_cases e : g = fr
        · subst e
          have : opened L.frames fr (Vars.of args) fr = some σ := q
          rw [opened_same] at this; injection this with this
          exact ⟨by rw [ite_eq_left rfl]; exact this, Nat.lt_succ_self _, rfl, rfl⟩
        · have : opened L.frames fr (Vars.of args) g = some σ := q
          rw [opened_other _ _ e] at this
          have := h.1.2.1 g σ this
          exact ⟨by rw [ite_eq_right (Nat.ne_of_lt this.2.1)]; exact this.1, Nat.lt_succ_of_lt this.2.1, this.2.2⟩
      · unfold Vars.of
        by_cases l : i < args.size
        · rw [Array.getElem?_eq_getElem l]; exact fits _ (Array.getElem_mem l)
        · rw [Array.getElem?_eq_none (Nat.le_of_not_lt l)]; exact .small rfl
    enter := fun L fr w _ h => by
      obtain ⟨n, p, il, id, ix, k, q, g, f, safe, host, _, begun⟩ := h
      exact ⟨n, p, il, id, ix, k, q, g, f, safe, host, fun _ e => e, begun⟩
    unhost := fun L w h => ⟨h.1, h.2.less rfl h.2.1.2.2.2 (fun _ q => q) (fun _ q => q) (fun _ q => q) (fun _ _ q => q) (fun _ q => q) nofun nofun nofun⟩
    forget := fun L fr w h => by
      have less (g σ) (q : (closed L.frames fr) g = some σ) : L.frames g = some σ := by
        by_cases e : g = fr
        · subst e; simp [closed] at q
        · simpa [closed, e] using q
      exact ⟨⟨h.1.1, fun g σ q => h.1.2.1 g σ (less g σ q), h.1.2.2⟩, h.2.less rfl h.2.1.2.2.2 (fun _ q => q) (fun _ q => q) (fun _ q => q) less fun _ q => q⟩
    leaves := fun L fr on _ => ⟨fun _ h => h, fun _ h => h, fun w h => by
      obtain ⟨σ, is⟩ := Option.ne_none_iff_exists'.1 on
      show Tells X names L (w.ends X fun v => ∃ i, v = w.vars fr i)
      rw [Store.ends_none (by rintro _ ⟨i, rfl⟩; rw [(h.1.2.1 fr σ is).1]; exact (h.2.var is i).1)]; exact h, fun _ h => h, fun _ h => h, wait L⟩
    thrown := fun _ _ _ _ _ h => h
    alone := fun _ _ _ => rfl
    deep := fun _ _ h => h.1.1.2.2.1
    limit := fun _ _ _ => rfl
    deepen := fun _ _ _ h => ⟨⟨⟨h.1.1.1, h.1.1.2.1, rfl, h.1.1.2.2.2⟩, h.1.2⟩, h.2⟩
    depth := fun _ _ _ h => ⟨⟨⟨h.1.1.1, h.1.1.2.1, rfl, h.1.1.2.2.2⟩, h.1.2⟩, h.2⟩
    written := fun _ _ => ⟨rfl, rfl⟩
    locals := fun L fr on => by
      have is (σ : Vars) (w) (h : Tells X names (L.frame fr σ) w) : w.vars fr = σ := (h.1.2.1 fr σ (opened_same ..)).1
      have var (σ τ : Vars) (w) (h : Tells X names (L.frame fr σ) w) (q : ∀ i, X.quiet L.isList L.isDict (τ i) ∨ τ i = σ i) : Tells X names (L.frame fr τ) (w.var fr τ) := by
        refine ⟨⟨h.1.1, fun g ρ q => ?_, h.1.2.2⟩, ?_⟩
        · show (if g = fr then τ else w.vars g) = ρ ∧ _
          by_cases e : g = fr
          · subst e
            have : opened L.frames g τ g = some ρ := q
            rw [opened_same] at this; injection this with this
            exact ⟨by rw [ite_eq_left rfl]; exact this, (h.1.2.1 g σ (opened_same ..)).2⟩
          · have : opened L.frames fr τ g = some ρ := q
            rw [opened_other _ _ e] at this
            have := h.1.2.1 g ρ (by show opened L.frames fr σ g = _; rw [opened_other _ _ e]; exact this)
            exact ⟨by rw [ite_eq_right e]; exact this.1, this.2⟩
        · obtain ⟨p, il, id, ix, k, ⟨a, b, c⟩, given, frames, safe⟩ := h.2
          refine ⟨p, il, id, ix, k, ⟨a, b, c⟩, given, fun g ρ at_ i => ?_, safe⟩
          by_cases e : g = fr
          · subst e
            have : opened L.frames g τ g = some ρ := at_
            rw [opened_same] at this; injection this with this; subst this
            rcases q i with q | q
            · exact q.mono a b
            · rw [q]; exact frames g σ (opened_same ..) i
          · have : opened L.frames fr τ g = some ρ := at_
            rw [opened_other _ _ e] at this
            exact frames g ρ (by show opened L.frames fr σ g = _; rw [opened_other _ _ e]; exact this) i
      have set_ (σ : Vars) (i : Nat) (v : Value) (q : X.quiet L.isList L.isDict v) (j : Nat) : X.quiet L.isList L.isDict (σ.set i v j) ∨ σ.set i v j = σ j := by
        unfold Vars.set; split
        · exact .inl q
        · exact .inr rfl
      exact {
        still := fun _ => still _ _
        read := fun σ j w _ h => by
          have n := (h.2.var (opened_same L.frames fr σ) j).2
          show (match w.vars fr j with | .cell u => w.held u | v => v) = σ j
          rw [is σ w h]
          split
          · next u e => exact absurd e (n u)
          · rfl
        put := fun σ j v w _ old q h => by
          show Tells X names _ ((w.ends X (· = w.vars fr j)).var fr ((w.vars fr).set j v))
          rw [is σ w h, h.2.alone (h.2.var (opened_same L.frames fr σ) j).1]
          exact var σ _ w h (set_ σ j v q)
        int := fun σ j n w _ q h => by
          simp only [running, is σ w h]
          by_cases z : number (σ j) = true
          · simp only [z, ↓reduceIte]; exact var σ _ w h (set_ σ j _ q)
          · simp only [z, Bool.false_eq_true, ↓reduceIte]; exact h }
    glob := fun _ _ _ _ _ f _ => by simp [running, f]
    glob_keeps := fun _ _ _ _ h => h
    built := fun _ _ _ _ _ f _ => by simp [running, f]
    built_keeps := fun _ _ _ _ h => h
    record := fun _ _ _ _ f _ => by simp [running, f]
    grows := fun L fr r _ is => {
      still := fun _ => still _ _
      closed := fun _ _ _ => rfl
      calm := fun _ _ _ => rfl
      calm_keeps := fun _ _ h => h
      let_go := fun _ w h => by show Tells X names _ (w.ends X (· = .none)); rw [h.2.alone (h.2.quiet (.small rfl))]; exact h
      push := fun l v w small q h => by
        have at_ : w.lists r = l := by rw [h.1.1.1]; exact Heap.at_same ..
        have e : w.lists.grow r v = L.lists.at r (l.push v) := by rw [Heap.grow, at_, h.1.1.1]; exact Heap.at_at ..
        refine ⟨{ w with lists := w.lists.grow r v }, by simp only [running, at_, ite_eq_left small], ⟨⟨e, h.1.1.2⟩, h.1.2⟩, ?_⟩
        obtain ⟨p, il, id, ix, k, ⟨a, b, c⟩, rest⟩ := h.2
        refine ⟨p, il, id, ix, ⟨fun u hu x m => ?_, k.dicts, k.excs⟩, ⟨a, b, c⟩, rest⟩
        dsimp only [Heap.grow] at m
        by_cases e : u = r
        · subst e; rw [Heap.at_same] at m
          rcases Array.mem_push.1 m with m | rfl
          · exact k.lists u hu x m
          · exact q.mono a b
        · rw [Heap.at_other _ _ e] at m; exact k.lists u hu x m }
    holds := fun _ r _ _ h => congrFun h.1.1.1 r
    holds_keeps := fun _ _ _ h => h
    same_keeps := fun _ _ _ _ h => h
    tick := tick
    less := fun L n w h => ⟨⟨⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, by have := h.1.1.2.2.2; show L.left - n + w.ticks < 1024; omega⟩, h.1.2⟩, h.2⟩
    list_new := fun L _ w h => free L w h
    list_ := fun L a w h fits => by
      obtain ⟨n1, n2, n3⟩ := no3 h
      refine ⟨⟨⟨by show w.lists.at _ _ = _; rw [h.1.1.1]; rfl, h.1.1.2⟩, h.1.2.1, fun u q => fresh_lt h u ?_ (Nat.lt_succ_self _), fun u q => ?_, h.1.2.2.2.2⟩, ?_⟩
      · rcases q with (q | q) | q
        · exact .inl (.inl q)
        · exact .inr q
        · exact .inl (.inr q)
      · have := h.1.2.2.2.1 u q; exact ⟨this.1, fun v m => (this.2.1 v m).mono (fun _ => .inl) fun _ q => q, this.2.2⟩
      · exact h.2.more apart rfl rfl rfl rfl (Nat.lt_succ_self _) (fun u ne => ⟨Heap.at_other _ _ ne, rfl, rfl⟩) (fun u => ⟨fun q => q.imp_right fun q => ⟨.inr rfl, q⟩, fun q => q.imp_right (·.2)⟩)
          (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 n2⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd n3 q.1⟩) (fun _ => by show ∀ v ∈ w.lists.at _ _ _, _; rw [Heap.at_same]; exact fits)
          (fun q => absurd q n2) (fun q => absurd n3 q) rfl rfl
    dict_new := fun L _ w h _ => free L w h
    dict_ := fun L d w h t => by
      obtain ⟨n1, n2, n3⟩ := no3 h
      refine ⟨⟨⟨h.1.1.1, fun u q => ?_, h.1.1.2.2⟩, h.1.2.1, fun u q => fresh_lt h u ?_ (Nat.lt_succ_self _), fun u q => ?_, h.1.2.2.2.2⟩, ?_⟩
      · by_cases e : u = names w.made
        · subst e; simp only [Life.cell, makes, Store.cell, under_same]
        · simp only [Life.cell, makes, Store.cell, under_other _ _ e]; exact h.1.1.2.1 u (q.resolve_right e)
      · rcases q with q | (q | q) | q
        · exact .inl (.inl q)
        · exact .inl (.inr (.inl q))
        · exact .inr q
        · exact .inl (.inr (.inr q))
      · have up {e : Dict} (q : X.good Right L.isList L.isDict e) : X.good Right L.isList (fun v => L.isDict v ∨ v = names w.made) e := ⟨q.1, fun v m => (q.2.1 v m).mono (fun _ q => q) fun _ => .inl, q.2.2⟩
        by_cases e : u = names w.made
        · subst e; simp only [Life.cell, makes, under_same]; exact up t
        · simp only [Life.cell, makes, under_other _ _ e]; exact up (h.1.2.2.2.1 u (q.resolve_right e))
      · exact h.2.more apart rfl rfl rfl rfl (Nat.lt_succ_self _) (fun u ne => ⟨rfl, under_other _ _ ne, rfl⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 n1⟩)
          (fun u => ⟨fun q => q.imp_right fun q => ⟨.inr rfl, q⟩, fun q => q.imp_right (·.2)⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd n3 q.1⟩)
          (fun q => absurd q n1) (fun _ => by show ∀ v, v ∈ (under w.cells _ _ _).vals ∨ v ∈ (under w.cells _ _ _).slots → _; rw [under_same]; exact fun v m => m.elim (t.2.1 v) fun m => .small (t.1.2.2.2 v m)) (fun q => absurd n3 q) rfl rfl
    exc_new := fun L _ w h => free L w h
    exc_ := fun L a w h fits => by
      obtain ⟨n1, n2, n3⟩ := no3 h
      refine ⟨⟨h.1.1, h.1.2.1, fun u q => fresh_lt h u ((L.live_exc ..).1 q) (Nat.lt_succ_self _), h.1.2.2.2.1, fun u b q => ?_⟩, ?_⟩
      · by_cases e : u = names w.made
        · subst e; exact (under_same ..).trans ((under_same ..).symm.trans q)
        · exact (under_other _ _ e).trans (h.1.2.2.2.2 u b ((under_other _ _ e).symm.trans q))
      · refine h.2.more apart rfl rfl rfl rfl (Nat.lt_succ_self _) (fun u ne => ⟨rfl, rfl, under_other _ _ ne⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 n1⟩)
          (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 n2⟩) (fun u => ?_) (fun q => absurd q n1) (fun q => absurd q n2) (fun _ b is => ?_) rfl rfl
        · show under L.excs (names w.made) (some a) u ≠ none ↔ _ ∨ under L.excs (names w.made) (some a) (names w.made) ≠ none ∧ _
          rw [under_same]
          by_cases e : u = names w.made
          · subst e; rw [under_same]; simp
          · rw [under_other _ _ e]; simp [e]
        · have is : under w.excs (names w.made) (some a) (names w.made) = some b := is
          rw [under_same] at is; injection is with is; exact is ▸ fits
    aside := fun L d w h => by
      obtain ⟨n1, n2, n3⟩ := no3 h
      refine ⟨⟨⟨h.1.1.1, fun u q => ?_, h.1.1.2.2⟩, h.1.2.1, fun u q => fresh_lt h u (.inl q) (Nat.lt_succ_self _), h.1.2.2.2⟩, ?_⟩
      · have e : u ≠ names w.made := fun e => n2 (e ▸ q)
        simp only [Step.next, makes, Store.cell, under_other _ _ e]; exact h.1.1.2.1 u q
      · exact h.2.more apart rfl rfl rfl rfl (Nat.lt_succ_self _) (fun u ne => ⟨rfl, under_other _ _ ne, rfl⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 n1⟩)
          (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 n2⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd n3 q.1⟩) (fun q => absurd q n1) (fun q => absurd q n2) (fun q => absurd n3 q) rfl rfl
    tables := tables
    bare := fun _ t => t.2.2
    dicts := dicts
    easy := fun _ h => h
    adds := fun L c d p ci cls simple is => {
      dict := dicts L d is
      kind := ⟨ci.kind, simple.1, simple.2.1, simple.2.2.1, fun _ _ _ => by simp [member, cls]⟩
      kind_keeps := fun _ _ h => h
      bare := fun _ n _ h _ => by simp [member, cls, h.2]
      bare_keeps := fun _ _ _ h => h
      own := fun e n v w q h _ l => by simp only [member, there L d is e w h, l, cls, Option.bind_some, q.2]; split <;> simp
      own_keeps := fun _ _ _ h => h
      here := fun _ t => t.1.2.2.1
      find := fun e n v w _ h _ l => by
        simp only [member, there L d is e w h, l]
        split
        · next q => exact .inr ⟨rfl, q.1⟩
        · exact .inl rfl
      find_keeps := fun _ _ _ h => h
      next := fun _ _ _ _ _ _ q => by simp [member, q]
      next_keeps := fun _ _ _ h => h
      put := fun e n j v w _ h _ at_ _ is' q => by
        have t := there L d is e w h
        simp only [member, t, at_]
        split
        · next q => exact .inr <| .inr ⟨rfl, q.1, h⟩
        exact .inl ⟨rfl, write L d is e _ w h ((tables _ _).set e _ v j (good L d is e w h) at_ is' q).2⟩
      more_keeps := fun _ _ h => h
      held_keeps := fun _ _ _ h => h
      hash := fun _ h => h.1
      name := fun n _ => .small (light_key n)
      fill := fun e n v w _ h _ _ next is' q small => by
        simp only [member, decide_eq_true_eq] at next
        have g := good L d is e w h
        exact good_fill g q (fill_right g.1 next.2 is' small)
      none_ := fun e n v w _ h _ pl => by simp only [member, there L d is e w h, pl]; split <;> simp
      asks := fun _ _ _ => rfl
      asks_keeps := fun _ _ h => h
      none_keeps := fun e n v _ pl w h => by simp only [member, there L d is e w h, pl]; split <;> exact h
      learn_keeps := fun _ _ h => h
      share_keeps := fun _ _ h => h }
    shows := fun _ => ⟨tables _ _, fun _ _ _ _ => empty' _ _, fun _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ _ w h => ⟨w, rfl, h⟩⟩
    classes := fun _ c ci qD cls simple _ rec owner => ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, empty' _ _⟩, fun _ _ => by simp [makes, cls], fun _ h => h,
      fun _ _ => by simp [makes, cls, simple.2.2.2.2], fun _ h => h, fun _ _ => by simp [running, rec], owner, rfl⟩
    keeping := fun _ c ci qD gD cls keeps _ rec rec' arg owner others => ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, empty' _ _⟩, fun _ _ => by simp [makes, cls], fun _ h => h,
      fun _ _ => by simp [makes, cls, keeps], fun _ h => h, fun _ _ => by simp [running, rec], fun _ _ => by simp [running, rec'], fun _ _ => rfl, fun _ h => h, arg, owner, others⟩
    kind := fun _ _ _ _ _ _ cls _ => by simp [member, cls]
    sought := fun _ _ _ _ _ _ _ _ cls has _ => by simp [member, cls, has]
    sought_keeps := fun _ _ _ _ _ _ h => h
    own := fun _ _ d _ _ _ _ _ cls has slot is _ no h => by
      simp only [member, h.1.1.2.1 d is, no, cls, Option.bind_some, has]
      split
      · next e => cases e; cases slot
      · split <;> rfl
    own_keeps := fun _ _ _ _ _ _ h => h
    prop := fun _ _ _ _ f _ => by simp [running, f]
    hands := fun _ => ⟨fun w h => by simp only [running, h.2.1.1], fun _ h => h, fun _ _ => rfl, fun _ h => h, fun _ _ => rfl⟩
    unwinds := fun L _ _ _ _ more _ _ => ⟨fun w h => tick L w more h⟩
    through := fun L _ e _ _ => ⟨fun _ _ => rfl, fun _ h => h, wait L e⟩
    linked := fun _ _ _ _ _ _ h => h
    is_exc := fun _ _ _ w _ _ h => ⟨w, rfl, h⟩
    taken := fun _ _ => rfl
    handled := fun _ _ h => h.2.1.2.2.1
    saved := fun _ _ h => h.2.1.2.2.2
    handles := fun L _ ve e _ more mild met => ⟨⟨fun w h => tick L w more h⟩, enter (M := L.less 1) mild met, fun w h u q => back (L := L.less 1) (M := L.less 1) rfl h.2.1.2.2.2 w h u q, let_go (L := L.less 1) mild met⟩
    drops := fun L M ve e mild met under_ => ⟨fun w h u q => back under_.2.2 (under_.2.2 ▸ h.2.1.2.2.2.under under_.1 under_.2.1) w h u q, fun w h => let_go (L := M) mild (met.under under_.1 under_.2.1) w h⟩
    unsaid := fun L a d x args w saved whole na nx h => by
      have ne {u : U} (q : L.isDict u) : u ≠ a := fun e => na (.inr (.inl (e ▸ q)))
      have nex {u : U} (q : L.excs u ≠ none) : u ≠ x := fun e => nx (.inr (.inr (e ▸ q)))
      have ex {u : U} (q : L.excs u ≠ none) : (L.thrown a d x args).excs u = L.excs u := under_other _ _ (nex q)
      refine ⟨⟨⟨h.1.1.1, fun u q => (h.1.1.2.1 u (.inl q)).trans (under_other _ _ (ne q)), h.1.1.2.2⟩, h.1.2.1, fun u q => h.1.2.2.1 u ?_, whole, fun u b q => h.1.2.2.2.2 u b ((ex (by rw [q]; nofun)).trans q)⟩,
        h.2.less rfl saved (fun _ q => q) (fun _ => .inl) (fun u q => by rw [ex q]; exact q) (fun _ _ q => q) fun _ q => q⟩
      rcases q with q | q | q
      · exact .inl q
      · exact .inr (.inl (.inl q))
      · exact .inr (.inr (by rw [ex q]; exact q)) }

/-- In this machine `raise` does what `Raising` says, **each time with another exception**. -/
theorem raising (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve gl bu : U) (args : Array Value) (small : ∀ v ∈ args, light v = true) (ex : LeanPython.VM.E) :
    Any.Raising (running X names ve args) (Tells X names) gl bu ex ve args := by
  rintro s F d fr - - - more w ⟨c, h, o⟩
  have dead (n : Nat) : ¬s.live (names (w.made + n)) := fun q => by obtain ⟨i, lt, e⟩ := h.1.2.2.1 _ q; have := apart _ _ e; omega
  have ne : names (w.made + 1) ≠ names w.made := fun e => by have := apart _ _ e; omega
  have not (u : U) : ¬s.live u → ¬s.isList u ∧ ¬s.isDict u ∧ s.excs u = none := fun n => ⟨fun q => n (.inl q), fun q => n (.inr (.inl q)), Classical.not_not.1 fun q => n (.inr (.inr q))⟩
  obtain ⟨a1, a2, a3⟩ := not _ (dead 0)
  obtain ⟨b1, b2, b3⟩ := not _ (dead 1)
  have one : Peace X names { (s.life c F d).cell (names w.made) .empty with isDict := fun u => s.isDict u ∨ u = names w.made } { w with made := w.made + 1, cells := under w.cells (names w.made) .empty } :=
    h.2.more apart rfl rfl rfl rfl (Nat.lt_succ_self _) (fun u ne => ⟨rfl, under_other _ _ ne, rfl⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 a1⟩)
      (fun u => ⟨fun q => q.imp_right fun q => ⟨.inr rfl, q⟩, fun q => q.imp_right (·.2)⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd a3 q.1⟩)
      (fun q => absurd q a1) (fun _ => by show ∀ v, v ∈ (under w.cells _ _ _).vals ∨ v ∈ (under w.cells _ _ _).slots → _; rw [under_same]; simp [Dict.empty]) (fun q => absurd a3 q) rfl rfl
  have two : Peace X names ((s.thrown (names w.made) (names (w.made + 1)) args).life (under c (names w.made) .empty) F d)
      { w with made := w.made + 2, ticks := w.ticks + 1, cells := under w.cells (names w.made) .empty, excs := under w.excs (names (w.made + 1)) (some args) } := by
    have no : ¬(s.isDict (names (w.made + 1)) ∨ names (w.made + 1) = names w.made) := fun q => q.elim b2 ne
    refine one.more (w' := { w with made := w.made + 2, ticks := w.ticks + 1, cells := under w.cells (names w.made) .empty, excs := under w.excs (names (w.made + 1)) (some args) }) apart rfl rfl rfl rfl (Nat.lt_succ_self _)
      (fun u ne => ⟨rfl, rfl, under_other _ _ ne⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 b1⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 no⟩) (fun u => ?_)
      (fun q => absurd q b1) (fun q => absurd q no) (fun _ b is v m => ?_) rfl rfl
    · show under s.excs (names (w.made + 1)) (some args) u ≠ none ↔ s.excs u ≠ none ∨ under s.excs (names (w.made + 1)) (some args) (names (w.made + 1)) ≠ none ∧ u = names (w.made + 1)
      rw [under_same]
      by_cases e : u = names (w.made + 1)
      · subst e; rw [under_same]; simp
      · rw [under_other _ _ e]; simp [e]
    · have is : under w.excs (names (w.made + 1)) (some args) (names (w.made + 1)) = some b := is
      rw [under_same] at is; injection is with is; subst is
      exact .small (small v m)
  refine ⟨_, _, rfl, names w.made, names (w.made + 1), rfl, dead 0, dead 1, ⟨w, c, h, o⟩, under c (names w.made) .empty, ⟨⟨⟨h.1.1.1, fun u q => ?_, h.1.1.2.2.1, by have := h.1.1.2.2.2; show s.left - 1 + (w.ticks + 1) < 1024; simp only at this; omega⟩,
    h.1.2.1, fun u q => ?_, fun u q => ?_, fun u b q => ?_⟩, two⟩, fun u q => ?_⟩
  · by_cases e : u = names w.made
    · subst e; exact (under_same ..).trans (under_same ..).symm
    · exact (under_other _ _ e).trans ((h.1.1.2.1 u (q.resolve_right e)).trans (under_other _ _ e).symm)
  · rcases (s.live_thrown ..).1 q with q | rfl | rfl
    · obtain ⟨i, lt, e⟩ := h.1.2.2.1 u q; exact ⟨i, Nat.lt_add_right 2 lt, e⟩
    · exact ⟨_, Nat.lt_succ_self _, rfl⟩
    · exact ⟨_, Nat.lt_add_of_pos_right (by decide), rfl⟩
  · by_cases e : u = names w.made
    · subst e
      refine ⟨?_, ?_⟩ <;> simp only [under_same]
      · exact ⟨cols_empty.1, by simp [Dict.empty], bare_empty⟩
      · simp [Dict.empty]
    · have := h.1.2.2.2.1 u (q.resolve_right e)
      simp only [under_other _ _ e]
      exact ⟨this.1, fun v m => (this.2.1 v m).mono (fun _ q => q) fun _ => .inl, this.2.2⟩
  · by_cases e : u = names (w.made + 1)
    · subst e; exact (under_same ..).trans ((under_same ..).symm.trans q)
    · exact (under_other _ _ e).trans (h.1.2.2.2.2 u b ((under_other _ _ e).symm.trans q))
  · by_cases e : u = names w.made
    · subst e; simp only [Stock.thrown, Stock.dict, under_same]
      exact ⟨cols_empty.1, by rw [show pairs Dict.empty = [] by simp [pairs, zipped, Dict.empty]]; exact keyed_nil, by simp [pairs, zipped, Dict.empty]⟩
    · simp only [Stock.thrown, Stock.dict, Stock.said, under_other _ _ e]; exact o u (q.resolve_right e)
/-- **The law that these theorems asked before is false there**: wherever something is told of a world, no value `v` is the one that `raise` gets in every world of which the same is told. A cell may have
been made that nothing speaks of, and the next one is another. -/
theorem old_refused (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) (fr : Frame) (ex : LeanPython.VM.E) (s : Stock) (F : Frame → Option Vars) (d : Nat)
    (w : Store) (h : Any.Told (Tells X names) s F d w) : ¬∃ v, ∀ w, Any.Told (Tells X names) s F d w → ∃ t, (running X names ve args).eval fr ex w = some (v, t) := by
  rintro ⟨v, all⟩
  obtain ⟨c, q, o⟩ := h
  obtain ⟨_, e0⟩ := all w ⟨c, q, o⟩
  obtain ⟨_, e1⟩ := all { w with made := w.made + 1 } ⟨c, ⟨⟨q.1.1, q.1.2.1, fun u l => (q.1.2.2.1 u l).imp fun _ z => ⟨Nat.lt_succ_of_lt z.1, z.2⟩, q.1.2.2.2⟩, q.2.1,
    q.2.2.imp fun _ => .imp fun _ => .imp fun _ z => ⟨z.1, z.2.1, fun u l => (z.2.2.1 u l).imp fun _ z => ⟨Nat.lt_succ_of_lt z.1, z.2⟩, z.2.2.2⟩⟩, o⟩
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
  exact never_quiet (fun w : Store => w.alert || decide (1024 ≤ w.ticks)) (makes X names).tick (fun w => ⟨1024, by show (_ || _) = true; rw [decide_eq_true (by have := all 1024 w; omega), Bool.or_true]⟩) (A L) (quiet L) (tick L) w

/-- **And the laws that let any value in, and any exception wait.** One of every two that follow was asked as here, with the others that they name: there is no world at all where they all hold and something is
told of a frame. **An exception waits, and nothing waits**: `Hands.clear` says that `refusal` finds nothing, wherever something is told; the write in `pendErr` was said to keep what is told. -/
theorem old_wait_refused (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (P : Store → Prop) (clear : ∀ w, P w → ((running X names ve args).refusal w).1 = none)
    (wait : ∀ e, Stays P ((running X names ve args).mem.wait e)) (w : Store) : ¬P w := fun h => by
  have := clear _ (wait (.bool true) w h)
  simp only [running, storage] at this; cases this
/-- **A cell in a variable** is not what is read there: `slotGetPrim` gives what the cell holds. -/
theorem old_locals_refused (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (fr : Frame) (some_ : 0 < fr.code.info.slotNames.size) (P : Vars → Store → Prop)
    (l : Any.Locals (running X names ve args) fr (fun _ => True) P) (σ : Vars) (free_ : light (σ 0) = true) (w : Store) (u : U) (holds : w.held u ≠ .cell u) : ¬P σ w := fun h => by
  have r := l.read _ 0 _ some_ (l.put σ 0 (.cell u) w some_ free_ trivial h)
  have at_ : (((running X names ve args).set fr 0 (.cell u) w).vars fr) 0 = .cell u := by simp [running, Store.var, Vars.set]
  have kept : ((running X names ve args).set fr 0 (.cell u) w).held = w.held := Store.ends_held ..
  have get (w' : Store) (e : w'.vars fr 0 = .cell u) : ((running X names ve args).get fr 0 w').1 = w'.held u := by simp only [running, e]
  rw [get _ at_, kept] at r
  exact holds (r.trans (by simp [Vars.set]))
/-- **A value whose end runs code**, in a variable of a frame that ends: the frame is told no more, and its end was said to change nothing of the rest. -/
theorem old_end_refused (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (c : U) (loud : ¬X.tame c) (loud' : ¬X.mild c) (fr : Frame) (some_ : 0 < fr.code.info.slotNames.size) (A : Life → Store → Prop)
    (quiet : ∀ L w, A L w → ((running X names ve args).attending w).1 = false) (l : ∀ L : Life, L.frames fr ≠ none → Any.Locals (running X names ve args) fr (fun _ => True) fun σ => A (L.frame fr σ))
    (forget : ∀ L w, A L w → A { L with frames := closed L.frames fr } w) (ends : ∀ L w, L.frames fr = none → A L w → A L ((running X names ve args).drop fr w))
    (L : Life) (σ : Vars) (is : L.frames fr = some σ) (free_ : light (σ 0) = true) (w : Store) : ¬A L w := fun h => by
  have same : L.frame fr σ = L := by simp only [Life.frame, opened_self is]
  have one := (l L (by rw [is]; nofun)).put σ 0 (.obj (.cls c) c .unbound) w some_ free_ trivial (by show A (L.frame fr σ) w; rw [same]; exact h)
  have two := quiet _ _ (ends _ _ (by simp [closed]) (forget _ _ one))
  have alert : ((running X names ve args).drop fr ((running X names ve args).set fr 0 (.obj (.cls c) c .unbound) w)).alert = true :=
    Store.ends_some (v := .obj (.cls c) c .unbound) ⟨0, by simp [running, Store.var, Vars.set]⟩ (.inst loud loud')
  have : (_ || _) = false := two
  rw [alert] at this; cases this

/-- **A function that only the variable holds**: the same, so `Facts.kept` cannot be left out of `Quiet`. If any function that is told could be put in a variable, no world would have a frame told: `g` ends with the frame, and what it holds with it. -/
theorem lone_function_refused (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (g : U) (alone : ¬X.kept g) (fr : Frame) (some_ : 0 < fr.code.info.slotNames.size) (A : Life → Store → Prop)
    (quiet : ∀ L w, A L w → ((running X names ve args).attending w).1 = false)
    (l : ∀ L : Life, L.frames fr ≠ none → Any.Locals (running X names ve args) fr (fun v => X.quiet L.isList L.isDict v ∨ v = .func g) fun σ => A (L.frame fr σ))
    (forget : ∀ L w, A L w → A { L with frames := closed L.frames fr } w) (ends : ∀ L w, L.frames fr = none → A L w → A L ((running X names ve args).drop fr w))
    (L : Life) (σ : Vars) (is : L.frames fr = some σ) (free_ : light (σ 0) = true) (w : Store) : ¬A L w := fun h => by
  have same : L.frame fr σ = L := by simp only [Life.frame, opened_self is]
  have one := (l L (by rw [is]; nofun)).put σ 0 (.func g) w some_ free_ (.inr rfl) (by show A (L.frame fr σ) w; rw [same]; exact h)
  have two := quiet _ _ (ends _ _ (by simp [closed]) (forget _ _ one))
  have alert : ((running X names ve args).drop fr ((running X names ve args).set fr 0 (.func g) w)).alert = true :=
    Store.ends_some (v := .func g) ⟨0, by simp [running, Store.var, Vars.set]⟩ (.func alone)
  have : (_ || _) = false := two
  rw [alert] at this; cases this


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
    (small : ∀ v ∈ args, light v = true) (exc : LeanPython.VM.E) (d0 : Nat) : ∃ (X : Facts) (r f wf g c ve : U) (ci : ClassFacts) (gate mix error wn len app n calls noted cell fail : Nm),
      Module X (names 0) (names 1) r f wf g c ve ci gate mix error wn len app n calls noted cell fail "a" "b" (by decide) (by decide) exc ∧ d0 + 2 < X.limit ∧ X.mild ve ∧ X.Keeps ve ∧
      ∃ (W : Type) (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (T : Dict → Prop) (Easy : Value → Prop)
        (A : Life → W → Prop) (s : Stock) (w0 : W), Any.Runtime m k i learn share X T Easy A ∧ Any.Raising m A (names 0) (names 1) exc ve args ∧ Any.Told A s (fun _ => none) d0 w0 ∧ s.left = 1023 := by
  have ne {i j : Nat} (h : i ≠ j) : names i ≠ names j := fun e => h (apart i j e)
  let nm := Nm.plain
  let ci : ClassFacts := { kind := 2, has := fun n => some (if n.s = "value" then .obj prop (names 0) (.prop (names 9)) else .unbound), new_ := names 8, init := names 5, ordinary := true }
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
    classes := fun u => some (if u = names 10 then { kind := 0, has := fun _ => none, new_ := names 12, init := names 13, keeps := true, ordinary := true } else ci)
    props := fun _ => some { get := .func (names 6) }
    limit := d0 + 3
    mild := (· = names 10), tame := (· = names 7) }
  have key_ {a b : String} (h : a ≠ b) : key (nm a) ≠ key (nm b) := fun e => h ((mkText_inj a b).1 e)
  have hash (a : String) : (nm a).h = hashOf (key (nm a)) := by show hashStr a = hashOf (mkText a); unfold mkText; split <;> rfl
  refine ⟨X, names 2, names 3, names 4, names 6, names 7, names 10, ci, nm "Gate", nm "mixed", nm "ValueError", nm "weighted", nm "len", nm "append", nm "value", nm "calls", nm "seen", nm "cell", nm "fail",
    ?_, by show d0 + 2 < d0 + 3; omega, rfl,
    ⟨_, _, _, rfl, by simp, by simp, rfl, rfl, by simp, by simp [isCls], other⟩, Store, running X names (names 10) args, makes X names, member X, _, _, Right, (light · = true), Tells X names, ⟨Vars.of #[], fun _ => #[], fun _ => [], fun _ => False, fun _ => False, fun _ => none, 1023, .none⟩,
    { lists := fun _ => #[], cells := fun _ => .empty, held := fun _ => .none, vars := fun _ => Vars.of #[], made := 0, frames := 0, depth := d0, pending := .none, handled := .none, excs := fun _ => none, ticks := 0, alert := false },
    runtime names apart X _ args, raising names apart X _ _ _ args small exc,
    ⟨fun _ => .empty, ⟨⟨⟨rfl, fun _ _ => rfl, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h), fun _ h => h.elim False.elim (·.elim False.elim fun h => absurd rfl h), fun _ h => h.elim, fun _ _ h => nomatch h⟩,
      ⟨rfl, rfl, rfl, .inl rfl⟩, fun _ => False, fun _ => False, fun _ => False, ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ _ h => h.elim⟩, ⟨fun _ h => h, fun _ h => h, fun _ h => absurd rfl h⟩, fun _ h => h.elim False.elim (·.elim False.elim False.elim),
      fun _ _ h => (nomatch h), fun _ h => h.elim, (fun _ h => nomatch h), nofun, nofun⟩, fun _ h => h.elim⟩, rfl⟩
  exact {
    run_ := func_is (b := bR) (by simp [X]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    mixed_ := func_is (b := bM) (by simp [X, ne]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    weighted_ := func_is (b := bS) (by simp [X, ne]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    init_ := func_is (b := bI) (by simp [X, ci, ne]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    getter_ := func_is (b := bG) (by simp [X, ne]) ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    class_ := by simp [X, ne]
    tame := rfl
    simple := by have : ci.kind = 2 := rfl; unfold ClassFacts.Simple; rw [this]; exact ⟨by decide, by decide, by decide, by decide, rfl⟩
    ordinary := rfl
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
