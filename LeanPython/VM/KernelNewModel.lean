/- What `run_ends` asks holds together: the laws of a new cell and the rest, for any machine, the interpreter as one, and a machine where they hold. After `KernelNew.lean`; nothing of the
program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelNew
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

/-- What `KernelNew.lean` speaks of besides `Machine`: new cells, the display of a dict, what a class has, the handlers, and a call. `none`: it gives no value. -/
structure Shop (W : Type) where
  tick : W → W
  cell : Array Value → Step W U
  cellD : Dict → Step W U
  cellE : Array Value → Step W U
  begin_ : UInt64 → Nat → Step W Dict
  finish : Dict → UInt64 → Nat → W → W
  more : Value → W → W
  held : Value → W → W
  next : Dict → UInt64 → String → Step W Bool
  find : Dict → Value → W → Option (Option Nat × W)
  hook : Step W CallFn
  cls : U → Step W ClassData
  new_ : U → Step W (Option Value)
  init_ : U → Step W (Option Value)
  first : Fn → Step W Bool
  isObject : Value → Bool
  isType : Value → Bool
  enter : Value → Step W Value
  leave : Value → W → W
  letGo : Value → W → W
  call : U → Array Value → W → Option (Except Value Value × W)

/-- The value or the exception, and the world after it, **where the exception is taken** (`Carries`); `none` if it never ends. -/
def ended {α : Type} : End α → Option (Except Value α × World) | .ok a t => some (.ok a, t) | .err t => some (.error (raised t), after takeErr t) | .never => none

def called (y : M Value) (w : World) : Option (Except Value Value × World) := ended (view y w)

noncomputable def shop : Shop World where
  tick := after (Gc.tick 0)
  cell a := act (mkU a)
  cellD d := act (mkU d)
  cellE a := act (mkU ({ args := a } : ExcData))
  begin_ h n := act (Dict.begin h n)
  finish d h n := after (Dict.finish d h n)
  more v := after (oneMore v)
  held v := after (held v)
  next d h s := act (d.nextIs h s)
  find d k w := got (M.view (d.find (hashOf k) k eqv) w)
  hook := act callHook.get
  cls c := act (rdCls c)
  new_ c := act (lookupMro (.cls c) "__new__")
  init_ c := act (lookupMro (.cls c) "__init__")
  first f := act (do samePtr f (← excInit.get))
  isObject c := isCls c objectT
  isType c := isCls c typeT
  enter e := act (enterHandler e)
  leave v := after (leaveHandler v)
  letGo e := after (letEnd e)
  call f a := called (callFunc f a #[])

/-- `Machine.Reads`, for the cells that a call of a class reads. -/
class Shop.Reads {W : Type} (k : Shop W) : Prop where
  hook : ∀ w, (k.hook w).2 = w
  cls : ∀ c w, (k.cls c w).2 = w
instance shop_reads : shop.Reads where
  hook := Cell.get_state _
  cls _ := Cell.get_state _

namespace Any
variable {W F R : Type} (m : Machine W F R) (k : Shop W)
structure News (T : Kinds Dict) (Fit : Kinds Value) (P : Stock → W → Prop) : Prop where
  tick : ∀ s : Stock, 0 < s.left → ∀ w, P s w → P (s.less 1) (k.tick w)
  list_new : ∀ s a w, P s w → ¬s.live (k.cell a w).1
  list_ : ∀ (s : Stock) a w, P (s.less 1) w → (∀ v ∈ a, Fit s.isList s.isDict v) → P (s.list (k.cell a w).1 a) (k.cell a w).2
  dict_new : ∀ s d w, P s w → T s.isList s.isDict d → Cols d → Keyed (pairs d) → ¬s.live (k.cellD d w).1
  dict_ : ∀ (s : Stock) d w, P (s.less 1) w → T s.isList s.isDict d → Cols d → Keyed (pairs d) → P (s.dict (k.cellD d w).1 (pairs d)) (k.cellD d w).2
  light : ∀ l d v, light v = true → Fit l d v
structure Errors (Fit : Kinds Value) (P : Stock → W → Prop) : Prop where
  exc_new : ∀ s a w, P s w → ¬s.live (k.cellE a w).1
  exc_ : ∀ s a w, P s w → (∀ v ∈ a, Fit s.isList s.isDict v) → P (s.said (k.cellE a w).1 a) (k.cellE a w).2
structure Tables (T : Dict → Prop) (Fit : Value → Prop) : Prop where
  small : ∀ d, T d → d.vals.size < 0x40000000
  find : ∀ d k, T d → Keyed (pairs d) → plain k = true →
    m.mem.find d (hashOf k) k = Dict.unsure ∨ m.mem.find d (hashOf k) k = match place d k with | some i => i.toUSize | none => Dict.nowhere
  push : ∀ d k v, T d → Keyed (pairs d) → plain k = true → place d k = none → v ≠ .unbound → Fit k → Fit v → d.vals.size < 0x10000 → T (m.mem.push d (hashOf k) k v)
  set : ∀ d k v i, T d → place d k = some i → v ≠ .unbound → Fit v → m.mem.set d i v = { d with vals := d.vals.set! i v } ∧ T { d with vals := d.vals.set! i v }
  erase : ∀ d k i, T d → place d k = some i → T (m.mem.erase d i)
structure Shows (T : Dict → Prop) (Fit : Value → Prop) (P : W → Prop) : Prop where
  tables : Tables m T Fit
  begin_ : ∀ h n w, P w → T (k.begin_ h n w).1
  begin_keeps : ∀ h n, Stays P (k.begin_ h n).next
  finish_keeps : ∀ d h n, T d → Stays P (k.finish d h n)
  more_keeps : ∀ v, Stays P (k.more v)
  held_keeps : ∀ v, Stays P (k.held v)
  next_keeps : ∀ d h s, Stays P (k.next d h s).next
  fill : ∀ d s (h : Plain s) v w, P w → T d → Keyed (pairs d) → place d (.str s (h := h)) = none → (k.next d (hashStr s) s w).1 = true → v ≠ .unbound → Fit v → d.vals.size < 0x10000 → T (d.fill v)
  odd : ∀ d v, T d → Keyed (pairs d) → plain v = true → m.mem.find d (hashOf v) v = Dict.unsure → ∀ w, P w → ∃ t, k.find d v w = some (place d v, t) ∧ P t
structure Classes (c f q : U) (qD : NFn) (T : Dict → Prop) (P : W → Prop) : Prop where
  hook : ∀ w, P w → (k.hook w).1 = callAny
  cls : ∀ w, P w → Ordinary T (k.cls c w).1
  new_ : ∀ w, P w → (k.new_ c w).1 = some (.bi "__new__" 0 q)
  new_keeps : Stays P (k.new_ c).next
  init_ : ∀ w, P w → (k.init_ c w).1 = some (.func f)
  init_keeps : Stays P (k.init_ c).next
  newD_ : ∀ w, P w → (m.rdFn q w).1 = qD
  owner : k.isObject qD.owner = true
  others : k.isType (.cls c) = false
section
variable {m k} {c f q : U} {qD : NFn} {T : Dict → Prop} {P : W → Prop}
theorem Classes.hook_keeps [k.Reads] (_ : Classes m k c f q qD T P) : Stays P k.hook.next := fun w h => as_was (Shop.Reads.hook (k := k) w) h
theorem Classes.cls_keeps [k.Reads] (_ : Classes m k c f q qD T P) : Stays P (k.cls c).next := fun w h => as_was (Shop.Reads.cls (k := k) c w) h
theorem Classes.newD_keeps [m.Reads] (_ : Classes m k c f q qD T P) : Stays P (m.rdFn q).next := fun w h => as_was (Machine.Reads.rdFn (m := m) q w) h
end
structure Keeping (c g q : U) (gD qD : NFn) (T : Dict → Prop) (P : W → Prop) : Prop where
  hook : ∀ w, P w → (k.hook w).1 = callAny
  cls : ∀ w, P w → Ordinary T (k.cls c w).1
  new_ : ∀ w, P w → (k.new_ c w).1 = some (.bi "__new__" 0 q)
  new_keeps : Stays P (k.new_ c).next
  init_ : ∀ w, P w → (k.init_ c w).1 = some (.bi "__init__" 2 g)
  init_keeps : Stays P (k.init_ c).next
  newD_ : ∀ w, P w → (m.rdFn q w).1 = qD
  initD_ : ∀ w, P w → (m.rdFn g w).1 = gD
  first : ∀ w, P w → (k.first gD.fn w).1 = true
  first_keeps : Stays P (k.first gD.fn).next
  keeps : qD.keeps = true
  owner : k.isObject qD.owner = false
  others : ∀ t ∈ Shortcuts, isCls (.cls c) t = false
section
variable {m k} {c g q : U} {gD qD : NFn} {T : Dict → Prop} {P : W → Prop}
theorem Keeping.hook_keeps [k.Reads] (_ : Keeping m k c g q gD qD T P) : Stays P k.hook.next := fun w h => as_was (Shop.Reads.hook (k := k) w) h
theorem Keeping.cls_keeps [k.Reads] (_ : Keeping m k c g q gD qD T P) : Stays P (k.cls c).next := fun w h => as_was (Shop.Reads.cls (k := k) c w) h
theorem Keeping.newD_keeps [m.Reads] (_ : Keeping m k c g q gD qD T P) : Stays P (m.rdFn q).next := fun w h => as_was (Machine.Reads.rdFn (m := m) q w) h
theorem Keeping.initD_keeps [m.Reads] (_ : Keeping m k c g q gD qD T P) : Stays P (m.rdFn g).next := fun w h => as_was (Machine.Reads.rdFn (m := m) g w) h
end
structure Handles (fr : F) (e : Value) (P Q : W → Prop) (In : W → Prop := Q) : Prop extends Unwinds m fr e P Q where
  enter : ∀ w, Q w → In (k.enter e w).2
  leave : ∀ w, Q w → ∀ u, In u → Q (k.leave (k.enter e w).1 u)
  let_go : Stays Q (k.letGo e)
structure Drops (e : Value) (From P : W → Prop) (In : W → Prop := P) : Prop where
  leave : ∀ w, From w → ∀ u, In u → P (k.leave (k.enter e w).1 u)
  let_go : Stays P (k.letGo e)
structure Runner (fr : F) (P : Stock → W → Prop) (T : Kinds Dict) (Fit : Kinds Value) (c f q g ve : U) (qD : NFn) (gate mix value : Nm) : Prop where
  size : m.size fr = 7
  news : News k T Fit P
  locals : ∀ s : Stock, Locals m fr (Fit s.isList s.isDict) fun σ => P { s with vars := σ }
  tuple_ : ∀ l d a, (∀ v ∈ a, Fit l d v) → Fit l d (.tuple a)
  list_ : ∀ l d r, l r → Fit l d (.list r)
  inst : ∀ (l d : U → Prop) r, d r → Fit l d (.obj (.cls c) r .unbound)
  calls : ∀ s, Calls m fr (P s)
  shows : ∀ s : Stock, Shows m k (T s.isList s.isDict) (Fit s.isList s.isDict) (P s)
  classes : ∀ s : Stock, Classes m k c f q qD (T s.isList s.isDict) (P s)
  gate_ : ∀ s, Named m fr gate (.cls c) (P s)
  mixed_ : ∀ s, Named m fr mix (.func g) (P s)
  value_ : ∀ s, Named m fr value (.cls ve) (P s)
  handles : ∀ (s : Stock) e, 0 < s.left → s.Met ve e → Handles m k fr e (P s) (P (s.less 1)) (P ((s.less 1).catch_ e))
  drops : ∀ (s s' : Stock) e, s.Met ve e → s.Under s' → Drops k e (P s) (P s') (P (s'.catch_ e))
  forget : ∀ (s0 s : Stock) a x args w0 w, P s0 w0 → s0.Alike s → ¬s.live a → ¬s.live x → P (s.thrown a x args) w → P (s.less 1) w
/-- `Ends`. -/
def Ends (P : W → Prop) (f : U) (a : Array Value) (o : Except Value Value) (Q : W → Prop) : Prop := ∀ w, P w → ∃ t, k.call f a w = some (o, t) ∧ Q t
/-- `Goes`. -/
def Goes (P : W → Prop) (f : U) (a : Array Value) (o : Option Value) (Q : W → Prop) (E : Value → W → Prop) : Prop := ∀ w, P w →
  match o with | some v => ∃ t, k.call f a w = some (.ok v, t) ∧ Q t | none => ∃ e t, k.call f a w = some (.error e, t) ∧ E e t
def Fills (P : Stock → W → Prop) (c f : U) (calls noted cell fail : Nm) (bad : Bool) : Prop := ∀ (s : Stock) (d a : U), s.isDict d → s.isList a → s.dicts d = [] →
  Ends k (P s) f #[.obj (.cls c) d .unbound, .list a, .bool bad] (.ok .none) (P (s.now s.lists d (fresh calls noted cell fail a bad)))
def Mixing (P : Stock → W → Prop) (c g : U) (calls noted cell fail : Nm) (bad : Bool) (ve : U) (args : Array Value) (ka kb : Value) : Prop := ∀ (s : Stock) (xs dd d a b : U),
  s.isList xs → s.isDict dd → s.isDict d → s.isList a → s.isList b → s.lists xs = #[.int 2, .int (-1), .int 4] → s.dicts dd = [(ka, .list a), (kb, .list b)] → s.dicts d = fresh calls noted cell fail a bad →
  (s.lists a).size < 0x10000 → (if bad then 3 else 0) ≤ s.left →
  let t := s.now ((s.lists.grow a (.int 12)).grow a (.int 7)) d (counted (fresh calls noted cell fail a bad) calls noted 0 (s.lists.grow a (.int 12) a))
  Goes k (P s) g #[.list xs, .dict dd, .obj (.cls c) d .unbound] (outcome ((s.lists.grow a (.int 12)).grow a (.int 7)) b (if bad then none else some a)) (P t) (Thrown P (t.less 2) ve args)
end Any

section
variable {fr : Frame} {P : Stock → World → Prop} {T : Dict → Prop} {Put : Value → Prop} {TK : Kinds Dict} {Fit : Kinds Value} {c f q g ve : U} {qD : NFn} {gate mix value calls noted cell fail : Nm}
  {x ka kb : Value} {bad : Bool} {args : Array Value}
theorem ended_iff (e : End Value) (o : Except Value Value) (t : World) :
    ended e = some (o, t) ↔ match o with | .ok v => e = .ok v t | .error x => ∃ u, e = .err u ∧ raised u = x ∧ after takeErr u = t := by
  cases o <;> cases e <;> simp [ended]
theorem ends_from {A B : World → Prop} (y : M Value) {o : Except Value Value} : Ends A y o B ↔ ∀ w, A w → ∃ t, called y w = some (o, t) ∧ B t := by
  unfold called
  cases o with
  | ok v => exact forall_congr' fun w => imp_congr_right fun _ => exists_congr fun t => and_congr_left' (ended_iff (view y w) (.ok v) t).symm
  | error e =>
    refine forall_congr' fun w => imp_congr_right fun _ => ?_
    generalize view y w = v
    exact ⟨fun ⟨t, run, is, bt⟩ => ⟨_, (ended_iff v (.error e) _).2 ⟨t, run, is, rfl⟩, bt⟩, fun ⟨t, run, bt⟩ =>
      let ⟨u, run, is, eq⟩ := (ended_iff v (.error e) t).1 run; ⟨u, run, is, eq ▸ bt⟩⟩
theorem ends_iff {A B : World → Prop} {r : U} {a : Array Value} {o : Except Value Value} : Ends A (callFunc r a #[]) o B ↔ Any.Ends shop A r a o B := by
  have h (y : M Value) (e : shop.call r a = called y) : Ends A y o B ↔ Any.Ends shop A r a o B := by
    unfold Any.Ends; rw [e]; exact ends_from y
  refine h _ ?_
  simp only [shop]
theorem goes_iff {A B : World → Prop} {E : Value → World → Prop} {r : U} {a : Array Value} {o : Option Value} : Goes A (callFunc r a #[]) o B E ↔ Any.Goes shop A r a o B E := by
  have c : shop.call r a = called (callFunc r a #[]) := by simp only [shop]
  unfold Any.Goes; rw [c]
  cases o with
  | some v => exact (ends_from (o := .ok v) _)
  | none =>
    refine forall_congr' fun w => imp_congr_right fun _ => ?_
    unfold called
    generalize view (callFunc r a #[]) w = v
    exact ⟨fun ⟨t, run, et⟩ => ⟨_, _, (ended_iff v (.error _) _).2 ⟨t, run, rfl, rfl⟩, et⟩, fun ⟨e, t, run, et⟩ =>
      let ⟨u, run, is, eq⟩ := (ended_iff v (.error e) t).1 run; ⟨u, run, by rw [is, eq]; exact et⟩⟩
theorem news_iff : News TK Fit P ↔ Any.News shop TK Fit P := ⟨fun h => ⟨h.tick, h.list_new, h.list_, h.dict_new, h.dict_, h.light⟩, fun h => ⟨h.tick, h.list_new, h.list_, h.dict_new, h.dict_, h.light⟩⟩
theorem tables_iff : Tables T Put ↔ Any.Tables python T Put := ⟨fun h => ⟨h.small, h.find, h.push, h.set, h.erase⟩, fun h => ⟨h.small, h.find, h.push, h.set, h.erase⟩⟩
theorem shows_iff {P : World → Prop} : Shows T Put P ↔ Any.Shows python shop T Put P := by
  have one (d : Dict) (k : Value) (w t : World) (a : Option Nat) : shop.find d k w = some (a, t) ↔ view (d.find (hashOf k) k eqv) w = .ok a t := by rw [← got_iff]; simp only [shop]
  exact ⟨fun h => ⟨tables_iff.1 h.tables, h.begin_, h.begin_keeps, h.finish_keeps, h.more_keeps, h.held_keeps, h.next_keeps, h.fill,
      fun d k t ke p o w pw => (h.odd d k t ke p o w pw).imp fun _ q => ⟨(one ..).2 q.1, q.2⟩⟩,
    fun h => ⟨tables_iff.2 h.tables, h.begin_, h.begin_keeps, h.finish_keeps, h.more_keeps, h.held_keeps, h.next_keeps, h.fill,
      fun d k t ke p o w pw => (h.odd d k t ke p o w pw).imp fun _ q => ⟨(one ..).1 q.1, q.2⟩⟩⟩
theorem classes_iff {P : World → Prop} : Classes c f q qD T P ↔ Any.Classes python shop c f q qD T P := by constructor <;> (intro h; cases h; constructor <;> first | assumption | exact get_keeps _ _)
theorem errors_iff : Errors Fit P ↔ Any.Errors shop Fit P := ⟨fun h => ⟨h.exc_new, h.exc_⟩, fun h => ⟨h.exc_new, h.exc_⟩⟩
theorem keeping_iff {q : U} {gD : NFn} {P : World → Prop} : Keeping c f q gD qD T P ↔ Any.Keeping python shop c f q gD qD T P := by constructor <;> (intro h; cases h; constructor <;> first | assumption | exact get_keeps _ _)
theorem handles_iff {P Q In : World → Prop} : Handles fr x P Q In ↔ Any.Handles python shop fr x P Q In :=
  ⟨fun h => ⟨unwinds_iff.1 h.toUnwinds, h.enter, h.leave, h.let_go⟩, fun h => ⟨unwinds_iff.2 h.toUnwinds, h.enter, h.leave, h.let_go⟩⟩
theorem drops_iff {P Q In : World → Prop} : Drops x P Q In ↔ Any.Drops shop x P Q In := ⟨fun h => ⟨h.leave, h.let_go⟩, fun h => ⟨h.leave, h.let_go⟩⟩
/-- **What `run_ends` asks of the interpreter is what `Any` says of the machine `python`, `shop`.** -/
theorem runner_iff : Runner fr P TK Fit c f q g ve qD gate mix value ↔ Any.Runner python shop fr P TK Fit c f q g ve qD gate mix value :=
  ⟨fun h => ⟨h.size, news_iff.1 h.news, fun s => locals_iff.1 (h.locals s), h.tuple_, h.list_, h.inst, fun s => calls_iff.1 (h.calls s), fun s => shows_iff.1 (h.shows s), fun s => classes_iff.1 (h.classes s),
      fun s => named_iff.1 (h.gate_ s), fun s => named_iff.1 (h.mixed_ s), fun s => named_iff.1 (h.value_ s), fun s e o q => handles_iff.1 (h.handles s e o q),
      fun s s' e o q => drops_iff.1 (h.drops s s' e o q), h.forget⟩,
    fun h => ⟨h.size, news_iff.2 h.news, fun s => locals_iff.2 (h.locals s), h.tuple_, h.list_, h.inst, fun s => calls_iff.2 (h.calls s), fun s => shows_iff.2 (h.shows s), fun s => classes_iff.2 (h.classes s),
      fun s => named_iff.2 (h.gate_ s), fun s => named_iff.2 (h.mixed_ s), fun s => named_iff.2 (h.value_ s), fun s e o q => handles_iff.2 (h.handles s e o q),
      fun s s' e o q => drops_iff.2 (h.drops s s' e o q), h.forget⟩⟩
theorem fills_iff : Fills P c f calls noted cell fail bad ↔ Any.Fills shop P c f calls noted cell fail bad :=
  ⟨fun h s d a x y z => (ends_iff (o := .ok .none)).1 (h s d a x y z), fun h s d a x y z => (ends_iff (o := .ok .none)).2 (h s d a x y z)⟩
theorem mixing_iff : Mixing P c g calls noted cell fail bad ve args ka kb ↔ Any.Mixing shop P c g calls noted cell fail bad ve args ka kb :=
  ⟨fun h s xs dd d a b x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => goes_iff.1 (h s xs dd d a b x1 x2 x3 x4 x5 x6 x7 x8 x9 x10),
    fun h s xs dd d a b x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => goes_iff.2 (h s xs dd d a b x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)⟩
end

-- ------------------------------------------------------------
-- A machine where they hold
-- ------------------------------------------------------------

section
variable {W F R : Type} (X : Type)
/-- The same operation in worlds that have `X` besides. -/
def both {W X α : Type} (s : Step W α) : Step (W × X) α := fun w => ((s w.1).1, (s w.1).2, w.2)
def Memory.beside (m : Memory W R) : Memory (W × X) R where
  find := m.find
  push := m.push
  set := m.set
  erase := m.erase
  read r := both (m.read r)
  modify r f w := (m.modify r f w.1, w.2)
  loop r h k w := (m.loop r h k w.1).map fun x => (x.1, x.2, w.2)
  room r w := (m.room r w.1).map fun x => (x, w.2)
  has r i v := both (m.has r i v)
  order := both m.order
  letGo v w := (m.letGo v w.1, w.2)
  wait e w := (m.wait e w.1, w.2)
  take := both m.take
def Machine.beside (m : Machine W F R) : Machine (W × X) F R where
  mem := m.mem.beside X
  attending := both (m.attending)
  tracing := both (m.tracing)
  stackLow := both (m.stackLow)
  listOpen := both (m.listOpen)
  hailed := both (m.hailed)
  frameObj a := both (m.frameObj a)
  setPos a := fun w => (m.setPos a w.1, w.2)
  getPos := both (m.getPos)
  args a b := both (m.args a b)
  get a b := both (m.get a b)
  set a b c := fun w => (m.set a b c w.1, w.2)
  setInt a b c := both (m.setInt a b c)
  rdList a := both (m.rdList a)
  push a b := fun w => (m.push a b w.1).map fun x => (x, w.2)
  glob a b := both (m.glob a b)
  built a b := both (m.built a b)
  rdFn a := both (m.rdFn a)
  is a b := both (m.is a b)
  refusal := both (m.refusal)
  hook := both (m.hook)
  isProp := m.isProp
  rdProp a := both (m.rdProp a)
  noAttr a := both (m.noAttr a)
  caught a b := fun w => (m.caught a b w.1, w.2)
  context a b := fun w => (m.context a b w.1, w.2)
  handled := both (m.handled)
  eval a b := fun w => (m.eval a b w.1).map fun x => (x.1, x.2, w.2)
  toExc a := fun w => (m.toExc a w.1).map fun x => (x.1, x.2, w.2)
  usual a b := both (m.usual a b)
  opened a b := both (m.opened a b)
  deep := both (m.deep)
  limit := both (m.limit)
  deepen a := fun w => (m.deepen a w.1, w.2)
  depth a := fun w => (m.depth a w.1, w.2)
  enter a := fun w => (m.enter a w.1, w.2)
  leave a := fun w => (m.leave a w.1, w.2)
  drop a := fun w => (m.drop a w.1, w.2)
  back a := fun w => (m.back a w.1, w.2)
  callPos a := fun w => (m.callPos a w.1, w.2)
  goOn := fun w => (m.goOn w.1, w.2)
  traceErr := both (m.traceErr)
  body := m.body
  size := m.size
end

/-- **No world is quiet for ever.** If an operation, done again and again, comes to be looked at (`attending`) from wherever it begins, as `Gc.tick` does after 1024 times at most, then a `P` whose worlds are
quiet and that the operation keeps is of no world at all: the theorems that ask for such a `P` would say nothing. Hence `Stock.left`. -/
theorem never_quiet {W : Type} (attending : W → Bool) (tick : W → W) (due : ∀ w, ∃ n, attending (Nat.repeat tick n w) = true) (P : W → Prop) (quiet : ∀ w, P w → attending w = false)
    (keeps : ∀ w, P w → P (tick w)) (w : W) : ¬P w := fun pw => by
  obtain ⟨n, at_⟩ := due w
  have all : ∀ n, P (Nat.repeat tick n w) := fun n => by induction n with | zero => exact pw | succ n ih => exact keeps _ ih
  rw [quiet _ (all n)] at at_; exact nomatch at_

namespace Model
/-- What `mixed` finds in the dict that it gets. -/
def held2 : Pairs → Option (U × U) | [(_, .list a), (_, .list b)] => some (a, b) | _ => none

/-- **All that `run_ends` asks holds together**, if there are cells enough (`cells`, all different: the kernel knows of `U` only that it is not empty): there are a machine, a memory with nothing in
it, and the two calls, `Gate.__init__` and `mixed`, that do what `init_call` and `mixed_call` say. The number of the cells made is the `depth` of `Whole`; **the machine counts the objects** (`made`), and from
the 1024th on it looks up from the program: 1023 can be made here, and no `P` that is quiet is kept by `tick` (`never_quiet`).
**`mixed` raises a new exception at each call**, in two cells more, and the arguments of the earlier ones stay. -/
theorem run_witness (cells : Nat → U) (apart : ∀ i j, cells i = cells j → i = j) (c f g ve : U) (gate mix value calls noted cell fail : Nm) (args : Array Value) (ka kb : Value) (bad shared : Bool)
    (ne : key mix ≠ key gate) (ne' : key value ≠ key gate) (ne'' : key value ≠ key mix) :
    ∃ (W : Type) (m : Machine W Nat Nat) (k : Shop W) (P : Stock → W → Prop) (s : Stock) (q : U) (qD : NFn) (w0 : W), P s w0 ∧ s.vars = Vars.of #[.bool shared, .bool bad] ∧ runCost shared bad ≤ s.left ∧
      (∀ w, ∃ n, (m.attending (Nat.repeat k.tick n w)).1 = true) ∧
      (∀ e w, (m.mem.take (m.mem.wait e w)).1 = e) ∧
      Any.Runner m k 0 P (fun _ _ => Right) (fun _ _ _ => True) c f q g ve qD gate mix value ∧ Any.Fills k P c f calls noted cell fail bad ∧ Any.Mixing k P c g calls noted cell fail bad ve args ka kb := by
  classical
  let old := (whole gate f g (fun _ => .none) fun _ => .mk #[] #[] false)
  let m : Machine (Whole × (U → Pairs) × (U → Option (Array Value))) Nat Nat := { old.beside ((U → Pairs) × (U → Option (Array Value))) with
    attending := fun w => (decide (1024 ≤ w.1.made), w), caught := fun _ _ w => ({ w.1 with made := w.1.made + 1 }, w.2)
    glob := fun _ n w => (if key n = key gate then .cls c else if key n = key mix then .func g else .cls ve, w), size := fun _ => 7 }
  let cd : ClassData := { name := "", bases := #[], mro := #[], ns := c, mcls := .unbound }
  let k : Shop (Whole × (U → Pairs) × (U → Option (Array Value))) := {
    tick := fun w => ({ w.1 with made := w.1.made + 1 }, w.2)
    cell := fun a w => (cells w.1.depth, { w.1 with depth := w.1.depth + 1, lists := w.1.lists.at (cells w.1.depth) a }, w.2)
    cellD := fun d w => (cells w.1.depth, { w.1 with depth := w.1.depth + 1 }, under w.2.1 (cells w.1.depth) (pairs d), w.2.2)
    cellE := fun a w => (cells w.1.depth, { w.1 with depth := w.1.depth + 1 }, w.2.1, under w.2.2 (cells w.1.depth) (some a))
    begin_ := fun _ _ w => (.empty, w)
    finish := fun _ _ _ => id, more := fun _ => id, held := fun _ => id
    next := fun _ _ _ w => (false, w)
    find := fun d v w => some (place d v, w)
    hook := fun w => (callAny, w)
    cls := fun _ w => (cd, w)
    new_ := fun _ w => (some (.bi "__new__" 0 f), w)
    init_ := fun _ w => (some (.func f), w)
    first := fun _ w => (true, w)
    isObject := fun _ => true, isType := fun _ => false
    enter := fun _ w => (.none, w), leave := fun _ => id, letGo := fun _ => id
    call := fun _ a w => match a.toList with
      | [.obj _ d _, .list a, _] => some (.ok .none, w.1, under w.2.1 d (fresh calls noted cell fail a bad), w.2.2)
      | [_, .dict dd, .obj _ d _] => (held2 (w.2.1 dd)).map fun (a, b) =>
        let h := w.1.lists.grow a (.int 12)
        let l := under w.2.1 d (counted (fresh calls noted cell fail a bad) calls noted 0 (h a))
        match outcome (h.grow a (.int 7)) b (if bad then none else some a) with
        | some v => (.ok v, { w.1 with lists := h.grow a (.int 7) }, l, w.2.2)
        | none => (.error (.obj (.cls ve) (cells w.1.depth) (.exc (cells (w.1.depth + 1)))), { w.1 with lists := h.grow a (.int 7), depth := w.1.depth + 2, made := w.1.made + 3 }, under l (cells w.1.depth) [],
            under w.2.2 (cells (w.1.depth + 1)) (some args))
      | _ => none }
  let P (s : Stock) (w : Whole × (U → Pairs) × (U → Option (Array Value))) : Prop := w.1.vars 0 = s.vars ∧ w.1.lists = s.lists ∧ (∀ u, s.isDict u → w.2.1 u = s.dicts u) ∧ (∀ u, s.live u → ∃ i, i < w.1.depth ∧ u = cells i) ∧
    (∀ u a, s.excs u = some a → w.2.2 u = some a) ∧ s.left + w.1.made < 1024
  have free (s w) (p : P s w) : ¬s.live (cells w.1.depth) := fun h => by
    obtain ⟨i, lt, e⟩ := p.2.2.2.1 _ h; have := apart _ _ e; omega
  have more (s : Stock) (w) (p : P s w) (u) (h : s.live u ∨ u = cells w.1.depth) : ∃ i, i < w.1.depth + 1 ∧ u = cells i := by
    rcases h with h | rfl
    · obtain ⟨i, lt, e⟩ := p.2.2.2.1 _ h; exact ⟨i, by omega, e⟩
    · exact ⟨_, Nat.lt_succ_self _, rfl⟩
  have put (s : Stock) (w) (p : P (s.less 1) w) (r : U) (l : Pairs) (u : U) (h : (s.dict r l).isDict u) : under w.2.1 r l u = (s.dict r l).dicts u := by
    show _ = under s.dicts r l u
    by_cases e : u = r
    · rw [e, under_same, under_same]
    · rw [under_other _ _ e, under_other _ _ e]; exact p.2.2.1 u (h.resolve_right e)
  have now (s : Stock) (w) (p : P s w) (r : U) (l : Pairs) (u : U) (h : s.isDict u) : under w.2.1 r l u = under s.dicts r l u := by
    by_cases e : u = r
    · rw [e, under_same, under_same]
    · rw [under_other _ _ e, under_other _ _ e]; exact p.2.2.1 u h
  have empty_ : Right .empty := ⟨cols_empty.1, by simp [Dict.empty], bare_empty⟩
  have tables : Any.Tables m Right fun _ => True :=
    have b := laws 0 id fun _ => .empty
    ⟨b.small, b.find, b.push, b.set, b.erase⟩
  refine ⟨_, m, k, P, ⟨Vars.of #[.bool shared, .bool bad], fun _ => #[], fun _ => [], fun _ => False, fun _ => False, fun _ => none, 1023, .none⟩, f,
    { fn := fun _ _ => pure .none, one := some (lenOne fun _ _ => pure .none) },
    (⟨⟨fun _ => .empty, id, .none, false⟩, 0, fun _ => Vars.of #[.bool shared, .bool bad], fun _ => #[], 0⟩, fun _ => [], fun _ => none), ⟨rfl, rfl, fun _ h => h.elim, fun _ h => h.elim False.elim (·.elim False.elim fun h => absurd rfl h), fun _ _ h => (nomatch h), Nat.lt_succ_self 1023⟩, rfl, by cases shared <;> cases bad <;> decide,
    fun w => ⟨1024, ?_⟩, fun _ _ => rfl, ?_, ?_, ?_⟩
  · have all (n : Nat) : (Nat.repeat k.tick n w).1.made = w.1.made + n := by
      induction n with
      | zero => rfl
      | succ n ih => show (Nat.repeat k.tick n w).1.made + 1 = _; rw [ih]; rfl
    show decide (1024 ≤ (Nat.repeat k.tick 1024 w).1.made) = true
    rw [all]; exact decide_eq_true (by omega)
  · have still (s) : Any.Still m 0 (P s) := ⟨fun w h => decide_eq_false (by have := h.2.2.2.2.2; omega), fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ h => h, fun _ _ h => h⟩
    exact {
      size := rfl
      news := ⟨fun s o w h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by have := h.2.2.2.2.2; show s.left - 1 + (w.1.made + 1) < 1024; omega⟩, fun s _ w p => free s w p, fun s a w p _ => ⟨p.1, by show w.1.lists.at _ _ = _; rw [p.2.1]; rfl, p.2.2.1, fun u h => more (s.less 1) w p u ((s.live_list ..).1 h), p.2.2.2.2⟩, fun s _ w p _ _ _ => free s w p,
        fun s d w p _ _ _ => ⟨p.1, p.2.1, put s w p _ _, fun u h => more (s.less 1) w p u ((s.live_dict ..).1 h), p.2.2.2.2⟩, fun _ _ _ _ => trivial⟩
      locals := fun s => {
        still := fun _ => still _
        read := fun σ i w _ h => congrFun h.1 i
        read_keeps := fun _ _ _ h => h
        put := fun σ i v w _ l _ h => by
          have l : light (w.1.vars 0 i) = true := by rw [h.1]; exact l
          simp only [m, old, Machine.beside, whole, l, ↓reduceIte]
          exact ⟨by simp only [↓reduceIte, h.1], h.2⟩
        int := fun σ i n w _ _ h => by
          simp only [m, old, Machine.beside, whole, both]
          split
          · exact ⟨by simp only [↓reduceIte, h.1], h.2⟩
          · exact h }
      tuple_ := fun _ _ _ _ => trivial
      list_ := fun _ _ _ _ => trivial
      inst := fun _ _ _ _ => trivial
      calls := fun _ => ⟨still _, fun _ _ _ _ => rfl, fun _ _ _ h => h, fun _ _ => rfl, fun _ h => h⟩
      shows := fun s => ⟨tables, fun _ _ _ _ => empty_, fun _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => h,
        fun _ _ _ _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ _ w h => ⟨w, rfl, h⟩⟩
      classes := fun s => ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, empty_⟩, fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ h => h,
        fun _ _ => rfl, rfl, rfl⟩
      gate_ := fun _ => ⟨fun _ _ => .inl (by simp [m]), fun _ h => h, fun _ h => h⟩
      mixed_ := fun _ => ⟨fun _ _ => .inl (by simp [m, ne]), fun _ h => h, fun _ h => h⟩
      value_ := fun _ => ⟨fun _ _ => .inl (by simp [m, ne', ne'']), fun _ h => h, fun _ h => h⟩
      handles := fun s _ o _ => ⟨⟨fun w h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by have := h.2.2.2.2.2; show s.left - 1 + (w.1.made + 1) < 1024; omega⟩⟩, fun _ h => h, fun _ _ _ h => h, fun _ h => h⟩
      drops := fun _ _ _ _ _ => ⟨fun _ _ _ h => h, fun _ h => h⟩
      forget := fun _ s a x args _ w _ _ na nx p => ⟨p.1, p.2.1, fun u h => (p.2.2.1 u (.inl h)).trans (under_other _ _ fun e => na (.inr (.inl (e ▸ h)))),
        fun u h => p.2.2.2.1 u ((Stock.live_thrown ..).2 (.inl h)), fun u b h => p.2.2.2.2.1 u b (by
          show under s.excs x (some args) u = _; have h : s.excs u = some b := h; rw [under_other _ _ fun e => nx (.inr (.inr (by rw [← e, h]; nofun)))]; exact h), p.2.2.2.2.2⟩ }
  · intro s d a _ _ _ w p
    exact ⟨_, rfl, p.1, p.2.1, now s w p _ _, p.2.2.2⟩
  · intro s xs dd d a b _ ldd _ _ _ _ two _ _ enough _ w p
    have two := (p.2.2.1 dd ldd).trans two
    have dead (n : Nat) : ¬s.live (cells (w.1.depth + n)) := fun h => by obtain ⟨i, lt, e⟩ := p.2.2.2.1 _ h; have := apart _ _ e; omega
    cases bad with
    | false =>
      refine ⟨({ w.1 with lists := (s.lists.grow a (.int 12)).grow a (.int 7) }, under w.2.1 d (counted (fresh calls noted cell fail a false) calls noted 0 (s.lists.grow a (.int 12) a)), w.2.2), ?_,
        p.1, rfl, now s w p _ _, p.2.2.2⟩
      simp [k, two, held2, p.2.1, outcome]
    | true =>
      refine ⟨_, ({ w.1 with lists := (s.lists.grow a (.int 12)).grow a (.int 7), depth := w.1.depth + 2, made := w.1.made + 3 }, under (under w.2.1 d (counted (fresh calls noted cell fail a true) calls noted 0 (s.lists.grow a (.int 12) a))) (cells w.1.depth) [],
        under w.2.2 (cells (w.1.depth + 1)) (some args)), ?_, cells w.1.depth, cells (w.1.depth + 1), rfl, dead 0, dead 1,
        ⟨({ w.1 with lists := (s.lists.grow a (.int 12)).grow a (.int 7) }, under w.2.1 d (counted (fresh calls noted cell fail a true) calls noted 0 (s.lists.grow a (.int 12) a)), w.2.2), p.1, rfl, now s w p _ _, p.2.2.2.1,
          p.2.2.2.2.1, by have := p.2.2.2.2.2; show s.left - 2 + w.1.made < 1024; omega⟩, p.1, rfl, fun u h => ?_, fun u h => ?_, fun u b h => ?_, ?_⟩
      · simp [k, two, held2, p.2.1, outcome]
      · show under _ _ _ u = under (under _ _ _) _ _ u
        by_cases e : u = cells w.1.depth
        · rw [e, under_same, under_same]
        · rw [under_other _ _ e, under_other _ _ e]; exact now s w p _ _ u (h.resolve_right e)
      · rcases (Stock.live_thrown ..).1 h with h | rfl | rfl
        · obtain ⟨i, lt, e⟩ := p.2.2.2.1 u h; exact ⟨i, Nat.lt_add_right 2 lt, e⟩
        · exact ⟨_, Nat.lt_succ_self _, rfl⟩
        · exact ⟨_, Nat.lt_add_of_pos_right (by decide), rfl⟩
      · by_cases e : u = cells (w.1.depth + 1)
        · subst e; exact (under_same ..).trans ((under_same ..).symm.trans h)
        · exact (under_other _ _ e).trans (p.2.2.2.2.1 u b ((under_other _ _ e).symm.trans h))
      · have := p.2.2.2.2.2; simp at enough; show s.left - 2 - 1 + (w.1.made + 3) < 1024; omega
end Model
end LeanPython.VM.Kernel
