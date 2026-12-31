/- What `mixed_call` asks holds somewhere: the same laws, said of any machine (`Any.Machine`), are those of `KernelMixed.lean` for the interpreter (`opened_iff`), and there is a machine, with
worlds where the program runs, that has them all together (`Model.witness`). Nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelMixed
import LeanPython.VM.KernelModel
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume

/-- What a primitive does to a world: the value that it gives, and the world after it. -/
abbrev Step (W α : Type) := W → α × W
abbrev Step.next {W α : Type} (s : Step W α) : W → W := fun w => (s w).2
abbrev act {α : Type} (x : BaseIO α) : Step World α := fun w => ((x w).val, after x w)
/-- `P` stays true. -/
abbrev Stays {W : Type} (P : W → Prop) (f : W → W) : Prop := ∀ w, P w → P (f w)

/-- What the theorems speak of. `W`: the worlds, `F`: the frames, `R`: the names of the cells that hold dicts. `none`: it gives no value. -/
structure Machine (W F R : Type) where
  mem : Memory W R
  attending : Step W Bool
  tracing : Step W Bool
  stackLow : Step W Bool
  listOpen : Step W Bool
  hailed : Step W Bool
  frameObj : F → Step W Bool
  setPos : Nat → W → W
  getPos : Step W Nat
  args : Value → Nat → Step W (Array Value)
  get : F → Nat → Step W Value
  set : F → Nat → Value → W → W
  setInt : F → Nat → Int → Step W Bool
  rdList : U → Step W (Array Value)
  push : U → Value → W → Option W
  glob : F → Nm → Step W Value
  built : F → Nm → Step W Value
  rdFn : U → Step W NFn
  is : Value → Value → Step W Bool
  refusal : Step W (Option Refusal)
  hook : Step W (U → Array Value → Kw → M Value)
  isProp : Value → Bool
  rdProp : U → Step W PropData
  noAttr : Value → Step W Bool
  caught : F → Value → W → W
  context : Value → Value → W → W
  handled : Step W Value
  eval : F → LeanPython.VM.E → W → Option (Value × W)
  toExc : Value → W → Option (Value × W)
  usual : U → Array Value → Step W Bool
  opened : U → Array Value → Step W F
  deep : Step W Nat
  limit : Step W Nat
  deepen : Nat → W → W
  depth : Nat → W → W
  enter : F → W → W
  leave : F → W → W
  drop : F → W → W
  back : F → W → W
  callPos : F → W → W
  goOn : W → W
  traceErr : Step W (Option Value)
  body : F → Block
  size : F → Nat

noncomputable def python : Machine World Frame U where
  mem := interpreter
  attending := act attending
  tracing := act tracing.get
  stackLow := act stackLow
  listOpen := act listOpen.get
  hailed := act hailed
  frameObj fr := act (hasFrameObj fr)
  setPos p := after (setPos p)
  getPos := act curPos.get
  args f n := act (argArr f n)
  get fr i := act (slotGetPrim fr.locals.ref i)
  set fr i v := after (slotSet fr.locals.ref i v)
  setInt fr i n := act (slotIntPrim fr.locals.ref i n)
  rdList r := act (rdList r)
  push r v w := (got (M.view (listPush r v) w)).map (·.2)
  glob fr n := act (dictStr fr.globals n.h n.s)
  built fr n := act (dictStr fr.builtins n.h n.s)
  rdFn r := act (rdFn r)
  is x y := act (x.is y)
  refusal := act refusal
  hook := act funcHook.get
  isProp c := exactly c propT
  rdProp r := act (r.ref PropData).get
  noAttr e := act (isExc e "AttributeError")
  caught fr e := after (caughtAt fr e)
  context e c := after (setContext e c)
  handled := act curExc.get
  eval fr e w := got (M.view (LeanPython.VM.eval fr e) w)
  toExc v w := got (M.view (LeanPython.VM.toExc v) w)
  usual r a := act (usualCall r a #[] LeanPython.VM.tracing.ref Mon.watching.ref)
  opened r a := act (openFrame r a curFrame.ref curPos.ref)
  deep := act LeanPython.VM.depth.get
  limit := act recLimit.get
  deepen d := after (setPosPrim LeanPython.VM.depth.ref d)
  depth d := after (LeanPython.VM.depth.set d)
  enter fr := after (enterFrame curFrame.ref fr)
  leave fr := after (leaveFrame curFrame.ref fr)
  drop fr := after (endFrame fr)
  back fr := after (curFrame.set fr.back)
  callPos fr := after (LeanPython.VM.setPos fr.callPos)
  goOn := after goOn
  traceErr := act traceErr.get
  body fr := fr.code.body
  size fr := fr.code.info.slotNames.size

/-- **The cells that a machine reads without a change**: no law of the interpreter, for which it is proved (`python_reads`); asked of another machine by the theorems that speak of any. A bundle of laws has no field for these reads. -/
class Machine.Reads {W F R : Type} (m : Machine W F R) : Prop where
  tracing : ∀ w, (m.tracing w).2 = w
  deep : ∀ w, (m.deep w).2 = w
  limit : ∀ w, (m.limit w).2 = w
  handled : ∀ w, (m.handled w).2 = w
  traceErr : ∀ w, (m.traceErr w).2 = w
  rdFn : ∀ r w, (m.rdFn r w).2 = w
  rdProp : ∀ r w, (m.rdProp r w).2 = w
  listOpen : ∀ w, (m.listOpen w).2 = w
  getPos : ∀ w, (m.getPos w).2 = w
  hook : ∀ w, (m.hook w).2 = w
  usual : ∀ r a w, (m.usual r a w).2 = w
  frameObj : ∀ fr w, (m.frameObj fr w).2 = w
  get : ∀ fr i w, (m.get fr i w).2 = w
  /-- One list is itself. No read of a cell, but the same kind of thing: known in every world. -/
  one : ∀ r w, (m.is (.list r) (.list r) w).1 = true
instance python_reads : python.Reads where
  tracing := Cell.get_state _
  deep := Cell.get_state _
  limit := Cell.get_state _
  handled := Cell.get_state _
  traceErr := Cell.get_state _
  rdFn _ := Cell.get_state _
  rdProp _ := Cell.get_state _
  listOpen := Cell.get_state _
  getPos := Cell.get_state _
  hook := Cell.get_state _
  usual _ _ _ := usualCall_state ..
  frameObj _ _ := hasFrameObj_state ..
  get _ _ _ := slotGet_state ..
  one _ _ := Value.is_handle rfl _

namespace Any
section
variable {W F R : Type} (m : Machine W F R)

structure Still (fr : F) (P : W → Prop) : Prop where
  quiet : ∀ w, P w → (m.attending w).1 = false
  untraced : ∀ w, P w → (m.tracing w).1 = false
  plain : ∀ w, P w → (m.frameObj fr w).1 = false
  quiet_keeps : Stays P m.attending.next
  pos_keeps : ∀ p, Stays P (m.setPos p)
variable {m} in
theorem Still.plain_keeps [m.Reads] {fr : F} {P : W → Prop} (_ : Still m fr P) : Stays P (m.frameObj fr).next := fun w h => as_was (Machine.Reads.frameObj (m := m) fr w) h
variable {m} in
theorem Still.untraced_keeps [m.Reads] {fr : F} {P : W → Prop} (_ : Still m fr P) : Stays P m.tracing.next := fun w h => as_was (Machine.Reads.tracing (m := m) w) h
structure Calls (fr : F) (P : W → Prop) : Prop extends Still m fr P where
  empty : ∀ f n w, P w → (m.args f n w).1 = #[]
  empty_keeps : ∀ f n, Stays P (m.args f n).next
  room : ∀ w, P w → (m.stackLow w).1 = false
  room_keeps : Stays P m.stackLow.next
/-- `Kernel.Carries`: an exception that is put where it waits, then taken. Nothing is told of the world between. -/
def Carries (P : W → Prop) (e : Value) : Prop := Stays P fun w => (m.mem.take (m.mem.wait e w)).2
structure Leaves (fr : F) (P : W → Prop) : Prop where
  pos : Stays P (m.callPos fr)
  leave : Stays P (m.leave fr)
  drop : Stays P (m.drop fr)
  back : Stays P (m.back fr)
  go : Stays P m.goOn
  wait : ∀ e, Carries m P e
variable {m} in
theorem Leaves.look [m.Reads] {fr : F} {P : W → Prop} (_ : Leaves m fr P) : Stays P (m.frameObj fr).next := fun w h => as_was (Machine.Reads.frameObj (m := m) fr w) h
variable {m} in
theorem Leaves.other [m.Reads] {fr : F} {P : W → Prop} (_ : Leaves m fr P) : Stays P m.traceErr.next := fun w h => as_was (Machine.Reads.traceErr (m := m) w) h
structure Locals (fr : F) (Fit : Value → Prop) (P : Vars → W → Prop) : Prop where
  still : ∀ σ, Still m fr (P σ)
  read : ∀ σ i w, i < m.size fr → P σ w → (m.get fr i w).1 = σ i
  put : ∀ σ i v w, i < m.size fr → light (σ i) = true → Fit v → P σ w → P (σ.set i v) (m.set fr i v w)
  int : ∀ σ i n w, i < m.size fr → Fit (.int n) → P σ w → P (if (m.setInt fr i n w).1 then σ.set i (.int n) else σ) (m.setInt fr i n w).2
variable {m} in
theorem Locals.read_keeps [m.Reads] {fr : F} {Fit : Value → Prop} {P : Vars → W → Prop} (_ : Locals m fr Fit P) (σ : Vars) (i : Nat) : Stays (P σ) (m.get fr i).next := fun w h => as_was (Machine.Reads.get (m := m) fr i w) h
variable {m} in
theorem Locals.place [m.Reads] {fr : F} {Fit : Value → Prop} {P : Vars → W → Prop} (_ : Locals m fr Fit P) (σ : Vars) : Stays (P σ) m.getPos.next := fun w h => as_was (Machine.Reads.getPos (m := m) w) h
structure Grows (fr : F) (r : U) (Fit : Value → Prop) (P : Array Value → W → Prop) : Prop where
  still : ∀ l, Still m fr (P l)
  closed : ∀ l w, P l w → (m.listOpen w).1 = false
  calm : ∀ l w, P l w → (m.hailed w).1 = false
  calm_keeps : ∀ l, Stays (P l) m.hailed.next
  let_go : ∀ l, Stays (P l) (m.mem.letGo .none)
  push : ∀ l v w, l.size < 0x20000 → Fit v → P l w → ∃ t, m.push r v w = some t ∧ P (l.push v) t
variable {m} in
theorem Grows.closed_keeps [m.Reads] {fr : F} {r : U} {Fit : Value → Prop} {P : Array Value → W → Prop} (_ : Grows m fr r Fit P) (l : Array Value) : Stays (P l) m.listOpen.next := fun w h => as_was (Machine.Reads.listOpen (m := m) w) h
structure Steady (fr : F) (P : W → Prop) : Prop extends Still m fr P where
  deep_keeps : Stays P m.deep.next
  limit_keeps : Stays P m.limit.next
  depth_keeps : ∀ d, Stays P (m.deepen d)
  enter_keeps : Stays P (m.enter fr)
structure Slots (fr : F) (Fit : Value → Prop) (P : Vars → W → Prop) : Prop extends Locals m fr Fit P where
  steady : ∀ σ, Steady m fr (P σ)
structure Lists (fr : F) (r : U) (Fit : Value → Prop) (P : Array Value → W → Prop) : Prop extends Grows m fr r Fit P where
  steady : ∀ l, Steady m fr (P l)
structure Named (fr : F) (n : Nm) (v : Value) (P : W → Prop) : Prop where
  there : ∀ w, P w → (m.glob fr n w).1 = v ∨ ((m.glob fr n w).1 = .unbound ∧ ∀ w, P w → (m.built fr n w).1 = v)
  keeps : Stays P (m.glob fr n).next
  keeps' : Stays P (m.built fr n).next
def Length (fr : F) (n : Nm) (K : W → Prop) : Prop :=
  ∃ tag r general, Named m fr n (.bi tag 0 r) K ∧ (∀ w, K w → (m.rdFn r w).1.one = some (lenOne general)) ∧ Stays K (m.rdFn r).next
structure Property (i : Instance W) (n : Nm) (g : U) (P : W → Prop) : Prop where
  look : ∃ k ac aa pr pd, (k &&& 1 == 1) = false ∧ (k &&& 8 == 0) = true ∧ m.isProp ac = true ∧ pd.get = .func g ∧ (∀ w, P w → (i.kind w).1 = k) ∧
    (∀ w, P w → (i.sought n w).1 = .obj ac aa (.prop pr)) ∧ (∀ w, P w → (m.rdProp pr w).1 = pd) ∧ Stays P (m.rdProp pr).next
  kind_keeps : Stays P (Step.next i.kind)
  found_keeps : Stays P (Step.next (i.sought n))
structure Hands (P : W → Prop) : Prop where
  clear : ∀ w, P w → (m.refusal w).1 = none
  clear_keeps : Stays P m.refusal.next
  room : ∀ w, P w → (m.stackLow w).1 = false
  room_keeps : Stays P m.stackLow.next
  hook : ∀ w, P w → (m.hook w).1 = callFunc
variable {m} in
theorem Hands.hook_keeps [m.Reads] {P : W → Prop} (_ : Hands m P) : Stays P m.hook.next := fun w h => as_was (Machine.Reads.hook (m := m) w) h
structure Reader (i : Instance W) (n : Nm) (g : U) (P : W → Prop) : Prop where
  prop : Property m i n g P
  hands : Hands m P
  own : ∀ w, P w → (i.own n w).1 = .unbound
  own_keeps : Stays P (Step.next (i.own n))
structure Through (e : Value) (B : W → Prop) : Prop where
  other : ∀ w, B w → (m.noAttr e w).1 = false
  other_keeps : Stays B (m.noAttr e).next
  wait : Carries m B e
structure Unwinds (fr : F) (e : Value) (P Q : W → Prop) : Prop where
  caught : ∀ w, P w → Q (m.caught fr e w)
structure Throws (fr : F) (ex : LeanPython.VM.E) (K : W → Prop) (E : Value → W → Prop) : Prop where
  made : ∃ Y : Value → W → Prop, (∀ w, K w → ∃ v t, m.eval fr ex w = some (v, t) ∧ Y v t) ∧ (∀ v p, Stays (Y v) (m.setPos p)) ∧ ∀ v w, Y v w → ∃ e t, m.toExc v w = some (e, t) ∧ E e t
  wait : ∀ e, Carries m (E e) e
  linked : ∀ e w, E e w → Stays (E e) (m.context e (m.handled w).1)
  handled : ∀ e, Stays (E e) m.handled.next
abbrev Deep (d : Nat) (w : W) : Prop := (m.deep w).1 = d
structure Enters (r : U) (args : Array Value) (d : Nat) (fr : F) (K K' R : W → Prop) (w : W) : Prop where
  opened : (m.usual r args w).1 = true ∧ (m.opened r args (m.usual r args w).2).1 = fr ∧ Deep m d (m.opened r args (m.usual r args w).2).2 ∧
    d < (m.limit (m.deep (m.opened r args (m.usual r args w).2).2).2).1 ∧ K (m.enter fr (m.deepen (d + 1) (m.limit (m.deep (m.opened r args (m.usual r args w).2).2).2).2))
  still : Still m fr K
  still' : Still m fr K'
  ended : ∀ t, K' t → (m.frameObj fr (m.deepen d t)).1 = false
  alone : ∀ t, K' t → (m.traceErr (m.goOn (m.back fr (m.callPos fr (m.depth d t))))).1 = none
  calm : Leaves m fr fun w => Deep m d w ∧ R w
  look : Stays R m.attending.next
  traced : Stays R m.tracing.next
  back : Stays R (m.deepen d)
  back' : Stays R (m.depth d)
  kept : Leaves m fr R
structure Quits (fr : F) (d : Nat) (e : Value) (E Q : W → Prop) : Prop where
  unwinds : ∃ K, Unwinds m fr e E K ∧ Still m fr K ∧ (∀ t, K t → (m.traceErr (m.goOn (m.back fr (m.callPos fr (m.depth d t))))).1 = none) ∧ ∀ t, K t → Q t
  traced : Stays Q m.tracing.next
  back : Stays Q (m.depth d)
  calm : Leaves m fr fun w => Deep m d w ∧ Q w
  kept : Leaves m fr Q
structure Inside (i : Instance W) (rd : R) (fr : F) (obj : Value) (a : U) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy Put : Value → Prop) (S : Dict → Array Value → W → Prop) : Prop where
  fields : ∀ k, Attrs m.mem i rd N T Fit Easy (S · k)
  grows : ∀ l, Grows m fr a Put fun k => Kept (S · k) l
  calls : ∀ l k, Calls m fr (Kept (S · k) l)
  place : ∀ l k, Stays (Kept (S · k) l) m.getPos.next
  var : ∀ l k w, Kept (S · k) l w → (m.get fr 0 w).1 = obj
  var_keeps : ∀ l k, Stays (Kept (S · k) l) (m.get fr 0).next
  holds : ∀ l k w, Kept (S · k) l w → (m.rdList a w).1 = k
  holds_keeps : ∀ l k, Stays (Kept (S · k) l) (m.rdList a).next
structure Gated (i : Instance W) (rd : R) (g : U) (d0 : Nat) (obj : Value) (a : U) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy Put : Value → Prop) (C : Pairs → Array Value → W → Prop)
    (body : Block) (len : Nm) (ex : LeanPython.VM.E) (X : Value → W → Prop) (b : Bool) (l l1 l2 : Pairs) (k k' : Array Value) (fr : F) (D : Dict → Array Value → W → Prop)
    (Q : W → Prop) (E EQ : Value → W → Prop) (w : W) : Prop extends Enters m g #[obj] d0 fr (Kept (D · k) l) (Kept (D · k') l2) Q w where
  code : m.body fr = body
  inside : Inside m i rd fr obj a N T Fit Easy Put D
  length : Length m fr len (Kept (D · k) l1)
  throws : b = true → Throws m fr ex (Kept (D · k') l2) E
  quits : b = true → ∀ e, Quits m fr d0 e (E e) (EQ e)
  held : ∀ t, Kept (D · k') l2 t → Q t
  again : ∀ t, Deep m d0 t → Q t → C l2 k' t
  again' : b = true → ∀ e t, Deep m d0 t → EQ e t → X e t
structure Summed (g xs : U) (d0 : Nat) (ns : Array Int) (C : W → Prop) (body : Block) (len : Nm) (fr : F) (Fit : Value → Prop) (K : Vars → W → Prop) (Q : W → Prop)
    (w : W) : Prop extends Enters m g #[.list xs] d0 fr (K (three (.list xs) .unbound .unbound)) (K (three (.list xs) (.int ns.size) (.int (weight ns ns.size)))) Q w where
  code : m.body fr = body
  size : m.size fr = 3
  locals : Locals m fr Fit K
  calls : ∀ σ, Calls m fr (K σ)
  length : ∀ σ, Length m fr len (K σ)
  holds : ∀ σ w, K σ w → (m.rdList xs w).1 = ns.map Value.int
  holds_keeps : ∀ σ, Stays (K σ) (m.rdList xs).next
  turns : ∀ k : Nat, k ≤ ns.size → Fit (.int k)
  sums : ∀ k, k ≤ ns.size → Fit (.int (weight ns k))
  held : ∀ t, K (three (.list xs) (.int ns.size) (.int (weight ns ns.size))) t → Q t
  again : ∀ t, Deep m d0 t → Q t → C t
structure Mixes (fr : F) (rdd : R) (items : Pairs) (Known : U → Prop) (T : Dict → Prop) (Fit Easy Put Var : Value → Prop) (len wn : Nm) (wf : U)
    (D : Vars → Pairs → Heap → Dict → W → Prop) : Prop where
  size : m.size fr = 5
  locals : ∀ l h, Locals m fr Var fun σ => Kept (D σ l h) items
  calls : ∀ σ l h, Calls m fr (Kept (D σ l h) items)
  dict : ∀ σ l h, Laws m.mem rdd T Fit Easy (D σ l h)
  grows : ∀ σ l (h : Heap) r, Known r → Grows m fr r Put fun k => Kept (D σ l (h.at r k)) items
  holds : ∀ σ l (h : Heap) r w, Known r → Kept (D σ l h) items w → (m.rdList r w).1 = h r
  holds_keeps : ∀ σ l h r, Stays (Kept (D σ l h) items) (m.rdList r).next
  length : ∀ σ l h, Length m fr len (Kept (D σ l h) items)
  target : ∀ σ l h, Named m fr wn (.func wf) (Kept (D σ l h) items)
  same : ∀ σ l h r w, Known r → Kept (D σ l h) items w → (m.is (.list r) (.list r) w).1 = true
  same_keeps : ∀ σ l h r s, Stays (Kept (D σ l h) items) (m.is (.list r) (.list s)).next
structure Opened (i : Instance W) (rd rdd : R) (f : U) (d0 : Nat) (V : Pairs → Heap → W → Prop) (fr : F) (dd g wf xs a e : U) (obj : Value) (n : Nm) (items l l1 l2 : Pairs) (h : Heap)
    (ns : Array Int) (Known : U → Prop) (N : Nm → Prop) (T TI : Dict → Prop) (Fit Easy FitI EasyI Put PutI Var : Value → Prop) (len wn : Nm) (body sum get : Block) (exc : LeanPython.VM.E)
    (X : Value → W → Prop) (fail : Bool) (D : Vars → Pairs → Heap → Dict → W → Prop) (Q : W → Prop) (E EQ : Value → W → Prop) (w : W) : Prop
    extends Enters m f #[.list xs, .dict dd, obj] d0 fr (Kept (D (five (.list xs) (.dict dd) obj .unbound .unbound) l h) items)
      (fun t => ∃ σ, Kept (D σ l2 ((h.grow a (.int (weight ns ns.size))).grow e (.int 7))) items t) Q w where
  code : m.body fr = body
  mixes : Mixes m fr rdd items Known T Fit Easy Put Var len wn wf D
  summed : ∀ w, Kept (D (five (.list xs) (.dict dd) obj .unbound .unbound) l h) items w → ∃ fr Fit K Q,
    Summed m wf xs (d0 + 1) ns (Kept (D (five (.list xs) (.dict dd) obj .unbound .unbound) l h) items) sum len fr Fit K Q w
  reader : Reader m i n g (Kept (D (five (.list xs) (.dict dd) obj (.int (weight ns ns.size)) .unbound) l (h.grow a (.int (weight ns ns.size)))) items)
  gated : ∀ w, Kept (D (five (.list xs) (.dict dd) obj (.int (weight ns ns.size)) .unbound) l (h.grow a (.int (weight ns ns.size)))) items w → ∃ fr S Q F FQ,
    Gated m i rd g (d0 + 1) obj e N TI FitI EasyI PutI (fun l k => Kept (D (five (.list xs) (.dict dd) obj (.int (weight ns ns.size)) .unbound) l
      ((h.grow a (.int (weight ns ns.size))).at e k)) items) get len exc E fail l l1 l2 ((h.grow a (.int (weight ns ns.size))) e) (((h.grow a (.int (weight ns ns.size))) e).push (.int 7)) fr S Q F FQ w
  passes : fail = true → ∀ e, Through m e (E e)
  quits : fail = true → ∀ e, Quits m fr d0 e (E e) (EQ e)
  held : ∀ t σ, Kept (D σ l2 ((h.grow a (.int (weight ns ns.size))).grow e (.int 7))) items t → Q t
  again : ∀ t, Deep m d0 t → Q t → V l2 ((h.grow a (.int (weight ns ns.size))).grow e (.int 7)) t
  again' : fail = true → ∀ e t, Deep m d0 t → EQ e t → X e t
end
structure Around {W F R : Type} (m : Machine W F R) (rdd : R) (items : Pairs) (Known : U → Prop) (T : Dict → Prop) (Fit Easy Put : Value → Prop) (V : Pairs → Heap → Dict → W → Prop) : Prop where
  dict : ∀ l h, Laws m.mem rdd T Fit Easy (V l h)
  push : ∀ l h r v, Known r → (h r).size < 0x20000 → Put v → ∀ w, Kept (V l h) items w → ∃ t, m.push r v w = some t ∧ Kept (V l (h.grow r v)) items t
  holds : ∀ l h r w, Known r → Kept (V l h) items w → (m.rdList r w).1 = h r
  holds_keeps : ∀ l h r, Stays (Kept (V l h) items) (m.rdList r).next
  same : ∀ l h r w, Known r → Kept (V l h) items w → (m.is (.list r) (.list r) w).1 = true
  same_keeps : ∀ l h r s, Stays (Kept (V l h) items) (m.is (.list r) (.list s)).next
structure Asks {W F R : Type} (m : Machine W F R) (i : Instance W) (rdd rd : R) (g e : U) (d0 : Nat) (obj : Value) (n : Nm) (items l l1 l2 : Pairs) (h : Heap) (Known : U → Prop)
    (N : Nm → Prop) (T TI : Dict → Prop) (Fit Easy FitI EasyI Put PutI : Value → Prop) (len : Nm) (get : Block) (exc : LeanPython.VM.E) (X : Value → W → Prop) (fail : Bool)
    (V : Pairs → Heap → Dict → W → Prop) : Prop extends Around m rdd items Known T Fit Easy Put V where
  prop : Property m i n g (Kept (V l h) items)
  hands : Hands m (Kept (V l h) items)
  gated : ∀ w, Kept (V l h) items w → ∃ fr S Q F FQ, Gated m i rd g d0 obj e N TI FitI EasyI PutI (fun l k => Kept (V l (h.at e k)) items) get len exc X fail l l1 l2 (h e) ((h e).push (.int 7)) fr S Q F FQ w
  passes : fail = true → ∀ e, Through m e (X e)
end Any

-- ------------------------------------------------------------
-- For the interpreter they are the hypotheses of `mixed_call`
-- ------------------------------------------------------------

section
variable {fr : Frame} {P K K' Q : World → Prop} {Fit Easy Put : Value → Prop} {n : Nm} {v x : Value} {r g d c : U} {p : Value} {T : Dict → Prop} {N : Nm → Prop}
  {E EQ X : Value → World → Prop}

/-- Two structures with the same fields, but for the reads of cells, which `Any` has as theorems. -/
local macro "fields" : tactic => `(tactic| (constructor <;> (intro h; cases h; constructor <;> first | assumption | exact get_keeps _ _ | exact fun w h => as_was (hasFrameObj_state _ w) h)))

theorem still_iff : Still fr P ↔ Any.Still python fr P := by fields
theorem calls_iff : Calls fr P ↔ Any.Calls python fr P :=
  ⟨fun h => ⟨still_iff.1 h.toStill, h.empty, h.empty_keeps, h.room, h.room_keeps⟩, fun h => ⟨still_iff.2 h.toStill, h.empty, h.empty_keeps, h.room, h.room_keeps⟩⟩
theorem leaves_iff : Leaves fr P ↔ Any.Leaves python fr P := by fields
theorem locals_iff {P : Vars → World → Prop} : Locals fr Fit P ↔ Any.Locals python fr Fit P :=
  ⟨fun h => ⟨fun σ => still_iff.1 (h.still σ), h.read, h.put, h.int⟩, fun h => ⟨fun σ => still_iff.2 (h.still σ), h.place, h.read, h.read_keeps, h.put, h.int⟩⟩
theorem push_iff (r : U) (v : Value) (w t : World) : python.push r v w = some t ↔ M.view (listPush r v) w = .ok () t := by
  rw [← got_iff]; simp only [python]
  generalize got (M.view (listPush r v) w) = x
  simp only [Option.map_eq_some_iff, Prod.exists, exists_eq_right]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
theorem grows_iff {P : Array Value → World → Prop} : Grows fr r Fit P ↔ Any.Grows python fr r Fit P :=
  ⟨fun h => ⟨fun l => still_iff.1 (h.still l), h.closed, h.calm, h.calm_keeps, h.let_go, fun l v w s f k => (h.push l v w s f k).imp fun _ q => ⟨(push_iff ..).2 q.1, q.2⟩⟩,
    fun h => ⟨fun l => still_iff.2 (h.still l), h.closed, h.closed_keeps, h.calm, h.calm_keeps, h.let_go, fun l v w s f k => (h.push l v w s f k).imp fun _ q => ⟨(push_iff ..).1 q.1, q.2⟩⟩⟩
theorem steady_iff : Steady fr P ↔ Any.Steady python fr P :=
  ⟨fun h => ⟨still_iff.1 h.toStill, h.deep_keeps, h.limit_keeps, h.depth_keeps, h.enter_keeps⟩, fun h => ⟨still_iff.2 h.toStill, h.deep_keeps, h.limit_keeps, h.depth_keeps, h.enter_keeps⟩⟩
theorem slots_iff {P : Vars → World → Prop} : Slots fr Fit P ↔ Any.Slots python fr Fit P :=
  ⟨fun h => ⟨locals_iff.1 h.toLocals, fun σ => steady_iff.1 (h.steady σ)⟩, fun h => ⟨locals_iff.2 h.toLocals, fun σ => steady_iff.2 (h.steady σ)⟩⟩
theorem lists_iff {P : Array Value → World → Prop} : Lists fr r Fit P ↔ Any.Lists python fr r Fit P :=
  ⟨fun h => ⟨grows_iff.1 h.toGrows, fun l => steady_iff.1 (h.steady l)⟩, fun h => ⟨grows_iff.2 h.toGrows, fun l => steady_iff.2 (h.steady l)⟩⟩
theorem named_iff : Named fr n v P ↔ Any.Named python fr n v P := by fields
theorem length_iff : Length fr n P ↔ Any.Length python fr n P :=
  ⟨fun ⟨⟨t, r, g, a, b⟩⟩ => ⟨t, r, g, named_iff.1 a, b⟩, fun ⟨t, r, g, a, b⟩ => ⟨⟨t, r, g, named_iff.2 a, b⟩⟩⟩
theorem property_iff : Property c n g P ↔ Any.Property python (instanceOf c d p) n g P := by fields
theorem hands_iff : Hands P ↔ Any.Hands python P := by fields
theorem reader_iff : Reader c d p n g P ↔ Any.Reader python (instanceOf c d p) n g P :=
  ⟨fun h => ⟨property_iff.1 h.prop, hands_iff.1 h.hands, h.own, h.own_keeps⟩, fun h => ⟨property_iff.2 h.prop, hands_iff.2 h.hands, h.own, h.own_keeps⟩⟩
theorem through_iff : Through x P ↔ Any.Through python x P := by fields
theorem unwinds_iff : Unwinds fr x P Q ↔ Any.Unwinds python fr x P Q := by fields
theorem throws_iff {ex : LeanPython.VM.E} : Throws fr ex P E ↔ Any.Throws python fr ex P E := by
  have a (w t : World) (v : Value) : python.eval fr ex w = some (v, t) ↔ M.view (LeanPython.VM.eval fr ex) w = .ok v t := by rw [← got_iff]; simp only [python]
  have b (v e : Value) (w t : World) : python.toExc v w = some (e, t) ↔ M.view (LeanPython.VM.toExc v) w = .ok e t := by rw [← got_iff]; simp only [python]
  exact ⟨fun h => ⟨h.made.imp fun Y q => ⟨fun w k => (q.1 w k).imp fun _ => .imp fun _ z => ⟨(a ..).2 z.1, z.2⟩, q.2.1, fun v w k => (q.2.2 v w k).imp fun _ => .imp fun _ z => ⟨(b ..).2 z.1, z.2⟩⟩,
      h.wait, h.linked, h.handled⟩,
    fun h => ⟨h.made.imp fun Y q => ⟨fun w k => (q.1 w k).imp fun _ => .imp fun _ z => ⟨(a ..).1 z.1, z.2⟩, q.2.1, fun v w k => (q.2.2 v w k).imp fun _ => .imp fun _ z => ⟨(b ..).1 z.1, z.2⟩⟩,
      h.wait, h.linked, h.handled⟩⟩
theorem quits_iff {d0 : Nat} : Quits fr d0 x P Q ↔ Any.Quits python fr d0 x P Q :=
  ⟨fun h => ⟨h.unwinds.imp fun _ => And.imp unwinds_iff.1 (And.imp_left still_iff.1), h.traced, h.back, leaves_iff.1 h.calm, leaves_iff.1 h.kept⟩,
    fun h => ⟨h.unwinds.imp fun _ => And.imp unwinds_iff.2 (And.imp_left still_iff.2), h.traced, h.back, leaves_iff.2 h.calm, leaves_iff.2 h.kept⟩⟩
theorem says_iff {α : Type} (x : BaseIO α) (w t : World) (a : α) : says x w = .ok a t ↔ (x w).val = a ∧ after x w = t := by
  rw [says, M.view_lift]; exact ⟨fun h => by injection h with a b; exact ⟨a, b⟩, fun ⟨a, b⟩ => by rw [a, ← b]⟩
theorem enters_iff {args : Array Value} {d0 : Nat} {w : World} : Enters r args d0 fr K K' Q w ↔ Any.Enters python r args d0 fr K K' Q w := by
  constructor
  · intro h
    refine ⟨?_, still_iff.1 h.still, still_iff.1 h.still', h.ended, h.alone, leaves_iff.1 h.calm, h.look, h.traced, h.back, h.back', leaves_iff.1 h.kept⟩
    obtain ⟨w1, w2, usual, opened, rest⟩ := h.opened
    obtain ⟨u, rfl⟩ := (says_iff ..).1 usual
    obtain ⟨o, rfl⟩ := (says_iff ..).1 opened
    exact ⟨u, o, rest⟩
  · intro h
    obtain ⟨u, o, rest⟩ := h.opened
    exact ⟨⟨_, _, (says_iff ..).2 ⟨u, rfl⟩, (says_iff ..).2 ⟨o, rfl⟩, rest⟩, still_iff.2 h.still, still_iff.2 h.still', h.ended, h.alone, leaves_iff.2 h.calm, h.look, h.traced, h.back, h.back',
      leaves_iff.2 h.kept⟩
theorem inside_iff {S : Dict → Array Value → World → Prop} : Inside fr c d r p N T Fit Easy Put S ↔ Any.Inside python (instanceOf c d p) d fr (.obj (.cls c) d p) r N T Fit Easy Put S :=
  ⟨fun h => ⟨fun k => (fields_iff ..).1 (h.fields k), fun l => grows_iff.1 (h.grows l), fun l k => calls_iff.1 (h.calls l k), h.place, h.var, h.var_keeps, h.holds, h.holds_keeps⟩,
    fun h => ⟨fun k => (fields_iff ..).2 (h.fields k), fun l => grows_iff.2 (h.grows l), fun l k => calls_iff.2 (h.calls l k), h.place, h.var, h.var_keeps, h.holds, h.holds_keeps⟩⟩
theorem gated_iff {d0 : Nat} {C : Pairs → Array Value → World → Prop} {body : Block} {len : Nm} {ex : LeanPython.VM.E} {b : Bool} {l l1 l2 : Pairs} {k k' : Array Value}
    {S : Dict → Array Value → World → Prop} {w : World} : Gated g d0 c d r p N T Fit Easy Put C body len ex X b l l1 l2 k k' fr S Q E EQ w ↔
      Any.Gated python (instanceOf c d p) d g d0 (.obj (.cls c) d p) r N T Fit Easy Put C body len ex X b l l1 l2 k k' fr S Q E EQ w :=
  ⟨fun h => ⟨enters_iff.1 h.toEnters, h.code, inside_iff.1 h.inside, length_iff.1 h.length, fun e => throws_iff.1 (h.throws e), fun q e => quits_iff.1 (h.quits q e), h.held, h.again, h.again'⟩,
    fun h => ⟨enters_iff.2 h.toEnters, h.code, inside_iff.2 h.inside, length_iff.2 h.length, fun e => throws_iff.2 (h.throws e), fun q e => quits_iff.2 (h.quits q e), h.held, h.again, h.again'⟩⟩
theorem summed_iff {xs : U} {d0 : Nat} {ns : Array Int} {C : World → Prop} {body : Block} {len : Nm} {K : Vars → World → Prop} {w : World} :
    Summed g xs d0 ns C body len fr Fit K Q w ↔ Any.Summed python g xs d0 ns C body len fr Fit K Q w :=
  ⟨fun h => ⟨enters_iff.1 h.toEnters, h.code, h.size, locals_iff.1 h.locals, fun σ => calls_iff.1 (h.calls σ), fun σ => length_iff.1 (h.length σ), h.holds, h.holds_keeps, h.turns, h.sums, h.held, h.again⟩,
    fun h => ⟨enters_iff.2 h.toEnters, h.code, h.size, locals_iff.2 h.locals, fun σ => calls_iff.2 (h.calls σ), fun σ => length_iff.2 (h.length σ), h.holds, h.holds_keeps, h.turns, h.sums, h.held, h.again⟩⟩
theorem mixes_iff {dd wf : U} {items : Pairs} {Known : U → Prop} {Var : Value → Prop} {len wn : Nm} {D : Vars → Pairs → Heap → Dict → World → Prop} :
    Mixes fr c d dd p items Known T Fit Easy Put Var len wn wf D ↔ Any.Mixes python fr dd items Known T Fit Easy Put Var len wn wf D :=
  ⟨fun h => ⟨h.size, fun l k => locals_iff.1 (h.locals l k), fun σ l k => calls_iff.1 (h.calls σ l k), fun σ l k => (dicts_iff ..).1 (h.dict σ l k), fun σ l k r q => grows_iff.1 (h.grows σ l k r q),
      h.holds, h.holds_keeps, fun σ l k => length_iff.1 (h.length σ l k), fun σ l k => named_iff.1 (h.target σ l k), h.same, h.same_keeps⟩,
    fun h => ⟨h.size, fun l k => locals_iff.2 (h.locals l k), fun σ l k => calls_iff.2 (h.calls σ l k), fun σ l k => (dicts_iff ..).2 (h.dict σ l k), fun σ l k r q => grows_iff.2 (h.grows σ l k r q),
      h.holds, h.holds_keeps, fun σ l k => length_iff.2 (h.length σ l k), fun σ l k => named_iff.2 (h.target σ l k), h.same, h.same_keeps⟩⟩

/-- **What `mixed_call` asks is this**, of this machine. -/
theorem opened_iff {f dd wf xs a e : U} {d0 : Nat} {V : Pairs → Heap → World → Prop} {items l l1 l2 : Pairs} {h : Heap} {ns : Array Int} {Known : U → Prop} {TI : Dict → Prop}
    {FitI EasyI PutI Var : Value → Prop} {len wn : Nm} {body sum get : Block} {exc : LeanPython.VM.E} {fail : Bool} {D : Vars → Pairs → Heap → Dict → World → Prop} {w : World} :
    Opened f d0 V fr c d dd g wf xs a e p n items l l1 l2 h ns Known N T TI Fit Easy FitI EasyI Put PutI Var len wn body sum get exc X fail D Q E EQ w ↔
      Any.Opened python (instanceOf c d p) d dd f d0 V fr dd g wf xs a e (.obj (.cls c) d p) n items l l1 l2 h ns Known N T TI Fit Easy FitI EasyI Put PutI Var len wn body sum get exc X fail D Q E EQ w :=
  ⟨fun h => ⟨enters_iff.1 h.toEnters, h.code, mixes_iff.1 h.mixes, fun w k => (h.summed w k).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ => summed_iff.1, reader_iff.1 h.reader,
      fun w k => (h.gated w k).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => gated_iff.1,
      fun q e => through_iff.1 (h.passes q e), fun q e => quits_iff.1 (h.quits q e), h.held, h.again, h.again'⟩,
    fun h => ⟨enters_iff.2 h.toEnters, h.code, mixes_iff.2 h.mixes, fun w k => (h.summed w k).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ => summed_iff.2, reader_iff.2 h.reader,
      fun w k => (h.gated w k).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => gated_iff.2,
      fun q e => through_iff.2 (h.passes q e), fun q e => quits_iff.2 (h.quits q e), h.held, h.again, h.again'⟩⟩
theorem around_iff {dd : U} {items : Pairs} {Known : U → Prop} {T : Dict → Prop} {Easy Put : Value → Prop} {V : Pairs → Heap → Dict → World → Prop} :
    Around dd items Known T Fit Easy Put V ↔ Any.Around python dd items Known T Fit Easy Put V :=
  ⟨fun h => ⟨fun l k => (dicts_iff ..).1 (h.dict l k), fun l k r v a b c w q => (h.push l k r v a b c w q).imp fun _ z => ⟨(push_iff ..).2 z.1, z.2⟩, h.holds, h.holds_keeps, h.same, h.same_keeps⟩,
    fun h => ⟨fun l k => (dicts_iff ..).2 (h.dict l k), fun l k r v a b c w q => (h.push l k r v a b c w q).imp fun _ z => ⟨(push_iff ..).1 z.1, z.2⟩, h.holds, h.holds_keeps, h.same, h.same_keeps⟩⟩
theorem asks_iff {dd e : U} {d0 : Nat} {items l l1 l2 : Pairs} {h : Heap} {Known : U → Prop} {TI : Dict → Prop} {FitI EasyI PutI : Value → Prop} {len : Nm} {get : Block}
    {exc : LeanPython.VM.E} {b : Bool} {V : Pairs → Heap → Dict → World → Prop} :
    Asks dd c d g e d0 p n items l l1 l2 h Known N T TI Fit Easy FitI EasyI Put PutI len get exc X b V ↔
      Any.Asks python (instanceOf c d p) dd d g e d0 (.obj (.cls c) d p) n items l l1 l2 h Known N T TI Fit Easy FitI EasyI Put PutI len get exc X b V :=
  ⟨fun h => ⟨around_iff.1 h.toAround, property_iff.1 h.prop, hands_iff.1 h.hands, fun w k => (h.gated w k).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => gated_iff.1,
      fun q e => through_iff.1 (h.passes q e)⟩,
    fun h => ⟨around_iff.2 h.toAround, property_iff.2 h.prop, hands_iff.2 h.hands, fun w k => (h.gated w k).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => gated_iff.2,
      fun q e => through_iff.2 (h.passes q e)⟩⟩
end

-- ------------------------------------------------------------
-- A machine where they hold
-- ------------------------------------------------------------

namespace Model

/-- The worlds: the dicts (0: the dict of the program, 1: the attributes of the instance), the depth, the variables of the three frames, what the lists hold, and how many
exceptions were made. -/
structure Whole where
  mem : State
  depth : Nat
  vars : Nat → Vars
  lists : Heap
  made : Nat := 0

/-- An operation on the dicts, in a world. -/
def lift {α : Type} (s : State → α × State) : Whole → α × Whole := fun w => ((s w.mem).1, { w with mem := (s w.mem).2 })
def lift' (s : State → State) : Whole → Whole := fun w => { w with mem := s w.mem }
noncomputable def dicts : Memory Whole Nat where
  find := machine.find
  push := machine.push
  set := machine.set
  erase := machine.erase
  read r := lift (machine.read r)
  modify r f := lift' (machine.modify r f)
  loop r h k w := (machine.loop r h k w.mem).map fun x => (x.1, { w with mem := x.2 })
  room r w := (machine.room r w.mem).map fun s => { w with mem := s }
  has r i v := lift (machine.has r i v)
  order := lift machine.order
  letGo v := lift' (machine.letGo v)
  wait e := lift' (machine.wait e)
  take := lift machine.take

/-- The worlds where the cell `r` holds the dict `e`; `Q` says what the other cells hold, and all that is no dict. -/
def Kind (r : Nat) (Q : (Nat → Dict) → Whole → Prop) (e : Dict) (w : Whole) : Prop := ∃ others, Q others w ∧ Holds r w.mem.names others e w.mem

/-- `Q` says nothing of the dicts of the world but through `others`. -/
abbrev Aside (Q : (Nat → Dict) → Whole → Prop) : Prop := ∀ o w s, Q o w → Q o { w with mem := s }

theorem laws_whole (r : Nat) (Q : (Nat → Dict) → Whole → Prop) (aside : Aside Q) : Laws dicts r Right (fun _ => True) Easy (Kind r Q) := by
  have base (w : Whole) (others : Nat → Dict) := laws r w.mem.names others
  have b0 := laws r id fun _ => Dict.empty
  have keep {e e' : Dict} {w : Whole} {o : Nat → Dict} {s : State} (q : Q o w) (h : Holds r w.mem.names o e' s) : Kind r Q e' { w with mem := s } :=
    ⟨o, aside o w s q, by obtain ⟨a, b, c, d⟩ := h; exact ⟨a, b, rfl, d⟩⟩
  exact { small := b0.small, find := b0.find, push := b0.push, set := b0.set, erase := b0.erase, easy := b0.easy
          right := fun e w ⟨o, _, h⟩ => h.2.1, reads := fun e w ⟨o, _, h⟩ => h.1
          reads_keeps := fun e w ⟨o, q, h⟩ => keep (e := e) q ((base w o).reads_keeps e _ h)
          write := fun e f w ⟨o, q, h⟩ t => keep (e := e) q ((base w o).write e f _ h t)
          odd := fun e k p pk u w ⟨o, q, h⟩ => by
            obtain ⟨t, a, b⟩ := (base w o).odd e k p pk u _ h
            exact ⟨{ w with mem := t }, by simp only [dicts, a]; rfl, keep (e := e) q b⟩
          room := fun e s w ⟨o, q, h⟩ => by
            obtain ⟨t, a, b⟩ := (base w o).room e s _ h
            exact ⟨{ w with mem := t }, by simp only [dicts, a]; rfl, keep (e := e) q b⟩
          has := fun e i v w ⟨o, _, h⟩ => (base w o).has e i v _ h
          has_keeps := fun e i v w ⟨o, q, h⟩ => keep (e := e) q ((base w o).has_keeps e i v _ h)
          order_keeps := fun e w ⟨o, q, h⟩ => keep (e := e) q ((base w o).order_keeps e _ h)
          let_go := fun e v z w ⟨o, q, h⟩ => keep (e := e) q ((base w o).let_go e v z _ h) }

open Classical in
/-- The instance, whose attributes are in the cell 1. Its class has something by the name `n` only: `prop`. -/
noncomputable def gate (n : Nm) (prop : Value) : Instance Whole where
  kind := lift (instance_ 1).kind
  sought j := if key j = key n then (fun w => (prop, w)) else lift ((instance_ 1).sought j)
  own j := lift ((instance_ 1).own j)
  find j := lift ((instance_ 1).find j)
  next e j := lift ((instance_ 1).next e j)
  put j v := lift ((instance_ 1).put j v)
  asks := lift (instance_ 1).asks
  more := lift' (instance_ 1).more
  held v := lift' ((instance_ 1).held v)

theorem attrs_whole (n : Nm) (prop : Value) (Q : (Nat → Dict) → Whole → Prop) (aside : Aside Q) :
    Attrs dicts (gate n prop) 1 (fun j => key j ≠ key n) Right (fun _ => True) Easy (Kind 1 Q) := by
  have base (w : Whole) (others : Nat → Dict) := attrs 1 w.mem.names others
  have b0 := attrs 1 id fun _ => Dict.empty
  have keep {e' : Dict} {w : Whole} {o : Nat → Dict} {s : State} (q : Q o w) (h : Holds 1 w.mem.names o e' s) : Kind 1 Q e' { w with mem := s } :=
    ⟨o, aside o w s q, by obtain ⟨a, b, c, d⟩ := h; exact ⟨a, b, rfl, d⟩⟩
  exact { dict := laws_whole 1 Q aside, here := b0.here
          kind := ⟨2, by decide, by decide, by decide, fun _ _ _ => rfl⟩
          kind_keeps := fun e w h => h
          bare := fun e j w nj h => by simp only [gate, ite_eq_right nj]; rfl
          bare_keeps := fun e j w h => by simp only [gate]; split <;> exact h
          own := fun e j v w _ ⟨o, _, h⟩ k l => (base w o).own e j v _ trivial h k l
          own_keeps := fun e j w ⟨o, q, h⟩ => keep q ((base w o).own_keeps e j _ h)
          find := fun e j v w _ ⟨o, _, h⟩ k l => (base w o).find e j v _ trivial h k l
          find_keeps := fun e j w ⟨o, q, h⟩ => keep q ((base w o).find_keeps e j _ h)
          next := fun e j w _ ⟨o, _, h⟩ k l => (base w o).next e j _ trivial h k l
          next_keeps := fun e j w ⟨o, q, h⟩ => keep q ((base w o).next_keeps e j _ h)
          put := fun e j i v w _ ⟨o, q, h⟩ k a b c d => ((base w o).put e j i v _ trivial h k a b c d).imp (fun z => ⟨z.1, keep q z.2⟩) (Or.imp (fun z => ⟨z.1, keep q z.2⟩) fun z => ⟨z.1, z.2.1, keep q z.2.2⟩)
          asks := fun _ _ _ => rfl, asks_keeps := fun _ _ h => h
          more_keeps := fun e w ⟨o, q, h⟩ => keep q ((base w o).more_keeps e _ h)
          held_keeps := fun e v w ⟨o, q, h⟩ => keep q ((base w o).held_keeps e v _ h) }

def number : Value → Bool | .int _ => true | _ => false
open Classical in
/-- The frames are 0, 1 and 2, those of `mixed`, `weighted` and the getter. A frame that is opened is chosen by the arguments. To write over a variable whose value is no light one empties every
list, as a finalizer may. A list of 131,072 items is refused one more. **Each evaluation of what `raise` has makes a new exception**: the first that was not made yet of `x 0`, `x 1`, … -/
noncomputable def whole (wn : Nm) (wf g : U) (x : Nat → Value) (body : Nat → Block) : Machine Whole Nat Nat where
  mem := dicts
  attending w := (false, w)
  tracing w := (false, w)
  stackLow w := (false, w)
  listOpen w := (false, w)
  hailed w := (false, w)
  frameObj _ w := (false, w)
  setPos _ w := w
  getPos w := (0, w)
  args _ _ w := (#[], w)
  get f i w := (w.vars f i, w)
  set f i v w := if light (w.vars f i) then { w with vars := fun j => if j = f then (w.vars f).set i v else w.vars j } else { w with lists := fun _ => #[] }
  setInt f i n w := if number (w.vars f i) then (true, { w with vars := fun j => if j = f then (w.vars f).set i (.int n) else w.vars j }) else (false, w)
  rdList r w := (w.lists r, w)
  push r v w := if (w.lists r).size < 0x20000 then some { w with lists := w.lists.grow r v } else none
  glob _ _ w := (.unbound, w)
  built _ n w := (if key n = key wn then .func wf else .bi "len" 0 wf, w)
  rdFn _ w := ({ fn := fun _ _ => pure .none, one := some (lenOne fun _ _ => pure .none) }, w)
  is x y w := (decide (x = y), w)
  refusal w := (none, w)
  hook w := (callFunc, w)
  isProp _ := true
  rdProp _ w := ({ get := .func g }, w)
  noAttr _ w := (false, w)
  caught _ _ w := w
  context _ _ w := w
  handled w := (.none, w)
  eval _ _ w := some (x w.made, { w with made := w.made + 1 })
  toExc v w := some (v, w)
  usual _ _ w := (true, w)
  opened _ a w :=
    let f := if a.size = 3 then 0 else match a[0]? with | some (.list _) => 1 | _ => 2
    (f, { w with vars := fun j => if j = f then Vars.of a else w.vars j })
  deep w := (w.depth, w)
  limit w := (w.depth + 1, w)
  deepen d w := { w with depth := d }
  depth d w := { w with depth := d }
  enter _ w := w
  leave _ w := w
  drop _ w := w
  back _ w := w
  callPos _ w := w
  goOn w := w
  traceErr w := (none, w)
  body := body
  size f := if f = 0 then 5 else if f = 1 then 3 else 1

section
variable {wn : Nm} {wf g : U} {x : Nat → Value} {body : Nat → Block}

/-- An exception waited and was taken. -/
noncomputable abbrev carried (e : Value) (w : Whole) : Whole := (dicts.take (dicts.wait e w)).2
instance whole_reads : (whole wn wf g x body).Reads where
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
  one _ _ := by simp [whole]
  rdFn _ _ := rfl
  rdProp _ _ := rfl
/-- What the operations that do nothing keep. -/
theorem still_whole (f : Nat) (P : Whole → Prop) : Any.Still (whole wn wf g x body) f P := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ _ h => h⟩
theorem calls_whole (f : Nat) (P : Whole → Prop) : Any.Calls (whole wn wf g x body) f P := ⟨still_whole f P, fun _ _ _ _ => rfl, fun _ _ _ h => h, fun _ _ => rfl, fun _ h => h⟩
theorem length_whole (f : Nat) (len : Nm) (P : Whole → Prop) (ne : key len ≠ key wn) : Any.Length (whole wn wf g x body) f len P :=
  ⟨"len", wf, fun _ _ => pure .none, ⟨fun _ _ => .inr ⟨rfl, fun _ _ => ite_eq_right ne⟩, fun _ h => h, fun _ h => h⟩, fun _ _ => rfl, fun _ h => h⟩
theorem hands_whole (P : Whole → Prop) : Any.Hands (whole wn wf g x body) P := ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ h => h, fun _ _ => rfl⟩
theorem leaves_whole (f : Nat) (P : Whole → Prop) (wait : ∀ e, Stays P (carried e)) : Any.Leaves (whole wn wf g x body) f P :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, wait⟩
/-- The variables of a frame, where the rest of what is known does not speak of them. -/
theorem locals_whole {f : Nat} {P : Vars → Whole → Prop} (G : Whole → Prop) (is : ∀ σ w, P σ w ↔ w.vars f = σ ∧ G w)
    (free : ∀ w σ, G w → G { w with vars := fun j => if j = f then σ else w.vars j }) : Any.Locals (whole wn wf g x body) f (fun _ => True) P where
  still σ := still_whole f _
  read σ i w _ h := by rw [is] at h; exact congrFun h.1 i
  put σ i v w _ old _ h := by
    rw [is] at h ⊢
    obtain ⟨rfl, gw⟩ := h
    simp only [whole, old, ↓reduceIte]
    exact ⟨by simp, free w _ gw⟩
  int σ i n w _ _ h := by
    have h' := h
    rw [is] at h
    obtain ⟨rfl, gw⟩ := h
    simp only [whole]
    by_cases q : number (w.vars f i) = true
    · simp only [q, ↓reduceIte]; rw [is]; exact ⟨by simp, free w _ gw⟩
    · simp only [q, Bool.false_eq_true, ↓reduceIte]; exact h'
theorem grows_whole {f : Nat} {r : U} {h : Heap} {P : Array Value → Whole → Prop} (G : Whole → Prop) (is : ∀ k w, P k w ↔ w.lists = h.at r k ∧ G w)
    (free : ∀ w h, G w → G { w with lists := h }) : Any.Grows (whole wn wf g x body) f r (fun _ => True) P where
  still _ := still_whole f _
  closed _ _ _ := rfl
  calm _ _ _ := rfl
  calm_keeps _ _ h := h
  let_go _ _ h := h
  push k v w small _ q := by
    rw [is] at q
    obtain ⟨e, gw⟩ := q
    have at_ : w.lists r = k := by rw [e, Heap.at_same]
    refine ⟨{ w with lists := w.lists.grow r v }, by simp only [whole, at_, ite_eq_left small], ?_⟩
    rw [is]
    exact ⟨by show w.lists.grow r v = _; rw [Heap.grow, at_, e, Heap.at_at], free w _ gw⟩
/-- `Slots` and `Lists` hold there too, for worlds of which the depth is not told. -/
theorem slots_whole {f : Nat} {P : Vars → Whole → Prop} (G : Whole → Prop) (is : ∀ σ w, P σ w ↔ w.vars f = σ ∧ G w)
    (free : ∀ w σ, G w → G { w with vars := fun j => if j = f then σ else w.vars j }) (deep : ∀ w d, G w → G { w with depth := d }) : Any.Slots (whole wn wf g x body) f (fun _ => True) P where
  toLocals := locals_whole G is free
  steady _ := ⟨still_whole f _, fun _ h => h, fun _ h => h, fun d w h => by rw [is] at h ⊢; exact ⟨h.1, deep w d h.2⟩, fun _ h => h⟩
theorem lists_whole {f : Nat} {r : U} {h : Heap} {P : Array Value → Whole → Prop} (G : Whole → Prop) (is : ∀ k w, P k w ↔ w.lists = h.at r k ∧ G w)
    (free : ∀ w h, G w → G { w with lists := h }) (deep : ∀ w d, G w → G { w with depth := d }) : Any.Lists (whole wn wf g x body) f r (fun _ => True) P where
  toGrows := grows_whole G is free
  steady _ := ⟨still_whole f _, fun _ h => h, fun _ h => h, fun d w h => by rw [is] at h ⊢; exact ⟨h.1, deep w d h.2⟩, fun _ h => h⟩
/-- The frame that is opened. -/
def chosen (a : Array Value) : Nat := if a.size = 3 then 0 else match a[0]? with | some (Value.list _) => 1 | _ => 2
theorem enters_whole {r : U} {args : Array Value} {d f : Nat} {K K' Q : Whole → Prop} {w : Whole} (deep : w.depth = d) (is : chosen args = f)
    (start : K { w with depth := d + 1, vars := fun j => if j = f then Vars.of args else w.vars j }) (free : ∀ w d, Q w → Q { w with depth := d }) (wait : ∀ e, Stays Q (carried e)) :
    Any.Enters (whole wn wf g x body) r args d f K K' Q w where
  opened := ⟨rfl, is, deep, by show d < w.depth + 1; omega, by subst is; exact start⟩
  still := still_whole ..
  still' := still_whole ..
  ended _ _ := rfl
  alone _ _ := rfl
  calm := leaves_whole _ _ fun e _ h => ⟨h.1, wait e _ h.2⟩
  look _ h := h
  traced _ h := h
  back w h := free w d h
  back' w h := free w d h
  kept := leaves_whole _ _ wait
end

/-- The cell of a dict with the pairs `l`. -/
def Has (e : Dict) (l : Pairs) : Prop := Right e ∧ Cols e ∧ Keyed (pairs e) ∧ pairs e = l
/-- What is known of the two dicts, whichever is looked at. -/
theorem both0 (A : Whole → Prop) (items l : Pairs) (w : Whole) : Kept (Kind 0 fun o w => A w ∧ Has (o 1) l) items w ↔ A w ∧ Has (w.mem.cells 0) items ∧ Has (w.mem.cells 1) l := by
  constructor
  · rintro ⟨e, ⟨o, ⟨aw, has⟩, h⟩, c, k, q⟩
    exact ⟨aw, by rw [h.1]; exact ⟨h.2.1, c, k, q⟩, by rw [h.2.2.2 1 (by decide)]; exact has⟩
  · rintro ⟨aw, one, two⟩
    exact ⟨_, ⟨w.mem.cells, ⟨aw, two⟩, rfl, one.1, rfl, fun _ _ => rfl⟩, one.2⟩
theorem both1 (A : Whole → Prop) (items l : Pairs) (w : Whole) : Kept (Kind 1 fun o w => A w ∧ Has (o 0) items) l w ↔ A w ∧ Has (w.mem.cells 0) items ∧ Has (w.mem.cells 1) l := by
  constructor
  · rintro ⟨e, ⟨o, ⟨aw, has⟩, h⟩, c, k, q⟩
    exact ⟨aw, by rw [h.2.2.2 0 (by decide)]; exact has, by rw [h.1]; exact ⟨h.2.1, c, k, q⟩⟩
  · rintro ⟨aw, one, two⟩
    exact ⟨_, ⟨w.mem.cells, ⟨aw, one⟩, rfl, two.1, rfl, fun _ _ => rfl⟩, two.2⟩

/-- The getter opens its frame from any worlds `C` where the lists and the two dicts are told, and of the rest only what a call leaves alone
(`G z`, where `z` exceptions were made). The one that it raises is `x z`, which no world of `C` has seen. -/
theorem gated_whole {n wn len : Nm} {wf g d e : U} {c p : Value} {x : Nat → Value} {z : Nat} {bodies : Nat → Block} {exc : LeanPython.VM.E} {bad : Bool} {items l l1 l2 : Pairs} {h1 : Heap} {d0 : Nat}
    (ne : key len ≠ key wn) (G : Nat → Whole → Prop) (free : ∀ i w d t v h, G i w → G i { w with mem := t, depth := d, vars := fun j => if j = 2 then v else w.vars j, lists := h })
    (more : ∀ w, G z w → G (z + 1) { w with made := w.made + 1 }) (tells : ∀ w, G z w → w.made = z)
    {C : Pairs → Array Value → Whole → Prop} (isC : ∀ l k w, C l k w ↔ (w.depth = d0 ∧ G z w ∧ w.lists = h1.at e k) ∧ Has (w.mem.cells 0) items ∧ Has (w.mem.cells 1) l)
    {X : Value → Whole → Prop} (isX : ∀ t, t.depth = d0 → G (z + 1) t → t.lists = h1.at e ((h1 e).push (.int 7)) → Has (t.mem.cells 0) items → Has (t.mem.cells 1) l2 → X (x z) t)
    (w : Whole) (k : C l (h1 e) w) : ∃ fr S Q E EQ, Any.Gated (whole wn wf g x bodies) (gate n (.obj .none d (.prop g))) 1 g d0 (.obj c d p) e (fun j => key j ≠ key n) Right (fun _ => True) Easy
      (fun _ => True) C (bodies 2) len exc X bad l l1 l2 (h1 e) ((h1 e).push (.int 7)) fr S Q E EQ w := by
  have eta (v : Nat → Vars) : (fun j => if j = 2 then v 2 else v j) = v := by funext j; split <;> simp_all
  have deep (i) (w : Whole) (d : Nat) (q : G i w) : G i { w with depth := d } := by have := free i w d w.mem (w.vars 2) w.lists q; simpa only [eta] using this
  have mem (i) (w : Whole) (t : State) (q : G i w) : G i { w with mem := t } := by have := free i w w.depth t (w.vars 2) w.lists q; simpa only [eta] using this
  have lists (i) (w : Whole) (h : Heap) (q : G i w) : G i { w with lists := h } := by have := free i w w.depth w.mem (w.vars 2) h q; simpa only [eta] using this
  rw [isC] at k
  let S (i : Nat) (u : Dict) (k : Array Value) : Whole → Prop := Kind 1 (fun o w => ((w.depth = d0 + 1 ∧ w.vars 2 = Vars.of #[.obj c d p] ∧ G i w) ∧ w.lists = h1.at e k) ∧ Has (o 0) items) u
  have isS (i l k w) : Kept (S i · k) l w ↔ ((w.depth = d0 + 1 ∧ w.vars 2 = Vars.of #[.obj c d p] ∧ G i w) ∧ w.lists = h1.at e k) ∧ Has (w.mem.cells 0) items ∧ Has (w.mem.cells 1) l := both1 ..
  have aside (i k) : Aside fun o w => ((w.depth = d0 + 1 ∧ w.vars 2 = Vars.of #[.obj c d p] ∧ G i w) ∧ w.lists = h1.at e k) ∧ Has (o 0) items := fun _ w t q => ⟨⟨⟨q.1.1.1, q.1.1.2.1, mem i w t q.1.1.2.2⟩, q.1.2⟩, q.2⟩
  have waits (i l k) (x : Value) : Stays (Kept (S i · k) l) (carried x) := fun w q => by rw [isS] at q ⊢; exact ⟨⟨⟨q.1.1.1, q.1.1.2.1, mem i w _ q.1.1.2.2⟩, q.1.2⟩, q.2⟩
  let Q (i : Nat) (t : Whole) : Prop := (G i t ∧ t.lists = h1.at e ((h1 e).push (.int 7))) ∧ Has (t.mem.cells 0) items ∧ Has (t.mem.cells 1) l2
  have left (i t) (k : Kept (S i · ((h1 e).push (.int 7))) l2 t) : Q i t := by rw [isS] at k; exact ⟨⟨k.1.1.2.2, k.1.2⟩, k.2⟩
  let E (v : Value) (t : Whole) : Prop := v = x z ∧ Kept (S (z + 1) · ((h1 e).push (.int 7))) l2 t
  have unwinds (v : Value) : Any.Unwinds (whole wn wf g x bodies) 2 v (E v) (E v) := ⟨fun _ h => h⟩
  refine ⟨2, S z, Q z, E, fun v t => v = x z ∧ Q (z + 1) t, ?_⟩
  exact {
    toEnters := enters_whole k.1.1 rfl (by rw [isS]; exact ⟨⟨⟨rfl, rfl, free z w (d0 + 1) w.mem (Vars.of #[.obj c d p]) w.lists k.1.2.1⟩, k.1.2.2⟩, k.2⟩) (fun w d h => ⟨⟨deep z w d h.1.1, h.1.2⟩, h.2⟩)
      fun _ w h => ⟨⟨mem z w _ h.1.1, h.1.2⟩, h.2⟩
    code := rfl
    inside := {
      fields := fun k => attrs_whole n _ _ (aside z k)
      grows := fun l => grows_whole (h := h1) (fun w => (w.depth = d0 + 1 ∧ w.vars 2 = Vars.of #[.obj c d p] ∧ G z w) ∧
        Has (w.mem.cells 0) items ∧ Has (w.mem.cells 1) l) (fun k w => by rw [isS]; simp only [and_left_comm, and_assoc]) fun w h q => ⟨⟨q.1.1, q.1.2.1, lists z w h q.1.2.2⟩, q.2⟩
      calls := fun _ _ => calls_whole ..
      place := fun _ _ _ h => h
      var := fun l k w q => by rw [isS] at q; exact congrFun q.1.1.2.1 0
      var_keeps := fun _ _ _ h => h
      holds := fun l k w q => by rw [isS] at q; exact (congrFun q.1.2 e).trans (Heap.at_same ..)
      holds_keeps := fun _ _ _ h => h }
    length := length_whole _ _ _ ne
    throws := fun _ => {
      made := ⟨E, fun w k => ⟨_, _, rfl, by rw [isS] at k; rw [tells w k.1.1.2.2], by
        rw [isS] at k ⊢; exact ⟨⟨⟨k.1.1.1, k.1.1.2.1, more w k.1.1.2.2⟩, k.1.2⟩, k.2⟩⟩, fun _ _ _ h => h, fun v w k => ⟨v, w, rfl, k⟩⟩
      wait := fun v w q => ⟨q.1, waits _ l2 _ v w q.2⟩
      linked := fun _ _ _ _ h => h
      handled := fun _ _ h => h }
    quits := fun _ v => {
      unwinds := ⟨E v, unwinds v, still_whole .., fun _ _ => rfl, fun t h => ⟨h.1, left _ t h.2⟩⟩, traced := fun _ h => h, back := fun w h => ⟨h.1, ⟨deep _ w d0 h.2.1.1, h.2.1.2⟩, h.2.2⟩
      calm := leaves_whole _ _ fun _ w h => ⟨h.1, h.2.1, ⟨mem _ w _ h.2.2.1.1, h.2.2.1.2⟩, h.2.2.2⟩
      kept := leaves_whole _ _ fun _ w h => ⟨h.1, ⟨mem _ w _ h.2.1.1, h.2.1.2⟩, h.2.2⟩ }
    held := left z
    again := fun t dt k => by rw [isC]; exact ⟨⟨dt, k.1⟩, k.2⟩
    again' := fun _ _ t dt k => by obtain ⟨rfl, k⟩ := k; exact isX t dt k.1.1 k.1.2 k.2.1 k.2.2 }

/-- **All that `mixed_call` asks holds together**: `Dicts`, `Fields`, `Locals`, `Grows`, `Inside`, `Gated`, `Summed`, `Mixes`, `Opened`, and
`Asks`, which `handed_call` asks (the interpreter called from the worlds `V`, where no frame of `mixed` is), for the same machine, for any lists `xs`, `a`, `b` and `e`, be they one or four,
any content, any dict whose keys are texts and integers, any attributes, both ends. `V z l h` is not empty: there is a world where `mixed` can be called.

**The machine makes a new exception at each `raise`**: in `V z` those before `x z` were made, `mixed` raises `x z` from there, and ends where `z + 1` were. So `x` is told of the world, and, if
`x 0` and `x 1` differ, **no value is the one that `raise` gets in all these worlds**: the law with one exception for all of them, which these theorems asked before, is false here. -/
theorem witness (f xs a e dd g wf d : U) (c p : Value) (x : Nat → Value) (items l l1 l2 : Pairs) (h : Heap) (ns : Array Int) (d0 : Nat) (n len wn : Nm) (exc : LeanPython.VM.E) (bodies : Nat → Block) (fail : Bool)
    (holds : h xs = ns.map Value.int) (ki : Keyed items) (kl : Keyed l) (vi : ∀ x ∈ items, x.2 ≠ .unbound) (vl : ∀ x ∈ l, x.2 ≠ .unbound) (si : items.length ≤ 0x10000)
    (sl : l.length ≤ 0x10000) (ne : key len ≠ key wn) (none_ : look l (key n) = none) :
    ∃ (m : Machine Whole Nat Nat) (i : Instance Whole) (V : Nat → Pairs → Heap → Dict → Whole → Prop), (∀ z, ∃ w0, Kept (V z l h) items w0) ∧ (∀ e w, (m.mem.take (m.mem.wait e w)).1 = e) ∧
      (∀ d w, Any.Deep m d (m.deepen d w) ∧ Any.Deep m d (m.depth d w)) ∧ m.body = bodies ∧
      (x 0 ≠ x 1 → ∀ fr, ¬∃ v, ∀ w, (∃ z, Kept (V z l h) items w) → ∃ t, m.eval fr exc w = some (v, t)) ∧ ∀ z,
      let X := fun v t => v = x z ∧ Kept (V (z + 1) l2 ((h.grow a (.int (weight ns ns.size))).grow e (.int 7))) items t
      Any.Asks m i 0 1 g e d0 (.obj c d p) n items l l1 l2 (h.grow a (.int (weight ns ns.size))) (fun _ => True) (fun j => key j ≠ key n) Right Right (fun _ => True) Easy
        (fun _ => True) Easy (fun _ => True) (fun _ => True) len (bodies 2) exc X fail (V z) ∧
      ∀ w, Kept (V z l h) items w → ∃ fr D Q E EQ, Any.Opened m i 1 0 f d0 (fun l h => Kept (V z l h) items) fr dd g wf xs a e (.obj c d p) n items l l1 l2 h ns (fun _ => True) (fun j => key j ≠ key n)
        Right Right (fun _ => True) Easy (fun _ => True) Easy (fun _ => True) (fun _ => True) (fun _ => True) len wn (bodies 0) (bodies 1) (bodies 2) exc X fail D Q E EQ w := by
  obtain ⟨di, ci, ei, zi, fi⟩ := dict_of items vi
  obtain ⟨dl, cl, el, zl, fl⟩ := dict_of l vl
  let s : Int := weight ns ns.size
  let obj := Value.obj c d p
  let h1 := h.grow a (.int s)
  let V (z : Nat) (l : Pairs) (h : Heap) : Dict → Whole → Prop := Kind 0 fun o w => (w.depth = d0 ∧ w.made = z ∧ w.lists = h) ∧ Has (o 1) l
  let D (z : Nat) (σ : Vars) (l : Pairs) (h : Heap) : Dict → Whole → Prop := Kind 0 fun o w => (w.depth = d0 + 1 ∧ (w.vars 0 = σ ∧ w.made = z) ∧ w.lists = h) ∧ Has (o 1) l
  have isV (z l h w) : Kept (V z l h) items w ↔ (w.depth = d0 ∧ w.made = z ∧ w.lists = h) ∧ Has (w.mem.cells 0) items ∧ Has (w.mem.cells 1) l := both0 ..
  have isD (z σ l h w) : Kept (D z σ l h) items w ↔ (w.depth = d0 + 1 ∧ (w.vars 0 = σ ∧ w.made = z) ∧ w.lists = h) ∧ Has (w.mem.cells 0) items ∧ Has (w.mem.cells 1) l := both0 ..
  let m := whole wn wf g x bodies
  let i := gate n (.obj .none d (.prop g))
  have prop (P : Whole → Prop) : Any.Property m i n g P := {
    look := ⟨2, .none, d, g, { get := .func g }, by decide, by decide, rfl, rfl, fun _ _ => rfl, fun _ _ => by simp [i, gate], fun _ _ => rfl, fun _ h => h⟩
    kind_keeps := fun _ h => h
    found_keeps := fun _ h => by simpa [i, gate, Step.next] using h }
  have there (z) : Kept (V z l h) items ⟨⟨fun u => if u = 0 then di else dl, id, .none, false⟩, d0, fun _ => Vars.of #[], h, z⟩ := by
    rw [isV]; exact ⟨⟨rfl, rfl, rfl⟩, ⟨⟨ci, by simp; omega, fi⟩, ci, by simpa [ei] using ki, ei⟩, ⟨⟨cl, by simp; omega, fl⟩, cl, by simpa [el] using kl, el⟩⟩
  refine ⟨m, i, V, fun z => ⟨_, there z⟩, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, ?_, fun z => ⟨?_, fun w vw => ?_⟩⟩
  · rintro two fr ⟨v, all⟩
    obtain ⟨_, e0⟩ := all _ ⟨0, there 0⟩
    obtain ⟨_, e1⟩ := all _ ⟨1, there 1⟩
    simp only [m, whole, Option.some.injEq, Prod.mk.injEq] at e0 e1
    exact two (e0.1.trans e1.1.symm)
  · exact {
      prop := prop _
      hands := hands_whole _
      gated := fun w k => gated_whole (items := items) ne (fun i w => w.made = i) (fun _ _ _ _ _ _ h => h) (fun w h => congrArg (· + 1) h) (fun _ h => h) (isC := fun l k w => by rw [isV])
        (isX := fun t dt mt lt a b => ⟨rfl, by rw [isV]; exact ⟨⟨dt, mt, lt⟩, a, b⟩⟩) w (by rw [Heap.at_self]; exact k)
      passes := fun _ v => ⟨fun _ _ => rfl, fun _ h => h, fun _ h => ⟨h.1, by have k := h.2; rw [isV] at k ⊢; exact k⟩⟩
      dict := fun l h => laws_whole 0 _ fun _ _ _ h => h
      push := fun l h r v _ small _ w k => by
        rw [isV] at k
        refine ⟨{ w with lists := w.lists.grow r v }, by simp only [m, whole, k.1.2.2, ite_eq_left small], ?_⟩
        rw [isV]
        exact ⟨⟨k.1.1, k.1.2.1, by show w.lists.grow r v = _; rw [k.1.2.2]⟩, k.2⟩
      holds := fun l h r w _ k => by rw [isV] at k; exact congrFun k.1.2.2 r
      holds_keeps := fun _ _ _ _ h => h
      same := fun _ _ _ _ _ _ => by simp [m, whole]
      same_keeps := fun _ _ _ _ _ h => h }
  rw [isV] at vw
  have five_ : Vars.of #[.list xs, .dict dd, obj] = five (.list xs) (.dict dd) obj .unbound .unbound := by funext j; rcases j with _ | _ | _ | _ | _ | j <;> rfl
  have three_ : Vars.of #[.list xs] = three (.list xs) .unbound .unbound := by funext j; rcases j with _ | _ | _ | j <;> rfl
  let σ4 := five (.list xs) (.dict dd) obj (.int s) .unbound
  let E (v : Value) (t : Whole) : Prop := v = x z ∧ Kept (D (z + 1) σ4 l2 (h1.grow e (.int 7))) items t
  let Q (z : Nat) (t : Whole) : Prop := (t.made = z ∧ t.lists = h1.grow e (.int 7)) ∧ Has (t.mem.cells 0) items ∧ Has (t.mem.cells 1) l2
  have waits (v : Value) (f : Whole → Whole) (h : ∀ w, Kept (D (z + 1) σ4 l2 (h1.grow e (.int 7))) items w → Kept (D (z + 1) σ4 l2 (h1.grow e (.int 7))) items (f w)) : Stays (E v) f := fun w k => ⟨k.1, h w k.2⟩
  have wait (v) : Stays (E v) (carried v) := waits v _ fun _ h => by rw [isD] at h ⊢; exact h
  refine ⟨0, D z, Q z, E, fun v t => v = x z ∧ Q (z + 1) t, ?_⟩
  exact {
    toEnters := enters_whole vw.1.1 rfl (by rw [isD]; exact ⟨⟨rfl, ⟨five_, vw.1.2.1⟩, vw.1.2.2⟩, vw.2⟩) (fun _ _ h => h) fun _ _ h => h
    code := rfl
    mixes := {
      size := rfl
      locals := fun l k => locals_whole (fun w => (w.depth = d0 + 1 ∧ w.made = z ∧ w.lists = k) ∧ Has (w.mem.cells 0) items ∧ Has (w.mem.cells 1) l) (fun σ w => by rw [isD]; simp only [and_left_comm, and_assoc])
        fun _ _ h => h
      calls := fun _ _ _ => calls_whole ..
      dict := fun σ l h => laws_whole 0 _ fun _ _ _ h => h
      grows := fun σ l h r _ => grows_whole (h := h) (fun w => (w.depth = d0 + 1 ∧ w.vars 0 = σ ∧ w.made = z) ∧ Has (w.mem.cells 0) items ∧ Has (w.mem.cells 1) l)
        (fun k w => by rw [isD]; simp only [and_left_comm, and_assoc]) fun _ _ h => h
      holds := fun σ l h r w _ k => by rw [isD] at k; exact congrFun k.1.2.2 r
      holds_keeps := fun _ _ _ _ _ h => h
      length := fun _ _ _ => length_whole _ _ _ ne
      target := fun _ _ _ => ⟨fun _ _ => .inr ⟨rfl, fun _ _ => ite_eq_left rfl⟩, fun _ h => h, fun _ h => h⟩
      same := fun _ _ _ _ _ _ _ => by simp [m, whole]
      same_keeps := fun _ _ _ _ _ _ h => h }
    summed := fun w k => by
      rw [isD] at k
      refine ⟨1, fun _ => True, fun σ t => t.vars 1 = σ ∧ t.vars 0 = five (.list xs) (.dict dd) obj .unbound .unbound ∧ (t.made = z ∧ t.lists = h) ∧ Has (t.mem.cells 0) items ∧ Has (t.mem.cells 1) l,
        fun t => t.vars 0 = five (.list xs) (.dict dd) obj .unbound .unbound ∧ (t.made = z ∧ t.lists = h) ∧ Has (t.mem.cells 0) items ∧ Has (t.mem.cells 1) l, ?_⟩
      exact {
        toEnters := enters_whole k.1.1 rfl ⟨three_, k.1.2.1.1, ⟨k.1.2.1.2, k.1.2.2⟩, k.2⟩ (fun _ _ h => h) fun _ _ h => h
        code := rfl
        size := rfl
        locals := locals_whole _ (fun _ _ => Iff.rfl) fun _ _ h => h
        calls := fun _ => calls_whole ..
        length := fun _ => length_whole _ _ _ ne
        holds := fun σ w k => (congrFun k.2.2.1.2 xs).trans holds
        holds_keeps := fun _ _ h => h
        turns := fun _ _ => trivial
        sums := fun _ _ => trivial
        held := fun _ k => k.2
        again := fun t dt k => by rw [isD]; exact ⟨⟨dt, ⟨k.1, k.2.1.1⟩, k.2.1.2⟩, k.2.2⟩ }
    reader := {
      prop := prop _
      hands := hands_whole _
      own := fun w k => by
        rw [isD] at k
        simp [i, gate, lift, instance_, k.2.2.2.2.2, none_]
      own_keeps := fun _ h => h }
    gated := fun w k => gated_whole (items := items) ne (fun i t => t.vars 0 = σ4 ∧ t.made = i) (fun _ _ _ _ _ _ h => h) (fun w h => ⟨h.1, congrArg (· + 1) h.2⟩) (fun _ h => h.2)
      (isC := fun l k w => by rw [isD]) (isX := fun t dt mt lt a b => ⟨rfl, by rw [isD]; exact ⟨⟨dt, mt, lt⟩, a, b⟩⟩) w (by rw [Heap.at_self]; exact k)
    passes := fun _ v => ⟨fun _ _ => rfl, fun _ h => h, wait v⟩
    quits := fun _ v => {
      unwinds := ⟨E v, ⟨fun _ h => h⟩, still_whole .., fun _ _ => rfl, fun t h => ⟨h.1, by have k := h.2; rw [isD] at k; exact ⟨⟨k.1.2.1.2, k.1.2.2⟩, k.2⟩⟩⟩, traced := fun _ h => h, back := fun _ h => h
      calm := leaves_whole _ _ fun _ _ h => h, kept := leaves_whole _ _ fun _ _ h => h }
    held := fun t σ k => by rw [isD] at k; exact ⟨⟨k.1.2.1.2, k.1.2.2⟩, k.2⟩
    again := fun t dt k => by rw [isV]; exact ⟨⟨dt, k.1⟩, k.2⟩
    again' := fun _ v t dt k => ⟨k.1, by rw [isV]; exact ⟨⟨dt, k.2.1⟩, k.2.2⟩⟩ }
end Model

/-- An instance as `Gate.__init__` leaves it: `mixed_call` can begin with it, and `Model.witness` has a world for it. -/
abbrev fresh (calls seen cell fail : Nm) (e : U) (b : Bool) : Pairs := [(key cell, .list e), (key fail, .bool b), (key calls, .int 0), (key seen, .none)]
theorem fresh_before {N : Nm → Prop} {calls seen cell fail : Nm} (names : Names N calls seen cell fail) (e : U) (b : Bool) {Fit Easy : Value → Prop} (small : ∀ v, light v = true → Fit v) (none_ : Easy .none) (zero : Easy (.int 0)) :
    Before (fresh calls seen cell fail e b) Fit Easy calls seen cell fail e 0 b := by
  have once := names.once
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at once
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := once
  have ne {i j : Nm} (h : key i ≠ key j) : same (key i) (key j) = false := by
    rw [Bool.eq_false_iff]; exact fun e => h ((same_iff (plain_key i) (plain_key j)).1 e)
  have eq (i : Nm) : same (key i) (key i) = true := (same_iff (plain_key i) (plain_key i)).2 rfl
  exact {
    keyed := ⟨by simp [keys, plain_key], by simp [keys, n6, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, n1]⟩
    calls_ := by simp [look, eq, ne (Ne.symm n2), ne (Ne.symm n3)]
    seen_ := ⟨.none, by simp [look, eq, ne (Ne.symm n4), ne (Ne.symm n5), ne n1], none_⟩
    cell_ := by simp [look, eq]
    fail_ := by simp [look, eq, ne n6]
    easy := zero, fits := small _ rfl, fits' := fun _ => small _ rfl }
end LeanPython.VM.Kernel
