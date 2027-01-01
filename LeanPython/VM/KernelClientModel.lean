import LeanPython.VM.KernelClient
set_option autoImplicit false
/-! All that `append_and_count_shelved` supposes, said of any machine: of the interpreter it is what that theorem supposes (`given_real`), and there is a machine, with a world where the call may begin, of which all of it is true at once (`given_together`). `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M

/-- The primitives that a call of `append_and_count` runs; `content`, `due` and `wrote`: what the laws say of the memory with. -/
structure CallPrims (W : Type) where
  attending : Step W Bool
  tracing : Step W Bool
  frameObj : Frame → Step W Bool
  setPos : Nat → W → W
  args : Value → Nat → Step W (Array Value)
  stackLow : Step W Bool
  usual : U → Array Value → Step W Bool
  opened : U → Array Value → Step W Frame
  deep : Step W Nat
  limit : Step W Nat
  deepen : Nat → W → W
  enter : Frame → W → W
  leave : Frame → W → W
  dropped : Frame → Step W Ended
  get : Frame → Nat → Step W Value
  look : U → Nm → Step W Value
  rdFn : U → Step W NFn
  listOpen : Step W Bool
  hailed : Step W Bool
  endNone : W → W
  rdList : U → Step W (Array Value)
  push : U → Value → W → W → Prop
  content : U → W → Array Value
  due : U → W → Bool
  wrote : U → Array Value → W → W → Prop

/-- Those of the interpreter that runs. -/
noncomputable def realPrims : CallPrims World where
  attending := act attending
  tracing := act tracing.get
  frameObj fr := act (hasFrameObj fr)
  setPos p := after (setPos p)
  args f n := act (argArr f n)
  stackLow := act stackLow
  usual r a := act (usualCall r a #[] tracing.ref Mon.watching.ref)
  opened r a := act (openFrame r a curFrame.ref curPos.ref)
  deep := act depth.get
  limit := act recLimit.get
  deepen d := after (setPosPrim depth.ref d)
  enter fr := after (enterFrame curFrame.ref fr)
  leave fr := after (leaveFrame curFrame.ref fr)
  dropped fr := act (dropFrame fr)
  get fr i := act (slotGetPrim fr.locals.ref i)
  look d n := act (dictStr d n.h n.s)
  rdFn r := act (rdFn r)
  listOpen := act listOpen.get
  hailed := act hailed
  endNone := after (letEnd .none)
  rdList r := act (rdList r)
  push r v w t := view (listPush r v) w = .ok () t
  content := content (Array Value)
  due := dueC
  wrote := Wrote

section
variable {W : Type} (p : CallPrims W) (X : Facts) (A : Life → W → Prop)
/-- `CallLaws`. -/
structure Any.CallLaws : Prop where
  quiet : ∀ L w, A L w → (p.attending w).1 = false
  quiet_keeps : ∀ L w, A L w → A L (p.attending w).2
  untraced : ∀ L w, A L w → (p.tracing w).1 = false
  plain : ∀ (L : Life) fr w, L.frames fr ≠ none → A L w → (p.frameObj fr w).1 = false
  pos : ∀ L n w, A L w → A L (p.setPos n w)
  empty : ∀ L f n w, Running L → A L w → (p.args f n w).1 = #[]
  empty_keeps : ∀ L f n, Running L → ∀ w, A L w → A L (p.args f n w).2
  room : ∀ L w, Running L → A L w → (p.stackLow w).1 = false
  room_keeps : ∀ L, Running L → ∀ w, A L w → A L (p.stackLow w).2
  usual : ∀ (L : Life) r fd args w, X.funcs r = some fd → Usual fd.code.info args.size → A L w → (p.usual r args w).1 = true
  opens : ∀ (L : Life) r fd args w, X.funcs r = some fd → Usual fd.code.info args.size → (∀ v ∈ args, X.quiet L.isList L.isDict v) → A L w → let o := p.opened r args w
    L.frames o.1 = none ∧ o.1.code = fd.code ∧ o.1.globals = fd.globals ∧ o.1.builtins = fd.builtins ∧ A (L.frame o.1 (Vars.of args)) o.2
  deep : ∀ L w, A L w → (p.deep w).1 = L.depth
  limit : ∀ L w, A L w → (p.limit w).1 = X.limit
  deepen : ∀ (L : Life) d w, A L w → A { L with depth := d } (p.deepen d w)
  enter : ∀ (L : Life) fr, L.frames fr ≠ none → L.host = none → L.begun = none → L.now = none → ∀ w, A L w → A L (p.enter fr w)
  leave : ∀ (L : Life) fr, L.frames fr ≠ none → L.now = none → ∀ w, A L w → A L (p.leave fr w)
  dropped : ∀ (L : Life) fr w, L.frames fr ≠ none → A L w → (p.dropped fr w).1 = .clean ∧ A L (p.dropped fr w).2
  forget : ∀ (L : Life) fr w, A L w → A { L with frames := closed L.frames fr } w
  var : ∀ (L : Life) fr σ i w, L.frames fr = some σ → i < fr.code.info.slotNames.size → A L w → (p.get fr i w).1 = σ i
  glob : ∀ L (fr : Frame) n v w, X.names fr.globals n = some v → A L w → (p.look fr.globals n w).1 = v
  glob_keeps : ∀ L (fr : Frame) n w, A L w → A L (p.look fr.globals n w).2
  built : ∀ L (fr : Frame) n v w, X.names fr.builtins n = some v → A L w → (p.look fr.builtins n w).1 = v
  built_keeps : ∀ L (fr : Frame) n w, A L w → A L (p.look fr.builtins n w).2
  record : ∀ L r f w, X.records r = some f → A L w → (p.rdFn r w).1 = f
  unopened : ∀ (L : Life) r w, Running L → L.isList r → A L w → (p.listOpen w).1 = false
  calm : ∀ (L : Life) r w, Running L → L.isList r → A L w → (p.hailed w).1 = false
  calm_keeps : ∀ (L : Life) r, Running L → L.isList r → ∀ w, A L w → A L (p.hailed w).2
  let_go : ∀ (L : Life) r, Running L → L.isList r → ∀ w, A L w → A L (p.endNone w)

/-- `Shelved`. -/
def Any.Shelved (L : Life) (w : W) : Prop := Apart L ∧ A L w ∧ (∃ c, p.due c w = false) ∧ ∀ r, L.isList r → p.due r w = false ∧ p.content r w = L.lists r

/-- `FlagStays`. -/
def Any.FlagStays (w t : W) : Prop := (p.attending t).1 = (p.attending w).1 ∧ (p.hailed t).1 = (p.hailed w).1
/-- `NewFrame`. -/
def Any.NewFrame : Prop := ∀ (L : Life) r fd args w, X.funcs r = some fd → Usual fd.code.info args.size → (∀ v ∈ args, X.quiet L.isList L.isDict v) → A L w → ¬ L.isList (p.opened r args w).1.locals.ref
/-- `Spares`. -/
def Any.Spares (Outside : W → W → Prop) : Prop :=
  ∀ (L : Life) r v w t, L.isList r → X.quiet L.isList L.isDict v → (L.lists r).size < 0x20000 → Any.Shelved p A L w → p.push r v w t → ¬ Outside w t → Any.FlagStays p w t
/-- `Undisturbed`. -/
def Any.Undisturbed (Outside : W → W → Prop) : Prop :=
  ∀ (L : Life) r v w t, L.isList r → X.quiet L.isList L.isDict v → (L.lists r).size < 0x20000 → Any.Shelved p A L w → p.push r v w t → ¬ Outside w t
/-- **What `append_and_count_shelved` supposes besides `NewFrame`, `Spares` and `Undisturbed`**, the program and the world where it begins. -/
structure Any.Given : Prop where
  laws : Any.CallLaws p X A
  memory : ∀ c a w, p.due c w = false → a.size ≤ 0x20000 → ∃ v, p.wrote c a w v
  follows : ∀ (L : Life) r v w t, L.isList r → X.quiet L.isList L.isDict v → (L.lists r).size < 0x20000 → Any.Shelved p A L w → p.push r v w t → p.wrote r ((L.lists r).push v) w t → Any.FlagStays p w t → A (L.list r ((L.lists r).push v)) t

/-- `Lists P`. -/
def Any.Stay (P : U → Prop) (w v : W) : Prop := ∀ d, p.due d w = false → p.due d v = false ∧ (¬ P d → p.content d v = p.content d w)
/-- **What the proof takes from the types of the primitives** (they say more), and `push_wrote`: of the interpreter they are theorems (`promises_real`). -/
structure Any.Promises : Prop where
  attending : ∀ w, Any.Stay p (fun _ => False) w (p.attending w).2
  setPos : ∀ n w, Any.Stay p (· = curPos.ref) w (p.setPos n w)
  args : ∀ f n w, Any.Stay p (fun _ => False) w (p.args f n w).2
  stackLow : ∀ w, Any.Stay p (fun _ => False) w (p.stackLow w).2
  opened : ∀ r a w, Any.Stay p (· = (p.opened r a w).1.locals.ref) w (p.opened r a w).2
  deepen : ∀ d w, Any.Stay p (· = depth.ref) w (p.deepen d w)
  enter : ∀ fr w, Any.Stay p (· = curFrame.ref) w (p.enter fr w)
  leave : ∀ fr w, Any.Stay p (· = curFrame.ref) w (p.leave fr w)
  dropped : ∀ fr w, Any.Stay p (· = fr.locals.ref) w (p.dropped fr w).2
  look : ∀ d n w, Any.Stay p (fun _ => False) w (p.look d n w).2
  hailed : ∀ w, Any.Stay p (fun _ => False) w (p.hailed w).2
  endNone : ∀ w, Any.Stay p (fun _ => False) w (p.endNone w)
  rdList : ∀ r w, p.due r w = false → p.rdList r w = (p.content r w, w)
  wrote : ∀ c a w v, p.wrote c a w v → p.content c v = a ∧ ∀ d, p.due d v = p.due d w ∧ (d ≠ c → p.content d v = p.content d w)
  push : (∀ c a w, p.due c w = false → a.size ≤ 0x20000 → ∃ v, p.wrote c a w v) → ∀ r v w, p.due r w = false → (p.content r w).size < 0x20000 → ∃ t, p.push r v w t ∧ p.wrote r ((p.content r w).push v) w t
end

/-- **Of the interpreter, this is what the theorem supposes**, and nothing else. -/
theorem given_real {X : Facts} {A : Life → World → Prop} {Outside : World → World → Prop} :
    (Any.Given realPrims X A ∧ Any.NewFrame realPrims X A ∧ Any.Spares realPrims X A Outside ∧ Any.Undisturbed realPrims X A Outside) ↔
      (CallLaws X A ∧ WorldMemory ∧ Follows X A) ∧ NewFrame X A ∧ Spares X Outside A ∧ Undisturbed X Outside A :=
  ⟨fun ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1⟩, m, f⟩, n, s, u⟩ =>
      ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1⟩, m, f⟩, n, s, u⟩,
    fun ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1⟩, m, f⟩, n, s, u⟩ =>
      ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1⟩, m, f⟩, n, s, u⟩⟩
theorem shelved_real {A : Life → World → Prop} : Any.Shelved realPrims A = Shelved A := rfl
/-- What the machine below also keeps is true of the interpreter, from the types. -/
theorem promises_real : Any.Promises realPrims where
  attending w := (attending_still w).lists
  setPos n w := setPosPrim_lists _ n w
  args f n w := (argArr_still f n w).lists
  stackLow w := (stackLow_still w).lists
  opened r a w := openFrame_lists r a _ _ w
  deepen d w := setPosPrim_lists _ d w
  enter fr w := enterFrame_lists _ fr w
  leave fr w := leaveFrame_lists _ fr w
  dropped fr w := dropFrame_lists fr w
  look d n w := (dictStr_still d n.h n.s w).lists
  hailed w := (hailed_still w).lists
  endNone w := letEnd_lists _ w
  rdList r w free := Prod.ext (read_told r w free).1 (read_told r w free).2
  wrote _ _ _ _ h := ⟨h.1, fun d => ⟨h.2.1 d, h.2.2 _ d⟩⟩
  push M r v w free short := push_wrote M r v w free short

-- ------------------------------------------------------------
-- A machine of which all of it is true
-- ------------------------------------------------------------

namespace Model
/-- A small memory: what the lists hold, which cells C has to hear of, the variables of the frames, the cells that are taken, the depth, the flag; and whether a signal is on its way. -/
structure Small where
  lists : Heap
  owed : U → Bool
  vars : U → Vars
  made : Nat
  depth : Nat
  flag : Bool
  coming : Bool := false
  /-- How many lists are told: for a machine that makes some (`KernelAskedModel.lean`). -/
  next : Nat := 0
/-- How a machine is wrong, or not. -/
inductive Fault where
  | none
  /-- `append` raises the flag itself. -/
  | loud
  /-- The first frame has its variables in the cell of the first list. -/
  | shared
  /-- The write of the position empties the second list. -/
  | stray
deriving DecidableEq
open Classical in
/-- The cell of the variables of the frame that is made where `i` cells are taken. The cells 0 and 1 are those of the two lists. -/
noncomputable def frameCell (fault : Fault) (names : Nat → U) (i : Nat) : U := if fault = .shared ∧ i = 2 then names 0 else names i
/-- What is told of it, **of the lists only where they stand**. `calm`: no world is told where a signal is on its way. -/
def Small.told (calm : Bool) (fault : Fault) (names : Nat → U) (L : Life) (w : Small) : Prop :=
  w.flag = false ∧ w.depth = L.depth ∧ (∀ fr σ, L.frames fr = some σ → w.vars fr.locals.ref = σ ∧ ∃ i < w.made, 2 ≤ i ∧ fr.locals.ref = frameCell fault names i) ∧ (∀ r, L.isList r → ∃ i < 2, r = names i) ∧ 2 ≤ w.made ∧ (calm = true → w.coming = false)
open Classical in
/-- Its primitives. `append` on a list that C has to hear of raises the flag, and the signal that is on its way comes during an `append`. -/
noncomputable def small (fault : Fault) (names : Nat → U) (X : Facts) : CallPrims Small where
  attending w := (w.flag, w)
  tracing w := (false, w)
  frameObj _ w := (false, w)
  setPos _ w := if fault = .stray then { w with lists := w.lists.at (names 1) #[] } else w
  args _ _ w := (#[], w)
  stackLow w := (false, w)
  usual _ _ w := (true, w)
  opened r a w :=
    let fr : Frame := Classical.ofNonempty
    let c := frameCell fault names w.made
    ((match X.funcs r with
      | some fd => { fr with locals := c.ref (Array Value), code := fd.code, globals := fd.globals, builtins := fd.builtins }
      | _ => { fr with locals := c.ref (Array Value) }),
      { w with vars := fun u => if u = c then Vars.of a else w.vars u, made := w.made + 1, lists := if fault = .shared then w.lists.at c a else w.lists })
  deep w := (w.depth, w)
  limit w := (X.limit, w)
  deepen d w := { w with depth := d }
  enter _ w := w
  leave _ w := w
  dropped _ w := (.clean, w)
  get fr i w := (w.vars fr.locals.ref i, w)
  look d n w := ((X.names d n).getD .unbound, w)
  rdFn r w := ((X.records r).getD Classical.ofNonempty, w)
  listOpen w := (false, w)
  hailed w := (w.flag, w)
  endNone w := w
  rdList r w := (w.lists r, w)
  push r v w t := (w.lists r).size < 0x20000 ∧ t = { w with lists := w.lists.grow r v, flag := w.flag || w.owed r || w.coming || decide (fault = .loud), coming := false }
  content r w := w.lists r
  due r w := w.owed r
  wrote c a w v := v = { w with lists := w.lists.at c a, flag := v.flag, coming := v.coming } ∧ (v.coming = true → w.coming = true)
/-- A signal came between the two worlds. -/
def Small.came (w t : Small) : Prop := w.coming = true ∧ t.coming = false

section
variable {names : Nat → U} (apart : ∀ i j, names i = names j → i = j) (X : Facts)
include apart
theorem frameCell_apart (fault : Fault) {i j : Nat} (hi : 2 ≤ i) (hj : 2 ≤ j) (e : frameCell fault names i = frameCell fault names j) : i = j := by
  unfold frameCell at e; split at e <;> split at e <;> first | omega | (have := apart _ _ e; omega)
omit apart in
theorem small_cell (fault : Fault) (r : U) (as : Array Value) (w : Small) : ((small fault names X).opened r as w).1.locals.ref = frameCell fault names w.made := by
  simp only [small]; split <;> rfl
/-- **Whatever the fault is, all but the three premises that have a name of their own**: the laws, the memory, and that `A` follows a write. -/
theorem small_given (calm : Bool) (fault : Fault) : Any.Given (small fault names X) X (Small.told calm fault names) := by
  have at_ := small_cell (names := names) X fault
  refine ⟨?_, fun c a w _ _ => ⟨{ w with lists := w.lists.at c a }, rfl, id⟩, fun L r x w v is _ _ t _ h same => ?_⟩
  · exact {
      quiet := fun _ _ h => h.1, quiet_keeps := fun _ _ h => h, untraced := fun _ _ _ => rfl, plain := fun _ _ _ _ _ => rfl, pos := fun _ _ w h => by show Small.told _ _ _ _ (if fault = .stray then { w with lists := w.lists.at (names 1) #[] } else w); split <;> exact h
      empty := fun _ _ _ _ _ _ => rfl, empty_keeps := fun _ _ _ _ _ h => h, room := fun _ _ _ _ => rfl, room_keeps := fun _ _ _ h => h, usual := fun _ _ _ _ _ _ _ _ => rfl
      opens := fun L r fd as w fn _ _ h => by
        have no (fr : Frame) (e : fr.locals.ref = frameCell fault names w.made) : L.frames fr = none := by
          by_cases on : L.frames fr = none
          · exact on
          obtain ⟨σ, on⟩ := Option.ne_none_iff_exists'.1 on
          obtain ⟨_, i, lt, two, e'⟩ := h.2.2.1 fr σ on
          have := frameCell_apart apart fault h.2.2.2.2.1 two (e.symm.trans e'); omega
        refine ⟨no _ (at_ r as w), by simp [small, fn], by simp [small, fn], by simp [small, fn], h.1, h.2.1, fun fr σ on => ?_, h.2.2.2.1, Nat.le_succ_of_le h.2.2.2.2.1, h.2.2.2.2.2⟩
        by_cases e : fr = ((small fault names X).opened r as w).1
        · subst e
          rw [show (L.frame _ _).frames _ = _ from opened_same ..] at on
          cases on
          exact ⟨by rw [at_]; simp [small], w.made, Nat.lt_succ_self _, h.2.2.2.2.1, at_ r as w⟩
        · rw [show (L.frame _ _).frames _ = _ from opened_other _ _ e] at on
          obtain ⟨v, i, lt, two, q⟩ := h.2.2.1 fr σ on
          have ne : fr.locals.ref ≠ frameCell fault names w.made := fun e => by rw [no fr e] at on; cases on
          exact ⟨by simpa [small, ne] using v, i, Nat.lt_succ_of_lt lt, two, q⟩
      deep := fun _ _ h => h.2.1, limit := fun _ _ _ => rfl, deepen := fun _ _ _ h => ⟨h.1, rfl, h.2.2⟩, enter := fun _ _ _ _ _ _ _ h => h, leave := fun _ _ _ _ _ h => h, dropped := fun _ _ _ _ h => ⟨rfl, h⟩
      forget := fun L fr w h => ⟨h.1, h.2.1, fun g σ on => h.2.2.1 g σ (by by_cases e : g = fr <;> simp_all [closed]), h.2.2.2⟩
      var := fun L fr σ i w on _ h => congrFun (h.2.2.1 fr σ on).1 i
      glob := fun _ _ _ _ _ e _ => by simp [small, e], glob_keeps := fun _ _ _ _ h => h, built := fun _ _ _ _ _ e _ => by simp [small, e], built_keeps := fun _ _ _ _ h => h
      record := fun _ _ _ _ e _ => by simp [small, e], unopened := fun _ _ _ _ _ _ => rfl, calm := fun _ _ _ _ _ h => h.1, calm_keeps := fun _ _ _ _ _ h => h, let_go := fun _ _ _ _ _ h => h }
  · rw [show v = _ from h.1]; exact ⟨same.1.trans t.2.1.1, t.2.1.2.1, t.2.1.2.2.1, t.2.1.2.2.2.1, t.2.1.2.2.2.2.1, fun q => Bool.eq_false_iff.2 fun c => by have := h.2 c; rw [t.2.1.2.2.2.2.2 q] at this; cases this⟩
omit apart in
/-- **What the types of the primitives say is true of each machine** but the one where the write of the position is wrong. -/
theorem small_promises {fault : Fault} (right : fault ≠ .stray) : Any.Promises (small fault names X) := by
  have same (P : U → Prop) (w : Small) : Any.Stay (small fault names X) P w w := fun _ h => ⟨h, fun _ => rfl⟩
  exact {
    attending := same _, setPos := fun _ w => by show Any.Stay _ _ w (if fault = .stray then _ else w); rw [ite_eq_right right]; exact same _ w
    args := fun _ _ => same _, stackLow := same _, deepen := fun _ _ _ h => ⟨h, fun _ => rfl⟩
    opened := fun r a w d h => ⟨h, fun ne => by
      rw [small_cell] at ne
      show (if fault = .shared then w.lists.at (frameCell fault names w.made) a else w.lists) d = w.lists d
      split
      · exact Heap.at_other _ _ ne
      · rfl⟩
    enter := fun _ => same _, leave := fun _ => same _, dropped := fun _ => same _, look := fun _ _ => same _, hailed := same _, endNone := same _, rdList := fun _ _ _ => rfl
    wrote := fun c a w v h => by
      rw [show v = _ from h.1]; exact ⟨Heap.at_same .., fun d => ⟨rfl, fun ne => Heap.at_other _ _ ne⟩⟩
    push := fun _ r v w free short => ⟨_, ⟨short, rfl⟩, by constructor <;> simp [small, Heap.grow]⟩ }
/-- Where the variables of a frame have a cell of their own, `NewFrame`. -/
theorem small_frame (calm : Bool) {fault : Fault} (own : fault ≠ .shared) : Any.NewFrame (small fault names X) X (Small.told calm fault names) := fun L r fd as w _ _ _ h is => by
  rw [small_cell] at is
  obtain ⟨i, lt, e⟩ := h.2.2.2.1 _ is
  have two := h.2.2.2.2.1
  simp only [frameCell, own, false_and, ↓reduceIte] at e
  have := apart _ _ e; omega
omit apart in
/-- Where `append` is right, `Spares`: whatever the signals do. -/
theorem small_spares (calm : Bool) {fault : Fault} (right : fault ≠ .loud) : Any.Spares (small fault names X) X (Small.told calm fault names) Small.came := fun L r v w t is _ _ h p out => by
  obtain ⟨_, rfl⟩ := p
  have q : w.coming = false := Bool.eq_false_iff.2 fun c => out ⟨c, rfl⟩
  have o : w.owed r = false := (h.2.2.2 r is).1
  constructor <;> simp [small, q, o, right]
omit apart in
/-- Where no signal is on its way, `Undisturbed`: whatever `append` does. -/
theorem small_alone (fault : Fault) : Any.Undisturbed (small fault names X) X (Small.told true fault names) Small.came := fun L r v w t _ _ _ h _ out => by
  have := h.2.1.2.2.2.2.2 rfl; rw [out.1] at this; cases this

/-- **A world where the call may begin**, with the two lists; `coming`: a signal is on its way. -/
theorem small_start (calm : Bool) (fault : Fault) (coming : Bool) (ok : calm = true → coming = false) (a b : Array Value) (none_ : ∀ i, names i ≠ depth.ref ∧ names i ≠ curFrame.ref ∧ names i ≠ curPos.ref) :
    ∃ (s : Stock) (w : Small), s.isList (names 0) ∧ s.isList (names 1) ∧ s.lists (names 0) = a ∧ s.lists (names 1) = b ∧ w.coming = coming ∧ w.made = 2 ∧
      Any.Told (Any.Shelved (small fault names X) (Small.told calm fault names)) s (fun _ => none) 0 w := by
  have ne : names 1 ≠ names 0 := fun e => by have := apart _ _ e; omega
  let H : Heap := (Heap.at (fun _ => #[]) (names 1) b).at (names 0) a
  let s : Stock := { vars := Vars.of #[], lists := H, dicts := fun _ => [], isList := fun r => r = names 0 ∨ r = names 1, isDict := fun _ => False, excs := fun _ => none, left := 0 }
  refine ⟨s, ⟨H, fun _ => false, fun _ => Vars.of #[], 2, 0, false, coming, 0⟩, .inl rfl, .inr rfl, Heap.at_same .., (Heap.at_other _ _ ne).trans (Heap.at_same ..), rfl, rfl, fun _ => Dict.empty,
    ⟨fun r is => ?_, ⟨rfl, rfl, fun _ _ on => (nomatch on), fun r is => ?_, Nat.le_refl _, ok⟩, ⟨names 0, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ is => is.elim⟩
  · have : ∃ i, r = names i := is.elim (⟨0, ·⟩) (⟨1, ·⟩)
    obtain ⟨i, rfl⟩ := this
    exact ⟨(none_ i).1, (none_ i).2.1, (none_ i).2.2, fun fr on => (on rfl).elim⟩
  · rcases is with e | e
    · exact ⟨0, by simp, e⟩
    · exact ⟨1, by simp, e⟩

variable (none_ : ∀ i, names i ≠ depth.ref ∧ names i ≠ curFrame.ref ∧ names i ≠ curPos.ref)
include none_
/-- **All that the theorem supposes is true at once** of a machine that keeps what the types of the primitives say, whatever the facts `X` are (the function, its module, the limit); and there is a world where the call may begin, with the two lists that are asked for. So the form of these premises has no contradiction in it. `names`: cells without end.
It is not shown of `World`, and the machine is simpler: nothing is freed there and no cell is used again, every frame ends `.clean`, and the variables of a frame, the lists and the depth are kept apart. That a function with this body and a `len` can be among the facts is `call_together`. -/
theorem given_together (a b : Array Value) :
    let p := small .none names X; let A := Small.told true .none names
    (Any.Given p X A ∧ Any.NewFrame p X A ∧ Any.Spares p X A Small.came ∧ Any.Undisturbed p X A Small.came) ∧ Any.Promises p ∧
    ∃ (s : Stock) (w : Small), s.isList (names 0) ∧ s.isList (names 1) ∧ s.lists (names 0) = a ∧ s.lists (names 1) = b ∧ Any.Told (Any.Shelved p A) s (fun _ => none) 0 w :=
  let ⟨s, w, h0, h1, h2, h3, _, _, h⟩ := small_start apart X true .none false (fun _ => rfl) a b none_
  ⟨⟨small_given apart X true .none, small_frame apart X true nofun, small_spares X true nofun, small_alone X .none⟩, small_promises X nofun, s, w, h0, h1, h2, h3, h⟩

/-- **A machine where `append` itself raises the flag**: all the other premises are true, `Undisturbed` too, and `Spares` is false. -/
theorem loud_refused : let p := small .loud names X; let A := Small.told true .loud names
    Any.Given p X A ∧ Any.NewFrame p X A ∧ Any.Undisturbed p X A Small.came ∧ Any.Promises p ∧ ¬ Any.Spares p X A Small.came := by
  refine ⟨small_given apart X true .loud, small_frame apart X true nofun, small_alone X .loud, small_promises X nofun, fun h => ?_⟩
  obtain ⟨s, w, is, _, a, _, no, _, c, t, _⟩ := small_start apart X true .loud false (fun _ => rfl) #[] #[] none_
  have e : w.lists (names 0) = #[] := ((t.2.2.2 _ is).2).trans a
  have := (h (s.life c (fun _ => none) 0) (names 0) (.int 1) w _ is (.small rfl) (by show (s.lists (names 0)).size < _; rw [a]; simp) t ⟨by rw [e]; simp, rfl⟩ fun q => by have c : w.coming = true := q.1; rw [no] at c; cases c).1
  simp [small, t.2.1.1] at this
/-- **A machine where a signal comes during the `append`**: all the other premises are true, `Spares` too, and `Undisturbed` is false. So the two are not one. -/
theorem signal_refused : let p := small .none names X; let A := Small.told false .none names
    Any.Given p X A ∧ Any.NewFrame p X A ∧ Any.Spares p X A Small.came ∧ Any.Promises p ∧ ¬ Any.Undisturbed p X A Small.came := by
  refine ⟨small_given apart X false .none, small_frame apart X false nofun, small_spares X false nofun, small_promises X nofun, fun h => ?_⟩
  obtain ⟨s, w, is, _, a, _, yes, _, c, t, _⟩ := small_start apart X false .none true nofun #[] #[] none_
  have e : w.lists (names 0) = #[] := ((t.2.2.2 _ is).2).trans a
  exact h (s.life c (fun _ => none) 0) (names 0) (.int 1) w _ is (.small rfl) (by show (s.lists (names 0)).size < _; rw [a]; simp) t ⟨by rw [e]; simp, rfl⟩ ⟨yes, rfl⟩
/-- **A machine where the first frame has its variables in the cell of a list that is told**: all the other premises are true, and `NewFrame` is false; and it is needed: once the function is called, that list does not read as it is told any more. -/
theorem shared_refused {f : U} {fd : FuncData} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3) : let p := small .shared names X; let A := Small.told true .shared names
    Any.Given p X A ∧ Any.Spares p X A Small.came ∧ Any.Undisturbed p X A Small.came ∧ Any.Promises p ∧ ¬ Any.NewFrame p X A ∧
    ∃ (s : Stock) (w : Small), s.isList (names 0) ∧ Any.Told (Any.Shelved p A) s (fun _ => none) 0 w ∧ p.content (names 0) (p.opened f #[.int 1, .int 2, .int 3] w).2 ≠ s.lists (names 0) := by
  have small3 : ∀ (l d : U → Prop), ∀ v ∈ #[Value.int 1, .int 2, .int 3], X.quiet l d v := fun l d v m => by
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> exact .small rfl
  obtain ⟨s, w, is, _, a, _, _, made, told⟩ := small_start apart X true .shared false (fun _ => rfl) #[] #[] none_
  refine ⟨small_given apart X true .shared, small_spares X true nofun, small_alone X .shared, small_promises X nofun, fun h => ?_, s, w, is, told, ?_⟩
  · obtain ⟨c, t, _⟩ := told
    exact h (s.life c (fun _ => none) 0) f fd #[.int 1, .int 2, .int 3] w fn usual (small3 _ _) t.2.1 (by rw [small_cell, made]; simpa [frameCell] using is)
  · rw [a]; simp [small, frameCell, made, Heap.at]

omit none_ apart in
/-- What `append_and_count_shelved` asks of the program and of the call, besides its laws: the function with this body, `len` found from its module, the limit, the lists, the room in the first. -/
def Called (X : Facts) (s : Stock) (d : Nat) (f xs ys : U) (fd : FuncData) (app lenN : Nm) : Prop :=
  X.funcs f = some fd ∧ Usual fd.code.info 3 ∧ fd.code.info.slotNames.size = 3 ∧ d < X.limit ∧ s.isList xs ∧ s.isList ys ∧ (s.lists xs).size < 0x20000 ∧ app.h = appendH ∧ X.Len fd.globals fd.builtins lenN ∧
  ∃ (p1 p2 p3 p4 p5 p6 p7 : Nat) (na nb nx : String) (l : Array Nat) (q : Bool), fd.code.body = .mk #[.expr (.meth p1 p2 (.loc 0 na p3) app #[.loc 2 nx p4]), .ret (.call p5 (.glob lenN p6) #[.loc 1 nb p7])] l q
/-- **The whole start of one call, on one machine and in one world**: the laws and the three named premises, what the types say, **and the program**: a function with this very body, a `len` that its module does not hide, the limit, the two lists that are asked for. `given_together` left the program out. -/
theorem call_together (app : Nm) (name : app.h = appendH) (a b : Array Value) (short : a.size < 0x20000) :
    ∃ (X : Facts) (f : U) (fd : FuncData) (s : Stock) (w : Small),
      let p := small .none names X; let A := Small.told true .none names
      (Any.Given p X A ∧ Any.NewFrame p X A ∧ Any.Spares p X A Small.came ∧ Any.Undisturbed p X A Small.came) ∧ Any.Promises p ∧
      Called X s 0 f (names 0) (names 1) fd app (.plain "len") ∧ s.lists (names 0) = a ∧ s.lists (names 1) = b ∧ Any.Told (Any.Shelved p A) s (fun _ => none) 0 w := by
  classical
  let info : CodeInfo := { (Classical.ofNonempty : CodeInfo) with simple := true, kind := .plain, useNs := false, coded := false, tracer := false, npos := 3, slotNames := #["xs", "ys", "x"] }
  let code : Code := .mk info (.pure (.mk #[.expr (.meth 0 0 (.loc 0 "xs" 0) app #[.loc 2 "x" 0]), .ret (.call 0 (.glob (.plain "len") 0) #[.loc 1 "ys" 0])] #[] false)) .none
  let fd : FuncData := { (Classical.ofNonempty : FuncData) with code, globals := names 3, builtins := names 4 }
  let record : NFn := { (Classical.ofNonempty : NFn) with one := some (lenOne fun _ _ => pure Value.none) }
  let X : Facts := { funcs := fun u => if u = names 5 then some fd else none, names := fun d _ => if d = names 4 then some (.bi "len" 0 (names 6)) else some .unbound
                     records := fun _ => some record, classes := fun _ => none, props := fun _ => none, limit := 1000, mild := fun _ => False, tame := fun _ => False }
  have ne : names 3 ≠ names 4 := fun e => by have := apart _ _ e; omega
  obtain ⟨g, h, s, w, h0, h1, h2, h3, t⟩ := given_together apart X none_ a b
  exact ⟨X, names 5, fd, s, w, g, h, ⟨ite_eq_left rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, by show 0 < 1000; decide, h0, h1, by rw [h2]; exact short, name,
    ⟨"len", names 6, record, _, .inr ⟨ite_eq_right ne, ite_eq_left rfl⟩, rfl, rfl⟩, ⟨0, 0, 0, 0, 0, 0, 0, "xs", "ys", "x", #[], false, rfl⟩⟩, h2, h3, t⟩

omit none_ apart in
/-- The machine `small .none`, and one answer more, which no cell holds: **is the stack low?** `append` makes it change; the cells and the flag are as they have to be. -/
noncomputable def answering (names : Nat → U) (X : Facts) : CallPrims (Small × Bool) :=
  let q := small .none names X
  let on {α : Type} (f : Step Small α) : Step (Small × Bool) α := fun w => ((f w.1).1, (f w.1).2, w.2)
  let un (f : Small → Small) : Small × Bool → Small × Bool := fun w => (f w.1, w.2)
  { attending := on q.attending, tracing := on q.tracing, frameObj := fun f => on (q.frameObj f), setPos := fun n => un (q.setPos n), args := fun f n => on (q.args f n)
    stackLow := fun w => (w.2, w)
    usual := fun r a => on (q.usual r a), opened := fun r a => on (q.opened r a), deep := on q.deep, limit := on q.limit, deepen := fun d => un (q.deepen d), enter := fun f => un (q.enter f)
    leave := fun f => un (q.leave f), dropped := fun f => on (q.dropped f), get := fun f i => on (q.get f i), look := fun d n => on (q.look d n), rdFn := fun r => on (q.rdFn r)
    listOpen := on q.listOpen, hailed := on q.hailed, endNone := un q.endNone, rdList := fun r => on (q.rdList r)
    push := fun r v w t => q.push r v w.1 t.1 ∧ t.2 = true
    content := fun r w => q.content r w.1, due := fun r w => q.due r w.1, wrote := fun c a w v => q.wrote c a w.1 v.1 }
/-- **A machine for `Follows` alone**: after the `append` the stack is said to be low. All the other premises are true, `Spares`, `Undisturbed` and `NewFrame` too, and what the types say; the write is what `append` has to write, **no other cell changed, the flag is as it was**: only `Follows` is
false. And it is needed: what is told of the lists does not hold in the world after (`room`), whatever is said of them. So `Follows` is no consequence of the write, and is more than "no other cell changes". -/
theorem answer_refused : let p := answering names X; let A := fun L (w : Small × Bool) => Small.told true .none names L w.1 ∧ w.2 = false; let Out := fun (w t : Small × Bool) => Small.came w.1 t.1
    (Any.CallLaws p X A ∧ (∀ c a w, p.due c w = false → a.size ≤ 0x20000 → ∃ v, p.wrote c a w v)) ∧ Any.NewFrame p X A ∧ Any.Spares p X A Out ∧ Any.Undisturbed p X A Out ∧ Any.Promises p ∧
    ∃ (L : Life) (r : U) (v : Value) (w t : Small × Bool), L.isList r ∧ X.quiet L.isList L.isDict v ∧ (L.lists r).size < 0x20000 ∧ Any.Shelved p A L w ∧ p.push r v w t ∧ p.wrote r ((L.lists r).push v) w t ∧
      (∀ d, d ≠ r → p.content d t = p.content d w) ∧ Any.FlagStays p w t ∧ ∀ M, ¬ A M t := by
  have g := small_given apart X true .none
  have l := g.laws
  have s := small_promises X (names := names) (fault := .none) nofun
  refine ⟨⟨?_, fun c a w d h => let ⟨v, q⟩ := g.memory c a w.1 d h; ⟨(v, w.2), q⟩⟩, fun L r fd as w f u q h => small_frame apart X true (fault := .none) nofun L r fd as w.1 f u q h.1,
    fun L r v w t a b c h q o => small_spares X true (fault := .none) nofun L r v w.1 t.1 a b c ⟨h.1, h.2.1.1, h.2.2⟩ q.1 o, fun L r v w t a b c h q => small_alone X .none L r v w.1 t.1 a b c ⟨h.1, h.2.1.1, h.2.2⟩ q.1, ?_, ?_⟩
  · exact {
      quiet := fun L w h => l.quiet L w.1 h.1, quiet_keeps := fun L w h => ⟨l.quiet_keeps L w.1 h.1, h.2⟩, untraced := fun L w h => l.untraced L w.1 h.1, plain := fun L f w o h => l.plain L f w.1 o h.1, pos := fun L n w h => ⟨l.pos L n w.1 h.1, h.2⟩
      empty := fun L f n w o h => l.empty L f n w.1 o h.1, empty_keeps := fun L f n o w h => ⟨l.empty_keeps L f n o w.1 h.1, h.2⟩, room := fun _ _ _ h => h.2, room_keeps := fun _ _ _ h => h
      usual := fun L r fd as w a b h => l.usual L r fd as w.1 a b h.1
      opens := fun L r fd as w a b c h => let ⟨x1, x2, x3, x4, x5⟩ := l.opens L r fd as w.1 a b c h.1; ⟨x1, x2, x3, x4, x5, h.2⟩
      deep := fun L w h => l.deep L w.1 h.1, limit := fun L w h => l.limit L w.1 h.1, deepen := fun L d w h => ⟨l.deepen L d w.1 h.1, h.2⟩, enter := fun L f a b c d w h => ⟨l.enter L f a b c d w.1 h.1, h.2⟩
      leave := fun L f a b w h => ⟨l.leave L f a b w.1 h.1, h.2⟩, dropped := fun L f w a h => ⟨(l.dropped L f w.1 a h.1).1, (l.dropped L f w.1 a h.1).2, h.2⟩, forget := fun L f w h => ⟨l.forget L f w.1 h.1, h.2⟩
      var := fun L f σ i w a b h => l.var L f σ i w.1 a b h.1, glob := fun L f n v w a h => l.glob L f n v w.1 a h.1, glob_keeps := fun L f n w h => ⟨l.glob_keeps L f n w.1 h.1, h.2⟩
      built := fun L f n v w a h => l.built L f n v w.1 a h.1, built_keeps := fun L f n w h => ⟨l.built_keeps L f n w.1 h.1, h.2⟩, record := fun L r f w a h => l.record L r f w.1 a h.1
      unopened := fun L r w a b h => l.unopened L r w.1 a b h.1, calm := fun L r w a b h => l.calm L r w.1 a b h.1, calm_keeps := fun L r a b w h => ⟨l.calm_keeps L r a b w.1 h.1, h.2⟩
      let_go := fun L r a b w h => ⟨l.let_go L r a b w.1 h.1, h.2⟩ }
  · exact {
      attending := fun w => s.attending w.1, setPos := fun n w => s.setPos n w.1, args := fun f n w => s.args f n w.1, stackLow := fun _ _ h => ⟨h, fun _ => rfl⟩, opened := fun r a w => s.opened r a w.1, deepen := fun d w => s.deepen d w.1
      enter := fun f w => s.enter f w.1, leave := fun f w => s.leave f w.1, dropped := fun f w => s.dropped f w.1, look := fun d n w => s.look d n w.1, hailed := fun w => s.hailed w.1, endNone := fun w => s.endNone w.1
      rdList := fun _ _ _ => rfl, wrote := fun c a w v h => s.wrote c a w.1 v.1 h
      push := fun _ r v w d h => let ⟨t, q, o⟩ := s.push g.memory r v w.1 d h; ⟨(t, true), ⟨q, rfl⟩, o⟩ }
  · obtain ⟨c, w, is, _, a, _, _, _, j, t, _⟩ := small_start apart X true .none false (fun _ => rfl) #[] #[] none_
    have e : w.lists (names 0) = #[] := ((t.2.2.2 _ is).2).trans a
    have size : ((c.life j (fun _ => none) 0).lists (names 0)).size < 0x20000 := by show (c.lists (names 0)).size < _; rw [a]; simp
    have at_ : (small .none names X).content (names 0) w = (c.life j (fun _ => none) 0).lists (names 0) := (t.2.2.2 _ is).2
    obtain ⟨u, q, o⟩ := s.push g.memory (names 0) (.int 1) w (t.2.2.2 _ is).1 (by rw [at_]; exact size)
    rw [at_] at o
    have alone := small_alone X .none _ _ _ w u is (.small rfl) size t q
    exact ⟨_, names 0, .int 1, (w, false), (u, true), is, .small rfl, size, ⟨t.1, ⟨t.2.1, rfl⟩, t.2.2⟩, ⟨q, rfl⟩, o, fun d ne => ((s.wrote _ _ _ _ o).2 d).2 ne, small_spares X true (fault := .none) nofun _ _ (.int 1) w u is (.small rfl) size t q alone, fun _ h => nomatch h.2⟩
end
/-- info: 'LeanPython.VM.Kernel.Model.given_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms given_together
/-- info: 'LeanPython.VM.Kernel.Model.loud_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loud_refused
/-- info: 'LeanPython.VM.Kernel.Model.signal_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signal_refused
/-- info: 'LeanPython.VM.Kernel.Model.shared_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shared_refused
/-- info: 'LeanPython.VM.Kernel.Model.call_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_together
/-- info: 'LeanPython.VM.Kernel.Model.answer_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms answer_refused
end Model
end LeanPython.VM.Kernel
