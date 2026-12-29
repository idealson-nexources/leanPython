/- What the interpreter does around an exception, from the reads and the writes of cells that it is made of: `caughtAt`, `setContext`, `toExc`, `enterHandler`, `leaveHandler`, the end of a frame, and the
shape of the dicts that a display begins with. `Any.Ground` has the laws of these primitives; the fields of `Any.Runtime` that `Any.Core` has not are theorems of them (`runtime_of`). After
`KernelRuntime.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelRuntime
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

/-- The primitives around an exception, as steps of a world. -/
structure Base (W : Type) where
  /-- `Cell.get`. -/
  read : {α : Type} → [Nonempty α] → Cell α → W → W
  watching : Step W Bool
  back : Option Frame → W → W
  /-- `dropFrame`: what is left of the frame. -/
  dropped : Frame → Step W Ended
  handling : Value → W → W
  seen : Bool → W → W
  mark : Frame → Nat → W → W
  key : W → W
  guard : USize → W → W
  revived : USize → W → W
  parked : W → W
  gen : U → (GenState → GenState) → W → W
  ref : WeakData → W → W
  refs : (Std.HashMap USize (Array U) → Std.HashMap USize (Array U)) → W → W
  entry : TbData → W → W
  new : ExcData → W → W
  exc : U → (ExcData → ExcData) → W → W
  same : Value → Value → W → W
  holds : Value → W → W
  cut : Value → Value → Value → Bool → W → W
  sub : Value → Value → Step W Bool
  keys : Array Value → Array Value → W → W
  text : String → String → W → W
  shapes : (Array Dict → Array Dict) → W → W

/-- `contextOf` of an exception, `None` of anything else: what `setContext` follows. -/
def nextContext (v : Value) : BaseIO Value := do if let .exc r := v.prim then return contextOf (← rdExc r) else return .none

noncomputable def base : Base World where
  read c := after c.get
  watching := act Mon.watching.get
  back f := after (curFrame.set f)
  dropped fr := act (dropFrame fr)
  handling e := after (curExc.set e)
  seen b := after (tbDone.set b)
  mark fr p := after (markPos fr p)
  key := after newKey
  guard k := after (mkGuard k)
  revived a := after (revive a)
  parked := after (do (← otherFrames.get))
  gen r f := after ((r.ref GenState).modify f)
  ref w := after (mkU w)
  refs f := after (weakTab.modify f)
  entry t := after (mkU t)
  new x := after (mkU x)
  exc r f := after (modExc r f)
  same a b := after (a.is b)
  holds e := after (heldHere e)
  cut e o slow step := after (setContext.cut e nextContext o slow step)
  sub a b := act (isSubclassRaw a b)
  keys a b := after (sameArr a b)
  text a b := after (sameStr a b)
  shapes f := after (Dict.shapes.modify f)

/-- **The laws of the primitives** besides `Core`: each speaks of one read or one write. `L.Apart ve e`: the cells of the exception `e` are no list and no dict that is told. -/
structure Any.Ground {W : Type} (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (b : Base W) (X : Facts) (T : Dict → Prop)
    (Easy : Value → Prop) (A : Life → W → Prop) : Prop extends Any.Core m k i learn share X T Easy A where
  /-- A read of a cell changes nothing that is told. -/
  read : ∀ (L : Life) {α : Type} [Nonempty α] (c : Cell α), Stays (A L) (b.read c)
  quiet : ∀ (L : Life) w, A L w → (m.attending w).1 = false
  untraced : ∀ (L : Life) w, A L w → (m.tracing w).1 = false
  unwatched : ∀ (L : Life) w, A L w → (b.watching w).1 = false
  -- cells of the interpreter that nothing told speaks of
  pos : ∀ (L : Life) p, Stays (A L) (m.setPos p)
  back : ∀ (L : Life) f, Stays (A L) (b.back f)
  handling : ∀ (L : Life) e, Stays (A L) (b.handling e)
  seen : ∀ (L : Life) t, Stays (A L) (b.seen t)
  waits : ∀ (L : Life) e, Stays (A L) (m.mem.wait e)
  taken_keeps : ∀ (L : Life), Stays (A L) (Step.next m.mem.take)
  other : ∀ (L : Life), Stays (A L) m.traceErr.next
  /-- What `Dict.finish` writes for the next display. Not any `f`: `begin_` takes what is there. -/
  shape : ∀ (L : Life) i d, T d → d.common = true → Stays (A L) (b.shapes (·.set! i d.keysOnly))
  -- the end of a frame
  look : ∀ (L : Life) fr, Stays (A L) (m.frameObj fr).next
  leave : ∀ (L : Life) fr, Stays (A L) (m.leave fr)
  dropped : ∀ (L : Life) fr w, L.frames fr = none → A L w → (b.dropped fr w).1 = .clean ∧ A L (b.dropped fr w).2
  -- an exception and its traceback
  mark : ∀ (L : Life) fr p, Stays (A L) (b.mark fr p)
  -- the frame of a generator is kept with a weak reference to it, for which the generator gets a guard
  key : ∀ (L : Life), Stays (A L) b.key
  guard : ∀ (L : Life) k, Stays (A L) (b.guard k)
  revived : ∀ (L : Life) a, Stays (A L) (b.revived a)
  /-- What `otherFrames` holds is run: it reads the frames of the threads that wait. -/
  parked : ∀ (L : Life), Stays (A L) b.parked
  /-- The cell of a generator is no list and no dict: a fact of the types, which `U` does not say. -/
  gen : ∀ (L : Life) r f, Stays (A L) (b.gen r f)
  ref : ∀ (L : Life) w, Stays (A L) (b.ref w)
  refs : ∀ (L : Life) f, Stays (A L) (b.refs f)
  entry : ∀ (L : Life) t, Stays (A L) (b.entry t)
  exc_write : ∀ (L : Life) x f, ¬(L.isList x ∨ L.isDict x) → (∀ d, (f d).args = d.args) → Stays (A L) (b.exc x f)
  is_keeps : ∀ (L : Life) x y, Stays (A L) (b.same x y)
  holds_one : ∀ (L : Life) e, Stays (A L) (b.holds e)
  cut : ∀ (L : Life) ve e o slow step, X.mild ve → L.Apart ve e → Stays (A L) (b.cut e o slow step)
  sub : ∀ (L : Life) ve w, X.mild ve → A L w → (b.sub (.cls ve) baseExcT w).1 = true
  sub_keeps : ∀ (L : Life) x y, Stays (A L) (b.sub x y).next
  let_go : ∀ (L : Life) ve e, X.mild ve → L.New ve e → Stays (A L) (k.letGo e)
  exc_aside : ∀ (L : Life) (x : ExcData), Stays (A L) (b.new x)
  -- the bundles of a cell and of an instance, but for what is proved here: `nextIs`
  dicts : ∀ (L : Life) r, L.isDict r → Laws m.mem r T (fun _ => True) Easy fun e => A (L.cell r e)
  adds : (∀ (L : Life) e h s, Stays (A L) (k.next e h s).next) → ∀ (L : Life) c d p ci, X.classes c = some ci → ci.Simple → L.isDict d → Adds m (i c d p) (learn c d) (share d) d ci.free T (fun _ => True) Easy fun e => A (L.cell d e)
  -- the displays of dicts
  begin_ : ∀ (L : Life) h n w, A L w → T (k.begin_ h n w).1
  more_keeps : ∀ (L : Life) v, Stays (A L) (k.more v)
  held_keeps : ∀ (L : Life) v, Stays (A L) (k.held v)
  keys_keeps : ∀ (L : Life) x y, Stays (A L) (b.keys x y)
  text_keeps : ∀ (L : Life) x y, Stays (A L) (b.text x y)
  fill : ∀ (L : Life) d s (h : Plain s) v w, A L w → T d → Keyed (pairs d) → place d (.str s (h := h)) = none → (k.next d (hashStr s) s w).1 = true → v ≠ .unbound → d.vals.size < 0x10000 → T (d.fill v)
  odd : ∀ (L : Life) d v, T d → Keyed (pairs d) → plain v = true → m.mem.find d (hashOf v) v = Dict.unsure → ∀ w, A L w → ∃ t, k.find d v w = some (place d v, t) ∧ A L t

/-- The laws, of the interpreter. -/
abbrev Ground (X : Facts) (T : Dict → Prop) (Easy : Value → Prop) (A : Life → World → Prop) : Prop :=
  Any.Ground python shop instanceOf (fun c d => act (learn c d)) (fun d => after (Dict.shareIn d)) base X T Easy A

-- ------------------------------------------------------------
-- A program of the interpreter, step by step
-- ------------------------------------------------------------

section
variable {α β : Type} {P : World → Prop}
theorem Keeps.pure (a : α) : Keeps P (pure a) := fun _ h => h
theorem Keeps.bind {x : BaseIO α} {f : α → BaseIO β} (one : Keeps P x) (more : ∀ a, Keeps P (f a)) : Keeps P (x >>= f) := fun w h => more _ _ (one w h)
/-- Where the value is known. -/
theorem Keeps.bind_is {x : BaseIO α} {f : α → BaseIO β} {a : α} (one : Keeps P x) (val : ∀ w, P w → (x w).val = a) (more : Keeps P (f a)) : Keeps P (x >>= f) := fun w h => by
  have := more _ (one w h); rw [← val w h] at this; exact this
theorem Leads.bind {Q R : World → Prop} {x : BaseIO α} {f : α → BaseIO β} (one : Leads P x Q) (more : ∀ a, Leads Q (f a) R) : Leads P (x >>= f) R := fun w h => more _ _ (one w h)
theorem Leads.ite {Q : World → Prop} {c : Prop} [Decidable c] {x y : BaseIO α} (one : Leads P x Q) (two : Leads P y Q) : Leads P (if c then x else y) Q := by split <;> assumption
/-- What keeps the first world, then what leads to the second. -/
theorem Leads.past {Q : World → Prop} {x : BaseIO α} {f : α → BaseIO β} (one : Keeps P x) (more : ∀ a, Leads P (f a) Q) : Leads P (x >>= f) Q := fun w h => more _ _ (one w h)
theorem Keeps.forIn {γ : Type} (l : List γ) {f : γ → β → BaseIO (ForInStep β)} (each : ∀ x b, Keeps P (f x b)) (b : β) : Keeps P (forIn l b f) := by
  induction l generalizing b with
  | nil => exact .pure _
  | cons x l ih =>
    rw [List.forIn_cons]
    refine .bind (each x b) fun r => ?_
    cases r with
    | done b => exact .pure _
    | yield b => exact ih b
/-- `x` ends by a value, and leaves `P`. -/
def Safe (P : World → Prop) (x : M α) : Prop := ∀ w, P w → ∃ a t, view x w = .ok a t ∧ P t
theorem Safe.pure (a : α) : Safe P (Pure.pure a) := fun w h => ⟨a, w, view_pure a w, h⟩
theorem Safe.lift {x : BaseIO α} (k : Keeps P x) : Safe P (liftM x) := fun w h => ⟨_, _, view_lift x w, k w h⟩
theorem Safe.bind {x : M α} {f : α → M β} (one : Safe P x) (more : ∀ a, Safe P (f a)) : Safe P (x >>= f) := fun w h => by
  obtain ⟨a, t, run, h⟩ := one w h
  obtain ⟨b, u, go, h⟩ := more a t h
  exact ⟨b, u, by simp only [view_bind, run, End.next]; exact go, h⟩
unseal Res M in
theorem Safe.toBaseIO {x : M α} (s : Safe P x) : Keeps P x.toBaseIO := fun w h => by
  obtain ⟨a, t, run, h⟩ := s w h
  have e : (x.toBaseIO w).state = (fun r : Out α => ((if h : Res.isErr (α := α) r.val then (do return .error (← takeErr)) else return .ok (Res.get r.val h) : BaseIO (Except Value α)) r.state).state) (raw x w) := by
    with_unfolding_all rfl
  have o : (raw x w : Out α) = ⟨some (some a), t⟩ := by
    unfold view at run
    revert run
    obtain ⟨_ | _ | v, u⟩ := (raw x w : Out α) <;> intro run <;> simp [Out.view] at run
    rw [run.1, run.2]
  show P (x.toBaseIO w).state
  rw [e, o]; exact h
theorem Keeps.ite {c : Prop} [Decidable c] {x y : BaseIO α} (one : Keeps P x) (two : Keeps P y) : Keeps P (if c then x else y) := by split <;> assumption
end

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (L : Life)
include G

theorem ground_get {α : Type} [Nonempty α] (c : Cell α) : Keeps (A L) c.get := G.read L c

theorem ground_held (key : USize) : Keeps (A L) (weakHeld key) := by
  unfold weakHeld
  refine .bind (G.read L _) fun _ => ?_
  extract_lets
  rw [← Array.forIn_toList]
  refine .bind (.forIn _ (fun x b => ?_) _) fun _ => .pure _
  dsimp only
  split
  · exact .pure _
  · exact .ite (.pure _) (.bind (G.read L _) fun _ => .ite (.pure _) (.pure _))
theorem ground_addWeak (key : USize) (r : U) : Keeps (A L) (addWeak key r) := by
  unfold addWeak
  exact .bind (G.read L _) fun _ => .ite (.bind (ground_held G L _) fun _ => G.refs L _) (G.refs L _)
theorem ground_guard (k : Nat) (r : U) : Safe (A L) (guardKey (.gen k r) true) := by
  unfold guardKey dictShared
  refine .bind (.lift (.pure _)) fun _ => ?_
  dsimp only
  refine .bind (.lift (G.read L _)) fun _ => .lift ?_
  split
  · exact .pure _
  · exact .bind (.bind (G.key L) fun _ => G.guard L _) fun _ => .bind (G.gen L r _) fun _ => .pure _
theorem ground_weak (k : Nat) (r : U) : Safe (A L) (ownWeak (.gen k r)) := by
  unfold ownWeak weakOf
  refine .bind (.bind (ground_guard G L k r) fun _ => .pure _) fun w => .bind (.lift (G.ref L _)) fun _ => ?_
  dsimp only
  split
  · exact .bind (.lift (ground_addWeak G L _ _)) fun _ => .pure _
  · exact .pure _
/-- **`looseFrame`**: the generator that a frame knows gets a weak reference. Which generator it is, `find`, a `partial` search among the frames that run, says; whichever it is, the rest stays. -/
theorem ground_loose (fr : Frame) : Keeps (A L) (looseFrame fr) := by
  have weak (k : Nat) (r : U) (x : U → Frame) (y : Value → Frame) : Keeps (A L) (do match ← (ownWeak (.gen k r)).toBaseIO with | .ok w => return x w | .error e => return y e : BaseIO Frame) := by
    exact .bind (ground_weak G L k r).toBaseIO fun o => by cases o <;> exact .pure _
  unfold looseFrame
  dsimp only
  split
  · rename_i k r e
    rw [e]; exact weak k r _ _
  · refine .bind (G.read L _) fun _ => ?_
    have found (o : Option Nat) : Keeps (A L) (match o with
        | some a => do
          match ← (ownWeak (.gen (match fr.code.info.kind with | .coro => 1 | .agen => 2 | _ => 0) (← revive a.toUSize))).toBaseIO with
          | .ok w => return { fr with gen := .weak w }
          | .error _ => return { fr with gen := .none, back := none }
        | _ => return { fr with gen := .none, back := none } : BaseIO Frame) := by
      cases o with
      | none => exact .pure _
      | some a => exact .bind (G.revived L _) fun _ => weak _ _ _ _
    exact .ite (fun w h => found _ _ (G.parked L w h)) (found _)
  · exact .pure _
/-- A frame that is kept for a traceback: `looseFrame` for that of a generator; else the frame itself. -/
theorem ground_kept (fr : Frame) : Keeps (A L) (keptFrame fr) := by
  have caller (c : Option Frame) : Keeps (A L) (keptCaller c) := by
    unfold keptCaller
    split
    · split
      · exact .bind (ground_loose G L _) fun _ => .pure _
      · exact .pure _
    · exact .pure _
  unfold keptFrame
  exact .ite (.bind (ground_loose G L _) fun _ => .pure _) (.ite (.bind (caller _) fun _ => .pure _) (.pure _))

variable (more : 0 < L.left)
include more
/-- An instance is one object, its attributes. -/
theorem ground_attrs (c : U) : Leads (A L) (newAttrsOf c) (A (L.less 1)) := by
  unfold newAttrsOf
  refine .bind (fun w h => G.tick L w more h) fun _ => ?_
  exact Keeps.bind (G.read _ _) fun _ => .bind (x := mkCell _) (G.aside _ _) fun _ => .pure _
theorem ground_newAttrs : Leads (A L) newAttrs (A (L.less 1)) := by
  unfold newAttrs
  exact .bind (fun w h => G.tick L w more h) fun _ => G.aside _ _
theorem ground_obj (c x : Value) : Leads (A L) (mkObj c x) (A (L.less 1)) := by
  unfold mkObj
  split
  · exact .bind (ground_attrs G L more _) fun _ => Keeps.pure _
  · exact .bind (ground_newAttrs G L more) fun _ => Keeps.pure _

/-- **`caughtAt`**: the frame and the position in the traceback of the exception, and the exception that was handled in its context, change nothing that is told: neither its arguments nor another
exception, nor a variable of the frame, whose position stands beyond them. **The traceback is one object**, or none after a `finally` that raises again: `less` says one for both. -/
theorem ground_caught (fr : Frame) {ve : U} {e : Value} (is : L.Apart ve e) : Leads (A L) (caughtAt fr e) (A (L.less 1)) := by
  obtain ⟨a, x, rfl, -, nx⟩ := is
  unfold caughtAt
  refine .past (G.read L _) fun _ => .ite (.past (G.seen L _) fun _ => fun w h => G.less L 1 w h) ?_
  simp only [Value.prim]
  refine .past (G.read L _) fun _ => .past (G.read L _) fun _ => .past (G.mark L _ _) fun _ => .past (G.read L _) fun _ => .past (G.is_keeps L _ _) fun _ => ?_
  refine .past (ground_kept G L _) fun _ => .past (G.entry L _) fun _ => .bind (ground_obj G L more _ _) fun _ => Keeps.bind (G.exc_write _ x _ nx fun _ => rfl) fun _ => ?_
  refine .bind_is (G.untraced_keeps _) (G.untraced _) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact .pure _
omit more
/-- **`setContext`**: the same, but for `cut`, and no object is made. -/
theorem ground_linked {ve : U} {e : Value} (mild : X.mild ve) (is : L.Apart ve e) (c : Value) : Keeps (A L) (setContext e c) := by
  have cut := fun o s b => G.cut L ve e o s b mild is
  obtain ⟨a, x, rfl, -, nx⟩ := is
  have write (f : ExcData → ExcData) (h : ∀ d, (f d).args = d.args) : Keeps (A L) (modExc x f) := G.exc_write L x f nx h
  unfold setContext
  refine .ite (.pure _) (.bind (G.is_keeps L _ _) fun _ => .ite (.pure _) ?_)
  dsimp only [Value.prim]
  exact .bind (G.holds_one L _) fun _ => .ite (.bind (cut _ _ _) fun _ => write _ fun _ => rfl) (write _ fun _ => rfl)
/-- **`toExc`** of an exception is this exception. -/
theorem ground_is_exc {ve : U} {e : Value} (mild : X.mild ve) (is : L.Apart ve e) : Does (A L) (toExc e) e (A L) := by
  obtain ⟨a, x, rfl, -, -⟩ := is
  unfold toExc
  refine does_bind (does_read (fun w h => G.sub L ve w mild h) (G.sub_keeps L _ _)) ?_
  simp only [↓reduceIte]
  exact does_pure _
theorem ground_enter (e : Value) : Keeps (A L) (enterHandler e) := by
  unfold enterHandler
  refine .bind_is (G.quiet_keeps L) (G.quiet L) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact .bind (G.read L _) fun _ => .bind (G.handling L _) fun _ => .bind (G.read L _) fun _ => .bind (G.is_keeps L _ _) fun _ => .ite (.pure _) (.pure _)
theorem ground_leave (saved : Value) : Keeps (A L) (leaveHandler saved) := by
  unfold leaveHandler
  refine .bind_is (G.quiet_keeps L) (G.quiet L) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · exact .bind (G.read L _) fun _ => G.handling L _
  · exact G.handling L _
theorem ground_go : Keeps (A L) goOn := by
  unfold goOn
  refine .bind_is (G.read L _) (G.unwatched L) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact .pure _
theorem ground_leaves (fr : Frame) (no : L.frames fr = none) : Leaves fr (A L) where
  look := G.look L fr
  pos := G.pos L _
  leave := G.leave L fr
  drop := by
    unfold endFrame
    refine .bind_is (fun w h => (G.dropped L fr w no h).2) (fun w h => (G.dropped L fr w no h).1) ?_
    exact .pure _
  back := G.back L _
  go := ground_go G L
  other := G.other L
  wait := G.waits L
/-- What passes on through a `finally`. -/
theorem ground_passes (more : 0 < L.left) (fr : Frame) {ve : U} {e : Value} (mild : X.mild ve) (new : L.New ve e) : Passes fr e (A L) (A (L.less 1)) where
  take := G.taken_keeps L
  caught := ground_caught G L more fr new.apart
  wait := G.waits _ _
  enter := ground_enter G _ _
  leave := ground_leave G _
  let_go := G.let_go _ _ _ mild new
  mark := G.mark _ fr
  done := G.seen _ true
theorem ground_begin (h : UInt64) (n : Nat) : Keeps (A L) (Dict.begin h n) := by
  unfold Dict.begin; exact .bind (G.read L _) fun _ => .pure _
theorem ground_finish (d : Dict) (h : UInt64) (n : Nat) (right : T d) : Keeps (A L) (Dict.finish d h n) := by
  unfold Dict.finish
  refine .bind (G.read L _) fun _ => .bind (G.keys_keeps L _ _) fun _ => ?_
  split
  · rename_i c
    simp only [Bool.and_eq_true] at c
    exact G.shape L _ d right c.2
  · exact .pure _
theorem ground_next (d : Dict) (h : UInt64) (s : String) : Keeps (A L) (d.nextIs h s) := by
  unfold Dict.nextIs
  dsimp only
  split
  · split
    · exact .bind (G.text_keeps L _ _) fun _ => .ite (.pure _) (.pure _)
    · exact .pure _
  · exact .pure _
/-- **`mkExc`**: a new exception, as the `KeyError` of `d[k]`, changes nothing that is told, and is one object. -/
theorem ground_make (more : 0 < L.left) (c : Value) (args : Array Value) : Leads (A L) (mkExc c args) (A (L.less 1)) := by
  have made (f : Dict) : Leads (A L) (mkExcF c args f) (A (L.less 1)) := by
    unfold mkExcF
    exact .bind (ground_newAttrs G L more) fun _ => Keeps.bind (G.exc_aside _ _) fun _ => .pure _
  unfold mkExc
  split
  · exact .past (G.read L _) fun _ => made _
  · exact made _
end

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A)
include G
/-- **The laws of `Any.Runtime`, from those of the primitives.** -/
theorem runtime_of : Runtime X T Easy A where
  toCore := G.toCore
  dicts := G.dicts
  adds := G.adds fun L e h s => ground_next G L e h s
  leaves L fr no := leaves_iff.1 (ground_leaves G L fr no)
  thrown L fr := fun w h => ground_go G L _ (G.back L _ _ (G.pos L _ w h))
  shows L := {
    tables := G.tables
    begin_ := G.begin_ L
    begin_keeps := ground_begin G L
    finish_keeps := ground_finish G L
    more_keeps := G.more_keeps L
    held_keeps := G.held_keeps L
    next_keeps := ground_next G L
    fill := fun d s h v w a t ke p q is _ small => G.fill L d s h v w a t ke p q is small
    odd := G.odd L }
  unwinds L fr _ _ more _ is := ⟨G.taken_keeps L, ground_caught G L more fr is⟩
  linked L _ _ c mild is := ground_linked G L mild is c
  is_exc L _ _ w mild is h := by
    obtain ⟨t, run, h⟩ := ground_is_exc G L mild is w h
    exact ⟨t, by rw [← got_iff] at run; simp only [python]; exact run, h⟩
  handles L fr _ _ more mild new := ⟨⟨G.taken_keeps L, ground_caught G L more fr new.apart⟩, ground_enter G _ _, ground_leave G _, G.let_go _ _ _ mild new⟩
end

namespace Model
/-- The primitives of the machine `running`: nothing told is in the cells that they touch. -/
def idle : Base Store where
  read _ := id
  watching w := (false, w)
  back _ := id
  dropped _ w := (.clean, w)
  handling _ := id
  seen _ := id
  mark _ _ := id
  key := id
  guard _ := id
  revived _ := id
  parked := id
  gen _ _ := id
  ref _ := id
  refs _ := id
  entry _ := id
  new _ := id
  exc _ _ := id
  same _ _ := id
  holds _ := id
  cut _ _ _ _ := id
  sub _ _ w := (true, w)
  keys _ _ := id
  text _ _ := id
  shapes _ := id

/-- **All the laws of `Ground` hold together**, whatever the facts are. -/
theorem ground (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) :
    Any.Ground (running X names ve args) (makes X names) (member X) (fun _ _ w => (false, w)) (fun _ => id) idle X Right Easy (Tells names) :=
  let R := runtime names apart X ve args
  { R.toCore with
    read := fun _ _ _ _ _ h => h, quiet := fun L w h => decide_eq_false (by have := h.1.2.2.2; omega), untraced := fun _ _ _ => rfl, unwatched := fun _ _ _ => rfl
    pos := fun _ _ _ h => h, back := fun _ _ _ h => h, handling := fun _ _ _ h => h, seen := fun _ _ _ h => h, waits := fun _ _ _ h => h, taken_keeps := fun _ _ h => h, other := fun _ _ h => h
    shape := fun _ _ _ _ _ _ h => h, look := fun _ _ _ h => h, leave := fun _ _ _ h => h, dropped := fun _ _ _ _ h => ⟨rfl, h⟩
    mark := fun _ _ _ _ h => h, key := fun _ _ h => h, guard := fun _ _ _ h => h, revived := fun _ _ _ h => h, parked := fun _ _ h => h
    gen := fun _ _ _ _ h => h, ref := fun _ _ _ h => h, refs := fun _ _ _ h => h, entry := fun _ _ _ h => h, exc_write := fun _ _ _ _ _ _ h => h, is_keeps := fun _ _ _ _ h => h, holds_one := fun _ _ _ h => h
    cut := fun _ _ _ _ _ _ _ _ _ h => h, sub := fun _ _ _ _ _ => rfl, sub_keeps := fun _ _ _ _ h => h, let_go := fun _ _ _ _ _ _ h => h, exc_aside := fun _ _ _ h => h, dicts := R.dicts, adds := fun _ => R.adds
    begin_ := fun L => (R.shows L).begin_, more_keeps := fun _ _ _ h => h, held_keeps := fun _ _ _ h => h, keys_keeps := fun _ _ _ _ h => h, text_keeps := fun _ _ _ _ h => h
    fill := fun L d s h v w a t ke p q is small => (R.shows L).fill d s h v w a t ke p q is trivial small, odd := fun L => (R.shows L).odd }
end Model
end LeanPython.VM.Kernel
