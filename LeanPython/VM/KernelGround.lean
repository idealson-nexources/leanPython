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
  /-- `genOuter`: what `enterHandler` compares with. -/
  outer : Step W Value
  seen : Bool → W → W
  mark : Frame → Nat → W → W
  /-- What the cell of an exception holds. -/
  data : U → Step W ExcData
  /-- The object of a traceback: the frame, the position, the traceback that it is put before. -/
  trace : Frame → Nat → Value → Step W Value
  /-- A new cell with what it holds of an exception. -/
  new : ExcData → Step W U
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
  outer := act genOuter.get
  seen b := after (tbDone.set b)
  mark fr p := after (markPos fr p)
  data r := act (rdExc r)
  trace fr p t := act (do mkObj tracebackT (.opq (← mkU ({ frame := fr, pos := p, next := t } : TbData))))
  new x := act (mkU x)
  exc r f := after (modExc r f)
  same a b := after (a.is b)
  holds e := after (heldHere e)
  cut e o slow step := after (setContext.cut e nextContext o slow step)
  sub a b := act (isSubclassRaw a b)
  keys a b := after (sameArr a b)
  text a b := after (sameStr a b)
  shapes f := after (Dict.shapes.modify f)

/-- The values that an exception may be given for its traceback and its context: `None`, an exception that is told, and those whose end is told to run no code. -/
def Life.Ends (X : Facts) (L : Life) (v : Value) : Prop := L.Saved X v ∨ L.safe v

/-- **The laws of the primitives** besides `Core`: each speaks of one read or one write, and what is let go of by a write is told, or is what stood there and was let in by such a law. -/
structure Any.Ground {W : Type} (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (b : Base W) (X : Facts) (T : Dict → Prop)
    (Easy : Value → Prop) (A : Life → W → Prop) : Prop extends Any.Core m k i learn share X T Easy A where
  /-- A read of a cell changes nothing that is told. -/
  read : ∀ (L : Life) {α : Type} [Nonempty α] (c : Cell α), Stays (A L) (b.read c)
  quiet : ∀ (L : Life) w, A L w → (m.attending w).1 = false
  untraced : ∀ (L : Life) w, A L w → (m.tracing w).1 = false
  unwatched : ∀ (L : Life) w, A L w → (b.watching w).1 = false
  -- cells of the interpreter that nothing told speaks of
  pos : ∀ (L : Life) p, Stays (A L) (m.setPos p)
  back : ∀ (L : Life) fr, L.frames fr ≠ none → L.now = none → Stays (A L) (b.back fr.back)
  /-- Not any value: the one that was handled is let go of when the next one is written. -/
  handling : ∀ (L : Life) v w, L.Saved X v → A L w → A (L.catch_ v) (b.handling v w)
  /-- No generator that handles an exception is around this run. -/
  outer : ∀ (L : Life) w, A L w → (b.outer w).1 = .none
  outer_keeps : ∀ (L : Life), Stays (A L) b.outer.next
  seen : ∀ (L : Life) t, Stays (A L) (b.seen t)
  /-- **`pendErr` holds nothing in the worlds that are told** (`Hands.clear`): the write alone leaves them, the write and the reading that takes it lead back. -/
  waits : ∀ (L : Life) e, Carries m (A L) e
  other : ∀ (L : Life), Stays (A L) m.traceErr.next
  /-- What `Dict.finish` writes for the next display. Not any `f`: `begin_` takes what is there. -/
  shape : ∀ (L : Life) i d, T d → d.common = true → Stays (A L) (b.shapes (·.set! i d.keysOnly))
  -- the end of a frame
  look : ∀ (L : Life) fr, Stays (A L) (m.frameObj fr).next
  leave : ∀ (L : Life) fr, L.frames fr ≠ none → L.now = none → Stays (A L) (m.leave fr)
  /-- **Of a frame that is told**: its variables end with it, unless something else holds it. What is told of them stays true: nobody reads them after that who does not hold the frame. -/
  dropped : ∀ (L : Life) fr w, L.frames fr ≠ none → A L w → (b.dropped fr w).1 = .clean ∧ A L (b.dropped fr w).2
  -- an exception and its traceback
  settled : ∀ (L : Life) fr w, L.frames fr ≠ none → A L w → Settled fr
  mark : ∀ (L : Life) fr p, L.frames fr ≠ none → Stays (A L) (b.mark fr p)
  data : ∀ (L : Life) x w, L.excs x ≠ none → A L w → A (L.save fun v => v = (b.data x w).1.tb ∨ v = contextOf (b.data x w).1) (b.data x w).2
  trace : ∀ (L : Life) fr p t w, L.frames fr ≠ none → 0 < L.left → L.Ends X t → A L w → A ((L.less 1).save (· = (b.trace fr p t w).1)) (b.trace fr p t w).2
  unsave : ∀ (L : Life) p w, A (L.save p) w → A L w
  exc_traced : ∀ (L : Life) x t c, L.excs x ≠ none → L.Ends X t → L.Ends X c → Stays (A L) (b.exc x fun d => { d with tb := t, context := c })
  exc_linked : ∀ (L : Life) x c, L.excs x ≠ none → L.Ends X c → Stays (A L) (b.exc x fun d => { d with context := c })
  is_keeps : ∀ (L : Life) x y, Stays (A L) (b.same x y)
  holds_one : ∀ (L : Life) e, Stays (A L) (b.holds e)
  /-- The chain of contexts is followed from its beginning, with the second walker there too: from elsewhere this walk may have no end. -/
  cut : ∀ (L : Life) ve e, X.mild ve → L.Met ve e → Stays (A L) (b.cut e L.handled L.handled false)
  sub : ∀ (L : Life) ve w, X.mild ve → A L w → (b.sub (.cls ve) baseExcT w).1 = true
  sub_keeps : ∀ (L : Life) x y, Stays (A L) (b.sub x y).next
  let_go : ∀ (L : Life) ve e, X.mild ve → L.Met ve e → Stays (A L) (k.letGo e)
  exc_aside : ∀ (L : Life) (x : ExcData), Stays (A L) (b.new x).next
  /-- **The cell of an exception that the interpreter raises**, whose attributes (`errno`, `code`…) are made of its arguments by `excInitFields`, `n` being the name of its class: a new one, which holds the arguments. `Core.exc_` says it of
  the one that `__new__` makes, without these attributes. -/
  raise_new : ∀ (L : Life) n a w, A L w → ¬L.isLive (b.new { args := a, fields := excInitFields n a } w).1
  raise_ : ∀ (L : Life) n a w, A L w → (∀ v ∈ a, X.quiet L.isList L.isDict v) → A (L.exc (b.new { args := a, fields := excInitFields n a } w).1 a) (b.new { args := a, fields := excInitFields n a } w).2
  /-- What the cell of an exception that is told holds: the arguments that are told. -/
  args_ : ∀ (L : Life) x a w, L.excs x = some a → A L w → (b.data x w).1.args = a
  /-- **The end of a value that is told, wherever it stood** (`letEnd`): what a write in a dict or `del` let go of. It runs no code, and what else is told stays: somebody else holds it, or nobody can read it any more. -/
  ends : ∀ (L : Life) v, X.quiet L.isList L.isDict v → Stays (A L) (m.mem.letGo v)
  /-- A table without keys is right. -/
  empty : T .empty
  -- the bundles of a cell and of an instance, but for what is proved here: `nextIs`
  dicts : ∀ (L : Life) r, L.isDict r → Laws m.mem r (X.good T L.isList L.isDict) (X.quiet L.isList L.isDict) Easy fun e => A (L.cell r e)
  adds : (∀ (L : Life) e h s, Stays (A L) (k.next e h s).next) → ∀ (L : Life) c d p ci, X.classes c = some ci → ci.Simple → L.isDict d → Adds m (i c d p) (learn c d) (share d) d ci.free (X.good T L.isList L.isDict) (X.quiet L.isList L.isDict) Easy fun e => A (L.cell d e)
  -- the displays of dicts
  begin_ : ∀ (L : Life) h n w, A L w → X.good T L.isList L.isDict (k.begin_ h n w).1
  more_keeps : ∀ (L : Life) v, Stays (A L) (k.more v)
  held_keeps : ∀ (L : Life) v, Stays (A L) (k.held v)
  keys_keeps : ∀ (L : Life) x y, Stays (A L) (b.keys x y)
  text_keeps : ∀ (L : Life) x y, Stays (A L) (b.text x y)
  fill : ∀ (L : Life) d s (h : Plain s) v w, A L w → X.good T L.isList L.isDict d → Keyed (pairs d) → place d (.str s (h := h)) = none → (k.next d (hashStr s) s w).1 = true → v ≠ .unbound → X.quiet L.isList L.isDict v → d.vals.size < 0x10000 →
    X.good T L.isList L.isDict (d.fill v)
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
/-- Where what comes after depends on the value and on the world that gave it. -/
theorem Leads.bind_at {Q : α → World → Prop} {R : World → Prop} {x : BaseIO α} {f : α → BaseIO β} (one : ∀ w, P w → Q (x w).val (after x w)) (more : ∀ a, Leads (Q a) (f a) R) : Leads P (x >>= f) R :=
  fun w h => more _ _ (one w h)
/-- The same steps, two of them taken together. -/
theorem Leads.join {γ : Type} {Q : World → Prop} {x : BaseIO α} {f : α → BaseIO β} {g : β → BaseIO γ} (h : Leads P ((x >>= f) >>= g) Q) : Leads P (x >>= fun a => f a >>= g) Q := h
theorem Leads.ite {Q : World → Prop} {c : Prop} [Decidable c] {x y : BaseIO α} (one : Leads P x Q) (two : Leads P y Q) : Leads P (if c then x else y) Q := by split <;> assumption
/-- `x` leads from each world of `P` to a value and a world of `Q`. -/
def Gives (P : World → Prop) (x : BaseIO α) (Q : α → World → Prop) : Prop := ∀ w, P w → Q (x w).val (after x w)
theorem Gives.bind_is {x : BaseIO α} {f : α → BaseIO β} {Q : β → World → Prop} {a : α} (one : Keeps P x) (val : ∀ w, P w → (x w).val = a) (more : Gives P (f a) Q) : Gives P (x >>= f) Q := fun w h => by
  have := more _ (one w h); rw [← val w h] at this; exact this
theorem Gives.bind {x : BaseIO α} {f : α → BaseIO β} {R : World → Prop} {Q : β → World → Prop} (one : Leads P x R) (more : ∀ a, Gives R (f a) Q) : Gives P (x >>= f) Q := fun w h => more _ _ (one w h)
theorem Gives.is {x : BaseIO α} {f : α → BaseIO β} {Q : β → World → Prop} (keeps : Keeps P x) (more : ∀ w a, (x w).val = a → P (after x w) → Q (f a (after x w)).val (after (f a) (after x w))) : Gives P (x >>= f) Q :=
  fun w h => more w _ rfl (keeps w h)
theorem Gives.leads {x : BaseIO α} {Q : World → Prop} (g : Gives P x fun _ => Q) : Leads P x Q := g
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

omit G in
/-- **`keptFrame`** of a frame that is told is this frame: neither it nor its caller is that of a generator that runs. -/
theorem kept_same {fr : Frame} (settled : Settled fr) : keptFrame fr = pure fr := by
  obtain ⟨one, two⟩ := settled
  unfold keptFrame
  refine (ite_eq_right fun h => Bool.noConfusion (h.symm.trans one)).trans ?_
  exact ite_eq_right fun h => Bool.noConfusion (h.symm.trans two)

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
theorem ground_caught (fr : Frame) (on : L.frames fr ≠ none) {ve : U} {e : Value} (is : L.Met ve e) : Leads (A L) (caughtAt fr e) (A (L.less 1)) := by
  intro w0 h0
  have settled := G.settled L fr w0 on h0
  revert w0 h0
  show Leads (A L) (caughtAt fr e) (A (L.less 1))
  obtain ⟨a, x, rfl, -, told⟩ := is
  unfold caughtAt
  refine .past (G.read L _) fun _ => .ite (.past (G.seen L _) fun _ => fun w h => G.less L 1 w h) ?_
  simp only [Value.prim]
  refine .bind_at (Q := fun d => A (L.save fun v => v = d.tb ∨ v = contextOf d)) (fun w h => G.data L x w told h) fun d => ?_
  let L1 := L.save fun v => v = d.tb ∨ v = contextOf d
  have handled := G.handled L1
  refine .past (G.read L1 _) fun pos => .past (G.mark L1 _ _ on) fun _ => ?_
  refine .bind_at (Q := fun c w => c = L.handled ∧ A L1 w) (fun w h => ⟨handled w h, G.read L1 _ w h⟩) fun c => ?_
  intro w ⟨is, h⟩
  subst is
  have saved : L.Saved X L.handled := G.saved L1 w h
  revert w h
  show Leads (A L1) _ _
  refine .past (G.is_keeps L1 _ _) fun same => ?_
  rw [kept_same settled]
  refine .bind_at (Q := fun v w => v = fr ∧ A L1 w) (fun w h => ⟨rfl, h⟩) fun own' => ?_
  rintro w ⟨rfl, h⟩
  revert w h
  show Leads (A L1) _ _
  refine .join (f := fun u => mkObj tracebackT (.opq u)) ?_
  refine .bind_at (Q := fun tb => A ((L1.less 1).save (· = tb))) (fun w h => G.trace L1 _ pos d.tb w on more (.inr (.inr (.inl rfl))) h) fun tb => ?_
  let L2 := (L1.less 1).save (· = tb)
  refine .past (P := A L2) (G.exc_traced L2 x tb _ told (.inr (.inr rfl)) ?_) fun _ => ?_
  · have ends (c : Prop) [Decidable c] : L2.Ends X (if c then L.handled else contextOf d) := by
      split
      · exact .inl saved
      · exact .inr (.inl (.inr (.inr rfl)))
    exact ends _
  · refine fun w h => G.unsave (L.less 1) _ _ (G.unsave (L1.less 1) (· = tb) _ (?_ : A L2 _))
    revert w h
    show Keeps (A L2) _
    refine .bind_is (G.untraced_keeps L2) (G.untraced L2) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .pure _
omit more
/-- **`setContext`** of the exception that is handled: the same, but for `cut`, and no object is made. -/
theorem ground_linked {ve : U} {e : Value} (mild : X.mild ve) (is : L.Met ve e) : Keeps (A L) (setContext e L.handled) := by
  intro w0 h0
  have saved : L.Ends X L.handled := .inl (G.saved L w0 h0)
  revert w0 h0
  show Keeps (A L) (setContext e L.handled)
  have cut := G.cut L ve e mild is
  obtain ⟨a, x, rfl, -, told⟩ := is
  have write := G.exc_linked L x L.handled told saved
  unfold setContext
  refine .ite (.pure _) (.bind (G.is_keeps L _ _) fun _ => .ite (.pure _) ?_)
  dsimp only [Value.prim]
  exact .bind (G.holds_one L _) fun _ => .ite (.bind cut fun _ => write) write
/-- **`toExc`** of an exception is this exception. -/
theorem ground_is_exc {ve : U} {e : Value} (mild : X.mild ve) (is : L.Met ve e) : Does (A L) (toExc e) e (A L) := by
  obtain ⟨a, x, rfl, -, -⟩ := is
  unfold toExc
  refine does_bind (does_read (fun w h => G.sub L ve w mild h) (G.sub_keeps L _ _)) ?_
  simp only [↓reduceIte]
  exact does_pure _
omit G in
/-- **Only `None` is `None`**: proved of the code of `is`, whatever its primitives in C answer. Of two exceptions it is not so: `is` compares the attributes alone, and says nothing of the class or of the cell of the exception. -/
theorem is_none {v : Value} {w : World} (yes : (v.is .none w).val = true) : v = .none := by
  have one (r : { r : Bool // r = true → OneObject v .none }) (t : r.1 = true) : v = .none := (r.2 t).elim id fun ⟨_, _, n⟩ => nomatch n
  exact one (v.isSame .none w).val yes
/-- **`enterHandler`**: the exception is handled from here on, and what was handled before is given back, or `unbound` in its place where nothing was. -/
theorem ground_enter {ve : U} {e : Value} (mild : X.mild ve) (is : L.Met ve e) (w : World) (h : A L w) :
    A (L.catch_ e) (after (enterHandler e) w) ∧ ((enterHandler e w).val = L.handled ∨ (enterHandler e w).val = .unbound ∧ L.handled = .none) := by
  have all : Gives (A L) (enterHandler e) fun v u => A (L.catch_ e) u ∧ (v = L.handled ∨ v = .unbound ∧ L.handled = .none) := by
    unfold enterHandler
    refine .bind_is (G.quiet_keeps L) (G.quiet L) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine .bind_is (G.read L _) (fun w h => G.handled L w h) ?_
    refine .bind (R := A (L.catch_ e)) (fun w h => G.handling L e w (.inr ⟨ve, mild, is⟩) h) fun _ => ?_
    refine .bind_is (G.read _ _) (fun w h => G.outer _ w h) ?_
    refine .is (G.is_keeps _ _ _) fun w b yes h => ?_
    cases b with
    | true => exact ⟨h, .inr ⟨rfl, is_none yes⟩⟩
    | false => exact ⟨h, .inl rfl⟩
  exact all w h
theorem ground_leave {M : Life} {e s : Value} (saved : M.Saved X M.handled) (is : s = M.handled ∨ s = .unbound ∧ M.handled = .none) : Leads (A (M.catch_ e)) (leaveHandler s) (A M) := by
  have put : Leads (A (M.catch_ e)) (curExc.set M.handled) (A M) := fun w h => G.handling (M.catch_ e) M.handled w saved h
  refine Gives.leads ?_
  unfold leaveHandler
  refine .bind_is (G.quiet_keeps _) (G.quiet _) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases is with rfl | ⟨rfl, o⟩
  · split
    · next z => rcases saved with y | ⟨_, _, _, _, y, _⟩ <;> rw [y] at z <;> cases z
    · exact put
  · exact .bind_is (G.read _ _) (fun w h => (G.outer _ w h).trans o.symm) put
theorem ground_go : Keeps (A L) goOn := by
  unfold goOn
  refine .bind_is (G.read L _) (G.unwatched L) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact .pure _
theorem ground_leaves (fr : Frame) (on : L.frames fr ≠ none) (now : L.now = none) : Leaves fr (A L) where
  look := G.look L fr
  pos := G.pos L _
  leave := G.leave L fr on now
  drop := by
    unfold endFrame
    refine .bind_is (fun w h => (G.dropped L fr w on h).2) (fun w h => (G.dropped L fr w on h).1) ?_
    exact .pure _
  back := G.back L fr on now
  go := ground_go G L
  other := G.other L
  wait := G.waits L
/-- What a clause does with an exception that is told, and what passes on through a `finally`. -/
theorem ground_handles (more : 0 < L.left) (fr : Frame) (on : L.frames fr ≠ none) {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) : Handles fr e (A L) (A (L.less 1)) (A ((L.less 1).catch_ e)) where
  caught := ground_caught G L more fr on met
  enter w h := (ground_enter G (L.less 1) mild met w h).1
  leave w h := ground_leave G (G.saved _ w h) (ground_enter G (L.less 1) mild met w h).2
  let_go := G.let_go (L.less 1) _ _ mild met
theorem ground_passes (more : 0 < L.left) (fr : Frame) (on : L.frames fr ≠ none) {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) : Passes fr e (A L) (A (L.less 1)) (A ((L.less 1).catch_ e)) where
  toHandles := ground_handles G L more fr on mild met
  wait := G.waits _ _
  mark p := G.mark (L.less 1) fr p on
  done := G.seen _ true
theorem ground_drops (M : Life) {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) (under_ : L.Under M) : Drops e (A L) (A M) (A (M.catch_ e)) where
  leave w h := by
    have e := (ground_enter G L mild met w h).2
    rw [under_.2.2] at e
    exact ground_leave G (under_.2.2 ▸ (G.saved L w h).under under_.1 under_.2.1) e
  let_go := G.let_go M _ _ mild (met.under under_.1 under_.2.1)
theorem ground_begin (h : UInt64) (n : Nat) : Keeps (A L) (Dict.begin h n) := by
  unfold Dict.begin; exact .bind (G.read L _) fun _ => .pure _
theorem ground_finish (d : Dict) (h : UInt64) (n : Nat) (right : X.good T L.isList L.isDict d) : Keeps (A L) (Dict.finish d h n) := by
  unfold Dict.finish
  refine .bind (G.read L _) fun _ => .bind (G.keys_keeps L _ _) fun _ => ?_
  split
  · rename_i c
    simp only [Bool.and_eq_true] at c
    exact G.shape L _ d right.1 c.2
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

/-- **What tells that a name of the module still gives what it gave**: a program in Lean that stands for a function of Python asks it before it begins (`docs/resume.md`). `code r` reads the code object of the function `r`.
Of `is` they say that one object is itself, of three kinds of objects that `Facts` tells of, and nothing of two objects, nor of other values: a number is not always itself. -/
structure Any.Stands {W : Type} (m : Machine W Frame U) (code : U → Step W Value) (X : Facts) (A : Life → W → Prop) : Prop where
  code_is : ∀ (L : Life) r fd w, X.funcs r = some fd → A L w → (code r w).1 = fd.code.self
  code_keeps : ∀ (L : Life) r, Stays (A L) (code r).next
  func_same : ∀ (L : Life) r w, X.funcs r ≠ none → A L w → (m.is (.func r) (.func r) w).1 = true
  built_same : ∀ (L : Life) tag r w, X.records r ≠ none → A L w → (m.is (.bi tag 0 r) (.bi tag 0 r) w).1 = true
  code_same : ∀ (L : Life) r fd c a p w, X.funcs r = some fd → fd.code.self = .obj c a p → A L w → (m.is fd.code.self fd.code.self w).1 = true
/-- The laws, of the interpreter. -/
abbrev Stands (X : Facts) (A : Life → World → Prop) : Prop := Any.Stands python (fun r => act (do return (← rdFunc r).code.self)) X A

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A)
include G
/-- **The laws of `Any.Runtime`, from those of the primitives.** -/
theorem runtime_of : Runtime X T Easy A where
  toCore := G.toCore
  dicts := G.dicts
  adds := G.adds fun L e h s => ground_next G L e h s
  leaves L fr on now := leaves_iff.1 (ground_leaves G L fr on now)
  thrown L fr on now := fun w h => ground_go G L _ (G.back L fr on now _ (G.pos L _ w h))
  shows L := {
    tables := G.tables _ _
    begin_ := G.begin_ L
    begin_keeps := ground_begin G L
    finish_keeps := ground_finish G L
    more_keeps := G.more_keeps L
    held_keeps := G.held_keeps L
    next_keeps := ground_next G L
    fill := G.fill L
    odd := fun d v t => G.odd L d v t.1 }
  unwinds L fr _ _ on more _ met := ⟨ground_caught G L more fr on met⟩
  linked L _ _ mild met := ground_linked G L mild met
  is_exc L _ _ w mild is h := by
    obtain ⟨t, run, h⟩ := ground_is_exc G L mild is w h
    exact ⟨t, by rw [← got_iff] at run; simp only [python]; exact run, h⟩
  handles L fr _ _ on more mild met := handles_iff.1 (ground_handles G L more fr on mild met)
  drops L M _ _ mild met under_ := drops_iff.1 (ground_drops G L M mild met under_)
end

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G
omit G in
theorem has_empty {c : U → Dict} (o : ∀ u, s.isDict u → Any.Has (c u) (s.dicts u)) (r : U) : ∀ u, s.isDict u ∨ u = r → Any.Has (under c r .empty u) (under s.dicts r [] u) := fun u hu => by
  by_cases q : u = r
  · have p : pairs Dict.empty = [] := by simp [pairs, zipped, Dict.empty]
    rw [q, under_same, under_same]; exact ⟨cols_empty.1, by rw [p]; exact keyed_nil, p⟩
  · rw [under_other _ _ q, under_other _ _ q]; exact o u (hu.resolve_right q)
/-- **What `mkExc` makes**: a new exception, told with its arguments; what lived is as it was. -/
theorem told_make (more : 0 < s.left) (ve : U) {args : Array Value} (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (w : World) (h : Any.Told A s F d w) :
    Thrown (fun s => Any.Told A s F d) s ve args (mkExc (.cls ve) args w).val (after (mkExc (.cls ve) args) w) := by
  obtain ⟨c, a, o⟩ := h
  have a1 := G.tick _ _ more (G.read _ (ve.ref ClassData) w a)
  have right : X.good T s.isList s.isDict .empty := ⟨G.empty, by simp [Dict.empty], by simp [Dict.empty]⟩
  have new := G.dict_new ((s.less 1).life c F d) .empty _ a1 right
  have a2 := G.dict_ ((s.less 1).life c F d) .empty _ a1 right
  have new' := G.raise_new _ (rdCls ve w).val.name args _ a2
  have a3 := G.raise_ _ (rdCls ve w).val.name args _ a2 fun v m => (fits v m).mono (fun _ q => q) fun _ => .inl
  exact ⟨_, _, rfl, new, fun q => new' (q.elim .inl fun q => q.elim (fun q => .inr (.inl (.inl q))) fun q => .inr (.inr q)), ⟨w, c, a, o⟩, _, a3, has_empty o _⟩
/-- **An exception that the interpreter raises itself**, of a class that `excT` finds. -/
theorem told_throw {α : Type} (more : 0 < s.left) (ve : U) {args : Array Value} (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) :
    Raised (Any.Told A s F d) (do throw (← mkExc (.cls ve) args) : M α) fun e t => Thrown (fun s => Any.Told A s F d) s ve args e t := by
  intro w h
  obtain ⟨a, x, is, na, nx, old, c, t, o⟩ := told_make G more ve fits w h
  refine ⟨after (pendErr.set (mkExc (.cls ve) args w).val) (after (mkExc (.cls ve) args) w), by simp only [view_bind, view_lift, End.next, view_throw], ?_⟩
  have e : raised (after (pendErr.set (mkExc (.cls ve) args w).val) (after (mkExc (.cls ve) args) w)) = (mkExc (.cls ve) args w).val := G.taken _ _
  exact ⟨a, x, e.trans is, na, nx, old, c, G.waits _ _ _ t, o⟩
/-- What the program reads of an exception that is told (`e.args`): the arguments that are told. -/
theorem told_args {ve a x : U} {args : Array Value} (is : s.excs x = some args) (w : World) (h : Any.Told A s F d w) :
    (excArgs (.obj (.cls ve) a (.exc x)) w).val = args ∧ Any.Told A s F d (after (excArgs (.obj (.cls ve) a (.exc x))) w) := by
  obtain ⟨c, h, o⟩ := h
  exact ⟨G.args_ (s.life c F d) x args w is h, c, G.read _ (x.ref ExcData) w h, o⟩
/-- The end of a value that is told. -/
theorem told_ends {v : Value} (q : X.quiet s.isList s.isDict v) : Keeps (Any.Told A s F d) (letEnd v) := fun w ⟨c, h, o⟩ => ⟨c, G.ends _ v q w h, o⟩
/-- **The laws of a dict that is told, where any value that is told may be let go of**: a list, a dict, not only a number or a text. -/
theorem told_dicts {r : U} (is : s.isDict r) : Dicts r (X.good T s.isList s.isDict) (X.quiet s.isList s.isDict) (X.quiet s.isList s.isDict) (Any.Raw A s F d r) :=
  (dicts_iff ..).2 (let R := runtime_of G; { Any.raw_dicts R is with let_go := fun _ v q w ⟨c, h, o⟩ => ⟨c, G.ends _ v q w h, o⟩, easy := .small rfl })
/-- **`d[k]` for a key that is not there**: a new `KeyError` whose argument is the key; the dict is as before. -/
theorem told_misses {ve r : U} {k : Value} (key_ : excT "KeyError" = .cls ve) (more : 0 < s.left) (is : s.isDict r) (pk : plain k = true) (new : k ∉ keys (s.dicts r)) :
    Raised (Any.Told A s F d) (getitem (.dict r) k) fun e t => Thrown (fun s => Any.Told A s F d) s ve #[k] e t := by
  have same : Any.Told A s F d = Kept (Any.Raw A s F d r) (s.dicts r) := by rw [Any.kept_raw is, Any.under_self]
  intro w h
  rw [same] at h
  obtain ⟨t, one, kt⟩ := kept_look (told_dicts G is) pk w h
  rw [(look_none h.keyed pk).2 new] at one
  rw [← same] at kt
  obtain ⟨u, run, new⟩ := told_throw (α := Value) G more ve (args := #[k]) (fun v m => by rw [Array.mem_singleton.1 m]; exact .small (light_plain pk)) t kt
  have e : (keyError k : M Value) = (do throw (← mkExc (.cls ve) #[k])) := by unfold keyError; rw [key_]
  exact ⟨u, by rw [getitem_eq, view_bind, one]; simp only [End.next]; rw [e]; exact run, new⟩
end

namespace Model
/-- The primitives of the machine `running`. Its exceptions have no traceback and no context: nothing told is in the cells that the writes of these touch. A frame ends, and an exception is no longer handled, as there. -/
noncomputable def idle (X : Facts) (names : Nat → U) (ve : U) (args : Array Value) : Base Store where
  read _ := id
  watching w := (false, w)
  back _ := id
  dropped fr w := (.clean, (running X names ve args).drop fr w)
  handling e w := { w.ends X (· = w.handled) with handled := e }
  outer w := (.none, w)
  seen _ := id
  mark _ _ := id
  data x w := ({ args := (w.excs x).getD #[] }, w)
  trace _ _ _ w := (.none, w)
  new x w := makes X names |>.cellE x.args w
  exc _ _ := id
  same _ _ := id
  holds _ := id
  cut _ _ _ _ := id
  sub _ _ w := (true, w)
  keys _ _ := id
  text _ _ := id
  shapes _ := id

/-- A cell of an exception of which nothing is told, whatever it holds. -/
theorem aside_exc (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (a : Array Value) (L : Life) : Stays (Tells X names L) ((makes X names).cellE a).next := fun w h => by
  have free : ¬L.isLive (names w.made) := fun q => by obtain ⟨i, lt, e⟩ := h.1.2.2.1 _ q; have := apart _ _ e; omega
  have n1 : ¬L.isList (names w.made) := fun q => free (.inl q)
  have n2 : ¬L.isDict (names w.made) := fun q => free (.inr (.inl q))
  have n3 : L.excs (names w.made) = none := Classical.not_not.1 fun q => free (.inr (.inr q))
  refine ⟨⟨h.1.1, h.1.2.1, fun u q => ?_, h.1.2.2.2.1, fun u b is => ?_⟩, ?_⟩
  · obtain ⟨i, lt, e⟩ := h.1.2.2.1 u q; exact ⟨i, Nat.lt_succ_of_lt lt, e⟩
  · have ne : u ≠ names w.made := fun e => by rw [e, n3] at is; cases is
    exact (under_other _ _ ne).trans (h.1.2.2.2.2 u b is)
  · exact h.2.more apart rfl rfl rfl rfl (Nat.lt_succ_self _) (fun u ne => ⟨rfl, rfl, under_other _ _ ne⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 n1⟩)
      (fun u => ⟨.inl, fun q => q.elim id fun q => absurd q.1 n2⟩) (fun u => ⟨.inl, fun q => q.elim id fun q => absurd n3 q.1⟩) (fun q => absurd q n1) (fun q => absurd q n2) (fun q => absurd n3 q) rfl rfl

/-- **All the laws of `Ground` hold together**, whatever the facts are. No generator runs there. -/
theorem ground (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) :
    Any.Ground (running X names ve args) (makes X names) (member X) (fun _ _ w => (false, w)) (fun _ => id) (idle X names ve args) X Right (light · = true) (Tells X names) :=
  let R := runtime names apart X ve args
  have ends (L : Life) (fr : Frame) (o : L.frames fr ≠ none) (w) (h : Tells X names L w)  := by
    obtain ⟨σ, is⟩ := Option.ne_none_iff_exists'.1 o
    show Tells X names L (w.ends X fun v => ∃ i, v = w.vars fr i)
    rw [Store.ends_none (by rintro _ ⟨i, rfl⟩; rw [(h.1.2.1 fr σ is).1]; exact (h.2.var is i).1)]; exact h
  { R.toCore with
    read := fun _ _ _ _ _ h => h, quiet := fun L w h => by have := h.1.1.2.2.2; show (w.alert || _) = false; rw [h.2.1.2.1]; exact decide_eq_false (by omega)
    untraced := fun _ _ _ => rfl, unwatched := fun _ _ _ => rfl, pos := fun _ _ _ h => h, back := fun _ _ _ _ _ h => h
    handling := fun L v w s h => by show Tells X names _ { w.ends X (· = w.handled) with handled := v }; rw [h.2.old]; exact ⟨h.1, h.2.catch_ s⟩
    outer := fun _ _ _ => rfl, outer_keeps := fun _ _ h => h, seen := fun _ _ _ h => h, waits := fun L e w h => by show Tells X names L ((storage X).take ((storage X).wait e w)).2; rw [h.2.wait]; exact h, other := fun _ _ h => h
    shape := fun _ _ _ _ _ _ h => h, look := fun _ _ _ h => h, leave := fun _ _ _ _ _ h => h, dropped := fun L fr w o h => ⟨rfl, ends L fr o w h⟩
    settled := fun L fr w o h => by obtain ⟨σ, is⟩ := Option.ne_none_iff_exists'.1 o; exact (h.1.2.1 fr σ is).2.2
    mark := fun _ _ _ _ _ h => h, data := fun L x w _ h => ⟨h.1, h.2.save fun v q => by rcases q with rfl | rfl <;> exact .small rfl⟩
    trace := fun L fr p t w _ _ _ h => ⟨⟨⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, by have := h.1.1.2.2.2; show L.left - 1 + w.ticks < 1024; omega⟩, h.1.2⟩, h.2.save fun v q => q ▸ .small rfl⟩
    unsave := fun _ _ _ h => ⟨h.1, h.2.less rfl h.2.1.2.2.2 (fun _ q => q) (fun _ q => q) (fun _ q => q) (fun _ _ q => q) fun _ => .inl⟩
    exc_traced := fun _ _ _ _ _ _ _ _ h => h, exc_linked := fun _ _ _ _ _ _ h => h, is_keeps := fun _ _ _ _ h => h, holds_one := fun _ _ _ h => h
    cut := fun _ _ _ _ _ _ h => h, sub := fun _ _ _ _ _ => rfl, sub_keeps := fun _ _ _ _ h => h
    let_go := fun L ve e mild met w h => by show Tells X names L (w.ends X (· = e)); rw [h.2.alone (h.2.met mild met)]; exact h
    exc_aside := fun L x w h => aside_exc names apart X x.args L w h
    raise_new := fun L _ a w h => R.exc_new L a w h, raise_ := fun L _ a w h q => R.exc_ L a w h q, args_ := fun L x a w is h => by show ((w.excs x).getD #[]) = a; rw [h.1.2.2.2.2 x a is]; rfl
    ends := fun L v q w h => by show Tells X names L (w.ends X (· = v)); rw [h.2.alone (h.2.quiet q)]; exact h
    empty := ⟨cols_empty.1, by simp [Dict.empty], rfl⟩, dicts := R.dicts, adds := fun _ => R.adds
    begin_ := fun L => (R.shows L).begin_, more_keeps := fun _ _ _ h => h, held_keeps := fun _ _ _ h => h, keys_keeps := fun _ _ _ _ h => h, text_keeps := fun _ _ _ _ h => h
    fill := fun L => (R.shows L).fill, odd := fun L d v _ ke p un w h => ⟨w, rfl, h⟩ }
/-- **And those of `Stands` with them**: the same machine, the same worlds. -/
theorem stands (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) :
    Any.Stands (running X names ve args) (fun r w => (((X.funcs r).map (·.code.self)).getD .unbound, w)) X (Tells X names) where
  code_is _ _ _ _ is _ := by simp only [is, Option.map_some, Option.getD_some]
  code_keeps _ _ _ h := h
  func_same _ _ _ _ _ := by simp [running]
  built_same _ _ _ _ _ _ := by simp [running]
  code_same _ _ _ _ _ _ _ _ _ _ := by simp [running]
end Model
end LeanPython.VM.Kernel
