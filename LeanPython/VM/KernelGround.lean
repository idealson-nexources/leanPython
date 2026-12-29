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
  loose : Frame → W → W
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
  loose fr := after (looseFrame fr)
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
  loose : ∀ (L : Life) fr, Stays (A L) (b.loose fr)
  entry : ∀ (L : Life) t, Stays (A L) (b.entry t)
  exc_write : ∀ (L : Life) x f, ¬(L.isList x ∨ L.isDict x) → (∀ d, (f d).args = d.args) → Stays (A L) (b.exc x f)
  is_keeps : ∀ (L : Life) x y, Stays (A L) (b.same x y)
  holds_one : ∀ (L : Life) e, Stays (A L) (b.holds e)
  cut : ∀ (L : Life) ve e o slow step, X.mild ve → L.Apart ve e → Stays (A L) (b.cut e o slow step)
  sub : ∀ (L : Life) ve w, X.mild ve → A L w → (b.sub (.cls ve) baseExcT w).1 = true
  sub_keeps : ∀ (L : Life) x y, Stays (A L) (b.sub x y).next
  let_go : ∀ (L : Life) ve e, X.mild ve → L.New ve e → Stays (A L) (k.letGo e)
  exc_aside : ∀ (L : Life) (x : ExcData), Stays (A L) (b.new x)
  -- the bundles of a cell and of an instance, but for what is proved here: `mkExc` (a `KeyError`) and `nextIs`
  dicts : (∀ (L : Life) x, Stays (A L) (m.mem.make x)) → ∀ (L : Life) r, L.isDict r → Laws m.mem r T (fun _ => True) Easy fun e => A (L.cell r e)
  adds : (∀ (L : Life) x, Stays (A L) (m.mem.make x)) → (∀ (L : Life) e h s, Stays (A L) (k.next e h s).next) → ∀ (L : Life) c d p ci, X.classes c = some ci → ci.Simple → L.isDict d → Adds m (i c d p) (learn c d) (share d) d ci.free T (fun _ => True) Easy fun e => A (L.cell d e)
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
theorem Keeps.ite {c : Prop} [Decidable c] {x y : BaseIO α} (one : Keeps P x) (two : Keeps P y) : Keeps P (if c then x else y) := by split <;> assumption
end

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (L : Life)
include G

theorem ground_get {α : Type} [Nonempty α] (c : Cell α) : Keeps (A L) c.get := G.read L c

/-- A frame that is kept for a traceback: `looseFrame`, `partial`, for that of a generator; else the frame itself. -/
theorem ground_kept (fr : Frame) : Keeps (A L) (keptFrame fr) := by
  have caller (c : Option Frame) : Keeps (A L) (keptCaller c) := by
    unfold keptCaller
    split
    · split
      · exact .bind (G.loose L _) fun _ => .pure _
      · exact .pure _
    · exact .pure _
  unfold keptFrame
  exact .ite (.bind (G.loose L _) fun _ => .pure _) (.ite (.bind (caller _) fun _ => .pure _) (.pure _))

theorem ground_attrs (c : U) : Keeps (A L) (newAttrsOf c) := by
  unfold newAttrsOf
  exact .bind (G.tick L) fun _ => .bind (G.read L _) fun _ => .bind (x := mkCell _) (G.aside L _) fun _ => .pure _
theorem ground_newAttrs : Keeps (A L) newAttrs := by
  unfold newAttrs
  exact .bind (G.tick L) fun _ => G.aside L _
theorem ground_obj (c x : Value) : Keeps (A L) (mkObj c x) := by
  unfold mkObj
  split
  · exact .bind (ground_attrs G L _) fun _ => .pure _
  · exact .bind (ground_newAttrs G L) fun _ => .pure _

/-- **`caughtAt`**: the frame and the position in the traceback of the exception, and the exception that was handled in its context, change nothing that is told: neither its arguments nor another
exception, nor a variable of the frame, whose position stands beyond them. -/
theorem ground_caught (fr : Frame) {ve : U} {e : Value} (is : L.Apart ve e) : Keeps (A L) (caughtAt fr e) := by
  obtain ⟨a, x, rfl, -, nx⟩ := is
  unfold caughtAt
  refine .bind (G.read L _) fun _ => .ite (.bind (G.seen L _) fun _ => .pure _) ?_
  simp only [Value.prim]
  refine .bind (G.read L _) fun _ => .bind (G.read L _) fun _ => .bind (G.mark L _ _) fun _ => .bind (G.read L _) fun _ => .bind (G.is_keeps L _ _) fun _ => ?_
  refine .bind (ground_kept G L _) fun _ => .bind (G.entry L _) fun _ => .bind (ground_obj G L _ _) fun _ => .bind (G.exc_write L x _ nx fun _ => rfl) fun _ => ?_
  refine .bind_is (G.untraced_keeps L) (G.untraced L) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact .pure _
/-- **`setContext`**: the same, but for `cut`. -/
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
theorem ground_passes (fr : Frame) {ve : U} {e : Value} (mild : X.mild ve) (new : L.New ve e) : Passes fr e (A L) where
  wait := G.waits L _
  take := G.taken_keeps L
  caught := ground_caught G L fr new.apart
  enter := ground_enter G L _
  leave := ground_leave G L
  let_go := G.let_go L _ _ mild new
  mark := G.mark L fr
  done := G.seen L true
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
/-- **`mkExc`**: a new exception, as the `KeyError` of `d[k]`, changes nothing that is told. -/
theorem ground_make (c : Value) (args : Array Value) : Keeps (A L) (mkExc c args) := by
  have made (f : Dict) : Keeps (A L) (mkExcF c args f) := by
    unfold mkExcF
    exact .bind (ground_newAttrs G L) fun _ => .bind (G.exc_aside L _) fun _ => .pure _
  unfold mkExc
  split
  · exact .bind (G.read L _) fun _ => made _
  · exact made _
end

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A)
include G
/-- **The laws of `Any.Runtime`, from those of the primitives.** -/
theorem runtime_of : Runtime X T Easy A where
  toCore := G.toCore
  dicts := G.dicts fun L _ => ground_make G L _ _
  adds := G.adds (fun L _ => ground_make G L _ _) fun L e h s => ground_next G L e h s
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
  unwinds L fr _ _ _ is := ⟨G.waits L _, G.taken_keeps L, ground_caught G L fr is⟩
  linked L _ _ c mild is := ground_linked G L mild is c
  is_exc L _ _ w mild is h := by
    obtain ⟨t, run, h⟩ := ground_is_exc G L mild is w h
    exact ⟨t, by rw [← got_iff] at run; simp only [python]; exact run, h⟩
  handles L fr _ _ mild new := ⟨⟨G.waits L _, G.taken_keeps L, ground_caught G L fr new.apart⟩, ground_enter G L _, ground_leave G L, G.let_go L _ _ mild new⟩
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
  loose _ := id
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
    read := fun _ _ _ _ _ h => h, quiet := fun _ _ _ => rfl, untraced := fun _ _ _ => rfl, unwatched := fun _ _ _ => rfl
    pos := fun _ _ _ h => h, back := fun _ _ _ h => h, handling := fun _ _ _ h => h, seen := fun _ _ _ h => h, waits := fun _ _ _ h => h, taken_keeps := fun _ _ h => h, other := fun _ _ h => h
    shape := fun _ _ _ _ _ _ h => h, look := fun _ _ _ h => h, leave := fun _ _ _ h => h, dropped := fun _ _ _ _ h => ⟨rfl, h⟩
    mark := fun _ _ _ _ h => h, loose := fun _ _ _ h => h, entry := fun _ _ _ h => h, exc_write := fun _ _ _ _ _ _ h => h, is_keeps := fun _ _ _ _ h => h, holds_one := fun _ _ _ h => h
    cut := fun _ _ _ _ _ _ _ _ _ h => h, sub := fun _ _ _ _ _ => rfl, sub_keeps := fun _ _ _ _ h => h, let_go := fun _ _ _ _ _ _ h => h, exc_aside := fun _ _ _ h => h, dicts := fun _ => R.dicts, adds := fun _ _ => R.adds
    begin_ := fun L => (R.shows L).begin_, more_keeps := fun _ _ _ h => h, held_keeps := fun _ _ _ h => h, keys_keeps := fun _ _ _ _ h => h, text_keeps := fun _ _ _ _ h => h
    fill := fun L d s h v w a t ke p q is small => (R.shows L).fill d s h v w a t ke p q is trivial small, odd := fun L => (R.shows L).odd }
end Model
end LeanPython.VM.Kernel
