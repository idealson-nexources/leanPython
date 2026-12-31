/- What the interpreter does around an exception, from the reads and the writes of cells that it is made of: `caughtAt`, `setContext`, `toExc`, `enterHandler`, `leaveHandler`, the end of a frame, and the
shape of the dicts that a display begins with. `Any.Ground` has the laws of these primitives; the fields of `Any.Runtime` that `Any.Core` has not are theorems of them (`runtime_of`). After
`KernelRuntime.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelRuntime
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

open Lean Elab Term Meta in
/-- `privately`, for a definition of another file. -/
local elab "within " m:ident n:ident : term => do
  mkConstWithFreshMVarLevels (mkPrivateNameCore m.getId n.getId)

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
  /-- The place that C finds for a name in the dict of a cell (`strAtPrim`). -/
  spot : U → Nm → Step W USize
  /-- Is `__dict__` a cell that nothing else holds any more (`aloneFwdPrim`)? -/
  alone : U → Step W Bool
  /-- `getattr?`, which is `partial`: the kernel does not see its body. -/
  seek : Value → Nm → W → Option (Option Value × W)

/-- The value of an ending that is one. -/
def valued {α : Type} : End α → Option (α × World)
  | .ok a t => some (a, t)
  | _ => none
theorem valued_is {α : Type} {e : End α} {a : α} {t : World} (h : valued e = some (a, t)) : e = .ok a t := by
  cases e <;> simp [valued] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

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
  spot d n := act ((privately LeanPython.VM.strAtPrim) d n.h n.s)
  alone d := act ((within LeanPython.VM.Obj LeanPython.VM.aloneFwdPrim) d)
  seek o n w := valued (view (getattr? o n) w)

/-- The values that an exception may be given for its traceback and its context: `None`, an exception that is told, and those whose end is told to run no code. -/
def Life.Ends (X : Facts) (L : Life) (v : Value) : Prop := L.Saved X v ∨ L.safe v

theorem base_seek (o : Value) (n : Nm) (w : World) : base.seek o n w = valued (view (getattr? o n) w) := by with_unfolding_all rfl
/-- What `tpName` makes of the record of a class. -/
def shownName (d : ClassData) : String := if (d.builtin || d.native) && (!d.openT || d.name == "AST" || d.name == "Generic") && d.module != "builtins" then d.module ++ "." ++ d.name else d.name
/-- The attributes that the interpreter gives an exception that it raises: those that `excInitFields` makes of its arguments, or `name` and `obj`, of an `AttributeError` (`noAttr`), for an object that is told. -/
inductive Extras (Q : Value → Prop) (a : Array Value) : Dict → Prop where
  | init (n : String) : Extras Q a (excInitFields n a)
  | missing (n : String) {v : Value} : Q v → Extras Q a (Dict.ofStrs [("name", mkText n), ("obj", v)])

/-- **The laws of the primitives** besides `Core`: each speaks of one read or one write, and what is let go of by a write is told, or is what stood there and was let in by such a law. -/
structure Any.Ground {W : Type} (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (b : Base W) (X : Facts) (T : Dict → Prop)
    (Easy : Value → Prop) (A : Life → W → Prop) : Prop extends Any.Core m k i learn share X T Easy A where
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
  seen : ∀ (L : Life) t, Stays (A L) (b.seen t)
  /-- **`pendErr` holds nothing in the worlds that are told** (`Hands.clear`): the write alone leaves them, the write and the reading that takes it lead back. -/
  waits : ∀ (L : Life) e, Carries m (A L) e
  /-- What `Dict.finish` writes for the next display. Not any `f`: `begin_` takes what is there. -/
  shape : ∀ (L : Life) i d, T d → d.common = true → Stays (A L) (b.shapes (·.set! i d.keysOnly))
  -- the end of a frame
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
  let_go : ∀ (L : Life) ve e, X.mild ve → L.Met ve e → Stays (A L) (k.letGo e)
  exc_aside : ∀ (L : Life) (x : ExcData), Stays (A L) (b.new x).next
  /-- **The cell of an exception that the interpreter raises**, with the attributes that it gives it (`Extras`): a new one, which holds the arguments. `Core.exc_` says it of the one that `__new__` makes, without these attributes. -/
  raise_new : ∀ (L : Life) f a w, A L w → ¬L.isLive (b.new { args := a, fields := f } w).1
  raise_ : ∀ (L : Life) f a w, A L w → (∀ v ∈ a, X.quiet L.isList L.isDict v) → Extras (X.quiet L.isList L.isDict) a f → A (L.exc (b.new { args := a, fields := f } w).1 a) (b.new { args := a, fields := f } w).2
  /-- What the cell of an exception that is told holds: the arguments that are told. -/
  args_ : ∀ (L : Life) x a w, L.excs x = some a → A L w → (b.data x w).1.args = a
  /-- **The end of a value that is told, wherever it stood** (`letEnd`): what a write in a dict or `del` let go of. It runs no code, and what else is told stays: somebody else holds it, or nobody can read it any more. -/
  ends : ∀ (L : Life) v, X.quiet L.isList L.isDict v → Stays (A L) (m.mem.letGo v)
  /-- A table without keys is right. -/
  empty : T .empty
  -- the bundles of a cell and of an instance, but for what is proved here: `nextIs`
  dicts : ∀ (L : Life) r, L.isDict r → Laws m.mem r (X.good T L.isList L.isDict) (X.quiet L.isList L.isDict) Easy fun e => A (L.cell r e)
  adds : (∀ (L : Life) e h s, Stays (A L) (k.next e h s).next) → ∀ (L : Life) c d p ci, X.classes c = some ci → ci.Simple → L.isDict d → Adds m (i c d p) (learn c d) (share d) d ci.free (X.good T L.isList L.isDict) (X.quiet L.isList L.isDict) Easy fun e => A (L.cell d e)
  -- the attributes of an instance, besides `adds`
  /-- **A write over an attribute that is there, whatever told value stood there** (`Core.adds` says it of those of `Easy`): a list may end, as in `ends`. -/
  puts : ∀ (L : Life) c d p e (n : Nm) j v w, L.isDict d → n.h = hashOf (key n) → A (L.cell d e) w → Keyed (pairs e) → place e (key n) = some j → v ≠ .unbound → X.quiet L.isList L.isDict v →
    (((i c d p).put n v w).1 = (0 : USize) - 3 ∧ A (L.cell d { e with vals := e.vals.set! j v }) ((i c d p).put n v w).2) ∨
      (((i c d p).put n v w).1 = j.toUSize ∧ A (L.cell d e) ((i c d p).put n v w).2) ∨ (((i c d p).put n v w).1 = Dict.unsure ∧ A (L.cell d e) ((i c d p).put n v w).2)
  /-- A name that is not there: of the C code that looks in one dict. It gives up (`.dummy`, and `Dict.unsure` in `puts` and `spot`) where a key is an integer that has the hash of the name: then the search is made again in Lean. -/
  lost : ∀ (L : Life) c d p (n : Nm) w, L.isDict d → n.h = hashOf (key n) → A L w → Keyed (pairs (L.cells d)) → Kernel.look (pairs (L.cells d)) (key n) = none → ((i c d p).find n w).1 = .unbound ∨ ((i c d p).find n w).1 = .dummy
  find_keeps : ∀ (L : Life) c d p n, L.isDict d → Stays (A L) (Step.next ((i c d p).find n))
  spot : ∀ (L : Life) d (n : Nm) w, L.isDict d → n.h = hashOf (key n) → A L w → Keyed (pairs (L.cells d)) →
    (b.spot d n w).1 = ((place (L.cells d) (key n)).map Nat.toUSize).getD Dict.nowhere ∨ (b.spot d n w).1 = Dict.unsure
  spot_keeps : ∀ (L : Life) d n, Stays (A L) (b.spot d n).next
  alone_keeps : ∀ (L : Life) d, Stays (A L) (b.alone d).next
  /-- The record of a class says what `clsKind` says, and its name. -/
  class_ : ∀ (L : Life) c ci w, X.classes c = some ci → A L w → (k.cls c w).1.hasDict = !(ci.kind &&& 2 == 0) ∧ (k.cls c w).1.hasSetattr = (ci.kind &&& 4 != 0) ∧ ∀ s, ci.name = some s → shownName (k.cls c w).1 = s
  /-- **`getattr?` of a name that neither the instance nor its class has**: nothing, and no code of the program runs. -/
  seek : ∀ (L : Life) c d p ci (n : Nm) w, X.classes c = some ci → ci.Simple → ci.free n → L.isDict d → A L w → Keyed (pairs (L.cells d)) → Kernel.look (pairs (L.cells d)) (key n) = none →
    ∃ t, b.seek (.obj (.cls c) d p) n w = some (none, t) ∧ A L t
  -- the displays of dicts
  begin_ : ∀ (L : Life) h n w, A L w → X.good T L.isList L.isDict (k.begin_ h n w).1
  more_keeps : ∀ (L : Life) v, Stays (A L) (k.more v)
  held_keeps : ∀ (L : Life) v, Stays (A L) (k.held v)
  keys_keeps : ∀ (L : Life) x y, Stays (A L) (b.keys x y)
  text_keeps : ∀ (L : Life) x y, Stays (A L) (b.text x y)
  fill : ∀ (L : Life) d s (h : Plain s) v w, A L w → X.good T L.isList L.isDict d → Keyed (pairs d) → place d (.str s (h := h)) = none → (k.next d (hashStr s) s w).1 = true → v ≠ .unbound → X.quiet L.isList L.isDict v → d.vals.size < 0x10000 →
    X.good T L.isList L.isDict (d.fill v)
  odd : ∀ (L : Life) d v, T d → Keyed (pairs d) → plain v = true → m.mem.find d (hashOf v) v = Dict.unsure → ∀ w, A L w → ∃ t, k.find d v w = some (place d v, t) ∧ A L t

/-- `Machine.Reads`, for `Base`: any cell. -/
class Base.Reads {W : Type} (b : Base W) : Prop where
  read : ∀ {α : Type} [Nonempty α] (c : Cell α) w, b.read c w = w
  outer : ∀ w, (b.outer w).2 = w
  sub : ∀ x y w, (b.sub x y w).2 = w
instance base_reads : base.Reads where
  read _ := Cell.get_state _
  outer := Cell.get_state _
  sub _ _ _ := isSubclassRaw_state ..
section
variable {W : Type} {m : Machine W Frame U} {k : Shop W} {i : U → U → Value → Instance W} {learn : U → U → Step W Bool} {share : U → W → W} {b : Base W} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop}
  {A : Life → W → Prop}
/-- **A read of a cell changes nothing that is told**: no field of `Any.Ground`, a theorem for the interpreter, whose `Cell.get` says it in its type. -/
theorem Any.Ground.read [b.Reads] (_ : Any.Ground m k i learn share b X T Easy A) (L : Life) {α : Type} [Nonempty α] (c : Cell α) : Stays (A L) (b.read c) := fun w h => as_was (Base.Reads.read (b := b) c w) h
theorem Any.Ground.look [m.Reads] (_ : Any.Ground m k i learn share b X T Easy A) (L : Life) (fr : Frame) : Stays (A L) (m.frameObj fr).next := fun w h => as_was (Machine.Reads.frameObj (m := m) fr w) h
theorem Any.Ground.sub_keeps [b.Reads] (_ : Any.Ground m k i learn share b X T Easy A) (L : Life) (x y : Value) : Stays (A L) (b.sub x y).next := fun w h => as_was (Base.Reads.sub (b := b) x y w) h
theorem Any.Ground.outer_keeps [b.Reads] (_ : Any.Ground m k i learn share b X T Easy A) (L : Life) : Stays (A L) b.outer.next := fun w h => as_was (Base.Reads.outer (b := b) w) h
theorem Any.Ground.other [m.Reads] (_ : Any.Ground m k i learn share b X T Easy A) (L : Life) : Stays (A L) m.traceErr.next := fun w h => as_was (Machine.Reads.traceErr (m := m) w) h
end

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
/-- What is known of the first value and of the world that it leaves is known of what follows. -/
theorem Gives.andThen {x : BaseIO α} {f : α → BaseIO β} {R : α → World → Prop} {Q : β → World → Prop} (one : Gives P x R) (more : ∀ a, Gives (R a) (f a) Q) : Gives P (x >>= f) Q := fun w h => more _ _ (one w h)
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

/-- The interpreter, but for the reading of the cell of a list, which is `read`: the laws of this machine say nothing of `rdList` (`KernelLen.lean`). -/
noncomputable abbrev reading (read : U → Step World (Array Value)) : Machine World Frame U := { python with rdList := read }
instance reading_reads (read : U → Step World (Array Value)) : (reading read).Reads := { python_reads with }
/-- Its laws. -/
abbrev Reading (read : U → Step World (Array Value)) (X : Facts) (T : Dict → Prop) (Easy : Value → Prop) (A : Life → World → Prop) : Prop :=
  Any.Ground (reading read) shop instanceOf (fun c d => act (learn c d)) (fun d => after (Dict.shareIn d)) base X T Easy A

theorem reading_self : reading python.rdList = python := by
  unfold reading; generalize python = m; cases m; rfl
theorem reading_ground {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} : Reading python.rdList X T Easy A = Ground X T Easy A := by unfold Reading; rw [reading_self]

section
variable {read : U → Step World (Array Value)} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Reading read X T Easy A) (L : Life)
include G

theorem reading_get {α : Type} [Nonempty α] (c : Cell α) : Keeps (A L) c.get := G.read L c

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
theorem reading_attrs (c : U) : Leads (A L) (newAttrsOf c) (A (L.less 1)) := by
  unfold newAttrsOf
  refine .bind (fun w h => G.tick L w more h) fun _ => ?_
  exact Keeps.bind (G.read _ _) fun _ => .bind (x := mkCell _) (G.aside _ _) fun _ => .pure _
theorem reading_newAttrs : Leads (A L) newAttrs (A (L.less 1)) := by
  unfold newAttrs
  exact .bind (fun w h => G.tick L w more h) fun _ => G.aside _ _
theorem reading_obj (c x : Value) : Leads (A L) (mkObj c x) (A (L.less 1)) := by
  unfold mkObj
  split
  · exact .bind (reading_attrs G L more _) fun _ => Keeps.pure _
  · exact .bind (reading_newAttrs G L more) fun _ => Keeps.pure _

/-- **`caughtAt`**: the frame and the position in the traceback of the exception, and the exception that was handled in its context, change nothing that is told: neither its arguments nor another
exception, nor a variable of the frame, whose position stands beyond them. **The traceback is one object**, or none after a `finally` that raises again: `less` says one for both. -/
theorem reading_caught (fr : Frame) (on : L.frames fr ≠ none) {ve : U} {e : Value} (is : L.Met ve e) : Leads (A L) (caughtAt fr e) (A (L.less 1)) := by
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
theorem reading_linked {ve : U} {e : Value} (mild : X.mild ve) (is : L.Met ve e) : Keeps (A L) (setContext e L.handled) := by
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
theorem reading_is_exc {ve : U} {e : Value} (mild : X.mild ve) (is : L.Met ve e) : Does (A L) (toExc e) e (A L) := by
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
omit G in
/-- **`None is None`**, `... is ...`, `True is True`: yes, in every world. Proved of the code of `is`, whatever its primitives in C answer. -/
theorem is_const {v : Value} (c : v.IsConst) (w : World) : (v.is v w).val = true := Value.is_const c w
omit G in
/-- **`x is None`, both ways**, in every world. -/
theorem is_none_iff {v : Value} {w : World} : (v.is .none w).val = true ↔ v = .none := ⟨is_none, fun e => by subst e; exact is_const (v := .none) trivial w⟩
omit G in
theorem is_none_eq (v : Value) (w : World) [Decidable (v = .none)] : (v.is .none w).val = decide (v = .none) := by
  rw [Bool.eq_iff_iff, is_none_iff, decide_eq_true_iff]
/-- **`enterHandler`**: the exception is handled from here on, and what was handled before is given back, or `unbound` in its place where nothing was. -/
theorem reading_enter {ve : U} {e : Value} (mild : X.mild ve) (is : L.Met ve e) (w : World) (h : A L w) :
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
theorem reading_leave {M : Life} {e s : Value} (saved : M.Saved X M.handled) (is : s = M.handled ∨ s = .unbound ∧ M.handled = .none) : Leads (A (M.catch_ e)) (leaveHandler s) (A M) := by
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
theorem reading_go : Keeps (A L) goOn := by
  unfold goOn
  refine .bind_is (G.read L _) (G.unwatched L) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact .pure _
theorem reading_leaves (fr : Frame) (on : L.frames fr ≠ none) (now : L.now = none) : Leaves fr (A L) where
  look := G.look L fr
  pos := G.pos L _
  leave := G.leave L fr on now
  drop := by
    unfold endFrame
    refine .bind_is (fun w h => (G.dropped L fr w on h).2) (fun w h => (G.dropped L fr w on h).1) ?_
    exact .pure _
  back := G.back L fr on now
  go := reading_go G L
  other := get_keeps _ _
  wait := G.waits L
/-- What a clause does with an exception that is told, and what passes on through a `finally`. -/
theorem reading_handles (more : 0 < L.left) (fr : Frame) (on : L.frames fr ≠ none) {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) : Handles fr e (A L) (A (L.less 1)) (A ((L.less 1).catch_ e)) where
  caught := reading_caught G L more fr on met
  enter w h := (reading_enter G (L.less 1) mild met w h).1
  leave w h := reading_leave G (G.saved _ w h) (reading_enter G (L.less 1) mild met w h).2
  let_go := G.let_go (L.less 1) _ _ mild met
theorem reading_passes (more : 0 < L.left) (fr : Frame) (on : L.frames fr ≠ none) {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) : Passes fr e (A L) (A (L.less 1)) (A ((L.less 1).catch_ e)) where
  toHandles := reading_handles G L more fr on mild met
  wait := G.waits _ _
  mark p := G.mark (L.less 1) fr p on
  done := G.seen _ true
theorem reading_drops (M : Life) {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) (under_ : L.Under M) : Drops e (A L) (A M) (A (M.catch_ e)) where
  leave w h := by
    have e := (reading_enter G L mild met w h).2
    rw [under_.2.2] at e
    exact reading_leave G (under_.2.2 ▸ (G.saved L w h).under under_.1 under_.2.1) e
  let_go := G.let_go M _ _ mild (met.under under_.1 under_.2.1)
theorem reading_begin (h : UInt64) (n : Nat) : Keeps (A L) (Dict.begin h n) := by
  unfold Dict.begin; exact .bind (G.read L _) fun _ => .pure _
theorem reading_finish (d : Dict) (h : UInt64) (n : Nat) (right : X.good T L.isList L.isDict d) : Keeps (A L) (Dict.finish d h n) := by
  unfold Dict.finish
  refine .bind (G.read L _) fun _ => .bind (G.keys_keeps L _ _) fun _ => ?_
  split
  · rename_i c
    simp only [Bool.and_eq_true] at c
    exact G.shape L _ d right.1 c.2
  · exact .pure _
theorem reading_next (d : Dict) (h : UInt64) (s : String) : Keeps (A L) (d.nextIs h s) := by
  unfold Dict.nextIs
  dsimp only
  split
  · split
    · exact .bind (G.text_keeps L _ _) fun _ => .ite (.pure _) (.pure _)
    · exact .pure _
  · exact .pure _
/-- **`mkExc`**: a new exception, as the `KeyError` of `d[k]`, changes nothing that is told, and is one object. -/
theorem reading_make (more : 0 < L.left) (c : Value) (args : Array Value) : Leads (A L) (mkExc c args) (A (L.less 1)) := by
  have made (f : Dict) : Leads (A L) (mkExcF c args f) (A (L.less 1)) := by
    unfold mkExcF
    exact .bind (reading_newAttrs G L more) fun _ => Keeps.bind (G.exc_aside _ _) fun _ => .pure _
  unfold mkExc
  split
  · exact .past (G.read L _) fun _ => made _
  · exact made _
end

-- The same, of the interpreter.
section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (L : Life)
include G
theorem ground_get {α : Type} [Nonempty α] (c : Cell α) : Keeps (A L) c.get := reading_get (reading_ground.mpr G) L c
theorem ground_attrs (more : 0 < L.left) (c : U) : Leads (A L) (newAttrsOf c) (A (L.less 1)) := reading_attrs (reading_ground.mpr G) L more c
theorem ground_newAttrs (more : 0 < L.left) : Leads (A L) newAttrs (A (L.less 1)) := reading_newAttrs (reading_ground.mpr G) L more
theorem ground_obj (more : 0 < L.left) (c x : Value) : Leads (A L) (mkObj c x) (A (L.less 1)) := reading_obj (reading_ground.mpr G) L more c x
theorem ground_caught (more : 0 < L.left) (fr : Frame) (on : L.frames fr ≠ none) {ve : U} {e : Value} (is : L.Met ve e) : Leads (A L) (caughtAt fr e) (A (L.less 1)) := reading_caught (reading_ground.mpr G) L more fr on is
theorem ground_linked {ve : U} {e : Value} (mild : X.mild ve) (is : L.Met ve e) : Keeps (A L) (setContext e L.handled) := reading_linked (reading_ground.mpr G) L mild is
theorem ground_is_exc {ve : U} {e : Value} (mild : X.mild ve) (is : L.Met ve e) : Does (A L) (toExc e) e (A L) := reading_is_exc (reading_ground.mpr G) L mild is
theorem ground_enter {ve : U} {e : Value} (mild : X.mild ve) (is : L.Met ve e) (w : World) (h : A L w) :
    A (L.catch_ e) (after (enterHandler e) w) ∧ ((enterHandler e w).val = L.handled ∨ (enterHandler e w).val = .unbound ∧ L.handled = .none) := reading_enter (reading_ground.mpr G) L mild is w h
theorem ground_leave {M : Life} {e s : Value} (saved : M.Saved X M.handled) (is : s = M.handled ∨ s = .unbound ∧ M.handled = .none) : Leads (A (M.catch_ e)) (leaveHandler s) (A M) := reading_leave (reading_ground.mpr G) saved is
theorem ground_go : Keeps (A L) goOn := reading_go (reading_ground.mpr G) L
theorem ground_leaves (fr : Frame) (on : L.frames fr ≠ none) (now : L.now = none) : Leaves fr (A L) := reading_leaves (reading_ground.mpr G) L fr on now
theorem ground_handles (more : 0 < L.left) (fr : Frame) (on : L.frames fr ≠ none) {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) : Handles fr e (A L) (A (L.less 1)) (A ((L.less 1).catch_ e)) := reading_handles (reading_ground.mpr G) L more fr on mild met
theorem ground_passes (more : 0 < L.left) (fr : Frame) (on : L.frames fr ≠ none) {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) : Passes fr e (A L) (A (L.less 1)) (A ((L.less 1).catch_ e)) := reading_passes (reading_ground.mpr G) L more fr on mild met
theorem ground_drops (M : Life) {ve : U} {e : Value} (mild : X.mild ve) (met : L.Met ve e) (under_ : L.Under M) : Drops e (A L) (A M) (A (M.catch_ e)) := reading_drops (reading_ground.mpr G) L M mild met under_
theorem ground_begin (h : UInt64) (n : Nat) : Keeps (A L) (Dict.begin h n) := reading_begin (reading_ground.mpr G) L h n
theorem ground_finish (d : Dict) (h : UInt64) (n : Nat) (right : X.good T L.isList L.isDict d) : Keeps (A L) (Dict.finish d h n) := reading_finish (reading_ground.mpr G) L d h n right
theorem ground_next (d : Dict) (h : UInt64) (s : String) : Keeps (A L) (d.nextIs h s) := reading_next (reading_ground.mpr G) L d h s
theorem ground_make (more : 0 < L.left) (c : Value) (args : Array Value) : Leads (A L) (mkExc c args) (A (L.less 1)) := reading_make (reading_ground.mpr G) L more c args
end

/-- **What tells that a name of the module still gives what it gave**: a program in Lean that stands for a function of Python asks it before it begins (`docs/resume.md`). `code r` reads the code object of the function `r`.
That one object is itself is no law: `Value.is_handle`, for all that has a cell. A number is not always itself, and nothing is said of it. -/
structure Any.Stands {W : Type} (m : Machine W Frame U) (code : U → Step W Value) (X : Facts) (A : Life → W → Prop) : Prop where
  code_is : ∀ (L : Life) r fd w, X.funcs r = some fd → A L w → (code r w).1 = fd.code.self
/-- The laws, of the interpreter. -/
abbrev Stands (X : Facts) (A : Life → World → Prop) : Prop := Any.Stands python (fun r => act (do return (← rdFunc r).code.self)) X A
/-- No laws: `is` of one function, one built-in function, one code object, with itself. -/
theorem Stands.func_same {X : Facts} {A : Life → World → Prop} (_ : Stands X A) (L : Life) (r : U) (w : World) (_ : X.funcs r ≠ none) (_ : A L w) : (python.is (.func r) (.func r) w).1 = true := Value.is_handle rfl w
theorem Stands.built_same {X : Facts} {A : Life → World → Prop} (_ : Stands X A) (L : Life) (tag : String) (r : U) (w : World) (_ : X.records r ≠ none) (_ : A L w) : (python.is (.bi tag 0 r) (.bi tag 0 r) w).1 = true := Value.is_handle rfl w
theorem Stands.code_same {X : Facts} {A : Life → World → Prop} (_ : Stands X A) (L : Life) (r : U) (fd : FuncData) (c : Value) (a : U) (p : Value) (w : World) (_ : X.funcs r = some fd) (is : fd.code.self = .obj c a p) (_ : A L w) :
    (python.is fd.code.self fd.code.self w).1 = true := by rw [is]; exact Value.is_handle rfl w
/-- No law: a read of a cell. -/
theorem Stands.code_keeps {X : Facts} {A : Life → World → Prop} (_ : Stands X A) (L : Life) (r : U) : Stays (A L) (act (do return (← rdFunc r).code.self : BaseIO Value)).next := get_keeps (r.ref FuncData) _

section
variable {read : U → Step World (Array Value)} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop}
/-- **The laws of `Any.Runtime`, from those of the primitives**, whatever reads the lists. -/
theorem runtime_reading (G : Reading read X T Easy A) : Any.Runtime (reading read) shop instanceOf (fun c d => act (learn c d)) (fun d => after (Dict.shareIn d)) X T Easy A where
  toCore := G.toCore
  dicts := G.dicts
  adds := G.adds fun L e h s => reading_next G L e h s
  leaves L fr on now := let h := reading_leaves G L fr on now; ⟨h.pos, h.leave, h.drop, h.back, h.go, h.wait⟩
  thrown L fr on now := fun w h => reading_go G L _ (G.back L fr on now _ (G.pos L _ w h))
  shows L := {
    tables := G.tables _ _
    begin_ := G.begin_ L
    begin_keeps := reading_begin G L
    finish_keeps := reading_finish G L
    more_keeps := G.more_keeps L
    held_keeps := G.held_keeps L
    next_keeps := reading_next G L
    fill := G.fill L
    odd := fun d v t => G.odd L d v t.1 }
  unwinds L fr _ _ on more _ met := ⟨reading_caught G L more fr on met⟩
  linked L _ _ mild met := reading_linked G L mild met
  is_exc L _ _ w mild is h := by
    obtain ⟨t, run, h⟩ := reading_is_exc G L mild is w h
    exact ⟨t, by rw [← got_iff] at run; simp only [python]; exact run, h⟩
  handles L fr _ _ on more mild met := let h := handles_iff.1 (reading_handles G L more fr on mild met); ⟨⟨h.caught⟩, h.enter, h.leave, h.let_go⟩
  drops L M _ _ mild met under_ := drops_iff.1 (reading_drops G L M mild met under_)
/-- **And of the interpreter.** -/
theorem runtime_of (G : Ground X T Easy A) : Runtime X T Easy A := by
  have := runtime_reading (reading_ground.mpr G)
  rwa [reading_self] at this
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
/-- **What `mkExcF` makes**: a new exception, told with its arguments; what lived is as it was. -/
theorem told_new (more : 0 < s.left) (ve : U) {args : Array Value} {f : Dict} (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (extra : Extras (X.quiet s.isList s.isDict) args f) (w : World) (h : Any.Told A s F d w) :
    Thrown (fun s => Any.Told A s F d) s ve args (mkExcF (.cls ve) args f w).val (after (mkExcF (.cls ve) args f) w) := by
  obtain ⟨c, a, o⟩ := h
  have a1 := G.tick _ _ more a
  have right : X.good T s.isList s.isDict .empty := ⟨G.empty, by simp [Dict.empty], by simp [Dict.empty]⟩
  have new := G.dict_new ((s.less 1).life c F d) .empty _ a1 right
  have a2 := G.dict_ ((s.less 1).life c F d) .empty _ a1 right
  have new' := G.raise_new _ f args _ a2
  have more_ {v : Value} (q : X.quiet s.isList s.isDict v) : X.quiet s.isList (fun u => s.isDict u ∨ u = (shop.cellD .empty (shop.tick w)).1) v := q.mono (fun _ q => q) fun _ => .inl
  have a3 := G.raise_ _ f args _ a2 (fun v m => more_ (fits v m)) (by cases extra with | init n => exact .init n | missing n q => exact .missing n (more_ q))
  exact ⟨_, _, rfl, new, fun q => new' (q.elim .inl fun q => q.elim (fun q => .inr (.inl (.inl q))) fun q => .inr (.inr q)), ⟨w, c, a, o⟩, _, a3, has_empty o _⟩
/-- And `mkExc`. -/
theorem told_make (more : 0 < s.left) (ve : U) {args : Array Value} (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (w : World) (h : Any.Told A s F d w) :
    Thrown (fun s => Any.Told A s F d) s ve args (mkExc (.cls ve) args w).val (after (mkExc (.cls ve) args) w) := by
  obtain ⟨a, x, is, na, nx, -, t⟩ := told_new G more ve fits (.init (rdCls ve w).val.name) _ (Any.held_keeps (fun L => G.read L (ve.ref ClassData)) w h)
  exact ⟨a, x, is, na, nx, ⟨w, h⟩, t⟩
/-- And what is thrown is raised. -/
theorem told_pends {α : Type} {ve : U} {args : Array Value} {f : Dict} {w : World} (new : Thrown (fun s => Any.Told A s F d) s ve args (mkExcF (.cls ve) args f w).val (after (mkExcF (.cls ve) args f) w)) :
    ∃ t, view (do throw (← mkExcF (.cls ve) args f) : M α) w = .err t ∧ Thrown (fun s => Any.Told A s F d) s ve args (raised t) (after takeErr t) := by
  obtain ⟨a, x, is, na, nx, old, c, t, o⟩ := new
  refine ⟨after (pendErr.set (mkExcF (.cls ve) args f w).val) (after (mkExcF (.cls ve) args f) w), by simp only [view_bind, view_lift, End.next, view_throw], ?_⟩
  have e : raised (after (pendErr.set (mkExcF (.cls ve) args f w).val) (after (mkExcF (.cls ve) args f) w)) = (mkExcF (.cls ve) args f w).val := G.taken _ _
  exact ⟨a, x, e.trans is, na, nx, old, c, G.waits _ _ _ t, o⟩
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
/-- **The laws of the attributes of an instance that is told** (`Fields`, `Adds`), of a class that is told and is simple: for each name that the class has not (`ClassFacts.free`), whatever told value stands there or is
written over it, a list that ends among them. -/
theorem told_adds {c r : U} {p : Value} {ci : ClassFacts} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) :
    Adds c r p ci.free (X.good T s.isList s.isDict) (X.quiet s.isList s.isDict) (X.quiet s.isList s.isDict) (Any.Raw A s F d r) :=
  adds_iff.2 (let R := runtime_of G; { Any.raw_adds R (p := p) (learn := fun c d => act (learn c d)) cls simple is with
    dict := (dicts_iff ..).1 (told_dicts G is)
    put := fun e n j v w free ⟨c', h, o⟩ ke at_ _ is' fits => by
      rcases G.puts _ c r p e n j v w is free.1 h ke at_ is' fits with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
      · exact .inl ⟨x, c', y, o⟩
      · exact .inr (.inl ⟨x, c', y, o⟩)
      · exact .inr (.inr ⟨x, free.1, c', y, o⟩) })
omit G in
/-- What is told, as the pairs of one dict. -/
theorem told_kept {r : U} (is : s.isDict r) : Any.Told A s F d = Kept (Any.Raw A s F d r) (s.dicts r) := by rw [Any.kept_raw is, Any.under_self]

omit G in
theorem look_in {l : Pairs} {k v : Value} (h : look l k = some v) : ∃ j, (j, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    unfold look at h
    split at h
    · cases h; exact ⟨_, .head _⟩
    · obtain ⟨j, m⟩ := ih h; exact ⟨j, .tail _ m⟩

section
variable {c r : U} {ci : ClassFacts} {n : Nm} {v x : Value}
/-- **`o.n` for a name that is there**: this very value; nothing changes. `c`: a class that is told and is simple. -/
theorem told_read {P : World → Prop} {fr : Frame} {q : Nat} {o : LeanPython.VM.E} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) (free : ci.free n) (on : F fr ≠ none)
    (there_ : look (s.dicts r) (key n) = some v) (real : v ≠ .dummy) (obj : Does P (quick evalB fr o) (.obj (.cls c) r .unbound) (Any.Told A s F d)) :
    Does P (quick evalB fr (.attr q o n)) v (Any.Told A s F d) := by
  have pos (q) : Keeps (Any.Told A s F d) (setPos q) := (Any.held_calls (runtime_of G) on).pos_keeps q
  rw [told_kept is] at obj pos ⊢
  exact does_attr (told_adds G cls simple is).toFields free there_ real obj pos
/-- **`o.n = v`, there or not**: a name that is there keeps its place in the order, and the value that stood there ends in its turn; a new one goes last. Nothing else that is told changes: **an instance that is the same object,
under another name, shows the write, and no other one does** (`under`). -/
theorem told_write (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) (free : ci.free n) (some_ : v ≠ .unbound) (fits : X.quiet s.isList s.isDict v) (short : (s.dicts r).length < 0x7FFC) :
    Does (Any.Told A s F d) (store (.obj (.cls c) r .unbound) n v) () (Any.Told A { s with dicts := under s.dicts r (put (s.dicts r) (key n) v) } F d) := by
  have as := told_adds G (d := d) (F := F) (p := .unbound) cls simple is
  rw [← Any.kept_raw is, told_kept is]
  cases h : look (s.dicts r) (key n) with
  | some x =>
    rintro w kw
    have old : X.quiet s.isList s.isDict x := by
      obtain ⟨e, dw, _, _, eq⟩ := kw
      rw [← eq] at h
      obtain ⟨j, m⟩ := look_in h
      exact (as.dict.right e w dw).2.1 x (in_held m)
    exact does_store as.toFields free h old some_ fits w kw
  | none => rw [put_new h]; exact does_store_new as free h some_ fits short
/-- The statement `o.n = ex`: `ex`, then `o`, then the write. -/
theorem told_assign {P : World → Prop} {s1 : Stock} {fr : Frame} {q : Nat} {o ex : LeanPython.VM.E} (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) (free : ci.free n) (on : F fr ≠ none)
    (some_ : v ≠ .unbound) (fits : X.quiet s.isList s.isDict v) (short : (s.dicts r).length < 0x7FFC) (val : Does P (quick evalB fr ex) v (Any.Told A s1 F d))
    (obj : Does (Any.Told A s1 F d) (quick evalB fr o) (.obj (.cls c) r .unbound) (Any.Told A s F d)) :
    Does P (execB fr (.assign #[.attr q o n] ex)) .next (Any.Told A { s with dicts := under s.dicts r (put (s.dicts r) (key n) v) } F d) :=
  does_assign_attr (still_iff.2 (Any.held_calls (runtime_of G) on).toStill) val obj (Any.held_calls (runtime_of G) on).pos_keeps (told_write G cls simple is free some_ fits short)
end
section
variable {c r : U} {ci : ClassFacts} {n : Nm} {v x : Value}
omit G in
theorem light_text (t : String) : light (mkText t) = true := by unfold mkText; split <;> rfl
/-- A read of a dict that is told gives one whose `fwd` is empty. -/
theorem told_here (is : s.isDict r) : Gives (Any.Told A s F d) (rdDict r) fun e t => e.fwd = none ∧ Any.Told A s F d t := fun w h => by
  refine ⟨?_, Any.held_keeps (fun L => G.read L (r.ref Dict)) w h⟩
  rw [told_kept is] at h
  obtain ⟨e, eu, _⟩ := h
  have ds := told_dicts G (F := F) (d := d) is
  rw [ds.reads e w eu]; exact ((runtime_of G).bare e (ds.right e w eu).1).1
theorem told_class (cls : X.classes c = some ci) : Gives (Any.Told A s F d) (rdCls c) fun e t => (e.hasDict = !(ci.kind &&& 2 == 0) ∧ e.hasSetattr = (ci.kind &&& 4 != 0) ∧ ∀ s, ci.name = some s → shownName e = s) ∧ Any.Told A s F d t :=
  fun w h => ⟨let ⟨_, a, _⟩ := h; G.class_ _ c ci w cls a, Any.held_keeps (fun L => G.read L (c.ref ClassData)) w h⟩
theorem told_back (is : s.isDict r) : Keeps (Any.Told A s F d) ((within LeanPython.VM.Obj LeanPython.VM.takeBack) r) := by
  show Keeps _ (do
    let some f := (← rdDict r).fwd | return
    let x ← rdDict f
    modDict r fun old => { x with slots := old.slots, guard := old.guard, fwd := none } : BaseIO Unit)
  refine Gives.leads (.andThen (told_here G is) fun e w ⟨no, h⟩ => ?_)
  rw [no]; exact h
/-- `dictOf?` of an instance that is told: the cell of its attributes. -/
theorem told_dictOf (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) {p : Value} : Gives (Any.Told A s F d) (dictOf? (.obj (.cls c) r p)) fun o t => o = some r ∧ Any.Told A s F d t := by
  have last : Gives (Any.Told A s F d) (do return some ((← rdDict r).fwd.getD r)) fun o t => o = some r ∧ Any.Told A s F d t :=
    .andThen (told_here G is) fun e w ⟨no, h⟩ => ⟨by rw [no]; rfl, h⟩
  unfold dictOf?
  refine .andThen (told_class G cls) fun e w ⟨⟨hd, _, _⟩, h⟩ => ?_
  rw [simple.2.1] at hd
  simp only [hd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine Gives.bind (P := Any.Told A s F d) (R := Any.Told A s F d) (Q := fun o t => o = some r ∧ Any.Told A s F d t) (Any.held_keeps fun L => G.alone_keeps L r) (fun b => ?_) w h
  cases b with
  | true => exact Gives.bind (told_back G is) fun _ => last
  | false => exact last
/-- A name that the class has not. -/
theorem told_free (cls : X.classes c = some ci) (free : ci.free n) : Gives (Any.Told A s F d) (lookupMro (.cls c) n) fun o t => o = none ∧ Any.Told A s F d t := fun w h => by
  have v : (mroStr c n.h n.s w).val = .unbound := let ⟨_, a, _⟩ := h; G.sought _ c c .unbound ci n _ w cls free.2 a
  have k := Any.held_keeps (fun L => G.sought_keeps L c c .unbound n) w h
  exact ⟨by show ((match (mroStr c n.h n.s w).val with | .unbound => pure none | v => pure (some v) : BaseIO (Option Value)) _).val = _; rw [v]; rfl,
    by show Any.Told A s F d (after (match (mroStr c n.h n.s w).val with | .unbound => pure none | v => pure (some v) : BaseIO (Option Value)) (after (mroStr c n.h n.s) w)); rw [v]; exact k⟩
/-- What an error calls the class of the instance. -/
theorem told_named (cls : X.classes c = some ci) {cn : String} (name : ci.name = some cn) {p : Value} : Gives (Any.Told A s F d) (typeName (.obj (.cls c) r p)) fun o t => o = cn ∧ Any.Told A s F d t := fun w h =>
  let ⟨⟨_, _, q⟩, k⟩ := told_class G cls w h; ⟨q _ name, k⟩
omit G in
/-- A step whose value is known. -/
theorem step_of {α β : Type} {P : World → Prop} {x : BaseIO α} {a : α} {f : α → M β} {w : World} (g : Gives P x fun b t => b = a ∧ P t) (h : P w) : ∃ t, view (liftM x >>= f) w = view (f a) t ∧ P t :=
  let ⟨e, k⟩ := g w h; ⟨_, by simp only [view_bind, view_lift, End.next, e], k⟩

/-- `delattr` of an instance of a simple class, of a name that the class has not: only the dict is asked. -/
theorem told_drop (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) (free : ci.free n) {w : World} (h : Any.Told A s F d w) :
    ∃ t, view (delattr (.obj (.cls c) r .unbound) n) w = view (dropStr r n >>= fun b => if !b then notThere (.obj (.cls c) r .unbound) n.s else pure ()) t ∧ Any.Told A s F d t := by
  obtain ⟨⟨_, st, _⟩, h1⟩ := told_class G cls w h
  rw [simple.2.2.1] at st
  obtain ⟨no, h2⟩ := told_free G cls free _ h1
  obtain ⟨at_, h3⟩ := told_dictOf G cls simple is (p := .unbound) _ h2
  refine ⟨_, ?_, h3⟩
  have one : view (delattr (.obj (.cls c) r .unbound) n) w = view (objDelattr (.obj (.cls c) r .unbound) n) (after (rdCls c) w) := by
    unfold delattr setattr
    simp only [typeOfM, typeOf, view_bind, view_quiet, view_lift (rdCls c), End.next, st, Bool.false_eq_true, ↓reduceIte]
    rfl
  have two (u : World) (no : (lookupMro (.cls c) n u).val = none) : view (objDelattr (.obj (.cls c) r .unbound) n) u = view (objDelattr.plain (.obj (.cls c) r .unbound) n) (after (lookupMro (.cls c) n) u) := by
    unfold objDelattr
    simp only [typeOfM, typeOf, view_bind, view_quiet, view_lift (lookupMro (.cls c) n), End.next, no]
  rw [one, two _ no]
  unfold objDelattr.plain
  simp only [view_bind, view_lift (dictOf? _), End.next, at_]
/-- The place that C finds, where the dict is told as it is. -/
theorem told_spot (is : s.isDict r) (h : n.h = hashOf (key n)) {e : Dict} {w : World} (k : Any.Raw A s F d r e w) (ke : Keyed (pairs e)) :
    (((privately LeanPython.VM.strAtPrim) r n.h n.s w).val = ((place e (key n)).map Nat.toUSize).getD Dict.nowhere ∨ ((privately LeanPython.VM.strAtPrim) r n.h n.s w).val = Dict.unsure) ∧ Any.Raw A s F d r e (after ((privately LeanPython.VM.strAtPrim) r n.h n.s) w) := by
  obtain ⟨c', a, o⟩ := k
  have := G.spot _ r n w is h a (by simpa only [Life.cell, under_same] using ke)
  simp only [Life.cell, under_same] at this
  exact ⟨this, c', G.spot_keeps _ r n w a, o⟩
/-- `dropStr`, for a name that is there. -/
theorem told_dropStr (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) (h : n.h = hashOf (key n)) (there_ : look (s.dicts r) (key n) = some x) :
    Does (Any.Told A s F d) (dropStr r n) true (Any.Told A { s with dicts := under s.dicts r (drop (s.dicts r) (key n)) } F d) := by
  rw [← Any.kept_raw is, told_kept is]
  have ds := told_dicts G (F := F) (d := d) is
  rintro w ⟨e, k, cols, ke, eq⟩
  rw [← eq] at there_ ⊢
  have pl : place e (key n) ≠ none := fun q => by rw [(place_absent e _).1 q] at there_; cases there_
  obtain ⟨i, at_⟩ := Option.ne_none_iff_exists'.1 pl
  obtain ⟨lt, live, l1, -⟩ := place_there e _ i at_
  obtain ⟨small, back⟩ := index_small i (Nat.lt_trans lt (ds.tables.small e (ds.right e w k)))
  obtain ⟨a, b⟩ := erase_pairs e cols (key n) i at_
  obtain ⟨found, k1⟩ := told_spot G is h k ke
  have no : (i.toUSize == Dict.nowhere) = false := by rw [beq_eq_false_iff_ne]; intro q; rw [q] at small; exact nowhere_is.1 small
  have val : e.valAt i.toUSize = x := by
    unfold Dict.valAt; rw [l1, getElem!_pos e.vals i lt] at there_; simpa [back, lt] using there_
  have old : X.quiet s.isList s.isDict x := by obtain ⟨j, m⟩ := look_in there_; exact (ds.right e w k).2.1 x (in_held m)
  have rest (v : Value) (q : X.quiet s.isList s.isDict v) (u : World) (ku : Any.Raw A s F d r e u) : Kept (Any.Raw A s F d r) (drop (pairs e) (key n)) (after (letEnd v) (after (modDict r (·.eraseAt i)) u)) :=
    ⟨_, ds.let_go _ v q _ (ds.write e (·.eraseAt i) u ku (ds.tables.erase e (key n) i (ds.right e u ku) at_)), b, a ▸ keyed_drop _ ke, a⟩
  -- what follows once the place is known
  have tail (u : World) (ku : Any.Raw A s F d r e u) : ∃ t, view (do
      let old ← if ← orderly then pure ((← (r.ref Dict).get).valAt i.toUSize) else pure .unbound
      (r.ref Dict).modify (·.eraseAt i)
      letEnd old
      return true : M Bool) u = .ok true t ∧ Kept (Any.Raw A s F d r) (drop (pairs e) (key n)) t := by
    have k2 := ds.order_keeps e _ ku
    simp only [view_bind, view_lift orderly, End.next]
    cases ord : (orderly u).val with
    | true =>
      have rd := says_of (rdDict r) _ e (ds.reads e _ k2)
      refine ⟨_, ?_, rest x old _ (ds.reads_keeps e _ k2)⟩
      simp only [↓reduceIte, view_bind]
      rw [show view (liftM (r.ref Dict).get : M Dict) _ = _ from rd]
      simp only [End.next, val, view_pure]
      rw [show view (liftM ((r.ref Dict).modify _) : M Unit) _ = _ from view_lift (modDict r (·.eraseAt i)) _]
      simp only [view_lift (letEnd _)]
    | false =>
      refine ⟨_, ?_, rest .unbound (.small rfl) _ k2⟩
      simp only [Bool.false_eq_true, ↓reduceIte, view_pure, End.next, view_bind]
      rw [show view (liftM ((r.ref Dict).modify _) : M Unit) _ = _ from view_lift (modDict r (·.eraseAt i)) _]
      simp only [view_lift (letEnd _)]
  unfold dropStr
  rw [view_withNum]
  rcases found with found | found
  · simp only [at_, Option.map_some, Option.getD_some] at found
    rw [found]
    obtain ⟨t, go, last⟩ := tail _ k1
    refine ⟨t, ?_, last⟩
    rw [← go]
    simp only [no, Bool.false_eq_true, ↓reduceIte, small, back, view_bind, view_pure, End.next]
  · obtain ⟨u, run, ku⟩ := does_askAt (told_adds G (p := .unbound) cls simple is).toFields h ke _ k1
    obtain ⟨t, go, last⟩ := tail u ku
    refine ⟨t, ?_, last⟩
    rw [found, ← go]
    simp only [nowhere_is.2.2.2, Bool.false_eq_true, ↓reduceIte, USize.lt_irrefl, view_bind, run, at_, End.next]
/-- And for one that is not: nothing changes. -/
theorem told_undropped (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) (h : n.h = hashOf (key n)) (none_ : look (s.dicts r) (key n) = none) : Does (Any.Told A s F d) (dropStr r n) false (Any.Told A s F d) := by
  rw [told_kept is]
  rintro w ⟨e, k, cols, ke, eq⟩
  obtain ⟨found, k1⟩ := told_spot G is h k ke
  rw [← eq] at none_
  have pl := (place_absent e _).2 none_
  unfold dropStr
  rw [view_withNum]
  rcases found with found | found
  · simp only [pl, Option.map_none, Option.getD_none] at found
    exact ⟨_, by rw [found]; simp only [beq_self_eq_true, ↓reduceIte, view_pure], e, k1, cols, ke, eq⟩
  · obtain ⟨u, run, ku⟩ := does_askAt (told_adds G (p := .unbound) cls simple is).toFields h ke _ k1
    exact ⟨u, by rw [found]; simp only [nowhere_is.2.2.2, Bool.false_eq_true, ↓reduceIte, USize.lt_irrefl, view_bind, run, pl, End.next, view_pure], e, ku, cols, ke, eq⟩
/-- `dictStr` does not find a name that is not there; it may give up. -/
theorem told_unfound (is : s.isDict r) (h : n.h = hashOf (key n)) (none_ : look (s.dicts r) (key n) = none) (w : World) (k : Any.Told A s F d w) :
    ((dictStr r n.h n.s w).val = .unbound ∨ (dictStr r n.h n.s w).val = .dummy) ∧ Any.Told A s F d (after (dictStr r n.h n.s) w) := by
  obtain ⟨c', a, o⟩ := k
  exact ⟨G.lost _ r r .unbound n w is h a (o r is).2.1 (by rw [show pairs _ = _ from (o r is).2.2]; exact none_), c', G.find_keeps _ r r .unbound n is w a, o⟩
/-- Then `askStr` does not either. -/
theorem told_unasked (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) (h : n.h = hashOf (key n)) (none_ : look (s.dicts r) (key n) = none) :
    Does (Any.Told A s F d) (askStr r n) .unbound (Any.Told A s F d) := fun w k => by
  obtain ⟨one, k1⟩ := told_unfound G is h none_ w k
  unfold askStr
  rcases one with one | one
  · exact ⟨_, by simp only [view_bind, says_of (dictStr r n.h n.s) _ _ one, End.next, view_pure], k1⟩
  · rw [told_kept is] at k1 ⊢
    obtain ⟨e, ke, cols, keyed, eq⟩ := k1
    rw [← eq] at none_
    obtain ⟨u, run, ku⟩ := does_askAt (told_adds G (p := .unbound) cls simple is).toFields h keyed _ ke
    refine ⟨u, ?_, e, ku, cols, keyed, eq⟩
    simp only [view_bind, says_of (dictStr r n.h n.s) _ _ one, End.next]
    show view (do match ← (privately LeanPython.VM.askAt) r n with
      | some i => return (← (r.ref Dict).get).valAt i.toUSize
      | none => return .unbound : M Value) _ = _
    simp only [view_bind, run, (place_absent e _).2 none_, End.next, view_pure]

omit G in
/-- The text of `notThere`, in its two parts, is that of `noAttr`. -/
theorem missing_text (cn a : String) : s!"{s!"'{cn}' object"} has no attribute '{a}'" = s!"'{cn}' object has no attribute '{a}'" := by
  show "'" ++ cn ++ "' object" ++ " has no attribute '" ++ a ++ "'" = "'" ++ cn ++ "' object has no attribute '" ++ a ++ "'"
  rw [String.append_assoc (s₁ := "'" ++ cn) (s₂ := "' object")]; rfl
/-- **`del o.n` for a name that is there**: the pair goes, the others stay in their order, and the value ends once it is out. -/
theorem told_delete (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) (free : ci.free n) (there_ : look (s.dicts r) (key n) = some x) :
    Does (Any.Told A s F d) (delattr (.obj (.cls c) r .unbound) n) () (Any.Told A { s with dicts := under s.dicts r (drop (s.dicts r) (key n)) } F d) := fun w h => by
  obtain ⟨t, run, k⟩ := told_drop G cls simple is free h
  obtain ⟨u, go, k⟩ := told_dropStr G cls simple is free.1 there_ t k
  exact ⟨u, by rw [run, view_bind, go]; simp only [End.next, Bool.not_true, Bool.false_eq_true, ↓reduceIte, view_pure], k⟩
/-- **`del o.n` for one that is not**: an `AttributeError` with its text; the instance is as it was. -/
theorem told_undeleted {ve : U} {cn : String} (error : excT "AttributeError" = .cls ve) (more : 0 < s.left) (cls : X.classes c = some ci) (simple : ci.Simple) (name : ci.name = some cn) (is : s.isDict r)
    (free : ci.free n) (none_ : look (s.dicts r) (key n) = none) :
    Raised (Any.Told A s F d) (delattr (.obj (.cls c) r .unbound) n) fun e t => Thrown (fun s => Any.Told A s F d) s ve #[mkText s!"'{cn}' object has no attribute '{n.s}'"] e t := fun w h => by
  obtain ⟨t, run, k⟩ := told_drop G cls simple is free h
  obtain ⟨u, go, k⟩ := told_undropped G cls simple is free.1 none_ t k
  obtain ⟨who, k⟩ := told_named G cls name (r := r) (p := .unbound) u k
  obtain ⟨z, last, new⟩ := told_throw (α := Unit) G more ve (args := #[mkText s!"'{cn}' object has no attribute '{n.s}'"]) (fun v m => by rw [Array.mem_singleton.1 m]; exact .small (light_text _)) _ k
  refine ⟨z, ?_, new⟩
  rw [run, view_bind, go]
  simp only [End.next, Bool.not_false, ↓reduceIte]
  unfold notThere attrError raise
  rw [error]
  simp only [view_bind, view_lift (typeName _), view_pure, End.next, who]
  rw [← last, ← missing_text]
  simp only [view_bind]; rfl
/-- `getattr?` finds nothing: neither the instance nor its class has the name. -/
theorem told_seek (cls : X.classes c = some ci) (simple : ci.Simple) (is : s.isDict r) (free : ci.free n) (none_ : look (s.dicts r) (key n) = none) :
    Does (Any.Told A s F d) (getattr? (.obj (.cls c) r .unbound) n) none (Any.Told A s F d) := fun w ⟨c', a, o⟩ => by
  obtain ⟨t, seek, a⟩ := G.seek _ c r .unbound ci n w cls simple free is a (o r is).2.1 (by rw [show pairs _ = _ from (o r is).2.2]; exact none_)
  exact ⟨t, valued_is ((base_seek ..).symm.trans seek), c', a, o⟩
/-- `getattr`, for a name that neither the instance nor its class has: `noAttr`. -/
theorem told_noAttr {ve : U} {cn : String} (error : excT "AttributeError" = .cls ve) (more : 0 < s.left) (cls : X.classes c = some ci) (simple : ci.Simple) (tame : X.tame c) (name : ci.name = some cn) (is : s.isDict r)
    (free : ci.free n) (none_ : look (s.dicts r) (key n) = none) :
    Raised (Any.Told A s F d) (getattr (.obj (.cls c) r .unbound) n) fun e t => Thrown (fun s => Any.Told A s F d) s ve #[mkText s!"'{cn}' object has no attribute '{n.s}'"] e t := fun w h => by
  obtain ⟨z, none_there, k6⟩ := told_seek G cls simple is free none_ w h
  obtain ⟨who, k7⟩ := told_named G cls name (r := r) (p := .unbound) z k6
  have new := told_new G more ve (args := #[mkText s!"'{cn}' object has no attribute '{n.s}'"]) (fun v m => by rw [Array.mem_singleton.1 m]; exact .small (light_text _)) (.missing n.s (.inst tame is)) _ k7
  obtain ⟨u, thrown_, new⟩ := told_pends (α := Value) G new
  refine ⟨u, ?_, new⟩
  rw [← thrown_]
  unfold getattr
  simp only [view_bind]
  rw [none_there]
  simp only [End.next, Bool.false_eq_true, ↓reduceIte]
  unfold noAttr
  simp only [view_bind, view_lift (typeName _), Bool.false_eq_true, ↓reduceIte, End.next, who, view_pure, error]
/-- **`o.n` for a name that is not there**: an `AttributeError` with its text, which has the name and the object as attributes; the instance is as it was. `tame`: the exception holds the object. -/
theorem told_lost {ve : U} {cn : String} {P : World → Prop} {fr : Frame} {q : Nat} {o : LeanPython.VM.E} (error : excT "AttributeError" = .cls ve) (more : 0 < s.left) (cls : X.classes c = some ci) (simple : ci.Simple)
    (tame : X.tame c) (name : ci.name = some cn) (is : s.isDict r) (free : ci.free n) (on : F fr ≠ none) (none_ : look (s.dicts r) (key n) = none)
    (obj : Does P (quick evalB fr o) (.obj (.cls c) r .unbound) (Any.Told A s F d)) :
    Raised P (quick evalB fr (.attr q o n)) fun e t => Thrown (fun s => Any.Told A s F d) s ve #[mkText s!"'{cn}' object has no attribute '{n.s}'"] e t := fun w h => by
  obtain ⟨t, run, k⟩ := obj w h
  have own : (ownStr (.obj (.cls c) r .unbound) n.h n.s t).val = .unbound := by
    obtain ⟨c', a, o⟩ := k; exact G.own _ c r .unbound ci n _ t cls free.2 rfl is (o r is).2.1 (by have := (o r is).2.2; rw [show pairs (c' r) = _ from this]; exact none_) a
  have k1 : Any.Told A s F d (after (setPos q) (after (ownStr (.obj (.cls c) r .unbound) n.h n.s) t)) := (Any.held_calls (runtime_of G) on).pos_keeps q _ (Any.held_keeps (fun L => G.own_keeps L c r .unbound n) t k)
  have k2 : Any.Told A s F d (after (clsKind c) _) := Any.held_keeps (fun L => G.kind_keeps L c r .unbound) _ k1
  have k3 : Any.Told A s F d (after (mroStr c n.h n.s) _) := Any.held_keeps (fun L => G.sought_keeps L c r .unbound n) _ k2
  obtain ⟨here, k4⟩ := told_here G is _ k3
  have kind (w) (h : Any.Told A s F d w) : (clsKind c w).val = ci.kind := let ⟨_, a, _⟩ := h; G.kind _ c r .unbound ci w cls a
  have bare (w) (h : Any.Told A s F d w) : (mroStr c n.h n.s w).val = .unbound := let ⟨_, a, _⟩ := h; G.sought _ c r .unbound ci n _ w cls free.2 a
  suffices go : ∃ z, view (fetch (.obj (.cls c) r .unbound) n) (after (setPos q) (after (ownStr (.obj (.cls c) r .unbound) n.h n.s) t)) = view (getattr (.obj (.cls c) r .unbound) n) z ∧ Any.Told A s F d z by
    obtain ⟨z, go, k⟩ := go
    obtain ⟨u, end_, new⟩ := told_noAttr G error more cls simple tame name is free none_ z k
    refine ⟨u, ?_, new⟩
    show view (evalB fr (.attr q o n)) w = _
    rw [← eval.eq_1, attr_eq fr q o n _ w t run own, go, end_]
  obtain ⟨one, k5⟩ := told_unfound G is free.1 none_ _ k4
  unfold fetch
  rcases one with one | one
  · refine ⟨_, ?_, k5⟩
    simp only [view_bind, view_lift (clsKind c), End.next, kind _ k1, simple.1, simple.2.1, Bool.false_eq_true, ↓reduceIte, view_lift (mroStr c n.h n.s), bare _ k2, view_lift (rdDict r), here, Option.isSome_none,
      view_lift (dictStr r n.h n.s), one, view_pure]
  · obtain ⟨z, found, k6⟩ := told_unasked G cls simple is free.1 none_ _ k5
    refine ⟨z, ?_, k6⟩
    simp only [view_bind, view_lift (clsKind c), End.next, kind _ k1, simple.1, simple.2.1, Bool.false_eq_true, ↓reduceIte, view_lift (mroStr c n.h n.s), bare _ k2, view_lift (rdDict r), here, Option.isSome_none,
      view_lift (dictStr r n.h n.s), one, found]
omit G in
/-- `del o.n` in a program: the object, the position, then `delattr`. -/
theorem del_attr_eq {fr : Frame} {q : Nat} {o : LeanPython.VM.E} {v : Value} (w w1 : World) (obj : view (eval fr o) w = .ok v w1) :
    view (delTarget fr (.attr q o n)) w = view (delattr v n) (after (setPos q) w1) := by
  rw [delTarget.eq_def]
  simp only [view_bind, obj, End.next, view_lift (setPos q)]
end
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
open Classical in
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
  spot d n w := (if Odd (w.cells d) n.h then Dict.unsure else ((place (w.cells d) (key n)).map Nat.toUSize).getD Dict.nowhere, w)
  alone _ w := (false, w)
  seek _ _ w := some (none, w)
instance idle_reads (X : Facts) (names : Nat → U) (ve : U) (args : Array Value) : (idle X names ve args).Reads where
  read _ _ := rfl
  outer _ := rfl
  sub _ _ _ := rfl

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
    quiet := fun L w h => by have := h.1.1.2.2.2; show (w.alert || _) = false; rw [h.2.1.2.1]; exact decide_eq_false (by omega)
    untraced := fun _ _ _ => rfl, unwatched := fun _ _ _ => rfl, pos := fun _ _ _ h => h, back := fun _ _ _ _ _ h => h
    handling := fun L v w s h => by show Tells X names _ { w.ends X (· = w.handled) with handled := v }; rw [h.2.old]; exact ⟨h.1, h.2.catch_ s⟩
    outer := fun _ _ _ => rfl, seen := fun _ _ _ h => h, waits := fun L e w h => by show Tells X names L ((storage X).take ((storage X).wait e w)).2; rw [h.2.wait]; exact h
    shape := fun _ _ _ _ _ _ h => h, leave := fun _ _ _ _ _ h => h, dropped := fun L fr w o h => ⟨rfl, ends L fr o w h⟩
    settled := fun L fr w o h => by obtain ⟨σ, is⟩ := Option.ne_none_iff_exists'.1 o; exact (h.1.2.1 fr σ is).2.2
    mark := fun _ _ _ _ _ h => h, data := fun L x w _ h => ⟨h.1, h.2.save fun v q => by rcases q with rfl | rfl <;> exact .small rfl⟩
    trace := fun L fr p t w _ _ _ h => ⟨⟨⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, by have := h.1.1.2.2.2; show L.left - 1 + w.ticks < 1024; omega⟩, h.1.2⟩, h.2.save fun v q => q ▸ .small rfl⟩
    unsave := fun _ _ _ h => ⟨h.1, h.2.less rfl h.2.1.2.2.2 (fun _ q => q) (fun _ q => q) (fun _ q => q) (fun _ _ q => q) fun _ => .inl⟩
    exc_traced := fun _ _ _ _ _ _ _ _ h => h, exc_linked := fun _ _ _ _ _ _ h => h, is_keeps := fun _ _ _ _ h => h, holds_one := fun _ _ _ h => h
    cut := fun _ _ _ _ _ _ h => h, sub := fun _ _ _ _ _ => rfl
    let_go := fun L ve e mild met w h => by show Tells X names L (w.ends X (· = e)); rw [h.2.alone (h.2.met mild met)]; exact h
    exc_aside := fun L x w h => aside_exc names apart X x.args L w h
    raise_new := fun L _ a w h => R.exc_new L a w h, raise_ := fun L _ a w h q _ => R.exc_ L a w h q, puts := fun L c d p e n j v w is _ h _ at_ is' q => by
      have ds := R.dicts L d is
      have t : w.cells d = e := ds.reads e w h
      have := ds.write e (fun e => { e with vals := e.vals.set! j v }) w h ((R.tables L.isList L.isDict).set e _ v j (ds.right e w h) at_ is' q).2
      simp only [member, t, at_]
      split
      · exact .inr <| .inr ⟨rfl, h⟩
      simp only [running, storage, t] at this
      exact .inl ⟨rfl, this⟩
    lost := fun L c d p n w is _ h _ no => by simp only [member, h.1.1.2.1 d is, no]; split <;> simp
    find_keeps := fun _ _ _ _ _ _ _ h => h
    spot := fun L d n w is _ h _ => by simp only [idle, h.1.1.2.1 d is]; split <;> simp
    spot_keeps := fun _ _ _ _ h => h, alone_keeps := fun _ _ _ h => h
    class_ := fun L c ci w cls _ => by simp [makes, recorded, cls, shownName]; intro s q; rw [q]; rfl
    seek := fun _ _ _ _ _ _ w _ _ _ _ h _ _ => ⟨w, rfl, h⟩
    args_ := fun L x a w is h => by show ((w.excs x).getD #[]) = a; rw [h.1.2.2.2.2 x a is]; rfl
    ends := fun L v q w h => by show Tells X names L (w.ends X (· = v)); rw [h.2.alone (h.2.quiet q)]; exact h
    empty := ⟨cols_empty.1, by simp [Dict.empty], bare_empty⟩, dicts := R.dicts, adds := fun _ => R.adds
    begin_ := fun L => (R.shows L).begin_, more_keeps := fun _ _ _ h => h, held_keeps := fun _ _ _ h => h, keys_keeps := fun _ _ _ _ h => h, text_keeps := fun _ _ _ _ h => h
    fill := fun L => (R.shows L).fill, odd := fun L d v _ ke p un w h => ⟨w, rfl, h⟩ }
/-- There is a dict for all pairs of light values, as good as the laws ask. -/
theorem good_of (l : Pairs) (is : ∀ x ∈ l, x.2 ≠ .unbound ∧ light x.1 = true ∧ light x.2 = true) (size : l.length ≤ 0x10000) (X : Facts) (il id : U → Prop) : ∃ d : Dict, X.good Right il id d ∧ pairs d = l := by
  suffices h : ∀ (l m : Pairs) (d : Dict), Cols d → pairs d = m → d.vals.size ≤ m.length → Bare d → (∀ v ∈ d.vals, light v = true) → (∀ k ∈ d.ks, light k = true) →
      (∀ x ∈ l, x.2 ≠ .unbound ∧ light x.1 = true ∧ light x.2 = true) →
      ∃ d : Dict, Cols d ∧ pairs d = m ++ l ∧ d.vals.size ≤ (m ++ l).length ∧ Bare d ∧ (∀ v ∈ d.vals, light v = true) ∧ ∀ k ∈ d.ks, light k = true by
    obtain ⟨d, c, e, s, no, a, b⟩ := h l [] Dict.empty cols_empty.1 cols_empty.2 (by simp [Dict.empty]) bare_empty (by simp [Dict.empty]) (by simp [Dict.empty]) is
    exact ⟨d, ⟨⟨c, by simp at s; omega, no⟩, fun v m => .small (a v m), b⟩, by simpa using e⟩
  intro l
  induction l with
  | nil => intro m d c e s no a b _; exact ⟨d, c, by simpa using e, by simpa using s, no, a, b⟩
  | cons x l ih =>
    intro m d c e s no lv lk is
    obtain ⟨here, h1, h2⟩ := is x (by simp)
    obtain ⟨a, b⟩ := push_pairs d c (hashOf x.1) x.1 x.2 here
    obtain ⟨v', k'⟩ := push_from d c (hashOf x.1) x.1 x.2
    have := push_size d (hashOf x.1) x.1 x.2
    obtain ⟨d', c', e', s', no', r⟩ := ih (m ++ [x]) _ b (by rw [a, e]) (by simp; omega) (push_bare d _ _ _ no) (fun v m => (v' v m).elim (· ▸ h2) (lv v)) (fun k m => (k' k m).elim (· ▸ h1) (lk k)) fun y h => is y (by simp [h])
    exact ⟨d', c', by simpa using e', by simpa using s', no', r⟩
/-- **The worlds of `ground` are not only those where C finds the name**: for any pairs `l`, a dict that is told holds them. If a key is an integer that has the hash of the name `n`, then the three looks of C at `n` give up there, whether `n` is a key or not,
and the write writes nothing. So the laws `puts`, `lost`, `spot` and those of `adds` are proved there too. (That there is such an integer for some names: `LeanPythonTest/Runtime.lean`, by running.) -/
theorem odd_told (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) (l : Pairs) (ke : Keyed l) (is : ∀ x ∈ l, x.2 ≠ .unbound ∧ light x.1 = true ∧ light x.2 = true) (size : l.length ≤ 0x10000) :
    ∃ (L : Life) (r : U) (w : Store), Tells X names L w ∧ L.isDict r ∧ pairs (L.cells r) = l ∧ Keyed (pairs (L.cells r)) ∧ ∀ (n : Nm) (i : Int), .int i ∈ keys l → hashOf (.int i) = n.h → n.h = hashOf (key n) → ∀ c p,
      ((member X c r p).find n w).1 = .dummy ∧ ((idle X names ve args).spot r n w).1 = Dict.unsure ∧ ∀ v, (member X c r p).put n v w = (Dict.unsure, w) := by
  let L : Life := { lists := fun _ => #[], cells := fun _ => .empty, isList := fun _ => False, isDict := fun _ => False, excs := fun _ => none, frames := fun _ => none, depth := 0, left := 1023 }
  let w : Store := { lists := fun _ => #[], cells := fun _ => .empty, held := fun _ => .none, vars := fun _ => Vars.of #[], made := 0, frames := 0, depth := 0, pending := .none, handled := .none, excs := fun _ => none, ticks := 0, alert := false }
  have start : Tells X names L w :=
    ⟨⟨⟨rfl, fun _ _ => rfl, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h), fun _ h => h.elim False.elim (·.elim False.elim fun h => absurd rfl h), fun _ h => h.elim, fun _ _ h => nomatch h⟩,
      ⟨rfl, rfl, rfl, .inl rfl⟩, fun _ => False, fun _ => False, fun _ => False, ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ _ h => h.elim⟩, ⟨fun _ h => h, fun _ h => h, fun _ h => absurd rfl h⟩, fun _ h => h.elim False.elim (·.elim False.elim False.elim),
      fun _ _ h => (nomatch h), fun _ h => h.elim, (fun _ h => nomatch h), nofun, nofun⟩
  obtain ⟨d, good, eq⟩ := good_of l is size X L.isList L.isDict
  have t := (ground names apart X ve args).dict_ L d w start good
  refine ⟨_, _, _, t, .inr rfl, by simp only [Life.cell, under_same]; exact eq, by simp only [Life.cell, under_same]; exact eq ▸ ke, fun n i m e h c p => ?_⟩
  have odd : Odd d n.h := ⟨i, eq ▸ m, e⟩
  have cell : ((makes X names).cellD d w).2.cells ((makes X names).cellD d w).1 = d := under_same ..
  refine ⟨?_, ?_, fun v => ?_⟩
  · simp only [member, cell]; exact ite_eq_left ⟨h, cell.symm ▸ odd⟩
  · simp only [idle, cell]; exact ite_eq_left (cell.symm ▸ odd)
  · simp only [member, cell]; exact ite_eq_left ⟨h, cell.symm ▸ odd⟩
/-- **The law `lost` as it was, without `.dummy`, is refused**: it is false of this machine, if an integer has the hash of a name. -/
theorem old_lost_refused (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) (c : U) (p : Value) (n : Nm) (i : Int) (same_ : hashOf (.int i) = n.h) (text : n.h = hashOf (key n)) :
    ¬∀ (L : Life) c d p (n : Nm) w, L.isDict d → n.h = hashOf (key n) → Tells X names L w → Keyed (pairs (L.cells d)) → Kernel.look (pairs (L.cells d)) (key n) = none → ((member X c d p).find n w).1 = .unbound := fun old => by
  have ne : key n ≠ .int i := by unfold key mkText; split <;> nofun
  obtain ⟨L, r, w, t, is, eq, ke, up⟩ := odd_told names apart X ve args [(.int i, .none)] ⟨by simp [keys, plain], by simp [keys]⟩ (by simp [light]) (by simp)
  have := old L c r p n w is text t ke (by
    have no : same (.int i) (key n) = false := Bool.eq_false_iff.2 fun e => ne ((same_iff rfl (plain_key n)).1 e).symm
    rw [eq]; simp [Kernel.look, no])
  rw [(up n i (by simp [keys]) same_ text c p).1] at this
  cases this
/-- **The law `own` as it was, of any class, is refused**: with `__slots__ = ("s", "__dict__")` and `o.s = 7`, no pair of the dict has the name, and the first look finds 7. The worlds where the laws hold are among them those
where such a dict is told. -/
theorem old_own_refused (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) {c : U} {ci : ClassFacts} (cls : X.classes c = some ci) {n : Nm} {b : Bool} {q : U}
    (slot : ci.has n = some (.desc b q)) : ¬∀ (L : Life) c d p (n : Nm) w, L.isDict d → Keyed (pairs (L.cells d)) → Kernel.look (pairs (L.cells d)) (key n) = none → Tells X names L w → ((member X c d p).own n w).1 = .unbound := fun old => by
  let L : Life := { lists := fun _ => #[], cells := fun _ => .empty, isList := fun _ => False, isDict := fun _ => False, excs := fun _ => none, frames := fun _ => none, depth := 0, left := 1023 }
  let w : Store := { lists := fun _ => #[], cells := fun _ => .empty, held := fun _ => .none, vars := fun _ => Vars.of #[], made := 0, frames := 0, depth := 0, pending := .none, handled := .none, excs := fun _ => none, ticks := 0, alert := false }
  have start : Tells X names L w :=
    ⟨⟨⟨rfl, fun _ _ => rfl, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h), fun _ h => h.elim False.elim (·.elim False.elim fun h => absurd rfl h), fun _ h => h.elim, fun _ _ h => nomatch h⟩,
      ⟨rfl, rfl, rfl, .inl rfl⟩, fun _ => False, fun _ => False, fun _ => False, ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ _ h => h.elim⟩, ⟨fun _ h => h, fun _ h => h, fun _ h => absurd rfl h⟩, fun _ h => h.elim False.elim (·.elim False.elim False.elim),
      fun _ _ h => (nomatch h), fun _ h => h.elim, (fun _ h => nomatch h), nofun, nofun⟩
  let d : Dict := { Dict.empty with slots := #[.int 7] }
  have none_ : pairs d = [] := by simp [pairs, zipped, d, Dict.empty]
  have good : X.good Right L.isList L.isDict d := ⟨⟨⟨⟨by simp [d, Dict.empty], by rw [none_]; rfl, fun i _ h => absurd h (by simp [d, Dict.empty])⟩, by simp [d, Dict.empty]⟩, by simp [d, Dict.empty], rfl, by simp [d, light]⟩, by simp [d, Dict.empty], by simp [d, Dict.empty]⟩
  have t := (ground names apart X ve args).dict_ L d w start good
  have cell : ((makes X names).cellD d w).2.cells ((makes X names).cellD d w).1 = d := under_same ..
  have told : (L.cell ((makes X names).cellD d w).1 d).cells ((makes X names).cellD d w).1 = d := under_same ..
  have := old { L.cell ((makes X names).cellD d w).1 d with isDict := fun u => L.isDict u ∨ u = ((makes X names).cellD d w).1 } c ((makes X names).cellD d w).1 .unbound n _ (.inr rfl) (by simp only [told, none_]; exact keyed_nil) (by simp only [told, none_]; rfl) t
  simp only [member, cls, Option.bind_some, slot, cell] at this
  cases this
/-- **And those of `Stands` with them**: the same machine, the same worlds. -/
theorem stands (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) :
    Any.Stands (running X names ve args) (fun r w => (((X.funcs r).map (·.code.self)).getD .unbound, w)) X (Tells X names) where
  code_is _ _ _ _ is _ := by simp only [is, Option.map_some, Option.getD_some]
end Model

/-- The cells of `n` new empty lists, one after the other, and the world after them. -/
def rowOf {W : Type} (cell : Array Value → W → U × W) : Nat → W → List U × W
  | 0, w => ([], w)
  | n + 1, w => ((cell #[] w).1 :: (rowOf cell n (cell #[] w).2).1, (rowOf cell n (cell #[] w).2).2)
/-- **The laws have no end of cells**: from a world that is told, a machine makes as many lists as one likes, in cells that are all different, none of those that lived, and all alive at the end, where a world is told again. So a machine that has a last cell obeys the
laws only with an `A` that tells none of its worlds, and then they say nothing of it. A model with a finite memory needs other laws: a budget of cells, as `left` is one for the counter of the collector. -/
theorem endless {W : Type} {m : Machine W Frame U} {k : Shop W} {i : U → U → Value → Instance W} {learn : U → U → Step W Bool} {share : U → W → W} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → W → Prop}
    (C : Any.Core m k i learn share X T Easy A) (n : Nat) : ∀ {L : Life} {w : W}, A L w → (rowOf k.cell n w).1.length = n ∧ (rowOf k.cell n w).1.Nodup ∧ (∀ r ∈ (rowOf k.cell n w).1, ¬L.isLive r) ∧
      ∃ L', A L' (rowOf k.cell n w).2 ∧ (∀ r, L.isList r → L'.isList r) ∧ ∀ r ∈ (rowOf k.cell n w).1, L'.isList r := by
  induction n with
  | zero => exact fun h => ⟨rfl, .nil, nofun, _, h, fun _ l => l, nofun⟩
  | succ n ih =>
    intro L w h
    have new := C.list_new L #[] w h
    obtain ⟨len, once, other, L', told, still, all⟩ := ih (C.list_ L #[] w h (by simp))
    refine ⟨congrArg (· + 1) len, List.nodup_cons.2 ⟨fun is => other _ is (.inl (.inr rfl)), once⟩, fun r m => ?_, L', told, fun r l => still r (.inl l), fun r m => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact new
      · intro live
        refine other r m ?_
        rcases live with a | a | a
        · exact .inl (.inl a)
        · exact .inr (.inl a)
        · exact .inr (.inr a)
    · rcases List.mem_cons.1 m with rfl | m
      · exact still _ (.inr rfl)
      · exact all r m

end LeanPython.VM.Kernel
