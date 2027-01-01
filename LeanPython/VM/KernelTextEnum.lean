/- `enumerate(s)` for a text, from the call: what `enumerate.__new__` holds (`Containers.enumCall`, `newFn`, `Containers.enumNew`) is followed down to three new cells, the iterator of the text, the tuple that is given last, and the iterator itself. What is asked of
new cells, and of a body that runs beside them, is `NewTurns`. After `KernelTextLoop.lean`; nothing of the program imports this file (`docs/text-loop.md`). -/
import LeanPython.VM.KernelTextLoop
import LeanPython.VM.KernelRanged
import LeanPython.VM.KernelExc
import LeanPython.VM.KernelMethod
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp CmpOp)

-- ------------------------------------------------------------
-- A class of the interpreter whose `__new__` does all
-- ------------------------------------------------------------

/-- What is true of such a class whatever the world: its record, its `__new__`, and its `__init__`, which is the one of `object`. As `RangeRecords`, without what is of `range` only. -/
structure PlainRecords (c : U) (cd : ClassData) (newD initD : NFn) : Prop where
  meta_ : cd.mcls = .unbound
  native : cd.native = false
  noNew : cd.noNew = false
  tpNew : cd.tpNew = .unbound
  mixed : cd.mixed = false
  builtin : cd.builtin = true
  keeps : newD.keeps = false
  owner : isCls newD.owner objectT = false
  owner' : isCls initD.owner objectT = true
  others : ∀ t ∈ [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT], isCls (.cls c) t = false

/-- And what is read of it in the worlds of `P`. -/
structure Plainly (c : U) (cd : ClassData) (new init : U) (newD initD : NFn) (k : Nat) (P : World → Prop) : Prop extends PlainRecords c cd newD initD where
  room : ∀ w, P w → (stackLow w).val = false
  room_keeps : Keeps P stackLow
  cls : ∀ w, P w → (rdCls c w).val = cd
  cls_keeps : Keeps P (rdCls c)
  new_ : ∀ w, P w → (lookupMro (.cls c) "__new__" w).val = some (.bi "__new__" 0 new)
  new_keeps : Keeps P (lookupMro (.cls c) "__new__")
  init_ : ∀ w, P w → (lookupMro (.cls c) "__init__" w).val = some (.bi "__init__" k init)
  init_keeps : Keeps P (lookupMro (.cls c) "__init__")
  newD_ : ∀ w, P w → (rdFn new w).val = newD
  newD_keeps : Keeps P (rdFn new)
  initD_ : ∀ w, P w → (rdFn init w).val = initD
  initD_keeps : Keeps P (rdFn init)

theorem yields_bind {α β : Type} {P Q : World → Prop} {x : M α} {k : α → M β} {a : α} {R : β → World → Prop} (one : Does P x a Q) (two : Yields Q (k a) R) : Yields P (x >>= k) R := by
  intro w pw; obtain ⟨t, run, qt⟩ := one w pw; obtain ⟨b, u, more, r⟩ := two t qt
  exact ⟨b, u, by simp only [view_bind, run, End.next, more], r⟩

section
variable {c : U} {cd : ClassData} {new init : U} {newD initD : NFn} {k : Nat} {P : World → Prop} {v : Value} {R : Value → World → Prop}
/-- **The call of such a class with one argument is the call of the function that its `__new__` holds**: nothing else runs, before or after. -/
theorem plain_instantiate (h : Plainly c cd new init newD initD k P) (made : Yields P (newD.fn (consArr (.cls c) #[v]) #[]) R) : Yields P (instantiate (.cls c) #[v] #[]) R := by
  have o (t : Value) (m : t ∈ [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT]) : isCls (.cls c) t = false := h.others t m
  have cls : Does P (liftM (rdCls c)) cd P := does_read h.cls h.cls_keeps
  unfold instantiate instantiate.ofOne instantiate.ofNone instantiate.newOf_ instantiate.initOf instantiate.common instantiate.maker instantiate.newIsAll
  have slow : convQuick (.cls c) v = none := by
    have a := o intT (by simp); have b := o strT (by simp); have e := o floatT (by simp)
    unfold convQuick; split <;> simp [a, b, e]
  simp [slow, o, -bind_pure_comp]
  refine yields_bind (does_read h.new_ h.new_keeps) ?_
  simp [-bind_pure_comp]
  refine yields_bind (objectFn _ _ _ _ _ h.newD_ h.newD_keeps) ?_
  simp [h.owner, -bind_pure_comp]
  refine yields_bind cls ?_
  simp [h.noNew, h.tpNew, -bind_pure_comp]
  refine yields_bind (does_read h.init_ h.init_keeps) ?_
  simp [-bind_pure_comp]
  refine yields_bind (does_read h.newD_ h.newD_keeps) ?_
  simp [h.keeps, -bind_pure_comp]
  have same : Does P (liftM (instantiate.isAbstract (.cls c)) : M Bool) (cd.abstract || cd.hadNew) P := by
    refine does_read (fun w pw => ?_) fun w pw => h.cls_keeps w pw
    show ((rdCls c w).val.abstract || (rdCls c w).val.hadNew) = _
    rw [h.cls w pw]
  refine yields_bind same ?_
  refine yields_bind cls ?_
  simp [h.mixed, -bind_pure_comp]
  refine yields_bind cls ?_
  simp [h.builtin, -bind_pure_comp]
  refine yields_bind (objectFn _ _ _ _ _ h.initD_ h.initD_keeps) ?_
  simp [h.owner', -bind_pure_comp]
  unfold callKw
  refine yields_bind (does_read h.room h.room_keeps) ?_
  simp [-bind_pure_comp]
  exact yields_bind (does_read h.newD_ h.newD_keeps) made

theorem plain_any (h : Plainly c cd new init newD initD k P) (made : Yields P (newD.fn (consArr (.cls c) #[v]) #[]) R) : Yields P (callAny (.cls c) #[v] #[]) R := by
  have cls : Does P (liftM (rdCls c)) cd P := does_read h.cls h.cls_keeps
  unfold callAny
  simp [-bind_pure_comp]
  refine yields_bind cls ?_
  simp [h.meta_, h.others typeT (by simp), callAny.make, -bind_pure_comp]
  refine yields_bind cls ?_
  simp [h.native, -bind_pure_comp]
  exact plain_instantiate h made

/-- **`f(x)`** where `f` is the name of such a class, from the name to what the call gives. -/
theorem plain_call {fr : Frame} {A : World → Prop} {p : Nat} {f x : E} (h : Plainly c cd new init newD initD k P) (calls : Calls fr P) (fn : Does A (quick evalB fr f) (.cls c) P) (arg : Does P (quick evalB fr x) v P)
    (made : Yields P (newD.fn (consArr (.cls c) #[v]) #[]) R) : Yields A (eval fr (.call p f #[x])) R := by
  rw [eval.eq_1, evalB.eq_def]
  simp only
  refine yields_bind fn ?_
  simp [h.others, -bind_pure_comp]
  refine yields_bind (does_read (calls.empty _ _) (calls.empty_keeps _ _)) ?_
  rw [callArgs.eq_1]
  refine yields_bind (a := #[v]) (Q := P) ?_ ?_
  · intro w pw; obtain ⟨t, one, pt⟩ := arg w pw
    exact ⟨t, by rw [args_ok (l := [x]) (.cons one (.nil _)) 0 #[] rfl]; rfl, pt⟩
  refine yields_bind (a := ()) (Q := P) (fun w pw => ⟨_, view_lift (setPos p) w, calls.pos_keeps p w pw⟩) ?_
  rw [callV.eq_def]
  refine yields_bind (does_read calls.quiet calls.quiet_keeps) ?_
  simp [-bind_pure_comp]
  refine yields_bind (does_read h.room h.room_keeps) ?_
  simp [-bind_pure_comp]
  exact plain_any h made
end

-- ------------------------------------------------------------
-- What `enumerate.__new__` does of a text
-- ------------------------------------------------------------

/-- The signature of `enumerate`, as `initIters` writes it. -/
abbrev enumSig : String := "iterable, start=0"
theorem signed_enum : Signed enumSig 1 2 := .of (by decide)
/-- **The function that `enumerate.__new__` holds**, by its names. `cn`: what its messages call it. -/
def enumFn (cn : String) : Fn := Containers.enumCall (newFn enumT (Thunk.mk fun _ => parseSig enumSig) cn Containers.enumNew)

def textIter : String := "str_ascii_iterator"
/-- The three cells that `enumerate(s)` makes, in their order, each in the world that the one before has left. -/
noncomputable def cellI (s : String) (w : World) : U := (mkU (Iter.str s ⟨0⟩) w).val  -- one form: an iterator
noncomputable def world1 (s : String) (w : World) : World := after (mkU (Iter.str s ⟨0⟩)) w  -- one form: an iterator
noncomputable def cellL (s : String) (w : World) : Cell (Array Value) := (mkCell #[] (world1 s w)).val
noncomputable def world2 (s : String) (w : World) : World := after (mkCell (#[] : Array Value)) (world1 s w)
noncomputable def cellE (s : String) (w : World) : U := (mkU (Iter.enum (.iter textIter (cellI s w)) 0 (cellL s w)) (world2 s w)).val
noncomputable def world3 (s : String) (w : World) : World := after (mkU (Iter.enum (.iter textIter (cellI s w)) 0 (cellL s w))) (world2 s w)

theorem ascii_length {s : String} (h : Ascii s.toList) : (s.length == s.utf8ByteSize) = true := by rw [h.length, ← String.length_toList]; simp
theorem getIter_text {s : String} (h : Ascii s.toList) (w : World) : view (getIter (mkText s)) w = .ok (.iter textIter (cellI s w)) (world1 s w) := by
  obtain ⟨p, text⟩ := h.text
  rw [text]; unfold getIter
  rw [iterOpt.eq_def]
  simp only [view_bind, End.next, ascii_length h, ↓reduceIte, mkIter, view_pure]
  rfl

/-- **`enumerate.__new__(enumerate, s)`**: the three cells, and nothing else. -/
theorem enum_made {cn : String} {c : U} (is : enumT = .cls c) {s : String} (h : Ascii s.toList) (w : World) :
    view (enumFn cn (consArr (.cls c) #[mkText s]) #[]) w = .ok (.iter "enumerate" (cellE s w)) (world3 s w) := by
  have self : isCls (.cls c) enumT = true := by rw [is]; simp [isCls]
  have b : bindSig cn cn (Thunk.mk fun _ => parseSig enumSig).get #[mkText s] #[] = pure #[mkText s, .unbound] := by
    have : (Thunk.mk fun _ => parseSig enumSig).get = parseSig enumSig := rfl
    rw [this, bindSig, signed_enum.least_, signed_enum.npos, signed_enum.names, padArr_eq]
    rfl
  rw [consArr_eq, enumFn]
  unfold Containers.enumCall newFn Containers.enumNew
  have rest : restArr #[Value.cls c, mkText s] = #[mkText s] := restArr_cons _ #[mkText s]
  have positional : (Thunk.mk fun _ => parseSig enumSig).get.posonly = 0 := by decide
  have same : isCls enumT enumT = true := by rw [is]; simp [isCls]
  simp [self, rest, positional, b, wrapAs, same, mkIter, -bind_pure_comp]
  rw [view_bind, getIter_text h]
  simp only [End.next, view_bind, view_lift]
  rfl

-- ------------------------------------------------------------
-- Of any machine
-- ------------------------------------------------------------

/-- **What a run must know of such a class, besides `Ground`**: three values that are read, the same wherever something is told. As `Any.Ranged`. -/
structure Any.PlainSeen {W : Type} (k : Shop W) (X : Facts) (A : Life → W → Prop) (c : U) (cd : ClassData) (new init : U) (newD initD : NFn) (n : Nat) : Prop extends PlainRecords c cd newD initD where
  newR : X.records new = some newD
  initR : X.records init = some initD
  cls : ∀ (L : Life) w, A L w → (k.cls c w).1 = cd
  new_ : ∀ (L : Life) w, A L w → (k.new_ c w).1 = some (.bi "__new__" 0 new)
  init_ : ∀ (L : Life) w, A L w → (k.init_ c w).1 = some (.bi "__init__" n init)
abbrev PlainSeen (X : Facts) (A : Life → World → Prop) : U → ClassData → U → U → NFn → NFn → Nat → Prop := Any.PlainSeen shop X A

/-- **An iterator that `enumerate` has made of a text, beside what is told**: `I q n` says what its two cells hold (`q`, `n`: as in `Counted`). `beside`: what the laws of `Ground` tell of a body that runs leaves the two cells as they are. `counted`: a turn leaves
what is told as it is. `c`, `i`, `last`: the cells. -/
structure Turns (X : Facts) (T : Dict → Prop) (Easy : Value → Prop) (A : Life → World → Prop) (c i : U) (name : String) (last : Cell (Array Value)) (s : String) (I : Option Nat → Nat → World → Prop) : Prop where
  beside : ∀ q n, Ground X T Easy fun L w => A L w ∧ I q n w
  counted : ∀ L, Counted c i name last s fun q n w => A L w ∧ I q n w
/-- **The law of a new iterator**, a candidate (`docs/text-loop.md`): the three cells that `enumerate(s)` makes of an ASCII text, where three objects more can be made, are cells of their own: the iterator stands before the first character, and what was told is told. -/
def NewTurns (X : Facts) (T : Dict → Prop) (Easy : Value → Prop) (A : Life → World → Prop) : Prop := ∀ (s : String) (L : Life) w, Ascii s.toList → 3 ≤ L.left → A L w →
  ∃ I, Turns X T Easy A (cellE s w) (cellI s w) textIter (cellL s w) s I ∧ A (L.less 3) (world3 s w) ∧ I (some 0) 0 (world3 s w)

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} {s : Stock} {F : Frame → Option Vars} {d : Nat}
/-- What is told beside something that the stock does not speak of. -/
theorem told_and {W : Type} {A : Life → W → Prop} {I : W → Prop} : Any.Told (fun L w => A L w ∧ I w) s F d = fun w => Any.Told A s F d w ∧ I w := by
  funext w; apply propext
  exact ⟨fun ⟨c, ⟨a, i⟩, o⟩ => ⟨⟨c, a, o⟩, i⟩, fun ⟨⟨c, a, o⟩, i⟩ => ⟨c, ⟨a, i⟩, o⟩⟩
/-- `Counted` for what is told of a stock. -/
theorem told_counted {c i : U} {name : String} {last : Cell (Array Value)} {x : String} {I : Option Nat → Nat → World → Prop} (h : ∀ L, Counted c i name last x fun q n w => A L w ∧ I q n w) (s : Stock) (F : Frame → Option Vars) (d : Nat) :
    Counted c i name last x fun q n => Any.Told (fun L w => A L w ∧ I q n w) s F d where
  quiet := fun q n w ⟨_, a, _⟩ => (h _).quiet q n w a
  quiet_keeps := fun q n w ⟨e, a, o⟩ => ⟨e, (h _).quiet_keeps q n w a, o⟩
  room := fun q n w ⟨_, a, _⟩ => (h _).room q n w a
  room_keeps := fun q n w ⟨e, a, o⟩ => ⟨e, (h _).room_keeps q n w a, o⟩
  quick := fun k w ⟨e, a, o⟩ => ((h _).quick k w a).imp (fun ⟨x, y⟩ => ⟨x, e, y, o⟩) fun ⟨l, x, y⟩ => ⟨l, x, e, y, o⟩
  outer := fun q n w ⟨_, a, _⟩ => (h _).outer q n w a
  inner := fun k n w ⟨_, a, _⟩ => (h _).inner k n w a
  moves := fun k l w ⟨e, a, o⟩ => ⟨e, (h _).moves k l w a, o⟩
  counts := fun k l w ⟨e, a, o⟩ => ⟨e, (h _).counts k l w a, o⟩
  finish := fun w ⟨e, a, o⟩ => ⟨e, (h _).finish w a, o⟩
  lends := fun k l w ⟨e, a, o⟩ => ⟨e, (h _).lends k l w a, o⟩
  puts := fun k l w ⟨e, a, o⟩ => ⟨e, (h _).puts k l w a, o⟩

variable (G : Ground X T Easy A) {c : U} {cd : ClassData} {new init : U} {newD initD : NFn} {n : Nat}
include G
/-- All of `Plainly`, wherever something is told. -/
theorem told_plainly (H : PlainSeen X A c cd new init newD initD n) (s : Stock) (F : Frame → Option Vars) (d : Nat) : Plainly c cd new init newD initD n (Any.Told A s F d) := {
  H.toPlainRecords with
  room := Any.held_is fun _ => (G.hands _).room, room_keeps := Any.held_keeps fun L => (G.hands L).room_keeps
  cls := Any.held_is fun _ => H.cls _, cls_keeps := Any.held_keeps fun L => G.read L (c.ref ClassData)
  new_ := Any.held_is fun _ => H.new_ _, new_keeps := told_look G c "__new__"
  init_ := Any.held_is fun _ => H.init_ _, init_keeps := told_look G c "__init__"
  newD_ := Any.held_is fun _ w a => G.record _ _ _ w H.newR a, newD_keeps := Any.held_keeps fun L => G.record_keeps L new
  initD_ := Any.held_is fun _ w a => G.record _ _ _ w H.initR a, initD_keeps := Any.held_keeps fun L => G.record_keeps L init }

/-- **`enumerate(x)`** for an ASCII text `x`, from the name to the iterator: it is new, it stands before the first character, and what was told is told. In the place of `Begins`, which was a law. -/
theorem told_enumerate (N : NewTurns X T Easy A) (H : PlainSeen X A c cd new init newD initD n) {cn : String} (is : enumT = .cls c) (fn : newD.fn = enumFn cn) {P : World → Prop} {fr : Frame} (on : F fr ≠ none) (more : 3 ≤ s.left) {x : String} (ascii : Ascii x.toList)
    {p : Nat} {f e : E} (name : Does P (quick evalB fr f) (.cls c) (Any.Told A s F d)) (arg : Does (Any.Told A s F d) (quick evalB fr e) (mkText x) (Any.Told A s F d)) :
    Yields P (eval fr (.call p f #[e])) fun v t => ∃ u i last I, v = .iter "enumerate" u ∧ Turns X T Easy A u i textIter last x I ∧ Any.Told (fun L w => A L w ∧ I (some 0) 0 w) (s.less 3) F d t := by
  refine plain_call (told_plainly G H s F d) (calls_iff.2 (Any.held_calls (runtime_of G) on)) name arg fun w ⟨e, a, o⟩ => ?_
  obtain ⟨I, turns, a3, i0⟩ := N x _ w ascii more a
  exact ⟨_, _, by rw [fn]; exact enum_made is ascii w, _, _, _, I, rfl, turns, e, ⟨a3, i0⟩, o⟩
end
end LeanPython.VM.Kernel
