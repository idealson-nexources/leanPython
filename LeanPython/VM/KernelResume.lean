/- Theorems about `Resume.lean`: a program in Lean hands a call to the evaluator that runs, and goes on. After `KernelCalls.lean`; nothing of the program imports this file.
`docs/resume.md` says what they rest on. -/
import LeanPython.VM.KernelCalls
import LeanPython.VM.Resume
set_option autoImplicit false

namespace LeanPython.VM.Kernel
open M Resume

-- ------------------------------------------------------------
-- Any call, any reading of an attribute
-- ------------------------------------------------------------

/-- **What is handed over is run once.** The outcome is the one of `act`: the same value; or the exception, taken from `pendErr`; and what never ends gives no answer. -/
theorem handOver_eq (act : M Value) (w w1 : World) (clear : says refusal w = .ok none w1) :
    view (handOver act) w = (view act w1).next (fun t => .ok (.raised (raised t)) (after takeErr t)) fun v t => .ok (.value v) t := by
  unfold handOver
  simp only [view_bind, clear, End.next, view_cases]
  cases view act w1 <;> simp only [view_pure]
/-- A refusal has run nothing: the world is the one that `refusal`, which only reads, leaves. -/
theorem handOver_refused (act : M Value) (why : Refusal) (w w1 : World) (not : says refusal w = .ok (some why) w1) : view (handOver act) w = .ok (.refused why) w1 := by
  unfold handOver
  simp only [view_bind, not, End.next, view_pure]
/-- **`hand` is the call, once**, whatever `f` is. -/
theorem hand_eq (f : Value) (args : Array Value) (w w1 : World) (clear : says refusal w = .ok none w1) :
    view (hand f args) w = (view (call f args) w1).next (fun t => .ok (.raised (raised t)) (after takeErr t)) fun v t => .ok (.value v) t := handOver_eq _ w w1 clear
theorem hand_refused (f : Value) (args : Array Value) (why : Refusal) (w w1 : World) (not : says refusal w = .ok (some why) w1) : view (hand f args) w = .ok (.refused why) w1 :=
  handOver_refused _ why w w1 not
/-- **`handRead` is `fetch`, once**, whatever the object and its class are. -/
theorem handRead_eq (o : Value) (n : Nm) (w w1 : World) (clear : says refusal w = .ok none w1) :
    view (handRead o n) w = (view (fetch o n) w1).next (fun t => .ok (.raised (raised t)) (after takeErr t)) fun v t => .ok (.value v) t := handOver_eq _ w w1 clear
theorem handRead_refused (o : Value) (n : Nm) (why : Refusal) (w w1 : World) (not : says refusal w = .ok (some why) w1) : view (handRead o n) w = .ok (.refused why) w1 :=
  handOver_refused _ why w w1 not
/-- `x.n` in a program is this `fetch`, where the first look, `ownStr`, finds nothing: it is for what the object has itself and its class does not hide. -/
theorem attr_eq (fr : Frame) (p : Nat) (x : E) (n : Nm) (o : Value) (w w1 : World) (obj : view (quick evalB fr x) w = .ok o w1) (own : (ownStr o n.h n.s w1).val = .unbound) :
    view (eval fr (.attr p x n)) w = view (fetch o n) (after (setPos p) (after (ownStr o n.h n.s) w1)) := by
  rw [eval.eq_1, evalB.eq_def]
  simp only [view_bind, obj, End.next, says_of (ownStr o n.h n.s) w1 _ own, view_lift (setPos p)]
/-- The same at the beginning: not one step of `code`. -/
theorem enter_refused (f : Value) (args : Array Value) (code : M Value) (why : Refusal) (w w1 : World) (not : says refusal w = .ok (some why) w1) :
    view (enter f args code) w = .ok (.refused why) w1 := by
  unfold enter
  simp only [view_bind, not, End.next, view_pure]

def answer : Except Value Value → Answer | .ok v => .value v | .error e => .raised e
/-- What is known of an answer, and of the world where it comes: it is the value `o`, if there is one, and `B` is true; else it is an exception, which the world decides, and `E` tells of it. -/
def Answered (o : Option Value) (B : World → Prop) (E : Value → World → Prop) (r : Answer) (t : World) : Prop :=
  match o with | some v => r = .value v ∧ B t | none => ∃ e, r = .raised e ∧ E e t

/-- The worlds of `P` are of a thread that may run Python, with some of its stack left, in an interpreter where `funcHook` holds `callFunc`, which an `initialize` of `Eval.lean` puts there. -/
structure Hands (P : World → Prop) : Prop where
  clear : ∀ w, P w → (refusal w).val = none
  clear_keeps : Keeps P refusal
  room : ∀ w, P w → (stackLow w).val = false
  room_keeps : Keeps P stackLow
  hook : ∀ w, P w → (funcHook.get w).val = callFunc
  hook_keeps : Keeps P funcHook.get

section
variable {A B : World → Prop} {r : U} {args : Array Value} {o : Except Value Value}

theorem hand_reaches (hands : Hands A) : ∀ w, A w → ∃ s, A s ∧
    view (hand (.func r) args) w = (view (callFunc r args #[]) s).next (fun t => .ok (.raised (takeErr t).val) (after takeErr t)) fun v t => .ok (.value v) t := by
  intro w aw
  have a1 := hands.clear_keeps w aw
  have a2 := hands.room_keeps _ a1
  have a3 := hands.hook_keeps _ a2
  have same : view (call (.func r) args) (after refusal w) = view (callFunc r args #[]) (after funcHook.get (after stackLow (after refusal w))) := by
    unfold call callKw
    simp only [view_bind, says_of stackLow _ _ (hands.room _ a1), End.next, Bool.false_eq_true, ↓reduceIte, says_of funcHook.get _ _ (hands.hook _ a2)]
  exact ⟨_, a3, by rw [hand_eq _ _ w _ (says_of refusal w _ (hands.clear w aw)), same]⟩
/-- **A function written in Python, called from Lean**: what is known of `callFunc` with these very values is known of `hand`. -/
theorem does_hand (hands : Hands A) (callee : Ends A (callFunc r args #[]) o B) (take : ∀ e, o = .error e → Keeps B takeErr) :
    Does A (hand (.func r) args) (answer o) B := by
  intro w aw
  obtain ⟨s, a3, eq⟩ := hand_reaches hands w aw
  rw [eq]
  cases o with
  | ok v => obtain ⟨t, run, bt⟩ := callee _ a3; exact ⟨t, by rw [run]; rfl, bt⟩
  | error e => obtain ⟨t, run, is, bt⟩ := callee _ a3; exact ⟨_, by rw [run, answer, ← is]; rfl, take e rfl t bt⟩
/-- The same when the exception is one that the world decides. -/
theorem goes_hand {o : Option Value} {E : Value → World → Prop} (hands : Hands A) (callee : Goes A (callFunc r args #[]) o B E) (take : o = none → ∀ e, Keeps (E e) takeErr) :
    Yields A (hand (.func r) args) (Answered o B E) := by
  intro w aw
  obtain ⟨s, a3, eq⟩ := hand_reaches hands w aw
  rw [eq]
  cases o with
  | some v => obtain ⟨t, run, bt⟩ := callee _ a3; exact ⟨_, t, by rw [run]; rfl, rfl, bt⟩
  | none => obtain ⟨t, run, bt⟩ := callee _ a3; exact ⟨_, _, by rw [run]; rfl, _, rfl, take rfl _ t bt⟩

/-- The answer goes on as it came: the value, or **the same exception**, which waits again in `pendErr`. -/
theorem ends_back (taken : Waits) (wait : ∀ e, o = .error e → Keeps A (pendErr.set e)) : Ends A (answer o).back o A := by
  cases o with
  | ok v => exact fun w aw => ⟨w, view_pure v w, aw⟩
  | error e => exact fun w aw => ⟨_, view_throw e w, taken e w, wait e rfl w aw⟩

theorem goes_back {o : Option Value} {E : Value → World → Prop} (taken : Waits) (wait : o = none → ∀ e, Keeps (E e) (pendErr.set e)) (r : Answer) : Goes (Answered o A E r) r.back o A E := by
  cases o with
  | some v => rintro w ⟨rfl, aw⟩; exact ⟨w, view_pure v w, aw⟩
  | none => rintro w ⟨e, rfl, aw⟩; exact ⟨_, view_throw e w, by rw [raised, taken]; exact wait rfl e w aw⟩

/-- A step whose value the world decides, then the rest, for each value. -/
theorem goes_bind {α β : Type} {A C : World → Prop} {x : M α} {k : α → M β} {Y : α → World → Prop} {o : Option β} {E : Value → World → Prop} (one : Yields A x Y)
    (two : ∀ a, Goes (Y a) (k a) o C E) : Goes A (x >>= k) o C E := by
  cases o with
  | some b => intro w aw; obtain ⟨a, t, run, bt⟩ := one w aw; obtain ⟨u, more, cu⟩ := two a t bt; exact ⟨u, by simp only [view_bind, run, End.next, more], cu⟩
  | none => intro w aw; obtain ⟨a, t, run, bt⟩ := one w aw; obtain ⟨u, more, cu⟩ := two a t bt; exact ⟨u, by simp only [view_bind, run, End.next, more], cu⟩
/-- A step whose value is known, then the rest. -/
theorem goes_then {α β : Type} {A B C : World → Prop} {x : M α} {k : α → M β} {a : α} {o : Option β} {E : Value → World → Prop} (one : Does A x a B) (two : Goes B (k a) o C E) :
    Goes A (x >>= k) o C E := by
  cases o with
  | some b => exact does_bind one two
  | none => intro w aw; obtain ⟨t, run, bt⟩ := one w aw; obtain ⟨u, more, cu⟩ := two t bt; exact ⟨u, by simp only [view_bind, run, End.next, more], cu⟩
/-- After an exception nothing of the rest is run. -/
theorem raised_bind {α β : Type} {A : World → Prop} {x : M α} {k : α → M β} {E : Value → World → Prop} (one : Raised A x E) : Raised A (x >>= k) E := by
  intro w aw; obtain ⟨t, run, bt⟩ := one w aw; exact ⟨t, by simp only [view_bind, run, End.next], bt⟩

theorem ends_bind {α β : Type} {A B C : World → Prop} {x : M α} {k : α → M β} {a : α} {o : Except Value β} (one : Does A x a B) (two : Ends B (k a) o C) : Ends A (x >>= k) o C := by
  cases o with
  | ok b => exact does_bind one two
  | error e => intro w aw; obtain ⟨t, run, bt⟩ := one w aw; obtain ⟨u, more, is, cu⟩ := two t bt; exact ⟨u, by simp only [view_bind, run, End.next, more], is, cu⟩
/-- After an exception nothing of the rest is run. -/
theorem raises_bind {α β : Type} {A B : World → Prop} {x : M α} {k : α → M β} {e : Value} (one : Raises A x e B) : Raises A (x >>= k) e B := by
  intro w aw; obtain ⟨t, run, is, bt⟩ := one w aw; exact ⟨t, by simp only [view_bind, run, End.next], is, bt⟩

/-- **The law of composition**: a translated program hands a call over and goes on. It ends as the Python function does, in the worlds where that one ends. -/
theorem ends_hand (hands : Hands A) (taken : Waits) (callee : Ends A (callFunc r args #[]) o B) (unwinds : ∀ e, o = .error e → Keeps B takeErr ∧ Keeps B (pendErr.set e)) :
    Ends A (hand (.func r) args >>= Answer.back) o B :=
  ends_bind (does_hand hands callee fun e h => (unwinds e h).1) (ends_back taken fun e h => (unwinds e h).2)
end

section
variable {A B : World → Prop} {f : Value} {args : Array Value} {code : M Value} {o : Except Value Value}
/-- Begun where nothing refuses and nobody watches, `enter` is `code`: nothing else is run. -/
theorem does_enter (clear : ∀ w, A w → (refusal w).val = none) (clear_keeps : Keeps A refusal) (still : ∀ w, A w → (tracing.get w).val = false) (still_keeps : Keeps A tracing.get)
    (alone : ∀ w, A w → (Mon.watching.get w).val = false) (alone_keeps : Keeps A Mon.watching.get) (ends : Ends A code o B) (take : ∀ e, o = .error e → Keeps B takeErr) :
    Does A (enter f args code) (answer o) B := by
  unfold enter
  refine does_bind (does_read clear clear_keeps) ?_
  simp only
  refine does_bind (does_read still still_keeps) ?_
  refine does_bind (does_read alone alone_keeps) ?_
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  intro w aw
  cases o with
  | ok v => obtain ⟨t, run, bt⟩ := ends w aw; exact ⟨t, by rw [view_cases, run]; exact view_pure _ _, bt⟩
  | error e => obtain ⟨t, run, is, bt⟩ := ends w aw; exact ⟨_, by rw [view_cases, run, answer, ← is]; exact view_pure _ _, take e rfl t bt⟩
end

-- ------------------------------------------------------------
-- A property
-- ------------------------------------------------------------

/-- In the worlds of `P`, the class `c` has at `n` a `property` whose getter is the function `g`, and neither a `__getattribute__` nor a `__getattr__` of its own. -/
structure Property (c : U) (n : Nm) (g : U) (P : World → Prop) : Prop where
  look : ∃ k ac aa pr pd, (k &&& 1 == 1) = false ∧ (k &&& 8 == 0) = true ∧ exactly ac propT = true ∧ pd.get = .func g ∧ (∀ w, P w → (clsKind c w).val = k) ∧
    (∀ w, P w → (mroStr c n.h n.s w).val = .obj ac aa (.prop pr)) ∧ (∀ w, P w → ((pr.ref PropData).get w).val = pd) ∧ Keeps P (pr.ref PropData).get
  kind_keeps : Keeps P (clsKind c)
  found_keeps : Keeps P (mroStr c n.h n.s)

/-- The exception that a property raises goes on as it is: it is no `AttributeError`, which the reading of an attribute looks at (`__getattr__`, the name put in the exception). -/
structure Through (e : Value) (B : World → Prop) : Prop where
  take : Keeps B takeErr
  other : ∀ w, B w → (isExc e "AttributeError" w).val = false
  other_keeps : Keeps B (isExc e "AttributeError")
  wait : Keeps B (pendErr.set e)

theorem view_quiet {α : Type} (a : α) (w : World) : view (liftM (pure a : BaseIO α) : M α) w = .ok a w := view_lift (pure a : BaseIO α) w

section
variable {A B : World → Prop} {c d g : U} {n : Nm} {p : Value} {o : Except Value Value}
theorem property_reaches (prop : Property c n g A) (hands : Hands A) (w : World) (aw : A w) : ∃ t, A t ∧ view (fetch (.obj (.cls c) d p) n) w =
    (view (callFunc g #[.obj (.cls c) d p] #[]) t).next (fun t => view (fetchLast .unbound c (.obj (.cls c) d p) n (takeErr t).val) (after takeErr t)) .ok := by
  obtain ⟨k, ac, aa, pr, pd, k1, k8, ex, gt, kind, found, held, held_keeps⟩ := prop.look
  have a1 := prop.kind_keeps w aw
  have a2 := prop.found_keeps _ a1
  have a3 := held_keeps _ a2
  have a4 := hands.room_keeps _ a3
  refine ⟨_, hands.hook_keeps _ a4, ?_⟩
  unfold fetch call callKw
  simp only [view_bind, view_quiet, says_of (clsKind c) _ _ (kind w aw), End.next, k1, k8, says_of (mroStr c n.h n.s) _ _ (found _ a1), ex, ↓reduceIte, Bool.false_eq_true,
    says_of (pr.ref PropData).get _ _ (held _ a2), gt, view_cases, says_of stackLow _ _ (hands.room _ a3), says_of funcHook.get _ _ (hands.hook _ a4)]
  cases view (callFunc g #[.obj (.cls c) d p] #[]) (after funcHook.get (after stackLow (after (pr.ref PropData).get (after (mroStr c n.h n.s) (after (clsKind c) w)))))
    <;> simp only [view_pure] <;> rfl
/-- What `fetch` does with the exception `e` of the getter: it goes on. -/
theorem Through.goes_on {e f : Value} (passes : Through e B) (o : Value) (u : World) (is : (takeErr u).val = e) (b : B u) :
    ∃ t, view (fetchLast f c o n (takeErr u).val) (after takeErr u) = .err (after (pendErr.set e) t) ∧ B (after (pendErr.set e) t) := by
  have b1 := passes.take u b
  refine ⟨after (isExc e "AttributeError") (after takeErr u), ?_, passes.wait _ (passes.other_keeps _ b1)⟩
  rw [is]
  unfold fetchLast
  simp only [view_bind, says_of (isExc e "AttributeError") _ _ (passes.other _ b1), End.next, Bool.not_false, ↓reduceIte, view_throw]
/-- **Reading a property calls its getter with the object**, once, and ends as it does. -/
theorem ends_property (prop : Property c n g A) (hands : Hands A) (taken : Waits) (callee : Ends A (callFunc g #[.obj (.cls c) d p] #[]) o B) (passes : ∀ e, o = .error e → Through e B) :
    Ends A (fetch (.obj (.cls c) d p) n) o B := by
  have go := property_reaches (d := d) (p := p) prop hands
  cases o with
  | ok v => intro w aw; obtain ⟨t, a, eq⟩ := go w aw; obtain ⟨u, run, b⟩ := callee t a; exact ⟨u, by rw [eq, run]; rfl, b⟩
  | error e =>
    intro w aw; obtain ⟨t, a, eq⟩ := go w aw; obtain ⟨u, run, is, b⟩ := callee t a
    obtain ⟨z, last, bt⟩ := (passes e rfl).goes_on (f := .unbound) (c := c) (n := n) (.obj (.cls c) d p) u is b
    exact ⟨after (pendErr.set e) z, by rw [eq, run]; simp only [End.next]; exact last, taken e _, bt⟩
/-- The same when the exception is one that the world decides: the reader has the one of the getter. -/
theorem goes_property {o : Option Value} {E : Value → World → Prop} (prop : Property c n g A) (hands : Hands A) (taken : Waits) (callee : Goes A (callFunc g #[.obj (.cls c) d p] #[]) o B E)
    (passes : o = none → ∀ e, Through e (E e)) : Goes A (fetch (.obj (.cls c) d p) n) o B E := by
  have go := property_reaches (d := d) (p := p) prop hands
  cases o with
  | some v => intro w aw; obtain ⟨t, a, eq⟩ := go w aw; obtain ⟨u, run, b⟩ := callee t a; exact ⟨u, by rw [eq, run]; rfl, b⟩
  | none =>
    intro w aw; obtain ⟨t, a, eq⟩ := go w aw; obtain ⟨u, run, b⟩ := callee t a
    obtain ⟨z, last, bt⟩ := (passes rfl _).goes_on (f := .unbound) (c := c) (n := n) (.obj (.cls c) d p) u rfl b
    exact ⟨after (pendErr.set (raised u)) z, by rw [eq, run]; simp only [End.next]; exact last, by rw [raised, taken]; exact bt⟩

/-- **A property, read from Lean**: what is known of its getter, called with this very object, is known of `handRead`. -/
theorem does_handRead (prop : Property c n g A) (hands : Hands A) (taken : Waits) (callee : Ends A (callFunc g #[.obj (.cls c) d p] #[]) o B) (passes : ∀ e, o = .error e → Through e B) :
    Does A (handRead (.obj (.cls c) d p) n) (answer o) B := by
  have read := ends_property (n := n) prop hands taken callee passes
  intro w aw
  have a1 := hands.clear_keeps w aw
  rw [handRead_eq _ _ w _ (says_of refusal w _ (hands.clear w aw))]
  cases o with
  | ok v => obtain ⟨t, run, bt⟩ := read _ a1; exact ⟨t, by rw [run]; rfl, bt⟩
  | error e => obtain ⟨t, run, is, bt⟩ := read _ a1; exact ⟨_, by rw [run, answer, ← is]; rfl, (passes e rfl).take t bt⟩
theorem goes_handRead {o : Option Value} {E : Value → World → Prop} (prop : Property c n g A) (hands : Hands A) (taken : Waits)
    (callee : Goes A (callFunc g #[.obj (.cls c) d p] #[]) o B E) (passes : o = none → ∀ e, Through e (E e)) : Yields A (handRead (.obj (.cls c) d p) n) (Answered o B E) := by
  have read := goes_property (n := n) prop hands taken callee passes
  intro w aw
  have a1 := hands.clear_keeps w aw
  rw [handRead_eq _ _ w _ (says_of refusal w _ (hands.clear w aw))]
  cases o with
  | some v => obtain ⟨t, run, bt⟩ := read _ a1; exact ⟨_, t, by rw [run]; rfl, rfl, bt⟩
  | none => obtain ⟨t, run, bt⟩ := read _ a1; exact ⟨_, _, by rw [run]; rfl, _, rfl, (passes rfl _).take t bt⟩
/-- **Composition**: a translated program reads a property and goes on. -/
theorem ends_handRead (prop : Property c n g A) (hands : Hands A) (taken : Waits) (callee : Ends A (callFunc g #[.obj (.cls c) d p] #[]) o B) (passes : ∀ e, o = .error e → Through e B) :
    Ends A (handRead (.obj (.cls c) d p) n >>= Answer.back) o B :=
  ends_bind (does_handRead prop hands taken callee passes) (ends_back taken fun e h => (passes e h).wait)
end

-- ------------------------------------------------------------
-- A list on both sides
-- ------------------------------------------------------------

/-- A translated program, with the list `a`, that is
```
def around(f, a, x):
    a.append(x)
    a.append(f(a))
    return len(a)
```
It gives `f` the list itself, and reads it again after the call. -/
def around (f : Value) (a : U) (x : Value) : M Value := do
  listPush a x
  let z ← (← hand f #[.list a]).back
  listPush a z
  return .int (← rdList a).size

/-- `C m`: the translated program runs, and the list `a` holds `m`. The law of `listPush` has the bounds of `Grows`. There is no frame: a program in Lean has none. -/
structure Shares (a : U) (Fit : Value → Prop) (C : Array Value → World → Prop) : Prop where
  hands : ∀ m, Hands (C m)
  push : ∀ m v, m.size < 0x20000 → Fit v → Does (C m) (listPush a v) () (C (m.push v))
  holds : ∀ m w, C m w → (rdList a w).val = m
  holds_keeps : ∀ m, Keeps (C m) (rdList a)
  take : ∀ m, Keeps (C m) takeErr
  wait : ∀ m e, Keeps (C m) (pendErr.set e)

section
variable {f a : U} {Fit : Value → Prop} {C : Array Value → World → Prop} {l m : Array Value} {x : Value}

/-- **A write, a call, a write**: whatever `f` makes of the list, `m`, begun with `l + [x]`, the program goes on from `m`; the last append stands after what `f` wrote. -/
theorem around_returns {z : Value} (shares : Shares a Fit C) (taken : Waits) (short : l.size < 0x20000) (short' : m.size < 0x20000) (fits : Fit x) (fits' : Fit z)
    (callee : Does (C (l.push x)) (callFunc f #[.list a] #[]) z (C m)) : Does (C l) (around (.func f) a x) (.int (m.size + 1)) (C (m.push z)) := by
  have called : Does (C (l.push x)) (hand (.func f) #[.list a] >>= Answer.back) z (C m) := ends_hand (o := .ok z) (shares.hands _) taken callee fun _ => nofun
  have size : (.int ((m.push z).size : Int) : Value) = .int (m.size + 1) := by simp
  rw [← size]
  unfold around
  refine does_bind (shares.push l x short fits) ?_
  rw [← bind_assoc]
  exact does_bind called (does_bind (shares.push m z short' fits') (does_bind (does_read (shares.holds _) (shares.holds_keeps _)) (does_pure _)))
/-- **An exception comes back as one**: the object that `f` raised, whichever it is; what was written before the call and by the call is kept, and nothing after it is run. -/
theorem around_raises {X : Value → Prop} (shares : Shares a Fit C) (taken : Waits) (short : l.size < 0x20000) (fits : Fit x)
    (callee : Raised (C (l.push x)) (callFunc f #[.list a] #[]) fun e t => X e ∧ C m t) : Raised (C l) (around (.func f) a x) fun e t => X e ∧ C m t := by
  have called : Raised (C (l.push x)) (hand (.func f) #[.list a] >>= Answer.back) fun e t => X e ∧ C m t :=
    goes_bind (o := none) (C := C m) (goes_hand (o := none) (B := C m) (shares.hands _) callee fun _ _ => .told fun _ => shares.take m)
      (goes_back (o := none) taken fun _ e => .told fun _ => shares.wait m e)
  unfold around
  refine goes_then (o := none) (C := C m) (shares.push l x short fits) ?_
  rw [← bind_assoc]
  exact raised_bind called
end
end LeanPython.VM.Kernel
