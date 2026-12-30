/- Theorems about the evaluator that runs: the expression `f(…)`, a function that calls another one and gives it a list, an exception through two frames, and the call of `range`. After
`KernelFinally.lean`; nothing of the program imports this file. `docs/kernel.md` says what they rest on. -/
import LeanPython.VM.KernelFinally
import LeanPython.VM.Containers
set_option autoImplicit false

namespace LeanPython.VM.Kernel
open M

-- ------------------------------------------------------------
-- The expression `f(…)`
-- ------------------------------------------------------------

/-- `f(e0, …, ek)`, where `f` is a function written in Python: `f` first, then the arguments, in the order of the source, each from the world that the one before has left; then `callFunc`,
the function that every call runs, on **these very values**. -/
theorem call_expr (fr : Frame) (p : Nat) (f : E) (args : Array E) (r : U) (vs : List Value) (w w1 w2 w3 w4 w5 : World) (fn : view (quick evalB fr f) w = .ok (.func r) w1)
    (arr : says (argArr (.func r) (args.size + 4)) w1 = .ok #[] w2) (vals : Runs fr args.toList w2 vs w3) (quiet : says attending (after (setPos p) w3) = .ok false w4)
    (room : says stackLow w4 = .ok false w5) : view (evalB fr (.call p f args)) w = view (callFunc r vs.toArray #[]) w5 := by
  rw [evalB.eq_def]
  simp only [view_bind, fn, arr, End.next]
  rw [callArgs.eq_1]
  simp only [view_bind, args_ok vals 0 #[] rfl, End.next, view_lift (setPos p)]
  rw [callV.eq_def]
  simp only [view_bind, quiet, room, End.next, Bool.false_eq_true, ↓reduceIte, Array.empty_append, callFunc.eq_1]
/-- An argument raises: the function is not called, and the arguments after it are not looked at. -/
theorem call_arg_err (fr : Frame) (p : Nat) (f : E) (args : Array E) (r : U) (l more : List E) (e : E) (vs : List Value) (w w1 w2 w3 u : World)
    (fn : view (quick evalB fr f) w = .ok (.func r) w1) (arr : says (argArr (.func r) (args.size + 4)) w1 = .ok #[] w2) (split : args.toList = l ++ e :: more) (vals : Runs fr l w2 vs w3)
    (bad : view (quick evalB fr e) w3 = .err u) : view (evalB fr (.call p f args)) w = .err u := by
  rw [evalB.eq_def]
  simp only [view_bind, fn, arr, End.next]
  rw [callArgs.eq_1]
  simp only [view_bind, args_err vals bad 0 #[] split, End.next]

/-- In the worlds of `P`, the name `n` is a global variable of the module or, if not, one of the built-in names, and its value is `v`. -/
structure Named (fr : Frame) (n : Nm) (v : Value) (P : World → Prop) : Prop where
  there : ∀ w, P w → (dictStr fr.globals n.h n.s w).val = v ∨ ((dictStr fr.globals n.h n.s w).val = .unbound ∧ ∀ w, P w → (dictStr fr.builtins n.h n.s w).val = v)
  keeps : Keeps P (dictStr fr.globals n.h n.s)
  keeps' : Keeps P (dictStr fr.builtins n.h n.s)

/-- A function, a class; a module, whose functions are called (`KernelModule.lean`): what the search of a name gives as it is. -/
def callable : Value → Bool | .func _ | .cls _ | .bi .. | .module _ => true | _ => false
theorem glob_found (fr : Frame) (n : Nm) (p : Nat) (v : Value) (is : callable v = true) (P : World → Prop) (named : Named fr n v P) (w : World) (pw : P w) :
    ∃ t, view (quick evalB fr (.glob n p)) w = .ok v t ∧ P t := by
  show ∃ t, view (evalB fr (.glob n p)) w = _ ∧ _
  rw [evalB.eq_def]
  have p1 := named.keeps w pw
  rcases named.there w pw with here | ⟨no, there⟩
  · refine ⟨_, ?_, p1⟩
    simp only [lookupGlobal, view_bind, view_lift (dictStr _ _ _), here, End.next]
    cases v <;> first | exact view_pure _ _ | exact absurd is nofun
  · refine ⟨_, ?_, named.keeps' _ p1⟩
    simp only [lookupGlobal, view_bind, view_lift (dictStr _ _ _), no, there _ p1, End.next]
    cases v <;> first | exact view_pure _ _ | exact absurd is nofun

/-- `o[i]` for a list and an index that it has: **the value that stands there**, not another one. -/
theorem item_eq (fr : Frame) (p : Nat) (o i : E) (r : U) (k : Nat) (v : Value) (w w1 w2 : World) (list : view (quick evalB fr o) w = .ok (.list r) w1)
    (index : view (quick evalB fr i) w1 = .ok (.int k) w2) (there : (rdList r w2).val[k]? = some v) : view (quick evalB fr (.sub p o i)) w = .ok v (after (rdList r) w2) := by
  show view (evalB fr (.sub p o i)) w = _
  rw [evalB.eq_def]
  simp only [view_bind, list, index, End.next, Int.natCast_nonneg, ↓reduceIte, view_lift (rdList r), Int.toNat_natCast, there, view_pure]

-- ------------------------------------------------------------
-- The same, followed with `A` and `B`
-- ------------------------------------------------------------

/-- What a call written in the program asks of the runtime: an empty array for the arguments, and that some of the stack is left. -/
structure Calls (fr : Frame) (P : World → Prop) : Prop extends Still fr P where
  empty : ∀ f n w, P w → (argArr f n w).val = #[]
  empty_keeps : ∀ f n, Keeps P (argArr f n)
  room : ∀ w, P w → (stackLow w).val = false
  room_keeps : Keeps P stackLow

section
variable {fr : Frame} {A B C D : World → Prop}

/-- `f(x)`: the function, the argument, then the call from the world that the argument has left. -/
theorem call_reaches {p : Nat} {f x : E} {r : U} {v : Value} (before : Calls fr B) (then_ : Calls fr C) (fn : Does A (quick evalB fr f) (.func r) B) (arg : Does B (quick evalB fr x) v C) :
    ∀ w, A w → ∃ s, C s ∧ view (quick evalB fr (.call p f #[x])) w = view (callFunc r #[v] #[]) s := by
  intro w aw
  obtain ⟨w1, one, b1⟩ := fn w aw
  obtain ⟨w3, two, c3⟩ := arg _ (before.empty_keeps (.func r) 5 _ b1)
  have c4 := then_.pos_keeps p _ c3
  have c5 := then_.quiet_keeps _ c4
  exact ⟨_, then_.room_keeps _ c5, call_expr fr p f #[x] r [v] w w1 _ w3 _ _ one (says_of _ _ _ (before.empty _ _ _ b1)) (.cons two (.nil _))
    (says_of attending _ _ (then_.quiet _ c4)) (says_of stackLow _ _ (then_.room _ c5))⟩
/-- Whatever `f` does, `f(x)` does. -/
theorem ends_call {p : Nat} {f x : E} {r : U} {v : Value} {o : Except Value Value} (before : Calls fr B) (then_ : Calls fr C) (fn : Does A (quick evalB fr f) (.func r) B)
    (arg : Does B (quick evalB fr x) v C) (callee : Ends C (callFunc r #[v] #[]) o D) : Ends A (quick evalB fr (.call p f #[x])) o D := by
  have all := call_reaches (p := p) before then_ fn arg
  cases o with
  | ok z => intro w aw; obtain ⟨s, cs, eq⟩ := all w aw; obtain ⟨u, run, du⟩ := callee s cs; exact ⟨u, eq.trans run, du⟩
  | error e => intro w aw; obtain ⟨s, cs, eq⟩ := all w aw; obtain ⟨u, run, du⟩ := callee s cs; exact ⟨u, eq.trans run, du⟩
/-- The same, for an exception that the world decides. -/
theorem goes_call {p : Nat} {f x : E} {r : U} {v : Value} {o : Option Value} {E : Value → World → Prop} (before : Calls fr B) (then_ : Calls fr C) (fn : Does A (quick evalB fr f) (.func r) B)
    (arg : Does B (quick evalB fr x) v C) (callee : Goes C (callFunc r #[v] #[]) o D E) : Goes A (quick evalB fr (.call p f #[x])) o D E := by
  cases o with
  | some z => exact ends_call (o := .ok z) before then_ fn arg callee
  | none =>
    intro w aw; obtain ⟨s, cs, eq⟩ := call_reaches before then_ fn arg w aw; obtain ⟨u, run, du⟩ := callee s cs; exact ⟨u, eq.trans run, du⟩

theorem does_glob {n : Nm} {p : Nat} {v : Value} (is : callable v = true) (named : Named fr n v A) : Does A (quick evalB fr (.glob n p)) v A := glob_found fr n p v is A named
theorem does_item {p k : Nat} {o i : E} {r : U} {v : Value} (list : Does A (quick evalB fr o) (.list r) B) (index : Does B (quick evalB fr i) (.int k) C)
    (there : ∀ w, C w → (rdList r w).val[k]? = some v) (keeps : Keeps C (rdList r)) : Does A (quick evalB fr (.sub p o i)) v C := by
  intro w aw; obtain ⟨t, one, bt⟩ := list w aw; obtain ⟨u, two, cu⟩ := index t bt
  exact ⟨_, item_eq fr p o i r k v w t u one two (there u cu), keeps u cu⟩
/-- `len(x)` for a list, found by its record. -/
theorem does_len {p : Nat} {f x : E} {tag : String} {q r : U} {l : Array Value} {fn : Array Value → Kw → M Value} (fun_ : Does A (quick evalB fr f) (.bi tag 0 q) B)
    (record : ∀ w, B w → (rdFn q w).val.one = some (lenOne fn)) (record_keeps : Keeps B (rdFn q)) (arg : Does B (quick evalB fr x) (.list r) C) (calls : Calls fr C)
    (holds : ∀ w, C w → (rdList r w).val = l) (keeps : Keeps C (rdList r)) : Does A (quick evalB fr (.call p f #[x])) (.int l.size) C := by
  intro w aw
  obtain ⟨w1, one, b1⟩ := fun_ w aw
  obtain ⟨w3, two, c3⟩ := arg _ (record_keeps _ b1)
  have c4 := calls.pos_keeps p _ c3
  have c5 := calls.quiet_keeps _ c4
  have c6 := calls.room_keeps _ c5
  refine ⟨_, ?_, keeps _ c6⟩
  show view (evalB fr (.call p f #[x])) w = _
  rw [call_one_eq fr p f x w w1 _ w3 _ _ tag q (.list r) _ _ one (says_of (rdFn q) _ _ rfl) (record w1 b1) two (says_of attending _ _ (calls.quiet _ c4))
    (says_of stackLow _ _ (calls.room _ c5)), len_list, holds _ c6]
/-- A call as a statement: its value is let go of. -/
theorem does_expr {e : E} {v : Value} (val : Does A (eval fr e) v B) (let_go : Keeps B (letEnd v)) (calm : ∀ w, B w → (hailed w).val = false) (keeps : Keeps B hailed) :
    Does A (execB fr (.expr e)) .next B := by
  intro w aw; obtain ⟨t, one, bt⟩ := val w aw
  have b2 := let_go _ bt
  exact ⟨_, expr_eq fr e w t _ v one (says_of hailed _ _ (calm _ b2)), keeps _ b2⟩
end

-- ------------------------------------------------------------
-- From the caller to the body, and back
-- ------------------------------------------------------------

/-- The function `r`, called with `args` from `w`, where the depth is `d`, opens the frame `fr`. `K` is true where its body begins: it may say that the depth is `d + 1` there, which a call
within the body needs. `K'` is true where the body ends. `R` is of the caller too: what ends a call leaves it true. -/
structure Enters (r : U) (args : Array Value) (d : Nat) (fr : Frame) (K K' R : World → Prop) (w : World) : Prop where
  opened : ∃ w1 w2, says (usualCall r args #[] tracing.ref Mon.watching.ref) w = .ok true w1 ∧ says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2 ∧ Reads depth d w2 ∧
    d < (recLimit.get (after depth.get w2)).val ∧ K (entered fr d (after recLimit.get (after depth.get w2)))
  still : Still fr K
  still' : Still fr K'
  ended : ∀ t, K' t → (hasFrameObj fr (after (setPosPrim depth.ref d) t)).val = false
  alone : ∀ t, K' t → (traceErr.get (thrown fr d t)).val = none
  calm : Leaves fr fun w => Reads depth d w ∧ R w
  look : Keeps R attending
  traced : Keeps R tracing.get
  back : Keeps R (setPosPrim depth.ref d)
  back' : Keeps R (depth.set d)
  kept : Leaves fr R

/-- What was just written in the depth is there. -/
abbrev Depths (d : Nat) : Prop := (∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) ∧ ∀ w, Reads depth d (after (depth.set d) w)

/-- **A call, from what its body does**: by a value or by an exception, it ends as the body does, at the depth of the caller. `K1` is true where the body ends, `K'` where the call does: the same, but
for the object that a traceback makes. -/
theorem ends_enter {r : U} {args : Array Value} {d : Nat} {fr : Frame} {K K1 K' R : World → Prop} {w : World} {o : Except Value Value} (enters : Enters r args d fr K K' R w)
    (taken : Waits) (written : Depths d) (unwinds : match o with | .ok _ => ∀ t, K1 t → K' t | .error e => Unwinds fr e K1 K') (body : Ends K (bodyFrom fr fr.code.body 0) o K1) (held : ∀ t, K' t → R t) :
    Ends (· = w) (callFunc r args #[]) o fun u => Reads depth d u ∧ R u := by
  obtain ⟨w1, w2, usual, opened, deep, room, start⟩ := enters.opened
  cases o with
  | ok v =>
    rintro _ rfl
    obtain ⟨u, run, deep', ru⟩ := call_in r args #[] fr d v K K' R enters.still enters.still' _ w1 w2 usual opened deep room start
      (fun s ks => by obtain ⟨t, run, kt⟩ := body s ks; exact ⟨t, run, unwinds t kt, held t (unwinds t kt)⟩) enters.ended written.1 enters.look enters.back enters.calm
    exact ⟨u, run, deep', ru⟩
  | error e =>
    rintro _ rfl
    obtain ⟨t, run, is, kt⟩ := body _ (enters.still.untraced_keeps _ start)
    have kc := unwinds.caught _ kt
    obtain ⟨u, run, deep', ru⟩ := call_in_err r args #[] fr d e K K' R enters.still enters.still' _ w1 w2 usual opened deep room t start run is kc (held _ kc)
      enters.alone written.2 enters.calm enters.traced enters.back' enters.kept.look
    exact ⟨_, run, taken _ _, deep', ru⟩

/-- The frame `fr` is left by the exception `e`, from the worlds of `E` to those of `R`, which are of the caller too. `Enters` says it of a value; here both may tell something of `e`.
`unwinds`: once `e` has its traceback, which is an object more, the worlds are those of some `K`, where the frame still runs undisturbed, and which are of the caller too. -/
structure Quits (fr : Frame) (d : Nat) (e : Value) (E R : World → Prop) : Prop where
  unwinds : ∃ K, Unwinds fr e E K ∧ Still fr K ∧ (∀ t, K t → (traceErr.get (thrown fr d t)).val = none) ∧ ∀ t, K t → R t
  traced : Keeps R tracing.get
  back : Keeps R (depth.set d)
  calm : Leaves fr fun w => Reads depth d w ∧ R w
  kept : Leaves fr R
/-- From `Enters`, for what is known of `e` once and for all. `E`: the worlds where the body has raised it; with its traceback, those of `K'`. -/
theorem Enters.quits {r : U} {args : Array Value} {d : Nat} {fr : Frame} {K K' R E : World → Prop} {w : World} (enters : Enters r args d fr K K' R w) {e : Value} {q : Prop}
    (unwinds : q → Unwinds fr e E K') (held : ∀ t, K' t → R t) : Quits fr d e (fun t => q ∧ E t) fun t => q ∧ R t :=
  { unwinds := ⟨_, .told unwinds, enters.still'.told q, fun t k => enters.alone t k.2, fun t k => ⟨k.1, held t k.2⟩⟩
    traced := .told fun _ => enters.traced, back := .told fun _ => enters.back'
    calm := let l := enters.calm; ⟨fun _ k => ⟨(l.look _ ⟨k.1, k.2.2⟩).1, k.2.1, (l.look _ ⟨k.1, k.2.2⟩).2⟩, fun _ k => ⟨(l.pos _ ⟨k.1, k.2.2⟩).1, k.2.1, (l.pos _ ⟨k.1, k.2.2⟩).2⟩,
      fun _ k => ⟨(l.leave _ ⟨k.1, k.2.2⟩).1, k.2.1, (l.leave _ ⟨k.1, k.2.2⟩).2⟩, fun _ k => ⟨(l.drop _ ⟨k.1, k.2.2⟩).1, k.2.1, (l.drop _ ⟨k.1, k.2.2⟩).2⟩,
      fun _ k => ⟨(l.back _ ⟨k.1, k.2.2⟩).1, k.2.1, (l.back _ ⟨k.1, k.2.2⟩).2⟩, fun _ k => ⟨(l.go _ ⟨k.1, k.2.2⟩).1, k.2.1, (l.go _ ⟨k.1, k.2.2⟩).2⟩,
      fun _ k => ⟨(l.other _ ⟨k.1, k.2.2⟩).1, k.2.1, (l.other _ ⟨k.1, k.2.2⟩).2⟩, fun e _ k => ⟨(l.wait e _ ⟨k.1, k.2.2⟩).1, k.2.1, (l.wait e _ ⟨k.1, k.2.2⟩).2⟩⟩
    kept := let l := enters.kept; ⟨.told fun _ => l.look, .told fun _ => l.pos, .told fun _ => l.leave, .told fun _ => l.drop, .told fun _ => l.back, .told fun _ => l.go, .told fun _ => l.other,
      fun e => .told fun _ => l.wait e⟩ }
/-- **A call, from what its body does**, when an exception that it raises is one that the world decides (`E` where the body ends, `RE` where the call does). -/
theorem goes_enter {r : U} {args : Array Value} {d : Nat} {fr : Frame} {K K' R : World → Prop} {w : World} {o : Option Value} {E RE : Value → World → Prop} (enters : Enters r args d fr K K' R w)
    (taken : Waits) (written : Depths d) (quits : o = none → ∀ e, Quits fr d e (E e) (RE e)) (body : Goes K (bodyFrom fr fr.code.body 0) o K' E) (held : ∀ t, K' t → R t) :
    Goes (· = w) (callFunc r args #[]) o (fun u => Reads depth d u ∧ R u) fun e u => Reads depth d u ∧ RE e u := by
  cases o with
  | some v => exact ends_enter (o := .ok v) enters taken written (fun _ h => h) body held
  | none =>
    obtain ⟨w1, w2, usual, opened, deep, room, start⟩ := enters.opened
    rintro _ rfl
    obtain ⟨t, run, kt⟩ := body _ (enters.still.untraced_keeps _ start)
    have q := quits rfl (raised t)
    obtain ⟨_, unwinds, still, alone, held⟩ := q.unwinds
    have kc := unwinds.caught _ kt
    obtain ⟨u, run, deep', ru⟩ := call_in_err r args #[] fr d _ K _ _ enters.still still _ w1 w2 usual opened deep room t start run rfl kc (held _ kc) alone written.2 q.calm q.traced
      q.back q.kept.look
    exact ⟨_, run, by rw [raised, taken]; exact ⟨deep', ru⟩⟩
theorem raised_each {α : Type} {A : World → Prop} {x : M α} {E : Value → World → Prop} (each : ∀ w, A w → Raised (· = w) x E) : Raised A x E := fun w aw => each w aw w rfl
theorem goes_each {α : Type} {A B : World → Prop} {x : M α} {o : Option α} {E : Value → World → Prop} (each : ∀ w, A w → Goes (· = w) x o B E) : Goes A x o B E := by
  cases o with
  | some a => exact fun w aw => each w aw w rfl
  | none => exact raised_each each

/-- `Ends` from each world is `Ends` from all of them. -/
theorem ends_each {α : Type} {A B : World → Prop} {x : M α} {o : Except Value α} (each : ∀ w, A w → Ends (· = w) x o B) : Ends A x o B := by
  cases o with
  | ok a => exact fun w aw => each w aw w rfl
  | error e => exact fun w aw => each w aw w rfl
theorem Ends.then_ {α : Type} {A B C : World → Prop} {x : M α} {o : Except Value α} (h : Ends A x o B) (more : ∀ w, B w → C w) : Ends A x o C := by
  cases o with
  | ok a => intro w aw; obtain ⟨t, run, bt⟩ := h w aw; exact ⟨t, run, more t bt⟩
  | error e => intro w aw; obtain ⟨t, run, is, bt⟩ := h w aw; exact ⟨t, run, is, more _ bt⟩

/-- `C m` is of the worlds where the caller runs, and the list `a` holds `m`. From such a world, `r` called with `a` opens the frame `fr`, whose first variable is **`a` itself**: `K m`
says that this frame runs, and that the list holds `m`. After the call, the caller has its worlds again. -/
structure Lent (r a : U) (d : Nat) (Fit : Value → Prop) (C : Array Value → World → Prop) (body : Block) (l m : Array Value) (fr : Frame) (K : Array Value → World → Prop)
    (R : World → Prop) (w : World) : Prop extends Enters r #[.list a] d fr (K l) (K m) R w where
  code : fr.code.body = body
  grows : Grows fr a Fit K
  var : ∀ m w, K m w → (slotGetPrim fr.locals.ref 0 w).val = .list a
  var_keeps : ∀ m, Keeps (K m) (slotGetPrim fr.locals.ref 0)
  held : ∀ t, K m t → R t
  again : ∀ t, Reads depth d t → R t → C m t

theorem does_var {fr : Frame} {A : World → Prop} {i p : Nat} {n : String} {v : Value} (value : v ≠ .unbound) (var : ∀ w, A w → (slotGetPrim fr.locals.ref i w).val = v)
    (keeps : Keeps A (slotGetPrim fr.locals.ref i)) : Does A (quick evalB fr (.loc i n p)) v A := fun w aw =>
  ⟨_, quick_loc fr i p n w _ v (says_of _ _ _ (var w aw)) value, keeps w aw⟩

/-- `def mutate(a): a.append(v); return z`, called with a list: the list of the caller has one element more. -/
theorem mutate_returns {r a : U} {d : Nat} {Fit : Value → Prop} {C : Array Value → World → Prop} {l : Array Value} {v z : Value} {p q q0 : Nat} {na : String} {n : Nm} {lines : Array Nat}
    {susp : Bool} (name : n.h = appendH) (short : l.size < 0x20000) (fits : Fit v) (taken : Waits) (written : Depths d)
    (lent : ∀ w, C l w → ∃ fr K R, Lent r a d Fit C (.mk #[.expr (.meth p q (.loc 0 na q0) n #[.const v]), .ret (.const z)] lines susp) l (l.push v) fr K R w) :
    Does (C l) (callFunc r #[.list a] #[]) z (C (l.push v)) := by
  refine ends_each (o := .ok z) fun w cw => ?_
  obtain ⟨fr, K, R, h⟩ := lent w cw
  refine (ends_enter (o := .ok z) h.toEnters taken written (fun _ h => h) ?_ h.held).then_ fun u hu => h.again u hu.1 hu.2
  rw [h.code]
  exact does_body (by simp) (h.grows.still _) (fun _ => nofun)
    (append_stmt fr a Fit K h.grows p q _ _ n v l name short fits (does_var nofun (h.var _) (h.var_keeps _)) (does_const v))
    (does_return (by simp) rfl (h.grows.still _) (h.grows.still _) (does_const z))

/-- `def mutate(a): a.append(v); raise e`: the same, and an exception, of which `E` tells where it is raised, `RE` where the call ends, and `X` in the worlds of the caller. -/
theorem mutate_raises {r a : U} {d : Nat} {Fit : Value → Prop} {C : Array Value → World → Prop} {l : Array Value} {v : Value} {X : Value → World → Prop} {e : LeanPython.VM.E} {p q q0 : Nat} {na : String} {n : Nm}
    {lines : Array Nat} {susp : Bool} (name : n.h = appendH) (short : l.size < 0x20000) (fits : Fit v) (taken : Waits) (written : Depths d)
    (lent : ∀ w, C l w → ∃ (fr : Frame) (K : Array Value → World → Prop) (R : World → Prop) (E RE : Value → World → Prop), Lent r a d Fit C (.mk #[.expr (.meth p q (.loc 0 na q0) n #[.const v]), .raise (some e) none] lines susp) l (l.push v) fr K R w ∧
      Throws fr e (K (l.push v)) E ∧ (∀ exc, Quits fr d exc (E exc) (RE exc)) ∧ Keeps (K (l.push v)) curPos.get ∧ ∀ exc t, Reads depth d t → RE exc t → X exc t) :
    Raised (C l) (callFunc r #[.list a] #[]) X := by
  refine raised_each fun w cw => ?_
  obtain ⟨fr, K, R, E, RE, h, throws, quits, place, again⟩ := lent w cw
  refine (show Raised (· = w) _ fun e u => Reads depth d u ∧ RE e u from
    goes_enter (o := none) h.toEnters taken written (fun _ => quits) ?_ h.held).then_ fun e u hu => again e u hu.1 hu.2
  rw [h.code]
  exact goes_after (by simp) (h.grows.still l) (fun _ => nofun)
    (append_stmt fr a Fit K h.grows p q (.loc 0 na q0) (.const v) n v l name short fits (does_var (v := .list a) nofun (h.var _) (h.var_keeps _)) (does_const v))
    (body_goes (o := none) (by simp) (h.grows.still _) (fun _ => nofun) (raised_raise taken place throws))

-- ------------------------------------------------------------
-- `rows[0].append(mutate(rows[0]))`
-- ------------------------------------------------------------

/-- `C m`: the frame `fr` of the caller runs, its first variable is the list `rows`, whose first element is **the list `a`**, which holds `m`. -/
structure Owns (fr : Frame) (rows a : U) (Fit : Value → Prop) (C : Array Value → World → Prop) : Prop extends Grows fr a Fit C where
  calls : ∀ m, Calls fr (C m)
  var : ∀ m w, C m w → (slotGetPrim fr.locals.ref 0 w).val = .list rows
  var_keeps : ∀ m, Keeps (C m) (slotGetPrim fr.locals.ref 0)
  row : ∀ m w, C m w → (rdList rows w).val[0]? = some (.list a)
  row_keeps : ∀ m, Keeps (C m) (rdList rows)
  holds : ∀ m w, C m w → (rdList a w).val = m
  holds_keeps : ∀ m, Keeps (C m) (rdList a)

/-- `rows[0]` is the list `a`, each time that it is evaluated. -/
theorem Owns.first {fr : Frame} {rows a : U} {Fit : Value → Prop} {C : Array Value → World → Prop} (owns : Owns fr rows a Fit C) (m : Array Value) (p q : Nat) (n : String) :
    Does (C m) (quick evalB fr (.sub p (.loc 0 n q) (.const (.int 0)))) (.list a) (C m) :=
  does_item (k := 0) (does_var nofun (owns.var m) (owns.var_keeps m)) (does_const _) (owns.row m) (owns.row_keeps m)

/-- **A function that calls another one.** For
```
def test(rows):
    rows[0].append(mutate(rows[0]))
    return len(rows[0])
```
and any `mutate` of which it is known that, called with the list `a`, it appends `v` and returns `z` (`callee`; `mutate_returns` is one): `rows[0]` is evaluated for the append, then
`mutate(rows[0])`, which has **the list itself**, then the append is made, after the one of `mutate`; and `len` sees both. The value is `len(l) + 2`, and the list holds `l + [v, z]`. -/
theorem call_test {t rows a g : U} {d : Nat} {fr : Frame} {Fit : Value → Prop} {C : Array Value → World → Prop} {R : World → Prop} {l : Array Value} {v z : Value}
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 q1 q2 q3 : Nat} {nr tag : String} {app fn len : Nm} {lines : Array Nat} {susp : Bool} {gl : U} {general : Array Value → Kw → M Value} {w : World}
    (code : fr.code.body = .mk #[
      .expr (.meth p1 p2 (.sub p3 (.loc 0 nr q1) (.const (.int 0))) app #[.call p4 (.glob fn p5) #[.sub p6 (.loc 0 nr q2) (.const (.int 0))]]),
      .ret (.call p7 (.glob len p8) #[.sub p9 (.loc 0 nr q3) (.const (.int 0))])] lines susp)
    (enters : Enters t #[.list rows] d fr (C l) (C ((l.push v).push z)) R w) (owns : Owns fr rows a Fit C) (taken : Waits) (written : Depths d)
    (name : app.h = appendH) (short : l.size + 1 < 0x20000) (fits : Fit z)
    (target : Named fr fn (.func g) (C l))
    (callee : Does (C l) (callFunc g #[.list a] #[]) z (C (l.push v)))
    (length : Named fr len (.bi tag 0 gl) (C ((l.push v).push z)))
    (record : ∀ w, C ((l.push v).push z) w → (rdFn gl w).val.one = some (lenOne general)) (record_keeps : Keeps (C ((l.push v).push z)) (rdFn gl))
    (held : ∀ u, C ((l.push v).push z) u → R u) :
    ∃ u, view (callFunc t #[.list rows] #[]) w = .ok (.int (l.size + 2)) u ∧ Reads depth d u ∧ R u := by
  have arg : Does (C l) (quick evalB fr (.call p4 (.glob fn p5) #[.sub p6 (.loc 0 nr q2) (.const (.int 0))])) z (C (l.push v)) :=
    ends_call (o := .ok z) (owns.calls _) (owns.calls _) (does_glob rfl target) (owns.first l p6 q2 nr) callee
  have size : (((l.push v).push z).size : Int) = l.size + 2 := by simp; omega
  refine ends_enter (o := .ok (.int (l.size + 2))) enters taken written (fun _ h => h) ?_ held w rfl
  rw [code]
  refine does_body (by simp) (owns.still _) (fun _ => nofun)
    (append_after fr a Fit C owns.toGrows p1 p2 _ _ app z l (l.push v) name (by simpa using short) fits (owns.first l p3 q1 nr) arg)
    (does_return (by simp) rfl (owns.still _) (owns.still _) ?_)
  rw [← size]
  exact does_len (does_glob rfl length) record record_keeps (owns.first _ p9 q3 nr) (owns.calls _) (owns.holds _) (owns.holds_keeps _)

/-- **An exception through two frames.** The same program, with a `mutate` that appends `v` and raises (`mutate_raises` is one): `test` raises that exception, at the depth of its caller; the list
holds `l + [v]`. The append of `test` is not made, though its list was evaluated, and `len` is not called. -/
theorem call_test_raises {t rows a g : U} {d : Nat} {fr : Frame} {Fit : Value → Prop} {C : Array Value → World → Prop} {R : World → Prop} {l : Array Value} {v : Value} {E RE : Value → World → Prop}
    {p1 p2 p3 p4 p5 p6 q1 q2 : Nat} {nr : String} {app fn : Nm} {lines : Array Nat} {susp : Bool} {last : S} {w : World}
    (code : fr.code.body = .mk #[
      .expr (.meth p1 p2 (.sub p3 (.loc 0 nr q1) (.const (.int 0))) app #[.call p4 (.glob fn p5) #[.sub p6 (.loc 0 nr q2) (.const (.int 0))]]), last] lines susp)
    (enters : Enters t #[.list rows] d fr (C l) (C (l.push v)) R w) (owns : Owns fr rows a Fit C) (taken : Waits) (written : Depths d) (name : app.h = appendH)
    (target : Named fr fn (.func g) (C l))
    (callee : Raised (C l) (callFunc g #[.list a] #[]) E) (quits : ∀ e, Quits fr d e (E e) (RE e)) (held : ∀ u, C (l.push v) u → R u) :
    ∃ u, view (callFunc t #[.list rows] #[]) w = .err u ∧ Reads depth d (after takeErr u) ∧ RE (raised u) (after takeErr u) := by
  have arg : Raised (C l) (quick evalB fr (.call p4 (.glob fn p5) #[.sub p6 (.loc 0 nr q2) (.const (.int 0))])) E :=
    goes_call (o := none) (D := C l) (owns.calls _) (owns.calls _) (does_glob rfl target) (owns.first l p6 q2 nr) callee
  refine goes_enter (o := none) enters taken written (fun _ => quits) ?_ held w rfl
  rw [code]
  refine body_goes (o := none) (ss := #[_, last]) (by simp) (owns.still _) (fun _ => nofun) fun s cs => ?_
  obtain ⟨w1, one, c1⟩ := owns.first l p3 q1 nr s cs
  obtain ⟨u, two, cu⟩ := arg _ (owns.closed_keeps l _ ((owns.still l).quiet_keeps _ ((owns.still l).pos_keeps p2 _ c1)))
  exact ⟨u, append_arg_err fr a Fit C owns.toGrows p1 p2 _ _ app l name s w1 u one c1 two, cu⟩

/-- **The second call sees what the first has done.** For `def twice(a): f(a); return f(a)`, where `f`, called with the list `a`, appends `v` and returns `z`: `l + [v, v]`. -/
theorem call_twice {t a g : U} {d : Nat} {fr : Frame} {Fit : Value → Prop} {C : Array Value → World → Prop} {R : World → Prop} {l : Array Value} {v z : Value}
    {p1 p2 p3 p4 q1 q2 : Nat} {na : String} {fn : Nm} {lines : Array Nat} {susp : Bool} {w : World}
    (code : fr.code.body = .mk #[.expr (.call p1 (.glob fn p2) #[.loc 0 na q1]), .ret (.call p3 (.glob fn p4) #[.loc 0 na q2])] lines susp)
    (enters : Enters t #[.list a] d fr (C l) (C ((l.push v).push v)) R w) (grows : Grows fr a Fit C) (calls : ∀ m, Calls fr (C m)) (taken : Waits) (written : Depths d)
    (var : ∀ m w, C m w → (slotGetPrim fr.locals.ref 0 w).val = .list a) (var_keeps : ∀ m, Keeps (C m) (slotGetPrim fr.locals.ref 0)) (let_go : Keeps (C (l.push v)) (letEnd z))
    (target : ∀ m, Named fr fn (.func g) (C m)) (short : l.size + 1 < 0x20000)
    (callee : ∀ m, m.size < 0x20000 → Does (C m) (callFunc g #[.list a] #[]) z (C (m.push v))) (held : ∀ u, C ((l.push v).push v) u → R u) :
    ∃ u, view (callFunc t #[.list a] #[]) w = .ok z u ∧ Reads depth d u ∧ R u := by
  have one (m : Array Value) (p p' q : Nat) (h : m.size < 0x20000) : Does (C m) (quick evalB fr (.call p (.glob fn p') #[.loc 0 na q])) z (C (m.push v)) :=
    ends_call (o := .ok z) (calls _) (calls _) (does_glob rfl (target m)) (does_var (v := .list a) nofun (var m) (var_keeps m)) (callee m h)
  refine ends_enter (o := .ok z) enters taken written (fun _ h => h) ?_ held w rfl
  rw [code]
  exact does_body (by simp) (grows.still _) (fun _ => nofun)
    (does_expr (by rw [eval.eq_1]; exact one l p1 p2 q1 (by omega)) let_go (grows.calm _) (grows.calm_keeps _))
    (does_return (by simp) rfl (grows.still _) (grows.still _) (one _ p3 p4 q2 (by simpa using short)))

-- ------------------------------------------------------------
-- The call of `range`
-- ------------------------------------------------------------

section
variable {α β : Type} {A B C P : World → Prop}
/-- One computation after another. -/
theorem does_bind {x : M α} {k : α → M β} {a : α} {b : β} (one : Does A x a B) (two : Does B (k a) b C) : Does A (x >>= k) b C := by
  intro w aw; obtain ⟨t, run, bt⟩ := one w aw; obtain ⟨u, more, cu⟩ := two t bt
  exact ⟨u, by simp only [view_bind, run, End.next, more], cu⟩
theorem does_pure (a : α) : Does A (pure a) a A := fun w aw => ⟨w, view_pure a w, aw⟩
/-- What a primitive reads. -/
theorem does_read {x : BaseIO α} {a : α} (val : ∀ w, P w → (x w).val = a) (keeps : Keeps P x) : Does P (liftM x) a P := fun w pw => ⟨_, says_of x w a (val w pw), keeps w pw⟩
end

/-- What the interpreter finds of the class `range`, `c`, in the worlds of `P`: its record `cd`, its `__new__` (the record `new`) and its `__init__`, which is the one of `object`. -/
structure Ranges (c : U) (cd : ClassData) (new init : U) (newD initD : NFn) (k : Nat) (P : World → Prop) : Prop where
  hook : ∀ w, P w → (callHook.get w).val = callAny
  hook_keeps : Keeps P callHook.get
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
  fn : newD.fn = checkedNew rangeT Containers.rangeNew
  sub : ∀ w, P w → (isSubclassRaw (.cls c) rangeT w).val = true
  sub_keeps : Keeps P (isSubclassRaw (.cls c) rangeT)

/-- What `range.__new__` holds, called with the class and `n`, gives `range(0, n)`. -/
theorem range_made {c : U} {cd : ClassData} {new init : U} {newD initD : NFn} {k : Nat} {P : World → Prop} (h : Ranges c cd new init newD initD k P) (n : Int) :
    Does P (newD.fn (consArr (.cls c) #[.int n]) #[]) (.range 0 n 1) P := by
  rw [consArr_eq, h.fn]
  unfold checkedNew
  simp [-bind_pure_comp]
  refine does_bind (does_read h.sub h.sub_keeps) ?_
  simp [-bind_pure_comp]
  refine does_bind (does_read h.cls h.cls_keeps) ?_
  simp [h.noNew, Containers.rangeNew, index, index?, Value.prim, -bind_pure_comp]
  exact does_pure _

theorem objectFn {P : World → Prop} (n name : String) (k : Nat) (r : U) (D : NFn) (val : ∀ w, P w → (rdFn r w).val = D) (keeps : Keeps P (rdFn r)) :
    Does P (liftM (isObjectFn (.bi n k r) name)) (n == name && isCls D.owner objectT) P := by
  refine does_read (fun w pw => ?_) fun w pw => keeps w pw
  show (n == name && isCls (rdFn r w).val.owner objectT) = _
  rw [val w pw]

/-- `instantiate`: this function is called, and nothing after it. -/
theorem range_instantiate {c : U} {cd : ClassData} {new init : U} {newD initD : NFn} {k : Nat} {P : World → Prop} (h : Ranges c cd new init newD initD k P) (n : Int) :
    Does P (instantiate (.cls c) #[.int n] #[]) (.range 0 n 1) P := by
  have o (t : Value) (m : t ∈ [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT]) : isCls (.cls c) t = false := h.others t m
  have cls : Does P (liftM (rdCls c)) cd P := does_read h.cls h.cls_keeps
  unfold instantiate
  simp [convQuick, o, -bind_pure_comp]
  refine does_bind (does_read h.new_ h.new_keeps) ?_
  simp [-bind_pure_comp]
  refine does_bind (objectFn _ _ _ _ _ h.newD_ h.newD_keeps) ?_
  simp [h.owner, -bind_pure_comp]
  refine does_bind cls ?_
  simp [h.noNew, h.tpNew, -bind_pure_comp]
  refine does_bind (does_read h.init_ h.init_keeps) ?_
  simp [-bind_pure_comp]
  refine does_bind (does_read h.newD_ h.newD_keeps) ?_
  simp [h.keeps, -bind_pure_comp]
  have same : Does P (liftM (instantiate.isAbstract (.cls c)) : M Bool) (cd.abstract || cd.hadNew) P := by
    refine does_read (fun w pw => ?_) fun w pw => h.cls_keeps w pw
    show ((rdCls c w).val.abstract || (rdCls c w).val.hadNew) = _
    rw [h.cls w pw]
  refine does_bind same ?_
  refine does_bind cls ?_
  simp [h.mixed, -bind_pure_comp]
  refine does_bind cls ?_
  simp [h.builtin, -bind_pure_comp]
  refine does_bind (objectFn _ _ _ _ _ h.initD_ h.initD_keeps) ?_
  simp [h.owner', -bind_pure_comp]
  unfold callKw
  refine does_bind (does_read h.room h.room_keeps) ?_
  simp [-bind_pure_comp]
  refine does_bind (does_read h.newD_ h.newD_keeps) ?_
  exact range_made h n

theorem range_any {c : U} {cd : ClassData} {new init : U} {newD initD : NFn} {k : Nat} {P : World → Prop} (h : Ranges c cd new init newD initD k P) (n : Int) :
    Does P (callAny (.cls c) #[.int n] #[]) (.range 0 n 1) P := by
  have cls : Does P (liftM (rdCls c)) cd P := does_read h.cls h.cls_keeps
  unfold callAny
  simp [-bind_pure_comp]
  refine does_bind cls ?_
  simp [h.meta_, h.others typeT (by simp), callAny.make, -bind_pure_comp]
  refine does_bind cls ?_
  simp [h.native, -bind_pure_comp]
  exact range_instantiate h n

/-- **`range(n)`**, from the name to the function that `range.__new__` holds. -/
theorem does_range {fr : Frame} {A P : World → Prop} {p : Nat} {f x : E} {c : U} {cd : ClassData} {new init : U} {newD initD : NFn} {k : Nat} (h : Ranges c cd new init newD initD k P)
    (calls : Calls fr P) (n : Int) (fn : Does A (quick evalB fr f) (.cls c) P) (arg : Does P (quick evalB fr x) (.int n) P) :
    Does A (eval fr (.call p f #[x])) (.range 0 n 1) P := by
  rw [eval.eq_1, evalB.eq_def]
  simp only
  refine does_bind fn ?_
  simp [h.others, -bind_pure_comp]
  refine does_bind (does_read (calls.empty _ _) (calls.empty_keeps _ _)) ?_
  rw [callArgs.eq_1]
  refine does_bind (a := #[.int n]) (B := P) ?_ ?_
  · intro w pw; obtain ⟨t, one, pt⟩ := arg w pw
    exact ⟨t, by rw [args_ok (l := [x]) (.cons one (.nil _)) 0 #[] rfl]; rfl, pt⟩
  refine does_bind (a := ()) (B := P) (fun w pw => ⟨_, view_lift (setPos p) w, calls.pos_keeps p w pw⟩) ?_
  rw [callV.eq_def]
  refine does_bind (does_read calls.quiet calls.quiet_keeps) ?_
  simp [-bind_pure_comp]
  refine does_bind (does_read h.room h.room_keeps) ?_
  simp [-bind_pure_comp]
  unfold callKw
  refine does_bind (does_read h.room h.room_keeps) ?_
  simp [-bind_pure_comp]
  refine does_bind (does_read h.hook h.hook_keeps) ?_
  exact range_any h n

/-- **For any integers `x` and `n`**, `weighted(x)` of `KernelLoop.lean`, whose loop is `for i in range(n)`, ends and gives `n * |x|`. The call of `range` is followed too: the name, `callHook`,
`callAny`, `instantiate`, `range_new`. -/
theorem call_weighted (r : U) (fr : Frame) (d : Nat) (x n : Int) (c : U) (cd : ClassData) (new init : U) (newD initD : NFn)
    (k : Nat) (Fit : Value → Prop) (P : Vars → World → Prop) (slots : Slots fr Fit P)
    (size : fr.code.info.slotNames.size = 3) (positive : Fit (.int x.natAbs)) (turns : ∀ k : Nat, k < n.toNat → Fit (.int k))
    (sums : ∀ k : Nat, k ≤ n.toNat → Fit (.int (k * x.natAbs)))
    (p1 p2 p3 q1 q2 q3 q4 back : Nat) (nx nt : String) (rn : Nm) (p4 p5 : Nat) (l0 l1 l2 l3 l4 : Array Nat) (s0 s1 s2 s3 s4 : Bool)
    (code : fr.code.body = .mk #[
      .ite (.cmp p1 (.loc 0 nx q1) #[(.lt, .const (.int 0))]) (.mk #[.assign #[.loc 0] (.un p2 .uSub (.loc 0 nx q2))] l1 s1) (.mk #[] l2 s2),
      .assign #[.loc 1] (.const (.int 0)),
      .for_ p3 (.loc 2) (.call p4 (.glob rn p5) #[.const (.int n)]) (.mk #[.aug (.loc 1) .add (.loc 0 nx q3) back] l3 s3) (.mk #[] l4 s4),
      .ret (.loc 1 nt q4)] l0 s0)
    (named : ∀ σ, Named fr rn (.cls c) (P σ)) (calls : ∀ σ, Calls fr (P σ)) (ranges : ∀ σ, Ranges c cd new init newD initD k (P σ))
    (w w1 w2 : World) (usual : says (usualCall r #[.int x] #[] tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r #[.int x] curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P (.of #[.int x]) w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val)
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) {R : World → Prop} (held : ∀ σ w, P σ w → R w)
    (look : Keeps R attending) (home : Keeps R (setPosPrim depth.ref d)) (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    ∃ u, view (callFunc r #[.int x] #[]) w = .ok (.int (n.toNat * x.natAbs)) u ∧ Reads depth d u ∧ R u :=
  weighted_over r fr d x n Fit P slots size positive turns sums p1 p2 p3 q1 q2 q3 q4 back nx nt _ l0 l1 l2 l3 l4 s0 s1 s2 s3 s4 code
    (fun σ => does_range (ranges σ) (calls σ) n (does_glob rfl (named σ)) (does_const _)) w w1 w2 usual opened start deep room written held look home calm

end LeanPython.VM.Kernel
