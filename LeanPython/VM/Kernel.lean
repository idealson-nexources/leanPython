/- Theorems about the evaluator that runs: what a constant, a variable, the arguments of a call, `list.append` and `len` do, and a call of a function, from `callFunc` to
its value or its exception (exceptions and `try`: `KernelExc.lean`; integers and `if`: `KernelInt.lean`; loops: `KernelLoop.lean`; `finally`: `KernelFinally.lean`;
a call within a call: `KernelCalls.lean`). Nothing of the program imports this file. `docs/kernel.md` says what they rest on. -/
import LeanPython.VM.Builtins
set_option autoImplicit false

namespace LeanPython.VM.Kernel
open M

/-- A constant is its value, and touches nothing. -/
theorem quick_const (fr : Frame) (v : Value) (w : World) : view (quick evalB fr (.const v)) w = .ok v w := view_pure v w

/-- A local variable: its slot is read once, and what it holds is the result, if it is bound. -/
theorem quick_loc (fr : Frame) (i p : Nat) (n : String) (w t : World) (v : Value) (read : view (rawLoc fr i) w = .ok v t) (bound : v ≠ .unbound) :
    view (quick evalB fr (.loc i n p)) w = .ok v t := by
  simp only [quick, view_bind, read, End.next]
  exact view_pure v t

/-- An unbound one goes on in `evalB`, from the world after the read. -/
theorem quick_unbound (fr : Frame) (i p : Nat) (n : String) (w t : World) (read : view (rawLoc fr i) w = .ok .unbound t) :
    view (quick evalB fr (.loc i n p)) w = view (evalB fr (.loc i n p)) t := by
  simp only [quick, view_bind, read, End.next]

/-- Arguments, one by one: `x` first, then the others, from the world that `x` has left. An exception or an endless call in `x` ends it all. -/
theorem args_step (fr : Frame) (es : Array E) (a : Array Value) (i : Nat) (h : i < es.size) (w : World) :
    view (evalArgs fr es a i) w = (view (quick evalB fr es[i]) w).next .err fun v t => view (evalArgs fr es (a.push v) (i + 1)) t := by
  rw [evalArgs.eq_1, dite_eq_left h, view_bind]
theorem args_end (fr : Frame) (es : Array E) (a : Array Value) (i : Nat) (h : ¬i < es.size) (w : World) : view (evalArgs fr es a i) w = .ok a w := by
  rw [evalArgs.eq_1, dite_eq_right h, view_pure]

/-- Runs of the expressions `es`, each from the world that the one before has left. -/
inductive Runs (fr : Frame) : List E → World → List Value → World → Prop where
  | nil (w : World) : Runs fr [] w [] w
  | cons {e : E} {es : List E} {v : Value} {vs : List Value} {w t u : World} (one : view (quick evalB fr e) w = .ok v t) (more : Runs fr es t vs u) : Runs fr (e :: es) w (v :: vs) u

/-- All have a value: the values stand in the order of the source. -/
theorem args_ok {fr : Frame} {es : Array E} {l : List E} {vs : List Value} {w u : World} (r : Runs fr l w vs u) : ∀ (i : Nat) (a : Array Value), es.toList.drop i = l →
    view (evalArgs fr es a i) w = .ok (a ++ vs.toArray) u := by
  induction r with
  | nil w => intro i a e; rw [args_end _ _ _ _ (by simpa using e)]; simp
  | @cons e es' v vs w t u one _ ih =>
    intro i a d
    have h : i < es.size := by
      refine Nat.lt_of_not_le fun le => ?_
      rw [List.drop_eq_nil_of_le (by simpa using le)] at d; cases d
    rw [List.drop_eq_getElem_cons (by simpa using h)] at d
    obtain ⟨rfl, rest⟩ := List.cons.inj d
    rw [args_step _ _ _ _ h, show view (quick evalB fr es[i]) w = .ok v t from one]
    simp only [End.next, ih (i + 1) (a.push v) rest]
    simp

/-- The first that raises ends it, in the world that it has left: nothing is said of those after it because none of them runs. -/
theorem args_err {fr : Frame} {es : Array E} {l more : List E} {e : E} {vs : List Value} {w t u : World} (r : Runs fr l w vs t) (bad : view (quick evalB fr e) t = .err u) :
    ∀ (i : Nat) (a : Array Value), es.toList.drop i = l ++ e :: more → view (evalArgs fr es a i) w = .err u := by
  induction r with
  | nil w =>
    intro i a d
    have h : i < es.size := by
      refine Nat.lt_of_not_le fun le => ?_
      rw [List.drop_eq_nil_of_le (by simpa using le)] at d; cases d
    rw [List.drop_eq_getElem_cons (by simpa using h)] at d
    obtain ⟨rfl, _⟩ := List.cons.inj d
    rw [args_step _ _ _ _ h, show view (quick evalB fr es[i]) w = .err u from bad]; rfl
  | @cons e' es' v vs w t u' one _ ih =>
    intro i a d
    have h : i < es.size := by
      refine Nat.lt_of_not_le fun le => ?_
      rw [List.drop_eq_nil_of_le (by simpa using le)] at d; cases d
    rw [List.drop_eq_getElem_cons (by simpa using h)] at d
    obtain ⟨rfl, rest⟩ := List.cons.inj d
    rw [args_step _ _ _ _ h, show view (quick evalB fr es[i]) w = .ok v t from one]
    simp only [End.next]
    exact ih bad (i + 1) (a.push v) rest

/-- `evalB` on `o.name(x)`, for a list and `append`, when nothing asks for attention: the receiver is evaluated first, then the argument, then the list is written.
`listPush` is the function that the interpreter runs. -/
theorem append_eq (fr : Frame) (p q : Nat) (o x : E) (n : Nm) (w w1 w2 w3 w4 : World) (r : U) (v : Value) (name : n.h = appendH)
    (recv : view (quick evalB fr o) w = .ok (.list r) w1) (quiet : view (liftM attending : M Bool) (setPos q w1).state = .ok false w2)
    (closed : view (liftM listOpen.get : M Bool) w2 = .ok false w3) (arg : view (quick evalB fr x) w3 = .ok v w4) :
    view (evalB fr (.meth p q o n #[x])) w = (view (listPush r v) w4).next .err fun _ t => .ok .none t := by
  rw [evalB.eq_def]
  simp only [view_bind, recv, End.next, view_lift (setPos q), quiet, name]
  simp [view_bind, closed, arg, End.next, view_pure, -bind_pure_comp]

/-- `evalB` on `f(x)` for a built-in function of one argument (`len`), found by its record: the function first, then the argument, then what it runs. -/
theorem call_one_eq (fr : Frame) (p : Nat) (f x : E) (w w1 w2 w3 w4 w5 : World) (tag : String) (r : U) (v : Value) (d : NFn) (g : Value → M Value)
    (fn : view (quick evalB fr f) w = .ok (.bi tag 0 r) w1) (rec : view (liftM (rdFn r) : M NFn) w1 = .ok d w2) (one : d.one = some g)
    (arg : view (quick evalB fr x) w2 = .ok v w3) (quiet : view (liftM attending : M Bool) (setPos p w3).state = .ok false w4)
    (room : view (liftM stackLow : M Bool) w4 = .ok false w5) :
    view (evalB fr (.call p f #[x])) w = view (g v) w5 := by
  rw [evalB.eq_def]
  simp only [view_bind, fn, End.next]
  simp [view_bind, rec, one, arg, view_lift (setPos p), quiet, room, End.next]

/-- `len` of a list reads it once, and gives the size of what was read. -/
theorem len_list (fn : Array Value → Kw → M Value) (r : U) (w : World) :
    view (lenOne fn (.list r)) w = .ok (.int (rdList r w).val.size) (rdList r w).state := by
  simp only [lenOne, view_bind, view_lift, End.next, view_pure]

/-- A statement that is an expression: its value is dropped, then what waits is dealt with. -/
theorem expr_eq (fr : Frame) (e : E) (w w1 w2 : World) (v : Value) (val : view (eval fr e) w = .ok v w1)
    (quiet : view (liftM hailed : M Bool) (letEnd v w1).state = .ok false w2) : view (execB fr (.expr e)) w = .ok .next w2 := by
  rw [execB.eq_def]
  simp [view_bind, val, view_lift (letEnd v), quiet, End.next, view_pure]

/-- What `M.view` says of a run of the monad, as `M.run` gives it. -/
theorem view_of_run {α : Type} (x : M α) (w : World) (a : α) (h : (x.run w).val = .ok a) : view x w = .ok a (x.run w).state := by
  unfold view raw
  with_unfolding_all exact congrArg (fun r : Res α => Out.view ⟨r, (x.run w).state⟩) h

-- ------------------------------------------------------------
-- Calls: from `callFunc` to the value
-- ------------------------------------------------------------

/-- The outcome of a primitive of the runtime. Most are written in C, and Lean has no equation for them: what they answer is a hypothesis. -/
abbrev says {α : Type} (x : BaseIO α) (w : World) : End α := view (liftM x : M α) w
/-- The world that a primitive leaves. -/
abbrev after {α : Type} (x : BaseIO α) (w : World) : World := (x w).state

/-- The end of a body: `None`. -/
theorem body_end (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : ¬i < ss.size) (w : World) :
    view (bodyFrom fr (.mk ss lines susp) i) w = .ok .none w := by
  rw [bodyFrom.eq_1]
  simp only [dite_eq_right h, view_pure]

/-- A statement of a body that is no `return`: its outcome says what follows. -/
theorem body_other (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : i < ss.size) (w wa : World) (other : ∀ e, ss[i] ≠ .ret e)
    (quiet : says attending w = .ok false wa) :
    view (bodyFrom fr (.mk ss lines susp) i) w = (view (execB fr ss[i]) (after (setPos lines[i]!) wa)).next .err fun
      | .next, t => view (bodyFrom fr (.mk ss lines susp) (i + 1)) t
      | .jump l, t => view (jumpIn fr (.mk ss lines susp) l >>= bodyFrom.valueOf) t
      | .ret v, t => .ok v t
      | _, t => .ok .none t := by
  rw [bodyFrom.eq_1]
  simp only [dite_eq_left h, view_bind, quiet, End.next, Bool.false_eq_true, ↓reduceIte, view_lift (setPos _)]
  generalize ss[i] = s at *
  cases s <;> first | exact absurd rfl (other _) | skip
  all_goals
    try simp only [view_bind]
    generalize view (execB fr _) _ = r
    rcases r with _ | t | ⟨f, t⟩ <;> try rfl
    cases f <;> simp only [End.next, bodyFrom.valueOf, view_pure, view_bind]

/-- One that runs to its end: the next one goes on from the world that it has left. -/
theorem body_next (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : i < ss.size) (w wa t : World) (other : ∀ e, ss[i] ≠ .ret e)
    (quiet : says attending w = .ok false wa) (run : view (execB fr ss[i]) (after (setPos lines[i]!) wa) = .ok .next t) :
    view (bodyFrom fr (.mk ss lines susp) i) w = view (bodyFrom fr (.mk ss lines susp) (i + 1)) t := by
  rw [body_other fr ss lines susp i h w wa other quiet, run]; simp only [End.next]

/-- One that returns from within (a `return` in a `try` or a loop): the statements after it do not run. -/
theorem body_left (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : i < ss.size) (w wa t : World) (v : Value) (other : ∀ e, ss[i] ≠ .ret e)
    (quiet : says attending w = .ok false wa) (run : view (execB fr ss[i]) (after (setPos lines[i]!) wa) = .ok (.ret v) t) :
    view (bodyFrom fr (.mk ss lines susp) i) w = .ok v t := by
  rw [body_other fr ss lines susp i h w wa other quiet, run]; rfl

/-- One that raises: the body ends there, in the world that it has left. -/
theorem body_err (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : i < ss.size) (w wa t : World) (other : ∀ e, ss[i] ≠ .ret e)
    (quiet : says attending w = .ok false wa) (run : view (execB fr ss[i]) (after (setPos lines[i]!) wa) = .err t) :
    view (bodyFrom fr (.mk ss lines susp) i) w = .err t := by
  rw [body_other fr ss lines susp i h w wa other quiet, run]; rfl

/-- `return e`: its value is that of the body, whatever stands after it. -/
theorem body_ret (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : i < ss.size) (e : E) (at_ : ss[i] = .ret e) (w wa t u : World) (v : Value)
    (quiet : says attending w = .ok false wa) (run : view (quick evalB fr e) (after (setPos lines[i]!) wa) = .ok v t) (still : says attending t = .ok false u) :
    view (bodyFrom fr (.mk ss lines susp) i) w = .ok v u := by
  rw [bodyFrom.eq_1]
  simp only [dite_eq_left h, view_bind, quiet, End.next, Bool.false_eq_true, ↓reduceIte, view_lift (setPos _), at_, run, still, view_pure]

/-- `return e` where `e` raises. -/
theorem body_ret_err (fr : Frame) (ss : Array S) (lines : Array Nat) (susp : Bool) (i : Nat) (h : i < ss.size) (e : E) (at_ : ss[i] = .ret e) (w wa t : World)
    (quiet : says attending w = .ok false wa) (run : view (quick evalB fr e) (after (setPos lines[i]!) wa) = .err t) :
    view (bodyFrom fr (.mk ss lines susp) i) w = .err t := by
  rw [bodyFrom.eq_1]
  simp only [dite_eq_left h, view_bind, quiet, End.next, Bool.false_eq_true, ↓reduceIte, view_lift (setPos _), at_, run]

/-- The body of a frame that nobody traces, when nothing waits at its end. -/
theorem value_ok (fr : Frame) (w w1 w2 w3 : World) (v : Value) (untraced : says tracing.get w = .ok false w1)
    (run : view (bodyFrom fr fr.code.body 0) w1 = .ok v w2) (quiet : says attending w2 = .ok false w3) : view (bodyValue fr) w = .ok v w3 := by
  rw [bodyValue.eq_1]
  simp only [view_bind, untraced, run, quiet, End.next, Bool.false_eq_true, ↓reduceIte, view_pure]
theorem value_err (fr : Frame) (w w1 w2 : World) (untraced : says tracing.get w = .ok false w1)
    (run : view (bodyFrom fr fr.code.body 0) w1 = .err w2) : view (bodyValue fr) w = .err w2 := by
  rw [bodyValue.eq_1]
  simp only [view_bind, untraced, run, End.next, Bool.false_eq_true, ↓reduceIte]

/-- The world where the body of `fr` begins: one call deeper, `fr` on top. -/
abbrev entered (fr : Frame) (d : Nat) (w : World) : World := after (enterFrame curFrame.ref fr) (after (setPosPrim depth.ref (d + 1)) w)
/-- The world of the caller again: its frame, its position. -/
abbrev left (fr : Frame) (w : World) : World := after (leaveFrame curFrame.ref fr) (after (setPos fr.callPos) w)

/-- A frame that is run: the depth `d` found at the call is written back after the body, and before anything of the caller goes on. -/
theorem run_ok (fr : Frame) (d lim : Nat) (v : Value) (w w1 w2 w3 w4 : World) (deep : says depth.get w = .ok d w1) (limit : says recLimit.get w1 = .ok lim w2) (room : d < lim)
    (body : view (bodyValue fr) (entered fr d w2) = .ok v w3) (plain : says (hasFrameObj fr) (after (setPosPrim depth.ref d) w3) = .ok false w4) :
    view (runBody fr) w = .ok v (left fr w4) := by
  rw [runBody.eq_1]
  simp only [view_bind, deep, limit, End.next, ge_iff_le, ite_eq_right (Nat.not_le.mpr room), view_lift (setPosPrim _ _), view_lift (enterFrame _ _), view_cases, body, plain,
    Bool.false_eq_true, ↓reduceIte, view_lift (setPos _), view_lift (leaveFrame _ _), view_pure]

/-- At the limit, the body does not run. -/
theorem run_too_deep (fr : Frame) (d lim : Nat) (w w1 w2 : World) (deep : says depth.get w = .ok d w1) (limit : says recLimit.get w1 = .ok lim w2) (full : lim ≤ d) :
    view (runBody fr) w = view (raise "RecursionError" "maximum recursion depth exceeded" : M Value) (after goOn w2) := by
  rw [runBody.eq_1]
  simp only [view_bind, deep, limit, End.next, ge_iff_le, ite_eq_left full, view_lift goOn]

/-- The body raises: `bodyError` has the exception, and the depth of the call. -/
theorem run_err (fr : Frame) (d lim : Nat) (w w1 w2 w3 : World) (deep : says depth.get w = .ok d w1) (limit : says recLimit.get w1 = .ok lim w2) (room : d < lim)
    (body : view (bodyValue fr) (entered fr d w2) = .err w3) : view (runBody fr) w = view (bodyError fr d (takeErr w3).val) (takeErr w3).state := by
  rw [runBody.eq_1]
  simp only [view_bind, deep, limit, End.next, ge_iff_le, ite_eq_right (Nat.not_le.mpr room), view_lift (setPosPrim _ _), view_lift (enterFrame _ _), view_cases, body]

/-- The world of the caller after an exception, the depth `d` written back. -/
abbrev thrown (fr : Frame) (d : Nat) (w : World) : World := after goOn (after (curFrame.set fr.back) (after (setPos fr.callPos) (after (depth.set d) w)))

/-- `bodyError`, when nobody traces: the frame goes in the traceback, the depth and the frame of the caller come back, and the same exception goes on. -/
theorem error_eq (fr : Frame) (d : Nat) (e : Value) (w w1 w2 w3 : World) (plain : says (hasFrameObj fr) (after (caughtAt fr e) w) = .ok false w1)
    (untraced : says tracing.get w1 = .ok false w2) (alone : says traceErr.get (thrown fr d w2) = .ok none w3) :
    view (bodyError fr d e) w = .err (after (pendErr.set e) w3) := by
  rw [bodyError.eq_1]
  simp only [view_bind, view_lift (caughtAt _ _), plain, untraced, alone, End.next, Bool.false_eq_true, ↓reduceIte, view_lift (depth.set _), view_lift (setPos _),
    view_lift (curFrame.set _), view_lift goOn, view_throw]

/-- An exception made by the interpreter is an instance of the class it was asked for. -/
theorem mkExc_class (cls : Value) (args : Array Value) (w : World) : ∃ a x, (mkExc cls args w).val = .obj cls a (.exc x) := by
  cases cls <;> exact ⟨_, _, rfl⟩

/-- `raise` of the interpreter: the exception is made, and waits in `pendErr` for who catches it. -/
theorem raise_eq {α : Type} (cls msg : String) (w : World) : view (raise cls msg : M α) w =
    .err (after (pendErr.set (mkExc (excT cls) #[mkText msg] w).val) (after (mkExc (excT cls) #[mkText msg]) w)) := by
  simp only [raise, view_bind, view_lift, End.next, view_throw]

/-- What the message calls a variable. -/
abbrev nameOf (fr : Frame) (i : Nat) (n : String) : String := if n.isEmpty then fr.code.info.slotNames[i]?.getD "?" else n
/-- The message of CPython. -/
abbrev unboundText (fr : Frame) (i : Nat) (n : String) : String := s!"cannot access local variable '{nameOf fr i n}' where it is not associated with a value"

/-- A local variable that has no value (not a captured one): `UnboundLocalError` is raised, at the position of the name. It is looked at twice, by `quick` and by `evalB`. -/
theorem quick_loc_raises (fr : Frame) (i p : Nat) (n : String) (w t u : World) (read : view (rawLoc fr i) w = .ok .unbound t) (again : view (rawLoc fr i) t = .ok .unbound u)
    (own : fr.code.info.caps.any (·.2 == i) = false) (at_ : p ≠ 0) :
    view (quick evalB fr (.loc i n p)) w = view (raise "UnboundLocalError" (unboundText fr i n) : M Value) (after (setPos p) u) := by
  rw [quick_unbound fr i p n w t read, evalB.eq_def]
  simp only [getLoc, view_bind, again, End.next, unboundLoc, bne_iff_ne, ne_eq, at_, not_false_eq_true, ↓reduceIte, view_lift (setPos p), own, Bool.false_eq_true]

/-- A usual call: the frame is opened on the arguments, run, and its variables are let go of before the caller goes on with the value. -/
theorem call_usual (r : U) (args : Array Value) (kw : Kw) (fr : Frame) (w w1 w2 : World) (usual : says (usualCall r args kw tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2) :
    view (callFunc r args kw) w = (view (runBody fr) w2).next .err fun v t => .ok v (after (endFrame fr) t) := by
  rw [callFunc.eq_1, callFuncB.eq_1]
  simp only [view_bind, usual, opened, End.next, ↓reduceIte, finished, view_lift (endFrame fr), view_pure]

/-- As many arguments as parameters, all by position: they are the first variables, as they stand. -/
theorem bind_positional (fd : FuncData) (args : Array Value) (w : World) (many : args.size = fd.code.info.npos) (nkw : fd.code.info.nkw = 0)
    (var : fd.code.info.hasVar = false) (kws : fd.code.info.hasKw = false) : view (bindArgs fd args #[]) w = .ok args w := by
  simp only [bindArgs, many, nkw, var, kws, Array.isEmpty_empty, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, view_pure]

/-- Fewer, when the last parameters have default values: those complete the array. -/
theorem bind_defaults (fd : FuncData) (args : Array Value) (w : World) (few : args.size < fd.code.info.npos) (enough : fd.code.info.npos - fd.defaults.size ≤ args.size)
    (nkw : fd.code.info.nkw = 0) (var : fd.code.info.hasVar = false) (kws : fd.code.info.hasKw = false) :
    view (bindArgs fd args #[]) w = .ok (pushDefaults fd.defaults (fd.code.info.npos - fd.defaults.size) fd.code.info.npos args.size args) w := by
  simp only [bindArgs, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt few), few, enough, nkw, var, kws, Array.isEmpty_empty, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.true_and,
    Bool.and_true, Bool.false_eq_true, decide_true, ↓reduceIte, view_pure]

/-- A call that is not usual, of a function that needs nothing special and has no captured variable: `bindArgs` first, then the same. -/
theorem call_plain (r : U) (args a : Array Value) (kw : Kw) (fd : FuncData) (fr : Frame) (w w1 w2 w3 w4 w5 : World)
    (unusual : says (usualCall r args kw tracing.ref Mon.watching.ref) w = .ok false w1) (plain : says (plainCall r tracing.ref Mon.watching.ref) w1 = .ok true w2)
    (data : says (r.ref FuncData).get w2 = .ok fd w3) (own : fd.vector = 0) (cells : fd.code.info.cells.isEmpty = true) (caps : fd.code.info.caps.isEmpty = true)
    (bound : view (bindArgs fd args kw) w3 = .ok a w4) (opened : says (openFrame r a curFrame.ref curPos.ref) w4 = .ok fr w5) :
    view (callFunc r args kw) w = (view (runBody fr) w5).next .err fun v t => .ok v (after (endFrame fr) t) := by
  rw [callFunc.eq_1, callFuncB.eq_1]
  simp only [view_bind, unusual, plain, data, own, cells, caps, bound, opened, End.next, ↓reduceIte, Bool.false_eq_true, Bool.and_self, bne_self_eq_false, finished,
    view_lift (endFrame fr), view_pure]

/-- `P` stays true when the primitive runs. What the primitives in C keep is said with it, as a hypothesis. -/
def Keeps {α : Type} (P : World → Prop) (x : BaseIO α) : Prop := ∀ w, P w → P (after x w)
theorem as_was {W : Type} {P : W → Prop} {w t : W} (same : t = w) (h : P w) : P t := by rw [same]; exact h
/-- **To read a cell changes nothing that is told**, whatever is told: `Cell.get` says in its type that it leaves the world (`Cell.get_state`; what that means of counts of references is said there). Not so of `Cell.read`. -/
theorem get_keeps {α : Type} (c : Cell α) (P : World → Prop) : Keeps P c.get := fun w h => as_was (c.get_state w) h
/-- `x` leads from the worlds of `P` to those of `Q`: what it does costs something that `P` tells of, as one of the objects that can be made before the next alert. -/
def Leads {α : Type} (P : World → Prop) (x : BaseIO α) (Q : World → Prop) : Prop := ∀ w, P w → Q (after x w)
theorem Keeps.step {α : Type} {P : World → Prop} {x : BaseIO α} (k : Keeps P x) {w t : World} {a : α} (run : says x w = .ok a t) (h : P w) : P t := by
  rw [says, view_lift] at run
  injection run with _ e
  exact e ▸ k w h

/-- `P` is true again once the exception `e`, put in `pendErr` by who raises, is taken from there by who catches. **While an exception waits, no `P` is told of the world**: the interpreter runs nothing between the two,
and a program in Lean that called it then would be refused (`refusal`, `Resume.lean`). So what is known where something raises is said of the world as it is once the exception is taken; a `P` that stayed
true across `pendErr.set e` alone could not say that `refusal` answers nothing. -/
def Carries (P : World → Prop) (e : Value) : Prop := ∀ w, P w → P (after takeErr (after (pendErr.set e) w))

/-- What the cell `c` holds. -/
def Reads {α : Type} (c : Cell α) (a : α) (w : World) : Prop := (c.get w).val = a

/-- What the end of a call of `fr`, by a value or by an exception, does besides writing the depth: `P` stays true. -/
structure Leaves (fr : Frame) (P : World → Prop) : Prop where
  look : Keeps P (hasFrameObj fr)
  pos : Keeps P (setPos fr.callPos)
  leave : Keeps P (leaveFrame curFrame.ref fr)
  drop : Keeps P (endFrame fr)
  back : Keeps P (curFrame.set fr.back)
  go : Keeps P goOn
  other : Keeps P traceErr.get
  wait : ∀ e, Carries P e

/-- After a call that ends with a value, the depth is that of the caller again: `setPosPrim` writes (`written`), and nothing after it undoes that. -/
theorem depth_ok (fr : Frame) (d : Nat) (w3 w4 : World) (plain : says (hasFrameObj fr) (after (setPosPrim depth.ref d) w3) = .ok false w4)
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) {R : World → Prop} (there : R (after (setPosPrim depth.ref d) w3)) (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    Reads depth d (after (endFrame fr) (left fr w4)) ∧ R (after (endFrame fr) (left fr w4)) :=
  calm.drop _ (calm.leave _ (calm.pos _ (calm.look.step plain ⟨written w3, there⟩)))
/-- And after one that ends with an exception (`error_eq`). -/
theorem depth_err (fr : Frame) (d : Nat) (e : Value) (w2 w3 : World) (alone : says traceErr.get (thrown fr d w2) = .ok none w3)
    (written : ∀ w, Reads depth d (after (depth.set d) w)) {R : World → Prop} (there : R (after (depth.set d) w2)) (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    Reads depth d (after takeErr (after (pendErr.set e) w3)) ∧ R (after takeErr (after (pendErr.set e) w3)) :=
  calm.wait e _ (calm.other.step alone (calm.go _ (calm.back _ (calm.pos _ ⟨written w2, there⟩))))

/-- Both, where each stays. -/
theorem Leaves.both {fr : Frame} {P Q : World → Prop} (one : Leaves fr P) (two : Leaves fr Q) : Leaves fr fun w => P w ∧ Q w :=
  ⟨fun _ h => ⟨one.look _ h.1, two.look _ h.2⟩, fun _ h => ⟨one.pos _ h.1, two.pos _ h.2⟩, fun _ h => ⟨one.leave _ h.1, two.leave _ h.2⟩, fun _ h => ⟨one.drop _ h.1, two.drop _ h.2⟩,
    fun _ h => ⟨one.back _ h.1, two.back _ h.2⟩, fun _ h => ⟨one.go _ h.1, two.go _ h.2⟩, fun _ h => ⟨one.other _ h.1, two.other _ h.2⟩, fun e _ h => ⟨one.wait e _ h.1, two.wait e _ h.2⟩⟩

/-- `P` tells the worlds where `fr` runs undisturbed: nothing waits (`attention`), nobody traces, no program has asked for the object of the frame; and looking at that, or noting
where the program is, leaves them so. What `P` says of the variables, or of the depth, is up to who uses it. -/
structure Still (fr : Frame) (P : World → Prop) : Prop where
  quiet : ∀ w, P w → (attending w).val = false
  untraced : ∀ w, P w → (tracing.get w).val = false
  plain : ∀ w, P w → (hasFrameObj fr w).val = false
  quiet_keeps : Keeps P attending
  untraced_keeps : Keeps P tracing.get
  plain_keeps : Keeps P (hasFrameObj fr)
  pos_keeps : ∀ p, Keeps P (setPos p)
/-- And the housekeeping of a call leaves them so. The depth is written: such a `P` says nothing of it. For a body that calls another function, whose depth has to be known, see
`call_in`. -/
structure Steady (fr : Frame) (P : World → Prop) : Prop extends Still fr P where
  deep_keeps : Keeps P depth.get
  limit_keeps : Keeps P recLimit.get
  depth_keeps : ∀ d, Keeps P (setPosPrim depth.ref d)
  enter_keeps : Keeps P (enterFrame curFrame.ref fr)
instance (fr : Frame) (P : World → Prop) : CoeOut (Steady fr P) (Still fr P) := ⟨Steady.toStill⟩

theorem says_of {α : Type} (x : BaseIO α) (w : World) (a : α) (h : (x w).val = a) : says x w = .ok a (after x w) := by rw [says, view_lift, h]

/-- `x` opens the frame `fr`, runs its body and gives its value: a call, in whatever way its arguments were put in their places. -/
theorem run_in {x : M Value} (fr : Frame) (d : Nat) (v : Value) (P P' R : World → Prop) (still : Still fr P) (still' : Still fr P')
    (w w2 : World) (opened : view x w = (view (runBody fr) w2).next .err fun v t => .ok v (after (endFrame fr) t))
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val) (start : P (entered fr d (after recLimit.get (after depth.get w2))))
    (body : ∀ s, P s → ∃ t, view (bodyFrom fr fr.code.body 0) s = .ok v t ∧ P' t ∧ R t)
    (ended : ∀ t, P' t → (hasFrameObj fr (after (setPosPrim depth.ref d) t)).val = false)
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) (look : Keeps R attending) (back : Keeps R (setPosPrim depth.ref d))
    (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    ∃ u, view x w = .ok v u ∧ Reads depth d u ∧ R u := by
  obtain ⟨t, run, pt, rt⟩ := body _ (still.untraced_keeps _ start)
  have plain := says_of (hasFrameObj fr) _ _ (ended _ (still'.quiet_keeps _ pt))
  have all := run_ok fr d _ v w2 _ _ _ _ (says_of depth.get _ _ deep) (says_of recLimit.get _ _ rfl) room
    (value_ok fr _ _ _ _ _ (says_of tracing.get _ _ (still.untraced _ start)) run (says_of attending _ _ (still'.quiet _ pt))) plain
  refine ⟨_, ?_, calm.drop _ (calm.leave _ (calm.pos _ (calm.look _ ⟨written _, back _ (look _ rt)⟩)))⟩
  rw [opened, all]
  rfl
/-- A call whose body is known from the world where it begins, `entered fr d _`, on: `P` may say that the depth is `d + 1` there. `calm`: what ends the call leaves the depth and `R`, together: whoever tells of the
world may need the one for the other (`Leaves.both`). `ended`: after the body no program holds the frame. -/
theorem call_in (r : U) (args : Array Value) (kw : Kw) (fr : Frame) (d : Nat) (v : Value) (P P' R : World → Prop) (still : Still fr P) (still' : Still fr P')
    (w w1 w2 : World) (usual : says (usualCall r args kw tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val) (start : P (entered fr d (after recLimit.get (after depth.get w2))))
    (body : ∀ s, P s → ∃ t, view (bodyFrom fr fr.code.body 0) s = .ok v t ∧ P' t ∧ R t)
    (ended : ∀ t, P' t → (hasFrameObj fr (after (setPosPrim depth.ref d) t)).val = false)
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) (look : Keeps R attending) (back : Keeps R (setPosPrim depth.ref d))
    (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    ∃ u, view (callFunc r args kw) w = .ok v u ∧ Reads depth d u ∧ R u :=
  run_in fr d v P P' R still still' w w2 (call_usual r args kw fr w w1 w2 usual opened) deep room start body ended written look back calm
/-- `run_in` for a body that raises. -/
theorem run_in_err {x : M Value} (fr : Frame) (d : Nat) (e : Value) (P P' R : World → Prop) (still : Still fr P) (still' : Still fr P')
    (w w2 : World) (opened : view x w = (view (runBody fr) w2).next .err fun v t => .ok v (after (endFrame fr) t))
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val) (t : World)
    (start : P (entered fr d (after recLimit.get (after depth.get w2))))
    (run : view (bodyFrom fr fr.code.body 0) (after tracing.get (entered fr d (after recLimit.get (after depth.get w2)))) = .err t) (waits : (takeErr t).val = e)
    (pc : P' (after (caughtAt fr e) (after takeErr t))) (rc : R (after (caughtAt fr e) (after takeErr t)))
    (alone : ∀ w, P' w → (traceErr.get (thrown fr d w)).val = none)
    (written : ∀ w, Reads depth d (after (depth.set d) w)) (calm : Leaves fr fun w => Reads depth d w ∧ R w)
    (look : Keeps R tracing.get) (back : Keeps R (depth.set d)) (plain : Keeps R (hasFrameObj fr)) :
    ∃ u, view x w = .err (after (pendErr.set e) u) ∧ Reads depth d (after takeErr (after (pendErr.set e) u)) ∧ R (after takeErr (after (pendErr.set e) u)) := by
  have ph := still'.plain_keeps _ pc
  have all := run_err fr d _ w2 _ _ _ (says_of depth.get _ _ deep) (says_of recLimit.get _ _ rfl) room
    (value_err fr _ _ _ (says_of tracing.get _ _ (still.untraced _ start)) run)
  have last := says_of traceErr.get _ _ (alone _ (still'.untraced_keeps _ ph))
  refine ⟨_, ?_, calm.wait e _ (calm.other _ (calm.go _ (calm.back _ (calm.pos _ ⟨written _, back _ (look _ (plain _ rc))⟩))))⟩
  rw [opened, all, waits,
    error_eq fr d _ _ _ _ _ (says_of (hasFrameObj fr) _ _ (still'.plain _ pc)) (says_of tracing.get _ _ (still'.untraced _ ph)) last]
  rfl
/-- The same for a body that raises: it ends in `t`, where `e` waits. -/
theorem call_in_err (r : U) (args : Array Value) (kw : Kw) (fr : Frame) (d : Nat) (e : Value) (P P' R : World → Prop) (still : Still fr P) (still' : Still fr P')
    (w w1 w2 : World) (usual : says (usualCall r args kw tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val) (t : World)
    (start : P (entered fr d (after recLimit.get (after depth.get w2))))
    (run : view (bodyFrom fr fr.code.body 0) (after tracing.get (entered fr d (after recLimit.get (after depth.get w2)))) = .err t) (waits : (takeErr t).val = e)
    (pc : P' (after (caughtAt fr e) (after takeErr t))) (rc : R (after (caughtAt fr e) (after takeErr t)))
    (alone : ∀ w, P' w → (traceErr.get (thrown fr d w)).val = none)
    (written : ∀ w, Reads depth d (after (depth.set d) w)) (calm : Leaves fr fun w => Reads depth d w ∧ R w)
    (look : Keeps R tracing.get) (back : Keeps R (depth.set d)) (plain : Keeps R (hasFrameObj fr)) :
    ∃ u, view (callFunc r args kw) w = .err (after (pendErr.set e) u) ∧ Reads depth d (after takeErr (after (pendErr.set e) u)) ∧ R (after takeErr (after (pendErr.set e) u)) :=
  run_in_err fr d e P P' R still still' w w2 (call_usual r args kw fr w w1 w2 usual opened) deep room t start run waits pc rc alone written calm look back plain

/-- **A call, from `callFunc` to the value**, for whoever follows the body: if the body, begun undisturbed (`P`), ends with `v`, undisturbed (`P'`), so does the call; the depth is that of the
caller, and what the body has made true (`R`) still is. `openFrame`, in C, puts the arguments in the variables: what `P` says of them is known at `start`. -/
theorem call_body (r : U) (args : Array Value) (kw : Kw) (fr : Frame) (d : Nat) (v : Value) (P P' R : World → Prop) (steady : Steady fr P)
    (steady' : Steady fr P') (w w1 w2 : World) (usual : says (usualCall r args kw tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val)
    (body : ∀ s, P s → ∃ t, view (bodyFrom fr fr.code.body 0) s = .ok v t ∧ P' t ∧ R t)
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) (calm : Leaves fr fun w => Reads depth d w ∧ R w)
    (still : Keeps R attending) (back : Keeps R (setPosPrim depth.ref d)) :
    ∃ u, view (callFunc r args kw) w = .ok v u ∧ Reads depth d u ∧ R u := by
  exact call_in r args kw fr d v P P' R steady.toStill steady'.toStill w w1 w2 usual opened deep room
    (steady.enter_keeps _ (steady.depth_keeps (d + 1) _ (steady.limit_keeps _ (steady.deep_keeps _ start)))) body (fun t pt => steady'.plain _ (steady'.depth_keeps d _ pt))
    written still back calm

/-- The frame is put in the traceback of the exception `e`, **which makes an object**: from `P` to `Q`. No `P` that says that nothing
is due (`Still`) is kept by that: every 1024 objects something is. -/
structure Unwinds (fr : Frame) (e : Value) (P Q : World → Prop) : Prop where
  caught : Leads P (caughtAt fr e) Q

/-- **A call, from `callFunc` to the exception**: if the body, begun in `P`, raises `e`, which `Q` tells something of, in `P'`, so does the
call; the depth is that of the caller, and what the body has
made true (`R`) is `R'` now. `P''`: `P'`, with one object more made. `taken`: `pendErr` gives back what was put there. -/
theorem call_body_err (r : U) (args : Array Value) (kw : Kw) (fr : Frame) (d : Nat) (P P' P'' R R' : World → Prop) (Q : Value → Prop)
    (steady : Steady fr P) (steady' : Steady fr P'') (unwinds : ∀ e, Q e → Unwinds fr e P' P'')
    (w w1 w2 : World) (usual : says (usualCall r args kw tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val)
    (body : ∀ s, P s → ∃ e t, view (bodyFrom fr fr.code.body 0) s = .err (after (pendErr.set e) t) ∧ Q e ∧
      P' (after takeErr (after (pendErr.set e) t)) ∧ R (after takeErr (after (pendErr.set e) t)))
    (taken : ∀ e w, (takeErr (after (pendErr.set e) w)).val = e) (alone : ∀ w, P'' w → (traceErr.get (thrown fr d w)).val = none)
    (written : ∀ w, Reads depth d (after (depth.set d) w)) (calm : Leaves fr fun w => Reads depth d w ∧ R' w)
    (still : Keeps R' tracing.get) (back : Keeps R' (depth.set d)) (look : Keeps R' (hasFrameObj fr)) (unwound : ∀ e, Q e → Unwinds fr e R R') :
    ∃ e u, view (callFunc r args kw) w = .err (after (pendErr.set e) u) ∧ Q e ∧ Reads depth d (after takeErr (after (pendErr.set e) u)) ∧ R' (after takeErr (after (pendErr.set e) u)) := by
  have p5 : P (entered fr d _) := steady.enter_keeps _ (steady.depth_keeps (d + 1) _ (steady.limit_keeps _ (steady.deep_keeps _ start)))
  obtain ⟨e, t, run, qe, pt, rt⟩ := body _ (steady.untraced_keeps _ p5)
  have ⟨u, all, deep', ru⟩ := call_in_err r args kw fr d e P P'' R' steady.toStill steady'.toStill w w1 w2 usual opened deep room _ p5 run (taken e t)
    ((unwinds e qe).caught _ pt) ((unwound e qe).caught _ rt)
    alone written calm still back look
  exact ⟨e, u, all, qe, deep', ru⟩

theorem keeps_true {α : Type} (x : BaseIO α) : Keeps (fun _ => True) x := fun _ _ => trivial
theorem leaves_true (fr : Frame) : Leaves fr fun _ => True :=
  ⟨keeps_true _, keeps_true _, keeps_true _, keeps_true _, keeps_true _, keeps_true _, keeps_true _, fun _ _ _ => trivial⟩
theorem unwinds_true (fr : Frame) (e : Value) : Unwinds fr e (fun _ => True) fun _ => True := ⟨fun _ _ => trivial⟩

/-- **`f(a0, …, ak)` for `def f(p0, …, pk): return pi`** gives the `i`th argument, and the depth of the caller is back: from `callFunc`, through the frame, `bodyFrom` and
`return`. The work of C is in the hypotheses: `openFrame` puts the arguments in the variables, in their order (`start`, `params`). -/
theorem call_param (r : U) (args : Array Value) (fr : Frame) (i p : Nat) (n : String) (lines : Array Nat) (susp : Bool) (d : Nat) (h : i < args.size) (value : args[i] ≠ .unbound)
    (ss : Array S) (any : 0 < ss.size) (first : ss[0] = .ret (.loc i n p)) (code : fr.code.body = .mk ss lines susp)
    (P : World → Prop) (steady : Steady fr P)
    (params : ∀ w, P w → ∀ (j : Nat) (h : j < args.size), ∃ t, view (rawLoc fr j) w = .ok args[j] t ∧ P t)
    (w w1 w2 : World) (usual : says (usualCall r args #[] tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val)
    (written : ∀ w, Reads depth d (after (setPosPrim depth.ref d) w)) {R : World → Prop} (held : ∀ w, P w → R w) (look : Keeps R attending) (back : Keeps R (setPosPrim depth.ref d))
    (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    ∃ u, view (callFunc r args #[]) w = .ok args[i] u ∧ Reads depth d u ∧ R u :=
  call_body r args #[] fr d args[i] P P R steady steady w w1 w2 usual opened start deep room (fun s ps => by
    obtain ⟨t, read, pt⟩ := params _ (steady.pos_keeps lines[0]! _ (steady.quiet_keeps _ ps)) i h
    refine ⟨_, ?_, steady.quiet_keeps _ pt, held _ (steady.quiet_keeps _ pt)⟩
    rw [code]
    exact body_ret fr ss lines susp 0 any (.loc i n p) first _ _ t _ _ (says_of attending _ _ (steady.quiet _ ps)) (quick_loc fr i p n _ t _ read value)
      (says_of attending _ _ (steady.quiet _ pt))) written calm look back

/-- **`f(…)` for `def f(…): return x`, where the variable `x` has no value** (there is an assignment after the `return`), raises an instance of
`UnboundLocalError`, and the depth of the caller is back. -/
theorem call_unbound (r : U) (args : Array Value) (fr : Frame) (i p : Nat) (n : String) (lines : Array Nat) (susp : Bool) (d : Nat) (at_ : p ≠ 0)
    (own : fr.code.info.caps.any (·.2 == i) = false)
    (ss : Array S) (any : 0 < ss.size) (first : ss[0] = .ret (.loc i n p)) (code : fr.code.body = .mk ss lines susp)
    (P P1 P2 : World → Prop) (steady : Steady fr P) (steady' : Steady fr P2)
    (unwinds : ∀ e, (∃ a x, e = .obj (excT "UnboundLocalError") a (.exc x)) → Unwinds fr e P1 P2) (waits : ∀ e, Carries P1 e)
    (made : Leads P (mkExc (excT "UnboundLocalError") #[mkText (unboundText fr i n)]) P1)
    (empty : ∀ w, P w → ∃ t, view (rawLoc fr i) w = .ok .unbound t ∧ P t)
    (w w1 w2 : World) (usual : says (usualCall r args #[] tracing.ref Mon.watching.ref) w = .ok true w1)
    (opened : says (openFrame r args curFrame.ref curPos.ref) w1 = .ok fr w2) (start : P w2)
    (deep : Reads depth d w2) (room : d < (recLimit.get (after depth.get w2)).val)
    (taken : ∀ e w, (takeErr (after (pendErr.set e) w)).val = e) (alone : ∀ w, P2 w → (traceErr.get (thrown fr d w)).val = none)
    (written : ∀ w, Reads depth d (after (depth.set d) w)) {R : World → Prop} (held : ∀ w, P2 w → R w) (look : Keeps R tracing.get) (back : Keeps R (depth.set d)) (seen : Keeps R (hasFrameObj fr))
    (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    ∃ e u, view (callFunc r args #[]) w = .err (after (pendErr.set e) u) ∧ (∃ a x, e = .obj (excT "UnboundLocalError") a (.exc x)) ∧
      Reads depth d (after takeErr (after (pendErr.set e) u)) ∧ R (after takeErr (after (pendErr.set e) u)) :=
  call_body_err r args #[] fr d P P1 P2 P1 R (fun e => ∃ a x, e = .obj (excT "UnboundLocalError") a (.exc x)) steady steady' unwinds
    w w1 w2 usual opened start deep room (fun s ps => by
      obtain ⟨t, read, pt⟩ := empty _ (steady.pos_keeps lines[0]! _ (steady.quiet_keeps _ ps))
      obtain ⟨u, again, pu⟩ := empty _ pt
      have loc := quick_loc_raises fr i p n _ t u read again own at_
      rw [raise_eq] at loc
      rw [code]
      exact ⟨_, _, body_ret_err fr ss lines susp 0 any (.loc i n p) first _ _ _ (says_of attending _ _ (steady.quiet _ ps)) loc, mkExc_class _ _ _,
        waits _ _ (made _ (steady.pos_keeps p _ pu)), waits _ _ (made _ (steady.pos_keeps p _ pu))⟩)
    taken alone written calm look back seen fun e is => ⟨fun w h => held _ ((unwinds e is).caught w h)⟩

end LeanPython.VM.Kernel
