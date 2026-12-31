/- A method written in C, from `xs.m(…)` in a program to the function that is registered for it: `callNat` finds it in the class of the value, `callV` reads its record, `bindSig` puts the arguments in order. Then `def last(xs): return xs.pop()`
and `def take(xs, i): return xs.pop(i)`, from the call to the value or to the `IndexError`. After `KernelPop.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelPop
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M
-- ------------------------------------------------------------
-- What is registered
-- ------------------------------------------------------------

/-- The function that `regS` puts in the record of a method: the arguments in order, then `f`. `shown`: its name in the messages, `q`: with that of the class. -/
def methodFn (shown q sig : String) (f : Value → Array Value → M Value) : Fn :=
  let g := Thunk.mk fun _ => parseSig sig
  fun a kw => do
    let self := a[0]!
    let b ← bindSig shown q g.get (restArr a) kw
    holding self (f self b)
/-- **It is what `regS` registers**, by its definition. -/
theorem registers (c : Value) (name sig : String) (f : Value → Array Value → M Value) (plain : name ≠ "__init__") :
    regS c name sig f = (do let q := s!"{← clsName c}.{name}"; regRaw c name (methodFn name q sig f)) := by
  have : (name == "__init__") = false := by simpa using plain
  simp only [regS, this]; rfl

/-- The arguments of a method, without the object: `restArr` is a function in C, whose type says what it gives (`restArr_eq`); so is `padArr` (`padArr_eq`). -/
theorem restArr_cons (v : Value) (a : Array Value) : restArr (#[v] ++ a) = a := by rw [restArr_eq]; simp
/-- What `parseSig` reads in a signature: `n` parameters, all by position, the first `least` of them required. -/
structure Signed (sig : String) (least n : Nat) : Prop where
  least_ : (parseSig sig).least = least
  npos : (parseSig sig).npos = n
  names : (parseSig sig).names.size = n
/-- **No hypothesis for a signature that stands in the source**: a calculation, which the kernel does. -/
theorem Signed.of {sig : String} {least n : Nat} (h : (parseSig sig).least = least ∧ (parseSig sig).npos = n ∧ (parseSig sig).names.size = n) : Signed sig least n := ⟨h.1, h.2.1, h.2.2⟩
theorem signed_pop : Signed popSig 0 1 := .of (by decide)
/-- `list` has at `n` the method whose function is `f`: values that are read once, where the run starts. `c`: the class, `r`: the cell of the record. -/
structure Facts.ListMethod (X : Facts) (n : Nm) (sig : String) (f : Value → Array Value → M Value) (c r : U) : Prop where
  /-- No more than the name of a cell: there is one (`list_class`). -/
  cls : listT = .cls c
  found : ∃ ci tag, X.classes c = some ci ∧ ci.has n = some (.bi tag 1 r)
  record : ∃ nf shown q, X.records r = some nf ∧ isCls listT nf.owner = true ∧ nf.fn = methodFn shown q sig f

theorem list_class : ∃ c, listT = .cls c := listC.2
section
variable {α : Type}
theorem holding_ok {v : Value} {x : M α} {w t : World} {a : α} (run : view x w = .ok a t) : view (holding v x) w = .ok a (after (keepOn v) t) := by
  have e : raw (holding v x) w = (fun r : Out α => (⟨r.val, after (keepOn v) r.state⟩ : Out α)) (raw x w) := by with_unfolding_all rfl
  unfold view at *; rw [e]; revert run
  obtain ⟨_ | _ | b, u⟩ := (raw x w : Out α) <;> intro run <;> simp [Out.view] at run ⊢
  exact ⟨run.1, by rw [run.2]⟩
theorem holding_err {v : Value} {x : M α} {w t : World} (run : view x w = .err t) : view (holding v x) w = .err (after (keepOn v) t) := by
  have e : raw (holding v x) w = (fun r : Out α => (⟨r.val, after (keepOn v) r.state⟩ : Out α)) (raw x w) := by with_unfolding_all rfl
  unfold view at *; rw [e]; revert run
  obtain ⟨_ | _ | b, u⟩ := (raw x w : Out α) <;> intro run <;> simp [Out.view] at run ⊢
  rw [run]
end

/-- **What the end of `holding` keeps**: all that is told, and an exception that waits. It is one empty instruction in C. `keep`: `keepOn`. -/
structure Any.Holds {W : Type} (m : Machine W Frame U) (keep : Value → W → W) (A : Life → W → Prop) : Prop where
  keep_ : ∀ (L : Life) v, Stays (A L) (keep v)
  waits : ∀ (L : Life) v w, A L (m.mem.take w).2 → (m.mem.take (keep v w)).1 = (m.mem.take w).1 ∧ A L (m.mem.take (keep v w)).2
/-- The laws, of the interpreter. -/
abbrev Holds (A : Life → World → Prop) : Prop := Any.Holds python (fun v => after (keepOn v)) A
/-- **No hypothesis**: the instruction leaves the world as it was (`keepOn_state`), whatever is told. -/
theorem holds_all (A : Life → World → Prop) : Holds A where
  keep_ _ v w h := by unfold after; rw [keepOn_state]; exact h
  waits _ v w h := by unfold after; rw [keepOn_state]; exact ⟨rfl, h⟩

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (K : Holds A) {s : Stock} {F : Frame → Option Vars} {d : Nat} {r : U}
include G
/-- What a method in C comes to, once the object and its class are known (`callNat`): its function, with the arguments that are not given as `unbound`. -/
theorem nat_method {fr : Frame} {p least m : Nat} {v : Value} {n : Nm} {args : Array LeanPython.VM.E} {as : List Value} {sig : String} {f : Value → Array Value → M Value} {c c' : U}
    (cls : typeOf v = .cls c) (found_ : ∃ ci tag, X.classes c = some ci ∧ ci.has n = some (.bi tag 1 c')) (record : ∃ nf shown q, X.records c' = some nf ∧ isCls (.cls c) nf.owner = true ∧ nf.fn = methodFn shown q sig f)
    (S : Signed sig least m) (few : least ≤ as.length) (many : as.length ≤ m) (calls : Calls fr (Any.Told A s F d))
    (each : ∀ w, Any.Told A s F d w → ∃ t, Runs fr args.toList w as t ∧ Any.Told A s F d t) (w : World) (h3 : Any.Told A s F d w) :
    ∃ t, Any.Told A s F d t ∧ view (callNat fr v n args p) w = view (holding v (f v (as.toArray ++ Array.replicate (m - as.length) .unbound))) t := by
  obtain ⟨ci, tag, cls_, has⟩ := found_
  obtain ⟨nf, shown, qual, rec_, own, is⟩ := record
  have found := says_of (mroStr c n.h n.s) _ _ (by obtain ⟨_, a, _⟩ := h3; exact G.sought _ c c .unbound ci n _ _ cls_ has a)
  have h4 : Any.Told A s F d _ := Any.held_keeps (fun L => G.sought_keeps L c c .unbound n) _ h3
  obtain ⟨w5, runs, h5⟩ := each _ h4
  have args_ : view (evalArgs fr args ((Array.mkEmpty (args.size + 1)).push v) 0) (after (mroStr c n.h n.s) w) = .ok (#[v] ++ as.toArray) w5 := args_ok runs 0 _ rfl
  have h6 := calls.pos_keeps p _ h5
  have q6 := says_of attending _ _ (calls.quiet _ h6)
  have h7 := calls.quiet_keeps _ h6
  have q7 := says_of stackLow _ _ (calls.room _ h7)
  have h8 := calls.room_keeps _ h7
  have q8 := says_of (rdFn c') _ _ (by obtain ⟨_, a, _⟩ := h8; exact G.record _ _ _ _ rec_ a)
  have h9 : Any.Told A s F d _ := Any.held_keeps (fun L => G.record_keeps L c') _ h8
  have size : 0 < (#[v] ++ as.toArray).size := by simp
  have first : (#[v] ++ as.toArray)[0] = v := by simp
  refine ⟨_, h9, ?_⟩
  rw [callNat.eq_1]
  simp only [cls, view_bind, found, End.next]
  rw [callArgs.eq_1]
  simp only [view_bind, args_, End.next, view_lift (setPos p)]
  rw [callV.eq_def]
  simp only [view_bind, show view (liftM attending) (setPos p w5).state = _ from q6, q7, q8, End.next, Bool.false_eq_true, ↓reduceIte, dite_eq_left size, first, cls, own, is]
  unfold methodFn
  have g0 : (#[v] ++ as.toArray)[0]! = v := by simp
  have b : bindSig shown qual (Thunk.mk fun _ => parseSig sig).get as.toArray #[] = pure (as.toArray ++ Array.replicate (m - as.length) .unbound) := by
    have : (Thunk.mk fun _ => parseSig sig).get = parseSig sig := rfl
    rw [this, bindSig, S.least_, S.npos, S.names, padArr_eq]
    simp [few, many]
  simp only [g0, restArr_cons, b, view_bind, view_pure, End.next]
  rfl
/-- **`o.n(…)` for a list `o`, where `n` is a method in C of `list`, comes to its function**, with the arguments that are not given as `unbound`; from a world where the same is told as after the arguments. Not `append`, which has a way of its own. -/
theorem list_method {fr : Frame} {p q least m : Nat} {o : LeanPython.VM.E} {n : Nm} {args : Array LeanPython.VM.E} {as : List Value} {sig : String} {f : Value → Array Value → M Value} {c c' : U} {B : World → Prop}
    (M : X.ListMethod n sig f c c') (S : Signed sig least m) (other : (n.h != appendH) = true) (few : least ≤ as.length) (many : as.length ≤ m) (calls : Calls fr (Any.Told A s F d))
    (obj : Does B (quick evalB fr o) (.list r) (Any.Told A s F d)) (each : ∀ w, Any.Told A s F d w → ∃ t, Runs fr args.toList w as t ∧ Any.Told A s F d t) (w : World) (bw : B w) :
    ∃ t, Any.Told A s F d t ∧ view (quick evalB fr (.meth p q o n args)) w = view (holding (.list r) (f (.list r) (as.toArray ++ Array.replicate (m - as.length) .unbound))) t := by
  obtain ⟨w1, one, h1⟩ := obj w bw
  have h2 := calls.pos_keeps q _ h1
  have q2 := says_of attending _ _ (calls.quiet _ h2)
  obtain ⟨t, ht, run⟩ := nat_method G (p := p) (v := .list r) M.cls M.found (by obtain ⟨nf, sh, q, a, b, e⟩ := M.record; exact ⟨nf, sh, q, a, by rw [← M.cls]; exact b, e⟩) S few many calls each _ (calls.quiet_keeps _ h2)
  refine ⟨t, ht, ?_⟩
  have start : view (quick evalB fr (.meth p q o n args)) w = view (evalB fr (.meth p q o n args)) w := rfl
  rw [start, evalB.eq_def]
  simp only [view_bind, one, End.next, view_lift (setPos q), q2, Bool.false_eq_true, ↓reduceIte, other]
  exact run
include K
/-- Such a call gives what the function gives. -/
theorem told_method {fr : Frame} {p q least m : Nat} {o : LeanPython.VM.E} {n : Nm} {args : Array LeanPython.VM.E} {as : List Value} {sig : String} {f : Value → Array Value → M Value} {c c' : U} {B : World → Prop} {t : Stock} {v : Value}
    (M : X.ListMethod n sig f c c') (S : Signed sig least m) (other : (n.h != appendH) = true) (few : least ≤ as.length) (many : as.length ≤ m) (calls : Calls fr (Any.Told A s F d))
    (obj : Does B (quick evalB fr o) (.list r) (Any.Told A s F d)) (each : ∀ w, Any.Told A s F d w → ∃ t, Runs fr args.toList w as t ∧ Any.Told A s F d t)
    (does : Does (Any.Told A s F d) (f (.list r) (as.toArray ++ Array.replicate (m - as.length) .unbound)) v (Any.Told A t F d)) : Does B (quick evalB fr (.meth p q o n args)) v (Any.Told A t F d) := by
  intro w bw
  obtain ⟨w1, h1, eq⟩ := list_method G (p := p) (q := q) M S other few many calls obj each w bw
  obtain ⟨u, run, hu⟩ := does w1 h1
  exact ⟨_, by rw [eq]; exact holding_ok run, Any.held_keeps (fun L => K.keep_ L _) u hu⟩
/-- And raises what it raises: the exception waits while `holding` ends. -/
theorem told_method_err {fr : Frame} {p q least m : Nat} {o : LeanPython.VM.E} {n : Nm} {args : Array LeanPython.VM.E} {as : List Value} {sig : String} {f : Value → Array Value → M Value} {c c' : U} {B : World → Prop} {t : Stock} {ve : U}
    {given : Array Value} (M : X.ListMethod n sig f c c') (S : Signed sig least m) (other : (n.h != appendH) = true) (few : least ≤ as.length) (many : as.length ≤ m) (calls : Calls fr (Any.Told A s F d))
    (obj : Does B (quick evalB fr o) (.list r) (Any.Told A s F d)) (each : ∀ w, Any.Told A s F d w → ∃ t, Runs fr args.toList w as t ∧ Any.Told A s F d t)
    (raises : Raised (Any.Told A s F d) (f (.list r) (as.toArray ++ Array.replicate (m - as.length) .unbound)) fun e u => Thrown (fun s => Any.Told A s F d) t ve given e u) :
    Raised B (quick evalB fr (.meth p q o n args)) fun e u => Thrown (fun s => Any.Told A s F d) t ve given e u := by
  intro w bw
  obtain ⟨w1, h1, eq⟩ := list_method G (p := p) (q := q) M S other few many calls obj each w bw
  obtain ⟨u, run, a, x, is, na, nx, old, cells, hu, rest⟩ := raises w1 h1
  obtain ⟨same, hu⟩ := K.waits _ (.list r) u hu
  exact ⟨_, by rw [eq]; exact holding_err run, a, x, Eq.trans same is, na, nx, old, cells, hu, rest⟩
end

/-- `return e`, where `e` raises. -/
theorem raised_return {fr : Frame} {P : World → Prop} {ss : Array S} {lines : Array Nat} {susp : Bool} {i : Nat} {e : LeanPython.VM.E} {E : Value → World → Prop} (h : i < ss.size) (at_ : ss[i] = .ret e) (still : Still fr P)
    (raises : Raised P (quick evalB fr e) E) : Raised P (bodyFrom fr (.mk ss lines susp) i) E := by
  intro w aw; obtain ⟨t, run, bt⟩ := raises _ (still.pos_keeps lines[i]! _ (still.quiet_keeps _ aw))
  exact ⟨t, body_ret_err fr ss lines susp i h e at_ w _ t (says_of attending _ _ (still.quiet _ aw)) run, bt⟩

-- ------------------------------------------------------------
-- `xs.pop()` and `xs.pop(i)`, from the call
-- ------------------------------------------------------------

/-- `def last(xs): return xs.pop()`. -/
def lastCode (pop : Nm) (p q q1 : Nat) (n0 : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.meth p q (.loc 0 n0 q1) pop #[])] lines susp
/-- `def take(xs, i): return xs.pop(i)`. -/
def takeCode (pop : Nm) (p q q1 q2 : Nat) (n0 n1 : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.meth p q (.loc 0 n0 q1) pop #[.loc 1 n1 q2])] lines susp

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (H : Cuts X A) (K : Holds A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G H K

/-- **`last(xs)`, from the call to its end**: the item that stood last, the very object, and `xs` has one less; from an empty list, a new `IndexError`, and the memory is as it was. -/
theorem last_call {f xs err c c' : U} {fd : FuncData} {pop : Nm} {p q q1 : Nat} {n0 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 1) (slots : 0 < fd.code.info.slotNames.size)
    (room : d < X.limit) (code : fd.code.body = lastCode pop p q q1 n0 lines susp) (M : X.ListMethod pop popSig listPop c c') (S : Signed popSig 0 1) (other : (pop.h != appendH) = true) (lx : s.isList xs)
    (item : 0 < (s.lists xs).size → X.quiet s.isList s.isDict (s.lists xs)[(s.lists xs).size - 1]!) (error : excT "IndexError" = .cls err) (bad : (s.lists xs).size = 0 → 2 ≤ s.left ∧ X.mild err) :
    if (s.lists xs).size = 0 then Raised (Any.Told A s F d) (callFunc f #[.list xs] #[]) fun e u => Thrown (fun s => Any.Told A s F d) (s.less 1) err #[mkText "pop from empty list"] e u
    else Does (Any.Told A s F d) (callFunc f #[.list xs] #[]) (s.lists xs)[(s.lists xs).size - 1]! (Any.Told A (s.cut xs ((s.lists xs).size - 1)) F d) := by
  have R := runtime_of G
  have calls (fr : Frame) (s : Stock) : Calls fr (Any.Told A s (opened F fr (Vars.of #[.list xs])) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr _))
  have var (fr : Frame) (fc : fr.code = fd.code) := does_loc (n := n0) (p := q1) (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of #[.list xs]) (i := 0) (by rw [fc]; exact slots) nofun
  have each (fr : Frame) : ∀ w, Any.Told A s (opened F fr (Vars.of #[.list xs])) (d + 1) w → ∃ t, Runs fr (#[] : Array LeanPython.VM.E).toList w [] t ∧ Any.Told A s (opened F fr (Vars.of #[.list xs])) (d + 1) t := fun w h => ⟨w, .nil _, h⟩
  have none_ : PopAt ((([] : List Value).toArray ++ Array.replicate (1 - ([] : List Value).length) Value.unbound)[0]!) (-1) := .last
  split
  next empty =>
    obtain ⟨more, mild⟩ := bad empty
    refine told_goes R (o := none) (t := s) fn usual (Any.one_fit (.list lx)) room (fun _ => ⟨more, mild⟩) fun fr _ fc _ _ => ⟨Vars.of #[.list xs], ?_⟩
    rw [fc, code]
    have := told_unpopped G H (F := opened F fr (Vars.of #[.list xs])) (d := d + 1) error (by omega) lx none_ (by rw [empty]; rfl)
    rw [ite_eq_left empty] at this
    exact raised_return (by simp) rfl (calls fr s).toStill (told_method_err G K M S other (by simp) (by simp) (calls fr s) (var fr fc) (each fr) this)
  next some_ =>
    have place : spot (-1) (s.lists xs).size = some ((s.lists xs).size - 1) := by
      unfold spot; simp; omega
    refine told_goes R (o := some _) (ve := f) (given := #[]) fn usual (Any.one_fit (.list lx)) room nofun fun fr _ fc _ _ => ⟨Vars.of #[.list xs], ?_⟩
    rw [fc, code]
    exact does_return (by simp) rfl (calls fr s).toStill (calls fr _).toStill (told_method G K M S other (by simp) (by simp) (calls fr s) (var fr fc) (each fr) (told_pop G H lx none_ place (item (by omega))))

/-- **`take(xs, i)`, for any `i` of 64 bits** (`PopAt`; a bool too): the item at `i`, the very object, and those behind it are one place nearer; out of the list a new `IndexError`, with the message that an empty list has or the other one. -/
theorem take_call {f xs err c c' : U} {fd : FuncData} {pop : Nm} {x : Value} {i : Int} {p q q1 q2 : Nat} {n0 n1 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 2)
    (slots : 1 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = takeCode pop p q q1 q2 n0 n1 lines susp) (M : X.ListMethod pop popSig listPop c c') (S : Signed popSig 0 1) (other : (pop.h != appendH) = true)
    (lx : s.isList xs) (index : PopAt x i) (real : x ≠ .unbound) (item : ∀ k, spot i (s.lists xs).size = some k → X.quiet s.isList s.isDict (s.lists xs)[k]!) (error : excT "IndexError" = .cls err)
    (bad : spot i (s.lists xs).size = none → 2 ≤ s.left ∧ X.mild err) :
    match spot i (s.lists xs).size with
    | some k => Does (Any.Told A s F d) (callFunc f #[.list xs, x] #[]) (s.lists xs)[k]! (Any.Told A (s.cut xs k) F d)
    | none => Raised (Any.Told A s F d) (callFunc f #[.list xs, x] #[]) fun e u =>
        Thrown (fun s => Any.Told A s F d) (s.less 1) err #[mkText (if (s.lists xs).size = 0 then "pop from empty list" else "pop index out of range")] e u := by
  have R := runtime_of G
  have lit : light x = true := by cases index <;> rfl
  have two : ∀ v ∈ #[Value.list xs, x], X.quiet s.isList s.isDict v := by
    intro v m; simp at m; rcases m with rfl | rfl
    · exact .list lx
    · exact .small lit
  have calls (fr : Frame) (s : Stock) : Calls fr (Any.Told A s (opened F fr (Vars.of #[.list xs, x])) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr _))
  have var (fr : Frame) (fc : fr.code = fd.code) {m p : Nat} {nm : String} (lt : m < 2) (real : Vars.of #[.list xs, x] m ≠ .unbound) := does_loc (n := nm) (p := p)
    (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of #[.list xs, x]) (i := m) (by rw [fc]; omega) real
  have each (fr : Frame) (fc : fr.code = fd.code) : ∀ w, Any.Told A s (opened F fr (Vars.of #[.list xs, x])) (d + 1) w → ∃ t, Runs fr (#[.loc 1 n1 q2] : Array LeanPython.VM.E).toList w [x] t ∧ Any.Told A s (opened F fr (Vars.of #[.list xs, x])) (d + 1) t :=
    fun w h => by obtain ⟨t, run, ht⟩ := var fr fc (m := 1) (p := q2) (nm := n1) (by omega) real w h; exact ⟨t, .cons run (.nil _), ht⟩
  have at0 : (([x].toArray ++ Array.replicate (1 - [x].length) Value.unbound)[0]!) = x := by simp
  cases place : spot i (s.lists xs).size with
  | none =>
    obtain ⟨more, mild⟩ := bad place
    refine told_goes R (o := none) (t := s) fn usual two room (fun _ => ⟨more, mild⟩) fun fr _ fc _ _ => ⟨Vars.of #[.list xs, x], ?_⟩
    rw [fc, code]
    exact raised_return (by simp) rfl (calls fr s).toStill (told_method_err G K M S other (by simp) (by simp) (calls fr s) (var fr fc (m := 0) (by omega) nofun) (each fr fc)
      (told_unpopped G H error (by omega) lx (by rw [at0]; exact index) place))
  | some k =>
    refine told_goes R (o := some _) (ve := f) (given := #[]) fn usual two room nofun fun fr _ fc _ _ => ⟨Vars.of #[.list xs, x], ?_⟩
    rw [fc, code]
    exact does_return (by simp) rfl (calls fr s).toStill (calls fr _).toStill (told_method G K M S other (by simp) (by simp) (calls fr s) (var fr fc (m := 0) (by omega) nofun) (each fr fc)
      (told_pop G H lx (by rw [at0]; exact index) place (item k place)))
end

namespace Model
/-- **The laws of `Holds` hold with those of `Ground` and of `Cuts`** (`Model.ground`, `Model.shortens`): the same machine, the same worlds, where the instruction does nothing. -/
theorem holds (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) : Any.Holds (running X names ve args) (fun _ w => w) (Tells X names) := ⟨fun _ _ _ h => h, fun _ _ _ h => ⟨rfl, h⟩⟩
/-- **The facts of `ListMethod` can be had** together with whatever else is told of the module: a class that is told says nothing of `list` but the name. -/
theorem list_method_facts (X : Facts) (n : Nm) (sig : String) (f : Value → Array Value → VM.M Value) (c c' : U) (is : listT = .cls c) :
    ∃ Y : Facts, Y.ListMethod n sig f c c' ∧ Y.funcs = X.funcs ∧ Y.names = X.names ∧ (∀ u, u ≠ c → Y.classes u = X.classes u) ∧ ∀ u, u ≠ c' → Y.records u = X.records u := by
  classical
  refine ⟨{ X with classes := fun u => if u = c then some { kind := 0, has := fun m => if m = n then some (.bi n.s 1 c') else none, new_ := c, init := c } else X.classes u
                   records := fun u => if u = c' then some { fn := methodFn n.s ("list." ++ n.s) sig f, owner := listT } else X.records u },
    ⟨is, ⟨_, n.s, by simp; rfl, by simp⟩, ⟨_, n.s, _, by simp; rfl, ?_, rfl⟩⟩, rfl, rfl, fun u h => by simp [h], fun u h => by simp [h]⟩
  rw [is]; simp [isCls]
end Model
end LeanPython.VM.Kernel
