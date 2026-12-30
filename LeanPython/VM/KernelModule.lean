/- `m.f(…)` and `m.x` for a module `m`: the attribute is found in the dict of the module, **before** the arguments are evaluated, and the function runs with the names of its own module. After `KernelIter.lean`;
nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelIter
import LeanPython.VM.KernelMethod
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

/-- What a module may have under a name and give at once: `getattr` asks its class of the others (`None`, a name that is not there). -/
def atOnce : Value → Bool | .unbound | .none | .dummy => false | _ => true
/-- The two names that the class of a module keeps for itself. -/
def ownName (n : Nm) : Bool := n.s == "__dict__" || n.s == "__class__"

/-- In the worlds of `P`, the module whose dict is `d` has `v` under the name `n`. **`holds`: something else holds the module** (`sys.modules`, the name that gave it), so that to let go of it ends nothing;
of a module that nothing else holds, the end runs the finalizers of what its dict holds. -/
structure Offers (d : U) (n : Nm) (v : Value) (P : World → Prop) : Prop where
  there : ∀ w, P w → (dictStr d n.h n.s w).val = v
  keeps : Keeps P (dictStr d n.h n.s)
  holds : Keeps P (letGo (.module d : Value))

/-- `hailed` reads the cell that `attending` reads: where nothing asks for attention, nobody has given the alert. -/
theorem hailed_quiet {w : World} (h : (attending w).val = false) : (hailed w).val = false ∧ after hailed w = after attending w := by
  unfold attending at h
  unfold hailed attending
  refine ⟨?_, rfl⟩
  have one (x : UInt8) (z : (x != 0) = false) : (x == 1) = false := by rw [show x = 0 by simpa using z]; rfl
  exact one _ h

theorem fetch_module_eq (d : U) (n : Nm) : fetch (.module d) n = (do
    let v ← dictStr d n.h n.s
    if atOnce v then if ownName n then getattr (.module d) n else return v else getattr (.module d) n) := by
  unfold fetch
  dsimp only
  refine congrArg (fun k => (liftM (dictStr d n.h n.s) : M Value) >>= k) (funext fun v => ?_)
  cases v <;> rfl

section
variable {A B C D : World → Prop} {fr : Frame} {p q : Nat} {o : LeanPython.VM.E} {n : Nm} {d g : U} {v : Value} {args : Array LeanPython.VM.E} {all : Array Value}

/-- `getattr` of a module, the way of almost all names. -/
theorem fetch_module (has : Offers d n v B) (some_ : atOnce v = true) (plain : ownName n = false) : Does B (fetch (.module d) n) v B := by
  intro w bw
  refine ⟨_, ?_, has.keeps _ bw⟩
  rw [fetch_module_eq]
  simp only [view_bind, says_of (dictStr d n.h n.s) _ _ (has.there _ bw), End.next, some_, plain, Bool.false_eq_true, ↓reduceIte, view_pure]

/-- **`m.x`**: what the dict of the module has. `own`: the first look, in C, is for instances alone. -/
theorem does_module_attr (obj : Does A (quick evalB fr o) (.module d) B) (has : Offers d n v B) (some_ : atOnce v = true) (plain : ownName n = false)
    (own : ∀ w, B w → (ownStr (.module d) n.h n.s w).val = .unbound) (own_keeps : Keeps B (ownStr (.module d) n.h n.s)) (pos : ∀ q, Keeps B (setPos q)) :
    Does A (quick evalB fr (.attr q o n)) v B := by
  intro w aw
  obtain ⟨t, one, bt⟩ := obj w aw
  obtain ⟨u, two, bu⟩ := fetch_module has some_ plain _ (pos q _ (own_keeps _ bt))
  refine ⟨u, ?_, bu⟩
  show view (evalB fr (.attr q o n)) w = _
  rw [← eval.eq_1, attr_eq fr q o n _ w t one (own t bt), two]

/-- **`m.f(…)` comes to the call of `f`**: the module, then its function, then the arguments from the left to the right, then the call, without the module among its arguments. -/
theorem module_reaches (before : Calls fr B) (then_ : Calls fr C) (obj : Does A (quick evalB fr o) (.module d) B) (has : Offers d n (.func g) B) (plain : ownName n = false)
    (rest : Does B (evalArgs fr args #[] 0) all C) (w : World) (aw : A w) : ∃ t, C t ∧ view (quick evalB fr (.meth p q o n args)) w = view (callFunc g all #[]) t := by
  obtain ⟨t, one, bt⟩ := obj w aw
  have b1 := before.pos_keeps q _ bt
  have b2 := before.quiet_keeps _ b1
  have b3 := before.untraced_keeps _ b2
  obtain ⟨u, got, b4⟩ := fetch_module has rfl plain _ b3
  have b5 := has.holds _ b4
  have q5 := hailed_quiet (before.quiet _ b5)
  have b6 : B (after hailed (after (letGo (.module d : Value)) u)) := by rw [q5.2]; exact before.quiet_keeps _ b5
  obtain ⟨x, two, cx⟩ := rest _ (before.empty_keeps (.func g) (args.size + 4) _ b6)
  have c1 := then_.pos_keeps p _ cx
  have c2 := then_.quiet_keeps _ c1
  refine ⟨_, then_.room_keeps _ c2, ?_⟩
  show view (evalB fr (.meth p q o n args)) w = _
  rw [evalB.eq_def]
  simp only [view_bind, one, End.next, view_lift (setPos q), says_of attending _ _ (before.quiet _ b1), Bool.false_eq_true, ↓reduceIte]
  rw [callOther.eq_def]
  simp only [view_bind, says_of tracing.get _ _ (before.untraced _ b2), End.next, Bool.false_eq_true, ↓reduceIte, view_pure, Bool.not_true, got, view_lift (letGo _), says_of hailed _ _ q5.1,
    says_of (argArr _ _) _ _ (before.empty _ _ _ b6)]
  rw [callArgs.eq_1]
  simp only [view_bind, two, End.next, view_lift (setPos p)]
  rw [callV.eq_def]
  simp only [view_bind, says_of attending _ _ (then_.quiet _ c1), End.next, Bool.false_eq_true, ↓reduceIte, says_of stackLow _ _ (then_.room _ c2)]
  rw [callFunc.eq_1]

/-- Whatever `f` does, `m.f(…)` does. -/
theorem ends_module {o' : Except Value Value} (before : Calls fr B) (then_ : Calls fr C) (obj : Does A (quick evalB fr o) (.module d) B) (has : Offers d n (.func g) B) (plain : ownName n = false)
    (rest : Does B (evalArgs fr args #[] 0) all C) (callee : Ends C (callFunc g all #[]) o' D) : Ends A (quick evalB fr (.meth p q o n args)) o' D := by
  have eq := module_reaches (p := p) (q := q) before then_ obj has plain rest
  cases o' with
  | ok v => intro w aw; obtain ⟨t, ct, e⟩ := eq w aw; rw [e]; exact callee t ct
  | error x => intro w aw; obtain ⟨t, ct, e⟩ := eq w aw; rw [e]; exact callee t ct
/-- The same, for an exception that the world decides. -/
theorem goes_module {o' : Option Value} {E : Value → World → Prop} (before : Calls fr B) (then_ : Calls fr C) (obj : Does A (quick evalB fr o) (.module d) B) (has : Offers d n (.func g) B)
    (plain : ownName n = false) (rest : Does B (evalArgs fr args #[] 0) all C) (callee : Goes C (callFunc g all #[]) o' D E) : Goes A (quick evalB fr (.meth p q o n args)) o' D E := by
  have eq := module_reaches (p := p) (q := q) before then_ obj has plain rest
  cases o' with
  | some v => intro w aw; obtain ⟨t, ct, e⟩ := eq w aw; rw [e]; exact callee t ct
  | none => intro w aw; obtain ⟨t, ct, e⟩ := eq w aw; rw [e]; exact callee t ct
/-- **An argument that raises, raises: `f` is not called.** -/
theorem raised_module_arg {E : Value → World → Prop} (before : Calls fr B) (obj : Does A (quick evalB fr o) (.module d) B) (has : Offers d n (.func g) B) (plain : ownName n = false)
    (bad : Raised B (evalArgs fr args #[] 0) E) : Raised A (quick evalB fr (.meth p q o n args)) E := by
  intro w aw
  obtain ⟨t, one, bt⟩ := obj w aw
  have b1 := before.pos_keeps q _ bt
  have b2 := before.quiet_keeps _ b1
  have b3 := before.untraced_keeps _ b2
  obtain ⟨u, got, b4⟩ := fetch_module has rfl plain _ b3
  have b5 := has.holds _ b4
  have q5 := hailed_quiet (before.quiet _ b5)
  have b6 : B (after hailed (after (letGo (.module d : Value)) u)) := by rw [q5.2]; exact before.quiet_keeps _ b5
  obtain ⟨x, two, ex⟩ := bad _ (before.empty_keeps (.func g) (args.size + 4) _ b6)
  refine ⟨x, ?_, ex⟩
  show view (evalB fr (.meth p q o n args)) w = _
  rw [evalB.eq_def]
  simp only [view_bind, one, End.next, view_lift (setPos q), says_of attending _ _ (before.quiet _ b1), Bool.false_eq_true, ↓reduceIte]
  rw [callOther.eq_def]
  simp only [view_bind, says_of tracing.get _ _ (before.untraced _ b2), End.next, Bool.false_eq_true, ↓reduceIte, view_pure, Bool.not_true, got, view_lift (letGo _), says_of hailed _ _ q5.1,
    says_of (argArr _ _) _ _ (before.empty _ _ _ b6)]
  rw [callArgs.eq_1]
  simp only [view_bind, two, End.next]
end

-- ------------------------------------------------------------
-- In a program whose memory is told
-- ------------------------------------------------------------

/-- **The modules of `mods` are held by something else for the whole run**: `sys.modules`, a name that the run does not write. To let go of one of them ends nothing. `letGo`: of the machine. -/
structure Any.Mods {W : Type} (letGo : Value → W → W) (A : Life → W → Prop) (mods : U → Prop) : Prop where
  let_go : ∀ (L : Life) d, mods d → Stays (A L) (letGo (.module d))
abbrev Mods (A : Life → World → Prop) (mods : U → Prop) : Prop := Any.Mods (fun v => after (letGo v)) A mods
/-- They hold with the other laws: in the memory of `Model`, where the end of a module gives no alert. Nothing there holds a module, so this shows no more than that no law is against another. -/
theorem Model.mods (X : Facts) (names : Nat → U) (mods : U → Prop) : Any.Mods (makes X names).letGo (Tells X names) mods :=
  ⟨fun L d _ w h => by
    have : (makes X names).letGo (.module d) w = w := Store.ends_none fun v e l => by subst e; cases l
    rw [this]; exact h⟩

/-- `def relay(x): return m.f(x)`. -/
def relayCode (m n : Nm) (p q q1 q2 : Nat) (n0 : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.meth p q (.glob m q1) n #[.loc 0 n0 q2])] lines susp

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) {mods : U → Prop} (M : Mods A mods) {s t : Stock} {F : Frame → Option Vars} {d : Nat}
include G M
/-- What the run knows of the names of a module (`Facts.names`) is what `m.n` gives. The frame is any: a module is found by its dict, whoever asks. -/
theorem told_has {r : U} {n : Nm} {v : Value} (fr : Frame) (is : mods r) (name : X.names r n = some v) : Offers r n v (Any.Told A s F d) where
  there := fun w ⟨_, a, _⟩ => G.glob _ { fr with globals := r } n v w name a
  keeps := Any.held_keeps fun L => G.glob_keeps L { fr with globals := r } n
  holds := Any.held_keeps fun L => M.let_go L r is

/-- **A call through a module does what the function does**, for any argument that is told: its value, its exception, what it leaves in the memory. `callee` is said of the function alone, wherever it is called from; the names that
it reads are those of its own module (`fd.globals`), not those of the caller. -/
theorem relay_call {f g r : U} {fd : FuncData} {m n : Nm} {x : Value} {o : Option Value} {ve : U} {given : Array Value} {p q q1 q2 : Nat} {n0 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd)
    (usual : Usual fd.code.info 1) (slots : 0 < fd.code.info.slotNames.size) (room : d < X.limit) (code : fd.code.body = relayCode m n p q q1 q2 n0 lines susp) (module_ : X.Finds fd.globals fd.builtins m (.module r))
    (is : mods r) (name : X.names r n = some (.func g)) (plain : ownName n = false) (fits : X.quiet s.isList s.isDict x) (real : x ≠ .unbound) (throws : o = none → 2 ≤ t.left ∧ X.mild ve)
    (callee : ∀ F : Frame → Option Vars, Goes (Any.Told A s F (d + 1)) (callFunc g #[x] #[]) o (Any.Told A t F (d + 1)) fun e u => Thrown (fun s => Any.Told A s F (d + 1)) t ve given e u) :
    Goes (Any.Told A s F d) (callFunc f #[x] #[]) o (Any.Told A t F d) fun e u => Thrown (fun s => Any.Told A s F d) (t.less 1) ve given e u := by
  have R := runtime_of G
  refine told_goes R fn usual (Any.one_fit fits) room throws fun fr _ fc fg fb => ⟨Vars.of #[x], ?_⟩
  have calls (s : Stock) : Calls fr (Any.Told A s (opened F fr (Vars.of #[x])) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr _))
  have var := does_loc (n := n0) (p := q2) (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of #[x]) (i := 0) (by rw [fc]; exact slots) real
  have rest : Does (Any.Told A s (opened F fr (Vars.of #[x])) (d + 1)) (evalArgs fr #[.loc 0 n0 q2] #[] 0) #[x] (Any.Told A s (opened F fr (Vars.of #[x])) (d + 1)) := fun w h => by
    obtain ⟨u, run, hu⟩ := var w h
    exact ⟨u, by have := args_ok (es := #[.loc 0 n0 q2]) (.cons run (.nil _)) 0 #[] rfl; exact this, hu⟩
  have go := goes_module (p := p) (q := q) (calls s) (calls s) (does_glob (p := q1) rfl (named_iff.2 (Any.held_named R fg fb module_))) (told_has G M fr is name) plain rest (callee _)
  rw [fc, code]
  cases o with
  | some v => exact does_return (by simp) rfl (calls s).toStill (calls t).toStill go
  | none => exact raised_return (by simp) rfl (calls s).toStill go
end
end LeanPython.VM.Kernel
