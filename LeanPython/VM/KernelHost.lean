/- A program in Lean that runs in the frame of a function written in Python: the frame is opened as a call opens it, its block only calls that program, and it ends as the frame of a call does. So the
variables of the function are let go of where the interpreter lets go of them, and a traceback has its frame. After `KernelGround.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelGround
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open M

/-- The program that waits in the cell `c`, taken out of it. -/
def takeBody (c : U) : BaseIO (Option (Frame → M Value)) := do
  let b ← (c.ref (Option (Frame → M Value))).get
  (c.ref (Option (Frame → M Value))).set none
  return b
/-- The function in Lean that such a frame calls: the program that waits in `c`, which is given the frame. The frame cannot be there when the function is made: its code holds the function. The code would hold as well what the
program holds, arguments among others, until the variables have ended: so the program leaves its cell when it begins. -/
def hosted (c : U) : NFn where
  fn _ _ := do
    let some fr ← curFrame.get | raise "SystemError" "no frame"
    let some body ← takeBody c | raise "SystemError" "begun twice"
    body fr
/-- **`body` in the frame of a call of `whole`** with these arguments. `name`, `p`, `q`: what the block says of the function in Lean, and the positions. -/
def hosting (whole : U) (args : Array Value) (name : String) (p q : Nat) (body : Frame → M Value) : M Value := do
  let c ← mkU (some body)
  let u ← mkU (hosted c)
  let fr ← openFrame whole args curFrame.ref curPos.ref
  let fr := { fr with code := hostCode name u p q fr.code }
  finished fr (← VM.runBody fr)

/-- **A program in Lean that waits for its frame, and the function that the frame calls.** `wait` makes the cell of the program, `taken` takes it out, `native` makes the cell of the function. What the program gives stands nowhere here:
`told_hosting` asks it of the program. -/
structure Any.Hosts {W : Type} (m : Machine W Frame U) (wait : (Frame → M Value) → Step W U) (taken : U → Step W (Option (Frame → M Value))) (native : U → Step W U) (current : Step W (Option Frame)) (X : Facts)
    (A : Life → W → Prop) : Prop where
  wait_ : ∀ (L : Life) b w, X.hosts b → A L w → A { L with begun := some ((wait b w).1, b) } (wait b w).2
  taken_is : ∀ (L : Life) c b w, L.begun = some (c, b) → A L w → (taken c w).1 = some b
  taken_ : ∀ (L : Life) c b w, L.begun = some (c, b) → A L w → A { L with begun := none } (taken c w).2
  native_ : ∀ (L : Life) c w, A L w → A { L with host := some ((native c w).1, hosted c) } (native c w).2
  native_is : ∀ (L : Life) u x w, L.host = some (u, x) → A L w → (m.rdFn u w).1 = x
  current_is : ∀ (L : Life) fr w, L.now = some fr → A L w → (current w).1 = some fr
/-- The laws, of the interpreter. -/
abbrev Hosts (X : Facts) (A : Life → World → Prop) : Prop := Any.Hosts python (fun b => act (mkU (some b))) (fun c => act (takeBody c)) (fun c => act (mkU (hosted c))) (act curFrame.get) X A
/-- No law: a read of a cell. -/
theorem Hosts.current_keeps {X : Facts} {A : Life → World → Prop} (_ : Hosts X A) (L : Life) : Stays (A L) (act curFrame.get).next := get_keeps _ _

/-- A frame that runs, from the world where it was opened to that of the caller, by a value: `call_in` without the call. -/
theorem frame_in {fr : Frame} {d : Nat} {v : Value} {P P' R : World → Prop} (still : Still fr P) (still' : Still fr P') {w t : World} (deep : Reads depth d w) (room : d < (recLimit.get (after depth.get w)).val)
    (start : P (entered fr d (after recLimit.get (after depth.get w)))) (run : view (bodyFrom fr fr.code.body 0) (after tracing.get (entered fr d (after recLimit.get (after depth.get w)))) = .ok v t) (pt : P' t) (rt : R t)
    (ended : ∀ t, P' t → (hasFrameObj fr (after (setPosPrim depth.ref d) t)).val = false) (written : Depths d) (look : Keeps R attending) (back : Keeps R (setPosPrim depth.ref d)) (calm : Leaves fr fun w => Reads depth d w ∧ R w) :
    ∃ u, view (do finished fr (← VM.runBody fr) : M Value) w = .ok v u ∧ Reads depth d u ∧ R u := by
  have plain := says_of (hasFrameObj fr) _ _ (ended _ (still'.quiet_keeps _ pt))
  have all := run_ok fr d _ v w _ _ _ _ (says_of depth.get _ _ deep) (says_of recLimit.get _ _ rfl) room
    (value_ok fr _ _ _ _ _ (says_of tracing.get _ _ (still.untraced _ start)) run (says_of attending _ _ (still'.quiet _ pt))) plain
  refine ⟨_, ?_, calm.drop _ (calm.leave _ (calm.pos _ (calm.look _ ⟨written.1 _, back _ (look _ rt)⟩)))⟩
  simp only [view_bind, all, End.next, finished, view_lift (endFrame fr), view_pure]
/-- By an exception: `call_in_err` without the call. The frame is in the traceback, which lets go of it when it ends. -/
theorem frame_in_err {fr : Frame} {d : Nat} {P P' R : World → Prop} (still : Still fr P) (still' : Still fr P') {w t : World} (deep : Reads depth d w) (room : d < (recLimit.get (after depth.get w)).val)
    (start : P (entered fr d (after recLimit.get (after depth.get w)))) (run : view (bodyFrom fr fr.code.body 0) (after tracing.get (entered fr d (after recLimit.get (after depth.get w)))) = .err t)
    (pc : P' (after (caughtAt fr (raised t)) (after takeErr t))) (rc : R (after (caughtAt fr (raised t)) (after takeErr t))) (alone : ∀ w, P' w → (traceErr.get (thrown fr d w)).val = none)
    (written : Depths d) (calm : Leaves fr fun w => Reads depth d w ∧ R w) (look : Keeps R tracing.get) (back : Keeps R (depth.set d)) (plain : Keeps R (hasFrameObj fr)) :
    ∃ u, view (do finished fr (← VM.runBody fr) : M Value) w = .err (after (pendErr.set (raised t)) u) ∧ Reads depth d (after takeErr (after (pendErr.set (raised t)) u)) ∧ R (after takeErr (after (pendErr.set (raised t)) u)) := by
  have ph := still'.plain_keeps _ pc
  have all := run_err fr d _ w _ _ _ (says_of depth.get _ _ deep) (says_of recLimit.get _ _ rfl) room (value_err fr _ _ _ (says_of tracing.get _ _ (still.untraced _ start)) run)
  have last := says_of traceErr.get _ _ (alone _ (still'.untraced_keeps _ ph))
  refine ⟨_, ?_, calm.wait (raised t) _ (calm.other _ (calm.go _ (calm.back _ (calm.pos _ ⟨written.2 _, back _ (look _ (plain _ rc))⟩))))⟩
  have over := error_eq fr d (raised t) _ _ _ _ (says_of (hasFrameObj fr) _ _ (still'.plain _ pc)) (says_of tracing.get _ _ (still'.untraced _ ph)) last
  rw [view_bind, all, over]; rfl

/-- A call without arguments of a function in Lean that is written in the block. -/
theorem call_native {fr : Frame} {n : String} {u : U} {p : Nat} {x : NFn} {P Q : World → Prop} (calls : Calls fr P) (is : ∀ w, P w → (rdFn u w).val = x) (keeps : Leads P (rdFn u) Q) {w : World} (pw : P w) :
    ∃ t, Q t ∧ view (quick evalB fr (.call p (.const (.bi n 0 u)) #[])) w = view (x.fn #[] #[]) t := by
  have p1 := calls.empty_keeps (.bi n 0 u) 4 _ pw
  have p2 := calls.pos_keeps p _ p1
  have p3 := calls.quiet_keeps _ p2
  have p4 := calls.room_keeps _ p3
  refine ⟨_, keeps _ p4, ?_⟩
  show view (evalB fr (.call p (.const (.bi n 0 u)) #[])) w = _
  rw [evalB.eq_def]
  simp only [view_bind, quick_const, End.next, List.size_toArray, List.length_nil, Nat.zero_add]
  rw [dite_eq_right (by decide), dite_eq_right (by decide)]
  simp only [view_bind, End.next, says_of (argArr (.bi n 0 u) 4) w #[] (calls.empty _ _ _ pw)]
  rw [callArgs.eq_1]
  simp only [view_bind, args_ok (.nil _) 0 #[] rfl, End.next, view_lift (setPos p)]
  rw [callV.eq_def]
  simp only [view_bind, says_of attending _ _ (calls.quiet _ p2), says_of stackLow _ _ (calls.room _ p3), says_of (rdFn u) _ _ (is _ p4), End.next, Bool.false_eq_true, ↓reduceIte, Array.append_empty]

/-- The worlds of `Any.Told` where the cell of a function in Lean is told too, that of the program which waits, and the frame that runs. -/
def Any.Lodged {W : Type} (A : Life → W → Prop) (s : Stock) (F : Frame → Option Vars) (d : Nat) (h : U × NFn) (b : U × (Frame → M Value)) (fr : Frame) (w : W) : Prop :=
  ∃ c : U → Dict, A { s.life c F d with host := some h, begun := some b, now := some fr } w ∧ ∀ u, s.isDict u → Any.Has (c u) (s.dicts u)

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (H : Hosts X A) {s t : Stock} {F : Frame → Option Vars} {d : Nat} {fr : Frame} {h : U × NFn} {b : U × (Frame → M Value)}
include G
theorem lodged_calls (on : F fr ≠ none) : Calls fr (Any.Lodged A s F d h b fr) := calls_iff.2 {
  quiet := fun w ⟨_, a, _⟩ => (G.calls _ fr on).quiet w a
  untraced := fun w ⟨_, a, _⟩ => (G.calls _ fr on).untraced w a
  plain := fun w ⟨_, a, _⟩ => (G.calls _ fr on).plain w a
  quiet_keeps := fun w ⟨c, a, o⟩ => ⟨c, G.quiet_keeps _ w a, o⟩
  plain_keeps := fun w ⟨c, a, o⟩ => ⟨c, (G.calls _ fr on).plain_keeps w a, o⟩
  pos_keeps := fun p w ⟨c, a, o⟩ => ⟨c, (G.calls _ fr on).pos_keeps p w a, o⟩
  empty := fun f n w ⟨_, a, _⟩ => (G.calls _ fr on).empty f n w a
  empty_keeps := fun f n w ⟨c, a, o⟩ => ⟨c, (G.calls _ fr on).empty_keeps f n w a, o⟩
  room := fun w ⟨_, a, _⟩ => (G.calls _ fr on).room w a
  room_keeps := fun w ⟨c, a, o⟩ => ⟨c, (G.calls _ fr on).room_keeps w a, o⟩ }
include H
/-- **A program in Lean in the frame of a function.** If `body`, begun where the caller has one frame more whose variables are the arguments, ends by `v` with the memory `t`, or raises a new exception there, so does `hosting`, and the caller has
its frames and its depth again. What `body` does with the variables of that frame is said by `σ`: they end with it. An exception costs one object more, its traceback, as that of a call does.
`mine`: no value whose end runs code is held by the closure `body` alone. -/
theorem told_hosting {whole : U} {fd : FuncData} {args : Array Value} {name : String} {p q : Nat} {body : Frame → M Value} {o : Option Value} {σ : Vars} {ve : U} {given : Array Value} (fn : X.funcs whole = some fd)
    (usual : Usual fd.code.info args.size) (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (mine : X.hosts body) (room : d < X.limit) (throws : o = none → 2 ≤ t.left ∧ X.mild ve)
    (runs : ∀ fr, F fr = none → fr.code.info = fd.code.info → fr.globals = fd.globals → fr.builtins = fd.builtins → Goes (Any.Told A s (opened F fr (Vars.of args)) (d + 1)) (body fr) o (Any.Told A t (opened F fr σ) (d + 1))
      fun e u => Thrown (fun s => Any.Told A s (opened F fr σ) (d + 1)) t ve given e u) :
    Goes (Any.Told A s F d) (hosting whole args name p q body) o (Any.Told A t F d) fun e u => Thrown (fun s => Any.Told A s F d) (t.less 1) ve given e u := by
  have R := runtime_of G
  refine goes_each fun w hw => ?_
  obtain ⟨c, a, o'⟩ := hw
  have a0 := H.wait_ _ _ w mine a
  have a1 := H.native_ _ (mkU (some body) w).val _ a0
  let w0 := after (mkU (some body)) w
  let h := hosted (mkU (some body) w).val
  obtain ⟨no, code, gl, bu, a2⟩ := G.hosted _ whole fd _ args _ fn usual (.host name p q rfl) fits a1
  have start : view (hosting whole args name p q body) w = view (do
      finished { (openFrame whole args curFrame.ref curPos.ref (after (mkU h) w0)).val with code := hostCode name (mkU h w0).val p q fd.code }
        (← VM.runBody { (openFrame whole args curFrame.ref curPos.ref (after (mkU h) w0)).val with code := hostCode name (mkU h w0).val p q fd.code }) : M Value)
        (after (openFrame whole args curFrame.ref curPos.ref) (after (mkU h) w0)) := by
    have code : (openFrame whole args curFrame.ref curPos.ref (after (mkU h) w0)).val.code = fd.code := code
    unfold hosting
    rw [view_bind, view_lift]; simp only [End.next]; rw [view_bind, view_lift]; simp only [End.next]; rw [view_bind, view_lift]; simp only [End.next]; rw [code]
  generalize hfr : ({ (openFrame whole args curFrame.ref curPos.ref (after (mkU h) w0)).val with code := hostCode name (mkU h w0).val p q fd.code } : Frame) = fr at start
  generalize hw1 : after (openFrame whole args curFrame.ref curPos.ref) (after (mkU h) w0) = w1 at start
  have free : F fr = none := by rw [← hfr]; exact no
  have fc : fr.code = hostCode name (mkU h w0).val p q fd.code := by rw [← hfr]
  have gl : fr.globals = fd.globals := by rw [← hfr]; exact gl
  have bu : fr.builtins = fd.builtins := by rw [← hfr]; exact bu
  have a2 : A { s.life c (opened F fr (Vars.of args)) d with host := some ((mkU h w0).val, h), begun := some ((mkU (some body) w).val, body) } w1 := by rw [← hfr, ← hw1]; exact a2
  generalize (mkU h w0).val = u at fc a2
  have on (τ) : opened F fr τ fr ≠ none := Any.on_ F fr τ
  have calls := lodged_calls G (s := s) (d := d + 1) (h := (u, h)) (b := ((mkU (some body) w).val, body)) (on (Vars.of args))
  have written : Depths d := ⟨fun w => (G.written d w).1, fun w => (G.written d w).2⟩
  have deep : Reads depth d w1 := G.deep _ _ a2
  have a3 := G.deep_keeps _ _ a2
  have lim : (recLimit.get (after depth.get w1)).val = X.limit := G.limit _ _ a3
  have k : Any.Lodged A s (opened F fr (Vars.of args)) (d + 1) (u, h) ((mkU (some body) w).val, body) fr (entered fr d (after recLimit.get (after depth.get w1))) :=
    ⟨c, G.enter _ _ _ (on _) (G.deepen _ (d + 1) _ (G.limit_keeps _ _ a3)), o'⟩
  have k1 := calls.untraced_keeps _ k
  have k2 := calls.pos_keeps (#[q] : Array Nat)[0]! _ (calls.quiet_keeps _ k1)
  obtain ⟨z, tz, call⟩ := call_native (n := name) (p := p) (x := h) (Q := Any.Lodged A s (opened F fr (Vars.of args)) (d + 1) (u, h) ((mkU (some body) w).val, body) fr) calls (fun w ⟨_, a, _⟩ => H.native_is _ u _ w rfl a)
    (fun w ⟨c, a, o⟩ => ⟨c, G.record_keeps _ u w a, o⟩) k2
  have to : view (h.fn #[] #[]) z = view (body fr) (after (takeBody (mkU (some body) w).val) (after curFrame.get z)) := by
    obtain ⟨_, a, _⟩ := tz
    simp only [h, hosted, view_bind, says_of curFrame.get z (some fr) (H.current_is _ fr z rfl a), says_of (takeBody (mkU (some body) w).val) (after curFrame.get z) (some body) (H.taken_is _ _ _ _ rfl (H.current_keeps _ _ a)),
      End.next]
  replace tz : Any.Told A s (opened F fr (Vars.of args)) (d + 1) (after (takeBody (mkU (some body) w).val) (after curFrame.get z)) := by
    obtain ⟨c, a, o⟩ := tz
    exact ⟨c, G.unhost _ _ (H.taken_ _ _ _ _ rfl (H.current_keeps _ _ a)), o⟩
  replace call := call.trans to
  have block : fr.code.body = .mk #[.ret (.call p (.const (.bi name 0 u)) #[])] #[q] false := by rw [fc]; rfl
  have pos : 0 < (#[.ret (.call p (.const (.bi name 0 u)) #[])] : Array S).size := Nat.one_pos
  have ran := runs fr free (by rw [fc]; rfl) gl bu
  have held (t' : Stock) := calls_iff.2 (Any.held_calls R (s := t') (d0 := d + 1) (on σ))
  have calm (t' : Stock) := leaves_iff.2 (Any.held_calm R (s := t') (F := F) (d0 := d) (fr := fr))
  cases o with
  | some v =>
    obtain ⟨y, run, ty⟩ := ran _ tz
    have st := (held t).toStill
    obtain ⟨u', all, deep', back⟩ := frame_in (v := v) (P' := Any.Told A t (opened F fr σ) (d + 1)) (R := Any.Past A t F fr) calls.toStill st deep (by rw [lim]; exact room) k
      (by rw [block]; exact body_ret fr _ _ _ 0 pos _ rfl _ _ _ _ v (says_of attending _ _ (calls.quiet _ k1)) (call.trans run) (says_of attending _ _ (st.quiet _ ty))) (st.quiet_keeps _ ty)
      ⟨_, _, st.quiet_keeps _ ty⟩ (fun u ⟨c, a, _⟩ => (G.calls _ _ (on σ)).plain _ (G.deepen _ d _ a)) written (Any.past_stays fun L _ _ => G.quiet_keeps L)
      (fun u ⟨_, τ, c, a, o⟩ => ⟨d, τ, c, G.deepen _ d _ a, o⟩) (calm t)
    rintro _ rfl
    exact ⟨u', start.trans all, Any.held_again R free deep' back⟩
  | none =>
    obtain ⟨more, mild⟩ := throws rfl
    obtain ⟨y, run, ty⟩ := ran _ tz
    have quits := quits_iff.2 (Any.held_quits R (F := F) (d0 := d) (fr := fr) (σ := σ) (args := given) more mild (raised y))
    obtain ⟨K, unwinds, still, alone, held⟩ := quits.unwinds
    have kc := unwinds.caught _ ty
    obtain ⟨u', all, deep', back⟩ := frame_in_err calls.toStill still deep (by rw [lim]; exact room) k
      (by rw [block]; exact body_ret_err fr _ _ _ 0 pos _ rfl _ _ _ (says_of attending _ _ (calls.quiet _ k1)) (call.trans run)) kc (held _ kc) alone written quits.calm quits.traced quits.back quits.kept.look
    rintro _ rfl
    refine ⟨_, start.trans all, ?_⟩
    obtain ⟨a', x, is, na, nx, ⟨w0, old⟩, new⟩ := back
    exact ⟨a', x, (G.taken _ _).trans is, na, nx, Any.held_before R free old, Any.held_again R free deep' new⟩
end

namespace Model
/-- The cell of a function in Lean: one, `spare`, which holds the last one made. The program that waits has the same name: another part of the store. -/
noncomputable def lodge (spare c : U) : Step Store U := fun w => (spare, { w with native := some (spare, hosted c) })
noncomputable def waits (spare : U) (b : Frame → M Value) : Step Store U := fun w => (spare, { w with begun := some (spare, b) })
open Classical in
/-- The program is taken out of its cell. **What one that is none of `X.hosts` holds alone ends with it, and there a finalizer gives the alert**: here when it begins; in the interpreter once it has run. -/
noncomputable def begins (X : Facts) (c : U) : Step Store (Option (Frame → M Value)) :=
  fun w => (w.begun.bind fun h => if h.1 = c then some h.2 else none, { w with begun := none, alert := w.alert || !decide (∀ h, w.begun = some h → X.hosts h.2) })
/-- **The laws of `Hosts` hold with those of `Ground`** (`Model.ground`): the same machine, the same worlds, if one cell is that of no record of the module. -/
theorem hosts (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (spare : U) (free : X.records spare = none) :
    Any.Hosts (running X names ve args) (waits spare) (begins X) (lodge spare) (fun w => (w.current, w)) X (Tells X names) where
  wait_ L b w fine h := by
    obtain ⟨n, p, il, id, ix, k, q, g, f, safe, host, now, _⟩ := h
    exact ⟨n, p, il, id, ix, k, q, g, f, safe, host, now, fun _ e => ⟨e, by cases e; exact fine⟩⟩
  taken_is L c b w is h := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, begun⟩ := h
    simp only [begins, (begun _ is).1, Option.bind_some, ↓reduceIte]
  taken_ L c b w is h := by
    obtain ⟨n, p, il, id, ix, k, q, g, f, safe, host, now, begun⟩ := h
    obtain ⟨at_, fine⟩ := begun _ is
    classical
    refine ⟨n, ⟨p.1, ?_, p.2.2⟩, il, id, ix, k, q, g, f, safe, host, now, nofun⟩
    show (w.alert || !decide (∀ h, w.begun = some h → X.hosts h.2)) = false
    rw [p.2.1, decide_eq_true (fun h e => by rw [at_] at e; cases e; exact fine)]; rfl
  native_ L c w h := by
    obtain ⟨n, p, il, id, ix, k, q, g, f, safe, host⟩ := h
    exact ⟨n, p, il, id, ix, k, q, g, f, safe, fun _ e => ⟨e, by cases e; exact free⟩, host.2⟩
  native_is L u x w is h := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, host, _⟩ := h
    obtain ⟨a, b⟩ := host _ is
    simp only [running, a, b, Option.getD_none, ↓reduceIte]
  current_is L fr w is h := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, now, _⟩ := h
    exact now _ is
/-- **`wait_` asks `X.hosts` of the program, and needs it**: one that is none of them gives the alert when it is let go of. -/
theorem loud_program (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (spare : U) {b : Frame → M Value} (loud : ¬X.hosts b) (w : Store) :
    ((running X names ve args).attending (begins X spare (waits spare b w).2).2).1 = true := by
  classical
  show (w.alert || !decide (∀ h, some (spare, b) = some h → X.hosts h.2) || decide (1024 ≤ w.ticks)) = true
  rw [decide_eq_false (p := ∀ h, some (spare, b) = some h → X.hosts h.2) fun all => loud (all _ rfl)]; simp
/-- **So the laws with `wait_` of any program are refused**, wherever something is told and one program is none of `X.hosts`. -/
theorem old_wait_program_refused (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) (spare : U) {b : Frame → M Value} (loud : ¬X.hosts b) (A : Life → Store → Prop)
    (quiet : ∀ L w, A L w → ((running X names ve args).attending w).1 = false) (wait : ∀ (L : Life) b w, A L w → A { L with begun := some ((waits spare b w).1, b) } (waits spare b w).2)
    (taken : ∀ (L : Life) c b w, L.begun = some (c, b) → A L w → A { L with begun := none } (begins X c w).2) (L : Life) (w : Store) : ¬A L w := fun h => by
  have := quiet _ _ (taken _ spare b _ rfl (wait L b w h))
  rw [loud_program names X ve args spare loud w] at this; cases this
end Model
end LeanPython.VM.Kernel
