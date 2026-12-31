/- `s.strip()`, `lstrip`, `rstrip` of a text, without an argument or with a text of characters: a text, and no code of the program runs. From the call in a program to the function that `Strings.lean` registers (`stripFn`). After `KernelMethod.lean` and `KernelText.lean`;
nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelMethod
import LeanPython.VM.KernelText
import LeanPython.VM.Strings
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open M Strings

theorem mkText_isText (s : String) : (mkText s).isText = true := by unfold mkText; split <;> rfl

/-- What `strip` may be given here for a text `v`: nothing, `None`, or a text, where neither has a mark (`docs/texts.md`; with a mark it is `swapped` that runs, which is `partial`). -/
inductive StripBy (v : Value) : Value → Prop
  | nothing : StripBy v .unbound
  | none : StripBy v .none
  | chars (t c : Text) : v = .text t → StripBy v (.text c)  -- one form: `swapped` runs for the other

section
variable {n : String} {l r : Bool} {v x : Value} {s : String}
/-- Such a call needs no other spelling. -/
theorem stripFn_eq (hv : v.text? = some s) (by_ : StripBy v x) : stripFn n l r v #[x] = stripText n l r s #[x] := by
  have far : anyWide.go #[x] 1 = false := by rw [anyWide.go]; simp
  have near : anyWide #[x] = false := by rw [anyWide, anyWide.go]; cases by_ <;> simp [far, anyWide.one]
  have mine : self v = s := by rcases text_forms hv with rfl | ⟨_, rfl⟩ <;> rfl
  unfold stripFn; rw [near, mine]
  cases by_ with
  | chars t c e => subst e; rfl
  | _ => simp
/-- **The function that is registered gives a text, and leaves the world as it is**: the same text from every world. *Which* text is not said: for ASCII the ends are found in C, of which the kernel knows nothing. -/
theorem strip_text (hv : v.text? = some s) (by_ : StripBy v x) : ∃ c : Value, c.isText = true ∧ ∀ w, view (stripFn n l r v #[x]) w = .ok c w := by
  have made (y : M Value) (h : ∃ t : String, y = pure (mkText t)) : ∃ c : Value, c.isText = true ∧ ∀ w, view y w = .ok c w := by
    obtain ⟨t, rfl⟩ := h; exact ⟨_, mkText_isText t, fun w => view_pure _ w⟩
  have either (c : Prop) [Decidable c] (a b : String) : ∃ t : String, (if c then pure (mkText a) else pure (mkText b) : M Value) = pure (mkText t) := by by_cases c <;> simp_all <;> exact ⟨_, rfl⟩
  rw [stripFn_eq hv by_]
  apply made
  cases by_ <;> (simp only [stripText, List.getElem!_toArray, List.getElem!_cons_zero, Value.prim, pure_bind]; exact either ..)
end

/-- `str` has at `n` the method whose function is `f`: values that are read once, where the run starts. `c`: the class, `r`: the cell of the record. -/
structure Facts.TextMethod (X : Facts) (n : Nm) (sig : String) (f : Value → Array Value → M Value) (c r : U) : Prop where
  /-- No more than the name of a cell: there is one (`str_class`). -/
  cls : strT = .cls c
  found : ∃ ci tag, X.classes c = some ci ∧ ci.has n = some (.bi tag 1 r)
  record : ∃ nf shown q, X.records r = some nf ∧ isCls strT nf.owner = true ∧ nf.fn = methodFn shown q sig f
theorem str_class : ∃ c, strT = .cls c := strC.2
/-- The signature that `Strings.lean` gives for the three. -/
def stripSig : String := "chars=, /"
theorem signed_strip : Signed stripSig 0 1 := .of (by decide)

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (K : Holds A) {s : Stock} {F : Frame → Option Vars} {d : Nat}
include G K
/-- **`o.n(…)` for a text `o`, where `n` is a method in C of `str`, gives what its function gives**, the arguments that are not given being `unbound`. -/
theorem told_text_method {fr : Frame} {p q least m : Nat} {o : LeanPython.VM.E} {n : Nm} {args : Array LeanPython.VM.E} {as : List Value} {sig : String} {f : Value → Array Value → M Value} {c c' : U} {B : World → Prop} {t : Stock}
    {v x : Value} {txt : String} (hv : v.text? = some txt) (M : X.TextMethod n sig f c c') (S : Signed sig least m) (few : least ≤ as.length) (many : as.length ≤ m) (calls : Calls fr (Any.Told A s F d))
    (obj : Does B (quick evalB fr o) v (Any.Told A s F d)) (each : ∀ w, Any.Told A s F d w → ∃ t, Runs fr args.toList w as t ∧ Any.Told A s F d t)
    (does : Does (Any.Told A s F d) (f v (as.toArray ++ Array.replicate (m - as.length) .unbound)) x (Any.Told A t F d)) : Does B (quick evalB fr (.meth p q o n args)) x (Any.Told A t F d) := by
  intro w bw
  obtain ⟨w1, one, h1⟩ := obj w bw
  have h2 := calls.pos_keeps q _ h1
  have q2 := says_of attending _ _ (calls.quiet _ h2)
  have cls : typeOf v = .cls c := by rw [← M.cls]; rcases text_forms hv with rfl | ⟨_, rfl⟩ <;> rfl
  obtain ⟨z, hz, run⟩ := nat_method G (p := p) (v := v) cls M.found (by obtain ⟨nf, sh, q, a, b, e⟩ := M.record; exact ⟨nf, sh, q, a, by rw [← M.cls]; exact b, e⟩) S few many calls each _ (calls.quiet_keeps _ h2)
  obtain ⟨u, ends, hu⟩ := does z hz
  refine ⟨_, ?_, Any.held_keeps (fun L => K.keep_ L v) u hu⟩
  have same : view (quick evalB fr (.meth p q o n args)) w = view (callNat fr v n args p) (after attending (after (setPos q) w1)) := by
    show view (evalB fr _) w = _
    rw [evalB.eq_def]
    rcases text_forms hv with rfl | ⟨_, rfl⟩ <;> simp only [view_bind, one, End.next, view_lift (setPos q), q2, Bool.false_eq_true, ↓reduceIte]
  rw [same, run]; exact holding_ok ends
/-- **`o.strip()`, or `lstrip`, `rstrip`, for a text `o` gives a text**, the same one whatever the world; what is told of the world stays, and no code of the program runs. -/
theorem does_strip {fr : Frame} {p q : Nat} {o : LeanPython.VM.E} {n : Nm} {name : String} {l r : Bool} {c c' : U} {B : World → Prop} {v : Value} {txt : String} (hv : v.text? = some txt)
    (M : X.TextMethod n stripSig (stripFn name l r) c c') (S : Signed stripSig 0 1) (calls : Calls fr (Any.Told A s F d)) (obj : Does B (quick evalB fr o) v (Any.Told A s F d)) :
    ∃ x : Value, x.isText = true ∧ Does B (quick evalB fr (.meth p q o n #[])) x (Any.Told A s F d) := by
  obtain ⟨x, is, run⟩ := strip_text (n := name) (l := l) (r := r) hv .nothing
  exact ⟨x, is, told_text_method G K (as := []) hv M S (by simp) (by simp) calls obj (fun w h => ⟨w, .nil _, h⟩) fun w h => ⟨w, by simpa using run w, h⟩⟩
/-- `o.strip(e)`, where `e` gives a text or `None`. -/
theorem does_strip_of {fr : Frame} {p q : Nat} {o e : LeanPython.VM.E} {n : Nm} {name : String} {l r : Bool} {c c' : U} {B : World → Prop} {v y : Value} {txt : String} (hv : v.text? = some txt) (by_ : StripBy v y)
    (M : X.TextMethod n stripSig (stripFn name l r) c c') (S : Signed stripSig 0 1) (calls : Calls fr (Any.Told A s F d)) (obj : Does B (quick evalB fr o) v (Any.Told A s F d))
    (each : ∀ w, Any.Told A s F d w → ∃ t, Runs fr [e] w [y] t ∧ Any.Told A s F d t) :
    ∃ x : Value, x.isText = true ∧ Does B (quick evalB fr (.meth p q o n #[e])) x (Any.Told A s F d) := by
  obtain ⟨x, is, run⟩ := strip_text (n := name) (l := l) (r := r) hv by_
  exact ⟨x, is, told_text_method G K (as := [y]) hv M S (by simp) (by simp) calls obj each fun w h => ⟨w, by simpa using run w, h⟩⟩
end
/-- `TextMethod` holds of a machine that has the method, whatever it has besides: so it is no contradiction. -/
theorem Model.text_method_facts (X : Facts) (n : Nm) (sig : String) (f : Value → Array Value → M Value) (c c' : U) (is : strT = .cls c) :
    ∃ Y : Facts, Y.TextMethod n sig f c c' ∧ Y.funcs = X.funcs ∧ Y.names = X.names ∧ (∀ u, u ≠ c → Y.classes u = X.classes u) ∧ ∀ u, u ≠ c' → Y.records u = X.records u := by
  classical
  refine ⟨{ X with classes := fun u => if u = c then some { kind := 0, has := fun m => if m = n then some (.bi n.s 1 c') else none, new_ := c, init := c } else X.classes u
                   records := fun u => if u = c' then some { fn := methodFn n.s ("str." ++ n.s) sig f, owner := strT } else X.records u },
    ⟨is, ⟨_, n.s, by simp; rfl, by simp⟩, ⟨_, n.s, _, by simp; rfl, ?_, rfl⟩⟩, rfl, rfl, fun u h => by simp [h], fun u h => by simp [h]⟩
  rw [is]; simp [isCls]
end LeanPython.VM.Kernel
