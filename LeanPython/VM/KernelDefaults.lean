/- A call that leaves out the last arguments: `bindArgs` completes the array with the values that `def` has kept, **the same objects at each call**, and the body runs as in a call that gives them. After `KernelMethod.lean`; nothing of the
program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelMethod
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

/-- What `pushDefaults` adds: the values from `j - first` on. -/
theorem push_defaults (d : Array Value) (first n : Nat) (many : n ≤ first + d.size) : ∀ (k j : Nat) (a : Array Value), n - j = k → first ≤ j → pushDefaults d first n j a = a ++ d.extract (j - first) (n - first)
  | 0, j, a, e, _ => by rw [pushDefaults, ite_eq_right (by omega)]; simp [Array.extract_empty_of_stop_le_start (by omega : n - first ≤ j - first)]
  | k + 1, j, a, e, le => by
    have lt : j < n := by omega
    have in_ : j - first < d.size := by omega
    rw [pushDefaults, ite_eq_left lt, push_defaults d first n many k (j + 1) _ (by omega) (by omega)]
    apply Array.toList_inj.1
    simp only [Array.toList_append, Array.toList_push, Array.toList_extract, List.append_assoc, Array.getElem?_eq_getElem in_, Option.getD_some]
    congr 1
    rw [show j + 1 - first = j - first + 1 by omega, List.extract_eq_take_drop, List.extract_eq_take_drop, List.drop_eq_getElem_cons (i := j - first) (by simpa using in_),
      show n - first - (j - first) = (n - first - (j - first + 1)) + 1 by omega, List.take_succ_cons]
    rfl

/-- The function whose data is `fd` has only parameters that may be given by position, `n` of them, and no variable of another function; the last ones may have a value of their own. -/
structure Optional (fd : FuncData) (n : Nat) : Prop where
  usual : Usual fd.code.info n
  nkw : fd.code.info.nkw = 0
  var : fd.code.info.hasVar = false
  kws : fd.code.info.hasKw = false
  cells : fd.code.info.cells.isEmpty = true
  caps : fd.code.info.caps.isEmpty = true
  own : fd.vector = 0
  few : fd.defaults.size ≤ n
theorem Optional.same {fd fd' : FuncData} {n : Nat} (o : Optional fd n) (code : fd'.code = fd.code) (defaults : fd'.defaults = fd.defaults) (vector : fd'.vector = fd.vector) : Optional fd' n := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := o
  exact ⟨by rwa [code], by rwa [code], by rwa [code], by rwa [code], by rwa [code], by rwa [code], by rwa [vector], by rwa [defaults]⟩
/-- The arguments, completed by the values that stand for those left out. -/
def completed (defaults args : Array Value) (n : Nat) : Array Value := args ++ defaults.extract (args.size - (n - defaults.size)) defaults.size

theorem completed_size {defaults args : Array Value} {n : Nat} (few : defaults.size ≤ n) (short : args.size < n) (enough : n - defaults.size ≤ args.size) : (completed defaults args n).size = n := by
  simp only [completed, Array.size_append, Array.size_extract]; omega
theorem bind_completed {fd : FuncData} {n : Nat} (o : Optional fd n) {args : Array Value} (short : args.size < n) (enough : n - fd.defaults.size ≤ args.size) (w : World) :
    view (bindArgs fd args #[]) w = .ok (completed fd.defaults args n) w := by
  have npos : fd.code.info.npos = n := o.usual.2.2.2.2.2
  have few := o.few
  rw [bind_defaults fd args w (by omega) (by omega) o.nkw o.var o.kws, npos, push_defaults _ _ _ (by omega) _ _ _ rfl enough, show n - (n - fd.defaults.size) = fd.defaults.size by omega]
  rfl

/-- **What the VM tests and reads for such a call**, besides the laws of `Ground`: `usualPrim` refuses it, since an argument is missing, `plainPrim` takes it, and the cell of the function holds its code and its default values.
`usual_`, `plain_`, `data_`: of the machine. -/
structure Any.LeavesOut {W : Type} (usual_ : U → Array Value → Step W Bool) (plain_ : U → Step W Bool) (data_ : U → Step W FuncData) (X : Facts) (A : Life → W → Prop) : Prop where
  short : ∀ (L : Life) r fd n args w, X.funcs r = some fd → Optional fd n → args.size < n → A L w → (usual_ r args w).1 = false
  plain : ∀ (L : Life) r fd n w, X.funcs r = some fd → Optional fd n → A L w → (plain_ r w).1 = true
  data : ∀ (L : Life) r fd w, X.funcs r = some fd → A L w → (data_ r w).1.code = fd.code ∧ (data_ r w).1.defaults = fd.defaults ∧ (data_ r w).1.vector = fd.vector
abbrev LeavesOut (X : Facts) (A : Life → World → Prop) : Prop := Any.LeavesOut (fun r a => act (usualCall r a #[] tracing.ref Mon.watching.ref)) (fun r => act (plainCall r tracing.ref Mon.watching.ref)) (fun r => act (r.ref FuncData).get) X A
/-- No laws: reads of cells. -/
theorem LeavesOut.plain_keeps {X : Facts} {A : Life → World → Prop} (_ : LeavesOut X A) (L : Life) (r : U) : Stays (A L) (act (plainCall r tracing.ref Mon.watching.ref)).next := fun w h => as_was (plainCall_state ..) h
theorem LeavesOut.data_keeps {X : Facts} {A : Life → World → Prop} (_ : LeavesOut X A) (L : Life) (r : U) : Stays (A L) (act (r.ref FuncData).get).next := get_keeps _ _

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (R : Runtime X T Easy A) (O : LeavesOut X A) {s t : Stock} {F : Frame → Option Vars} {d : Nat}
include R O

/-- **A call that leaves out its last arguments, from what its body does with the completed ones**: the premise is the one of `told_goes` for a call that gives them all, and so is the conclusion. What the program has changed in a default value
since `def` is in the memory `s`, and what the body changes in it stays in `t`. -/
theorem told_goes_short {f : U} {fd : FuncData} {n : Nat} {args : Array Value} {o : Option Value} {ve : U} {given : Array Value} (fn : X.funcs f = some fd) (opt : Optional fd n) (short : args.size < n)
    (enough : n - fd.defaults.size ≤ args.size) (fits : ∀ v ∈ completed fd.defaults args n, X.quiet s.isList s.isDict v) (room : d < X.limit) (throws : o = none → 2 ≤ t.left ∧ X.mild ve)
    (body : ∀ fr, F fr = none → fr.code = fd.code → fr.globals = fd.globals → fr.builtins = fd.builtins → ∃ σ : Vars, Goes (Any.Told A s (opened F fr (Vars.of (completed fd.defaults args n))) (d + 1)) (bodyFrom fr fr.code.body 0) o
      (Any.Told A t (opened F fr σ) (d + 1)) fun e u => Thrown (fun s => Any.Told A s (opened F fr σ) (d + 1)) t ve given e u) :
    Goes (Any.Told A s F d) (callFunc f args #[]) o (Any.Told A t F d) fun e u => Thrown (fun s => Any.Told A s F d) (t.less 1) ve given e u := by
  refine goes_each fun w ⟨c, a, x⟩ => ?_
  obtain ⟨w1, e1⟩ : ∃ w1, w1 = after (usualCall f args #[] tracing.ref Mon.watching.ref) w := ⟨_, rfl⟩
  obtain ⟨w2, e2⟩ : ∃ w2, w2 = after (plainCall f tracing.ref Mon.watching.ref) w1 := ⟨_, rfl⟩
  obtain ⟨w3, e3⟩ : ∃ w3, w3 = after (f.ref FuncData).get w2 := ⟨_, rfl⟩
  obtain ⟨fd', ed⟩ : ∃ fd', fd' = ((f.ref FuncData).get w2).val := ⟨_, rfl⟩
  have a1 : A (s.life c F d) w1 := by rw [e1]; exact R.usual_keeps _ f args w a
  have a2 : A (s.life c F d) w2 := by rw [e2]; exact O.plain_keeps _ f _ a1
  obtain ⟨code_, defaults_, vector_⟩ : fd'.code = fd.code ∧ fd'.defaults = fd.defaults ∧ fd'.vector = fd.vector := by rw [ed]; exact O.data _ f fd _ fn a2
  have a3 : A (s.life c F d) w3 := by rw [e3]; exact O.data_keeps _ f _ a2
  have size : (completed fd.defaults args n).size = n := completed_size opt.few short enough
  have usual : Usual fd.code.info (completed fd.defaults args n).size := by rw [size]; exact opt.usual
  obtain ⟨no, fc, fg, fb, a4⟩ := R.open_ (s.life c F d) f fd (completed fd.defaults args n) _ fn usual fits a3
  have same := opt.same code_ defaults_ vector_
  have bound : view (bindArgs fd' args #[]) w3 = .ok (completed fd.defaults args n) w3 := by
    have := bind_completed same short (by rw [defaults_]; exact enough) w3
    rwa [defaults_] at this
  obtain ⟨fr, ef⟩ : ∃ fr, fr = (openFrame f (completed fd.defaults args n) curFrame.ref curPos.ref w3).val := ⟨_, rfl⟩
  obtain ⟨w4, e4⟩ : ∃ w4, w4 = after (openFrame f (completed fd.defaults args n) curFrame.ref curPos.ref) w3 := ⟨_, rfl⟩
  have opened_ := call_plain f args (completed fd.defaults args n) #[] fd' fr w w1 w2 w3 w3 w4 (by rw [e1]; exact says_of _ _ _ (O.short _ f fd n args w fn opt short a))
    (by rw [e2]; exact says_of _ _ _ (O.plain _ f fd n _ fn opt a1)) (by rw [e3, ed]; exact says_of _ _ _ rfl) same.own same.cells same.caps bound (by rw [e4, ef]; exact says_of _ _ _ rfl)
  replace no : F fr = none := by rw [ef]; exact no
  replace a4 : A ((s.life c F d).frame fr (Vars.of (completed fd.defaults args n))) w4 := by rw [ef, e4]; exact a4
  obtain ⟨σ, run⟩ := body fr no (by rw [ef]; exact fc) (by rw [ef]; exact fg) (by rw [ef]; exact fb)
  have still (t : Stock) (σ : Vars) : Still fr (Any.Told A t (opened F fr σ) (d + 1)) := (calls_iff.2 (Any.held_calls R (Any.on_ F fr σ))).toStill
  have deep : Reads depth d w4 := R.deep _ _ a4
  have lim : (recLimit.get (after depth.get w4)).val = X.limit := R.limit _ _ (R.deep_keeps _ _ a4)
  have start : Any.Told A s (opened F fr (Vars.of (completed fd.defaults args n))) (d + 1) (entered fr d (after recLimit.get (after depth.get w4))) :=
    ⟨c, R.unhost _ _ (R.enter _ _ _ (Any.on_ F _ _) (R.deepen _ (d + 1) _ (R.limit_keeps _ _ (R.deep_keeps _ _ a4)))), x⟩
  cases o with
  | some v =>
    obtain ⟨u, all, deep', back⟩ := run_in fr d v _ _ (Any.Past A t F fr) (still s _) (still t σ) w w4 opened_ deep (by rw [lim]; exact room) start
      (fun s h => by obtain ⟨u, e, hu⟩ := run s h; exact ⟨u, e, hu, _, _, hu⟩)
      (fun u ⟨c, a, _⟩ => (R.calls _ _ (Any.on_ F _ σ)).plain _ (R.deepen _ d _ a)) (fun w => (R.written d w).1) (Any.past_stays fun L _ _ => R.quiet_keeps L)
      (fun u ⟨_, σ, c, a, o⟩ => ⟨d, σ, c, R.deepen _ d _ a, o⟩) (leaves_iff.2 (Any.held_calm R))
    rintro _ rfl
    exact ⟨u, all, Any.held_again R no deep' back⟩
  | none =>
    obtain ⟨y, run, ey⟩ := run _ ((still s _).untraced_keeps _ start)
    have q := quits_iff.2 (Any.held_quits R (F := F) (d0 := d) (fr := fr) (σ := σ) (args := given) (throws rfl).1 (throws rfl).2 (raised y))
    obtain ⟨_, unwinds, still', alone, held⟩ := q.unwinds
    have kc := unwinds.caught _ ey
    obtain ⟨u, all, deep', back⟩ := run_in_err fr d _ _ _ _ (still s _) still' w w4 opened_ deep (by rw [lim]; exact room) y start run rfl kc (held _ kc) alone (fun w => (R.written d w).2) q.calm q.traced
      q.back q.kept.look
    rintro _ rfl
    refine ⟨_, all, ?_⟩
    show Thrown (fun s => Any.Told A s F d) (t.less 1) ve given (takeErr (after (pendErr.set (raised y)) u)).val _
    rw [show (takeErr (after (pendErr.set (raised y)) u)).val = raised y from R.taken _ _]
    obtain ⟨a, x, is, na, nx, ⟨w0, old⟩, new⟩ := back
    exact ⟨a, x, is, na, nx, Any.held_before R no old, Any.held_again R no deep' new⟩
end

/-- They hold with the other laws in the memory of `Model`, whose machine refuses a call that has not all its arguments, as `usualPrim` does. -/
theorem Model.leavesOut (names : Nat → U) (X : Facts) (ve : U) (args : Array Value) :
    Any.LeavesOut (running X names ve args).usual (fun _ w => (true, w)) (fun r w => ((X.funcs r).getD (Classical.choice inferInstance), w)) X (Tells X names) where
  short := fun _ r fd n a w fn opt lt _ => by
    simp only [running, fn]
    have := opt.usual.2.2.2.2.2
    exact beq_eq_false_iff_ne.2 (by omega)
  plain := fun _ _ _ _ _ _ _ _ => rfl
  data := fun _ _ _ _ fn _ => by simp only [fn, Option.getD_some, and_self]

/-- `def pick(x, y=…): return y`. -/
def pickCode (q : Nat) (n1 : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.loc 1 n1 q)] lines susp
/-- **`pick(x)` gives the default value itself**, the object that `def` has kept: of a list, its cell, with what the program has written in it since. -/
theorem pick_call {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (O : LeavesOut X A) {s : Stock} {F : Frame → Option Vars} {d : Nat} {f : U} {fd : FuncData} {x y : Value} {q : Nat}
    {n1 : String} {lines : Array Nat} {susp : Bool} (fn : X.funcs f = some fd) (opt : Optional fd 2) (kept : fd.defaults = #[y]) (slots : 1 < fd.code.info.slotNames.size) (code : fd.code.body = pickCode q n1 lines susp)
    (room : d < X.limit) (fx : X.quiet s.isList s.isDict x) (fy : X.quiet s.isList s.isDict y) (real : y ≠ .unbound) : Does (Any.Told A s F d) (callFunc f #[x] #[]) y (Any.Told A s F d) := by
  have R := runtime_of G
  have all : completed fd.defaults #[x] 2 = #[x, y] := by rw [kept]; rfl
  refine told_goes_short R O (o := some y) (ve := f) (given := #[]) fn opt (by simp) (by rw [kept]; simp) (by rw [all]; exact Any.two_fit fx fy) room nofun fun fr _ fc _ _ => ⟨Vars.of #[x, y], ?_⟩
  rw [all]
  have calls : Calls fr (Any.Told A s (opened F fr (Vars.of #[x, y])) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr _))
  have var := does_loc (n := n1) (p := q) (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of #[x, y]) (i := 1) (by rw [fc]; exact slots) real
  rw [fc, code]
  exact does_return (by simp) rfl calls.toStill calls.toStill var
end LeanPython.VM.Kernel
