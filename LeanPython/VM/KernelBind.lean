/- `x.m(…)` for an instance, where `m` is a function that its class has: the call of that function, whose first argument is the instance. Both ways to it: `methStr`, a function in C that finds the function at once, or gives up; then
`callOther`, which binds it. After `KernelModule.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelSlice
import LeanPython.VM.KernelModule
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open Resume M

/-- **What `methStr` gives, and the end of a value that `callOther` lets go of.** `meth c d p n`: `methStr` of the instance `.obj (.cls c) d p`. `gone`: `letGo`. -/
structure Any.Binds {W : Type} (meth : U → U → Value → Nm → Step W Value) (gone : Value → W → W) (X : Facts) (A : Life → W → Prop) : Prop where
  /-- A function that the class has, by a name that the instance has not: that function, **or nothing**. `methStr` gives up where it meets a key that is no text and has the hash of the name, in the dict of the instance or of a class of its MRO, and where `__dict__` is that of
  another instance. -/
  found : ∀ (L : Life) c d p ci (n : Nm) g w, X.classes c = some ci → ci.has n = some (.func g) → n.h = hashOf (key n) → L.isDict d → A L w → Keyed (pairs (L.cells d)) → look (pairs (L.cells d)) (key n) = none →
    (meth c d p n w).1 = .func g ∨ (meth c d p n w).1 = .unbound
  found_keeps : ∀ (L : Life) c d p n, Stays (A L) (meth c d p n).next
  /-- Of a value that is told, as `ends` says of `letEnd`. -/
  gone : ∀ (L : Life) v, X.quiet L.isList L.isDict v → Stays (A L) (gone v)
/-- The laws, of the interpreter. -/
abbrev Binds (X : Facts) (A : Life → World → Prop) : Prop := Any.Binds (fun c d p (n : Nm) => act (methStr (.obj (.cls c) d p) n.h n.s)) (fun v => after (letGo v)) X A

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} (G : Ground X T Easy A) (Bi : Binds X A) {s : Stock} {F : Frame → Option Vars} {d : Nat} {c r g : U} {ci : ClassFacts} {n : Nm}
include Bi
/-- **`methStr` of an instance that is told**: the function of the class, or nothing. -/
theorem told_meth (cls : X.classes c = some ci) (has : ci.has n = some (.func g)) (h : n.h = hashOf (key n)) (is : s.isDict r) (none_ : look (s.dicts r) (key n) = none) {p : Value} (w : World) (hw : Any.Told A s F d w) :
    ((methStr (.obj (.cls c) r p) n.h n.s w).val = .func g ∨ (methStr (.obj (.cls c) r p) n.h n.s w).val = .unbound) ∧ Any.Told A s F d (after (methStr (.obj (.cls c) r p) n.h n.s) w) := by
  obtain ⟨c', a, o⟩ := hw
  exact ⟨Bi.found _ c r p ci n g w cls has h is a (o r is).2.1 (by rw [show pairs _ = _ from (o r is).2.2]; exact none_), c', Bi.found_keeps _ c r p n w a, o⟩
include G
omit Bi in
/-- `fetch`: the function, bound to the instance. -/
theorem told_bound (cls : X.classes c = some ci) (simple : ci.Simple) (has : ci.has n = some (.func g)) (h : n.h = hashOf (key n)) (is : s.isDict r) (none_ : look (s.dicts r) (key n) = none) :
    Does (Any.Told A s F d) (fetch (.obj (.cls c) r .unbound) n) (.meth (.obj (.cls c) r .unbound) (.func g)) (Any.Told A s F d) := fun w k1 => by
  have k2 : Any.Told A s F d (after (clsKind c) w) := Any.held_keeps (fun L => G.kind_keeps L c r .unbound) _ k1
  have k3 : Any.Told A s F d (after (mroStr c n.h n.s) _) := Any.held_keeps (fun L => G.sought_keeps L c r .unbound n) _ k2
  obtain ⟨here, k4⟩ := told_here G is _ k3
  have kind (w) (h : Any.Told A s F d w) : (clsKind c w).val = ci.kind := let ⟨_, a, _⟩ := h; G.kind _ c r .unbound ci w cls a
  have fn (w) (h : Any.Told A s F d w) : (mroStr c n.h n.s w).val = .func g := let ⟨_, a, _⟩ := h; G.sought _ c r .unbound ci n _ w cls has a
  obtain ⟨one, k5⟩ := told_unfound G is h none_ _ k4
  unfold fetch
  rcases one with one | one
  · refine ⟨_, ?_, k5⟩
    simp only [view_bind, view_lift (clsKind c), End.next, kind _ k1, simple.1, simple.2.1, Bool.false_eq_true, ↓reduceIte, view_lift (mroStr c n.h n.s), fn _ k2, view_lift (rdDict r), here, Option.isSome_none,
      view_lift (dictStr r n.h n.s), one, view_pure]
  · obtain ⟨z, found, k6⟩ := told_unasked G cls simple is h none_ _ k5
    refine ⟨z, ?_, k6⟩
    simp only [view_bind, view_lift (clsKind c), End.next, kind _ k1, simple.1, simple.2.1, Bool.false_eq_true, ↓reduceIte, view_lift (mroStr c n.h n.s), fn _ k2, view_lift (rdDict r), here, Option.isSome_none,
      view_lift (dictStr r n.h n.s), one, found, view_pure]

/-- **`x.m(…)` from one world, for arguments of which nothing is said before it.** After the instance, and the function that is found, the arguments run from a world `w'` where the instance is told as it was. Whatever values they have there, it comes to the call of the function,
with the instance before them; where one of them raises, it ends by that exception, and the function is not called. The function is found before the arguments are evaluated: what an argument writes in the instance or its class changes nothing for this call.
`tame`: the instance may be let go of. -/
theorem method_from {fr : Frame} {p q : Nat} {ob : LeanPython.VM.E} {args : Array LeanPython.VM.E} (cls : X.classes c = some ci) (simple : ci.Simple) (tame : X.tame c) (has : ci.has n = some (.func g))
    (h : n.h = hashOf (key n)) (is : s.isDict r) (none_ : look (s.dicts r) (key n) = none) (calls : Calls fr (Any.Told A s F d))
    {w w1 : World} (one : view (quick evalB fr ob) w = .ok (.obj (.cls c) r .unbound) w1) (h1 : Any.Told A s F d w1) :
    ∃ w', Any.Told A s F d w' ∧
      (∀ (as : List Value) (t : World) (C : World → Prop), Calls fr C → Runs fr args.toList w' as t → C t →
        ∃ u, C u ∧ view (quick evalB fr (.meth p q ob n args)) w = view (callFunc g (#[.obj (.cls c) r .unbound] ++ as.toArray) #[]) u) ∧
      ∀ (l : List LeanPython.VM.E) (e : LeanPython.VM.E) (more : List LeanPython.VM.E) (vs : List Value) (t u : World), args.toList = l ++ e :: more → Runs fr l w' vs t → view (quick evalB fr e) t = .err u →
        view (quick evalB fr (.meth p q ob n args)) w = .err u := by
  have h2 := calls.pos_keeps q _ h1
  have q2 := says_of attending _ _ (calls.quiet _ h2)
  have h3 := calls.quiet_keeps _ h2
  obtain ⟨m3, h4⟩ := told_meth Bi cls has h is none_ (p := .unbound) _ h3
  have start : view (quick evalB fr (.meth p q ob n args)) w = view (evalB fr (.meth p q ob n args)) w := rfl
  rw [start, evalB.eq_def]
  simp only [view_bind, one, End.next, view_lift (setPos q), q2, Bool.false_eq_true, ↓reduceIte]
  -- the call, from the world where the arguments have run
  have tail (as : List Value) (C : World → Prop) (calls' : Calls fr C) (f : Value) (a : Array Value) (t : World) (ct : C t) (go : ∀ u, view (callV fr f a) u = view (do if ← attending then callT fr f a #[] else if ← stackLow then raise "RecursionError" "maximum recursion depth exceeded" else callFuncB g (#[.obj (.cls c) r .unbound] ++ as.toArray) #[]) u) :
      ∃ u, C u ∧ view (callV fr f a) (after (setPos p) t) = view (callFunc g (#[.obj (.cls c) r .unbound] ++ as.toArray) #[]) u := by
    have c1 := calls'.pos_keeps p _ ct
    have c2 := calls'.quiet_keeps _ c1
    refine ⟨_, calls'.room_keeps _ c2, ?_⟩
    rw [go, callFunc.eq_1]
    simp only [view_bind, says_of attending _ _ (calls'.quiet _ c1), says_of stackLow _ _ (calls'.room _ c2), End.next, Bool.false_eq_true, ↓reduceIte]
  rcases m3 with m3 | m3
  · simp only [says_of (methStr _ n.h n.s) _ _ m3, End.next, view_bind, says_of (argArr _ _) _ _ (calls.empty _ _ _ h4)]
    rw [callArgs.eq_1]
    refine ⟨_, calls.empty_keeps (.func g) (args.size + 5) _ h4, fun as t C calls' runs ct => ?_, fun l e more vs t u split runs bad => ?_⟩
    · obtain ⟨u, cu, last⟩ := tail as C calls' (.func g) (#[.obj (.cls c) r .unbound] ++ as.toArray) t ct fun u => by rw [callV.eq_def]
      refine ⟨u, cu, ?_⟩
      rw [← last]
      simp only [view_bind, show (#[] : Array Value).push (.obj (.cls c) r .unbound) = #[.obj (.cls c) r .unbound] from rfl, args_ok runs 0 #[.obj (.cls c) r .unbound] rfl, End.next, view_lift (setPos p)]
    · simp only [view_bind, args_err runs bad 0 _ split, End.next]
  · have still := calls.toStill
    have k5 := still.untraced_keeps _ h4
    have k6 : Any.Told A s F d (after (clsKind c) _) := Any.held_keeps (fun L => G.kind_keeps L c r .unbound) _ k5
    have k7 : Any.Told A s F d (after (mroStr c n.h n.s) _) := Any.held_keeps (fun L => G.sought_keeps L c r .unbound n) _ k6
    have kind (w) (h : Any.Told A s F d w) : (clsKind c w).val = ci.kind := let ⟨_, a, _⟩ := h; G.kind _ c r .unbound ci w cls a
    have fn (w) (h : Any.Told A s F d w) : (mroStr c n.h n.s w).val = .func g := let ⟨_, a, _⟩ := h; G.sought _ c r .unbound ci n _ w cls has a
    have plain : view (plainMethod (.obj (.cls c) r .unbound) n) (after tracing.get (after (methStr (.obj (.cls c) r .unbound) n.h n.s) (after attending (after (setPos q) w1)))) = .ok .unbound (after (mroStr c n.h n.s) (after (clsKind c) (after tracing.get (after (methStr (.obj (.cls c) r .unbound) n.h n.s) (after attending (after (setPos q) w1)))))) := by
      unfold plainMethod
      simp only [view_bind, view_lift (clsKind c), End.next, kind _ k5, simple.1, Bool.false_eq_true, ↓reduceIte, view_lift (mroStr c n.h n.s), fn _ k6, view_pure]
    obtain ⟨w8, bound, k8⟩ := told_bound G cls simple has h is none_ _ k7
    have k9 : Any.Told A s F d (after (letGo (Value.obj (.cls c) r .unbound)) w8) := by obtain ⟨c', a, o'⟩ := k8; exact ⟨c', Bi.gone _ _ (.inst tame is) _ a, o'⟩
    have hq := hailed_quiet (calls.quiet _ k9)
    have k10 : Any.Told A s F d (after hailed (after (letGo (Value.obj (.cls c) r .unbound)) w8)) := by rw [hq.2]; exact calls.quiet_keeps _ k9
    simp only [says_of (methStr _ n.h n.s) _ _ m3]
    rw [callOther.eq_def]
    simp only [view_bind, says_of tracing.get _ _ (still.untraced _ h4), End.next, Bool.not_true, Bool.false_eq_true, ↓reduceIte, plain, bound, view_lift (letGo _), says_of hailed _ _ hq.1, says_of (argArr _ _) _ _ (calls.empty _ _ _ k10)]
    rw [callArgs.eq_1]
    refine ⟨_, calls.empty_keeps (.meth (.obj (.cls c) r .unbound) (.func g)) (args.size + 4) _ k10, fun as t C calls' runs ct => ?_, fun l e more vs t u split runs bad => ?_⟩
    · obtain ⟨u, cu, last⟩ := tail as C calls' (.meth (.obj (.cls c) r .unbound) (.func g)) as.toArray t ct fun u => by rw [callV.eq_def]; simp only [consArr_eq]
      refine ⟨u, cu, ?_⟩
      rw [← last]
      have a := args_ok runs 0 #[] rfl
      simp only [Array.empty_append] at a
      simp only [view_bind, a, End.next, view_lift (setPos p)]
    · simp only [view_bind, args_err runs bad 0 _ split, End.next]

/-- **`x.m(…)` comes to the call of the function that the class has**, with the instance before the other arguments, from a world where what the arguments leave is told. `each` begins where the instance is
told as it was, and gives the same values from every such world; else `method_from`. -/
theorem method_comes {fr : Frame} {p q : Nat} {ob : LeanPython.VM.E} {args : Array LeanPython.VM.E} {as : List Value} {B C : World → Prop} (cls : X.classes c = some ci) (simple : ci.Simple) (tame : X.tame c) (has : ci.has n = some (.func g))
    (h : n.h = hashOf (key n)) (is : s.isDict r) (none_ : look (s.dicts r) (key n) = none) (calls : Calls fr (Any.Told A s F d)) (calls' : Calls fr C)
    (obj : Does B (quick evalB fr ob) (.obj (.cls c) r .unbound) (Any.Told A s F d)) (each : ∀ w, Any.Told A s F d w → ∃ t, Runs fr args.toList w as t ∧ C t) (w : World) (bw : B w) :
    ∃ t, C t ∧ view (quick evalB fr (.meth p q ob n args)) w = view (callFunc g (#[.obj (.cls c) r .unbound] ++ as.toArray) #[]) t := by
  obtain ⟨w1, one, h1⟩ := obj w bw
  obtain ⟨w', hw', call, _⟩ := method_from G Bi (p := p) (q := q) (args := args) cls simple tame has h is none_ calls one h1
  obtain ⟨t, runs, ct⟩ := each w' hw'
  exact call as t C calls' runs ct

/-- **`x.m(…)`, by what the function does.** `callee` begins where the arguments have run. -/
theorem goes_calls_method {fr : Frame} {p q : Nat} {ob : LeanPython.VM.E} {args : Array LeanPython.VM.E} {as : List Value} {B C D : World → Prop} {v : Option Value} {E : Value → World → Prop} (cls : X.classes c = some ci) (simple : ci.Simple) (tame : X.tame c)
    (has : ci.has n = some (.func g)) (h : n.h = hashOf (key n)) (is : s.isDict r) (none_ : look (s.dicts r) (key n) = none) (calls : Calls fr (Any.Told A s F d)) (calls' : Calls fr C)
    (obj : Does B (quick evalB fr ob) (.obj (.cls c) r .unbound) (Any.Told A s F d)) (each : ∀ w, Any.Told A s F d w → ∃ t, Runs fr args.toList w as t ∧ C t)
    (callee : Goes C (callFunc g (#[.obj (.cls c) r .unbound] ++ as.toArray) #[]) v D E) : Goes B (quick evalB fr (.meth p q ob n args)) v D E := by
  have eq := method_comes G Bi (p := p) (q := q) cls simple tame has h is none_ calls calls' obj each
  cases v with
  | some v => intro w bw; obtain ⟨t, ct, e⟩ := eq w bw; rw [e]; exact callee t ct
  | none => intro w bw; obtain ⟨t, ct, e⟩ := eq w bw; rw [e]; exact callee t ct
/-- The same for a function that makes objects. -/
theorem makes_calls_method {fr : Frame} {p q : Nat} {ob : LeanPython.VM.E} {args : Array LeanPython.VM.E} {as : List Value} {P : Stock → World → Prop} {s0 s1 : Stock} {Φ : Value → Stock → Prop} (cls : X.classes c = some ci) (simple : ci.Simple) (tame : X.tame c)
    (has : ci.has n = some (.func g)) (h : n.h = hashOf (key n)) (is : s.isDict r) (none_ : look (s.dicts r) (key n) = none) (calls : Calls fr (Any.Told A s F d)) (calls' : Calls fr (P s1))
    (obj : Does (P s0) (quick evalB fr ob) (.obj (.cls c) r .unbound) (Any.Told A s F d)) (each : ∀ w, Any.Told A s F d w → ∃ t, Runs fr args.toList w as t ∧ P s1 t)
    (callee : Makes P s1 (callFunc g (#[.obj (.cls c) r .unbound] ++ as.toArray) #[]) Φ) : Makes P s0 (quick evalB fr (.meth p q ob n args)) Φ := fun w bw => by
  obtain ⟨t, ct, e⟩ := method_comes G Bi (p := p) (q := q) cls simple tame has h is none_ calls calls' obj each w bw
  rw [e]; exact callee t ct

/-- `def use(x): return x.m()`. -/
def useCode (m : Nm) (p q q1 : Nat) (n0 : String) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.meth p q (.loc 0 n0 q1) m #[])] lines susp
/-- `def m(self): return v`, for a constant. -/
def saysCode (v : Value) (lines : Array Nat) (susp : Bool) : Block := .mk #[.ret (.const v)] lines susp
/-- **`use(x)`, from its call**, for an instance of a class whose `m` returns a constant: that constant, and the memory as it was. -/
theorem use_call {f : U} {fd gd : FuncData} {v : Value} {p q q1 : Nat} {n0 : String} {l1 l2 : Array Nat} {t1 t2 : Bool} (cls : X.classes c = some ci) (simple : ci.Simple) (tame : X.tame c) (has : ci.has n = some (.func g)) (h : n.h = hashOf (key n))
    (is : s.isDict r) (none_ : look (s.dicts r) (key n) = none) (fn : X.funcs f = some fd) (usual : Usual fd.code.info 1) (slots : 0 < fd.code.info.slotNames.size) (code : fd.code.body = useCode n p q q1 n0 l1 t1)
    (fng : X.funcs g = some gd) (usual' : Usual gd.code.info 1) (code' : gd.code.body = saysCode v l2 t2) (room : d + 1 < X.limit) :
    Does (Any.Told A s F d) (callFunc f #[.obj (.cls c) r .unbound] #[]) v (Any.Told A s F d) := by
  have R := runtime_of G
  have calls (F : Frame → Option Vars) (d : Nat) (fr : Frame) (σ : Vars) : Calls fr (Any.Told A s (opened F fr σ) d) := calls_iff.2 (Any.held_calls R (Any.on_ F fr _))
  have fits := Any.one_fit (Q := X.quiet s.isList s.isDict) (x := .obj (.cls c) r .unbound) (.inst tame is)
  refine told_goes R (o := some _) (ve := f) (given := #[]) fn usual fits (by omega) nofun fun fr _ fc _ _ => ⟨Vars.of #[.obj (.cls c) r .unbound], ?_⟩
  rw [fc, code]
  refine does_return (by simp) rfl (calls ..).toStill (calls ..).toStill (goes_calls_method G Bi (v := some _) (E := fun _ _ => True) cls simple tame has h is none_ (calls ..) (calls ..)
    (does_loc (locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))) (σ := Vars.of #[.obj (.cls c) r .unbound]) (i := 0) (by rw [fc]; exact slots) nofun) (fun w h => ⟨w, .nil _, h⟩) ?_)
  refine told_goes R (o := some _) (ve := f) (given := #[]) fng usual' fits room nofun fun fr' _ fc' _ _ => ⟨Vars.of #[.obj (.cls c) r .unbound], ?_⟩
  rw [fc', code']
  exact does_return (by simp) rfl (calls ..).toStill (calls ..).toStill (does_const v)
end

namespace Model
open Classical in
/-- `methStr` in the machine: it gives up where an integer has the hash of the name (`Odd`). -/
noncomputable def binds (X : Facts) (c d : U) (_ : Value) (n : Nm) : Step Store Value := fun w =>
  (match (X.classes c).bind (·.has n) with
    | some (.func g) => if Odd (w.cells d) n.h ∨ look (pairs (w.cells d)) (key n) ≠ none then .unbound else .func g
    | _ => .unbound, w)
/-- **The laws of `Binds` hold with those of `Ground`**: the same machine, the same worlds. A value that is told ends there without a trace. -/
theorem binds_hold (names : Nat → U) (X : Facts) : Any.Binds (binds X) (fun v w => w.ends X (· = v)) X (Tells X names) where
  found L c d p ci n g w cls has _ is a _ none_ := by
    simp only [binds, cls, Option.bind_some, has]
    split
    · exact .inr rfl
    · exact .inl rfl
  found_keeps _ _ _ _ _ _ h := h
  gone L v q w h := by show Tells X names L (w.ends X (· = v)); rw [h.2.alone (h.2.quiet q)]; exact h

open Classical in
/-- **A module and a world for `use_call`**: `use`, a class `C` whose method `m` returns 1, an instance `x` without an attribute; the laws of `Ground` and of `Binds` hold there together. -/
theorem use_world (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (args : Array Value) (d : Nat) :
    ∃ (X : Facts) (c g f r : U) (ci : ClassFacts) (fd gd : FuncData) (n : Nm),
      X.classes c = some ci ∧ ci.Simple ∧ X.tame c ∧ ci.has n = some (.func g) ∧ n.h = hashOf (key n) ∧ X.funcs f = some fd ∧ Usual fd.code.info 1 ∧ 0 < fd.code.info.slotNames.size ∧ fd.code.body = useCode n 0 0 0 "x" #[] false ∧
      X.funcs g = some gd ∧ Usual gd.code.info 1 ∧ gd.code.body = saysCode (.int 1) #[] false ∧ d + 1 < X.limit ∧
      ∃ (m : Machine Store Frame U) (k : Shop Store) (b : Base Store) (A : Life → Store → Prop) (s : Stock) (w : Store),
        (∃ i learn share T Easy, Any.Ground m k i learn share b X T Easy A) ∧ (∃ meth gone, Any.Binds meth gone X A) ∧ s.isDict r ∧ look (s.dicts r) (key n) = none ∧ Any.Told A s (fun _ => none) d w := by
  have ne {i j : Nat} (h : i ≠ j) : names i ≠ names j := fun e => h (apart i j e)
  let n := Nm.plain "m"
  let bU : Block := useCode n 0 0 0 "x" #[] false
  let bM : Block := saysCode (.int 1) #[] false
  let ci : ClassFacts := { kind := 2, has := fun k => if k = n then some (.func (names 3)) else none, new_ := names 1, init := names 1 }
  let X : Facts := {
    funcs := fun u => if u = names 2 then some (func (names 0) (names 1) 1 1 bU) else if u = names 3 then some (func (names 0) (names 1) 1 1 bM) else none
    names := fun _ _ => none, records := fun _ => none, classes := fun u => if u = names 4 then some ci else none, props := fun _ => none, limit := d + 2, mild := fun _ => False, tame := (· = names 4) }
  refine ⟨X, names 4, names 3, names 2, names 5, ci, func (names 0) (names 1) 1 1 bU, func (names 0) (names 1) 1 1 bM, n,
    by simp only [X, ↓reduceIte], (by have : ci.kind = 2 := rfl; unfold ClassFacts.Simple; rw [this]; exact ⟨by decide, by decide, by decide, by decide, rfl⟩), rfl, by simp only [ci, ↓reduceIte], rfl, by simp only [X, ↓reduceIte], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [func, Code.info], rfl,
    by simp [X, ne], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Nat.lt_succ_self _,
    _, _, _, _, ⟨Vars.of #[], fun _ => #[], fun _ => [], fun _ => False, (· = names 5), fun _ => none, 1023, .none⟩,
    { lists := fun _ => #[], cells := fun _ => .empty, held := fun _ => .none, vars := fun _ => Vars.of #[], made := 6, frames := 0, depth := d, pending := .none, handled := .none, excs := fun _ => none, ticks := 0, alert := false },
    ⟨_, _, _, _, _, ground names apart X (names 1) args⟩, ⟨_, _, binds_hold names X⟩, rfl, rfl, fun _ => .empty, ⟨⟨⟨rfl, fun _ _ => rfl, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h),
      fun u h => h.elim False.elim (·.elim (fun h => ⟨5, show 5 < 6 by omega, h⟩) fun h => absurd rfl h), fun _ _ => ⟨⟨cols_empty.1, by simp [Dict.empty], by simp [Dict.empty, Bare]⟩, by simp [Dict.empty], by simp [Dict.empty]⟩, fun _ _ h => nomatch h⟩,
      ⟨rfl, rfl, rfl, .inl rfl⟩, fun _ => False, (· = names 5), fun _ => False, ⟨fun _ h => h.elim, fun _ _ _ m => m.elim (fun m => nomatch m) (fun m => nomatch m), fun _ _ (h : False) => h.elim⟩, ⟨fun _ h => h, fun _ h => h, fun _ h => absurd rfl h⟩,
      fun u h => h.elim False.elim (·.elim (fun h => ⟨5, show 5 < 6 by omega, h⟩) False.elim), fun _ _ h => (nomatch h), fun _ h => h.elim, (fun _ h => nomatch h), nofun, nofun⟩, fun _ _ => ⟨cols_empty.1, keyed_nil, rfl⟩⟩
end Model
end LeanPython.VM.Kernel
