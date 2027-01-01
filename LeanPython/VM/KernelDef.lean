/- The import of a module of `def`s: that it ends, and what it leaves. Each function is a new cell, which holds the code of its `def`, the names of the module and the built-in names; and the name of the `def` finds it.
After `KernelCalls.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelRuntime
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open M

/-- A name that is made of a text has the hash of it. -/
theorem Nm.of_hash (s : String) : (Nm.of s).h = hashOf (key (Nm.of s)) := by
  rw [Nm.of_eq]; unfold key mkText; split <;> rfl
/-- What the import has made so far: the functions, by their cells, and what the dict of the module has by a name (`unbound`: nothing). `none`: nothing is said. -/
structure Loading where
  funcs : U → Option FuncData
  names : String → Option Value
open Classical in
noncomputable def Loading.func (I : Loading) (r : U) (fd : FuncData) : Loading := { I with funcs := fun u => if u = r then some fd else I.funcs u }
def Loading.name (I : Loading) (n : String) (v : Value) : Loading := { I with names := fun m => if m = n then some v else I.names m }

/-- **The laws of a module that is being imported**: of a cell that is made, of a name that is written and read in one dict, and of who may disturb. `I` says what has been made; nothing is supposed of the run itself.
`F`: the codes of the functions that may be made, those of the `def`s of the module. **A list, and not every code**: a code may hold a function of the world (`Origin.tree`), and no world could hold them all, by Cantor's argument; the laws would be false together (`LeanPythonTest/Carries.lean`).
`new_`: the cell of a function is none of those that were made before and are told. `write_`: of any value, under a name that has nothing (`unbound`) or a light value, which ends without code; the write ends, for no key of the dict must be asked if it is equal. -/
structure Any.Loads {W : Type} (attending : Step W Bool) (setPos : Nat → W → W) (ask : Nm → Step W Value) (blank : Step W U) (new : FuncData → Step W U) (put : Nm → Value → W → Option W)
    (watched : Step W Bool) (observing : Step W Nat) (rd : U → Step W FuncData) (F : List Code) (B : Loading → W → Prop) : Prop where
  quiet : ∀ I w, B I w → (attending w).1 = false
  quiet_keeps : ∀ I, Stays (B I) attending.next
  pos_keeps : ∀ I p, Stays (B I) (setPos p)
  watched_ : ∀ I w, B I w → (watched w).1 = false
  nobody : ∀ I w, B I w → (observing w).1 = 0
  blank_keeps : ∀ I, Stays (B I) blank.next
  new_ : ∀ I fd w, B I w → I.funcs (new fd w).1 = none
  made : ∀ I fd w, fd.code ∈ F → B I w → B (I.func (new fd w).1 fd) (new fd w).2
  /-- What ties `funcs` with the memory: the cell holds this function, whatever was made and written since. -/
  holds : ∀ I r fd w, I.funcs r = some fd → B I w → (rd r w).1 = fd
  ask_ : ∀ I (n : Nm) v w, n.h = hashOf (key n) → I.names n.s = some v → B I w → (ask n w).1 = v
  ask_keeps : ∀ I n, Stays (B I) (ask n).next
  write_ : ∀ I (n : Nm) u v w, n.h = hashOf (key n) → I.names n.s = some u → light u = true → v ≠ .unbound → B I w → ∃ t, put n v w = some t ∧ B (I.name n.s v) t

/-- The world where a program that gives nothing ends, by a value. -/
def passed (x : End Unit) : Option World := match x with | .ok _ t => some t | _ => none
/-- The laws, of the interpreter, for the module whose names are in `g`. -/
abbrev Loads (F : List Code) (g : U) (B : Loading → World → Prop) : Prop :=
  Any.Loads (act attending) (fun p => after (setPos p)) (fun n => act (dictStr g n.h n.s)) (act (mkU Dict.empty)) (fun fd => act (mkU fd)) (fun n v w => passed (view (putStr g n v) w)) (act (do return (← funcWatch.get).isSome)) (act Compile.observing.get) (fun r => act (rdFunc r)) F B

/-- One `def` at the top of a module: constants for defaults, no variable of another function. `note`, `an`: its annotations, and what they give. -/
structure Header where
  name : Nm
  code : Code
  vs : Array Value := #[]
  kw : Array (Option E) := #[]
  note : Option E := none
  an : Value := .none
/-- What is asked of a `def`, but for its annotations. -/
structure Header.Bare (d : Header) : Prop where
  hash : d.name.h = hashOf (key d.name)
  kw : d.kw.any (·.isSome) = false
  ns : d.code.info.useNs = false
  caps : d.code.info.caps = #[]
/-- What the annotations of a `def` run. -/
def Header.notes (d : Header) (fr : Frame) : M Value := match d.note with | some a => eval fr a | none => pure .none
structure Header.Plain (d : Header) (fr : Frame) : Prop extends d.Bare where
  /-- The annotations are constants, or there are none: they run nothing. -/
  note : d.notes fr = pure d.an
def Header.stmt (d : Header) : S := .assign #[.name d.name] (.fn d.code (d.vs.map .const) d.kw d.note)
/-- What the function holds; `a`: the cell of its attributes, which are none. -/
def Header.data (d : Header) (fr : Frame) (a : U) : FuncData :=
  { code := d.code, defaults := d.vs, kwDefaults := .none, caps := #[], globals := fr.globals, attrs := a, name := d.code.info.name, qual := d.code.info.qual, ann := d.an, ns := none, builtins := fr.builtins }

/-- **The frame of a module**: its names are `g`, and its built-in names are those that `__builtins__` says, where it says something. -/
structure Topmost (fr : Frame) (g : U) (b : Value) : Prop where
  obj : fr.nsObj = .unbound
  into : fr.ns.getD fr.globals = g
  globals : fr.globals = g
  same : b = .unbound ∨ ∃ d, (b = .module d ∨ b = .dict d) ∧ d.addr = fr.builtins.addr

theorem pure_same {α : Type} {a b : α} (w : World) (h : (pure a : M α) = pure b) : a = b := by
  have := congrArg (view · w) h; simp only [view_pure] at this; cases this; rfl
theorem consts_eq (fr : Frame) (vs : Array Value) : (vs.map E.const).mapM (eval fr ·) = (pure vs : M (Array Value)) := by
  have one (v : Value) : eval fr (.const v) = pure v := by rw [eval.eq_1, evalB.eq_def]
  have (l : List Value) : (l.map E.const).mapM (eval fr ·) = (pure l : M (List Value)) := by
    induction l with
    | nil => rfl
    | cons v r ih => simp only [List.map_cons, List.mapM_cons, one, pure_bind, ih]
  rw [← Array.toArray_toList (xs := vs.map E.const), List.mapM_toArray, Array.toList_map, this]; simp
section
variable {F : List Code} {g : U} {B : Loading → World → Prop} (H : Loads F g B) {fr : Frame} {b : Value} (top : Topmost fr g b) {I : Loading}
include H
theorem no_watch {w : World} (h : B I w) : (funcWatch.get w).val.isNone = true := by
  have : (funcWatch.get w).val.isSome = false := H.watched_ I w h
  cases e : (funcWatch.get w).val <;> simp_all
theorem does_observed (c : Code) : Does (B I) (liftM (observed c) : M Code) c (B I) := by
  refine does_read (fun w h => ?_) fun w h => ?_
  all_goals
    have z : (Compile.observing.get w).val = 0 := H.nobody I w h
    unfold observed
  · show ((if ((Compile.observing.get w).val == 0) = true then (pure c : BaseIO Code) else _) (after Compile.observing.get w)).val = c
    rw [z]; rfl
  · show B I ((if ((Compile.observing.get w).val == 0) = true then (pure c : BaseIO Code) else _) (after Compile.observing.get w)).state
    rw [z]; exact get_keeps Compile.observing (B I) w h
include top
theorem does_builtins (is : I.names builtinsNm.s = some b) : Does (B I) (builtinsIn fr) fr.builtins (B I) := by
  unfold builtinsIn
  refine does_bind (does_read (a := b) (fun w h => by rw [top.globals]; exact H.ask_ I _ _ w (Nm.of_hash _) is h) fun w h => by rw [top.globals]; exact H.ask_keeps I builtinsNm w h) ?_
  rcases top.same with rfl | ⟨d, rfl | rfl, e⟩
  · exact does_pure _
  · simp only [e, beq_self_eq_true, ↓reduceIte]; exact does_pure _
  · simp only [e, beq_self_eq_true, ↓reduceIte]; exact does_pure _
/-- The value of a `def` whose annotations end, by what the header says, in a world of which `B` tells. -/
theorem makes_def_noted (is : I.names builtinsNm.s = some b) {d : Header} (plain : d.Bare) (known : d.code ∈ F) {v w : World} (note : view (d.notes fr) v = .ok d.an w) (h : B I w) :
    ∃ r a t, view (evalRare fr (.fn d.code (d.vs.map .const) d.kw d.note)) v = .ok (.func r) t ∧ I.funcs r = none ∧ B (I.func r (d.data fr a)) t := by
  have new (a : U) : ∀ w, B I w → ∃ r t, view (liftM (newFunc (d.data fr a)) : M Value) w = .ok (.func r) t ∧ I.funcs r = none ∧ B (I.func r (d.data fr a)) t := fun w h => by
    have q := get_keeps funcWatch (B I) w h
    refine ⟨(mkU (d.data fr a) (after funcWatch.get w)).val, _, ?_, H.new_ I _ _ q, H.made I _ _ known q⟩
    rw [view_lift]
    unfold newFunc
    show End.ok ((if (funcWatch.get w).val.isNone = true then (do return .func (← mkU (d.data fr a)) : BaseIO Value) else _) _).val ((if (funcWatch.get w).val.isNone = true then (do return .func (← mkU (d.data fr a)) : BaseIO Value) else _) _).state = _
    rw [no_watch H h]; rfl
  have tail : ∃ r a t, view (do
      let _ ← liftM fr.locals.get
      let c ← liftM (observed d.code)
      let a ← liftM (mkU Dict.empty)
      let u ← builtinsIn fr
      liftM (newFunc { code := c, defaults := d.vs, caps := #[], globals := fr.globals, attrs := a, name := d.code.info.name, qual := d.code.info.qual, ann := d.an, builtins := u }) : M Value) w = .ok (.func r) t ∧
      I.funcs r = none ∧ B (I.func r (d.data fr a)) t := by
    have h0 : B I (fr.locals.get w).state := get_keeps fr.locals (B I) w h
    obtain ⟨w1, run1, h1⟩ := does_observed H (I := I) d.code _ h0
    have h2 := H.blank_keeps I w1 h1
    obtain ⟨w3, run3, h3⟩ := does_builtins H top is _ h2
    obtain ⟨r, t, run, no, last⟩ := new (mkU Dict.empty w1).val w3 h3
    refine ⟨r, (mkU Dict.empty w1).val, t, ?_, no, last⟩
    simp only [view_bind, view_lift fr.locals.get, End.next, run1, view_lift (mkU Dict.empty)]
    erw [run3]
    exact run
  rw [evalRare.eq_def]
  simp only [consts_eq, pure_bind, plain.kw, Bool.false_eq_true, ↓reduceIte, plain.ns, Bool.not_false, plain.caps]
  unfold Header.notes at note
  cases e : d.note with
  | none =>
    simp only [e, view_pure, End.ok.injEq] at note
    obtain ⟨is, rfl⟩ := note
    rw [← is] at tail; simpa using tail
  | some a =>
    simp only [e] at note
    simp only [view_bind (eval fr a), note, End.next]; simpa using tail
/-- **The value of a `def` is a new function**, noted with what the statement says; that its cell holds this is the law `holds`. -/
theorem makes_def (is : I.names builtinsNm.s = some b) {d : Header} (plain : d.Plain fr) (known : d.code ∈ F) {w : World} (h : B I w) :
    ∃ r a t, view (evalRare fr (.fn d.code (d.vs.map .const) d.kw d.note)) w = .ok (.func r) t ∧ I.funcs r = none ∧ B (I.func r (d.data fr a)) t :=
  makes_def_noted H top is plain.toBare known (by rw [plain.note, view_pure]) h

omit H in
theorem assigns_name (n : Nm) (v : Value) : assign fr (.name n) v = putStr g n v := by
  rw [assign.eq_def]; simp only [top.obj, top.into]
/-- The statement `def` ends, if its annotations do. -/
theorem def_ends_noted (is : I.names builtinsNm.s = some b) {d : Header} (plain : d.Bare) (known : d.code ∈ F) (new : I.names d.name.s = some .unbound) {v w : World} (note : view (d.notes fr) v = .ok d.an w) (h : B I w) :
    ∃ r a t, view (execB fr d.stmt) v = .ok .next t ∧ I.funcs r = none ∧ B ((I.func r (d.data fr a)).name d.name.s (.func r)) t := by
  obtain ⟨r, a, w1, run, no, h1⟩ := makes_def_noted H top is plain known note h
  have q := H.quiet _ _ h1
  have h2 := H.quiet_keeps _ _ h1
  obtain ⟨t, put, last⟩ := H.write_ _ d.name .unbound (.func r) _ plain.hash (by exact new) rfl nofun h2
  refine ⟨r, a, t, ?_, no, last⟩
  have wrote : view (putStr g d.name (.func r)) (after attending w1) = .ok () t := by
    generalize view (putStr g d.name (.func r)) (after attending w1) = x at put ⊢
    cases x with
    | ok a t => simp only [passed, Option.some.injEq] at put; rw [put]
    | err t => cases put
    | never => cases put
  have value : view (quick evalB fr (.fn d.code (d.vs.map .const) d.kw d.note)) v = .ok (.func r) w1 := by
    show view (evalB fr _) v = _
    rw [evalB.eq_def]; exact run
  rw [Header.stmt, execB.eq_def]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero]
  simp only [view_bind, value, End.next, view_lift]
  have q' : (attending w1).val = false := q
  simp only [q', Bool.false_eq_true, ↓reduceIte, view_bind, assigns_name top]
  erw [wrote]
  exact view_pure ..
/-- **The statement `def` ends**: the name finds the new function. The name was not there. -/
theorem def_ends (is : I.names builtinsNm.s = some b) {d : Header} (plain : d.Plain fr) (known : d.code ∈ F) (new : I.names d.name.s = some .unbound) {w : World} (h : B I w) :
    ∃ r a t, view (execB fr d.stmt) w = .ok .next t ∧ I.funcs r = none ∧ B ((I.func r (d.data fr a)).name d.name.s (.func r)) t :=
  def_ends_noted H top is plain.toBare known new (by rw [plain.note, view_pure]) h
end

/-- A module of `def`s, each with the place of its statement. -/
def Header.block (l : List (Header × Nat)) (susp : Bool) : Block := .mk (l.map (·.1.stmt)).toArray (l.map (·.2)).toArray susp
/-- **What the import has made**: for each `def`, in order, a cell that none of those before has, with the function, and the name. -/
inductive Left (fr : Frame) : List (Header × Nat) → Loading → Loading → Prop where
  | nil (I : Loading) : Left fr [] I I
  | cons {d : Header} {p : Nat} {l : List (Header × Nat)} {I J : Loading} {r a : U} (new : I.funcs r = none) (rest : Left fr l ((I.func r (d.data fr a)).name d.name.s (.func r)) J) : Left fr ((d, p) :: l) I J

open Classical in
theorem Left.func {fr : Frame} {l : List (Header × Nat)} {I J : Loading} (h : Left fr l I J) {r : U} {fd : FuncData} (is : I.funcs r = some fd) : J.funcs r = some fd := by
  induction h with
  | nil => exact is
  | @cons d p l I J q a new _ ih =>
    refine ih ?_
    show (if r = q then _ else I.funcs r) = _
    rw [ite_eq_right (by rintro rfl; rw [new] at is; cases is)]; exact is
theorem Left.name {fr : Frame} {l : List (Header × Nat)} {I J : Loading} (h : Left fr l I J) {n : String} (other : ∀ d ∈ l, d.1.name.s ≠ n) : J.names n = I.names n := by
  induction h with
  | nil => rfl
  | @cons d p l I J q a new _ ih =>
    rw [ih fun d m => other d (List.mem_cons_of_mem _ m)]
    show (if n = d.name.s then _ else I.names n) = _
    rw [ite_eq_right fun e => other _ List.mem_cons_self e.symm]
/-- **Each name finds its own function, and this one is noted still when the import ends**, with the code of the `def`, its defaults, the names of the module. Of the memory: `module_holds`. -/
theorem Left.found {fr : Frame} {l : List (Header × Nat)} {I J : Loading} (h : Left fr l I J) (once : (l.map (·.1.name.s)).Nodup) : ∀ d ∈ l, ∃ r a, J.names d.1.name.s = some (.func r) ∧ J.funcs r = some (d.1.data fr a) := by
  induction h with
  | nil => intro d m; cases m
  | @cons d p l I J q a new rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at once
    intro x m
    rcases List.mem_cons.1 m with rfl | m
    · refine ⟨q, a, ?_, rest.func ?_⟩
      · rw [rest.name fun d m e => once.1 d m e]; simp [Loading.name]
      · simp [Loading.name, Loading.func]
    · exact ih once.2 x m

section
variable {F : List Code} {g : U} {B : Loading → World → Prop} (H : Loads F g B) {fr : Frame} {b : Value} (top : Topmost fr g b)
include H top
/-- **The import of a module of `def`s ends, and gives nothing**; what it leaves is `Left`. The module has none of these names before; each is written once. -/
theorem module_ends (susp : Bool) (all : List (Header × Nat)) : ∀ (l : List (Header × Nat)) (i : Nat), all.drop i = l → ∀ (I : Loading), I.names builtinsNm.s = some b →
    (∀ d ∈ l, d.1.Plain fr ∧ I.names d.1.name.s = some .unbound ∧ d.1.name.s ≠ builtinsNm.s) → (∀ d ∈ l, d.1.code ∈ F) → (l.map (·.1.name.s)).Nodup → ∀ w, B I w →
    ∃ J t, view (bodyFrom fr (Header.block all susp) i) w = .ok .none t ∧ Left fr l I J ∧ B J t
  | [], i, at_, I, _, _, _, _, w, h => by
    refine ⟨I, w, ?_, .nil I, h⟩
    have : all.length ≤ i := List.drop_eq_nil_iff.1 at_
    rw [Header.block, bodyFrom.eq_1]
    simp only [List.size_toArray, List.length_map, dite_eq_right (show ¬i < all.length by omega), view_pure]
  | (d, p) :: l, i, at_, I, is, plain, known, once, w, h => by
    have lt : i < all.length := Nat.lt_of_not_le fun le => by rw [List.drop_eq_nil_of_le le] at at_; cases at_
    rw [List.drop_eq_getElem_cons lt] at at_
    obtain ⟨this, rest⟩ := List.cons.inj at_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at once
    have q : (attending w).val = false := H.quiet I w h
    have h1 := H.pos_keeps I (all.map (·.2)).toArray[i]! _ (H.quiet_keeps I w h)
    obtain ⟨r, a, t, run, new, h2⟩ := def_ends H top is (plain _ List.mem_cons_self).1 (known _ List.mem_cons_self) (plain _ List.mem_cons_self).2.1 h1
    have more := module_ends susp all l (i + 1) rest ((I.func r (d.data fr a)).name d.name.s (.func r))
      (by show (if _ = _ then _ else I.names _) = _; rw [ite_eq_right fun e => (plain _ List.mem_cons_self).2.2 e.symm]; exact is)
      (fun x m => ⟨(plain x (List.mem_cons_of_mem _ m)).1, by
        show (if _ = _ then _ else I.names _) = _
        rw [ite_eq_right fun e => once.1 x m e]; exact (plain x (List.mem_cons_of_mem _ m)).2.1, (plain x (List.mem_cons_of_mem _ m)).2.2⟩) (fun x m => known x (List.mem_cons_of_mem _ m)) once.2 t h2
    obtain ⟨J, u, go, left, last⟩ := more
    refine ⟨J, u, ?_, .cons new left, last⟩
    rw [Header.block] at go ⊢
    rw [bodyFrom.eq_1]
    simp only [List.size_toArray, List.length_map, dite_eq_left lt, List.getElem_toArray, List.getElem_map, this]
    simp only [view_bind, view_lift, End.next, q, Bool.false_eq_true, ↓reduceIte]
    have run : view (execB fr d.stmt) (setPos (all.map (·.2)).toArray[i]! (attending w).state).state = .ok .next t := run
    simp only [Header.stmt] at run go ⊢
    simp only [view_bind, run, End.next]
    exact go
end

open Classical in
/-- **What a run may be told of, once the module is loaded**: the functions and the names that the import has made, and what `X` says of the rest. -/
noncomputable def Facts.loaded (X : Facts) (g : U) (J : Loading) : Facts :=
  { X with funcs := J.funcs, names := fun u n => if u = g then J.names n.s else X.names u n }
/-- **The names and the bodies that the theorems on calls ask for, from the import**: `n` finds a function, of which `funcs` says the code of the `def`, its defaults, its globals and its built-in names. -/
theorem loaded_finds {fr : Frame} {l : List (Header × Nat)} {I J : Loading} (h : Left fr l I J) (once : (l.map (·.1.name.s)).Nodup) (X : Facts) {d : Header × Nat} (m : d ∈ l) :
    ∃ r a, (X.loaded fr.globals J).Finds fr.globals fr.builtins d.1.name (.func r) ∧ (X.loaded fr.globals J).funcs r = some (d.1.data fr a) := by
  obtain ⟨r, a, name, func⟩ := h.found once d m
  exact ⟨r, a, .inl (by simp only [Facts.loaded, ↓reduceIte]; exact name), func⟩
/-- **The same, of the memory itself**, in the world where the import ends: the search of the name in the dict of the module gives a function, and a read of its cell gives the code of the `def`, its defaults, its annotations, the names of the module and the built-in names. -/
theorem module_holds {g : U} {B : Loading → World → Prop} {fr : Frame} {b : Value} (top : Topmost fr g b) (susp : Bool) {l : List (Header × Nat)} (H : Loads (l.map (·.1.code)) g B) {I : Loading} (is : I.names builtinsNm.s = some b)
    (plain : ∀ d ∈ l, d.1.Plain fr ∧ I.names d.1.name.s = some .unbound ∧ d.1.name.s ≠ builtinsNm.s) (once : (l.map (·.1.name.s)).Nodup) {w : World} (h : B I w) :
    ∃ t, view (bodyFrom fr (Header.block l susp) 0) w = .ok .none t ∧ ∀ d ∈ l, ∃ r a, (dictStr g d.1.name.h d.1.name.s t).val = .func r ∧ (rdFunc r t).val = d.1.data fr a := by
  obtain ⟨J, t, run, left, last⟩ := module_ends H top susp l l 0 rfl I is plain (fun _ m => List.mem_map_of_mem m) once w h
  refine ⟨t, run, fun d m => ?_⟩
  obtain ⟨r, a, name, func⟩ := left.found once d m
  exact ⟨r, a, H.ask_ J d.1.name _ t (plain d m).1.hash name last, H.holds J r _ t func last⟩

namespace Model
/-- **What the machine keeps of a function**: the place of its code in `F`, and the rest. No code, and so no function of the world: a memory of these fits in the world, and one of `FuncData` does not (`LeanPythonTest/Cantor.lean`). -/
structure Stored (F : List Code) where
  code : Fin F.length
  defaults : Array Value
  kwDefaults : Value
  caps : Array Value
  globals : U
  attrs : U
  name : String
  qual : String
  doc : Value
  module : Value
  ann : Value
  typeParams : Value
  ns : Option U
  builtins : U
  guard : Option Guard
  noDefaults : Bool
  vector : USize
  version : Nat
def Stored.data {F : List Code} (s : Stored F) : FuncData :=
  { code := F[s.code], defaults := s.defaults, kwDefaults := s.kwDefaults, caps := s.caps, globals := s.globals, attrs := s.attrs, name := s.name, qual := s.qual, doc := s.doc, module := s.module, ann := s.ann, typeParams := s.typeParams, ns := s.ns, builtins := s.builtins, guard := s.guard, noDefaults := s.noDefaults, vector := s.vector, version := s.version }
theorem Stored.all {F : List Code} {fd : FuncData} (known : fd.code ∈ F) : ∃ s : Stored F, s.data = fd := by
  obtain ⟨i, l, e⟩ := List.getElem_of_mem known
  refine ⟨⟨⟨i, l⟩, fd.defaults, fd.kwDefaults, fd.caps, fd.globals, fd.attrs, fd.name, fd.qual, fd.doc, fd.module, fd.ann, fd.typeParams, fd.ns, fd.builtins, fd.guard, fd.noDefaults, fd.vector, fd.version⟩, ?_⟩
  cases fd; simp only [Stored.data] at e ⊢; simp [e]
open Classical in
/-- A function whose code is not in `F` is not kept. -/
noncomputable def Stored.of (F : List Code) (fd : FuncData) : Option (Stored F) := if h : fd.code ∈ F then some (Classical.choose (Stored.all h)) else none
theorem Stored.of_data {F : List Code} {fd : FuncData} (known : fd.code ∈ F) : (Stored.of F fd).map Stored.data = some fd := by
  simp only [Stored.of, known, ↓reduceDIte, Option.map_some]; exact congrArg some (Classical.choose_spec (Stored.all known))
/-- A memory where functions are made, and one dict of names. -/
structure Shelf (F : List Code) where
  kept : U → Option (Stored F)
  names : String → Option Value
  made : Nat
/-- The functions that are kept, as they were given. -/
def Shelf.funcs {F : List Code} (w : Shelf F) (u : U) : Option FuncData := (w.kept u).map Stored.data
open Classical in
theorem Shelf.funcs_new {F : List Code} (w : Shelf F) (c : U) {fd : FuncData} (known : fd.code ∈ F) :
    (fun u => (if u = c then Stored.of F fd else w.kept u).map Stored.data) = fun u => if u = c then some fd else w.funcs u := by
  funext u; by_cases e : u = c <;> simp [e, Stored.of_data known, Shelf.funcs]
open Classical in
/-- **The laws of `Loads` hold together**, on a machine that takes its cells from `cells`, in turn; and they hold of a module that has nothing yet, so that `module_ends` speaks of something. -/
theorem loads (cells : Nat → U) (apart : ∀ i j, cells i = cells j → i = j) (F : List Code) : ∃ B : Loading → Shelf F → Prop,
    Any.Loads (fun w => (false, w)) (fun _ w => w) (fun n w => ((w.names n.s).getD .unbound, w)) (fun w => (cells w.made, { w with made := w.made + 1 }))
      (fun fd w => (cells w.made, { w with kept := fun u => if u = cells w.made then Stored.of F fd else w.kept u, made := w.made + 1 }))
      (fun n v w => some { w with names := fun m => if m = n.s then some v else w.names m }) (fun w => (false, w)) (fun w => (0, w)) (fun r w => ((w.funcs r).getD (Classical.choice inferInstance), w)) F B ∧
    ∃ w, B ⟨fun _ => none, fun _ => some .unbound⟩ w := by
  let B (I : Loading) (w : Shelf F) : Prop := w.funcs = I.funcs ∧ w.names = I.names ∧ ∀ u, w.funcs u ≠ none → ∃ i, i < w.made ∧ u = cells i
  have old {I w u} (h : B I w) (is : w.funcs u ≠ none) : ∃ i, i < w.made + 1 ∧ u = cells i := by obtain ⟨i, l, e⟩ := h.2.2 u is; exact ⟨i, by omega, e⟩
  refine ⟨B, { quiet := fun _ _ _ => rfl, quiet_keeps := fun _ _ h => h, pos_keeps := fun _ _ _ h => h, watched_ := fun _ _ _ => rfl, nobody := fun _ _ _ => rfl
               blank_keeps := fun _ _ h => ⟨h.1, h.2.1, fun _ => old h⟩, new_ := ?_, made := ?_, holds := fun I r fd w is h => (by show (w.funcs r).getD _ = fd; rw [h.1, is]; rfl), ask_ := ?_, ask_keeps := fun _ _ _ h => h, write_ := ?_ }, ⟨fun _ => none, fun _ => some .unbound, 0⟩, rfl, rfl, nofun⟩
  · intro I fd w h
    rw [← h.1]
    cases e : w.funcs (cells w.made) with
    | none => rfl
    | some _ => obtain ⟨i, l, is⟩ := h.2.2 _ (by rw [e]; nofun); have := apart _ _ is; omega
  · intro I fd w known h
    have same := w.funcs_new (cells w.made) known
    refine ⟨?_, h.2.1, fun u is => ?_⟩
    · show (fun u => (if u = cells w.made then Stored.of F fd else w.kept u).map Stored.data) = _
      rw [same, h.1]; rfl
    · by_cases e : u = cells w.made
      · exact ⟨w.made, Nat.lt_succ_self _, e⟩
      · exact old h (by simpa [Shelf.funcs, e] using is)
  · intro I n v w _ is h
    show (w.names n.s).getD .unbound = v
    rw [h.2.1, is]; rfl
  · intro I n u v w _ _ _ _ h
    refine ⟨_, rfl, h.1, ?_, h.2.2⟩
    show (fun m => if m = n.s then some v else w.names m) = _
    rw [h.2.1]; rfl
end Model
end LeanPython.VM.Kernel
