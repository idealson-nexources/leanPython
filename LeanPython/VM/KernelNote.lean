/- The annotations of a module of `def`s: `int`, `list[int]`, `dict[str, list[int]]`. Each `X[Y]` makes a new object, a `types.GenericAlias`: which one, no header can say before the import, so what is left is said by a relation.
After `KernelDef.lean`; nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelDef
import LeanPython.VM.Lib.Generic
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open M

/-- What the import has made: `left` objects more can be made before the interpreter looks up from the program, which is where a collection can run; the functions and the names; what the cells of the aliases hold. -/
structure Desk where
  left : Nat
  made : Loading
  aliases : U → Option Alias
open Classical in
noncomputable def Desk.alias (D : Desk) (u : U) (a : Alias) : Desk := { D with aliases := fun v => if v = u then some a else D.aliases v }
def Desk.less (D : Desk) : Desk := { D with left := D.left - 1 }
/-- What the interpreter has from its start, and an annotation reads: built-in names; the classes that take `[ ]`, each with the name and the record of its `__class_getitem__`; the class of what they give. -/
structure Tools where
  names : Nm → Option Value
  takes : U → Option (String × U)
  cls : U
/-- No world is asked. -/
structure Tools.Right (K : Tools) : Prop where
  cls_ : aliasT = .cls K.cls
  /-- `type[X]` has a branch of its own. -/
  apart : ∀ r x, K.takes r = some x → isCls (.cls r) typeT = false

def itemNm : Nm := "__getitem__"
def classItemNm : Nm := "__class_getitem__"
/-- What a `__class_getitem__` written in Lean does for `X[Y]`: it gives both to what makes the aliases. -/
def ToAlias (f : NFn) : Prop := ∀ o i, f.fn #[o, i] #[] = (do (← aliasHook.get) o i : M Value)

/-- The steps that `X[Y]` takes, on a machine. -/
structure Bench (W : Type) where
  odd : Step W Value
  built : Nm → Step W Value
  rdCls : U → Step W ClassData
  kind : Nm → Step W (Option Value)
  own : U → Step W (Option Value)
  type : Step W (Option ClassData)
  low : Step W Bool
  rdFn : U → Step W NFn
  hook : Step W (Value → Value → M Value)
  tick : W → W
  dict : Dict → Step W U
  new : Alias → Step W U
  held : U → Step W Alias
/-- What a computation gives, and the world where it ends. -/
def given {α : Type} (x : End α) : Option (α × World) := match x with | .ok a t => some (a, t) | _ => none
/-- The record of the class `type`; `none` if `typeT` were no class. -/
def typeRecord : BaseIO (Option ClassData) := match typeT with | .cls t => some <$> rdCls t | _ => pure none
/-- **`getattr?` of a class whose metaclass is `type` is `objAttr`**, from the same world, where the record of `type` says that it is built in and has no `__getattribute__`. By the equation of `getattr?`. -/
theorem seek_look {r : U} {n : Nm} {w : World} {d : ClassData} (plain : (rdCls r w).val.mcls = .unbound) (is : (typeRecord w).val = some d) (built : d.builtin = true) (own : d.hasGetattribute = false) :
    view (getattr? (.cls r) n) w = view (objAttr (.cls r) n) w := by
  have keep (u : U) : (rdCls u w).state = w := (u.ref ClassData).get_state w
  obtain ⟨t, type_, flags⟩ : ∃ t, typeT = .cls t ∧ (rdCls t w).val = d := by
    unfold typeRecord at is
    generalize typeT = v at is
    cases v with
    | cls t => exact ⟨t, rfl, Option.some.inj is⟩
    | _ => cases is
  have ty : (typeOfM (.cls r) w).val = .cls t ∧ (typeOfM (.cls r) w).state = w := by
    have e : typeOfM (.cls r) w = (match (rdCls r w).val.mcls with | .unbound => (pure typeT : BaseIO Value) | m => pure m) (rdCls r w).state := rfl
    rw [e, plain]; exact ⟨type_, keep r⟩
  rw [getattr?.eq_def]
  simp only [view_bind, view_lift, End.next, ty.1, ty.2, flags, built, own, Bool.not_false, Bool.and_self, ↓reduceIte, keep]
/-- Those of the interpreter, where the names of the module are in `g`, and the built-in names in `bu`. -/
def bench (g bu : U) : Bench World where
  odd := act (oddOf g)
  built n := act (dictStr bu n.h n.s)
  rdCls r := act (rdCls r)
  kind n := act (lookupMro typeT n)
  own r := act (lookupMro (.cls r) classItemNm)
  type := act typeRecord
  low := act stackLow
  rdFn u := act (rdFn u)
  hook := act aliasHook.get
  tick := after (Gc.tick 0)
  dict d := act (mkU d)
  new a := act (mkU a)
  held u := act (u.ref Alias).get

/-- **The laws of the annotations**, over those of the import (`L`). `C`: the worlds of which a `Desk` tells.
`type_`: the class `type` is built in and has no `__getattribute__`, so that `getattr?` of a class is `objAttr` (`seek_look`). `tick_`: what is counted here makes nobody look up while `left` is not 0; a collection comes only from there. -/
structure Any.Notes {W : Type} (K : Tools) (m : Bench W) (L : (Loading → W → Prop) → Prop) (C : Desk → W → Prop) : Prop where
  loads : ∀ n T, L fun I => C ⟨n, I, T⟩
  odd_ : ∀ D w, C D w → (m.odd w).1 = .unbound
  odd_keeps : ∀ D, Stays (C D) m.odd.next
  built_ : ∀ D n v w, K.names n = some v → C D w → (m.built n w).1 = v
  built_keeps : ∀ D n, Stays (C D) (m.built n).next
  plain_ : ∀ D r x w, K.takes r = some x → C D w → (m.rdCls r w).1.mcls = .unbound
  kind_ : ∀ D n w, n = itemNm ∨ n = classItemNm → C D w → (m.kind n w).1 = none
  kind_keeps : ∀ D n, Stays (C D) (m.kind n).next
  own_ : ∀ D r tag u w, K.takes r = some (tag, u) → C D w → (m.own r w).1 = some (.bi tag 3 u)
  own_keeps : ∀ D r, Stays (C D) (m.own r).next
  type_ : ∀ D w, C D w → ∃ d, (m.type w).1 = some d ∧ d.builtin = true ∧ d.hasGetattribute = false
  low_ : ∀ D w, C D w → (m.low w).1 = false
  low_keeps : ∀ D, Stays (C D) m.low.next
  hands_ : ∀ D r x w, K.takes r = some x → C D w → ToAlias (m.rdFn x.2 w).1
  hook_ : ∀ D w, C D w → (m.hook w).1 = fun o a => mkAlias o a
  ends_ : ∀ D w, C D w → (m.rdCls K.cls w).1.hasDel = false
  tick_ : ∀ D w, 0 < D.left → C D w → C D.less (m.tick w)
  dict_keeps : ∀ D d, Stays (C D) (m.dict d).next
  new_ : ∀ D a w, C D w → D.aliases (m.new a w).1 = none
  made_ : ∀ D a w, C D w → C (D.alias (m.new a w).1 a) (m.new a w).2
  held_ : ∀ D u a w, D.aliases u = some a → C D w → (m.held u w).1 = a
/-- The laws, of the interpreter, for the module whose names are in `g` and whose `def`s have their codes in `F`. -/
abbrev Notes (K : Tools) (F : List Code) (g bu : U) (C : Desk → World → Prop) : Prop := Any.Notes K (bench g bu) (Loads F g) C

/-- The name `n` finds `v`: in the module, or else among the built-in names. -/
def Tools.Finds (K : Tools) (I : Loading) (n : Nm) (v : Value) : Prop :=
  n.h = hashOf (key n) ∧ callable v = true ∧ (I.names n.s = some v ∨ (I.names n.s = some .unbound ∧ K.names n = some v))

/-- A read of which nothing is known: what follows does the same whatever it gave. -/
theorem does_seen {α β : Type} {P Q : World → Prop} {x : BaseIO α} {k : α → M β} {b : β} (keeps : Keeps P x) (each : ∀ a, Does P (k a) b Q) : Does P (liftM x >>= k) b Q := fun w pw =>
  does_bind (A := (· = w)) (B := P) (fun _ e => by subst e; exact ⟨_, view_lift x _, keeps _ pw⟩) (each (x w).val) w rfl

/-- The arguments of the alias that `X[v]` makes. -/
def argsOf (v : Value) : Array Value := match v.prim with | .tuple a => a | _ => #[v]
mutual
/-- **The annotations of which this speaks**, and how many aliases they make: a constant, a name, `X[Y]` and `X[Y, Z]` for a class `X` that is found by its name. `N`: what the names find. -/
inductive Note (K : Tools) (N : Nm → Value → Prop) : E → Nat → Prop where
  | const (v : Value) : Note K N (.const v) 0
  | name {n : Nm} {v : Value} (p : Nat) (is : N n v) : Note K N (.name n none p) 0
  | alias {n : Nm} {i : E} {r : U} {x : String × U} {k : Nat} (p q : Nat) (is : N n (.cls r)) (takes : K.takes r = some x) (item : Note K N i k) : Note K N (.sub p (.name n none q) i) (k + 1)
  | tuple {l : List E} {k : Nat} (items : NoteList K N l k) : Note K N (.tuple l.toArray) k
inductive NoteList (K : Tools) (N : Nm → Value → Prop) : List E → Nat → Prop where
  | nil : NoteList K N [] 0
  | cons {e : E} {l : List E} {j k : Nat} (one : Note K N e j) (rest : NoteList K N l k) : NoteList K N (e :: l) (j + k)
end
mutual
/-- **What an annotation has given**: for `X[Y]` an instance of `types.GenericAlias` whose cell holds `X` and what `Y` has given. `T`: what the cells of the aliases hold. -/
inductive Worth (N : Nm → Value → Prop) (T : U → Option Alias) : E → Value → Prop where
  | const (v : Value) : Worth N T (.const v) v
  | name {n : Nm} {v : Value} (p : Nat) (is : N n v) : Worth N T (.name n none p) v
  | alias {n : Nm} {i : E} {r u a : U} {v : Value} (p q : Nat) (is : N n (.cls r)) (item : Worth N T i v) (cell : T u = some { origin := .cls r, args := argsOf v }) : Worth N T (.sub p (.name n none q) i) (.obj aliasT a (.opq u))
  | tuple {l : List E} {vs : List Value} (items : WorthList N T l vs) : Worth N T (.tuple l.toArray) (.tuple vs.toArray)
inductive WorthList (N : Nm → Value → Prop) (T : U → Option Alias) : List E → List Value → Prop where
  | nil : WorthList N T [] []
  | cons {e : E} {l : List E} {v : Value} {vs : List Value} (one : Worth N T e v) (rest : WorthList N T l vs) : WorthList N T (e :: l) (v :: vs)
end

/-- What was made stays: each cell of an alias that is told holds what it held. -/
def Larger (T T' : U → Option Alias) : Prop := ∀ u a, T u = some a → T' u = some a
theorem Larger.trans {T T' T'' : U → Option Alias} (a : Larger T T') (b : Larger T' T'') : Larger T T'' := fun u x h => b u x (a u x h)
open Classical in
theorem Desk.alias_grows (D : Desk) {u : U} (new : D.aliases u = none) (a : Alias) : Larger D.aliases (D.alias u a).aliases := fun v x h => by
  show (if v = u then _ else D.aliases v) = _
  rw [ite_eq_right (by rintro rfl; rw [new] at h; cases h)]; exact h
mutual
theorem Worth.grows {N : Nm → Value → Prop} {T T' : U → Option Alias} (g : Larger T T') : ∀ {e : E} {v : Value}, Worth N T e v → Worth N T' e v
  | _, _, .const v => .const v
  | _, _, .name p is => .name p is
  | _, _, .alias p q is item cell => .alias p q is (item.grows g) (g _ _ cell)
  | _, _, .tuple items => .tuple (items.grows g)
theorem WorthList.grows {N : Nm → Value → Prop} {T T' : U → Option Alias} (g : Larger T T') : ∀ {l : List E} {vs : List Value}, WorthList N T l vs → WorthList N T' l vs
  | _, _, .nil => .nil
  | _, _, .cons one rest => .cons (one.grows g) (rest.grows g)
end

section
variable {K : Tools} (right : K.Right) {g : U} {C : Desk → World → Prop} {F : List Code} {fr : Frame} {b : Value} (H : Notes K F g fr.builtins C) (top : Topmost fr g b) {D : Desk}
include H top
/-- **A name at the top of a module**: its dict, then the built-in names. -/
theorem does_name {n : Nm} {v : Value} (p : Nat) (f : K.Finds D.made n v) : Does (C D) (eval fr (.name n none p)) v (C D) := by
  obtain ⟨hash, is, found⟩ := f
  have L : Loads F g fun I => C ⟨D.left, I, D.aliases⟩ := H.loads _ _
  have asks {x : Value} (h : D.made.names n.s = some x) : Does (C D) (liftM (dictStr g n.h n.s) : M Value) x (C D) := does_read (fun w c => L.ask_ D.made n x w hash h c) (L.ask_keeps D.made n)
  have built (k : K.names n = some v) : Does (C D) (liftM (dictStr fr.builtins n.h n.s) : M Value) v (C D) := does_read (fun w c => H.built_ D n v w k c) (H.built_keeps D n)
  -- `oddSeen` may be true: some code before had something else than a plain dict among its names, as a class `X[T]` of `typing` does
  have odd : Does (C D) (oddGet g n.s) .unbound (C D) := by
    unfold oddGet; exact does_bind (does_read (H.odd_ D) (H.odd_keeps D)) (does_pure _)
  have low : Does (C D) (lookupName fr n p) v (C D) := by
    unfold lookupName
    rw [top.globals]
    rcases found with h | ⟨h, k⟩
    · refine does_bind (asks h) ?_
      cases v <;> first | exact does_pure _ | cases is
    · refine does_bind (asks h) (does_bind (built k) ?_)
      cases v <;> first | exact does_pure _ | cases is
  rw [eval.eq_1, evalB.eq_def]; simp only
  rw [evalRare.eq_def]; simp only [top.obj]
  cases e : fr.ns with
  | none => simpa using low
  | some ns =>
    have : ns = g := by have := top.into; rw [e] at this; exact this
    subst this
    rcases found with h | ⟨h, k⟩
    · refine does_bind (asks h) ?_
      cases v <;> first | exact does_pure _ | cases is
    · refine does_bind (asks h) ?_
      simp only [pure_bind]
      refine does_seen (get_keeps _ _) fun seen => ?_
      cases seen with
      | false => simpa using low
      | true =>
        simp only [↓reduceIte]
        refine does_bind odd ?_
        simpa using low
omit top in
include right in
/-- **`X[v]`, for a class of the interpreter, ends**: a new instance of `types.GenericAlias`, whose cell is none of those that were made before, and holds `X` and `v`. One object is counted. -/
theorem makes_alias {r u : U} {tag : String} (takes : K.takes r = some (tag, u)) (more : 0 < D.left) (v : Value) {w : World} (h : C D w) :
    ∃ a c t, view (getitem (.cls r) v) w = .ok (.obj aliasT a (.opq c)) t ∧ D.aliases c = none ∧ C (D.alias c { origin := .cls r, args := argsOf v }).less t := by
  have kind (n : Nm) (is : n = itemNm ∨ n = classItemNm) : Does (C D) (liftM (lookupMro typeT n) : M (Option Value)) none (C D) := does_read (fun w c => H.kind_ D n w is c) (H.kind_keeps D n)
  have type_ : Does (C D) (liftM (typeOfM (.cls r)) : M Value) typeT (C D) := by
    refine does_read (fun w c => ?_) fun w c => ?_
    all_goals have q : (rdCls r w).val.mcls = .unbound := H.plain_ D r _ w takes c
    · show ((match (rdCls r w).val.mcls with | .unbound => pure typeT | m => pure m : BaseIO Value) _).val = _
      rw [q]; rfl
    · show C D ((match (rdCls r w).val.mcls with | .unbound => pure typeT | m => pure m : BaseIO Value) (rdCls r w).state).state
      rw [q]; exact get_keeps (r.ref ClassData) (C D) w c
  have none_ : Does (C D) (special (.cls r) itemNm) none (C D) := by
    unfold special
    exact does_bind type_ (does_bind (kind _ (.inl rfl)) (does_pure _))
  have own : Does (C D) (liftM (lookupMro (.cls r) classItemNm) : M (Option Value)) (some (.bi tag 3 u)) (C D) := does_read (fun w c => H.own_ D r tag u w takes c) (H.own_keeps D r)
  have look : Does (C D) (objAttr (.cls r) classItemNm) (some (.meth (.cls r) (.bi tag 3 u))) (C D) := by
    unfold objAttr clsAttr
    exact does_bind type_ (does_bind (kind _ (.inr rfl)) (does_bind own (does_pure _)))
  have found : Does (C D) (tryAttr (.cls r) classItemNm) (some (.meth (.cls r) (.bi tag 3 u))) (C D) := by
    intro w h
    obtain ⟨t, run, ct⟩ := look w h
    obtain ⟨d, is, built, own'⟩ := H.type_ D w h
    refine ⟨t, ?_, ct⟩
    have run' : view (α := Option Value) (getattr? (.cls r) classItemNm) w = .ok (some (.meth (.cls r) (.bi tag 3 u))) t := (seek_look (H.plain_ D r _ w takes h) is built own').trans run
    unfold tryAttr
    rw [view_bind]
    erw [view_tryCatch]
    simp only [view_bind, run', End.next]
    rfl
  have calls : ∀ w, C D w → ∃ t, C D t ∧ view (call (.meth (.cls r) (.bi tag 3 u)) #[v]) w = view (mkAlias (.cls r) v) t := by
    intro w h
    have h2 := H.low_keeps D _ h
    have h3 : C D (after (rdFn u) (after stackLow w)) := get_keeps (u.ref NFn) (C D) _ h2
    have h4 : C D (after aliasHook.get (after (rdFn u) (after stackLow w))) := get_keeps aliasHook (C D) _ h3
    refine ⟨_, h4, ?_⟩
    have low : (stackLow w).val = false := H.low_ D w h
    have gives : ToAlias (rdFn u (after stackLow w)).val := H.hands_ D r _ _ takes h2
    have hook : (aliasHook.get (after (rdFn u) (after stackLow w))).val = fun o a => mkAlias o a := H.hook_ D _ h3
    unfold call callKw
    simp only [view_bind, view_lift, End.next, low, Bool.false_eq_true, ↓reduceIte, consArr_eq]
    show view ((rdFn u (after stackLow w)).val.fn #[.cls r, v] #[]) (after (rdFn u) (after stackLow w)) = _
    rw [gives]
    simp only [view_bind, view_lift, End.next, hook]
  have makes : ∀ w, C D w → ∃ a c t, view (mkAlias (.cls r) v) w = .ok (.obj aliasT a (.opq c)) t ∧ D.aliases c = none ∧ C (D.alias c { origin := .cls r, args := argsOf v }).less t := by
    intro w h
    have new := H.new_ D { origin := .cls r, args := argsOf v } w h
    have h1 := H.made_ D { origin := .cls r, args := argsOf v } w h
    have h2 := H.tick_ (D.alias _ _) _ more (get_keeps (K.cls.ref ClassData) (C _) _ h1)
    have h3 := H.dict_keeps _ (let q := (rdCls K.cls (after (Gc.tick 0) (after (rdCls K.cls) (after (mkU ({ origin := .cls r, args := argsOf v } : Alias)) w)))).val.keys; if q.ks.isEmpty then q else q.like q.ks.size) _ (get_keeps (K.cls.ref ClassData) (C _) _ h2)
    have ends : (rdCls K.cls (after (mkU ({ origin := .cls r, args := argsOf v } : Alias)) w)).val.hasDel = false := H.ends_ _ _ h1
    have run : view (mkAlias (.cls r) v) w = .ok (.obj aliasT (newAttrsOf K.cls (after (rdCls K.cls) (after (mkU ({ origin := .cls r, args := argsOf v } : Alias)) w))).val (.opq (mkU ({ origin := .cls r, args := argsOf v } : Alias) w).val))
        (newAttrsOf K.cls (after (rdCls K.cls) (after (mkU ({ origin := .cls r, args := argsOf v } : Alias)) w))).state := by
      unfold mkAlias mkInst
      show view (do newObj aliasT (.opq (← liftM (mkU ({ origin := .cls r, args := argsOf v } : Alias))))) w = _
      unfold newObj
      rw [right.cls_]
      simp only [view_bind, view_lift, End.next, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ends]
      exact view_pure ..
    exact ⟨_, _, _, run, new, h3⟩
  obtain ⟨t1, one, h1⟩ := none_ w h
  obtain ⟨t2, two, h2⟩ := found t1 h1
  obtain ⟨t3, h3, three⟩ := calls t2 h2
  obtain ⟨a, c, t, run, new, last⟩ := makes t3 h3
  refine ⟨a, c, t, ?_, new, last⟩
  have one : view (special (.cls r) "__getitem__") w = .ok none t1 := one
  have two : view (tryAttr (.cls r) "__class_getitem__") t1 = .ok (some (.meth (.cls r) (.bi tag 3 u))) t2 := two
  rw [getitem.eq_def]
  simp only [view_bind, one, two, End.next, right.apart r _ takes, Bool.false_eq_true, ↓reduceIte, three, run, pure_bind]

omit H top in
/-- An annotation is no variable that is read in place. -/
theorem quick_note {N : Nm → Value → Prop} {e : E} {k : Nat} (n : Note K N e k) : quick evalB fr e = eval fr e := by
  rw [eval.eq_1]; cases n <;> first | rfl | (rw [evalB.eq_def]; rfl)
omit H top in
/-- A loop that gives each item to `f`, and pushes what it gives. -/
theorem push_all {α : Type} (f : α → M Value) (l : List α) (a : Array Value) (step : α → Array Value → M (ForInStep (Array Value))) (is : ∀ e ∈ l, ∀ a, step e a = do let v ← f e; return .yield (a.push v)) :
    (forIn l a step : M (Array Value)) = do let vs ← l.mapM f; return a ++ vs.toArray := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    rw [List.forIn_cons, is e List.mem_cons_self]
    simp only [bind_assoc, pure_bind, List.mapM_cons]
    congr 1; funext v
    rw [ih _ fun x m => is x (List.mem_cons_of_mem _ m)]
    simp
omit H top in
theorem NoteList.each {N : Nm → Value → Prop} : ∀ {l : List E} {k : Nat}, NoteList K N l k → ∀ e ∈ l, ∃ k, Note K N e k
  | _, _, .cons one rest, e, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, one⟩
    · exact rest.each e m
omit H top in
theorem star_notes {N : Nm → Value → Prop} {l : List E} {k : Nat} (n : NoteList K N l k) : evalStar fr l.toArray = do let vs ← l.mapM (eval fr); return vs.toArray := by
  rw [evalStar.eq_1]
  simp only [List.forIn_toArray]
  rw [push_all (eval fr)]
  · simp
  · intro e m a
    obtain ⟨_, n⟩ := n.each e m
    cases n <;> rfl
/-- What one annotation, or some, leave: `k` objects less, and cells of aliases more. -/
def Behind (C : Desk → World → Prop) (D : Desk) (k : Nat) (is : (U → Option Alias) → Prop) (t : World) : Prop := ∃ T, Larger D.aliases T ∧ C { D with left := D.left - k, aliases := T } t ∧ is T

include right in
mutual
/-- **An annotation ends**, with what `Worth` says, if there is room for the aliases that it makes. -/
theorem note_ends {N : Nm → Value → Prop} : ∀ {e : E} {k : Nat}, Note K N e k → ∀ (D : Desk) (w : World), (∀ n v, N n v → K.Finds D.made n v) → k ≤ D.left → C D w →
    ∃ v t, view (eval fr e) w = .ok v t ∧ Behind C D k (Worth N · e v) t
  | _, _, .const v, D, w, _, _, h => ⟨v, w, by rw [eval.eq_1, evalB.eq_def]; exact view_pure .., D.aliases, fun _ _ h => h, h, .const v⟩
  | _, _, .name p is, D, w, finds, _, h => by
    obtain ⟨t, run, h1⟩ := does_name H top p (finds _ _ is) w h
    exact ⟨_, t, run, D.aliases, fun _ _ h => h, h1, .name p is⟩
  | _, _, .alias (k := k) (r := r) (x := x) (i := i) (n := n) p q is takes item, D, w, finds, room, h => by
    obtain ⟨t1, one, h1⟩ := does_name H top q (finds _ _ is) w h
    obtain ⟨v, t2, two, T, larger, h2, worth⟩ := note_ends item D t1 finds (by omega) h1
    have h3 := (H.loads _ _).pos_keeps _ p t2 h2
    obtain ⟨a, c, t, run, new, last⟩ := makes_alias right H (tag := x.1) (u := x.2) takes (by show 0 < D.left - k; omega) v h3
    refine ⟨.obj aliasT a (.opq c), t, ?_, _, larger.trans (Desk.alias_grows _ new _), last, .alias p q is (worth.grows (Desk.alias_grows _ new _)) ?_⟩
    · have one : view (quick evalB fr (.name n none q)) w = .ok (.cls r) t1 := by rw [quick_note (K := K) (.name q is)]; exact one
      rw [← quick_note item] at two
      rw [eval.eq_1, evalB.eq_def]
      simp only [view_bind, one, two, End.next]
      have go : view (α := Value) (do setPos p; getitem (.cls r) v) t2 = .ok (.obj aliasT a (.opq c)) t := by simp only [view_bind, view_lift, End.next]; exact run
      cases v <;> simp only [view_pure, End.next, view_bind] at go ⊢ <;> first | exact go | (split <;> simpa only [view_pure, End.next, view_bind] using go)
    · simp [Desk.alias]
  | _, _, .tuple items, D, w, finds, room, h => by
    obtain ⟨vs, t, run, T, larger, h1, worth⟩ := notes_end items D w finds room h
    refine ⟨_, t, ?_, T, larger, h1, .tuple worth⟩
    rw [eval.eq_1, evalB.eq_def]
    simp only [star_notes items, view_bind, run, End.next, view_pure]
theorem notes_end {N : Nm → Value → Prop} : ∀ {l : List E} {k : Nat}, NoteList K N l k → ∀ (D : Desk) (w : World), (∀ n v, N n v → K.Finds D.made n v) → k ≤ D.left → C D w →
    ∃ vs t, view (l.mapM (eval fr)) w = .ok vs t ∧ Behind C D k (WorthList N · l vs) t
  | _, _, .nil, D, w, _, _, h => ⟨[], w, view_pure .., D.aliases, fun _ _ h => h, h, .nil⟩
  | _, _, .cons (j := j) (k := k) one rest, D, w, finds, room, h => by
    obtain ⟨v, t1, run1, T, larger, h1, worth⟩ := note_ends one D w finds (by omega) h
    obtain ⟨vs, t, run, T', larger', h2, worth'⟩ := notes_end rest { D with left := D.left - j, aliases := T } t1 finds (by show k ≤ D.left - j; omega) h1
    refine ⟨v :: vs, t, ?_, T', larger.trans larger', ?_, .cons (worth.grows larger') worth'⟩
    · simp only [List.mapM_cons, view_bind, run1, run, End.next, view_pure]
    · have e : D.left - (j + k) = D.left - j - k := by omega
      rw [e]; exact h2
end
end

/-- The pairs that a function keeps of its annotations: each name, then what is written for it. -/
def paired (names : List String) (vs : List Value) : List Value := (names.zip vs).flatMap fun (n, v) => [mkText n, v]
/-- A `def` with annotations of which `Note` speaks, or without any; they make `k` aliases. -/
structure Header.Noted (K : Tools) (N : Nm → Value → Prop) (d : Header) (k : Nat) : Prop extends d.Bare where
  note : (d.note = none ∧ k = 0) ∨ ∃ l : List (String × E), d.note = some (.annDict l.toArray) ∧ NoteList K N (l.map (·.2)) k
/-- What the function keeps of them. -/
def Header.Holds (N : Nm → Value → Prop) (T : U → Option Alias) (d : Header) (an : Value) : Prop :=
  (d.note = none ∧ an = .none) ∨ ∃ (l : List (String × E)) (vs : List Value), d.note = some (.annDict l.toArray) ∧ WorthList N T (l.map (·.2)) vs ∧ an = .tuple (paired (l.map (·.1)) vs).toArray
theorem Header.Holds.grows {N : Nm → Value → Prop} {T T' : U → Option Alias} (g : Larger T T') {d : Header} {an : Value} (h : d.Holds N T an) : d.Holds N T' an := by
  rcases h with h | ⟨l, vs, e, w, is⟩
  · exact .inl h
  · exact .inr ⟨l, vs, e, w.grows g, is⟩

theorem pairs_all (fr : Frame) (l : List (String × E)) (a : Array Value) (step : String × E → Array Value → M (ForInStep (Array Value))) (is : ∀ e ∈ l, ∀ a, step e a = do let v ← eval fr e.2; return .yield ((a.push (mkText e.1)).push v)) :
    (forIn l a step : M (Array Value)) = do let vs ← (l.map (·.2)).mapM (eval fr); return a ++ (paired (l.map (·.1)) vs).toArray := by
  induction l generalizing a with
  | nil => simp [paired]
  | cons e l ih =>
    rw [List.forIn_cons, is e List.mem_cons_self]
    simp only [bind_assoc, pure_bind, List.map_cons, List.mapM_cons]
    congr 1; funext v
    rw [ih _ fun x m => is x (List.mem_cons_of_mem _ m)]
    simp [paired]

section
variable {K : Tools} (right : K.Right) {g : U} {C : Desk → World → Prop} {F : List Code} {fr : Frame} {b : Value} (H : Notes K F g fr.builtins C) (top : Topmost fr g b) {N : Nm → Value → Prop}
include right H top
theorem header_ends {d : Header} {k : Nat} (n : d.Noted K N k) (D : Desk) (w : World) (finds : ∀ n v, N n v → K.Finds D.made n v) (room : k ≤ D.left) (h : C D w) :
    ∃ an t, view (d.notes fr) w = .ok an t ∧ Behind C D k (d.Holds N · an) t := by
  unfold Header.notes
  rcases n.note with ⟨e, rfl⟩ | ⟨l, e, list⟩
  · exact ⟨.none, w, by rw [e]; exact view_pure .., D.aliases, fun _ _ h => h, h, .inl ⟨e, rfl⟩⟩
  · obtain ⟨vs, t, run, T, larger, h1, worth⟩ := notes_end right H top list D w finds room h
    refine ⟨_, t, ?_, T, larger, h1, .inr ⟨l, vs, e, worth, rfl⟩⟩
    rw [e]
    simp only
    rw [eval.eq_1, evalB.eq_def]; simp only
    rw [evalRare.eq_def]
    simp only [List.forIn_toArray]
    rw [pairs_all fr l _ _ ?_]
    · simp only [view_bind, run, End.next, view_pure]; simp
    · intro e m a
      obtain ⟨_, n⟩ := list.each _ (List.mem_map_of_mem m)
      obtain ⟨s, e⟩ := e
      cases n <;> simp

/-- `l'`: the `def`s of `l`, each with what its annotations have given. -/
inductive Given (N : Nm → Value → Prop) (T : U → Option Alias) : List (Header × Nat) → List (Header × Nat) → Prop where
  | nil : Given N T [] []
  | cons {d : Header} {p : Nat} {an : Value} {l l' : List (Header × Nat)} (one : d.Holds N T an) (rest : Given N T l l') : Given N T ((d, p) :: l) (({ d with an }, p) :: l')
omit right H top in
theorem Given.names {T : U → Option Alias} {l l' : List (Header × Nat)} (h : Given N T l l') : l'.map (·.1.name.s) = l.map (·.1.name.s) := by
  induction h with | nil => rfl | cons _ _ ih => simp [ih]
omit right H top in
theorem Given.at_ {T : U → Option Alias} {l l' : List (Header × Nat)} (h : Given N T l l') : ∀ d ∈ l, ∃ an, d.1.Holds N T an ∧ ({ d.1 with an }, d.2) ∈ l' := by
  induction h with
  | nil => intro d m; cases m
  | cons one _ ih =>
    intro x m
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, one, List.mem_cons_self⟩
    · obtain ⟨an, a, b⟩ := ih x m; exact ⟨an, a, List.mem_cons_of_mem _ b⟩

/-- **The import of a module of `def`s with annotations ends.** `cost d`: how many aliases `d` makes; the import has room for them all. No `def` takes a name that an annotation reads. -/
theorem noted_ends (susp : Bool) (all : List (Header × Nat)) (cost : Header → Nat) : ∀ (l : List (Header × Nat)) (i : Nat), all.drop i = l → ∀ (D : Desk), D.made.names builtinsNm.s = some b → (∀ n v, N n v → K.Finds D.made n v) →
    (∀ d ∈ l, d.1.Noted K N (cost d.1) ∧ D.made.names d.1.name.s = some .unbound ∧ d.1.name.s ≠ builtinsNm.s ∧ ∀ n v, N n v → d.1.name.s ≠ n.s) → (l.map (·.1.name.s)).Nodup → (∀ d ∈ l, d.1.code ∈ F) → (l.map (cost ·.1)).sum ≤ D.left → ∀ w, C D w →
    ∃ l' J T t, view (bodyFrom fr (Header.block all susp) i) w = .ok .none t ∧ Left fr l' D.made J ∧ Given N T l l' ∧ Larger D.aliases T ∧ C ⟨D.left - (l.map (cost ·.1)).sum, J, T⟩ t
  | [], i, at_, D, _, _, _, _, _, _, w, h => by
    refine ⟨[], D.made, D.aliases, w, ?_, .nil _, .nil, fun _ _ h => h, h⟩
    have : all.length ≤ i := List.drop_eq_nil_iff.1 at_
    rw [Header.block, bodyFrom.eq_1]
    simp only [List.size_toArray, List.length_map, dite_eq_right (show ¬i < all.length by omega), view_pure]
  | (d, p) :: l, i, at_, D, is, finds, plain, once, known, room, w, h => by
    have lt : i < all.length := Nat.lt_of_not_le fun le => by rw [List.drop_eq_nil_of_le le] at at_; cases at_
    rw [List.drop_eq_getElem_cons lt] at at_
    obtain ⟨this, rest⟩ := List.cons.inj at_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at once
    simp only [List.map_cons, List.sum_cons] at room ⊢
    obtain ⟨noted, new_, other, apart⟩ := plain _ List.mem_cons_self
    have L := H.loads D.left D.aliases
    have q : (attending w).val = false := L.quiet D.made w h
    have h1 := L.pos_keeps D.made (all.map (·.2)).toArray[i]! _ (L.quiet_keeps D.made w h)
    obtain ⟨an, t0, given, T, larger, h2, worth⟩ := header_ends right H top noted D _ finds (Nat.le_trans (Nat.le_add_right _ _) room) h1
    obtain ⟨r, a, t, run, new, h3⟩ := def_ends_noted (H.loads (D.left - cost d) T) top is (d := { d with an }) ⟨noted.hash, noted.kw, noted.ns, noted.caps⟩ (known _ List.mem_cons_self) new_ given h2
    obtain ⟨l', J, T', u, go, left, all_, larger', last⟩ := noted_ends susp all cost l (i + 1) rest ⟨D.left - cost d, (D.made.func r (Header.data { d with an } fr a)).name d.name.s (.func r), T⟩
      (by show (if _ = _ then _ else D.made.names _) = _; rw [ite_eq_right fun e => other e.symm]; exact is)
      (fun n v m => by
        obtain ⟨hash, ok, found⟩ := finds n v m
        refine ⟨hash, ok, ?_⟩
        have : ((D.made.func r (Header.data { d with an } fr a)).name d.name.s (.func r)).names n.s = D.made.names n.s := by
          show (if _ = _ then _ else D.made.names _) = _; rw [ite_eq_right fun e => apart n v m e.symm]
        simp only [this]; exact found)
      (fun x m => by
        obtain ⟨p1, p2, p3, p4⟩ := plain x (List.mem_cons_of_mem _ m)
        refine ⟨p1, ?_, p3, p4⟩
        show (if _ = _ then _ else D.made.names _) = _
        rw [ite_eq_right fun e => once.1 x m e]; exact p2) once.2 (fun x m => known x (List.mem_cons_of_mem _ m)) (by show _ ≤ D.left - cost d; omega) t h3
    refine ⟨({ d with an }, p) :: l', J, T', u, ?_, .cons new left, .cons (worth.grows larger') all_, larger.trans larger', ?_⟩
    · rw [Header.block] at go ⊢
      rw [bodyFrom.eq_1]
      simp only [List.size_toArray, List.length_map, dite_eq_left lt, List.getElem_toArray, List.getElem_map, this]
      simp only [view_bind, view_lift, End.next, q, Bool.false_eq_true, ↓reduceIte]
      have run : view (execB fr d.stmt) (setPos (all.map (·.2)).toArray[i]! (attending w).state).state = .ok .next t := run
      simp only [Header.stmt] at run go ⊢
      simp only [view_bind, run, End.next]
      exact go
    · have e : D.left - (cost d + (l.map (cost ·.1)).sum) = D.left - cost d - (l.map (cost ·.1)).sum := by omega
      rw [e]; exact last

/-- **From the text to the cells, with annotations**: the import ends by `None`; each name finds a function; its cell holds the code of the `def`, its defaults, the names of the module, the built-in names, and for annotations what `Holds` says of the text; and the cell of each alias that is
spoken of there holds its class and its arguments. -/
theorem noted_holds (susp : Bool) {l : List (Header × Nat)} (cost : Header → Nat) {D : Desk} (is : D.made.names builtinsNm.s = some b) (finds : ∀ n v, N n v → K.Finds D.made n v)
    (plain : ∀ d ∈ l, d.1.Noted K N (cost d.1) ∧ D.made.names d.1.name.s = some .unbound ∧ d.1.name.s ≠ builtinsNm.s ∧ ∀ n v, N n v → d.1.name.s ≠ n.s) (once : (l.map (·.1.name.s)).Nodup) (known : ∀ d ∈ l, d.1.code ∈ F) (room : (l.map (cost ·.1)).sum ≤ D.left)
    {w : World} (h : C D w) :
    ∃ T t, view (bodyFrom fr (Header.block l susp) 0) w = .ok .none t ∧ (∀ d ∈ l, ∃ r a an, (dictStr g d.1.name.h d.1.name.s t).val = .func r ∧ (rdFunc r t).val = Header.data { d.1 with an } fr a ∧ d.1.Holds N T an) ∧
      ∀ u x, T u = some x → ((u.ref Alias).get t).val = x := by
  obtain ⟨l', J, T, t, run, left, all, _, last⟩ := noted_ends right H top susp l cost l 0 rfl D is finds plain once known room w h
  have L := H.loads (D.left - (l.map (cost ·.1)).sum) T
  refine ⟨T, t, run, fun d m => ?_, fun u x k => H.held_ _ u x t k last⟩
  obtain ⟨an, kept, m'⟩ := all.at_ d m
  obtain ⟨r, a, name, func⟩ := left.found (all.names ▸ once) _ m'
  exact ⟨r, a, an, L.ask_ J d.1.name _ t (plain d m).1.hash name last, L.holds J r _ t func last, kept⟩
end

/-- The function that `regClass` makes for one argument is such a one: it counts, then gives both. -/
theorem taking_to_alias (c : Value) (name : String) (w : World) : ToAlias { fn := (taking c name 1 1 (fun a _ => do (← aliasHook.get) a[0]! a[1]!) w).val, owner := c } := fun _ _ => rfl

/-- **An alias that costs nothing is refused**: if the count of an object left what is told as it is, no world would be told of, for the interpreter looks up some day (`never_quiet`). -/
theorem free_alias_refused {W : Type} (attending : W → Bool) (tick : W → W) (due : ∀ w, ∃ n, attending (Nat.repeat tick n w) = true) (C : Desk → W → Prop) (quiet : ∀ D w, C D w → attending w = false) (free : ∀ D, Stays (C D) tick) (D : Desk) (w : W) : ¬C D w :=
  never_quiet attending tick due (C D) (quiet D) (free D) w
/-- **The law that names the new cell is refused**: `list[int]` written twice makes two objects, so no `r` is the cell of every alias. -/
theorem one_alias_refused {W : Type} (new : Alias → Step W U) (C : Desk → W → Prop) (new_ : ∀ D a w, C D w → D.aliases (new a w).1 = none) (made_ : ∀ D a w, C D w → C (D.alias (new a w).1 a) (new a w).2)
    (r : U) (one : ∀ D a w, C D w → (new a w).1 = r) (D : Desk) (w : W) : ¬C D w := fun h => by
  let a : Alias := { origin := .none, args := #[] }
  have h1 := made_ D a w h
  have again := new_ _ a _ h1
  rw [one _ a _ h1, one D a w h] at again
  simp [Desk.alias] at again

namespace Model
/-- A memory with functions, aliases, one dict of names, and a count of the objects: at the 1024th one the interpreter looks up. -/
structure Room (F : List Code) extends Shelf F where
  aliases : U → Option Alias
  ticks : Nat
/-- A class whose metaclass is `type`, without finalizer. -/
noncomputable def plainClass : ClassData := { (Classical.choice inferInstance : ClassData) with mcls := .unbound, hasDel := false, builtin := true, hasGetattribute := false }
/-- The steps of `X[Y]` on that machine, which takes its cells in turn from `cells`. -/
noncomputable def roomBench (K : Tools) {F : List Code} (cells : Nat → U) : Bench (Room F) where
  odd w := (.unbound, w)
  built n w := ((K.names n).getD .unbound, w)
  rdCls _ w := (plainClass, w)
  kind _ w := (none, w)
  own r w := ((K.takes r).map fun x => .bi x.1 3 x.2, w)
  type w := (some plainClass, w)
  low w := (false, w)
  rdFn _ w := ({ fn := fun a _ => do (← aliasHook.get) a[0]! a[1]!, owner := .none }, w)
  hook w := (fun o a => mkAlias o a, w)
  tick w := { w with ticks := w.ticks + 1 }
  dict _ w := (cells w.made, { w with made := w.made + 1 })
  new a w := (cells w.made, { w with aliases := (open Classical in fun u => if u = cells w.made then some a else w.aliases u), made := w.made + 1 })
  held u w := ((w.aliases u).getD (Classical.choice inferInstance), w)
/-- What is told of that memory, which has not looked up yet. -/
def Room.Tells {F : List Code} (cells : Nat → U) (D : Desk) (w : Room F) : Prop :=
  w.funcs = D.made.funcs ∧ w.names = D.made.names ∧ w.aliases = D.aliases ∧ (∀ u, w.funcs u ≠ none ∨ w.aliases u ≠ none → ∃ i, i < w.made ∧ u = cells i) ∧ D.left + w.ticks < 1024
open Classical in
/-- **The laws of `Notes` hold together**, those of `Loads` with them, whatever the tools are; and they hold of a module that has no function yet, whatever its dict has by its names (`__builtins__`, `__name__`), with room for 1023 objects, no more: at the next one that machine looks up. -/
theorem notes (K : Tools) (F : List Code) (cells : Nat → U) (apart : ∀ i j, cells i = cells j → i = j) :
    Any.Notes K (roomBench K cells) (Any.Loads (fun w => (decide (1024 ≤ w.ticks), w)) (fun _ w => w) (fun n w => ((w.names n.s).getD .unbound, w)) (fun w => (cells w.made, { w with made := w.made + 1 }))
      (fun fd w => (cells w.made, { w with kept := fun u => if u = cells w.made then Stored.of F fd else w.kept u, made := w.made + 1 }))
      (fun n v w => some { w with names := fun m => if m = n.s then some v else w.names m }) (fun w => (false, w)) (fun w => (0, w)) (fun r w => ((w.funcs r).getD (Classical.choice inferInstance), w)) F) (Room.Tells cells) ∧
    ∀ names : String → Option Value, ∃ w : Room F, Room.Tells cells ⟨1023, ⟨fun _ => none, names⟩, fun _ => none⟩ w := by
  let C := Room.Tells (F := F) cells
  have old {D w u} (h : C D w) (is : w.funcs u ≠ none ∨ w.aliases u ≠ none) : ∃ i, i < w.made + 1 ∧ u = cells i := by obtain ⟨i, l, e⟩ := h.2.2.2.1 u is; exact ⟨i, by omega, e⟩
  have free {D w} (h : C D w) : w.funcs (cells w.made) = none ∧ w.aliases (cells w.made) = none := by
    constructor
    · refine Classical.byContradiction fun no => ?_
      obtain ⟨i, l, is⟩ := h.2.2.2.1 _ (.inl no); have := apart _ _ is; omega
    · refine Classical.byContradiction fun no => ?_
      obtain ⟨i, l, is⟩ := h.2.2.2.1 _ (.inr no); have := apart _ _ is; omega
  refine ⟨{
    loads := fun n T => { quiet := fun I w h => (by have := h.2.2.2.2; simp only [decide_eq_false_iff_not]; omega), quiet_keeps := fun _ _ h => h, pos_keeps := fun _ _ _ h => h, watched_ := fun _ _ _ => rfl, nobody := fun _ _ _ => rfl
                          blank_keeps := fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, fun _ => old h, h.2.2.2.2⟩, new_ := fun I fd w h => (by rw [← h.1]; exact (free h).1), made := ?_
                          holds := fun I r fd w is h => (by show (w.funcs r).getD _ = fd; rw [h.1, is]; rfl), ask_ := ?_, ask_keeps := fun _ _ _ h => h, write_ := ?_ }
    odd_ := fun _ _ _ => rfl, odd_keeps := fun _ _ h => h, built_ := fun D n v w k _ => (by simp [roomBench, k]), built_keeps := fun _ _ _ h => h, plain_ := fun _ _ _ _ _ _ => rfl, kind_ := fun _ _ _ _ _ => rfl, kind_keeps := fun _ _ _ h => h
    own_ := fun D r tag u w k _ => (by simp [roomBench, k]), own_keeps := fun _ _ _ h => h, type_ := fun _ _ _ => ⟨_, rfl, rfl, rfl⟩, low_ := fun _ _ _ => rfl, low_keeps := fun _ _ h => h, hands_ := fun _ _ _ _ _ _ _ _ => rfl
    hook_ := fun _ _ _ => rfl, ends_ := fun _ _ _ => rfl
    tick_ := fun D w more h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (by have := h.2.2.2.2; show D.left - 1 + (w.ticks + 1) < 1024; omega)⟩
    dict_keeps := fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, fun _ => old h, h.2.2.2.2⟩
    new_ := fun D a w h => (by rw [← h.2.2.1]; exact (free h).2), made_ := ?_
    held_ := fun D u a w is h => (by show (w.aliases u).getD _ = a; rw [h.2.2.1, is]; rfl) },
    fun names => ⟨{ kept := fun _ => none, names, made := 0, aliases := fun _ => none, ticks := 0 }, rfl, rfl, rfl, by simp [Shelf.funcs], by simp⟩⟩
  · intro I fd w known h
    have same := w.funcs_new (cells w.made) known
    refine ⟨?_, h.2.1, h.2.2.1, fun u is => ?_, h.2.2.2.2⟩
    · show (fun u => (if u = cells w.made then Stored.of F fd else w.kept u).map Stored.data) = _
      rw [same, h.1]; rfl
    · by_cases e : u = cells w.made
      · exact ⟨w.made, Nat.lt_succ_self _, e⟩
      · exact old h (by simpa [Shelf.funcs, e] using is)
  · intro I n v w _ is h
    show (w.names n.s).getD .unbound = v
    rw [h.2.1, is]; rfl
  · intro I n u v w _ _ _ _ h
    refine ⟨_, rfl, h.1, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    show (fun m => if m = n.s then some v else w.names m) = _
    rw [h.2.1]; rfl
  · intro D a w h
    refine ⟨h.1, h.2.1, ?_, fun u is => ?_, h.2.2.2.2⟩
    · show (fun u => if u = cells w.made then some a else w.aliases u) = _
      rw [h.2.2.1]; rfl
    · by_cases e : u = cells w.made
      · exact ⟨w.made, Nat.lt_succ_self _, e⟩
      · exact old h (by simpa [roomBench, Shelf.funcs, e] using is)
end Model
end LeanPython.VM.Kernel
