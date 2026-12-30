/- The laws of lists together: a new list, a write by an index, a list made shorter, a list held by its cell, `range`, a function in a variable, a host; one machine, the same worlds, and a module with a world to begin with.
Nothing of the program imports this file. `docs/kernel.md`. -/
import LeanPython.VM.KernelMethod
import LeanPython.VM.KernelRanged
import LeanPython.VM.KernelDisplay
set_option autoImplicit false
namespace LeanPython.VM.Kernel.Model
open Resume M

/-- **All the laws of lists hold together, of one machine and of the same worlds**: those of `Ground` (a new list among them), of a function that stands in a variable, of a host, of a write by an index, of a list made shorter, of `range`, and of a list held by its cell. -/
theorem lists_joint (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value) (c : U) (cd : ClassData) (new init : U) (n : Nat) (none_ : X.classes c = none) (spare : U) (free : X.records spare = none)
    {newD initD : NFn} (newR : X.records new = some newD) (initR : X.records init = some initD) (is : RangeRecords c cd newD initD) :
    Any.Ground (running X names ve args) (selling X names c cd new init n) (member X) (fun _ _ w => (false, w)) (fun _ => id) (idle X names ve args) X Right (light · = true) (Tells X names) ∧
    Any.Stands (running X names ve args) (fun r w => (((X.funcs r).map (·.code.self)).getD .unbound, w)) X (Tells X names) ∧
    Any.Hosts (running X names ve args) (waits spare) (begins X) (lodge spare) (fun w => (w.current, w)) X (Tells X names) ∧
    Any.Writes (running X names ve args) (puts X) X (Tells X names) ∧
    Any.Cuts (running X names ve args) (fun r w => (w.lists r, w)) (cuts X) X (Tells X names) ∧
    Any.Holds (running X names ve args) (fun _ w => w) (Tells X names) ∧
    Any.Ranged (selling X names c cd new init n) (idle X names ve args) X (Tells X names) c cd new init newD initD n :=
  have ⟨G, H, W, R, _⟩ := joint names apart X ve args c cd new init n none_ spare free newR initR is
  ⟨G, stands names X ve args, H, W, shortens names X ve args, holds names X ve args, R⟩

open Classical in
/-- **One module and one world for `line_call`, `store_call` and `last_call` together**, with all the laws of `lists_joint`: the three functions are there, `list` has its method `pop`, `IndexError` is a class whose instances may be made, the list `xs` holds the numbers `ns`,
and 1023 objects can be made. `names'`: the variables of `line`, of any number. Asked of constants that the kernel does not see into: `list` is a class, `object` is `object`, and the class of `range` is none of eight others. -/
theorem lists_world (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (args : Array Value) (object : Value) (isObj : isCls object objectT = true) (isList : listT = .cls (names 12))
    (others : ∀ t ∈ [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT], isCls (.cls (names 7)) t = false) (names' : List (String × Nat)) (ns : Array Int) (d : Nat) :
    ∃ (X : Facts) (c new init line store last err xs c' : U) (cd : ClassData) (newD initD : NFn) (pop : Nm) (fl fs fp : FuncData),
      X.funcs line = some fl ∧ Usual fl.code.info names'.length ∧ names'.length ≤ fl.code.info.slotNames.size ∧ fl.code.body = lineCode names' #[] false ∧
      X.funcs store = some fs ∧ Usual fs.code.info 3 ∧ 2 < fs.code.info.slotNames.size ∧ fs.code.body = storeCode 0 0 0 0 0 "xs" "i" "v" #[] false ∧
      X.funcs last = some fp ∧ Usual fp.code.info 1 ∧ 0 < fp.code.info.slotNames.size ∧ fp.code.body = lastCode pop 0 0 0 "xs" #[] false ∧
      pop.s = "pop" ∧ X.ListMethod pop popSig listPop (names 12) c' ∧ X.mild err ∧ d < X.limit ∧
      ∃ (m : Machine Store Frame U) (k : Shop Store) (b : Base Store) (put : U → Nat → Value → Store → Store) (A : Life → Store → Prop) (s : Stock) (w : Store),
        (∃ i learn share T Easy, Any.Ground m k i learn share b X T Easy A) ∧ (∃ code, Any.Stands m code X A) ∧ (∃ wait taken native current, Any.Hosts m wait taken native current X A) ∧ Any.Writes m put X A ∧
        (∃ read cut, Any.Cuts m read cut X A) ∧ (∃ hold, Any.Holds m hold A) ∧ (∃ n, Any.Ranged k b X A c cd new init newD initD n) ∧
        s.isList xs ∧ s.lists xs = ns.map .int ∧ s.left = 1023 ∧ Any.Told A s (fun _ => none) d w := by
  have ne {i j : Nat} (h : i ≠ j) : names i ≠ names j := fun e => h (apart i j e)
  let pop := Nm.plain "pop"
  let bL : Block := lineCode names' #[] false
  let bS : Block := storeCode 0 0 0 0 0 "xs" "i" "v" #[] false
  let bP : Block := lastCode pop 0 0 0 "xs" #[] false
  let newD : NFn := { fn := checkedNew rangeT Containers.rangeNew }
  let initD : NFn := { fn := fun _ _ => pure .none, owner := object }
  let cd : ClassData := { recorded (names 1) none with name := "range", builtin := true }
  let X : Facts := {
    funcs := fun u => if u = names 2 then some (func (names 0) (names 1) names'.length names'.length bL) else if u = names 3 then some (func (names 0) (names 1) 3 3 bS) else if u = names 4 then some (func (names 0) (names 1) 1 1 bP) else none
    names := fun _ _ => none
    records := fun u => if u = names 5 then some { fn := methodFn pop.s "list.pop" popSig listPop, owner := listT } else if u = names 8 then some newD else if u = names 9 then some initD else none
    classes := fun u => if u = names 12 then some { kind := 0, has := fun m => if m = pop then some (.bi pop.s 1 (names 5)) else none, new_ := names 1, init := names 1 } else none
    props := fun _ => none, limit := d + 1, mild := (· = names 10), tame := fun _ => False }
  have is : RangeRecords (names 7) cd newD initD := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, isObj, others, rfl⟩
  obtain ⟨G, St, H, Wr, Cu, Ho, Rg⟩ := lists_joint names apart X (names 10) args (names 7) cd (names 8) (names 9) 2 (by simp [X, ne]) (names 11) (by simp [X, ne]) (newD := newD) (initD := initD) (by simp [X, ne]) (by simp [X, ne]) is
  refine ⟨X, names 7, names 8, names 9, names 2, names 3, names 4, names 10, names 6, names 5, cd, newD, initD, pop, func (names 0) (names 1) names'.length names'.length bL, func (names 0) (names 1) 3 3 bS, func (names 0) (names 1) 1 1 bP,
    by simp only [X, ↓reduceIte], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [func, Code.info], rfl,
    by simp [X, ne], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [func, Code.info], rfl,
    by simp [X, ne], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [func, Code.info], rfl, rfl,
    ⟨isList, ⟨_, pop.s, by simp only [X, ↓reduceIte]; rfl, by simp⟩, ⟨_, pop.s, _, by simp only [X, ↓reduceIte]; rfl, by rw [isList]; simp [isCls], rfl⟩⟩, rfl, Nat.lt_succ_self d,
    _, _, _, _, _, ⟨Vars.of #[], fun _ => ns.map .int, fun _ => [], (· = names 6), fun _ => False, fun _ => none, 1023, .none⟩,
    { lists := fun _ => ns.map .int, cells := fun _ => .empty, held := fun _ => .none, vars := fun _ => Vars.of #[], made := 13, frames := 0, depth := d, pending := .none, handled := .none, excs := fun _ => none, ticks := 0, alert := false },
    ⟨_, _, _, _, _, G⟩, ⟨_, St⟩, ⟨_, _, _, _, H⟩, Wr, ⟨_, _, Cu⟩, ⟨_, Ho⟩, ⟨_, Rg⟩, rfl, rfl, rfl,
    ⟨fun _ => .empty, ⟨⟨⟨rfl, fun _ _ => rfl, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h), fun u h => h.elim (fun h => ⟨6, show 6 < 13 by omega, h⟩) (·.elim False.elim fun h => absurd rfl h), fun _ h => h.elim, fun _ _ h => nomatch h⟩,
      ⟨rfl, rfl, rfl, .inl rfl⟩, (· = names 6), fun _ => False, fun _ => False, ⟨fun u _ v m => ?_, fun _ h => h.elim, fun _ _ h => h.elim⟩, ⟨fun _ h => h, fun _ h => h, fun _ h => absurd rfl h⟩, fun u h => h.elim (fun h => ⟨6, show 6 < 13 by omega, h⟩) (·.elim False.elim False.elim),
      fun _ _ h => (nomatch h), fun _ h => h.elim, (fun _ h => nomatch h), nofun, nofun⟩, fun _ h => h.elim⟩⟩
  obtain ⟨n, _, rfl⟩ := Array.mem_map.1 m
  exact .small rfl
end LeanPython.VM.Kernel.Model
