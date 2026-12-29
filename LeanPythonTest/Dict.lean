/- The theorems of `KernelDict.lean`: what they ask of the interpreter, tried on dicts that it makes, then their axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelModel
set_option autoImplicit false

namespace DictTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def program := "asked = 0
class K:
    def __init__(self, h): self.h = h
    def __hash__(self): return self.h
    def __eq__(self, other):
        global asked
        asked += 1
        return True
"
private def withPython (act : U → M String) : BaseIO String := do
  hosted.set true
  hereIsMain
  config.set { argv := #[""] }
  let r ← (do
    start (← libPath)
    runSource program "t.py" none
    let some (.module d) := (← rdDict sysModules).getStr? "__main__" | return "no __main__"
    act d : M String).toBaseIO
  let r ← match r with
    | .ok s => pure s
    | .error e => match ← (formatExc.headline e).toBaseIO with | .ok m => pure m | .error _ => pure "exception"
  discard <| finish.toBaseIO
  return r

private def eq (a b : Value) : Bool := same a b
private def alike (l m : Pairs) : Bool := l.length == m.length && (l.zip m).all fun (a, b) => eq a.1 b.1 && eq a.2 b.2
private def isKeyError {α : Type} (x : M α) : M Bool := do
  match ← x.result with
  | .ok _ => return false
  | .error e => isExc e "KeyError"
/-- `Cols`, each part. -/
private def colsOk (d : Dict) : Bool := d.vals.size ≤ d.ks.size && d.live == (pairs d).length && d.vals.size ≤ 2 * d.live + 8 &&
  (List.range d.vals.size).all fun i => if !(d.vals[i]! matches .unbound) then true else match d.ks[i]! with
    | .int (.ofNat n) => n ≤ d.vals.size && (List.range n).all fun j => j < i || (d.vals[j]! matches .unbound)
    | _ => true
/-- What `Tables` and `Dicts` ask of, and what the theorems say of, the dict in `r`, for the key `k`. -/
private def lawsOk (r : U) (k : Value) : M Bool := do
  let d ← rdDict r
  let h := hashOf k
  let hash := (← hashV k) == h
  let fast := d.findFast h k
  let found := fast == Dict.unsure || fast == match place d k with | some i => i.toUSize | none => Dict.nowhere
  let find := (← Dict.findIn r h k eqv) == place d k
  let get := match (← dictGetR r k), look (pairs d) k with | some a, some b => eq a b | none, none => true | _, _ => false
  let fold := alike ((d.foldEntries (fun a e => a.push (e.k, e.v)) #[]).toList) (pairs d)
  return hash && found && find && get && fold

-- 40 dicts, 400 operations each on texts, long texts, texts beyond ASCII and integers of all sizes: after each one, the pairs are those that the theorems say, and so are the laws
/-- info: "wrong 0, erased places seen true, more than 8 keys true, hints true" -/
#guard_msgs in #eval withPython fun _ => do
  let keyAt (i : Nat) : Value := match i % 6 with
    | 0 => mkText s!"k{i}" | 1 => .int (i / 6) | 2 => .int (-(i / 6 : Nat) - 1) | 3 => mkText s!"é{i}" | 4 => .int (2 ^ 61 - 1 + i) | _ => mkText ("long " ++ String.ofList (List.replicate 120 'x') ++ s!"{i}")
  let mut wrong := 0
  let mut (erased, large, hints) := (false, false, false)
  let mut seed := 12345
  for run in [0:40] do
    let r ← mkU Dict.empty
    let o := Value.dict r
    let mut l : Pairs := []
    let many := if run % 2 == 0 then 12 else 60
    for step in [0:400] do
      seed := (seed * 1103515245 + 12345) % 2147483648
      let k := keyAt (seed / 65536 % many)
      let op := seed / 256 % 10
      if op < 5 then
        setitem o k (.int step)
        l := put l k (.int step)
      else if op < 8 then
        if (look l k).isSome then delitem o k; l := drop l k
        else if !(← isKeyError (delitem o k)) then wrong := wrong + 1
      else if op < 9 then
        -- `popitem(last=False)` of an `OrderedDict`: the places that say where to go on
        if let some (i, _) := (← rdDict r).first 0 then modDict r (·.dropFirst i); l := l.tail
      else
        match look l k with
        | some v => if !eq v (← getitem o k) then wrong := wrong + 1
        | none => if !(← isKeyError (getitem o k)) then wrong := wrong + 1
      let d ← rdDict r
      if !alike (pairs d) l || !colsOk d || !(← lawsOk r k) || (← contains o k) != (look l k).isSome then wrong := wrong + 1
      if !(← lenOne (fun _ _ => return .none) o) matches .int _ then wrong := wrong + 1
      if d.live != d.vals.size then erased := true
      if l.length > 8 then large := true
      if (List.range d.vals.size).any fun i => d.vals[i]! matches .unbound && d.ks[i]! matches .int _ then hints := true
  return s!"wrong {wrong}, erased places seen {erased}, more than 8 keys {large}, hints {hints}"

-- a text and an integer with the same hash: the first look is `unsure`, the loop finds the right place
/-- info: "unsure true, laws true, 1 and 2" -/
#guard_msgs in #eval withPython fun _ => do
  let signed (h : UInt64) : Int := if h.toNat < 2 ^ 63 then h.toNat else h.toNat - 2 ^ 64
  let some s := (List.range 1000).findSome? fun i => let s := s!"s{i}"; if (signed (hashStr s)).natAbs < 2 ^ 61 - 1 && signed (hashStr s) != -1 then some s else none | return "none"
  let (t, n) := (mkText s, Value.int (signed (hashStr s)))
  let r ← mkU Dict.empty
  setitem (.dict r) n (.int 1)
  let unsure := (← rdDict r).findFast (hashStr s) t == Dict.unsure
  let one ← lawsOk r t
  setitem (.dict r) t (.int 2)
  let two := (← lawsOk r t) && (← lawsOk r n)
  return s!"unsure {unsure}, laws {one && two}, {← reprV (← getitem (.dict r) n)} and {← reprV (← getitem (.dict r) t)}"

-- the keys that `plain` leaves out, and why: an instance that says itself what it is equal to is found under a key that is not in the pairs, and its code runs; `True` is found under 1
/-- info: "plain false, in the pairs false, d['a'] is 7, asked 1; True: plain false, in the pairs false, d[True] is 8" -/
#guard_msgs in #eval withPython fun m => do
  let a := mkText "a"
  let key ← call (← getattr (.module m) "K") #[.int (← hashV a).toNat]
  let key ← if (← hashV key) == (← hashV a) then pure key else call (← getattr (.module m) "K") #[← call (← getattr a "__hash__") #[]]
  let r ← mkU Dict.empty
  setitem (.dict r) key (.int 7)
  let there := (look (pairs (← rdDict r)) a).isSome
  let one := s!"plain {plain key}, in the pairs {there}, d['a'] is {← reprV (← getitem (.dict r) a)}, asked {← reprV (← getattr (.module m) "asked")}"
  let r ← mkU Dict.empty
  setitem (.dict r) (.int 1) (.int 8)
  let there := (look (pairs (← rdDict r)) (.bool true)).isSome
  return s!"{one}; True: plain {plain (.bool true)}, in the pairs {there}, d[True] is {← reprV (← getitem (.dict r) (.bool true))}"

/-- No instance of a class is a key of the theorems, whatever it holds: `Keyed` says that of all the keys of the dict too. -/
example (c : Value) (attrs : U) (prim v : Value) (l : Pairs) : ¬Keyed ((.obj c attrs prim, v) :: l) := fun h => absurd (h.all _ (List.mem_cons_self ..)) (by simp [plain])
example (b : Bool) (v : Value) (l : Pairs) : ¬Keyed ((.bool b, v) :: l) := fun h => absurd (h.all _ (List.mem_cons_self ..)) (by simp [plain])
/-- `d = {1: x, 2: y}; del d[1]; d[1] = z`: 2 comes first. -/
example (x y z : Value) : put (drop [(.int 1, x), (.int 2, y)] (.int 1)) (.int 1) z = [(.int 2, y), (.int 1, z)] := by simp [put, drop, same, keyEqFast]

/-- info: 'LeanPython.VM.Kernel.folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms folds
/-- info: 'LeanPython.VM.Kernel.hashV_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hashV_eq
/-- info: 'LeanPython.VM.Kernel.find_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms find_eq
/-- info: 'LeanPython.VM.Kernel.getitem_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms getitem_eq
/-- info: 'LeanPython.VM.Kernel.contains_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contains_eq
/-- info: 'LeanPython.VM.Kernel.there_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms there_iff
/-- info: 'LeanPython.VM.Kernel.there_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms there_not
/-- info: 'LeanPython.VM.Kernel.pushTight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pushTight_eq
/-- info: 'LeanPython.VM.Kernel.zipped_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zipped_push
/-- info: 'LeanPython.VM.Kernel.skip_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skip_spec
/-- info: 'LeanPython.VM.Kernel.tail_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tail_dead
/-- info: 'LeanPython.VM.Kernel.tail_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tail_live
/-- info: 'LeanPython.VM.Kernel.tail_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tail_end
/-- info: 'LeanPython.VM.Kernel.tail_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tail_skip
/-- info: 'LeanPython.VM.Kernel.fold_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fold_keys
/-- info: 'LeanPython.VM.Kernel.vals_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vals_filter
/-- info: 'LeanPython.VM.Kernel.zipped_unzip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zipped_unzip
/-- info: 'LeanPython.VM.Kernel.pairs_there' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairs_there
/-- info: 'LeanPython.VM.Kernel.pairs_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairs_length
/-- info: 'LeanPython.VM.Kernel.pairs_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairs_full
/-- info: 'LeanPython.VM.Kernel.rebuild_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rebuild_eq
/-- info: 'LeanPython.VM.Kernel.rebuild_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rebuild_pairs
/-- info: 'LeanPython.VM.Kernel.hinted_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hinted_full
/-- info: 'LeanPython.VM.Kernel.push_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_eq
/-- info: 'LeanPython.VM.Kernel.push_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_from
/-- info: 'LeanPython.VM.Kernel.erase_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erase_from
/-- info: 'LeanPython.VM.Kernel.rebuild_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rebuild_from
/-- info: 'LeanPython.VM.Kernel.push_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_pairs
/-- info: 'LeanPython.VM.Kernel.same_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same_iff
/-- info: 'LeanPython.VM.Kernel.look_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms look_none
/-- info: 'LeanPython.VM.Kernel.look_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms look_put
/-- info: 'LeanPython.VM.Kernel.keys_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keys_put
/-- info: 'LeanPython.VM.Kernel.put_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms put_new
/-- info: 'LeanPython.VM.Kernel.keyed_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keyed_put
/-- info: 'LeanPython.VM.Kernel.drop_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drop_sub
/-- info: 'LeanPython.VM.Kernel.keyed_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keyed_drop
/-- info: 'LeanPython.VM.Kernel.look_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms look_drop
/-- info: 'LeanPython.VM.Kernel.put_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms put_drop
/-- info: 'LeanPython.VM.Kernel.drop_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drop_length
/-- info: 'LeanPython.VM.Kernel.keys_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keys_drop
/-- info: 'LeanPython.VM.Kernel.place_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms place_none
/-- info: 'LeanPython.VM.Kernel.place_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms place_some
/-- info: 'LeanPython.VM.Kernel.set_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_get
/-- info: 'LeanPython.VM.Kernel.zip_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zip_set
/-- info: 'LeanPython.VM.Kernel.place_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms place_absent
/-- info: 'LeanPython.VM.Kernel.place_there' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms place_there
/-- info: 'LeanPython.VM.Kernel.erase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erase_eq
/-- info: 'LeanPython.VM.Kernel.erase_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erase_pairs
/-- info: 'LeanPython.VM.Kernel.set_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_pairs
/-- info: 'LeanPython.VM.Kernel.cols_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cols_empty
/-- info: 'LeanPython.VM.Kernel.index_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms index_small
/-- info: 'LeanPython.VM.Kernel.nowhere_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nowhere_is
/-- info: 'LeanPython.VM.Kernel.does_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_find
/-- info: 'LeanPython.VM.Kernel.does_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_get
/-- info: 'LeanPython.VM.Kernel.Kept.keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kept.keyed
/-- info: 'LeanPython.VM.Kernel.kept_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kept_look
/-- info: 'LeanPython.VM.Kernel.does_getitem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_getitem
/-- info: 'LeanPython.VM.Kernel.misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms misses
/-- info: 'LeanPython.VM.Kernel.raises_getitem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raises_getitem
/-- info: 'LeanPython.VM.Kernel.does_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_contains
/-- info: 'LeanPython.VM.Kernel.does_dict_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_dict_len
/-- info: 'LeanPython.VM.Kernel.does_setitem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_setitem
/-- info: 'LeanPython.VM.Kernel.does_delitem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_delitem
/-- info: 'LeanPython.VM.Kernel.raises_delitem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raises_delitem
/-- info: 'LeanPython.VM.Kernel.does_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_again
/-- info: 'LeanPython.VM.Kernel.sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sub_eq
/-- info: 'LeanPython.VM.Kernel.assign_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assign_sub_eq
/-- info: 'LeanPython.VM.Kernel.del_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms del_sub_eq
/-- info: 'LeanPython.VM.Kernel.in_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms in_eq
/-- info: 'LeanPython.VM.Kernel.dicts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dicts_iff
/-- info: 'LeanPython.VM.Kernel.Model.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.laws
/-- info: 'LeanPython.VM.Kernel.Model.dict_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.dict_of
/-- info: 'LeanPython.VM.Kernel.Model.joint_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.joint_witness
end DictTest
