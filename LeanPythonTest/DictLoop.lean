/- `KernelIter.lean`: loops over a dict. The laws of `Walk` tried on the real VM (`iterStep`, which is C, beside the way in Lean, on dicts with holes), then whole loops whose body writes, removes and adds keys, beside what
the theorems say; altered laws that an example refutes; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelIter
set_option autoImplicit false

namespace DictLoopTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def program := "def loop(d, acts, seen):
    for k in d:
        seen.append(k)
        for act, key in acts.get(k, ()):
            if act == 0: d[key] = d.get(key, 0) + 1
            elif act == 1: d.pop(key, None)
            elif act == 2: break
        else:
            continue
        break
    else:
        seen.append('else')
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

private def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
private def draw (s : UInt64) (n : Nat) : Nat := ((s >>> 33) % n.toUInt64).toNat
private def nameOf (i : Nat) : Value := mkText s!"k{i}"
/-- A dict made by a drawn row of writes and removals: it has holes. -/
private def made (seed : UInt64) (steps : Nat) : M (U × UInt64) := do
  let .dict r ← mkDict .empty | raise "TypeError" "no dict"
  let mut s := seed
  for _ in [0:steps] do
    s := next s; let k := nameOf (draw s 12)
    s := next s
    if draw s 3 == 0 then discard <| dictDel r k else dictSetR r k (.int (draw s 100))
  return (r, s)
private def textOf (v : Value) : M String := reprV v

-- `quick` of `Walk`, at each place, for keys, values and pairs: what C gives is what `first` says, and the iterator is then where the law says. Altered: the place after an item is always the next one, as if no key had ever been removed.
/-- info: "3000 walks, 14784 items by C, wrong 0, ends 3000; altered: next place 1353" -/
#guard_msgs in #eval withPython fun _ => do
  let mut (seed, items, wrong, over, holes, walks) := ((17 : UInt64), 0, 0, 0, 0, 0)
  for _ in [0:1000] do
    seed := next seed
    let steps := 1 + draw seed 25
    let (r, s) ← made (next seed) steps
    seed := s
    for kind in [0:3] do
      walks := walks + 1
      let d ← rdDict r
      let c ← mkU (Iter.dict kind r 0 d.live d.live)
      let mut q : Place := ⟨0, d.live, d.live⟩
      let mut hole := false
      for _ in [0:40] do
        let v ← iterStep c
        let .dict k _ i live left ← (c.ref Iter).get | wrong := wrong + 1
        match d.first q.i with
        | none =>
          if !(v matches .unbound) || (k, i, live, left) != (kind, q.i, q.live, q.left) || left != 0 then wrong := wrong + 1
          over := over + 1
          break
        | some (j, e) =>
          if j != q.i then hole := true
          q := ⟨j + 1, q.live, q.left - 1⟩
          items := items + 1
          if (← textOf v) != (← textOf (itemOf kind e)) || (k, i, live, left) != (kind, q.i, q.live, q.left) then wrong := wrong + 1
      if hole then holes := holes + 1
  return s!"{walks} walks, {items} items by C, wrong {wrong}, ends {over}; altered: next place {holes}"

/-- What the theorems say of the loop, for a body that acts on the dict: the keys seen, `else`, or the error. The dict is a list of names here. -/
private def model (start : List Nat) (acts : Nat → List (Nat × Nat)) (frozen : Bool) : List Nat × String := Id.run do
  let mut (now, seen) := (start, [])
  for k in start do
    if !frozen && now.length != start.length then return (seen, "RuntimeError: dictionary changed size during iteration")
    seen := seen ++ [k]
    for (act, key) in acts k do
      if act == 0 then now := if now.contains key then now else now ++ [key]
      else if act == 1 then now := now.filter (· != key)
      else return (seen, "break")
  if !frozen && now.length != start.length then return (seen, "RuntimeError: dictionary changed size during iteration")
  return (seen, "else")
private def shown (o : List Nat × String) : M String := do
  let l ← mkList ((o.1.map nameOf).toArray ++ if o.2 == "else" then #[mkText "else"] else #[])
  return (← reprV l) ++ (if o.2 == "else" || o.2 == "break" then "" else " " ++ o.2)

-- Whole loops; the numbers are those of the same rows run by CPython 3.12.16. No body here removes a key and adds another in one turn: the dict would have as many keys as before and other ones, of which `dict_rule_any` says nothing.
/-- info: "1500 loops, wrong 0: 826 to the end, 316 left by break, 358 errors; altered: keys taken at the start 358" -/
#guard_msgs in #eval withPython fun m => do
  let loop ← getattr (.module m) "loop"
  let mut (seed, loops, wrong, late, errors, breaks, whole) := ((5 : UInt64), 0, 0, 0, 0, 0, 0)
  for _ in [0:1500] do
    seed := next seed
    let (r, s) ← made (next seed) (1 + draw seed 14)
    seed := s
    let keys ← (← rdDict r).keys.toList.mapM fun k => return ((← reprV k).drop 2 |>.dropEnd 1).toString.toNat!
    let mut table : List (Nat × List (Nat × Nat)) := []
    for k in keys do
      seed := next seed
      let act := match draw seed 12 with | 0 => 1 | 1 => 2 | _ => 0
      seed := next seed
      -- a write is most often to a key that is there
      let key := if act == 0 && draw seed 8 != 0 then keys.getD (draw seed 7 % keys.length) 0 else draw (next seed) 14
      table := (k, [(act, key)]) :: table
    let acts (k : Nat) := (table.lookup k).getD []
    let .dict a ← mkDict .empty | continue
    for (k, l) in table do dictSetR a (nameOf k) (.tuple (l.map fun (x, y) => Value.tuple #[.int x, nameOf y]).toArray)
    let seen ← mkList #[]
    let error ← try discard <| call loop #[.dict r, .dict a, seen]; pure "" catch e => (" " ++ ·) <$> formatExc.headline e
    let got := (← reprV seen) ++ error
    loops := loops + 1
    let want := model keys acts false
    if got != (← shown want) then wrong := wrong + 1
    if got != (← shown (model keys acts true)) then late := late + 1
    if want.2 == "else" then whole := whole + 1 else if want.2 == "break" then breaks := breaks + 1 else errors := errors + 1
  return s!"{loops} loops, wrong {wrong}: {whole} to the end, {breaks} left by break, {errors} errors; altered: keys taken at the start {late}"

/-- info: 'LeanPython.VM.Kernel.iter_rule_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iter_rule_any
/-- info: 'LeanPython.VM.Kernel.does_next_dict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_next_dict
/-- info: 'LeanPython.VM.Kernel.does_next_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_next_over
/-- info: 'LeanPython.VM.Kernel.told_next_resized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_next_resized
/-- info: 'LeanPython.VM.Kernel.getIter_dict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms getIter_dict
/-- info: 'LeanPython.VM.Kernel.dict_rule_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dict_rule_any
/-- info: 'LeanPython.VM.Kernel.walk_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_model
/-- info: 'LeanPython.VM.Kernel.does_for_dict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_for_dict
/-- info: 'LeanPython.VM.Kernel.raises_for_dict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raises_for_dict
end DictLoopTest
