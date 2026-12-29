/- The theorems of `KernelListSet.lean`, `KernelRanged.lean` and `KernelPop.lean`: the shape of the code; each law tried on the real operations, with small random lists; altered laws, of which an example is found that refutes them; then the
axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelPop
set_option autoImplicit false

namespace ListWritesTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter

private def program := "def pair(xs, ys, v):
    xs[0] = v
    return ys[-1]
def store(xs, i, v):
    xs[i] = v
    return xs
def double(xs):
    for i in range(len(xs)):
        xs[i] = xs[i] * 2
    return xs
class Loud:
    def __init__(self, xs):
        self.xs = xs
    def __del__(self):
        self.xs.append(0)
class Index:
    def __init__(self, n, xs):
        self.n = n
        self.xs = xs
    def __index__(self):
        self.xs.append(0)
        return self.n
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
private def get (d : U) (n : String) : M Value := getattr (.module d) n
private def cell (v : Value) : M U := do
  match v with
  | .list r => return r
  | _ => raise "TypeError" "no list"
/-- The same objects, in the same order. -/
private def alike (a b : Array Value) : BaseIO Bool := do
  if a.size != b.size then return false
  for (x, y) in a.zip b do if !(← x.is y) then return false
  return true
private def next (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2147483648

/-- info: "pair store double" -/
#guard_msgs in #eval withPython fun m => do
  let body (n : String) : M Block := do match ← get m n with | .func r => return (← rdFunc r).code.body | _ => return .mk #[] #[] false
  let one := if (← body "pair") matches .mk #[.assign #[.sub _ (.loc 0 _ _) (.const (.int 0))] (.loc 2 _ _), .ret (.sub _ (.loc 1 _ _) (.const (.int (-1))))] _ _ then "pair" else "?"
  let two := if (← body "store") matches .mk #[.assign #[.sub _ (.loc 0 _ _) (.loc 1 _ _)] (.loc 2 _ _), .ret (.loc 0 _ _)] _ _ then "store" else "?"
  let three := match ← body "double" with
    | .mk #[.for_ _ (.loc 1) (.call _ (.glob r _) #[.call _ (.glob l _) #[.loc 0 _ _]])
        (.mk #[.assign #[.sub _ (.loc 0 _ _) (.loc 1 _ _)] (.bin _ .mult (.sub _ (.loc 0 _ _) (.loc 1 _ _)) (.const (.int 2)))] _ _) (.mk #[] _ _), .ret (.loc 0 _ _)] _ _ =>
      if r.s == "range" && l.s == "len" then "double" else "? names"
    | _ => "?"
  return s!"{one} {two} {three}"

-- `store_call`: every length to 5, every index from -8 to 7, and three that no word holds: the very object that was given is there, the others stay, and out of the list nothing changes
/-- info: "wrong 0, out 84" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "store"
  let mut (wrong, out) := (0, 0)
  for n in [0:6] do
    for i in ((Array.range 16).map fun (j : Nat) => (j : Int) - 8) ++ #[2 ^ 63, -2 ^ 70, 2 ^ 64] do
      let xs ← mkList (← (Array.range n).mapM fun _ => mkList #[])
      let r ← cell xs
      let before ← rdList r
      let v ← mkList #[]
      match spot i n, ← hand f #[xs, .int i, v] with
      | some k, .value w => if !((← w.is xs) && (← alike (← rdList r) (before.set! k v))) then wrong := wrong + 1
      | none, .raised e => out := out + 1; if (← formatExc.headline e) != "IndexError: " ++ farText i || !(← alike (← rdList r) before) then wrong := wrong + 1
      | _, _ => wrong := wrong + 1
  return s!"wrong {wrong}, out {out}"

-- `pair_call`: one list under two names, and two lists that hold the same objects
/-- info: "one list: the new value; two lists: the old value" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "pair"
  let (a, b) := (← mkList #[], ← mkList #[])
  let one ← mkList #[a]
  let x ← call f #[one, one, b]
  let (p, q) := (← mkList #[a], ← mkList #[a])
  let y ← call f #[p, q, b]
  return s!"one list: {if ← x.is b then "the new value" else "?"}; two lists: {if ← y.is a then "the old value" else "?"}"

-- `Writes.put_` and `Stock.put` on the write itself, `putItem`: three lists, whose items are numbers and the lists themselves; every list is compared after each write. `altered`: "a list that held the same objects sees the write too" is refuted
/-- info: "wrong 0, altered refuted" -/
#guard_msgs in #eval withPython fun _ => do
  let mut (wrong, refuted, seed) := (0, 0, 7)
  for _ in [0:80] do
    let lists ← (Array.range 3).mapM fun _ => mkList #[]
    let mut held : Array (Array Value) := #[#[], #[], #[]]
    for u in [0:3] do
      let mut l := #[]
      for _ in [0:seed / 65536 % 4 + 1] do
        seed := next seed
        l := l.push (if seed / 65536 % 3 == 0 then lists[seed / 1048576 % 3]! else .int (seed / 65536 % 2))
      (← cell lists[u]!).ref (Array Value) |>.set l
      held := held.set! u l
    for _ in [0:12] do
      seed := next seed
      let (o, x) := (seed / 65536 % 3, seed / 1048576 % 5)
      seed := next seed
      let k := seed / 65536 % held[o]!.size
      let v : Value := if x < 3 then lists[x]! else .int x
      let old := held[o]!
      putItem (← cell lists[o]!) k v
      let _ ← orderly
      held := held.set! o (old.set! k v)
      for u in [0:3] do
        let l ← rdList (← cell lists[u]!)
        if !(← alike l held[u]!) then wrong := wrong + 1
        if u != o then if ← alike held[u]! old then if !(← alike l held[o]!) then refuted := refuted + 1
  return s!"wrong {wrong}, altered {if refuted > 0 then "refuted" else "stands"}"

-- What stood there ends **after** the write, and its `__del__` may change the list: so the law asks that its end runs no code. Without that word, the conclusion is refuted here.
/-- info: "told: [5]; without the hypothesis: [5, 0]" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "store"
  let try_ (loud : Bool) : M String := do
    let xs ← mkList #[]
    listPush (← cell xs) (← if loud then call (← get m "Loud") #[xs] else pure (.int 1))
    reprV (← call f #[xs, .int 0, .int 5])
  return s!"told: {← try_ false}; without the hypothesis: {← try_ true}"

-- `index_bool`; and `__index__`, which runs before the list is read: `does_setitem_list` speaks of the list after it
/-- info: "[7, 2] [1, 7] [1, 2, 7]" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "store"
  let two : M Value := mkList #[.int 1, .int 2]
  let a ← call f #[← two, .bool false, .int 7]
  let b ← call f #[← two, .bool true, .int 7]
  let c ← two
  let c ← call f #[c, ← call (← get m "Index") #[.int 2, c], .int 7]
  return s!"{← reprV a} {← reprV b} {← reprV c}"

-- `double_call`
/-- info: "wrong 0" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "double"
  let mut (wrong, seed) := (0, 11)
  for n in [0:12] do
    let mut ns : Array Int := #[]
    for _ in [0:n] do seed := next seed; ns := ns.push (((seed : Int) - 1073741824) ^ (seed / 65536 % 4))
    let xs ← mkList (ns.map .int)
    let got ← call f #[xs]
    if !(← got.is xs) then wrong := wrong + 1
    let l ← rdList (← cell xs)
    if l.size != n then wrong := wrong + 1
    for (v, k) in l.zip ns do match v with | .int x => if x != k * 2 then wrong := wrong + 1 | _ => wrong := wrong + 1
  return s!"wrong {wrong}"

-- The fields of `Ranged`, but for `hook` and `fn`, which are functions: what a program finds as `range`
/-- info: "[] ten of ten; __new__ 0, __init__ 2" -/
#guard_msgs in #eval withPython fun m => do
  let c := rangeT
  let .cls r := c | return "no class"
  let cd ← rdCls r
  let some (.bi a z new) ← lookupMro c "__new__" | return "no __new__"
  let some (.bi b k init) ← lookupMro c "__init__" | return "no __init__"
  let (newD, initD) := (← rdFn new, ← rdFn init)
  let found ← match (← rdDict m).getStr? "__builtins__" with | some (.module u) => pure ((← rdDict u).getStr? "range") | some (.dict u) => pure ((← rdDict u).getStr? "range") | _ => pure none
  let facts := #[("name", found.any (isCls · c)), ("meta_", cd.mcls matches .unbound), ("native", !cd.native), ("noNew", !cd.noNew), ("tpNew", cd.tpNew matches .unbound), ("mixed", !cd.mixed && cd.builtin), ("keeps", !newD.keeps),
    ("owners", !isCls newD.owner objectT && isCls initD.owner objectT), ("others", [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT].all (!isCls c ·)), ("sub", ← isSubclassRaw c rangeT)]
  return s!"{(facts.filter (!·.2)).map (·.1) |>.toList} {if facts.all (·.2) then "ten of ten" else "?"}; {a} {z}, {b} {k}"

-- `Cuts` on the write itself (`cutItem`, the last item and every other one) and `Cell.get` after `rdList`. `altered`: "the last item takes the place of the one that leaves", as in a table, is refuted
/-- info: "wrong 0, altered refuted" -/
#guard_msgs in #eval withPython fun _ => do
  let mut (wrong, refuted) := (0, 0)
  for n in [1:9] do
    for k in [0:n] do
      let xs ← mkList (← (Array.range n).mapM fun _ => mkList #[])
      let r ← cell xs
      let l ← rdList r
      let c := r.ref (Array Value)
      if !((← alike (← c.get) l) && (← alike (← c.get) l)) then wrong := wrong + 1
      cutItem r n k
      let now ← rdList r
      if !(← alike now (l.eraseIdxIfInBounds k)) then wrong := wrong + 1
      if !(← alike now (l.set! k l[n - 1]!).pop) then refuted := refuted + 1
  return s!"wrong {wrong}, altered {if refuted > 0 then "refuted" else "stands"}"

-- `does_pop`, `out_pop_empty`, `out_pop_far`: `listPop`, and the method `pop` as a program finds it: every length to 5, no index and every one from -8 to 7
/-- info: "wrong 0, out 134 of 204" -/
#guard_msgs in #eval withPython fun _ => do
  let mut (wrong, out, all) := (0, 0, 0)
  for whole in [false, true] do
    for n in [0:6] do
      for j in [0:17] do
        all := all + 1
        let i : Int := if j == 16 then -1 else (j : Int) - 8
        let xs ← mkList (← (Array.range n).mapM fun _ => mkList #[])
        let r ← cell xs
        let before ← rdList r
        let a : Value := if j == 16 then .unbound else .int i
        let run : M Value := if whole then do call (← getattr xs "pop") (if j == 16 then #[] else #[a]) else listPop xs #[a]
        match spot i n, ← run.toBaseIO with
        | some k, .ok v => if !((← v.is before[k]!) && (← alike (← rdList r) (before.eraseIdxIfInBounds k)) && (← rdList r).size == n - 1) then wrong := wrong + 1
        | none, .error e =>
          out := out + 1
          if (← formatExc.headline e) != "IndexError: " ++ (if n == 0 then "pop from empty list" else "pop index out of range") || !(← alike (← rdList r) before) then wrong := wrong + 1
        | _, _ => wrong := wrong + 1
  return s!"wrong {wrong}, out {out} of {all}"

/-- info: 'LeanPython.VM.Kernel.does_setitem_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_setitem_list
/-- info: 'LeanPython.VM.Kernel.out_setitem_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms out_setitem_list
/-- info: 'LeanPython.VM.Kernel.pair_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_call
/-- info: 'LeanPython.VM.Kernel.store_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms store_call
/-- info: 'LeanPython.VM.Kernel.Model.writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.writes
/-- info: 'LeanPython.VM.Kernel.Model.old_write_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.old_write_refused
/-- info: 'LeanPython.VM.Kernel.told_ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_ranges
/-- info: 'LeanPython.VM.Kernel.double_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms double_call
/-- info: 'LeanPython.VM.Kernel.Model.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.joint
/-- info: 'LeanPython.VM.Kernel.Model.joint_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.joint_world
/-- info: 'LeanPython.VM.Kernel.told_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_pop
/-- info: 'LeanPython.VM.Kernel.told_unpopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_unpopped
/-- info: 'LeanPython.VM.Kernel.Model.shortens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.shortens
end ListWritesTest
