/- The theorems of `KernelMutate.lean`: the shape of the code; each law tried on the real operations, for one list under two names and for two lists; altered laws and altered programs, of which an example is found that refutes them; then the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelMutate
set_option autoImplicit false

namespace ListMutateTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter

private def program := "def cross(xs, ys, i, j):
    xs[i], ys[j] = ys[j], xs[i]
    return xs
def both(xs, ys, i, j, v):
    xs[i], ys[j] = v, v
    return xs
def bump(xs, ys, i, v):
    xs[i] += v
    return ys[i]
def watch(xs, ys, i, v):
    a = ys[i]
    xs[i] = v
    return [a, ys[i], len(ys)]
def late(xs, ys, i, v):
    xs[i] = v
    a = ys[i]
    return [a, ys[i], len(ys)]
def copied(xs, ys, i, v):
    xs = xs[:]
    xs[i] = v
    return [ys[i], ys[i], len(ys)]
def apart(xs, ys, i, j):
    xs[i] = ys[j]
    ys[j] = xs[i]
    return xs
def moving(xs):
    xs[0], xs[xs[0]] = 2, 9
    return xs
def same(xs, i):
    xs[i], xs[i] = 1, 2
    return xs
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


private def show_ (v : Value) : M String := do reprV v

/-- info: "cross both bump watch" -/
#guard_msgs in #eval withPython fun m => do
  let body (n : String) : M Block := do match ← get m n with | .func r => return (← rdFunc r).code.body | _ => return .mk #[] #[] false
  let one := if (← body "cross") matches .mk #[.assign #[.seq _ #[.sub _ (.loc 0 _ _) (.loc 2 _ _), .sub _ (.loc 1 _ _) (.loc 3 _ _)] none]
    (.tuple #[.sub _ (.loc 1 _ _) (.loc 3 _ _), .sub _ (.loc 0 _ _) (.loc 2 _ _)]), .ret (.loc 0 _ _)] _ _ then "cross" else "?"
  let two := if (← body "both") matches .mk #[.assign #[.seq _ #[.sub _ (.loc 0 _ _) (.loc 2 _ _), .sub _ (.loc 1 _ _) (.loc 3 _ _)] none] (.tuple #[.loc 4 _ _, .loc 4 _ _]), .ret (.loc 0 _ _)] _ _ then "both" else "?"
  let three := if (← body "bump") matches .mk #[.aug (.sub _ (.loc 0 _ _) (.loc 2 _ _)) .add (.loc 3 _ _) _, .ret (.sub _ (.loc 1 _ _) (.loc 2 _ _))] _ _ then "bump" else "?"
  let four := match ← body "watch" with
    | .mk #[.assign #[.loc 4] (.sub _ (.loc 1 _ _) (.loc 2 _ _)), .assign #[.sub _ (.loc 0 _ _) (.loc 2 _ _)] (.loc 3 _ _), .ret (.list #[.loc 4 _ _, .sub _ (.loc 1 _ _) (.loc 2 _ _), .call _ (.glob n _) #[.loc 1 _ _]])] _ _ =>
      if n.s == "len" then "watch" else "? name"
    | _ => "?"
  return s!"{one} {two} {three} {four}"

/-- The two lists of `n` and `k` new objects, or one twice; and all the pairs of indices from `-n-1` to `n`. -/
private def pairs_ : Array (Bool × Nat × Nat) := Id.run do
  let mut all := #[]
  for n in [1:4] do
    all := all.push (true, n, n)
    for k in [1:4] do all := all.push (false, n, k)
  return all
private def fresh (one : Bool) (n k : Nat) : M (Value × Value) := do
  let xs ← mkList (← (Array.range n).mapM fun _ => mkList #[])
  return (xs, ← if one then pure xs else mkList (← (Array.range k).mapM fun _ => mkList #[]))
private def around (n : Nat) : Array Int := (Array.range (2 * n + 2)).map fun (j : Nat) => (j : Int) - n - 1
/-- `Stock.put`, of two cells that may be one. -/
private def put (one first : Bool) (a b : Array Value) (k : Nat) (v : Value) : Array Value × Array Value :=
  if one then (a.set! k v, a.set! k v) else if first then (a.set! k v, b) else (a, b.set! k v)

-- `cross_call`: both items are read before the first write. `altered`: "the second item is read after the first write", which is what `apart` does, is refuted; and out of a list nothing changes, since the items are read first
/-- info: "wrong 0 of 440, out 240, altered refuted" -/
#guard_msgs in #eval withPython fun m => do
  let (f, g) := (← get m "cross", ← get m "apart")
  let mut (wrong, all, out, refuted) := (0, 0, 0, 0)
  for (one, n, k) in pairs_ do
    for i in around n do for j in around k do
      all := all + 1
      let (xs, ys) ← fresh one n k
      let (a, b) := (← rdList (← cell xs), ← rdList (← cell ys))
      match spot i n, spot j k, ← hand f #[xs, ys, .int i, .int j] with
      | some p, some q, .value v =>
        let (a1, b1) := put one true a b p b[q]!
        let (a2, b2) := put one false a1 b1 q a[p]!
        if !((← v.is xs) && (← alike (← rdList (← cell xs)) a2) && (← alike (← rdList (← cell ys)) b2)) then wrong := wrong + 1
        discard <| (← cell xs).ref (Array Value) |>.set a
        discard <| (← cell ys).ref (Array Value) |>.set b
        discard <| call g #[xs, ys, .int i, .int j]
        if !(← alike (← rdList (← cell ys)) b2) then refuted := refuted + 1
      | _, _, .raised e =>
        out := out + 1
        if (← formatExc.headline e) != "IndexError: list index out of range" || !(← alike (← rdList (← cell xs)) a) || !(← alike (← rdList (← cell ys)) b) then wrong := wrong + 1
      | _, _, _ => wrong := wrong + 1
  return s!"wrong {wrong} of {all}, out {out}, altered {if refuted > 0 then "refuted" else "stands"}"

-- `both_far`: the second target raises, and the first write stays. "All or nothing" is refuted each time
/-- info: "wrong 0, half written 96" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "both"
  let mut (wrong, half) := (0, 0)
  for (one, n, k) in pairs_ do
    for i in around n do for j in around k do
      let some p := spot i n | continue
      let none := spot j k | continue
      let (xs, ys) ← fresh one n k
      let (a, b) := (← rdList (← cell xs), ← rdList (← cell ys))
      let v ← mkList #[]
      match ← hand f #[xs, ys, .int i, .int j, v] with
      | .raised e =>
        let (a1, b1) := put one true a b p v
        if (← formatExc.headline e) != "IndexError: " ++ farText j || !(← alike (← rdList (← cell xs)) a1) || !(← alike (← rdList (← cell ys)) b1) then wrong := wrong + 1
        if !(← alike (← rdList (← cell xs)) a) then half := half + 1
      | _ => wrong := wrong + 1
  return s!"wrong {wrong}, half written {half}"

-- `bump_call`, by any index in both lists, for numbers of any size
/-- info: "wrong 0 of 80, seen through the alias 24" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "bump"
  let mut (wrong, all, seen, seed) := (0, 0, 0, 3)
  for (one, n, k) in pairs_ do
    for i in around n do
      let some p := spot i n | continue
      let some q := spot i k | continue
      for big in [false, true] do
        all := all + 1
        seed := next seed
        let v : Int := (seed / 65536 : Nat) * (if big then 2 ^ 70 else 1) + 1
        let a : Array Int := (Array.range n).map fun (j : Nat) => (j : Int) * 10
        let b : Array Int := if one then a else (Array.range k).map fun (j : Nat) => (j : Int) + 100
        let xs ← mkList (a.map .int)
        let ys ← if one then pure xs else mkList (b.map .int)
        let got ← call f #[xs, ys, .int i, .int v]
        let a1 := a.set! p (a[p]! + v)
        let want := if one then a1[q]! else b[q]!
        if !(got matches .int _) || (← show_ got) != toString want || (← show_ xs) != toString a1.toList || (← show_ ys) != toString (if one then a1 else b).toList then wrong := wrong + 1
        if one then seen := seen + 1
  return s!"wrong {wrong} of {all}, seen through the alias {seen}"

-- `watch_call`, and two programs that are not it: `late` reads twice after the write (the order of two reads), `copied` writes in a copy (the shared object). Each is told apart from `watch`, but only where the two names are one list
/-- info: "wrong 0 of 40; one list: late 12 of 12, copied 12 of 12; two lists: late 0 of 28, copied 0 of 28" -/
#guard_msgs in #eval withPython fun m => do
  let (f, g, h) := (← get m "watch", ← get m "late", ← get m "copied")
  let mut (wrong, all, l1, c1, n1, l2, c2) := (0, 0, 0, 0, 0, 0, 0)
  for (one, n, k) in pairs_ do
    for i in around n do
      let some p := spot i n | continue
      let some q := spot i k | continue
      all := all + 1
      if one then n1 := n1 + 1
      let run (f : Value) : M (Array Value × Array Value × Array Value × Array Value × Value × Array Value) := do
        let (xs, ys) ← fresh one n k
        let (a, b) := (← rdList (← cell xs), ← rdList (← cell ys))
        let v ← mkList #[]
        let r ← call f #[xs, ys, .int i, v]
        return (a, b, ← rdList (← cell xs), ← rdList (← cell ys), v, ← rdList (← cell r))
      let good := fun ((a, b, a', b', v, r) : Array Value × Array Value × Array Value × Array Value × Value × Array Value) => do
        let (a1, b1) := put one true a b p v
        return (← alike r #[b[q]!, b1[q]!, .int k]) && (← alike a' a1) && (← alike b' b1)
      if !(← good (← run f)) then wrong := wrong + 1
      let late ← run g
      -- of `late` and `copied`, what is seen through `ys` and in the result
      let same := fun ((_, b, _, b', v, r) : Array Value × Array Value × Array Value × Array Value × Value × Array Value) => do
        let b1 := if one then b.set! q v else b
        return (← alike r #[b[q]!, b1[q]!, .int k]) && (← alike b' b1)
      if !(← same late) then if one then l1 := l1 + 1 else l2 := l2 + 1
      if !(← same (← run h)) then if one then c1 := c1 + 1 else c2 := c2 + 1
  return s!"wrong {wrong} of {all}; one list: late {l1} of {n1}, copied {c1} of {n1}; two lists: late {l2} of {all - n1}, copied {c2} of {all - n1}"

-- `Targets`: the operands of a target are evaluated when its turn comes, after the write before it. "The places are found first" would give `[2, 9, 0]`; and the last of two writes at one place stays
/-- info: "[2, 0, 9] [0, 2]" -/
#guard_msgs in #eval withPython fun m => do
  let a ← call (← get m "moving") #[← mkList #[.int 1, .int 0, .int 0]]
  let b ← call (← get m "same") #[← mkList #[.int 0, .int 0], .int (-1)]
  return s!"{← show_ a} {← show_ b}"

/-- info: 'LeanPython.VM.Kernel.does_assign_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_assign_many
/-- info: 'LeanPython.VM.Kernel.raised_assign_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raised_assign_many
/-- info: 'LeanPython.VM.Kernel.does_aug_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_aug_at
/-- info: 'LeanPython.VM.Kernel.told_aug' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_aug
/-- info: 'LeanPython.VM.Kernel.cross_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cross_call
/-- info: 'LeanPython.VM.Kernel.both_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms both_far
/-- info: 'LeanPython.VM.Kernel.bump_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bump_call
/-- info: 'LeanPython.VM.Kernel.watch_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms watch_call
end ListMutateTest
