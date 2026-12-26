/-
In which order the finalizers of the garbage run.

CPython keeps what its collector knows in a list, in the order in which it was made. A collection scans it: what is held from elsewhere stays where it is, and
so does what something before it leads to; the rest is put aside, and goes to the end when something alive is found to lead to it (`move_unreachable`,
`Modules/gcmodule.c`). So, once a collection has passed, what holds comes before what is held, unless that was made later. The finalizers run in the order of
this list. A text file is finalized before its buffer, which it still has to fill, and this one before the file of the system.

There is no such list here: the order is found when the garbage is, from what it refers to. The functions are pure: numbers in, numbers out.
-/
set_option autoImplicit false

namespace LeanPython.VM.Order

/-- What refers to what: `kids[starts[n]..starts[n+1]]` are the numbers of what the object number `n` refers to. -/
structure Graph where
  starts : Array Nat := #[0]
  kids : Array Nat := #[]
def Graph.size (g : Graph) : Nat := g.starts.size - 1

/-- An object with a finalizer. -/
structure Item where
  /-- Its number in the graph. -/
  node : Nat
  /-- Grows with the time when it was made. -/
  made : Nat
  /-- Grows with the order in which a collection first found it alive; 0 if none did. -/
  met : Nat
  /-- 0, or for a file 1 for one of text, 2 for a buffer, 3 for one of the system: what is written goes from the first to the last. -/
  file : Nat
deriving Inhabited

/-- Sorted by merging: `Array.qsort` takes a time in the square of the length for lists that come up here. `le a b`: `a` may stand before `b`. -/
def sorted {α : Type} (a : Array α) (le : α → α → Bool) : Array α := (a.toList.mergeSort le).toArray

/-- Walk from each of `from_`, in depth, through what `seen` does not have: the objects met, each after all that was first met through it, and what was seen by then. -/
def walk (g : Graph) (from_ : Array Nat) (seen : Array Bool) : Array Nat × Array Bool := Id.run do
  let mut seen := seen
  let mut out := #[]
  -- [object, place of the next thing it refers to]
  let mut stack : Array (Nat × Nat) := #[]
  for r in from_ do
    if seen[r]! then continue
    seen := seen.set! r true
    stack := stack.push (r, g.starts[r]!)
    -- each turn passes a reference, or leaves an object for good
    for _ in [0:g.kids.size + g.size + 1] do
      let some (n, i) := stack.back? | break
      if i < g.starts[n + 1]! then
        stack := stack.set! (stack.size - 1) (n, i + 1)
        let k := g.kids[i]!
        if !seen[k]! then
          seen := seen.set! k true
          stack := stack.push (k, g.starts[k]!)
      else
        stack := stack.pop
        out := out.push n
  return (out, seen)

/-- The order of CPython's list after a collection that found all of `items` alive. What held them then is not known: the one that was met first among those that lead to each
other, and those that no other one leads to. -/
def survived (g : Graph) (items : Array Item) : Array Item := Id.run do
  let none_ := Array.replicate g.size false
  -- number of the item + 1, for an object that is one
  let mut item := Array.replicate g.size 0
  let list := sorted items (·.made ≤ ·.made)
  for h : i in [0:list.size] do item := item.set! list[i].node (i + 1)
  let first := sorted items fun a b => if (a.met == 0) != (b.met == 0) then b.met == 0 else if a.met != b.met then a.met < b.met else a.made ≤ b.made
  -- the last one to be left was not met through any other
  let (left, _) := walk g (first.map (·.node)) none_
  let mut held := Array.replicate list.size false
  let mut seen := none_
  for n in left.reverse do
    if item[n]! != 0 && !seen[n]! then
      held := held.set! (item[n]! - 1) true
      seen := (walk g #[n] seen).2
  -- the scan
  let mut queue := Array.range list.size
  let mut passed := Array.replicate list.size false
  let mut met := none_
  let mut out := #[]
  for q in [0:2 * list.size] do
    let some i := queue[q]? | break
    if !held[i]! then passed := passed.set! i true
    else
      out := out.push list[i]!
      -- what it leads to; things without a finalizer have no place of their own
      let mut near := #[list[i]!.node]
      for j in [0:g.size] do
        let some n := near[j]? | break
        for e in [g.starts[n]!:g.starts[n + 1]!] do
          let k := g.kids[e]!
          if met[k]! then continue
          met := met.set! k true
          let it := item[k]!
          if it == 0 then near := near.push k
          else if !held[it - 1]! then
            held := held.set! (it - 1) true
            if passed[it - 1]! then queue := queue.push (it - 1)
  return out

/-- Files after all else, and then what holds before what is held, whatever the order was: what one of them still has to write goes through those that it holds. -/
def filesLast (g : Graph) (items : Array Item) : Array Item := Id.run do
  let files := items.filter (·.file != 0)
  if files.isEmpty then return items
  let (_, below) := walk g (files.map (·.node)) (Array.replicate g.size false)
  let mut item := Array.replicate g.size 0
  for h : i in [0:items.size] do item := item.set! items[i].node (i + 1)
  let last := (Array.range items.size).filter fun i => below[items[i]!.node]!
  -- the last one to be left comes first; among those that lead to each other, that is the one from which the walk began
  let from_ := sorted last fun a b => let (x, y) := (items[a]!.file, items[b]!.file); if x != y then x < y else a ≥ b
  let (left, _) := walk g (from_.map (items[·]!.node)) (Array.replicate g.size false)
  return items.filter (!below[·.node]!) ++ left.reverse.filterMap fun n => if item[n]! == 0 then none else some items[item[n]! - 1]!

/-- In which order to finalize `items`. `fresh`: those that no collection met were not met by one of CPython's either. -/
def order (g : Graph) (items : Array Item) (fresh : Bool) : Array Item :=
  let (old, new) := if fresh then items.partition (·.met != 0) else (items, #[])
  filesLast g (survived g old ++ sorted new (·.made ≤ ·.made))

end LeanPython.VM.Order
