/- The sort of `list.sort`, after `Objects/listobject.c` and `listsort.txt`: the same comparisons in the same order. So a list whose order is none, as with NaN,
comes out as it does in CPython, and one that is in order already takes as many comparisons as it has items.
What is sorted are the numbers of the items, from 0 on. -/
set_option autoImplicit false

namespace LeanPython.VM.Timsort

/-- Is the item `i` less than the item `j`: 0 no, 1 yes, 2 for an exception, which ends the sort. -/
abbrev Lt := Nat → Nat → BaseIO UInt8

/-- A run in order: where it begins, how long it is, and its power. -/
structure Run where
  base : Nat
  len : Nat
  power : Nat := 0
instance : Inhabited Run := ⟨⟨0, 0, 0⟩⟩

/-- The items in their order of the moment: always all of them, but in the middle of a merge. In a cell, so that nothing else has the array when it changes. -/
abbrev Items := IO.Ref (Array Nat)
@[inline] def Items.at (r : Items) (i : Nat) : BaseIO Nat := return (← r.get)[i]!
@[inline] def Items.put (r : Items) (i x : Nat) : BaseIO Unit := r.modify (·.set! i x)

def minGallop : Nat := 7

/-- `a[d ..] := src[i ..]`, `n` items. -/
partial def put (a : Array Nat) (d : Nat) (src : @& Array Nat) (i n : Nat) : Array Nat :=
  if n == 0 then a else put (a.set! d src[i]!) (d + 1) src (i + 1) (n - 1)
/-- Move `n` items to the left, from `s` to `d`. -/
partial def toLeft (a : Array Nat) (d s n : Nat) : Array Nat :=
  if n == 0 then a else
  let x := a[s]!
  toLeft (a.set! d x) (d + 1) (s + 1) (n - 1)
/-- Move `n` items to the right, from `s` to `d`. -/
partial def toRight (a : Array Nat) (d s n : Nat) : Array Nat :=
  if n == 0 then a else
  let x := a[s + n - 1]!
  toRight (a.set! (d + n - 1) x) d s (n - 1)
/-- Turn round the items from `i` to before `j`. -/
partial def turn (a : Array Nat) (i j : Nat) : Array Nat :=
  if i + 1 ≥ j then a else
  let x := a[i]!
  let y := a[j - 1]!
  turn ((a.set! i y).set! (j - 1) x) (i + 1) (j - 1)

/-- `count_run`: length of the run that begins at `lo`, before `hi`, and is it one that goes down? -/
def countRun (lt : Lt) (a : @& Array Nat) (lo hi : Nat) : BaseIO (Option (Nat × Bool)) := do
  if lo + 1 ≥ hi then return some (1, false)
  let down ← lt a[lo + 1]! a[lo]!
  if down == 2 then return none
  let mut n := 2
  while lo + n < hi do
    let c ← lt a[lo + n]! a[lo + n - 1]!
    if c == 2 then return none
    if c != down then break
    n := n + 1
  return some (n, down == 1)

/-- `binarysort` of the items from `lo` to before `hi`, which are in order up to `start`. False for an exception. -/
def binarySort (lt : Lt) (r : Items) (lo hi start : Nat) : BaseIO Bool := do
  for s in [start:hi] do
    let x ← r.at s
    let mut i := lo
    let mut j := s
    while i < j do
      let p := i + (j - i) / 2
      let c ← lt x (← r.at p)
      if c == 2 then return false
      if c == 1 then j := p else i := p + 1
    let place := i
    r.modify fun a => (toRight a (place + 1) place (s - place)).set! place x
  return true

/-- `gallop_left` and `gallop_right`: how many of the `n` items of `a` from `base` on go before `key`, looked for around `hint`. Those that are equal to it
go after it, or before it (`right`). -/
def gallop (right : Bool) (lt : Lt) (key : Nat) (a : @& Array Nat) (base n hint : Nat) : BaseIO (Option Nat) := do
  -- does this one go before? 2 for an exception
  let before (i : Nat) : BaseIO UInt8 := do
    if right then
      let c ← lt key a[base + i]!
      return if c == 2 then 2 else 1 - c
    else lt a[base + i]! key
  let mut last := 0
  let mut ofs := 1
  let mut lo := 0
  let mut hi := 0
  let c ← before hint
  if c == 2 then return none
  if c == 1 then
    let most := n - hint
    while ofs < most do
      let c ← before (hint + ofs)
      if c == 2 then return none
      if c == 0 then break
      last := ofs
      ofs := 2 * ofs + 1
    lo := hint + last + 1
    hi := hint + min ofs most
  else
    let most := hint + 1
    while ofs < most do
      let c ← before (hint - ofs)
      if c == 2 then return none
      if c == 1 then break
      last := ofs
      ofs := 2 * ofs + 1
    lo := most - min ofs most
    hi := hint - last
  while lo < hi do
    let m := lo + (hi - lo) / 2
    let c ← before m
    if c == 2 then return none
    if c == 1 then lo := m + 1 else hi := m
  return some hi

/-- `merge_lo`: merge the `na` items from `start` on with the `nb` that follow, `na` ≤ `nb`. The last of the first ones comes last. Gives what is left
of `min_gallop`, and false for an exception. -/
def mergeLo (lt : Lt) (r : Items) (start na0 nb0 gallop0 : Nat) : BaseIO (Nat × Bool) := do
  let temp := (← r.get).extract start (start + na0)
  let stop := start + na0 + nb0
  let mut na := na0
  let mut nb := nb0
  let mut g := gallop0
  -- what is left of the first ones ends at `na0` in `temp`, of the others at `stop` in `a`, where there is room for both
  let rest (na nb : Nat) : BaseIO Unit := r.modify (put · (stop - nb - na) temp (na0 - na) na)
  let lastOne (nb : Nat) : BaseIO Unit := r.modify fun a => (toLeft a (stop - nb - 1) (stop - nb) nb).set! (stop - 1) temp[na0 - 1]!
  let x ← r.at (stop - nb)
  r.put (stop - nb - na) x
  nb := nb - 1
  if nb == 0 then rest na nb; return (g, true)
  if na == 1 then lastOne nb; return (g, true)
  repeat
    let mut wonA := 0
    let mut wonB := 0
    repeat
      let x ← r.at (stop - nb)
      let y := temp[na0 - na]!
      let c ← lt x y
      if c == 2 then rest na nb; return (g, false)
      if c == 1 then
        r.put (stop - nb - na) x
        nb := nb - 1
        wonB := wonB + 1
        wonA := 0
        if nb == 0 then rest na nb; return (g, true)
        if wonB ≥ g then break
      else
        r.put (stop - nb - na) y
        na := na - 1
        wonA := wonA + 1
        wonB := 0
        if na == 1 then lastOne nb; return (g, true)
        if wonA ≥ g then break
    g := g + 1
    repeat
      if g > 1 then g := g - 1
      let x ← r.at (stop - nb)
      let some k ← gallop true lt x temp (na0 - na) na 0 | rest na nb; return (g, false)
      wonA := k
      if k != 0 then
        r.modify (put · (stop - nb - na) temp (na0 - na) k)
        na := na - k
        if na == 1 then lastOne nb; return (g, true)
        -- only where the order is none
        if na == 0 then return (g, true)
      r.put (stop - nb - na) x
      nb := nb - 1
      if nb == 0 then rest na nb; return (g, true)
      let y := temp[na0 - na]!
      let some k ← gallop false lt y (← r.get) (stop - nb) nb 0 | rest na nb; return (g, false)
      wonB := k
      if k != 0 then
        r.modify (toLeft · (stop - nb - na) (stop - nb) k)
        nb := nb - k
        if nb == 0 then rest na nb; return (g, true)
      r.put (stop - nb - na) y
      na := na - 1
      if na == 1 then lastOne nb; return (g, true)
      if wonA < minGallop && wonB < minGallop then break
    -- the price of leaving this way of working
    g := g + 1
  return (g, true)

/-- `merge_hi`: the same from the end, for `na` ≥ `nb`. -/
def mergeHi (lt : Lt) (r : Items) (start na0 nb0 gallop0 : Nat) : BaseIO (Nat × Bool) := do
  let temp := (← r.get).extract (start + na0) (start + na0 + nb0)
  let mut na := na0
  let mut nb := nb0
  let mut g := gallop0
  -- what is left are the `na` first ones where they were and the `nb` first ones of `temp`; their places end at `start + na + nb`
  let rest (na nb : Nat) : BaseIO Unit := r.modify (put · (start + na) temp 0 nb)
  let firstOne (na : Nat) : BaseIO Unit := r.modify fun a => (toRight a (start + 1) start na).set! start temp[0]!
  let y ← r.at (start + na - 1)
  r.put (start + na + nb - 1) y
  na := na - 1
  if na == 0 then rest na nb; return (g, true)
  if nb == 1 then firstOne na; return (g, true)
  repeat
    let mut wonA := 0
    let mut wonB := 0
    repeat
      let x := temp[nb - 1]!
      let y ← r.at (start + na - 1)
      let c ← lt x y
      if c == 2 then rest na nb; return (g, false)
      if c == 1 then
        r.put (start + na + nb - 1) y
        na := na - 1
        wonA := wonA + 1
        wonB := 0
        if na == 0 then rest na nb; return (g, true)
        if wonA ≥ g then break
      else
        r.put (start + na + nb - 1) x
        nb := nb - 1
        wonB := wonB + 1
        wonA := 0
        if nb == 1 then firstOne na; return (g, true)
        if wonB ≥ g then break
    g := g + 1
    repeat
      if g > 1 then g := g - 1
      let x := temp[nb - 1]!
      let some k ← gallop true lt x (← r.get) start na (na - 1) | rest na nb; return (g, false)
      let k := na - k
      wonA := k
      if k != 0 then
        r.modify (toRight · (start + na - k + nb) (start + na - k) k)
        na := na - k
        if na == 0 then rest na nb; return (g, true)
      r.put (start + na + nb - 1) x
      nb := nb - 1
      if nb == 1 then firstOne na; return (g, true)
      let y ← r.at (start + na - 1)
      let some k ← gallop false lt y temp 0 nb (nb - 1) | rest na nb; return (g, false)
      let k := nb - k
      wonB := k
      if k != 0 then
        r.modify (put · (start + na + nb - k) temp (nb - k) k)
        nb := nb - k
        if nb == 1 then firstOne na; return (g, true)
        -- only where the order is none
        if nb == 0 then return (g, true)
      r.put (start + na + nb - 1) y
      na := na - 1
      if na == 0 then rest na nb; return (g, true)
      if wonA < minGallop && wonB < minGallop then break
    g := g + 1
  return (g, true)

/-- `merge_at`: merge the run number `i` with the next one. -/
def mergeAt (lt : Lt) (r : Items) (runs : Array Run) (g i : Nat) : BaseIO (Array Run × Nat × Bool) := do
  let p := runs[i]!
  let q := runs[i + 1]!
  let runs := runs.set! i { p with len := p.len + q.len }
  let runs := if i + 2 < runs.size then runs.set! (i + 1) runs[i + 2]! else runs
  let runs := runs.pop
  let some k ← gallop true lt (← r.at q.base) (← r.get) p.base p.len 0 | return (runs, g, false)
  let na := p.len - k
  if na == 0 then return (runs, g, true)
  let some nb ← gallop false lt (← r.at (p.base + p.len - 1)) (← r.get) q.base q.len (q.len - 1) | return (runs, g, false)
  if nb == 0 then return (runs, g, true)
  let (g, ok) ← if na ≤ nb then mergeLo lt r (p.base + k) na nb g else mergeHi lt r (p.base + k) na nb g
  return (runs, g, ok)

/-- `powerloop`: how deep the merge of two runs, `n1` items from `s1` on and the `n2` that follow, stands in the tree of the merges of `n` items. -/
partial def power (s1 n1 n2 n : Nat) : Nat := go (2 * s1 + n1) (2 * s1 + n1 + n1 + n2) 1
where
  go (a b k : Nat) : Nat :=
    if a ≥ n then go (2 * (a - n)) (2 * (b - n)) (k + 1)
    else if b ≥ n then k
    else go (2 * a) (2 * b) (k + 1)

/-- `merge_compute_minrun` -/
partial def minRun (n : Nat) (more : Nat := 0) : Nat := if n < 64 then n + more else minRun (n / 2) (more ||| n % 2)

/-- The numbers of `n` items in their order; false if an exception ended the sort before. -/
def sort (n : Nat) (lt : Lt) : BaseIO (Array Nat × Bool) := do
  let r : Items ← IO.mkRef (Array.range n)
  let ok ← if n < 2 then pure true else act r
  return (← r.get, ok)
where
  act (r : Items) : BaseIO Bool := do
    let least := minRun n
    let mut runs : Array Run := #[]
    let mut g := minGallop
    let mut lo := 0
    while lo < n do
      let some (k, down) ← countRun lt (← r.get) lo n | return false
      let from_ := lo
      if down then r.modify (turn · from_ (from_ + k))
      let mut len := k
      if k < least then
        len := min least (n - lo)
        if !(← binarySort lt r lo (lo + len) (lo + k)) then return false
      -- `found_new_run`
      if runs.size > 0 then
        let last := runs.back!
        let p := power last.base last.len len n
        while runs.size > 1 && runs[runs.size - 2]!.power > p do
          let (runs', g', ok) ← mergeAt lt r runs g (runs.size - 2)
          if !ok then return false
          runs := runs'
          g := g'
        runs := runs.modify (runs.size - 1) ({ · with power := p })
      runs := runs.push { base := lo, len }
      lo := lo + len
    -- `merge_force_collapse`
    while runs.size > 1 do
      let i := runs.size - 2
      let i := if i > 0 && runs[i - 1]!.len < runs[i + 1]!.len then i - 1 else i
      let (runs', g', ok) ← mergeAt lt r runs g i
      if !ok then return false
      runs := runs'
      g := g'
    return true

end LeanPython.VM.Timsort
