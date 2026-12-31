import Lean
import LeanPython.VM.Lib
import LeanPython.VM.KernelDefaults
import LeanPython.VM.KernelLenCall
import LeanPython.VM.KernelBind
import LeanPython.VM.KernelMethod
import LeanPython.VM.KernelRemove
import LeanPython.VM.KernelRanged
import LeanPython.VM.KernelWalkModel
import LeanPython.VM.KernelModule
/-
That a read of a cell (`Cell.get`) changes nothing that is told is a theorem, `get_keeps`. No bundle of laws may ask it again.
-/
set_option autoImplicit false
open Lean Elab Command Meta LeanPython.VM LeanPython.VM.Kernel

/-- info: 'LeanPython.VM.Cell.get_state' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms Cell.get_state
/-- info: 'LeanPython.VM.Kernel.python_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms python_reads
/-- info: 'LeanPython.VM.Kernel.Any.Ground.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.Ground.read

/-- The machine, the shop, the base of the interpreter: the steps of these that are one read of a cell, found by the proof. -/
def readsOf (s : Name) (it : Expr) : MetaM (Array Name) := do
  let mut found := #[]
  for f in getStructureFields (← getEnv) s do
    let p ← mkProjection it f
    let yes ← forallTelescopeReducing (← inferType p) fun xs _ => do
      let some w := xs.back? | return false
      unless ← isDefEq (← inferType w) (mkConst ``World) do return false
      let out := mkAppN p xs
      let t ← whnf (← inferType out)
      let after ← if t.isAppOfArity ``Prod 2 then mkAppM ``Prod.snd #[out] else pure out
      unless ← isDefEq (← inferType after) (mkConst ``World) do return false
      let goal ← mkFreshExprMVar (← mkEq after w)
      try
        let left ← goal.mvarId!.applyConst ``Cell.get_state
        for g in left do unless ← g.isAssigned do
          let t ← g.getType
          let some i ← observing? (synthInstance t) | return false
          g.assign i
        return true
      catch _ => return false
    if yes then found := found.push (s ++ f)
  return found
/-- Is `e`, below its binders, that a step of `reads` keeps something, or something said of the world that such a step leaves? -/
def asksRead (reads : Array Name) (e : Expr) : Bool :=
  let one (x : Expr) := x.getAppFn.constName?.any reads.contains
  (e.find? fun e => (e.isAppOfArity ``Stays 3 && !e.appArg!.isLambda && (e.appArg!.find? one).isSome) || (e.isAppOfArity ``Prod.snd 3 && one e.appArg!) || (e.isAppOf ``Step.next && e.getAppArgs.any one)).isSome
/-- The bundles that `n` asks for, through its fields and through the definitions that these name, and those of them that ask for a read. -/
partial def below (env : Environment) (reads : Array Name) (n : Name) (s : NameSet × Array Name) : NameSet × Array Name := Id.run do
  if s.1.contains n || !(`LeanPython.VM.Kernel).isPrefixOf n then return s
  let mut s := (s.1.insert n, s.2)
  let parts : Array Expr := match env.find? n with
    | some (.inductInfo i) => i.ctors.toArray.filterMap fun c => (env.find? c).map (·.type)
    | some (.defnInfo d) => #[d.value]
    | _ => #[]
  for t in parts do
    if n != ``Stays && asksRead reads t then s := (s.1, s.2.push n)
    for c in t.getUsedConstants do s := below env reads c s
  return s

/-- The fields that went away: `(bundle, field)`. The names are theorems now. -/
def gone : Array (Name × Name) := #[(``Any.Core, `untraced_keeps), (``Any.Core, `deep_keeps), (``Any.Core, `limit_keeps), (``Any.Core, `record_keeps), (``Any.Core, `prop_keeps), (``Any.Core, `handled_keeps),
  (``Any.Ground, `read), (``Any.Ground, `other), (``Any.Ground, `outer_keeps), (``Any.Grows, `closed_keeps), (``Any.Still, `untraced_keeps), (``Any.Leaves, `other), (``Any.Locals, `place), (``Any.Hands, `hook_keeps),
  (``Any.Classes, `hook_keeps), (``Any.Classes, `cls_keeps), (``Any.Classes, `newD_keeps), (``Any.Keeping, `hook_keeps), (``Any.Keeping, `cls_keeps), (``Any.Keeping, `newD_keeps), (``Any.Keeping, `initD_keeps),
  (``Any.Hosts, `current_keeps), (``Any.Stands, `code_keeps), (``Any.LeavesOut, `data_keeps)]

run_cmd liftTermElabM do
  let env ← getEnv
  let reads := (← readsOf ``Machine (mkConst ``python)) ++ (← readsOf ``Shop (mkConst ``shop)) ++ (← readsOf ``Base (mkConst ``base))
  if reads.size != 16 then logError m!"steps that are one read of a cell: {reads}"
  -- `Cell.read`, which `rdList` is, may write: nothing of the kind is known of it, and nothing may be
  if reads.contains ``Machine.rdList then logError "`rdList` is not `Cell.get`"
  for asked in [``Any.Core, ``Any.Ground, ``Any.Hosts, ``Any.Writes, ``Any.Cuts, ``Any.Stands, ``Any.LeavesOut, ``Any.Binds, ``Any.Holds, ``Any.Unread, ``Any.Native] do
    let (seen, bad) := below env reads asked ({}, #[])
    if seen.size < 10 then logError m!"{asked}: only {seen.size} definitions seen"
    -- `Any.Ground.data` says that the traceback and the context that are read are told from then on: more than that the read changes nothing
    for b in bad do if b != ``Any.Ground then logError m!"{asked} asks of {b} that a read of a cell changes nothing: it is a theorem (`get_keeps`)"
  for f in getStructureFields env ``Any.Ground do
    let t ← inferType (← mkConstWithFreshMVarLevels (``Any.Ground ++ f))
    if f != `data && asksRead reads t.getForallBody then logError m!"Any.Ground.{f} asks for a read of a cell"
  -- the search finds what it looks for: a bundle that is proved, not asked, and has kept such a field
  if (below env reads ``Any.Inside ({}, #[])).2.isEmpty then logError "the search finds nothing"
  for (b, f) in gone do
    if (getStructureFields env b).contains f then logError m!"{b}.{f} is a field again"
    unless env.contains (b ++ f) || env.contains (`LeanPython.VM.Kernel ++ b.getString!.toName ++ f) do logError m!"{b}.{f}: the theorem is gone too"

/-
What is believed of the line of C behind `Cell.get` (`cellGet`, `VM/Value.lean`), tried: the cell gives the same object each time, each read that is kept counts one reference, and once they are let go of the count is what it was.
For an object of one thread, for one that threads share (`Runtime.markMultiThreaded`: its count goes down from -1, in atomic steps) and with four threads that read one cell at once, which no program of Python does; for one that never ends, whose count
stays 0; and for a number.
`elemRefs`, a function without an action, gives the count of an object: the counts are not in the world, nor anywhere in the logic.
-/
@[noinline] def count (a : Array U) : IO Int := return let n := (elemRefs a 0).toNat; if n < 2 ^ 63 then n else n - 2 ^ 64
unsafe def tried : IO Unit := do
  for (mark, step) in [("one thread", 1), ("shared", -1), ("persistent", 0)] do
    let u := (← mkCell 5).ref
    let u ← if mark == "shared" then Runtime.markMultiThreaded u else if mark == "persistent" then Runtime.markPersistent u else pure u
    let at_ := ptrAddrUnsafe u
    let holder := #[u]
    let c ← mkCell u
    let before ← count holder
    unless (if step == 0 then before == 0 else before * step > 0) do throw (.userError s!"{mark}: the count is {before}, this test tells nothing")
    let mut kept := #[]
    for _ in [0:1000] do kept := kept.push (← c.get)
    unless kept.all (ptrAddrUnsafe · == at_) do throw (.userError s!"{mark}: another object")
    let during ← count holder
    unless during == before + 1000 * step do throw (.userError s!"{mark}: {before}, then {during}")
    if kept.size != 1000 then throw (.userError "lost")
    kept := #[]
    unless (← count holder) == before do throw (.userError s!"{mark}: a reference is left")
    if mark == "shared" then
      let read : BaseIO Bool := do
        let mut same := true
        for _ in [0:200000] do same := same && ptrAddrUnsafe (← c.get) == at_
        return same
      let all ← (List.range 4).mapM fun _ => (IO.asTask (prio := .dedicated) read : BaseIO _)
      for t in all do unless ← IO.ofExcept t.get do throw (.userError "a thread read something else")
      unless (← count holder) == before do throw (.userError s!"four threads: {before}, then {← count holder}")
    unless ptrAddrUnsafe (← c.take) == at_ do throw (.userError s!"{mark}: the content changed")
    c.set u
  let n ← mkCell (7 : Nat)
  for _ in [0:1000] do unless (← n.get) == 7 do throw (.userError "a number")
#eval tried
