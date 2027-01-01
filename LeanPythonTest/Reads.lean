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
/-- info: 'LeanPython.VM.excT_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms excT_class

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
  (``Any.Classes, `cls_keeps), (``Any.Classes, `newD_keeps), (``Any.Keeping, `cls_keeps), (``Any.Keeping, `newD_keeps), (``Any.Keeping, `initD_keeps),
  (``Any.Hosts, `current_keeps), (``Any.Stands, `code_keeps), (``Any.LeavesOut, `data_keeps), (``Any.LeavesOut, `plain_keeps), (``Any.Core, `usual_keeps),
  (``Any.Stands, `func_same), (``Any.Stands, `built_same), (``Any.Stands, `code_same),
  (``Any.Core, `kind_keeps), (``Any.Core, `same), (``Any.Ground, `look), (``Any.Ground, `sub_keeps), (``Any.Still, `plain_keeps), (``Any.Leaves, `look), (``Any.Locals, `read_keeps)]

run_cmd liftTermElabM do
  let env ← getEnv
  let reads := (← readsOf ``Machine (mkConst ``python)) ++ (← readsOf ``Shop (mkConst ``shop)) ++ (← readsOf ``Base (mkConst ``base))
  if reads.size != 15 then logError m!"steps that are one read of a cell: {reads}"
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
`elemRefs` gives the count of an object: an action that promises nothing, for the counts are not in the world.
-/
@[noinline] def count (a : Array U) : IO Int := return let n := (← elemRefs a 0).toNat; if n < 2 ^ 63 then n else n - 2 ^ 64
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

/-
A read of a `Cell` says that the world is as it was, so nothing may write a `Cell` where no statement stands. The compiler lets go of an object between two statements, and its end writes: `ended` below is
a program for which that would be proved false. What is written so is a `Late`. The functions that C is given for the end of an object, and for the allocator when it finds no more, are found here in the
code of `lean_register_external_class` and `mi_register_deferred_free`, and all that they call is gone through: a global cell that they write must be a `Late`.
-/
/-- The names that `s` has right after `mark`. -/
def namesAfter (s mark : String) : Array String :=
  ((s.splitOn mark).drop 1).toArray.map fun t => String.ofList (t.toList.takeWhile fun c => c.isAlphanum || c == '_')
def codeOf (env : Environment) (n : Name) : String :=
  match getExternAttrData? env n with
  | some d => " ".intercalate (d.entries.map fun | .inline _ p => p | .standard _ f => f | _ => "")
  | none => ""
/-- What `Cell` and `Late` offer to write a cell, and their handles: who has one may write by it. -/
def writers : Array Name := #[``Cell.set, ``Cell.modify, ``Cell.modifyGet, ``Cell.take, ``Cell.last, ``Cell.ref, ``Late.set, ``Late.modify, ``Late.modifyGet]
/-- Is there a function or an action in this type, or in what a name in it stands for (`CallFn`)? -/
partial def isCode (env : Environment) (t : Expr) : Bool := (t.find? fun e => e.isForall || match e with
  | .const c _ => c == ``BaseIO || c == ``M || (`LeanPython).isPrefixOf c && match env.find? c with | some (.defnInfo d) => isCode env d.value | _ => false
  | _ => false).isSome
/-- All that runs from `todo` on: the definitions seen, the global cells that they write, and those whose content is a function, which could be any. -/
partial def runs (env : Environment) (exported : Std.HashMap String Name) (todo : List Name) (seen written hooks : NameSet) : NameSet × NameSet × NameSet := Id.run do
  let n :: todo := todo | return (seen, written, hooks)
  let u := privateToUserName n
  if seen.contains n || !(`LeanPython).isPrefixOf u || (``Cell).isPrefixOf u || (``Late).isPrefixOf u then return runs env exported todo seen written hooks
  let mut (todo, written, hooks) := (todo, written, hooks)
  for m in [n ++ `_unsafe_rec, (Compiler.getImplementedBy? env n).getD .anonymous] do if env.contains m then todo := m :: todo
  -- what is C calls some of these too
  let code := codeOf env n
  for (c, m) in exported.toArray do if (code.splitOn c).length > 1 then todo := m :: todo
  if let some v := (env.find? n).bind (·.value? (allowOpaque := true)) then
    if code.isEmpty then
      todo := v.getUsedConstants.toList ++ todo
      for e in (v.getUsedConstants.filter fun c => writers.contains c) do
        -- the cell is the second argument of each, after the type
        for a in subterms v e do if let .const c _ := a.getAppFn then written := written.insert c
      for c in v.getUsedConstants do
        if let some i := env.find? c then if (i.type.isAppOf ``Cell || i.type.isAppOf ``Late) && isCode env i.type.appArg! then hooks := hooks.insert c
  runs env exported todo (seen.insert n) written hooks
where
  subterms (v : Expr) (f : Name) : Array Expr := Id.run do
    let mut out := #[]
    let mut left := [v]
    let mut met : Std.HashSet Expr := {}
    while !left.isEmpty do
      let e :: rest := left | break
      left := rest
      if met.contains e then continue
      met := met.insert e
      if e.isAppOf f && e.getAppNumArgs ≥ 2 then out := out.push e.getAppArgs[1]!
      left := (match e with
        | .app a b => [a, b] | .lam _ a b _ | .forallE _ a b _ => [a, b] | .letE _ a b c _ => [a, b, c] | .mdata _ a | .proj _ _ a => [a] | _ => []) ++ left
    return out

/-- Pieces of C that somebody read for what is said of them, each with the hash of its text: a new one, or one whose text has changed, is to be read again before its number is put here. -/
def asRead (what : String) (found known : Array (Name × UInt64)) : MetaM Unit := do
  for (n, h) in found do unless known.contains (n, h) do logError m!"{n}: C that {what}; read it, then put (`{n}, {h})"
  if found.size != known.size then logError m!"C that {what}: {found.size} pieces, {known.size} were known"

run_cmd liftTermElabM do
  let env ← getEnv
  let mut exported : Std.HashMap String Name := {}
  let mut given : Array String := #[]
  let mut classes := 0
  for (n, _) in env.constants.map₁.toArray do
    if !(`LeanPython).isPrefixOf (privateToUserName n) then continue
    if let some (.str .anonymous e) := getExportNameFor? env n then exported := exported.insert e n
    let code := codeOf env n
    let new := namesAfter code "lean_register_external_class((void(*)(void*))" ++ namesAfter code "(void(*)(void*, b_lean_obj_arg))"
    classes := classes + (code.splitOn "lean_register_external_class(").length - 1
    given := given ++ new ++ namesAfter code "mi_register_deferred_free((mi_deferred_free_fun*)"
  let known := given.toList.eraseDups
  if classes != 3 || known.length != 5 then logError m!"what C calls when an object ends: {classes} kinds of objects, {known}"
  let roots := known.filterMap (exported[·]?)
  if roots.length != known.length then logError m!"some of {known} is no function of Lean"
  let (seen, written, hooks) := runs env exported roots {} {} {}
  let kindOf (n : Name) := (env.find? n).map (·.type.getAppFn.constName?.getD .anonymous)
  let late := written.toArray.filter (kindOf · == some ``Late)
  let other := written.toArray.filter (kindOf · != some ``Late)
  if seen.size < 40 || late.size != 9 then logError m!"{seen.size} definitions, and the cells {late}: nine were known"
  for n in other do logError m!"{n} is written by the end of an object, or by the allocator, between two statements: it must be a Late, not a {kindOf n}"
  for n in hooks.toArray do logError m!"the end of an object runs what {n} holds, which is not known here"
  -- `orderly_state` says that `orderly` leaves the world: nobody may write between two statements the word that it reads
  let orders (s : NameSet) := s.toArray.any fun n => ((codeOf env n).splitOn "lp_pool_[6] =").length > 1
  if orders seen then logError "the end of an object writes what `orderly` reads"
  if !orders (runs env exported [``beOrderly] {} {} {}).1 then logError "the write of what `orderly` reads is not seen"
  -- the search finds a `Cell` that is written, and a hook
  if !(runs env exported [``setObjClass] {} {} {}).2.1.contains ``classLeft then logError "a write is not seen"
  if !(runs env exported [``callKw] {} {} {}).2.2.contains ``callHook then logError "a hook is not seen"
  -- a write of a cell that is no global one (what a variable holds, the field of an object) says nothing above. There is one, of a cell that the same function has just made
  let loose (s : NameSet) := s.toArray.filter fun n => match (env.find? n).bind (·.value? (allowOpaque := true)) with
    | some v => (codeOf env n).isEmpty && v.getUsedConstants.any fun e => writers.contains e && (runs.subterms v e).any (!·.isConst)
    | none => false
  if loose seen != #[``mkU] then logError m!"{loose seen}: a cell that is not global is written by the end of an object (`mkU`, which gives the handle of the cell that it makes, was the only one)"
  if (loose (runs env exported [``modCls] {} {} {}).1).isEmpty then logError "a write of a cell that is not global is not seen"
  -- the C that runs there, piece by piece. None calls back what an extension gave (`tp_dealloc` waits for a statement: `noteDead`), none writes a cell but `attnSwap`, which is given `attention`
  let pieces := seen.toArray.filterMap fun n => let c := codeOf env n; if c.isEmpty then none else some (privateToUserName n, hash c)
  asRead "the end of an object runs" pieces #[
    -- a new cell, the C of `IO.mkRef`; `cellGet` and `owedPrim` stand in its type only
    (`LeanPython.VM.newPrim, 14288476296572802119), (`LeanPython.VM.cellGet, 4133580071886397470), (`LeanPython.VM.owedPrim, 11556497194067098735),
    (`LeanPython.VM.Capi.freePrim, 16675883488311932341), (`LeanPython.VM.orderlyPrim, 10809202487913374108), (`LeanPython.VM.Capi.neg32, 15182563266862680175),
    (`LeanPython.VM.Capi.strayFreePrim, 13941008380979834152), (`LeanPython.VM.Capi.poke, 3670466420850209264), (`LeanPython.VM.Ffi.peek, 3007782573946452560),
    (`LeanPython.VM.Capi.dropPrim, 8599112589497912906), (`LeanPython.VM.attnSwap, 17846823803353915529), (`LeanPython.VM.Capi.tablePrim, 11107620387086316630),
    (`LeanPython.VM.Capi.straysPrim, 18228634297904537538), (`LeanPython.VM.keepAsidePrim, 6682374082144125551), (`LeanPython.VM.fromWord, 2974686453376976318)]
  for n in seen.toArray do
    let code := codeOf env n
    if (code.splitOn "lean_apply").length > 1 || (code.splitOn "))(").length > 1 && (code.splitOn "(*)(").length > 1 then logError m!"{n} calls a function that it was given"

/-
A type that says that the world stays is believed of the C beside it. Each of these pieces was read: it takes words out of memory and gives them, or does nothing. It writes nothing, lets go of nothing (whose end could write), makes nothing (the
allocator could), asks nothing that is not in the world (a count, the depth of the stack, a static variable), and does not give the turn to another thread, which would write anything. A new one is to be read, then put here.
-/
run_cmd liftTermElabM do
  let env ← getEnv
  let mut found : Array Name := #[]
  for (n, i) in env.constants.map₁.toArray do
    if !(`LeanPython).isPrefixOf (privateToUserName n) || (codeOf env n).isEmpty then continue
    let stays ← forallTelescopeReducing i.type fun xs r => return r.isAppOf ``Subtype && xs.size > 0 &&
      ((r.getAppArgs[1]!.bindingBody!.find? fun e => e.isAppOfArity ``Eq 3 && e.getAppArgs[2]! == xs.back! && (e.getAppArgs[1]!.find? (·.isConstOf ``ST.Out.state)).isSome).isSome)
    if stays then
      found := found.push n
  asRead "says that the world stays" (found.map fun n => (privateToUserName n, hash (codeOf env n))) #[
    (`LeanPython.VM.plainPrim, 15673325586807624235), (`LeanPython.VM.frameObjPrim, 3204423884850838101), (`LeanPython.VM.usualPrim, 6173579683289369319),
    -- `cellRead` says so of a cell on which nothing is owed: the call of C stands behind the mark 1; `owedPrim` is one byte of the header
    (`LeanPython.VM.owedPrim, 11556497194067098735), (`LeanPython.VM.cellRead, 9670337580910734945),
    (`LeanPython.VM.cellGet, 4133580071886397470), (`LeanPython.VM.orderlyPrim, 10809202487913374108), (`LeanPython.VM.clsKindPrim, 17900079918988223344),
    (`LeanPython.VM.slotReadPrim, 14853704693178696837), (`LeanPython.VM.inMroPrim, 10318335049467037249), (`LeanPython.VM.keepPrim, 8589870492585542527)]

/-
The other types that say something of the world after: that no debt or no list changes, what a write leaves (`Rest`, `Still`, `Lists`, `Wrote`). **This is the whole list of what is believed of C in that way.** Each was read for this: it runs no program and no code of an
extension where nothing is owed, and does not give the turn. What it may call is named; the marks 1, 2, 128 stand before `lp_lent_…` and `lp_watch_…`, `lp_let_go` is Lean (`Release.lean`) and is looked at above, `lp_gc_due` sets two flags, `lp_class_sought` gives a class of an extension its version tag (`Capi/Watch.lean`). Each is tried in `Owed.lean`, and made wrong by `tests/mutants.py`.
-/
run_cmd liftTermElabM do
  let env ← getEnv
  let mut found : Array Name := #[]
  for (n, i) in env.constants.map₁.toArray do
    if !(`LeanPython).isPrefixOf (privateToUserName n) || (codeOf env n).isEmpty then continue
    if ← forallTelescopeReducing i.type fun _ r => return r.isAppOf ``Subtype && (r.getAppArgs[1]!.find? fun e => [``_root_.LeanPython.VM.Lists, ``_root_.LeanPython.VM.Still, ``Rest, ``Wrote].any e.isConstOf).isSome then found := found.push n
  asRead "says what it leaves alone" (found.map fun n => (privateToUserName n, hash (codeOf env n))) #[
    (`LeanPython.VM.Gc.tickPrim, 1713414624795287252), (`LeanPython.VM.aloneFwdPrimW, 4792436095427927533), (`LeanPython.VM.alonePrim, 15901332821507734224),
    (`LeanPython.VM.attnPrimW, 14289778818745177892), (`LeanPython.VM.attrPrim, 10028307368003690402), (`LeanPython.VM.cellSet, 14695832785809733887),
    (`LeanPython.VM.cellTake, 13035211058990412954), (`LeanPython.VM.dictStrPrim, 16305418633847792837), (`LeanPython.VM.dropFramePrim, 14205325827203846381),
    (`LeanPython.VM.enterPrim, 10988669219069351139), (`LeanPython.VM.hasAtPrim, 9506319234351644828), (`LeanPython.VM.heldW, 5772407772382001073),
    (`LeanPython.VM.latePrim, 4133580071886397470), (`LeanPython.VM.leavePrim, 18329790985248772358), (`LeanPython.VM.letGoPrimW, 16940969408532675108),
    (`LeanPython.VM.listNewPrim, 14288476296572802119), (`LeanPython.VM.listSetPrim, 16762615539462780827), (`LeanPython.VM.newPrim, 14288476296572802119),
    (`LeanPython.VM.oneMoreW, 14406607914757109210), (`LeanPython.VM.openPrim, 12913328112045526681), (`LeanPython.VM.putAtPrim, 2538311288107172227),
    (`LeanPython.VM.sameArrPrim, 6547463884906304501), (`LeanPython.VM.sameBytesPrim, 6547463884906304501), (`LeanPython.VM.sameCellPrim, 6547463884906304501),
    (`LeanPython.VM.sameObjPrim, 6547463884906304501), (`LeanPython.VM.sameStrPrim, 6547463884906304501), (`LeanPython.VM.setPosPrimW, 6552928997696748166),
    (`LeanPython.VM.slotIntPrimW, 10435998537234909329), (`LeanPython.VM.slotSetPrim, 17530100291058384528), (`LeanPython.VM.strAtPrimW, 4183587495132172615),
    (`LeanPython.VM.stackPrimW, 11529730272919724266), (`LeanPython.VM.argArrPrim, 12036360082516747661)]
  for n in found do
    for w in ((codeOf env n).splitOn "lp_").drop 1 do
      let w := (w.takeWhile fun c => c.isAlphanum || c == '_').toString
      if !["lent_in", "lent_out", "watch_take", "watch_set", "let_go", "gc_due", "pool_", "find_str", "find_odd", "class_sought"].contains w then logError m!"{n} calls lp_{w}: may it run a program?"

/-- A read, the end of an object, the same read: with a `Cell` for `deadKeys` it was a theorem that both give the same, and this gives 0 and 1. -/
@[noinline] def keyOf (g : Guard) (n : USize) : BaseIO USize := return (← g.key) + n
@[noinline] def ended (k : USize) : BaseIO (Nat × USize × Nat) := do
  let g ← mkGuard k
  let a ← deadKeys.get
  let k ← keyOf g a.size.toUSize
  let b ← deadKeys.get
  return (a.size, k, b.size)
#eval show IO Unit from do
  let (a, _, b) ← ended 4096
  unless b == a + 1 do throw (.userError s!"{a}, then {b}: the object did not end between the reads, this test tells nothing")
#guard_msgs (drop info) in #check_failure (Cell.get_state deadKeys)

/- Nobody outside `Value.lean` takes the handle out of a `Late`: a `Cell` made of it would be read as one. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let home := env.getModuleIdxFor? ``mkLate
  let mut own : Nat := 0
  for (n, i) in env.constants.map₁.toArray do
    unless (`LeanPython).isPrefixOf (privateToUserName n) do continue
    let some v := i.value? (allowOpaque := true) | continue
    if v.getUsedConstants.any fun c => let c := privateToUserName c; (``Late).isPrefixOf c && (c.getString! ∈ ["ref", "mk", "rec", "casesOn", "recOn"]) then
      if env.getModuleIdxFor? n == home then own := own + 1 else logError m!"{n} takes the handle out of a `Late`"
  if own < 5 then logError m!"only {own} uses of the handle of a `Late` in `Value.lean`: the search finds nothing"
