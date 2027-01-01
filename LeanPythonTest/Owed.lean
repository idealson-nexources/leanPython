import Lean
import LeanPython.Interpreter.Core
import LeanPython.VM.Lib
import LeanPython.VM.KernelMemory
import LeanPythonTest.Carries
import LeanPython.VM.KernelDict
/-
What the types of the read, the take and the write of a list promise of their C (`cellRead`, `cellTake`, `listSetPrim`, `VM/Value.lean`), tried on cells that are looked at in another way: the word of the content and the byte of the marks, out of memory.
Of a cell on which nothing is owed to C: it is the one that changes, as said, and no mark 1, 2, 128 of any cell does. Of one on which something is owed: C is called (`lookIn`, `lookOut` take the mark away).
-/
set_option autoImplicit false
open Lean LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

local elab "within " m:ident n:ident : term => do
  Meta.mkConstWithFreshMVarLevels (mkPrivateNameCore m.getId n.getId)

/-- info: 'LeanPython.VM.Kernel.push_wrote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_wrote
/-- info: 'LeanPython.VM.Kernel.read_told' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_told

/-- `WorldMemory`, asked of values that may hold a function of the world, is false, and already where it is asked least: of one cell on which nothing is owed, and of one value (`no_memory`, `Carries.lean`, which also looks at the constructors of `Value`). -/
instance : Nonempty CarriesTest.Bad := ⟨.plain 0⟩
theorem not_of_functions (c : U) (w : World) : ¬ ∀ a : Array CarriesTest.Bad, a.size ≤ 1 → ∃ v, content (Array CarriesTest.Bad) c v = a ∧ Rest c w v := fun all => by
  let f (w : World) : Bool := match (content (Array CarriesTest.Bad) c w)[0]? with | some (CarriesTest.Bad.hook g) => !g w | _ => true
  obtain ⟨v, e, -⟩ := all #[.hook f] (by simp)
  have h : f v = !f v := by
    show (match (content (Array CarriesTest.Bad) c v)[0]? with | some (CarriesTest.Bad.hook g) => !g v | _ => true) = !f v
    rw [e]; rfl
  cases k : f v <;> rw [k] at h <;> cases h

/-- What stands in the cell, and its marks, without any of the functions that are tried. -/
def seen (r : U) : IO (USize × USize) := return (← Ffi.peek (r.raw + 8), (← Ffi.peek r.raw) >>> 48 &&& 255)
def ints (a : Array Value) : Array Int := a.map fun | .int n => n | _ => -1

def tryLists (seed : Nat) : IO Unit := do
  let fail {α : Type} (s : String) : IO α := throw (.userError s!"{seed}: {s}")
  let mut g := mkStdGen seed
  let none_ := (← mkCell (#[] : Array Value)).ref
  let mut cells : Array U := #[]
  let mut model : Array (Array Int) := #[]
  for i in [0:24] do
    let (n, g') := randNat g 0 9; g := g'
    let a := (Array.range n).map fun k => Int.ofNat (100 * i + k)
    cells := cells.push (← mkCell (a.map Value.int)).ref; model := model.push a
  -- some are owed: there is no block of C behind these marks, so that the call finds nothing and takes the mark away
  for i in [0:24] do if i % 4 == 3 then Capi.markCell (cells.getD i none_).raw (if i % 8 == 3 then 1 else 2) 0
  -- and some are known to the collector, whose marks no type speaks of
  for i in [0:24] do if i % 5 == 0 then Capi.markCell (cells.getD i none_).raw 8 0
  for step in [0:600] do
    let (i, g1) := randNat g 0 23; let (what, g2) := randNat g1 0 3; g := g2
    let c := (cells.getD i none_)
    let due ← isDue c
    let before ← cells.mapM seen
    unless due == (before[i]!.2 &&& 131 != 0) do fail "isDue"
    match what with
    | 0 | 1 =>
      let a ← rdList c
      unless ints a == model[i]! do fail s!"step {step}: a read gives {ints a}, {model[i]!} was written"
    | 2 =>
      -- `Spares` (`VM/KernelClient.lean`): `append` leaves the flag as it was, raised or not. No signal and no other thread here
      if step % 3 == 0 then alert
      let (waits, calls) := (← attending, ← hailed)
      match ← (listPush c (.int step)).toBaseIO with | .ok _ => pure () | .error _ => fail "append"
      unless due || ((← attending) == waits && (← hailed) == calls) do fail s!"step {step}: append raised the flag"
      attention.set false
      model := model.modify i (·.push step)
    | _ =>
      let a := (Array.range (step % 7)).map fun k => Int.ofNat (step * k)
      listSet c (a.map Value.int); model := model.set! i a
    let after ← cells.mapM seen
    for j in [0:24] do
      let ((v, m), (v', m')) := (before[j]!, after[j]!)
      if j != i then unless v == v' && m == m' do fail s!"step {step}: the cell {j} changed, {i} was the one"
      else if !due then
        unless m' &&& 131 == 0 do fail s!"step {step}: a mark {m'} stands, of a cell on which nothing was owed"
        if what ≤ 1 then unless v == v' && m == m' do fail s!"step {step}: a read wrote"
      else
        -- a read answers for 1, a write for 2, `append`, which takes out first, for both
        let gone := if what ≤ 1 then 1 else if what == 2 then 3 else 2
        unless m' &&& gone == 0 do fail s!"step {step}: C was not told, the marks were {m}, then {m'}"
    -- a debt again, now and then
    if step % 5 == 0 then Capi.markCell (cells.getD ((step / 5) % 24) none_).raw (if step % 2 == 0 then 1 else 2) 0
  for i in [0:24] do unless ints (← rdList (cells.getD i none_)) == model[i]! do fail s!"at the end, the cell {i}"
#eval do for s in [0:40] do tryLists s

/-
A take, of cells of any kind (`cellTake`): what was there comes out, the same object, and no other cell and no mark changes. The type says so of every kind and says nothing of what is left in the cell; the world before is a witness of it, so that
nothing false follows from it alone. Tried on lists, dicts, sets and classes, each with its neighbours looked at; then the content is put back.
-/
def tryTakes : IO Unit := do
  let fail {α : Type} (s : String) : IO α := throw (.userError s)
  let lists ← (List.range 4).mapM fun (i : Nat) => (mkCell #[Value.int i] : IO _)
  let dicts ← (List.range 4).mapM fun _ => (mkCell Dict.empty.keysOnly : IO _)
  let sets ← (List.range 4).mapM fun _ => (mkCell PSet.empty : IO _)
  let classes ← [listT, dictT, setT, intT].mapM fun v => (do
    match v with
    | .cls r => mkCell (← rdCls r)
    | _ => fail "no class" : IO _)
  let all := (lists.map (·.ref) ++ dicts.map (·.ref) ++ sets.map (·.ref) ++ classes.map (·.ref)).toArray
  for (r, i) in all.zipIdx do if i % 3 == 0 then Capi.markCell r.raw 8 0
  let one {α : Type} (what : String) (c : Cell α) : IO Unit := do
    let before ← all.mapM seen
    let x ← c.take
    let after ← all.mapM seen
    c.set x
    let back ← all.mapM seen
    for j in [0:all.size] do
      let ((v, m), (v', m'), (v'', m'')) := (before[j]!, after[j]!, back[j]!)
      let same := (all.getD j c.ref).raw == c.ref.raw
      unless m == m' && m' &&& 131 == m'' &&& 131 do fail s!"{what}: the marks of the cell {j}: {m}, {m'}, {m''}"
      unless v == v'' do fail s!"{what}: another object came out, or the cell {j} changed"
      unless same || v == v' do fail s!"{what}: a take changed the cell {j}"
  for c in lists do one "list" c
  for c in dicts do one "dict" c
  for c in sets do one "set" c
  for c in classes do one "class" c
#eval tryTakes

/--
What looks for a name in a dict or in an instance, puts a value there, or lets one go (`strAtPrim`, `hasAtPrim`, `putAtPrim`, `attrPrim`, `aloneFwdPrim`, `lp_let_go`): **no list changes** (`Lists`). The lists stand where that C passes: they are the
values of the names, and what is let go holds them; a dict and an instance have them too. Each is also held here, so that none ends. Half of the turns run with the order of CPython on (`orderly`), where `lp_let_go` takes apart what ends.
-/
def tryNames (seed : Nat) : IO Unit := do
  let mut g := mkStdGen seed
  if seed % 2 == 1 then beOrderly
  let lists ← (Array.range 12).mapM fun (i : Nat) => (return (← mkCell #[Value.int i, .int 7]).ref : IO U)
  let none_ := (← mkCell (#[] : Array Value)).ref
  let list (i : Nat) := Value.list (lists.getD i none_)
  let names := (Array.range 12).map fun i => Nm.of s!"n{i}"
  let name (i : Nat) := names.getD i (Nm.of "")
  let d := (← mkCell Dict.empty.keysOnly).ref
  let run {α : Type} (x : M α) : IO α := do match ← x.toBaseIO with | .ok a => pure a | .error _ => throw (.userError "an exception")
  for i in [0:12] do run (putStr d (name i) (list i))
  -- a class that has lists too, and an instance of it
  let ns := (← mkCell Dict.empty.keysOnly).ref
  let attrs := (Array.range 12).map fun i => Nm.of s!"c{i}"
  for i in [0:12] do run (putStr ns (attrs.getD i (Nm.of "")) (list i))
  let .cls base := objectT | throw (.userError "object")
  let cls := (← mkCell (← rdCls base)).ref
  modCls cls ({ · with ns := ns, mro := #[.cls cls, objectT], hasDict := true, builtin := false })
  clsGrew
  let o := Value.obj (.cls cls) d .unbound
  let found (what : String) (v : Value) (i : Nat) : IO Unit := do
    let .list r := v | throw (.userError s!"{what}: not found, so that nothing is tried")
    unless r.raw == (lists.getD i none_).raw || what != "in the class" do throw (.userError s!"{what}: another list")
  for step in [0:400] do
    let (i, g1) := randNat g 0 11; let (j, g2) := randNat g1 0 11; let (what, g3) := randNat g2 0 7; g := g3
    let before ← lists.mapM seen
    let n := name i
    match what with
    | 0 => discard <| (privately LeanPython.VM.strAtPrim) d n.h n.s
    | 1 => discard <| hasAt d i (list j)
    | 2 => run (putStr d n (list j))
    | 3 =>
      found "in the instance" (← ownStr o n.h n.s) i
      let n := attrs.getD i (Nm.of "")
      found "in the class" (← mroStr cls n.h n.s) i
    | 4 => discard <| methStr o n.h n.s
    | 5 =>
      discard <| (within LeanPython.VM.Obj LeanPython.VM.aloneFwdPrim) d
      discard <| dictStr d n.h n.s
      held (← oneMore (list j))
      discard <| (within LeanPython.VM.Eval LeanPython.VM.alone) (list j)
      unless (← argArr (list i) (step % 16)).isEmpty do throw (.userError "an array for arguments is not empty")
      if ← stackLow then throw (.userError "little is left of the stack")
    -- a bound method whose object goes with it: `endOf` takes apart only what has something like that in it
    | 6 => letEnd (.tuple #[list i, .tuple #[list j], .meth (.tuple #[.int step]) .none none])
    | _ =>
      let e := (← mkCell Dict.empty.keysOnly).ref
      run (putStr e n (list i))
      letEnd (.obj objectT e (.tuple #[list j, .meth (.tuple #[.int step]) .none none]))
    let after ← lists.mapM seen
    for k in [0:12] do
      let ((v, m), (v', m')) := (before[k]!, after[k]!)
      unless v == v' && m &&& 131 == m' &&& 131 do throw (.userError s!"{seed}: step {step}, {what}: the list {k} changed, or its marks: {m}, {m'}")
#eval do for s in [0:20] do tryNames s

/--
The variables of a call, the frame that runs, a position, a cell of any kind, and the questions whether two objects are one (`slotSetPrim`, `slotIntPrim`, `openPrim`, `enterPrim`, `leavePrim`, `dropFramePrim`, `setPosPrim`, `cellSet`, `same…Prim`, `attnPrim`, `tickPrim`):
again no list changes, though the lists are the variables and what is written over; and nothing is owed on the cells that are written themselves. Lists are held here too, so that none ends.
-/
def tryCalls (f : U) (seed : Nat) : IO Unit := do
  let mut g := mkStdGen seed
  if seed % 2 == 1 then beOrderly
  let lists ← (Array.range 8).mapM fun (i : Nat) => (return (← mkCell #[Value.int i, .int 7]).ref : IO U)
  let none_ := (← mkCell (#[] : Array Value)).ref
  let list (i : Nat) := Value.list (lists.getD i none_)
  -- a variable, one that a closure has, a number
  let captured := (← mkCell (list 0)).ref
  let vars := (← mkCell #[list 1, .cell captured, .int 5]).ref
  let any := (← mkCell (list 2)).ref
  let pos := (← mkCell (0 : Nat)).ref
  let running := (← mkCell (none : Option Frame)).ref
  let others := #[vars, captured, any, pos, running]
  for step in [0:400] do
    let (i, g1) := randNat g 0 7; let (j, g2) := randNat g1 0 7; let (what, g3) := randNat g2 0 8; g := g3
    let before ← lists.mapM seen
    match what with
    | 0 => slotSet vars 0 (list i)
    | 1 => slotSet vars 1 (list i)
    | 2 => discard <| slotIntPrim vars 2 step; discard <| slotIntPrim vars 0 step
    | 3 => setPosPrim pos step
    | 4 => (any.ref Value).set (list i)
    | 5 =>
      let fr ← openFrame f #[list i, list j] running pos
      -- `NewFrame` (`VM/KernelClient.lean`)
      if lists.any (·.raw == fr.locals.ref.raw) then throw (.userError "the variables of a new frame stand in the cell of a list")
      enterFrame running fr
      leaveFrame running fr
      discard <| dropFrame fr
    | 6 =>
      let fr ← openFrame f #[list i, .tuple #[list j, .meth (.tuple #[.int step]) .none none]] running pos
      slotSet fr.locals.ref 0 (list j)
      discard <| dropFrame fr
    | 7 => if (← sameObj (list i) (list j)).val then throw (.userError "two objects that are one"); discard <| (list i).is (list j)
    | _ => discard attending; discard hailed; Gc.tick 0
    let after ← lists.mapM seen
    for k in [0:8] do
      let ((v, m), (v', m')) := (before[k]!, after[k]!)
      unless v == v' && m &&& 131 == m' &&& 131 do throw (.userError s!"{seed}: step {step}, {what}: the list {k} changed, or its marks: {m}, {m'}")
    for c in others do if (← seen c).2 &&& 131 != 0 then throw (.userError s!"{seed}: step {step}, {what}: a debt on the cell that is written")
private def withFunc (act : U → M Unit) (source := "def f(a, b): return a\n") : BaseIO String := do
  hosted.set true
  hereIsMain
  config.set { argv := #[""] }
  let r ← (do
    start (← libPath)
    runSource source "t.py" none
    let some (.module d) := (← rdDict sysModules).getStr? "__main__" | return "no __main__"
    let .func f ← getattr (.module d) "f" | return "no function"
    act f; return "ok" : M String).toBaseIO
  let r ← match r with | .ok s => pure s | .error e => match ← (formatExc.headline e).toBaseIO with | .ok m => pure m | .error _ => pure "exception"
  discard <| finish.toBaseIO
  return r
/-- What `Unmoved` (`VM/KernelClientSeen.lean`) supposes of a write in a list: what C reads from the variables of a frame, a dict, a function, the stack answers after an `append` as it did before. With the five things that are proved (`Cells.push`). -/
def tryAfter (f : U) (seed : Nat) : IO Unit := do
  let mut g := mkStdGen seed
  let fd ← rdFunc f
  let pos := (← mkCell (0 : Nat)).ref
  let running := (← mkCell (none : Option Frame)).ref
  let name : Nm := "f"; let none_ : Nm := "no such name"
  let same (a b : Value) : BaseIO Bool := return (← sameObj a b).val
  for step in [0:200] do
    let (n, g1) := randNat g 0 20; let (k, g2) := randNat g1 0 3; g := g2
    let xs := (← mkCell ((Array.range n).map fun (i : Nat) => Value.int i)).ref
    let fr ← openFrame f #[.list xs, .tuple #[.int step]] running pos
    let args := #[Value.list xs, .int 1]
    let look := do return (← hasFrameObj fr, ← stackLow, ← usualCall f args #[] tracing.ref Mon.watching.ref, (← argArr (.func f) 2).size, (← tracing.get, ← listOpen.get, ← depth.get, ← recLimit.get))
    let read := do return #[← slotGetPrim fr.locals.ref 0, ← slotGetPrim fr.locals.ref 1, ← dictStr fd.globals name.h name.s, ← dictStr fd.globals none_.h none_.s]
    let before ← look; let was ← read
    unless before.2.2.1 && before.2.2.2.1 == 0 && !before.1 do throw (.userError "the call is not usual")
    for i in [0:k + 1] do
      match ← (listPush xs (if i == 1 then .list xs else .int i)).toBaseIO with | .ok _ => pure () | .error _ => throw (.userError "append")
    let after ← look; let now ← read
    let eq (a b : Array Value) : BaseIO Bool := do
      let mut r := a.size == b.size
      for i in [0:4] do if let (some x, some y) := (a[i]?, b[i]?) then r := r && ((← same x y) || x matches .unbound && y matches .unbound)
      return r
    unless before == after do throw (.userError s!"{seed}, {step}: after append another answer")
    unless ← eq was now do throw (.userError s!"{seed}, {step}: after append a variable or a name reads as something else")
    let fr' ← openFrame f #[.list xs, .int 0] running pos
    unless fr'.globals.raw == fr.globals.raw && fr'.builtins.raw == fr.builtins.raw && fr'.code.info.name == fr.code.info.name && fr'.locals.ref.raw != xs.raw do throw (.userError s!"{seed}, {step}: after append another frame is made")
    unless (← dropFrame fr') matches .clean do throw (.userError s!"{seed}, {step}: after append a frame does not end")
    -- the comparison sees a variable that is written
    slotSet fr.locals.ref 1 (.tuple #[.int (step + 1)])
    if ← eq was (← read) then throw (.userError "the comparison sees nothing")
    -- the list holds itself: emptied, so that it ends
    listSet xs #[]
    unless (← dropFrame fr) matches .clean do throw (.userError s!"{seed}, {step}: the frame does not end")
/-- info: "ok" -/
#guard_msgs in #eval withFunc fun f => do for s in [0:20] do match ← (tryCalls f s).toBaseIO with | .ok _ => pure () | .error e => valueError (toString e)
/-- info: "ok" -/
#guard_msgs in #eval withFunc fun f => do for s in [0:10] do match ← (tryAfter f s).toBaseIO with | .ok _ => pure () | .error e => valueError (toString e)

/-- **What `append_and_count_run` (`VM/KernelClientRun.lean`) asks of the steps of a call, looked at in a real one**: the steps of `steps`, in that order, each answer where it is read. Then the call itself. `loud`: the flag is raised before the look of this number (7: by the `append`), so that an answer has to be another. -/
def tryRun (f : U) (n m : Nat) (same : Bool) (loud : Nat) : IO Unit := do
  let list (n : Nat) : BaseIO U := return (← mkCell ((Array.range n).map fun (i : Nat) => Value.int i)).ref
  let see (what : String) (b : Bool) : IO Unit := unless b do throw (.userError s!"{n}, {m}: {what}")
  let isOne (v : Value) (r : U) : Bool := match v with | .list q => q.raw == r.raw | _ => false
  let calm (k : Nat) : IO Unit := do if loud == k then alert; see s!"the flag, {k}" !(← attending)
  let xs ← list n; let ys ← if same then pure xs else list m
  let v := Value.int 7; let args := #[Value.list xs, Value.list ys, v]
  let d ← depth.get
  see "the call" (← usualCall f args #[] tracing.ref Mon.watching.ref)
  let fr ← openFrame f args curFrame.ref curPos.ref
  let .mk #[.expr (.meth _ p2 (.loc 0 _ _) app #[.loc 2 _ _]), .ret (.call p5 (.glob lenN _) #[.loc 1 _ _])] l _ := fr.code.body | throw (.userError "another program")
  see "append" (app.h == appendH)
  see "a new frame" (fr.locals.ref.raw != xs.raw && fr.locals.ref.raw != ys.raw)
  see "the limit" (d < (← recLimit.get))
  setPosPrim depth.ref (d + 1); enterFrame curFrame.ref fr
  see "tracing" !(← tracing.get)
  calm 1; setPos l[0]!
  see "xs" (isOne (← slotGetPrim fr.locals.ref 0) xs); setPos p2
  calm 2; see "listOpen" !(← listOpen.get)
  see "x" ((← slotGetPrim fr.locals.ref 2) matches .int 7)
  match ← (listPush xs v).toBaseIO with | .ok _ => pure () | .error _ => throw (.userError "append")
  if loud == 7 then alert
  letEnd .none; see "the flag after append" !(← hailed)
  calm 3; setPos l[1]!
  let g ← dictStr fr.globals lenN.h lenN.s
  let g ← if g matches .unbound then dictStr fr.builtins lenN.h lenN.s else pure g
  let .bi _ 0 q := g | throw (.userError "len")
  see "its record" (← rdFn q).one.isSome
  see "ys" (isOne (← slotGetPrim fr.locals.ref 1) ys); setPos p5
  calm 4; see "the stack" !(← stackLow)
  let size := (← rdList ys).size
  calm 5; calm 6
  setPosPrim depth.ref d; see "an object for the frame" !(← hasFrameObj fr)
  setPos fr.callPos; leaveFrame curFrame.ref fr
  see "the end of the frame" ((← dropFrame fr) matches .clean)
  see "the length" (size == if same then n + 1 else m)
  -- the call
  let xs ← list n; let ys ← if same then pure xs else list m
  match ← (callFunc f #[.list xs, .list ys, v] #[]).toBaseIO with
  | .ok (.int k) => see "what the call gives" (k == size)
  | _ => throw (.userError "the call")
  see "what it leaves" ((← rdList xs).size == n + 1 && (← rdList ys).size == size)
/-- info: "ok" -/
#guard_msgs in #eval withFunc (source := "def f(xs, ys, x):\n    xs.append(x)\n    return len(ys)\n") fun f => do
  attention.set false
  for n in [0:20] do for m in [0:20] do for same in [false, true] do match ← (tryRun f n m same 0).toBaseIO with | .ok _ => pure () | .error e => valueError (toString e)
  let d ← depth.get; let fr ← curFrame.get
  for k in [1:8] do
    match ← (tryRun f 3 4 false k).toBaseIO with
    | .ok _ => valueError s!"a flag that is up is not seen, {k}"
    | .error e => unless (toString e).startsWith (if k == 7 then "3, 4: the flag after append" else s!"3, 4: the flag, {k}") do valueError (toString e)
    attention.set false; depth.set d; curFrame.set fr

/--
What is written over, or taken, may hold **the last reference to an object whose end is noted** (an owner, as of an instance with `__del__`; a guard, as of a weak reference), and lists that have debts of their own. Its end writes cells that are `Late`, and the flag `attention`:
no list changes, and no mark. That the flag is raised is why the types say nothing of it.
-/
def tryEnds (seed : Nat) : IO Unit := do
  let mut g := mkStdGen seed
  if seed % 2 == 1 then beOrderly
  let lists ← (Array.range 8).mapM fun (i : Nat) => (return (← mkCell #[Value.int i, .int 7]).ref : IO U)
  let none_ := (← mkCell (#[] : Array Value)).ref
  for i in [0:8] do if i % 4 == 1 then Capi.markCell (lists.getD i none_).raw 1 0 else if i % 4 == 2 then Capi.markCell (lists.getD i none_).raw 2 0
  let c := (← mkCell (#[] : Array Value)).ref
  let mut raised := 0
  for step in [0:300] do
    let (i, g1) := randNat g 0 7; let (what, g2) := randNat g1 0 3; g := g2
    let mut last := Value.list (lists.getD i none_)
    if what == 0 then last := .owned (← mkOwner (← mkU step)) .none
    else if what == 1 then last := .meth (.int step) .none (some (← mkGuard step.toUSize))
    else if what == 2 then last := .list (← mkU #[last])
    listSet c #[last, .list (lists.getD i none_)]
    last := .none
    attention.set false
    let before ← lists.mapM seen
    if step % 3 == 0 then discard <| (c.ref (Array Value)).take; listSet c #[.int step]
    else if step % 3 == 1 then listSet c #[.int step]
    else (c.ref (Array Value)).set #[.int step]
    if ← attending then raised := raised + 1
    unless (← lists.mapM seen) == before do throw (.userError s!"{seed}: step {step}, {what}: the end of what was written over changed a list, or its marks")
    unless (← seen c).2 &&& 131 == 0 && ints (← rdList c) == #[(step : Int)] do throw (.userError s!"{seed}: step {step}: not what was written")
  if raised < 20 then throw (.userError s!"{seed}: nothing ended: {raised}")
#eval do for s in [0:20] do tryEnds s

/--
What is written over holds **an object of an extension**, and a list. If C has other references, one goes; if this was the last, the object waits for the next safe point, and the flag is raised. In neither case does its `tp_dealloc` run here, which might write
in any list: that of this type is no address, so that a call would end the process.
-/
def tryForeign : IO Unit := do
  let fail {α : Type} (s : String) : IO α := throw (.userError s)
  let type ← Capi.calloc 1024
  Capi.poke (type + Capi.Off.ty.tp_dealloc) 1
  let list := (← mkCell #[Value.int 5]).ref
  let c := (← mkCell (#[] : Array Value)).ref
  for (count, what) in [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)] do
    let p ← Capi.calloc 64
    Capi.poke p (Nat.toUSize count); Capi.poke (p + 8) type
    listSet c #[.obj objectT (← mkU Dict.empty) (.owned (← Capi.mkRef p (← mkU Dict.empty)) .none), .list list]
    attention.set false
    let before ← seen list
    if what == 0 then listSet c #[.int 1] else if what == 1 then (c.ref (Array Value)).set #[.int 1] else
      discard <| (c.ref (Array Value)).take
      listSet c #[.int 1]
    unless (← seen list) == before && ints (← rdList c) == #[1] do fail s!"{count}, {what}: a list changed"
    unless (← Ffi.peek p) == 1 do fail s!"{count}, {what}: the references of C: {← Ffi.peek p}"
    unless (← attending) == (count == 1) do fail s!"{count}, {what}: the flag"
    -- those that wait are taken out again, before a safe point calls that address
    unless (← Capi.dropDead (· == p)) == (if count == 1 then 1 else 0) do fail s!"{count}, {what}: how many wait"
    Capi.cfree p
  Capi.cfree type
#eval tryForeign

/-- The mark 128: those who watch are told before a take, and before a write, once, and of the right cell; where it does not stand nobody is called. -/
def tryWatched : IO Unit := do
  let told ← mkCell (#[] : Array (USize × USize))
  let (oldTake, oldSet) := (← watchTake.get, ← watchSet.get)
  watchTake.set fun r => told.modify (·.push (r, 0))
  watchSet.set fun r new => do told.modify (·.push (r, 1)); return new
  let a := (← mkCell #[Value.int 1]).ref
  let b := (← mkCell #[Value.int 2]).ref
  Capi.markCell a.raw 128 0
  for c in [a, b] do
    let x ← (c.ref (Array Value)).take
    listSet c (x.push (.int 3))
    (c.ref (Array Value)).set #[.int 4]
  let got ← told.get
  watchTake.set oldTake; watchSet.set oldSet
  unless got == #[(a.raw, 0), (a.raw, 1), (a.raw, 1)] do throw (.userError s!"those who watch were told {got.map (·.2)}")
#eval tryWatched

/-- A new cell: nothing is owed on it, it holds what it was given, no list changes (`newPrim`, `listNewPrim`). -/
def tryNew : IO Unit := do
  let mut lists : Array U := #[]
  for i in [0:500] do
    let before ← lists.mapM seen
    let c ← if i % 2 == 0 then listNew #[.int i] else mkU #[Value.int i]
    unless (← seen c).2 &&& 131 == 0 && ints (← rdList c) == #[(i : Int)] do throw (.userError s!"{i}: a new cell")
    unless (← lists.mapM seen) == before do throw (.userError s!"{i}: a new cell changed a list")
    lists := lists.push c
#eval tryNew

/- The C of the write of a list is that of `cellSet`, but for the numbers of the arguments. -/
run_cmd do
  let env ← getEnv
  let code (n : String) : String := match env.constants.map₁.toArray.find? fun (m, _) => privateToUserName m == `LeanPython.VM ++ n.toName with
    | some (m, _) => match getExternAttrData? env m with | some d => " ".intercalate (d.entries.map fun | .inline _ p => p | _ => "") | none => ""
    | none => ""
  let general := code "cellSet"
  unless general.length > 100 && (general.replace "#2" "#1").replace "#3" "#2" == code "listSetPrim" do logError "the write of a list is not the general one"
