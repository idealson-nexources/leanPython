/- C API: the part of the collector that looks at objects of C (see `VM/Gc.lean`). `tp_traverse` runs before the search, which only reads the
graph made here. Nodes: the objects that C tracks, and the mirrors met on the way. What is not recognised counts as held from elsewhere. -/
import LeanPython.VM.Capi.Mem
import LeanPython.VM.Capi.Buffer
import LeanPython.VM.Capi.Frame
import LeanPython.VM.Capi.Weak
import LeanPython.VM.Capi.Dict
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32)

/-- Growing arrays of words: [number, room, address, 1 once there was no memory]. When there is no more, what finds no room is left out; there is room for
one node at least, in the array of nodes, as long as this did not happen. -/
@[extern c inline "({ extern void* realloc(void*, size_t); size_t* v_ = (size_t*)#1; if (v_[0] + 8 > v_[1] && !v_[3]) { size_t n_ = v_[1] ? 2 * v_[1] : 1024, p_ = (size_t)realloc((void*)v_[2], 8 * n_); \
  if (p_) { v_[1] = n_; v_[2] = p_; } else v_[3] = 1; } if (v_[0] < v_[1]) ((size_t*)v_[2])[v_[0]++] = #2; lean_box(0); })"]
private opaque pushPrim (v x : USize) : BaseIO Unit
@[noinline] private def pushWord (v x : USize) : BaseIO Unit := pushPrim v x
/-- `visitproc`: note the object. -/
@[export PyLean_gc_visit] def gcVisit (q arg : USize) : BaseIO UInt32 := do
  if q != 0 then pushWord arg q
  return 0
@[extern c inline "({ extern uint32_t PyLean_gc_visit(size_t, size_t); (size_t)PyLean_gc_visit; })"] private opaque visitPrim (u : Unit) : USize
@[noinline] private def visitProc : USize := visitPrim ()
@[extern c inline "((size_t)lean_get_external_class(#1))"] private opaque classOf (g : @& Guard) : BaseIO USize

private def nodeSize : USize := 56

/-- Items that an object lent to C code. -/
private def lentRefs (p out : USize) : BaseIO Unit := do
  let e ← peek (extraAt p)
  if e != 0 then for (_, q) in (← ((← getU e).ref Extra).get).lent.toArray do if !neg32 (← peek q) then pushWord out q
/-- Fields that own a reference, for the blocks that `moreFill` fills (see what each `moreFree` releases). -/
private def moreOwned (v : Value) : BaseIO (List USize) := do
  match v with
  | .bi _ 0 _ | .meth _ (.bi ..) _ => return [Off.cfunc.m_self, Off.cfunc.m_module]
  | .func _ => return [Off.func.func_globals, Off.func.func_builtins, Off.func.func_name, Off.func.func_qualname, Off.func.func_code,
      Off.func.func_defaults, Off.func.func_kwdefaults, Off.func.func_closure]
  | .obj c _ (.opq _) => return if isCls c cellT then [cellRef] else []
  | _ => return match v.prim with
    | .mview _ => [viewAt + Off.buf.obj]
    | .weak _ => [wrCallback]
    | _ => []
/-- The fields of a block that `unlinkMirror` empties: like the C types that have no `tp_clear`, tuples are left out. -/
private def clearable (p fl : USize) : BaseIO (List USize) := do
  let word ← peek (wordAt p)
  if fl &&& (fTuple ||| fList) != 0 then return []
  if word == 0 then return ← rawFields (← tyOf p)
  let v ← getV word
  if v.prim matches .mview _ then return []
  return ownedFields fl v ++ (← moreOwned v)
/-- References that a mirror owns, but for that to its type. -/
private partial def mirrorRefs (p fl out : USize) : BaseIO Unit := do
  let each (at_ n : USize) : BaseIO Unit := do
    for i in [0:n.toNat] do
      let q ← peek (at_ + i.toUSize * 8)
      if q != 0 then pushWord out q
  let word ← peek (wordAt p)
  if fl &&& fTuple != 0 then each (p + Off.tuple.ob_item) (← peek (p + Off.var.ob_size))
  else if fl &&& fList != 0 then each (← peek (p + Off.list.ob_item)) (← peek (p + Off.var.ob_size))
  else if word != 0 then
    let v ← getV word
    for o in ownedFields fl v ++ (← moreOwned v) do each (p + o) 1
  else for o in ← rawFields (← tyOf p) do each (p + o) 1
  lentRefs p out
/-- Attributes that an object of C keeps for Lean, or 0. -/
private def attrsOf (p : USize) : BaseIO USize := do
  let ty ← tyOf p
  if (← flagsOf ty) &&& fAttrs != 0 then return ← peek (extraAt p)
  match ← weakAttrs p ty with
  | 0 => return 0
  | q => peek q
/-- The collector has emptied the attributes of an object that is about to be freed: its functions find an empty dict. -/
private def mend (p : USize) : BaseIO Unit := do
  let w ← attrsOf p
  if w != 0 && w &&& 1 == 0 then if (← peek (w + 8)) == 1 then ((← getU w).ref Dict).set Dict.empty
/-- Lean objects that a node owns. -/
private def leanRefs (p fl out : USize) : BaseIO Unit := do
  let own (w : USize) : BaseIO Unit := do if w != 0 && w &&& 1 == 0 then pushWord out w
  let copy : BaseIO Unit := do
    if fl &&& fList != 0 then
      let n ← nodeOf p
      if n != 0 then own (← peek (n + 24))
  if fl &&& fMirror != 0 then
    own (← peek (wordAt p))
    if (← tyOf p) == cellTyP () then own (← peek (cellSeen p))
    copy
  else
    if fl &&& fPayload != 0 then copy
    own (← peek (wordAt p))
    own (← attrsOf p)

/-- See `Gc.CWorld.graph`. -/
partial def graphOf (held : Array USize) : BaseIO USize := do
  if (← peek (nextAt gcHead)) == 0 then return 0
  let nodes ← calloc 32
  let edges ← calloc 32
  if nodes == 0 || edges == 0 then
    cfree nodes; cfree edges
    return Gc.noGraph
  let lacks : BaseIO Bool := return (← peek (nodes + 24)) + (← peek (edges + 24)) != 0
  let addNode (p refs native waits : USize) : BaseIO USize := do
    let i := (← peek nodes) / 7
    for w in [p, refs, 0, 0, 0, native, waits] do pushWord nodes w
    poke (workAt p) (((← peek (workAt p)) &&& doneBit) ||| i)
    return i
  let refsOf (p : USize) : BaseIO USize := do
    let n ← peek p
    -- one that is being freed is left alone
    return if n == 0 || neg32 n then (1 : USize) <<< 40 else n
  let mut p ← peek (nextAt gcHead)
  while p != 0 do
    let ty ← tyOf p
    let waits := (← peek (ty + Off.ty.tp_finalize)) != 0 && (← peek (workAt p)) &&& doneBit == 0
    -- an object may say that it is not to be collected for now, as a greenlet that waits: it is reached from outside
    let is ← peek (ty + Off.ty.tp_is_gc)
    let now ← if is == 0 then pure true else pure ((← callRaw is p).toUInt32 != 0)
    let refs ← if now then refsOf p else pure ((1 : USize) <<< 40)
    discard <| addNode p refs 1 (if waits then 1 else 0)
    if ← lacks then break
    p ← peek (nextAt p)
  let nodeAt (i : USize) : BaseIO USize := return (← peek (nodes + 16)) + nodeSize * i
  let lookup (q : USize) : BaseIO (Option USize) := do
    let i := (← peek (workAt q)) &&& ~~~doneBit
    if i < (← peek nodes) / 7 then if (← peek (← nodeAt i)) == q then return some i
    return none
  let less (i : USize) : BaseIO Unit := do
    let n ← nodeAt i
    poke (n + 8) ((← peek (n + 8)) - 1)
  for q in held do if let some i ← lookup q then less i
  let rec go (i : USize) : BaseIO Unit := do
    if ← lacks then return
    if i < (← peek nodes) / 7 then
      let p ← peek (← nodeAt i)
      let ty ← tyOf p
      let fl ← flagsOf ty
      let first ← peek edges
      if fl &&& fMirror != 0 then mirrorRefs p fl edges
      else
        let f ← peek (ty + Off.ty.tp_traverse)
        if f != 0 then discard <| callRaw f p visitProc edges
        -- the items of a built-in base, whose `tp_traverse` says nothing
        if fl &&& fPayload != 0 then
          let each (at_ : USize) : BaseIO Unit := do
            for i in [0:(← peek (p + Off.var.ob_size)).toNat] do
              let q ← peek (at_ + i.toUSize * 8)
              if q != 0 then pushWord edges q
          if fl &&& fTuple != 0 then each (p + Off.tuple.ob_item)
          else if fl &&& fList != 0 then each (← peek (p + Off.list.ob_item))
          if fl &&& fAttrs == 0 then lentRefs p edges
      let stop ← peek edges
      -- objects become numbers of nodes
      let rec name (k : USize) : BaseIO Unit := do
        if ← lacks then return
        if k < stop then
          let q ← peek ((← peek (edges + 16)) + 8 * k)
          let e ← do
            if neg32 (← peek q) then pure 0 else
            let fl ← flagsOf (← tyOf q)
            if fl &&& fType != 0 then pure 0
            else if fl &&& (fMirror ||| 0x4000) == 0 then pure 0
            else match ← lookup q with
              | some j => less j; pure (2 * j + 1)
              | none =>
                if fl &&& fMirror == 0 then pure 0 else
                let j ← addNode q ((← refsOf q) - 1) (if fl &&& fList != 0 || (← peek (extraAt q)) != 0 || !(← clearable q fl).isEmpty then 2 else 0) 0
                pure (2 * j + 1)
          poke ((← peek (edges + 16)) + 8 * k) e
          name (k + 1)
      name first
      leanRefs p fl edges
      let n ← nodeAt i
      poke (n + 16) first
      poke (n + 24) (← peek edges)
      go (i + 1)
  go 0
  let g ← calloc 24
  if (← lacks) || g == 0 then
    cfree (← peek (nodes + 16)); cfree (← peek (edges + 16)); cfree nodes; cfree edges; cfree g
    return Gc.noGraph
  poke g ((← peek nodes) / 7)
  poke (g + 8) (← peek (nodes + 16))
  poke (g + 16) (← peek (edges + 16))
  cfree nodes
  cfree edges
  return g

/-- `malloc` gives back to the system only what is free at its end, where something small may stay for ever after thousands of blocks that are gone. All
that is free in the middle goes too here, for about 1 ms for 30 MB, and 10 µs when there is nothing. What it has at its end stays, up to 1 MB. -/
@[extern c inline "({\n%:ifdef __APPLE__\nextern size_t malloc_zone_pressure_relief(void*, size_t); malloc_zone_pressure_relief(0, 0);\n%:else\nextern int malloc_trim(size_t); malloc_trim(1 << 20);\n%:endif\nlean_box(0); })"]
private opaque trimPrim : BaseIO Unit
@[noinline] private def trim : BaseIO Unit := trimPrim

private def collecting {α : Type} (act : BaseIO α) : BaseIO α := do
  let old ← mine inCollector
  setMine inCollector (some ())
  let r ← act
  setMine inCollector old
  return r
/-- Clear one object, with an exception that it would leave shown. -/
private def clearC (p : USize) : BaseIO Unit := do
  let f ← peek ((← tyOf p) + Off.ty.tp_clear)
  if f != 0 then
    discard <| callRaw f p
    if let some e ← getErr then
      let c ← match ← (clsOf (← tyOf p)).toBaseIO with | .ok c => pure c | .error _ => pure Value.none
      (← unraisableHook.get) e "Exception ignored in tp_clear of " c
/-- A cycle may go through the blocks alone, once the values of Lean are emptied. -/
private def unlinkMirror (p : USize) : BaseIO Unit := do
  let mut out := #[]
  let fl ← flagsOf (← tyOf p)
  for o in ← clearable p fl do
    let q ← peek (p + o)
    poke (p + o) 0
    if q != 0 then out := out.push q
  if (← tyOf p) == cellTyP () then
    let w ← peek (cellSeen p)
    poke (cellSeen p) 0
    dropWord w
  if fl &&& fList != 0 then
    dropNode p
    let its ← peek (p + Off.list.ob_item)
    let size ← peek (p + Off.var.ob_size)
    poke (p + Off.var.ob_size) 0
    for i in [0:size.toNat] do
      let q ← peek (its + i.toUSize * 8)
      if q != 0 then out := out.push q
  let x ← peek (extraAt p)
  if x != 0 then
    let e ← ((← getU x).ref Extra).modifyGet fun e => (e, { e with lent := {}, old := #[] })
    for (_, q) in e.lent do out := out.push q
    out := out ++ e.old
  for q in out do decRef q
private def traversed (p : USize) : BaseIO (Array Value) := do
  let ty ← tyOf p
  let f ← peek (ty + Off.ty.tp_traverse)
  if f == 0 || (← flagsOf ty) &&& fMirror != 0 then return #[]
  let out ← calloc 32
  discard <| callRaw f p visitProc out
  let at_ ← peek (out + 16)
  let mut r := #[]
  for i in [0:(← peek out).toNat] do
    let q ← peek (at_ + i.toUSize * 8)
    -- the type is known already
    if q != ty then if let .ok v ← (fromC q).toBaseIO then r := r.push v
  if at_ != 0 then cfree at_
  cfree out
  return r
/-- Dicts release what they lent and do not have any more, those that were too big for it to be done at once. -/
private def settleAll : BaseIO Unit := do
  let here ← place.get
  for (p, n) in ← keptMods.modifyGet fun a => (a, #[]) do
    let gone ← if n != here then pure false else do
      let w ← peek (wordAt p)
      if w == 0 then pure true else if let .module r := ← getV w then pure !(← inModules r) else pure true
    if gone then decRef p else keptMods.modify (·.push (p, n))
  settleCells (← cellsLent.get).size
  for (p, r) in ← owing.modifyGet fun s => (s.toArray, {}) do
    -- something else may be at this address by now
    let n ← nodeOf p
    if ← (if n == 0 then (· != p) <$> mirrorGet r else (· != 1) <$> peek (n + 64)) then continue
    if ← hasFlag p fDict then if ← lends p then
      incRef p
      if let .ok r ← (dictOf p).toBaseIO then settle p r
      decRef p
private def trackedNow : BaseIO (Array Value) := do
  let mut ps := #[]
  let mut q ← peek (nextAt gcHead)
  while q != 0 do
    -- one that is being freed is left alone
    if (← peek32 q) != 0 then if (← flagsOf (← tyOf q)) &&& fMirror == 0 then ps := ps.push q
    q ← peek (nextAt q)
  let mut out := #[]
  -- the latest is the first of the chain
  for p in ps.reverse do if let .ok v ← (fromC p).toBaseIO then out := out.push v
  return out
initialize startHooks.modify (·.push do
  blockRefs.set traversed
  gcClass.set fun r => do
    let t ← mirrorGet r.raw
    if t == 0 then return none
    let d ← rdCls r
    if d.builtin && !d.native then return none
    return some ((← flagsOf t) &&& 0x4000 != 0)
  blocksOfC.set trackedNow
  let g ← mkRef noneC (← mkU ())
  Gc.cWorld.set <| some {
    refs := ← classOf g
    graph := fun held => do dropKept true; settleAll; sweepNow; syncOutAll.late; collecting (graphOf held)
    free := fun g => do cfree (← peek (g + 8)); cfree (← peek (g + 16)); cfree g
    hold := incRef
    finalize := fun p => between (callFinalizer p)
    clear := fun p => between (collecting (clearC p))
    unlink := fun p => between (collecting (unlinkMirror p))
    release := fun p => do mend p; between (decRef p)
    tidy := trim })

end LeanPython.VM.Capi
