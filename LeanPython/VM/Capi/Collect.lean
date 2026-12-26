/- C API: the part of the collector that looks at objects of C (see `VM/Gc.lean`). `tp_traverse` runs before the search, which only reads the
graph made here. Nodes: the objects that C tracks, the mirrors that hold others and that C has not given back, and the mirrors met on the way. What is not
recognised counts as held from elsewhere. -/
import LeanPython.VM.Capi.Mem
import LeanPython.VM.Capi.Buffer
import LeanPython.VM.Capi.Frame
import LeanPython.VM.Capi.Weak
import LeanPython.VM.Capi.Dict
import LeanPython.VM.Capi.Num
import LeanPython.VM.Lib.Sys
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32)

/-- `visitproc`: note the object. -/
@[export PyLean_gc_visit] def gcVisit (q arg : USize) : BaseIO UInt32 := do
  if q != 0 then pushWord arg q
  return 0
@[extern c inline "({ extern uint32_t PyLean_gc_visit(size_t, size_t); (size_t)PyLean_gc_visit; })"] private opaque visitPrim (u : Unit) : USize
@[noinline] private def visitProc : USize := visitPrim ()
@[extern c inline "({ extern size_t PyLean_noTraverse(size_t, size_t, size_t); (size_t)PyLean_noTraverse; })"] private opaque noTraversePrim (u : Unit) : USize
@[noinline] private def noTraverseP : USize := noTraversePrim ()
@[extern c inline "({ extern size_t PyLean_noClear(size_t); (size_t)PyLean_noClear; })"] private opaque noClearPrim (u : Unit) : USize
@[noinline] private def noClearP : USize := noClearPrim ()
/-- The function `f` of a metaclass, 0 if it is that of `type`, `none`. -/
private def ownOf (f none : USize) : BaseIO USize := return if f == none then 0 else f
@[extern c inline "((size_t)lean_get_external_class(#1))"] private opaque classOf (g : @& Guard) : BaseIO USize

private def nodeSize : USize := 56

/-- Items that an object lent to C code. -/
private def lentRefs (p out : USize) : BaseIO Unit := do
  let e ← peek (extraAt p)
  if e != 0 then
    let e ← ((← getU e).ref Extra).get
    for (_, q) in e.lent.toArray do if !neg32 (← peek q) then pushWord out q
    for q in e.old do if !neg32 (← peek q) then pushWord out q
/-- Fields that own a reference, for the blocks that `moreFill` fills (see what each `moreFree` releases). -/
private def moreOwned (v : Value) : BaseIO (List USize) := do
  match v with
  | .bi _ 0 _ => return [Off.cfunc.m_self, Off.cfunc.m_module]
  | .meth _ (.bi _ k _) _ => return if k != 2 && k < 8 then [Off.cfunc.m_self, Off.cfunc.m_module] else []
  | .func _ => return [Off.func.func_globals, Off.func.func_builtins, Off.func.func_name, Off.func.func_qualname, Off.func.func_code,
      Off.func.func_defaults, Off.func.func_kwdefaults, Off.func.func_closure, Off.func.func_module, Off.func.func_annotations]
  | .obj c _ (.opq _) => return if isCls c cellT then [cellRef] else if isCls c instanceMethodT then [Off.meth.im_func] else []
  | _ => return match v.prim with
    | .mview _ => [viewAt + Off.buf.obj]
    | .weak _ => [wrCallback]
    | _ => []
/-- What the type of a class written in Python owns, but for its texts, which hold nothing. -/
private def typeFields : List USize := [Off.ty.tp_base, Off.ty.tp_bases, Off.ty.tp_mro, Off.ty.tp_dict, Off.ht.ht_slots]
/-- The fields of a block that `unlinkMirror` empties: like the C types that have no `tp_clear`, tuples are left out. -/
private def clearable (p fl : USize) : BaseIO (List USize) := do
  let word ← peek (wordAt p)
  if fl &&& (fTuple ||| fList) != 0 then return []
  if word == 0 then return ← rawFields (← tyOf p)
  let v ← getV word
  if v.prim matches .mview _ then return []
  return ownedFields fl v ++ (← moreOwned v)
/-- Has this mirror anything for `unlinkMirror`? -/
private def holds (p fl : USize) : BaseIO Bool := do
  if fl &&& (fList ||| fType) != 0 then return true
  if (← peek (extraAt p)) != 0 then return true
  return !(← clearable p fl).isEmpty
/-- References that a mirror owns, but for that to its type. -/
private def mirrorRefs (p fl out : USize) : BaseIO Unit := do
  if fl &&& fType != 0 then
    for o in typeFields do pushWords out (p + o) 1
    return
  let word ← peek (wordAt p)
  if fl &&& fTuple != 0 then pushWords out (p + Off.tuple.ob_item) (← peek (p + Off.var.ob_size))
  else if fl &&& fList != 0 then pushWords out (← peek (p + Off.list.ob_item)) (← peek (p + Off.var.ob_size))
  else if word != 0 then
    let v ← getV word
    for o in ownedFields fl v do pushWords out (p + o) 1
    for o in ← moreOwned v do pushWords out (p + o) 1
  else for o in ← rawFields (← tyOf p) do pushWords out (p + o) 1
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
/-- Put `x` into the cell `r` if the collector emptied it. The block of a list, a dict or a set is told, as when Lean changes it. Those who watch a dict are
not: their code cannot run now, and the end of the dict is told later. -/
@[noinline] private def putBack {α : Type} (r : U) (x : BaseIO α) : BaseIO Unit := do
  if ← emptied r.raw then
    poke (r.raw + 8) (← ownPrim (← x))
    if ← marked r.raw 2 then (← lentOut.get) r.raw
/-- The collector has emptied the cells of this value, which C code still has: they get what `tp_clear` leaves in CPython. `old`: what was in the first.
The state of an object that only its own module knows (`opq`) stays empty. -/
private partial def leaveVoid (v : Value) (old : USize) : BaseIO Unit := do
  let was := old != 0 && old &&& 1 == 0
  match v with
  | .dict r | .module r => putBack r (pure Dict.empty)
  | .list r => putBack r (pure (#[] : Array Value))
  | .set r | .fset r => putBack r (pure PSet.empty)
  | .func r => if was then putBack r do
    let d : FuncData ← getPrim old
    -- code of C may still call it: it finds nothing
    return { code := d.code, defaults := #[], caps := ← d.caps.mapM fun _ => return .cell (← mkU Value.unbound), globals := ← mkU Dict.empty, attrs := ← mkU Dict.empty
             doc := .none, module := .none, builtins := ← mkU Dict.empty : FuncData }
  | .obj _ attrs p =>
    putBack attrs (pure Dict.empty)
    leaveVoid p 0
  | .owned _ p => leaveVoid p 0
  | .exc r => putBack r (pure ({} : ExcData))
  | .desc _ r => if was then putBack r do
    let d : DescData ← getPrim old
    return ({ name := d.name, owner := .none } : DescData)
  | .prop r => putBack r (pure ({} : PropData))
  | .staticm r | .classm r => putBack r (pure Value.none)
  | .weak r => putBack r (pure ({} : WeakData))
  | .iter _ r => putBack r (pure Iter.done)
  | .gen _ r => if was then putBack r do
    let d : GenState ← getPrim old
    return { frame := d.frame, stack := [], status := .done, name := d.name, qual := d.qual, closed := true : GenState }
  | .dview _ r => putBack r (pure Dict.empty)
  | .mproxy v => leaveVoid v 0
  | _ => pure ()
private def ownWord (out w : USize) : BaseIO Unit := do if w != 0 && w &&& 1 == 0 then pushWord out w
/-- Lean objects that a node owns. -/
private def leanRefs (p fl out : USize) : BaseIO Unit := do
  if fl &&& fType != 0 then return ← ownWord out (← peek (p + Off.ty.tp_cache))
  if fl &&& fList != 0 then if fl &&& (fMirror ||| fPayload) != 0 then
    let n ← nodeOf p
    if n != 0 then ownWord out (← peek (n + 24))
  ownWord out (← peek (wordAt p))
  if fl &&& fMirror != 0 then
    if (← tyOf p) == cellTyP () then ownWord out (← peek (cellSeen p))
  else ownWord out (← attrsOf p)

-- The graph: two growing arrays of words, `nodes` and `edges`. There may be a node for each of some hundred thousand blocks: nothing is allocated for one.
private def lacks (nodes edges : USize) : BaseIO Bool := return (← peek (nodes + 24)) + (← peek (edges + 24)) != 0
private def graphNode (nodes p refs native waits : USize) : BaseIO USize := do
  let i := (← peek nodes) / 7
  pushWord nodes p; pushWord nodes refs; pushWord nodes 0; pushWord nodes 0; pushWord nodes 0; pushWord nodes native; pushWord nodes waits
  poke (workAt p) (((← peek (workAt p)) &&& doneBit) ||| i)
  return i
/-- References to an object that are to be explained. -/
private def refsOf (p fl : USize) : BaseIO USize := do
  let n ← peek p
  -- one that is being freed is left alone
  if n == 0 || neg32 n then return (1 : USize) <<< 40
  -- see `noteAwake`
  if fl &&& fType != 0 then return n - (← peek (extraAt p)) else return n
private def nodeAt (nodes i : USize) : BaseIO USize := return (← peek (nodes + 16)) + nodeSize * i
private def noNode : USize := 0 - 1
/-- Number of the node of an object, or `noNode`. -/
private def numberOf (nodes q : USize) : BaseIO USize := do
  let i := (← peek (workAt q)) &&& ~~~doneBit
  if i < (← peek nodes) / 7 then if (← peek (← nodeAt nodes i)) == q then return i
  return noNode
/-- A reference is explained. -/
private def less (nodes i : USize) : BaseIO Unit := do
  let n ← nodeAt nodes i
  poke (n + 8) ((← peek (n + 8)) - 1)
/-- The edges from `k` to `stop`, which are objects, become numbers of nodes. -/
private partial def nameEdges (nodes edges k stop : USize) : BaseIO Unit := do
  if ← lacks nodes edges then return
  if k < stop then
    let q ← peek ((← peek (edges + 16)) + 8 * k)
    let e ← if neg32 (← peek q) then pure 0 else do
      let fl ← flagsOf (← tyOf q)
      -- most types stay for ever
      let type ← if fl &&& fType == 0 then pure false else pure ((← flagsOf q) &&& fOurs != 0)
      if fl &&& fType != 0 && !type then pure 0
      else if fl &&& (fMirror ||| 0x4000) == 0 then pure 0
      else
        let j ← numberOf nodes q
        if j != noNode then
          less nodes j
          pure (2 * j + 1)
        else if fl &&& fMirror == 0 && !type then pure 0 else
          let j ← graphNode nodes q ((← refsOf q fl) - 1) (if ← holds q fl then 2 else 0) 0
          pure (2 * j + 1)
    poke ((← peek (edges + 16)) + 8 * k) e
    nameEdges nodes edges (k + 1) stop
/-- The edges of the nodes from `i` on, and of those that come on the way. -/
private partial def fillNodes (nodes edges i : USize) : BaseIO Unit := do
  if ← lacks nodes edges then return
  if i < (← peek nodes) / 7 then
    let p ← peek (← nodeAt nodes i)
    let ty ← tyOf p
    let fl ← flagsOf ty
    let first ← peek edges
    if fl &&& (fMirror ||| fType) != 0 then
      mirrorRefs p fl edges
      -- a class whose metaclass is written in C, or has slots, holds more: the type is among what that function visits
      let f ← if fl &&& fType == 0 then pure 0 else ownOf (← peek (ty + Off.ty.tp_traverse)) noTraverseP
      if f != 0 then discard <| callRaw f p visitProc edges
      else if fl &&& fOurs != 0 then pushWord edges ty
    else
      let f ← peek (ty + Off.ty.tp_traverse)
      if f != 0 then discard <| callRaw f p visitProc edges
      -- the items of a built-in base, whose `tp_traverse` says nothing
      if fl &&& fPayload != 0 then
        if fl &&& fTuple != 0 then pushWords edges (p + Off.tuple.ob_item) (← peek (p + Off.var.ob_size))
        else if fl &&& fList != 0 then pushWords edges (← peek (p + Off.list.ob_item)) (← peek (p + Off.var.ob_size))
        if fl &&& fAttrs == 0 then lentRefs p edges
    nameEdges nodes edges first (← peek edges)
    leanRefs p fl edges
    let n ← nodeAt nodes i
    poke (n + 16) first
    poke (n + 24) (← peek edges)
    fillNodes nodes edges (i + 1)
/-- The blocks where the search begins, besides the objects that C tracks: those that C or other blocks hold and that may hold others, with the types of the
classes written in Python, which are also noted in `types`. A sleeping block has a reference to its type for as long as it is there, which keeps nothing
alive: how many there are is written in the word -8 of the type. -/
private def noteAwake (awake types : USize) : BaseIO Unit := do
  let places ← tableOp 0 4 0 0
  let mut i ← tableOp 0 3 0 0
  while i < places do
    let p ← tableOp 0 6 i 0
    let ty ← tyOf p
    let fl ← flagsOf ty
    if fl &&& fType != 0 then
      if (← flagsOf p) &&& fOurs != 0 then
        pushWord awake p
        pushWord types p
    else if ← asleep p then
      if fl &&& fOurs != 0 then poke (extraAt ty) ((← peek (extraAt ty)) + 1)
    else if fl &&& fMirror != 0 && fl &&& (fInt ||| fBytes ||| fStr ||| fTuple) == 0 then pushWord awake p
    i ← tableOp 0 3 (i + 1) 0
/-- How many references to the type `p` of a class written in Python say again what Lean's own references say: those of the instances, whose class Lean has too, and
those of the blocks of Lean values, the bases and the order of the bases of classes among them. For `sys.getrefcount`: every block is looked at. -/
def saidTwice (p : USize) : BaseIO Nat := do
  let out ← newWords
  if out == 0 then return 0
  let mut n := 0
  for which in [0, 1] do
    let places ← tableOp which 4 0 0
    let mut i ← tableOp which 3 0 0
    while i < places do
      let q ← if which == 0 then tableOp 0 6 i 0 else tableOp 1 5 i 0
      let ty ← tyOf q
      let fl ← flagsOf ty
      let mirror := fl &&& (fMirror ||| fType) != 0
      -- types are in both tables
      if ty == p && (which == 0 || !mirror) then n := n + 1
      if mirror && which == 0 then if !(← asleep q) then
        poke out 0
        mirrorRefs q fl out
        let at_ ← peek (out + 16)
        for k in [0:(← peek out).toNat] do if (← peek (at_ + 8 * k.toUSize)) == p then n := n + 1
      i ← tableOp which 3 (i + 1) 0
  dropWords out
  cfree out
  return n
/-- For `sys.getrefcount`: how many references C has, besides those that Lean's own count shows. -/
initialize cRefs.set fun v => do
  let n ← nativeOf v
  let key ← keyOf v
  let p ← if n != 0 then pure n else if key != 0 then mirrorGet key else pure 0
  if p == 0 then return 0
  let c ← peek32 p
  -- the block of a class stays as long as the class, and holds it
  if c == 0 || c ≥ 0x7FFFFFFF then return if n == 0 && v matches .cls _ then -1 else 0
  -- that of a class written in Python ends with it: one is Lean's, one is that of the block to the class
  if v matches .cls _ then
    let fl ← flagsOf p
    if fl &&& fOurs != 0 then return (c.toNat : Int) - 2 - (← saidTwice p)
    -- one made by C while it runs: its instances hold it, and so does what Lean has of them
    if fl &&& ((1 : USize) <<< 9) != 0 then return (c.toNat : Int) - 1 - (← saidTwice p)
  -- blocks of closure cells that hold it have a reference to the block and one to the value, for the only one that the cell itself has
  let mut c : Int := c.toNat
  let cells ← cellsLent.get
  if cells.size ≤ 1000 then for q in cells do if (← peek (q + 16)) == p then c := c - 2
  -- one is Lean's; an object of C has a second word that knows its attributes, and its block or its dict may have a third one
  if n == 0 then return c - 1
  let t ← tyOf p
  let off ← peek (t + Off.ty.tp_dictoffset)
  let kept ← if (← flagsOf t) &&& fAttrs != 0 then peek (extraAt p)
    else if off != 0 then peek (p + (← dictAt p t off))
    else match ← weakAttrs p t with | 0 => pure 0 | q => peek q
  return c - (if kept != 0 then 3 else 2)
/-- How many words the last graph had, for its nodes, its edges and what `noteAwake` found, and how many objects there were for it (`manyNodes`). -/
initialize lastGraph : Cell (USize × USize × USize × USize) ← mkCell (0, 0, 0, 0)
/-- How many mirrors do not sleep, and how many objects of C Lean has. -/
private def manyNodes : BaseIO USize := return ((← tableOp 0 7 0 0).toNat + (← tableOp 1 7 0 0).toNat - (← numAsleep.get)).toUSize
/-- The words that the next one may need: those of the last one, more if there are more objects, and an eighth. Room taken at once, for an array that grows needs
three times its size for a moment. -/
private def graphWords : BaseIO (USize × USize × USize) := do
  let (n, e, a, m) ← lastGraph.get
  let now ← manyNodes
  let new := if now > m then now - m else 0
  let (n, e, a) := (n + 7 * new, e + 4 * new, a + new)
  return (n + n / 8 + 16, e + e / 8 + 16, a + a / 8 + 16)
/-- See `Gc.CWorld.graph`. `awake`: see `noteAwake`. A cycle may go through the blocks of lists, functions or cells alone: each holds the
next one, none gets its last reference back, and nothing else leads to them. -/
def graphOf (held : Array USize) (awake : USize) : BaseIO USize := do
  if (← peek (nextAt gcHead)) == 0 && (← peek awake) == 0 then return 0
  let (n, e, _) ← graphWords
  let nodes ← newWords n
  let edges ← newWords e
  if nodes == 0 || edges == 0 then
    for v in [nodes, edges] do if v != 0 then dropWords v; cfree v
    return Gc.noGraph
  let mut p ← peek (nextAt gcHead)
  while p != 0 do
    let ty ← tyOf p
    let waits := (← peek (ty + Off.ty.tp_finalize)) != 0 && (← peek (workAt p)) &&& doneBit == 0
    -- an object may say that it is not to be collected for now, as a greenlet that waits: it is reached from outside
    let is ← peek (ty + Off.ty.tp_is_gc)
    let now ← if is == 0 then pure true else pure ((← callRaw is p).toUInt32 != 0)
    let refs ← if now then refsOf p 0 else pure ((1 : USize) <<< 40)
    discard <| graphNode nodes p refs 1 (if waits then 1 else 0)
    if ← lacks nodes edges then break
    p ← peek (nextAt p)
  let room ← peek (awake + 16)
  for i in [0:(← peek awake).toNat] do
    let q ← peek (room + 8 * i.toUSize)
    let fl ← flagsOf (← tyOf q)
    if ← holds q fl then discard <| graphNode nodes q (← refsOf q fl) 2 0
    if ← lacks nodes edges then break
  if (← peek nodes) == 0 then
    let none ← lacks nodes edges
    dropWords nodes; dropWords edges; cfree nodes; cfree edges
    return if none then Gc.noGraph else 0
  for q in held do
    let i ← numberOf nodes q
    if i != noNode then less nodes i
  fillNodes nodes edges 0
  let g ← calloc 24
  if (← lacks nodes edges) || g == 0 then
    dropWords nodes; dropWords edges; cfree nodes; cfree edges; cfree g
    return Gc.noGraph
  lastGraph.set (← peek nodes, ← peek edges, ← peek awake, ← manyNodes)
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
  if fl &&& fType != 0 then
    -- as `type_clear`; the class lives if `gc.garbage` got it
    if !(← typeLives p) then
      if (← ownOf (← peek ((← tyOf p) + Off.ty.tp_clear)) noClearP) != 0 then clearC p
      for o in [Off.ty.tp_dict, Off.ty.tp_mro] do
        let q ← peek (p + o)
        poke (p + o) 0
        if q != 0 then decRef q
    return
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
    if let .ok v ← (fromC q).toBaseIO then r := r.push v
  dropWords out
  cfree out
  return r
/-- The blocks whose address was told as a number go once nothing else has the object: the number says nothing any more. -/
private def dropTold : BaseIO Unit := do
  let sets := [told, proxies]
  for set in sets do
    for p in (← set.get).toArray do
      -- `id()` and C may both have told it
      let by_ ← sets.filterM fun s => return (← s.get).contains p
      if (← peek p) == by_.length.toUSize then if !(← heldElse p (← peek (wordAt p)) (← peek (keyAt p)) (← flagsOf (← tyOf p))) then
        for s in by_ do
          s.modify (·.erase p)
          decRef p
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
  let before ← mkCell 0
  let types ← calloc 32
  Gc.cWorld.set <| some {
    refs := ← classOf g
    graph := fun held => do
      before.set (← gcStats.get).2.1
      let awake ← newWords (← graphWords).2.2
      if awake == 0 then return Gc.noGraph
      dropKept true; dropTold; settleAll; sweepNow; syncOutAll.late
      poke types 0; poke (types + 24) 0
      -- a collection of the young objects does not look at the others
      if (← Gc.grownUp.get).isNone then noteAwake awake types
      let g ← if (← peek (awake + 24)) + (← peek (types + 24)) != 0 then pure Gc.noGraph else collecting (graphOf held awake)
      for i in [0:(← peek types).toNat] do poke (extraAt (← peek ((← peek (types + 16)) + 8 * i.toUSize))) 0
      dropWords awake; cfree awake
      return g
    size := return 8 * ((← graphWords).1 + (← graphWords).2.1 + (← graphWords).2.2)
    free := fun g => do Gc.drop (← peek (g + 8)); Gc.drop (← peek (g + 16)); cfree g
    hold := incRef
    finalize := fun p => between (callFinalizer p)
    clear := fun p => between (collecting (clearC p))
    void := fun natives cells old n => do
      if (← table 0 7 0 0) != 0 then
        discard <| table 0 9 0 n
        let mut i ← table 0 8 cells n
        while i < n do
          let r ← peek (cells + 8 * i)
          -- the last: an instance whose `__dict__` lives
          let node ← nodesOf r
          for p in [← mirrorGet r, ← mirrorGet (r + 2), ← mirrorGet (r + 4), ← if node == 0 then pure 0 else peek (node + 16)] do
            if p != 0 then
              let w ← peek (wordAt p)
              if w != 0 then leaveVoid (← getV w) (← peek (old + 8 * i))
          i := i + 1
          i := i + (← table 0 8 (cells + 8 * i) (n - i))
        discard <| table 0 10 0 0
        -- nothing else shows it: what stands after the cells looks like some more of them
        if Gc.gcCheck then if i != n then
          discard <| (IO.eprintln s!"gc: a look at {i} cells that were emptied, of {n}").toBaseIO
          discard <| (IO.Process.forceExit 99 : IO Unit).toBaseIO
      -- what an object of C has of a built-in base
      for p in natives do
        if (← flagsOf (← tyOf p)) &&& fPayload != 0 then
          let w ← peek (wordAt p)
          if w != 0 then leaveVoid (← getV w) 0
        mend p
    unlink := fun p => do
      -- the first one after the cells were emptied: no C code ran since. Not within `between`, which looks first at the objects in the cells that C has, and at their classes
      for i in [0:(← peek types).toNat] do husk (← peek ((← peek (types + 16)) + 8 * i.toUSize))
      poke types 0
      between (collecting (unlinkMirror p))
    release := fun p => do mend p; between (decRef p)
    -- the sleeping blocks of what this collection ended: it had looked at them before
    tidy := do
      if (← gcStats.get).2.1 != (← before.get) then if (← numAsleep.get) != 0 then
        sweepSleepers
        syncOutAll.late
      dropWords types
      trim })

end LeanPython.VM.Capi
