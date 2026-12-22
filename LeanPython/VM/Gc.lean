/-
Cyclic garbage collector.

Lean frees an object when its last reference goes, so what remains is what CPython's collector looks
for too: objects that only refer to each other. The method is CPython's. All mutable cells are found by
walking Lean's heap; the references between the objects they lead to are counted and compared with
the reference counts. An object with more references than that is held by the stack, a global or a
native structure, and so is all it leads to. The rest is garbage: every cycle goes through a cell, and
emptying the cells lets reference counting free the whole.

Everything here reads raw memory, laid out as in `lean/lean.h`.
-/
import LeanPython.VM.Value
set_option autoImplicit false

namespace LeanPython.VM.Gc

@[extern c inline "(*(size_t*)#1)"] private opaque rd (a : USize) : BaseIO USize
@[extern c inline "({ *(size_t*)#1 = #2; lean_box(0); })"] private opaque wr (a v : USize) : BaseIO Unit
@[extern c inline "(*(uint32_t*)#1)"] private opaque rd32 (a : USize) : BaseIO UInt32
@[extern c inline "({ *(uint32_t*)#1 = #2; lean_box(0); })"] private opaque wr32 (a : USize) (v : UInt32) : BaseIO Unit
@[extern c inline "({ extern void* calloc(size_t, size_t); (size_t)calloc(#1, 1); })"] private opaque callocPrim (n : USize) : BaseIO USize
@[extern c inline "({ extern void free(void*); free((void*)#1); lean_box(0); })"] private opaque freePrim (a : USize) : BaseIO Unit
@[extern c inline "({ lean_dec((lean_object*)#1); lean_box(0); })"] private opaque decPrim (a : USize) : BaseIO Unit
@[extern c inline "((size_t)#1)"] private opaque addrOf (g : @& Guard) : BaseIO USize
@[extern c inline "({ lean_object* o_ = (lean_object*)#1; lean_inc(o_); o_; })"] private opaque cellAt (a : USize) : BaseIO U

/-- Called for each block of the heap; `arg` points to: room for cells, blocks met, cells met, cells. -/
@[export lp_gc_block] private def block (_ _ b size arg : USize) : BaseIO Bool := do
  if b == 0 then return true
  wr (arg + 8) ((← rd (arg + 8)) + 1)
  if size == 16 then
    let h ← rd b
    -- a cell (`LeanRef`) used by one thread
    if h >>> 56 == 253 && h &&& 0x80000000 == 0 && h &&& 0x7FFFFFFF != 0 then
      let n ← rd (arg + 16)
      if n < (← rd arg) then wr (arg + 24 + 8 * n) b
      wr (arg + 16) (n + 1)
  return true
@[extern c inline "({ extern uint8_t lp_gc_block(size_t, size_t, size_t, size_t, size_t); mi_heap_visit_blocks(mi_heap_main(), true, (mi_block_visit_fun*)lp_gc_block, (void*)#1); })"]
private opaque visitPrim (arg : USize) : BaseIO Bool

/-- Outcome of a search: addresses of raw arrays, to be given back with `release`. -/
structure Found where
  /-- The cells of the heap. -/
  cells : USize
  numCells : USize
  /-- Hash table of the objects: address, references met, 1 if alive. -/
  tab : USize
  mask : USize
  /-- Entries of the table, in the order they were met. -/
  objs : USize
  num : USize
  /-- Number of cells that are garbage. -/
  garbage : Nat
instance : Inhabited Found := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

def Found.release (f : Found) : BaseIO Unit := do freePrim f.cells; freePrim f.tab; freePrim f.objs

private partial def probe (tab mask o i : USize) : BaseIO USize := do
  let e := tab + 16 * i
  let k ← rd e
  if k == o || k == 0 then return e else probe tab mask o ((i + 1) &&& mask)
/-- Entry of `o`, or the free one where it goes. -/
@[inline] private def entry (tab mask o : USize) : BaseIO USize := probe tab mask o (((o >>> 4) * 0x9E3779B97F4A7C15) >>> 20 &&& mask)

/-- Call `f` on each counted object that `o` refers to. -/
@[inline] private partial def kids (own o : USize) (f : USize → BaseIO Unit) : BaseIO Unit := do
  let rec @[specialize] range (a n : USize) : BaseIO Unit := do
    if n == 0 then return
    let c ← rd a
    if c != 0 && c &&& 1 == 0 then
      let rc ← rd32 c
      if rc != 0 && rc < 0x80000000 then f c
    range (a + 8) (n - 1)
  let h ← rd o
  let tag := h >>> 56
  if tag ≤ 243 then range (o + 8) ((h >>> 48) &&& 0xFF)
  else if tag == 253 then range (o + 8) 1
  else if tag == 246 then range (o + 24) (← rd (o + 8))
  else if tag == 245 then range (o + 24) ((← rd (o + 16)) >>> 16 &&& 0xFFFF)
  else if tag == 251 then range (o + 8) 2
  else if tag == 254 && (← rd (o + 8)) == own then range (o + 16) 1

/-- Look for unreachable objects. `own` is the class of the owners (`mkOwner`), `weak` the addresses
of cells that one more reference is known not to keep alive. -/
@[noinline] partial def search (own : USize) (weak : Array USize) : BaseIO (Option Found) := do
  let head ← callocPrim 64
  discard <| visitPrim head
  let blocks ← rd (head + 8)
  let room := (← rd (head + 16)) + 16
  freePrim head
  let cells ← callocPrim (24 + 8 * room)
  wr cells room
  discard <| visitPrim cells
  let total ← rd (cells + 8)
  let numCells ← rd (cells + 16)
  let total := (if total < blocks then blocks else total) + 16
  let mask := size 1024 (2 * total) - 1
  let tab ← callocPrim (16 * (mask + 1))
  let objs ← callocPrim (8 * total + 8)
  let f : Found := { cells, numCells, tab, mask, objs, num := 0, garbage := 0 }
  if numCells > room || tab == 0 || objs == 0 then f.release; return none
  -- the number of objects is kept after them
  let count := objs + 8 * total
  let meet (o : USize) : BaseIO USize := do
    let e ← entry tab mask o
    if (← rd e) == 0 then
      let n ← rd count
      if n < total then
        wr e o
        wr (objs + 8 * n) e
        wr count (n + 1)
    return e
  let rec cellsIn (i : USize) : BaseIO Unit := do
    if i < numCells then
      discard <| meet (← rd (cells + 24 + 8 * i))
      cellsIn (i + 1)
  cellsIn 0
  let rec edges (i : USize) : BaseIO Unit := do
    if i < (← rd count) then
      kids own (← rd (← rd (objs + 8 * i))) fun c => do
        let e ← meet c
        wr32 (e + 8) ((← rd32 (e + 8)) + 1)
      edges (i + 1)
  edges 0
  let num ← rd count
  if num ≥ total then f.release; return none
  for w in weak do
    let e ← entry tab mask w
    if (← rd e) != 0 then wr32 (e + 8) ((← rd32 (e + 8)) + 1)
  -- what is held from elsewhere, then all it leads to
  let stack ← callocPrim (8 * num + 8)
  let rec roots (i n : USize) : BaseIO USize := do
    if i < num then
      let e ← rd (objs + 8 * i)
      let refs ← rd32 (e + 8)
      if (← rd32 (← rd e)) != refs then
        wr32 (e + 12) 1
        wr (stack + 8 * n) (← rd e)
        roots (i + 1) (n + 1)
      else roots (i + 1) n
    else return n
  let top := objs + 8 * num
  wr top (← roots 0 0)
  let rec spread : BaseIO Unit := do
    let n ← rd top
    if n != 0 then
      wr top (n - 1)
      kids own (← rd (stack + 8 * (n - 1))) fun c => do
        let e ← entry tab mask c
        if (← rd e) != 0 && (← rd32 (e + 12)) == 0 then
          wr32 (e + 12) 1
          let n ← rd top
          wr (stack + 8 * n) c
          wr top (n + 1)
      spread
  spread
  freePrim stack
  let rec dead (i : USize) (n : Nat) : BaseIO Nat := do
    if i < numCells then
      let e ← entry tab mask (← rd (cells + 24 + 8 * i))
      dead (i + 1) (if (← rd32 (e + 12)) == 0 then n + 1 else n)
    else return n
  return some { f with num, garbage := ← dead 0 0 }
where
  size (n want : USize) : USize := if n ≥ want then n else size (2 * n) want

/-- Is the cell garbage? -/
def Found.isDead (f : Found) (a : USize) : BaseIO Bool := do
  let e ← entry f.tab f.mask a
  return (← rd e) != 0 && (← rd32 (e + 12)) == 0

/-- Contents of the garbage owners; the owners are disarmed. -/
@[noinline] partial def Found.owned (f : Found) (own : USize) : BaseIO (Array (Cell Unit)) := go 0 #[]
where
  go (i : USize) (out : Array (Cell Unit)) : BaseIO (Array (Cell Unit)) := do
    if i < f.num then
      let e ← rd (f.objs + 8 * i)
      let o ← rd e
      if (← rd32 (e + 12)) == 0 && (← rd o) >>> 56 == 254 && (← rd (o + 8)) == own && (← rd (o + 16)) != 0 then
        -- the reference held by the owner is handed over
        let u ← rd (o + 16)
        wr (o + 16) 0
        let c ← cellAt u
        decPrim u
        go (i + 1) (out.push ⟨c, ⟨()⟩⟩)
      else go (i + 1) out
    else return out

/-- Empty the garbage cells, which frees them. -/
@[noinline] partial def Found.clear (f : Found) : BaseIO Unit := do
  -- the cells outlive their contents, whose release may refer to them
  let n ← keep 0 0
  drop f.objs n
  drop f.tab n
where
  keep (i n : USize) : BaseIO USize := do
    if i < f.numCells then
      let c ← rd (f.cells + 24 + 8 * i)
      let e ← entry f.tab f.mask c
      if (← rd32 (e + 12)) == 0 then
        wr32 c ((← rd32 c) + 1)
        wr (f.objs + 8 * n) (← rd (c + 8))
        wr (c + 8) 1
        wr (f.cells + 24 + 8 * n) c
        keep (i + 1) (n + 1)
      else keep (i + 1) n
    else
      -- the table is no longer needed: it keeps the list of cells
      copy 0 n
      return n
  copy (i n : USize) : BaseIO Unit := do
    if i < n then wr (f.tab + 8 * i) (← rd (f.cells + 24 + 8 * i)); copy (i + 1) n
  drop (a n : USize) : BaseIO Unit := do
    if n != 0 then
      decPrim (← rd (a + 8 * (n - 1)))
      drop a (n - 1)

/-- Keep `a` until here. -/
@[extern c inline "lean_box(0)"] private opaque holdPrim {α : Type} (a : @& α) : BaseIO Unit
@[noinline] def hold {α : Type} (a : @& α) : BaseIO Unit := holdPrim a

/-- Class of the owners, as a number. -/
@[noinline] def ownerClass : BaseIO USize := do
  let g ← mkOwner (← mkU ())
  let c ← rd ((← addrOf g) + 8)
  disarm g
  return c

/-- Set by `tick` when it is time to collect. -/
initialize due : Cell Bool ← mkCell false
@[export lp_gc_due] private def setDue : BaseIO Unit := do due.set true; attention.set true
/-- Count one more object that may belong to a cycle; also sets how many remain before a collection when `n` is not 0. -/
@[extern c inline "({ extern lean_object* lp_gc_due(); static size_t left_ = 200000; if (#1) left_ = #1; else if (--left_ == 0) lp_gc_due(); lean_box(0); })"]
private opaque tickPrim (n : USize) : BaseIO Unit
@[noinline] def tick (n : USize) : BaseIO Unit := tickPrim n

end LeanPython.VM.Gc
