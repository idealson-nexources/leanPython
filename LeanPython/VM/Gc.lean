/-
Cyclic garbage collector.

Lean frees an object when its last reference goes, so what remains is what CPython's collector looks
for too: objects that only refer to each other. The method is CPython's. All mutable cells are found by
walking Lean's heap; the references between the objects they lead to are taken off their reference
counts for a moment. An object with references left is held by the stack, a global or a
native structure, and so is all it leads to. The rest is garbage: every cycle goes through a cell, and
emptying the cells lets reference counting free the whole.

Most of a program does not change from one collection to the next: modules, classes, functions. The cells
that `sys` leads to are anchored, each with the one it was reached from (`anchor`). An anchored cell stays
alive as long as this path exists, and every write of a cell passes by `Cell.set`, which marks it: only the
marked ones are read again, and what they do not lead to any more loses its anchor, with all that was reached
through it (`loosen`). The search is about the other cells, and what an anchored one refers to counts as held
from elsewhere: a mistake here can only keep something too long. What the variables of running functions lead to is
anchored too, from a cell that is given their values anew before each search (`inFrames`).

So whoever makes a cell refer to something else must mark it. C code never writes into a cell: what it changed in its copy of a list or a dict is
put back by `Cell.set`. `LEANPYTHON_GCCHECK=1` compares each collection with one that relies on none of this. What follows is every piece of C that
writes into an object of Lean, with what it reads and what it writes; `tests/writes.py` refuses one that is not named here, or that neither marks the
cell nor says why (`-- writes: …`). References are counted by all: "takes" means that the count of the argument passes to the place written, and what
was there before is released (see the end).

The five of `Cell` (`Value.lean`):
- `cellGet`: reads the content. Writes nothing.
- `cellRead`: the same, but if C may have changed its copy of this list (mark 1), what C holds is put into the cell first: a read that writes.
- `cellSet`: takes the new content. If the cell is anchored, it is marked as written; if C has a copy (mark 2), the copy is noted as out of date.
- `listSetPrim`: the C of `cellSet`, for the items of a list, with a type that says what it writes.
- `cellTake`: reads the content and leaves 0 in its place, for the time of a `Cell.modify`: whoever reads the cell meanwhile finds no value at all.
  No code of Python runs in between. Does not mark: the `cellSet` that follows does.

They mark the cell themselves:
- `parkPrim` (`Eval.lean`): state of a generator that stops. Reads whether anything else holds the state; if not, takes four of its fields and
  writes them in place, else writes nothing and says so.

- `putAtPrim` (`Value.lean`): the value of a name in a dictionary. Counts the value given, and writes it in place of the one that was there if nothing else holds the
  dictionary, its entries or this one and C has no block for it; else writes nothing and says so.
- `slotPutPrim` (`Value.lean`): the same for a place of `__slots__`, in the array that the dictionary of the instance has for them.
- `enterPrim`, `leavePrim` (`Code.lean`): `curFrame`, which gets the frame of a call, then the one that it was called from. They use again the memory of a `some`.

They change what every holder of a value sees, though no cell is written:
- `setClsPrim` (`Value.lean`): takes the class of an instance, written into the value itself, which may be shared. Only the path to the class that it had may be cut:
  `classLeft` has it, and the cell that this class was reached from is read again (`loosen`).
- `becomePrim` (`Value.lean`): turns the value of a module that has room for it (made by `roomyPrim`) into one of an instance: tag, number of
  fields, and three fields, one of which is the dictionary that it held. It leads to all that it led to.

They write where nothing is anchored:
- `slotSetPrim` (`Value.lean`): a slot of a frame, or the content of the closure cell that the slot holds. Takes the value; copies the array of the
  slots first if something else holds it.
- `dropFramePrim` (`Code.lean`): takes a frame that has returned. If nothing else holds the frame, nor its cell, nor the array of its slots, releases
  the slots from the first on, writing 0 in their place, and frees the three; or stops after a slot whose end has consequences (`attention`), and gives
  the frame back.
- `guardMethodPrim` (`Obj.lean`): takes a guard, written into the empty third field of a bound method, which may be shared. A guard leads to no cell.
- `armPrim` (`Value.lean`): gives a disarmed guard a new block to own, that nothing else refers to; no cell is anchored through a guard.
- `disarmPrim` (`Value.lean`): writes 0 into a guard, and releases what the guard owned without a word to `deadObjs`.
- `wr` and `wr32` here: `Found.clear` empties the cells of the garbage; the search puts two bits into headers and takes references off counts, takes two
  fields out of each weak reference (`weakTable`), and gives back what it changed before anything else runs;
  the garbage has numbers in the place of its counts while what it refers to is noted; an owner gets its place among those found alive (`mkOwner`), a number.

They write into an array, a text or a dictionary that is theirs alone. In Lean they are functions: the result is the changed argument when nothing else
holds it, and a changed copy otherwise.
- `erasePrim`, `insertPrim`, `splicePrim`, `spliceBPrim`, `textSplicePrim` (`Fast.lean`), `padPrim`, `consPrim`, `restPrim` (`Value.lean`), `widen` (`Obj.lean`): items of an
  array, or bytes.
- `addHashPrim` (`Value.lean`): the hash of a new entry and its position in the table of a dictionary, which are bytes.
- `copyBackPrim` (`Zlib.lean`): bytes added at the end.
- `walkInPrim` (`Capi/Core.lean`): the size of the bytes of a bytearray, which C code changed in its mirror; their place stays.
- `openPrim` (`Code.lean`): the arguments of a call become the variables of its frame: the rest of the array is filled with 0.
- `releasePrim` (`Value.lean`): takes an array and gives nothing back. If nothing else holds it, releases its items from the first to the last, once its size
  is 0.
- `setAtPrim` (`Value.lean`): the value of an entry. It is given the dictionary on loan and answers whether it changed it: only `setAt`, which has the
  dictionary for itself, may call it, and must go on with the changed one.

They write numbers, which refer to nothing:
- `iterStepPrim` (`Code.lean`): the place of an iterator, if nothing else holds its state; reads the item at that place.
- `putStatusPrim` (`Eval.lean`): the status of a generator, also in a state that is shared.
- `slotIntPrimW` (`Value.lean`): a small integer in a slot, into the value that is there, if nothing else holds it.
- `setPosPrimW` (`Obj.lean`): the content of a cell that holds a number (`curPos`, `depth`).

They write a mark into a header, which only their own readers look at:
- `unwatchPrim` (`Value.lean`): takes the mark 128 (C watches it) from the dict of an object that ends.
- `markPrim` of `Capi/Core.lean` (1, 2, 4: the copies of C) and of `Lib/Tracemalloc.lean` (32: known), `wr` of `Lib/Tracemalloc.lean` (its own table).

The other pieces of C that write do so into the object that they have just made.

Cells that change without being named. The last reference to an object can go at any point, in a function that is pure for Lean too, and then:
- `deadKeys` gets the key of a guard (`mkGuard`), for the weak references to the object;
- `deadObjs` gets the content of an owner (`mkOwner`), so that `__del__` or `close` runs at the next safe point;
- `deadRefs` gets the address of an object of C whose last reference this was; if it was not the last, its count goes down by one (`refFree`);
- `attention` becomes true in these three cases.
No code of Python runs then: `runPending` deals with these lists, between two statements. `due` and `attention` also change when enough objects were
made (`tick`), and a signal sets a word of C that `attending` and `signalled` read. All other cells change only where they are named.

Everything here reads raw memory, laid out as in `lean/lean.h`.
-/
import LeanPython.VM.Value
import LeanPython.VM.Order
import Std.Data.HashSet
import Std.Data.HashMap
set_option autoImplicit false

namespace LeanPython.VM.Gc

@[extern c inline "(*(size_t*)#1)"] private opaque rd (a : USize) : BaseIO USize
@[extern c inline "({ *(size_t*)#1 = #2; lean_box(0); })"] private opaque wr (a v : USize) : BaseIO Unit
@[extern c inline "(*(uint32_t*)#1)"] private opaque rd32 (a : USize) : BaseIO UInt32
@[extern c inline "(*(uint8_t*)#1)"] private opaque rd8 (a : USize) : BaseIO UInt8
@[extern c inline "({ *(uint32_t*)#1 = #2; lean_box(0); })"] private opaque wr32 (a : USize) (v : UInt32) : BaseIO Unit
-- Raw memory comes from the C library. When the system has no more addresses to give, it comes from the allocator, which has those of the garbage that was
-- freed: each piece in a heap of its own, for the search goes through the blocks of the common one, and any thread may destroy a heap at once.
-- What a thread keeps of a heap (`mi_heap_theap`: its first two fields are the thread and the heap) may be missing when there is no memory, and the last one asked for is
-- remembered, even that of a heap which is gone: a new heap at the same address got it, and an allocation there read address 0x10. So the main heap is asked for
-- before a heap is made, and the two fields are looked at after. `keepAside` takes the same care.
@[extern c inline "({ extern void *malloc(size_t), *calloc(size_t, size_t); extern uint8_t lp_keep_aside(uint8_t); size_t n_ = #1, r_ = (size_t)(#2 ? calloc(n_, 1) : malloc(n_)); \
  if (!r_ && #3) { lp_keep_aside(4); mi_heap_theap(mi_heap_main()); mi_heap_t* h_ = mi_heap_new(); void** t_ = h_ ? (void**)mi_heap_theap(h_) : 0; if (h_ && (!t_[0] || t_[1] != h_ || !(r_ = (size_t)(#2 ? mi_heap_zalloc(h_, n_) : mi_heap_malloc(h_, n_))))) mi_heap_destroy(h_); lp_keep_aside(5); } r_; })"]
private opaque takePrim (n : USize) (zero : Bool) (anywhere : Bool) : BaseIO USize
@[noinline] private def take' (n : USize) (zero anywhere : Bool) : BaseIO USize := takePrim n zero anywhere
@[inline] private def callocPrim (n : USize) : BaseIO USize := take' n true true
-- for what is written before it is read
@[inline] private def mallocPrim (n : USize) : BaseIO USize := take' n false true
@[extern c inline "({ extern void free(void*); void* a_ = (void*)#1; mi_heap_t* h_ = a_ ? mi_heap_of(a_) : 0; if (h_) mi_heap_destroy(h_); else free(a_); lean_box(0); })"]
private opaque freePrim' (a : USize) : BaseIO Unit
/-- The desk: under a limit of addresses, a place for what a search writes (`lend`). It comes from the system, not from the allocator, whose addresses are in arenas
of 64 MB where a large piece finds no place once threads have filled them here and there. It takes memory during a search only. `op` 0: have `n` bytes, or what
there was if the system refuses; is that enough? 1: a piece of `n` bytes, all 0, or none; 2: give back the piece at `n`, if it is one: its place is free again if it was the last one taken, or when none is left; 3: is it? -/
@[extern c inline "({ extern void* mmap(void*, size_t, int, int, int, long); extern int munmap(void*, size_t); static char* at_; static size_t size_, used_, last_ = -1; static int live_; \
  const int f_ =\n%:ifdef __APPLE__\n0x1042\n%:else\n0x4022\n%:endif\n; uint8_t op_ = #1; size_t n_ = #2, r_ = 0; \
  if (op_ == 0) { size_t m_ = (n_ + 0xfffff) & ~(size_t)0xfffff, was_ = size_; if (!live_ && (size_ < m_ || !m_ || size_ / 2 > m_ + 0x2000000)) { void* p_ = (void*)-1; \
      if (size_) munmap(at_, size_); if (m_) { p_ = mmap(0, m_, 3, f_, -1, 0); if (p_ == (void*)-1 && (m_ = was_)) p_ = mmap(0, m_, 3, f_, -1, 0); } \
      if (p_ == (void*)-1) { at_ = 0; size_ = 0; } else { at_ = (char*)p_; size_ = m_; } } r_ = size_ >= n_; } \
  else if (op_ == 1) { n_ = (n_ + 0x3fff) & ~(size_t)0x3fff; if (n_ <= size_ - used_) { r_ = (size_t)(at_ + used_); last_ = used_; used_ += n_; live_++; } } \
  else if (at_ && n_ - (size_t)at_ < size_) { r_ = 1; if (op_ == 2) { \
      size_t b_ = --live_ == 0 ? 0 : n_ - (size_t)at_ == last_ ? last_ : used_; if (b_ < used_) { if (mmap(at_ + b_, used_ - b_, 3, f_ | 0x10, -1, 0) == (void*)-1) __builtin_memset(at_ + b_, 0, used_ - b_); used_ = b_; last_ = -1; } } } r_; })"]
private opaque deskPrim (op : UInt8) (n : USize) : BaseIO USize
@[noinline] private def desk (op : UInt8) (n : USize) : BaseIO USize := deskPrim op n
@[noinline] private def freePrim (a : USize) : BaseIO Unit := do if (← desk 2 a) == 0 then freePrim' a
/-- `a` with room for `n` bytes, of which `used` are to be kept; 0 if there is no memory: `a` stays then, and that is no sign of the end of the memory (`keepAside` 4): even to
make a piece smaller the allocator copies it, and the program got a `MemoryError` for it, often the second one, in the `except` of the first. A piece of the desk is only made smaller. -/
@[extern c inline "({ extern void* realloc(void*, size_t); extern uint8_t lp_keep_aside(uint8_t); void* a_ = (void*)#1; size_t n_ = #2, r_ = 0; mi_heap_t* h_ = a_ ? mi_heap_of(a_) : 0; \
  if (!h_) r_ = (size_t)realloc(a_, n_); else { lp_keep_aside(4); void** t_ = (void**)mi_heap_theap(h_); if (t_[0] && t_[1] == h_) r_ = (size_t)mi_heap_realloc(h_, a_, n_); lp_keep_aside(5); } r_; })"]
private opaque reallocPrim' (a n : USize) : BaseIO USize
@[extern c inline "({ __builtin_memcpy((void*)#1, (void*)#2, #3); lean_box(0); })"] private opaque copyPrim (to a n : USize) : BaseIO Unit
@[noinline] private def reallocPrim (a n used : USize) : BaseIO USize := do
  if (← desk 3 a) != 0 then return a
  let p ← reallocPrim' a n
  if p != 0 then return p
  let p ← mallocPrim n
  if p != 0 then
    copyPrim p a used
    freePrim a
  return p
/-- Is there room for 16 MB of small objects, without the last 16 MB of addresses, which the stacks of new threads need too? -/
@[extern c inline "({ extern void* mmap(void*, size_t, int, int, int, long); extern int munmap(void*, size_t); extern uint8_t lp_keep_aside(uint8_t); const int f_ =\n%:ifdef __APPLE__\n0x1042\n%:else\n0x4022\n%:endif\n; \
  void* p_ = mmap(0, 0x5000000, 3, f_, -1, 0); uint8_t r_ = p_ != (void*)-1; if (r_) munmap(p_, 0x5000000); \
  else { void* a_[8]; int k_ = 0; p_ = mmap(0, 0x1000000, 3, f_, -1, 0); lp_keep_aside(4); while (k_ < 8 && (a_[k_] = mi_malloc(0x200000))) k_++; r_ = k_ == 8; while (k_) mi_free(a_[--k_]); \
    lp_keep_aside(5); if (p_ != (void*)-1) munmap(p_, 0x1000000); } r_; })"]
private opaque roomPrim : BaseIO Bool
@[extern c inline "({ lean_dec((lean_object*)#1); lean_box(0); })"] private opaque decPrim (a : USize) : BaseIO Unit
@[extern c inline "((size_t)#1)"] private opaque addrOf (g : @& Guard) : BaseIO USize
@[extern c inline "({ lean_object* o_ = (lean_object*)#1; lean_inc(o_); o_; })"] private opaque cellAt (a : USize) : BaseIO U

/-- Marks of a cell (`m_other`, see `cellSet`) as they stand in its header: anchored, written since. -/
private def anchorBit : USize := 0x8000000000000
private def writtenBit : USize := 0x10000000000000
private def anchorBits : USize := anchorBit ||| writtenBit
/-- A cell or an array that lived through a collection (64 in `m_other`; the runtime uses 128 for arrays): what `gc.get_objects(generation=0)` leaves out. -/
private def oldBit : USize := 0x40000000000000
/-- When it is set, the search notes the cells and arrays for which it is the first. -/
initialize grownUp : Cell (Option (Array USize)) ← mkCell none

/-- Words in big blocks (arrays, texts) met by the last search. -/
initialize bigWords : Cell USize ← mkCell 0
/-- `LEANPYTHON_GCCHECK`: each collection is compared with one that relies on nothing, and all blocks are looked at (`fits`). -/
initialize gcCheck : Bool ← return (← IO.getEnv "LEANPYTHON_GCCHECK").isSome
/-- `LEANPYTHON_GCSTATS`: each search says on the error output how many cells it went through, how many anchored ones it left aside, and how many of these it read again
because they were written. In counts, not in time: they are the same at each run. -/
initialize telling : Bool ← return (← IO.getEnv "LEANPYTHON_GCSTATS").isSome
@[extern c inline "mi_good_size(#1)"] private opaque goodSize (n : USize) : USize
/-- Does a block that begins with `h` hold nothing, or an object of its size? The header of an object says how many bytes were asked for, or 0 for
closures, arrays, bytes, texts and tasks (252, one for each thread). Something else that lies in this heap must begin with a word 0, as the digits of integers do (`digitsPrim`), or the
search takes it for an object: this is what is checked here, whether or not it would do harm this time. -/
private def fits (h size : USize) : Bool :=
  let n := (h >>> 32) &&& 0x1FFF
  h >>> 48 == 0 || n == size || (if n == 0 then h >>> 56 ≥ 245 && h >>> 56 ≤ 249 || h >>> 56 == 252 else n < size && goodSize n == size)
/-- Called for each area of the heap, whose blocks have one size; `arg` points to: room for cells, and for anchored ones in its upper half, blocks met, cells met,
cells, then the number of anchored cells, and these.
A free block begins with the address of another one, never with what a cell begins with. -/
@[export lp_gc_block] private partial def block (_ area _b size arg : USize) : BaseIO Bool := do
  wr (arg + 8) ((← rd (arg + 8)) + (← rd (area + 24)))
  if size > 4096 then bigWords.set ((← bigWords.get) + size / 8 * (← rd (area + 24)))
  else if gcCheck then
    let stop := (← rd area) + (← rd (area + 16))
    let rec look (b : USize) : BaseIO Unit := do
      if b < stop then
        let h ← rd b
        if !fits h size then
          discard <| (IO.eprintln s!"gc: a block of {size} bytes at {b} is no object: it begins with {h}").toBaseIO
          discard <| (IO.Process.forceExit 99 : IO Unit).toBaseIO
        look (b + size)
    look (← rd area)
  if size == 16 then
    let start ← rd area
    let rooms ← rd arg
    let room := rooms &&& 0xFFFFFFFF
    let more := rooms >>> 32
    let anchored := arg + 24 + 8 * room
    let rec scan (b stop n : USize) : BaseIO USize := do
      if b < stop then
        let h ← rd b
        if h >>> 56 == 253 && h &&& anchorBits != 0 then
          let k ← rd anchored
          if k < more then wr (anchored + 8 + 8 * k) b
          wr anchored (k + 1)
          scan (b + 16) stop n
        -- a cell (`LeanRef`) used by one thread
        else if h >>> 56 == 253 && h &&& 0x80000000 == 0 && h &&& 0x7FFFFFFF != 0 then
          if n < room then wr (arg + 24 + 8 * n) b
          scan (b + 16) stop (n + 1)
        else scan (b + 16) stop n
      else return n
    wr (arg + 16) (← scan start (start + (← rd (area + 16))) (← rd (arg + 16)))
  return true
/-- When no arena can be had any more (`RLIMIT_AS`), the allocator takes its pages from the system one by one, and `mi_heap_visit_blocks` shows those of them
only that their thread has left, as it does with the full ones. This is called for the pages that the thread fills, and sees to these; at 0x68 in its
description, a page of an arena has the number 7 (`MI_MEM_ARENA`). Those that other threads fill are seen later. -/
@[export lp_gc_own] private def ownBlock (heap area b size arg : USize) : BaseIO Bool := do
  if (← rd32 ((← rd (area + 48)) + 0x68)) == 7 then return true
  block heap area b size arg
@[extern c inline "({ extern uint8_t lp_gc_block(size_t, size_t, size_t, size_t, size_t), lp_gc_own(size_t, size_t, size_t, size_t, size_t); \
  mi_heap_visit_blocks(mi_heap_main(), false, (mi_block_visit_fun*)lp_gc_block, (void*)#1); \
  mi_theap_visit_blocks(mi_theap_get_default(), false, (mi_block_visit_fun*)lp_gc_own, (void*)#1); lean_box(0); })"]
private opaque visitPrim (arg : USize) : BaseIO Unit

@[export lp_gc_count] private def countBlock (_ area _b size arg : USize) : BaseIO Bool := do
  let n ← rd (area + 24)
  wr arg ((← rd arg) + n)
  if size == 16 then wr (arg + 8) ((← rd (arg + 8)) + n)
  return true
@[export lp_gc_own_count] private def countOwn (heap area b size arg : USize) : BaseIO Bool := do
  if (← rd32 ((← rd (area + 48)) + 0x68)) == 7 then return true
  countBlock heap area b size arg
/-- How many blocks there are in the heap, and in the upper half those of 16 bytes, among them the cells. Only the pages are looked at. -/
@[extern c inline "({ extern uint8_t lp_gc_count(size_t, size_t, size_t, size_t, size_t), lp_gc_own_count(size_t, size_t, size_t, size_t, size_t); size_t a_[2] = {0}; \
  mi_heap_visit_blocks(mi_heap_main(), false, (mi_block_visit_fun*)lp_gc_count, a_); \
  mi_theap_visit_blocks(mi_theap_get_default(), false, (mi_block_visit_fun*)lp_gc_own_count, a_); a_[0] | a_[1] << 32; })"]
private opaque countPrim : BaseIO USize
/-- Of 256 blocks of 16 bytes, how many were cells in the last search. -/
initialize share : Cell USize ← mkCell 256
/-- Have a desk that is large enough for a search of the heap as it is, and an eighth more; false if the system refuses. `visit` and `listRoom` need 8 bytes
for each block and 8 for each cell at the least. `extra`: what the graph of the objects of C takes (`CWorld.size`), and the table of the weak references (`weakSize`). -/
@[noinline] def deskFor (extra : USize) : BaseIO Bool := do
  let c ← countPrim
  let cells ← share.get
  let small : USize := c >>> 32
  let n := 8 * (c &&& 0xFFFFFFFF) + small * (cells + (256 - cells) / 4) / 32
  return (← desk 0 (n + n / 8 + extra + 0x100000)) != 0
/-- Under a limit of addresses: is there room for a search, on the desk, and for what the program makes until this is asked again? -/
def room (extra : USize) : BaseIO Bool := do if ← deskFor extra then roomPrim else return false
/-- No limit any more: the desk goes. -/
def noDesk : BaseIO Unit := discard <| desk 0 0

/-- For `tracemalloc`: called for each area; the objects that hold a text, bytes, an array or a cell get its mark (`Tracemalloc.markPrim`). -/
@[export lp_gc_old] private partial def oldBlock (_heap area block size _arg : USize) : BaseIO Bool := do
  if block == 0 && size != 0 then
    let start ← rd (area + 0)
    let stop := start + (← rd (area + 16))
    let rec scan (b : USize) : BaseIO Unit := do
      if b < stop then
        let h ← rd b
        let tag := h >>> 56
        if (tag == 253 || tag == 249 || tag == 248 || tag == 246) && h &&& 0xFFFFFFFF != 0 then
          wr b (h ||| if tag == 248 then 0x200000000000 else 0x20000000000000)
        scan (b + size)
    scan start
  return true
@[extern c inline "({ extern uint8_t lp_gc_old(size_t, size_t, size_t, size_t, size_t); mi_heap_visit_blocks(mi_heap_main(), false, (mi_block_visit_fun*)lp_gc_old, (void*)#1); })"]
private opaque visitOldPrim (arg : USize) : BaseIO Bool
/-- Mark all the objects there are as older than what follows. -/
@[noinline] def markOld : BaseIO Unit := discard <| visitOldPrim 0

/-- Outcome of a search. The arrays are raw, to be given back with `release`. -/
structure Found where
  /-- The garbage cells, and room for as many contents; 0 if there are none. -/
  cells : USize
  contents : USize
  numCells : USize
  /-- The garbage owners. -/
  owners : Array USize
  /-- The garbage values that `gc.garbage` is to show: see `shown`. -/
  boxes : Array USize := #[]
  /-- What the garbage refers to, when it has several owners: the number of each owner there, with its word about the order (`mkOwner`). -/
  graph : Order.Graph := {}
  places : Array (Nat × USize) := #[]
  /-- The garbage among the weak references, and among the attributes of the objects that they are for. -/
  weak : Std.HashSet USize
  /-- The garbage among the objects of C. -/
  natives : Array USize := #[]
  /-- Blocks of garbage lists of Lean, or of others that lent something to C code. -/
  mirrors : Array USize := #[]
instance : Inhabited Found := ⟨{ cells := 0, contents := 0, numCells := 0, owners := #[], weak := {} }⟩

/-- What the C API gives once an extension module is loaded: references may also go through objects of C. -/
structure CWorld where
  /-- Class of the Lean objects that own a reference to an object of C: their data are its address, then a Lean object. -/
  refs : USize
  /-- The objects of C that take part and what they refer to, given those that one more reference is known not to keep alive:
  address of [number of nodes, nodes, edges], 0 if there is none, `noGraph` without memory; a node is [object, references not explained, first edge, end of the edges, 1 when alive,
  1 for an object of C that the collector may clear, 2 for a block to `unlink`, 1 when its finalizer has yet to run]; an edge is a Lean object, or twice the number of
  a node plus one, or 0. The word at -16 of an object, but for its first bit, is the number of its node. -/
  graph : Array USize → BaseIO USize
  /-- About how many bytes the next graph takes, while it is made too. -/
  size : BaseIO USize
  free : USize → BaseIO Unit
  hold : USize → BaseIO Unit
  finalize : USize → BaseIO Unit
  clear : USize → BaseIO Unit
  /-- The cells whose addresses stand there were emptied, what was in them stands at the second place: those of objects that C has blocks for get what
  `tp_clear` leaves, with those of the objects of C that go too. No code of C or Python has run since. -/
  void : Array USize → USize → USize → USize → BaseIO Unit
  /-- Give back the references of a block of a Lean object. -/
  unlink : USize → BaseIO Unit
  release : USize → BaseIO Unit
  /-- After a full collection: give the memory of blocks that nothing uses to the system. -/
  tidy : BaseIO Unit
/-- Heads (above the count of references) of the values that the next collections must show; none most of the time. -/
initialize shown : Cell (Array USize) ← mkCell #[]
/-- Head of an object. -/
def headOf (a : USize) : BaseIO USize := return (← rd a) >>> 32
/-- Address of the contents of a cell, if `a` is that of a cell. -/
def contentOf (a : USize) : BaseIO USize := do
  if a &&& 1 != 0 || a == 0 then return 0
  if (← rd a) >>> 56 != 253 then return 0
  let c ← rd (a + 8)
  return if c &&& 1 != 0 then 0 else c
def fieldAt (a i : USize) : BaseIO USize := rd (a + 8 + 8 * i)
/-- Address of the cell or of the array that makes the identity of the value at this address, 0 if there is none among its first two fields. -/
def homeAt (a : USize) : BaseIO USize := do
  let h ← rd a
  if h >>> 56 > 244 then return 0
  for i in [0:min 2 ((h >>> 48) &&& 0xFF).toNat] do
    let x ← fieldAt a i.toUSize
    if x &&& 1 == 0 && x != 0 then
      let t := (← rd x) >>> 56
      if t == 253 || t == 246 then return x
  return 0
/-- The value at an address known to be that of one. -/
@[extern c inline "({ lean_object* o_ = (lean_object*)#1; if (__builtin_expect(!lean_is_scalar(o_) && !(*(size_t*)o_ >> 48), 0)) lean_internal_panic(\"a value was asked for after its end\"); lean_inc(o_); o_; })"] opaque valueAt (a : USize) : BaseIO Value
initialize cWorld : Cell (Option CWorld) ← mkCell none

def Found.release (f : Found) : BaseIO Unit := do freePrim f.cells; freePrim f.contents
def Found.garbage (f : Found) : Nat := f.numCells.toNat

/- While a search runs, two unused bits of the size kept in the header of an object say that it was met
and that it is alive, and the references met are taken off its count. -/
private def metBit : USize := 0x800000000000
private def aliveBit : USize := 0x400000000000
@[extern c inline "({ __builtin_prefetch((void*)#1); lean_box(0); })"] private opaque ahead (a : USize) : BaseIO Unit
/-- What the headers of `CodeInfo` (20 objects in 176 bytes) and of `Value.str` have above the count of references. -/
private def codeInfoHead : USize := 0x001400B0
private def strHead : USize := 0x07010010

/-- Node of an object of C, or 0. -/
@[inline] private def nodeOf (g p : USize) : BaseIO USize := do
  let i := (← rd (p - 16)) &&& 0x7FFFFFFFFFFFFFFF
  if i < (← rd g) then
    let n := (← rd (g + 8)) + 56 * i
    return if (← rd n) == p then n else 0
  return 0

/-- Tag of `Value.tuple`. -/
private def tupleTag : USize := 11
example (a : Array Value) : (Value.tuple a).ctorIdx = 11 := rfl
/-- How many owners were found alive by a collection. -/
initialize metOwners : Cell Nat ← mkCell 0
/-- How many had been made (`ownersMade`) at the end of the last search: with the same number, all have their place, but for those that only the evaluation held then (`noPlace`). -/
initialize placedOwners : Cell USize ← mkCell 0
/-- `aroundAt` came to an owner that has no place yet (`noteMet`). -/
initialize noPlace : Cell Bool ← mkCell false
/-- The first time that a search finds this owner alive: note its place among all those (`mkOwner`). `at_`: where the search counts them. -/
@[noinline] private def noteMet (at_ o : USize) : BaseIO Unit := do
  let n := (← rd at_) + 1
  wr at_ n
  wr (o + 24) ((← rd (o + 24)) ||| n <<< 32)

/-- Call `f` on each object that `o` refers to, with its header, `fc` on the node of an object of C, and `fo` on `o` if it is an owner. `g`: their graph;
`ext`: the data of an object that owns a reference to one of C, given its class and address, or 0. -/
@[inline] private partial def kids (own o g : USize) (ext : USize → USize → BaseIO USize) (fc : USize → BaseIO Unit) (f : USize → USize → BaseIO Unit)
    (fo : USize → BaseIO Unit := fun _ => pure ()) : BaseIO Unit := do
  let rec @[specialize] range (a n : USize) : BaseIO Unit := do
    if n == 0 then return
    let c ← rd a
    if c != 0 && c &&& 1 == 0 then f c (← rd c)
    range (a + 8) (n - 1)
  let h ← rd o
  let tag := h >>> 56
  if tag ≤ 243 then
    if (h &&& ~~~(metBit ||| aliveBit)) >>> 32 == codeInfoHead then
      -- `consts`, `origin`, `raw`: the names and numbers of a code object lead nowhere
      range (o + 80) 1
      range (o + 136) 1
      range (o + 160) 1
    else range (o + 8) ((h >>> 48) &&& 0xFF)
  else if tag == 253 then range (o + 8) 1
  else if tag == 246 then range (o + 24) (← rd (o + 8))
  else if tag == 245 then range (o + 24) ((← rd (o + 16)) >>> 16 &&& 0xFFFF)
  else if tag == 251 then range (o + 8) 2
  else if tag == 254 then
    let cls ← rd (o + 8)
    if cls == own then
      let c := (← rd (o + 16)) &&& ~~~placeBits
      fo o
      if c != 0 then f c (← rd c)
    else
      let d ← ext cls o
      if d != 0 then
        range (d + 8) 1
        let n ← nodeOf g (← rd d)
        if n != 0 then fc n

/-- Call `f` or `fc` on what a node of C refers to. -/
@[inline] private partial def cKids (g n : USize) (fc : USize → BaseIO Unit) (f : USize → USize → BaseIO Unit) : BaseIO Unit := do
  let nodes ← rd (g + 8)
  let edges ← rd (g + 16)
  let stop ← rd (n + 24)
  let rec @[specialize] go (i : USize) : BaseIO Unit := do
    if i < stop then
      let e ← rd (edges + 8 * i)
      if e &&& 1 == 1 then fc (nodes + (56 : USize) * (e >>> 1))
      else if e != 0 then f e (← rd e)
      go (i + 1)
  go (← rd (n + 16))

/-- An edge of the graph to `c`: one reference is explained; an object met for the first time joins the list. -/
@[inline] private def meet (objs total count c h : USize) : BaseIO Unit := do
  let rc := h &&& 0xFFFFFFFF
  if h &&& metBit != 0 then wr32 c (rc - 1).toUInt32
  else if h >>> 56 == 253 && h &&& anchorBits != 0 then return
  -- strings, big numbers and arrays of plain numbers lead nowhere; what is left out here counts as held from elsewhere
  else if rc != 0 && rc < 0x80000000 && h >>> 56 - 248 > 2 && h >>> 32 != strHead then
    let n ← rd count
    if n < total then
      wr c ((h ||| metBit) - 1)
      wr (objs + 8 * n) c
      wr count (n + 1)

/-- Note what is alive and is still to be gone through. `top`: address of the place for the next one, the end of the room, and 1 once there was none:
the search needs no more memory once it has begun, for there would be no way back. -/
@[inline] private def push (top x : USize) : BaseIO Bool := do
  let p ← rd top
  if p == (← rd (top + 8)) then
    wr (top + 16) 1
    return false
  wr p x
  wr top (p + 8)
  return true

/-- A node of C is alive. Without room it gets a reference that is not explained, as if it were held from elsewhere, and is found again (`roots`). -/
@[inline] private def cAlive (top n : USize) : BaseIO Unit := do
  if (← rd (n + 32)) == 0 then
    if ← push top (n ||| 1) then wr (n + 32) 1 else wr (n + 8) 1

/-- An object that something alive refers to: its count is restored, and it is alive. Without room its count alone tells it. -/
@[inline] private def reach (top c h : USize) : BaseIO Unit := do
  if h &&& metBit != 0 then
    let rc := ((h &&& 0xFFFFFFFF) + 1).toUInt32
    if h &&& aliveBit == 0 then if ← push top c then wr c (h ||| aliveBit)
    wr32 c rc

/-- Give back the reference that `meet` took off the count. -/
@[inline] private def giveOne (c : USize) : BaseIO Unit := do
  let h ← rd c
  if h &&& metBit != 0 then wr32 c ((h &&& 0xFFFFFFFF) + 1).toUInt32

/-- There was no memory for a search, which found nothing, or for the graph of the objects of C: there may be garbage. -/
initialize lacking : Cell Bool ← mkCell false

/-- `n` bytes of raw memory: from the system, from the desk, from what is free in the heap, or with what is kept aside for the end of the memory, less half of it
(`keepAside`). -/
private def lend (n : USize) (zero : Bool) : BaseIO USize := do
  let p ← take' n zero false
  if p != 0 then return p
  let p ← desk 1 n
  if p != 0 then return p
  let p ← take' n zero true
  if p != 0 then return p
  if (← keepAside 8) != 0 then take' n zero true else return 0
/-- Room of `n` bytes for an array that grows, whose first `used` bytes, at `a`, are kept; `a` may be 0. 0 if there is no memory: `a` stays then. -/
@[export lp_gc_grow] def grow (a used n : USize) : BaseIO USize := do
  if a != 0 then if (← desk 3 a) == 0 then
    let p ← reallocPrim' a n
    if p != 0 then return p
  let p ← lend n false
  if p != 0 && a != 0 then
    copyPrim p a used
    freePrim a
  return p
/-- Give back what `grow` gave. -/
def drop (a : USize) : BaseIO Unit := freePrim a
/-- All cells: see `block`. 0 if there is no memory. `room`, `more`: for all the cells and for the anchored ones; most of it is never touched, nor taken from
the system; when that much is refused, the cells are counted first (`exact`). Only the three numbers begin as 0: `calloc` of macOS takes the piece of the
last search again and clears it all, 64 MB each time. -/
private partial def visit (room more : USize) (exact := false) : BaseIO USize := do
  let n := 32 + 8 * (room + more)
  let cells ← if exact then lend n true else take' n false false
  if cells == 0 then return ← if exact then pure 0 else visit 64 64 true
  wr cells (room ||| more <<< 32)
  wr (cells + 8) 0
  wr (cells + 16) 0
  wr (cells + 24 + 8 * room) 0
  bigWords.set 0
  visitPrim cells
  let k ← rd (cells + 24 + 8 * room)
  let n := (← rd (cells + 16)) + k
  if n ≤ room && k ≤ more then return cells
  freePrim cells
  visit (n + 16) (k + 16) true
/-- How many cells there is room for in the first visit. -/
private def usual : USize := 0x400000
private def anchoredOf (cells : USize) : BaseIO USize := return cells + 24 + 8 * ((← rd cells) &&& 0xFFFFFFFF)
/-- Room for `extra` bytes and all the objects that may be met from the cells: its address, and for how many. Twice as many as there are blocks, so that there is
room for what is noted on the way too; if that much is refused, the least. Objects of other threads may be met too: they are left out when there is no room, and so are alive. -/
private def listRoom (cells extra : USize) : BaseIO (USize × USize) := do
  let blocks ← rd (cells + 8)
  let total := 2 * blocks + 1024
  let p ← take' (8 * total + extra) false false
  if p != 0 then return (p, total)
  let total := blocks + 1024
  return (← lend (8 * total + extra) false, total)

/-- For a search about all the cells: the anchored ones join the others, but keep their marks. Those that lost theirs did so already (`loosen`). -/
private def unanchored (cells : USize) : BaseIO USize := do
  let mut n ← rd (cells + 16)
  let a ← anchoredOf cells
  for i in [0:(← rd a).toNat] do
    let c ← rd (a + 8 + 8 * i.toUSize)
    let h ← rd c
    if h &&& 0xFFFFFFFF != 0 && h &&& anchorBits != 0 then
      wr (cells + 24 + 8 * n) c
      n := n + 1
  wr (cells + 16) n
  return n

/-- The anchored cells, in the order in which they were reached: address of pairs [cell, number of the one it was reached from], and how many. -/
initialize table : Cell (USize × USize) ← mkCell (0, 0)
/-- Cells that the last search was about, and that the first one after the last `anchor` was. -/
initialize seen : Cell Nat ← mkCell 0
initialize base : Cell Nat ← mkCell 0
/-- How many cells the searches left without an anchor, added up since the last `anchor`, and after how many times what `anchor` goes through it is tried again. -/
initialize spent : Cell (Nat × Nat) ← mkCell (0, 2)
/-- What was gone through since this was last set to 0, in cells, and was not garbage: an anchored one counts for a sixteenth, as do four words of a big block (a list may
have millions of them). It tells what a collection costs without a clock, and so does not differ from one run to the next. -/
initialize work : Cell Nat ← mkCell 0
/-- What the next search goes through at the least, counted in the same way: the cells that the last one left without an anchor. -/
initialize nextCost : Cell Nat ← mkCell 0

/-- What leads nowhere (strings, big numbers, arrays of plain numbers) or is not to be marked. -/
@[inline] private def isLeaf (h : USize) : Bool := h >>> 56 - 248 ≤ 2 || h >>> 32 == strHead

/-- Take the marks off the objects in `log`, from the `i`th on. -/
private partial def cleanLog (log i : USize) : BaseIO Unit := do
  if i < (← rd log) then
    let o := (← rd (log + 8 + 8 * i)) &&& ~~~1
    wr o ((← rd o) &&& ~~~metBit)
    cleanLog log (i + 1)

/-- `around`, from the object `v` that `at_` refers to. What an object leads to comes right after it, so that what a list leads to keeps its order when the list grows (`sameOrder`); from the fourth level
on it waits in `log`. The lowest bit there tells what was gone through. -/
@[specialize] private partial def aroundAt (own at_ v log total : USize) (once : Bool) (f : USize → USize → BaseIO Unit) : BaseIO Unit := do
  if v == 0 || v &&& 1 == 1 then return
  if !once then wr log 0
  let first ← rd log
  step 0 at_ v
  go first
  if !once then cleanLog log 0
where
  @[specialize] step (depth o c : USize) : BaseIO Unit := do
    let h ← rd c
    if h >>> 56 == 253 then f o c
    else if h >>> 56 == 254 then
      if (← rd (c + 8)) == own then
        if (← rd (c + 24)) >>> 32 == 0 then noPlace.set true
      return
    else if isLeaf h || h &&& metBit != 0 || h &&& 0x80000000 != 0 then return
    else if h &&& 0xFFFFFFFF == 0 then
      -- constants are not marked; the only ones that lead to a cell that may change are the values of the built-in classes
      if h >>> 56 ≤ 243 && (h >>> 48) &&& 0xFF == 1 then
        let q ← rd (c + 8)
        if q != 0 && q &&& 1 == 0 then if (← rd q) >>> 56 == 253 then f c q
    else
      let n ← rd log
      if n < total then
        wr c (h ||| metBit)
        wr log (n + 1)
        if depth < 4 then
          wr (log + 8 + 8 * n) (c ||| 1)
          kids own c 0 (fun _ _ => pure 0) (fun _ => pure ()) fun q _ => step (depth + 1) c q
        else wr (log + 8 + 8 * n) c
  @[specialize] go (i : USize) : BaseIO Unit := do
    if i < (← rd log) then
      let o ← rd (log + 8 + 8 * i)
      if o &&& 1 == 0 then kids own o 0 (fun _ _ => pure 0) (fun _ => pure ()) fun c _ => step 1 o c
      go (i + 1)

/-- Go through what the contents of the cell `c` refer to without passing by another cell, and call `f` on each cell met with the object that
refers to it. `log` is room for `total` objects. With `once`, what is in `log` already, from other cells, is not gone through again, and the marks
stay until `cleanLog`: many functions lead to the same code, and going through it for each of them takes a time in the square of their number. -/
@[inline] private def around (own c log total : USize) (once : Bool) (f : USize → USize → BaseIO Unit) : BaseIO Unit := do
  aroundAt own c (← rd (c + 8)) log total once f

/-- Take the marks of all anchored cells off, and forget them. -/
private def dropAnchors (cells : USize) : BaseIO Unit := do
  let a ← anchoredOf cells
  for i in [0:(← rd a).toNat] do
    let c ← rd (a + 8 + 8 * i.toUSize)
    wr c ((← rd c) &&& ~~~anchorBits)
  let (t, _) ← table.get
  if t != 0 then freePrim t
  table.set (0, 0)
  -- what this was about no longer says anything: `anchor` would wait for twice as many cells, which may never come
  base.set 0

/-- Anchored cells written before the last search that keep their anchor: address of pairs [cell, its number in `table`], and how many. -/
initialize grew : Cell (USize × USize) ← mkCell (0, 0)
private def forgetGrew : BaseIO Unit := do
  freePrim (← grew.get).1
  grew.set (0, 0)
/-- Where to look for `x` first in a table of `mask + 1` places. Addresses follow each other at a regular distance: the high bits of the product scatter them best, and all bits of a
place must come from them. The low ones are the same for all addresses: with 24 good bits for a table of 2^25 places, a collection with 17 million objects had no end. -/
@[inline] def scatter (mask x : USize) : USize :=
  let h := x * 0x9E3779B97F4A7C15
  if mask ≤ 0xFFFFFF then h >>> 40 else if mask ≤ 0xFFFFFFFF then h >>> 32 else h >>> 16
/-- Place of an address in a table of pairs [address, word], whose number of places is a power of 2: where it is, or the free place where it belongs. -/
@[inline] private partial def slotOf (tab mask c : USize) : BaseIO USize := do
  let rec go (i : USize) : BaseIO USize := do
    let q := tab + 16 * (i &&& mask)
    let x ← rd q
    if x == c || x == 0 then return q else go (i + 1)
  go (scatter mask c)
private partial def powerFrom (n p : USize) : USize := if p < n then powerFrom n (2 * p) else p
/-- A set of words other than 0, for walks through the whole heap: 16 bytes for each at the most, none of them in the heap. A hash set of Lean takes four times that, and
its table is one object, which must find its place. The table (0: there was no memory), its number of places, a power of 2, and how many words there are. -/
structure Keys where
  private mk ::
  private words : Cell (USize × USize × USize)
/-- An empty one, where `n` words find room at once. -/
@[noinline] def Keys.new (n : USize := 0) : BaseIO Keys := do
  let size := powerFrom (n + n / 2) 1024
  return ⟨← mkCell (← lend (8 * size) true, size, 0)⟩
@[inline] private partial def Keys.place (tab size k : USize) : BaseIO USize := do
  let rec go (i : USize) : BaseIO USize := do
    let q := tab + 8 * (i &&& (size - 1))
    let x ← rd q
    if x == k || x == 0 then return q else go (i + 1)
  go (scatter (size - 1) k)
@[noinline] def Keys.has (s : Keys) (k : USize) : BaseIO Bool := do
  let (tab, size, _) ← s.words.get
  if tab == 0 then return false
  return (← rd (← Keys.place tab size k)) == k
/-- Was it new? `none`: there is no memory to know. -/
@[noinline] partial def Keys.add (s : Keys) (k : USize) : BaseIO (Option Bool) := do
  let (tab, size, n) ← s.words.get
  if tab == 0 then return none
  let q ← Keys.place tab size k
  if (← rd q) == k then return some false
  if n < size - size / 4 then
    wr q k
    s.words.set (tab, size, n + 1)
    return some true
  let new ← lend (16 * size) true
  if new == 0 then return none
  let rec move (i : USize) : BaseIO Unit := do
    if i < size then
      let x ← rd (tab + 8 * i)
      if x != 0 then wr (← Keys.place new (2 * size) x) x
      move (i + 1)
  move 0
  freePrim tab
  s.words.set (new, 2 * size, n)
  s.add k
/-- To be called at the end: nothing else gives the memory back. -/
@[noinline] def Keys.free (s : Keys) : BaseIO Unit := do
  let (tab, size, _) ← s.words.get
  s.words.set (0, size, 0)
  freePrim tab
/-- The word given to an address in such a table, or `none_`. -/
@[inline] private def wordFor (tab mask none_ c : USize) : BaseIO USize := do
  let q ← slotOf tab mask c
  if (← rd q) == 0 then return none_ else rd (q + 8)

/-- Sets of pairs of words, the first of them not 0, in raw memory: address of [number of places, a power of 2; number of pairs; the places]. The cell has 0
once there was no memory. Lean's own tables stop the process then. -/
private def emptyPairs : BaseIO (Cell USize) := do
  let s ← callocPrim (16 + 16 * 1024)
  if s != 0 then wr s 1024
  mkCell s
/-- The place of a pair, or the free one where it belongs. -/
@[inline] private partial def pairAt (s x y : USize) : BaseIO USize := do
  let mask := (← rd s) - 1
  let rec go (i : USize) : BaseIO USize := do
    let q := s + 16 + 16 * (i &&& mask)
    let w ← rd q
    if w == 0 then return q
    else if w == x then
      if (← rd (q + 8)) == y then return q else go (i + 1)
    else go (i + 1)
  go (scatter mask (x + y * 0xD6E8FEB86659FD93))
@[inline] private def hasPair (s x y : USize) : BaseIO Bool := return (← rd (← pairAt s x y)) != 0
/-- Call `f` with each pair. -/
@[inline] private partial def eachPair (s : USize) (f : USize → USize → BaseIO Unit) : BaseIO Unit := do
  let n ← rd s
  let rec @[specialize] go (i : USize) : BaseIO Unit := do
    if i < n then
      let q := s + 16 + 16 * i
      let x ← rd q
      if x != 0 then f x (← rd (q + 8))
      go (i + 1)
  go 0
private def addPair (set : Cell USize) (x y : USize) : BaseIO Unit := do
  let s ← set.get
  if s == 0 then return
  let q ← pairAt s x y
  if (← rd q) == 0 then
    wr q x
    wr (q + 8) y
    let n := (← rd (s + 8)) + 1
    wr (s + 8) n
    let size ← rd s
    if 2 * n > size then
      let t ← callocPrim (16 + 32 * size)
      if t != 0 then
        wr t (2 * size)
        wr (t + 8) n
        eachPair s fun x y => do
          let q ← pairAt t x y
          wr q x
          wr (q + 8) y
      freePrim s
      set.set t

/-- One of 64 bits for a word. -/
@[inline] private def bitOf (x : USize) : USize := (1 : USize) <<< ((x * 0x9E3779B97F4A7C15) >>> 58)
/-- How many values a cell has at the least, if it is a big list or a big dict; 0 for the others. -/
@[inline] private def bigIn (c : USize) : BaseIO USize := do
  let v ← rd (c + 8)
  if v == 0 || v &&& 1 == 1 then return 0
  let h ← rd v
  let a ← if h >>> 56 == 246 then pure v else if h >>> 56 == 0 && (h >>> 48) &&& 0xFF ≥ 4 then rd (v + 8) else pure 0
  if a == 0 || a &&& 1 == 1 then return 0
  if (← rd a) >>> 56 != 246 then return 0
  let n ← rd (a + 8)
  return if n ≥ 4096 then n else 0

/-- Does the anchored cell `c` still lead to all that was reached from it, in the order in which it was? Then nothing of it was cut, and this is known without a table of what it leads to,
whose places would be read and written here and there in memory: a list that a program fills may have millions of items, read again by each search. `t`: the table, with `m` cells;
`next`: room for a word. False says nothing. -/
@[noinline] private partial def sameOrder (own c log total t m next : USize) : BaseIO Bool := do
  let rec find (i : USize) : BaseIO USize := do
    if i < m then if (← rd (t + 16 * i)) == c then return i else find (i + 1)
    else return m
  let i ← find 0
  -- the first one was reached from none, and has its own number
  if i == 0 || i == m then return false
  let rec after (k : USize) : BaseIO USize := do
    if k < m then if (← rd (t + 16 * k + 8)) == i then return k else after (k + 1)
    else return m
  wr next (← after (i + 1))
  around own c log total false fun _ q => do
    let k ← rd next
    if k < m then if (← rd (t + 16 * k)) == q then if (← rd q) &&& anchorBits != 0 then wr next (← after (k + 1))
  return (← rd next) == m

/-- Before a search: the anchored cells whose path was cut lose their anchor and join the others, whose number is returned. The path of one that one
of the first cells was given stays: the modules of an interpreter go from one of them to another (`worlds`). There may be a million of
anchored cells, hence the tables in raw memory, and no look at a cell of `table`, which may be freed. Without memory for them the search is about all the cells.
The path to a class goes through an object that may be of another one now (`classLeft`): the cell from which this class was reached counts as written. -/
private partial def loosen (own cells : USize) : BaseIO USize := do
  forgetGrew
  let mut n ← rd (cells + 16)
  let a ← anchoredOf cells
  let num ← rd a
  let left ← classLeft.modifyGet fun s => (s, {})
  if num == 0 then return n
  if !left.isEmpty then
    let (t, m) ← table.get
    let mut before : Std.HashSet USize := {}
    for i in [1:m.toNat] do
      let e := t + 16 * i.toUSize
      if left.contains (← rd e) then before := before.insert (← rd (t + 16 * (← rd (e + 8))))
    if !before.isEmpty then for i in [0:num.toNat] do
      let c ← rd (a + 8 + 8 * i.toUSize)
      if before.contains c then wr c ((← rd c) ||| writtenBit)
  let whole : BaseIO USize := do
    let all ← unanchored cells
    dropAnchors cells
    return all
  let ws ← mallocPrim (16 * num)
  if ws == 0 then return ← whole
  let rec gather (i k : USize) : BaseIO USize := do
    if i < num then
      let c ← rd (a + 8 + 8 * i)
      if (← rd c) &&& writtenBit != 0 then wr (ws + 16 * k) c; gather (i + 1) (k + 1)
      else gather (i + 1) k
    else return k
  let numW ← gather 0 0
  if numW == 0 then
    freePrim ws
    return n
  let (log, total) ← listRoom cells 8
  let (t, m) ← table.get
  let size := powerFrom (2 * numW + 2) 16
  let tab ← callocPrim (16 * size)
  if log == 0 || tab == 0 then
    freePrim ws; freePrim log; freePrim tab
    return ← whole
  let mask := size - 1
  -- what each of them leads to now
  let pairs ← emptyPairs
  let pairsOf (j : USize) : BaseIO Unit := do
    around own (← rd (ws + 16 * j)) log total false fun _ q => do
      -- one that has no anchor took the place of one that had
      if (← rd q) &&& anchorBits != 0 then addPair pairs q j
  -- the big ones that are as they were, by their numbers; the table is gone through for each of them
  let mut same : Array USize := #[]
  for j in [0:numW.toNat] do
    let j := j.toUSize
    let c ← rd (ws + 16 * j)
    if (← bigIn c) ≥ m / 16 + 4096 && same.size < 16 then
      if ← sameOrder own c log total t m (ws + 16 * j + 8) then same := same.push j else pairsOf j
    else pairsOf j
    let q ← slotOf tab mask c
    wr q c
    wr (q + 8) j
    wr (ws + 16 * j + 8) 0
  for j in [0:numW.toNat] do
    let c ← rd (ws + 16 * j.toUSize)
    wr c (((← rd c) &&& ~~~writtenBit) ||| anchorBit)
  let lost : USize := 0xFFFFFFFFFFFFFFFF
  -- those of the written ones that stay, with their numbers
  let rec stay (i k : USize) : BaseIO USize := do
    if i < numW then
      let x ← rd (ws + 16 * i + 8)
      if x == 0 then stay (i + 1) k
      else
        wr (ws + 16 * k) (← rd (ws + 16 * i))
        wr (ws + 16 * k + 8) (x - 1)
        stay (i + 1) (k + 1)
    else return k
  -- Nearly always, no path was cut: a list got one more item, a variable another number. The table is read then, and nothing is written but the numbers of the written
  -- cells. `j`: the number among them of the cell that has the number `q`, from which the last one was reached. `hot`: a bit for each number of a written cell that was
  -- met, as `bits` has one for each address: few cells are written, and one bit out of 64 tells that nearly all the others are not.
  let rec bitsOf (j b : USize) : BaseIO USize := do
    if j < numW then bitsOf (j + 1) (b ||| bitOf (← rd (ws + 16 * j))) else return b
  let bits ← bitsOf 0 0
  let rec uncut (tos i q j hot : USize) : BaseIO Bool := do
    if i < m then
      let c ← rd (t + 16 * i)
      let p ← if i == 0 then pure 0 else rd (t + 16 * i + 8)  -- the first one was reached from none
      let w ← if bits &&& bitOf c == 0 then pure numW else wordFor tab mask numW c
      if w < numW then wr (ws + 16 * w + 8) (i + 1)
      let hot := if w < numW then hot ||| bitOf i else hot
      let j ← if p == q then pure j else if hot &&& bitOf p == 0 then pure numW else wordFor tab mask numW (← rd (t + 16 * p))
      if j < numW then if i != 0 then if !same.contains j then if !(← hasPair tos c j) then return false
      uncut tos (i + 1) p j hot
    else return true
  let tos ← pairs.get
  if tos != 0 then if ← uncut tos 0 lost numW 0 then
    freePrim log; freePrim tab; freePrim tos
    grew.set (ws, ← stay 0 0)
    return n
  for j in same do pairsOf j
  freePrim log
  let tos ← pairs.get
  for j in [0:numW.toNat] do wr (ws + 16 * j.toUSize + 8) 0
  let nums ← mallocPrim (8 * m + 8)
  -- what the first cells were given: the first of them that leads there
  let mut firsts : Std.HashMap USize USize := {}
  for i in [0:min m.toNat 256] do
    let j ← wordFor tab mask numW (← rd (t + 16 * i.toUSize))
    if j < numW then firsts := firsts.insert j i.toUSize
  let numGiven ← if tos == 0 || firsts.isEmpty then pure 0 else rd (tos + 8)
  let givenMask := powerFrom (2 * numGiven + 2) 16 - 1
  let given ← callocPrim (16 * (givenMask + 1))
  -- those that lose their anchor, and how many
  let out ← mallocPrim (8 * m + 8)
  if tos == 0 || nums == 0 || given == 0 || out == 0 then
    freePrim ws; freePrim tab; freePrim nums; freePrim tos; freePrim given; freePrim out
    return ← whole
  if !firsts.isEmpty then eachPair tos fun c j => do
    if let some i := firsts[j]? then
      let q ← slotOf given givenMask c
      let old ← rd (q + 8)
      if (← rd q) == 0 || i < old then
        wr q c
        wr (q + 8) i
  wr out 0
  -- in order, so that a cell comes after the one it was reached from; those reached from the same one follow each other: `q` is the last of these,
  -- `j` its number among the written ones
  let rec walk (i k q j : USize) : BaseIO USize := do
    if i < m then
      let e := t + 16 * i
      let c ← rd e
      let p ← rd (e + 8)
      let r ← if i == 0 then pure 0 else rd (nums + 8 * p)
      let j ← if r == q || r == lost then pure j else wordFor tab mask numW (← rd (t + 16 * r))
      let q := if r == lost then q else r
      let mut r := r
      if i != 0 && r != lost && j < numW then if !(← hasPair tos c j) then r := lost
      if r == lost then
        let g ← wordFor given givenMask lost c
        if g < i then r := ← rd (nums + 8 * g)
      if r == lost then
        wr (nums + 8 * i) lost
        let l ← rd out
        wr out (l + 1)
        wr (out + 8 + 8 * l) c
        walk (i + 1) k q j
      else
        wr (nums + 8 * i) k
        if k != i || r != p then
          wr (t + 16 * k) c
          wr (t + 16 * k + 8) r
        let w ← wordFor tab mask numW c
        if w < numW then wr (ws + 16 * w + 8) (k + 1)
        walk (i + 1) (k + 1) q j
    else return k
  let k ← walk 0 0 lost numW
  table.set (t, k)
  freePrim nums
  freePrim tab
  freePrim tos
  freePrim given
  let l ← rd out
  let size := powerFrom (2 * l + 2) 16
  let gone ← if l == 0 then pure 0 else callocPrim (16 * size)
  if l != 0 && gone == 0 then
    freePrim ws; freePrim out
    return ← whole
  if l != 0 then
    let rec note (i : USize) : BaseIO Unit := do
      if i < l then
        let c ← rd (out + 8 + 8 * i)
        wr (← slotOf gone (size - 1) c) c
        note (i + 1)
    note 0
    let rec join (i n : USize) : BaseIO USize := do
      if i < num then
        let c ← rd (a + 8 + 8 * i)
        if (← rd (← slotOf gone (size - 1) c)) == 0 then join (i + 1) n
        else
          let h ← rd c
          wr c (h &&& ~~~anchorBits)
          if h &&& 0xFFFFFFFF != 0 then
            wr (cells + 24 + 8 * n) c
            join (i + 1) (n + 1)
          else join (i + 1) n
      else return n
    n ← join 0 n
    freePrim gone
    wr (cells + 16) n
  freePrim out
  grew.set (ws, ← stay 0 0)
  return n

@[extern c inline "((size_t)#1)"] private opaque addrOfValue (v : @& Value) : BaseIO USize
@[extern c inline "lean_box(0)"] private opaque keepAlive (v : @& Value) : BaseIO Unit
/-- Head (above the count of references) of values like `v`. -/
@[noinline] def headLike (v : Value) : BaseIO USize := do
  let h := (← rd (← addrOfValue v)) >>> 32
  keepAlive v
  return h

/-- `homeAt` of a value. -/
@[noinline] def homeOf (v : Value) : BaseIO USize := do
  let a ← addrOfValue v
  let h ← if a &&& 1 != 0 then pure 0 else homeAt a
  keepAlive v
  return h

@[noinline] private def weakSample (cls prim : Value) (addr : USize) (alive : Bool) : WeakData := { cls, prim, addr, alive }
/-- Look for the fields in a `WeakData` made for it, as the compiler chooses their order. -/
private def weakFields : IO (USize × USize × USize × USize) := do
  let cls := Value.lit "cls"
  let prim := Value.lit "prim"
  let addr := 0x5EED5EED5EED
  let u ← mkU (weakSample cls prim addr true)
  let o ← rd (u.raw + 8)
  let other ← mkU (weakSample cls prim addr false)
  let q ← rd (other.raw + 8)
  let words := (((← rd o) >>> 32) &&& 0xFFFF) / 8
  let place (x : USize) : BaseIO USize := do
    for i in [1:words.toNat] do if (← rd (o + 8 * i.toUSize)) == x then return 8 * i.toUSize
    return 0
  -- the one byte that differs
  let mut bytes : Array USize := #[]
  for i in [8:8 * words.toNat] do if (← rd8 (o + i.toUSize)) != (← rd8 (q + i.toUSize)) then bytes := bytes.push i.toUSize
  let r := (← place (← addrOfValue cls), ← place (← addrOfValue prim), ← place addr, bytes.getD 0 0)
  keepAlive (.cell u)
  keepAlive (.cell other)
  if r.1 == 0 || r.2.1 == 0 || r.2.2.1 == 0 || bytes.size != 1 then throw <| IO.userError "Gc: the fields of a weak reference are not where they were looked for"
  return r
/-- Where a `WeakData` has `cls`, `prim`, `addr` and `alive`, in bytes from its start. -/
initialize weakAt : USize × USize × USize × USize ← weakFields

/-!
### What a weak reference holds

A weak reference has the address of the attributes of an object (`addr`), and two true references, without which the object could not be made again: to its class
(`cls`) and to the content that an instance of a subclass of `dict`, `list`… has besides its attributes (`prim`). The object may be reached from both, and they would
keep it alive: `class K: pass; K.me = K(); r = weakref.ref(K.me)`. So these two are alive when the attributes are, and are garbage with them.

`weakTable` takes both fields out of the weak references for the time of a search, which thus goes past them without a test in its loops, and nothing is anchored
through them. They are met by themselves, and reached once the attributes are (`searchIn`). `show_` puts them back. No other thread can see this: it would read
the reference, and so change counts, which the search has taken references off at the same time. Only the thread that has the turn may touch an object of Lean,
whatever the other ones do (`tests/turns.py`), and between the two there is no safe point and no code of C or Python, no error either (`BaseIO`): `search` and
`anchor` have one way out after it.
-/

/-- A table of the weak references: how many there are, then for each of them
- 0: its cell;
- 8, 16, 24: its `WeakData`, and the `cls` and `prim` that were taken out of it; 0 if nothing was;
- 32: the address of the attributes of its object, 0 if this one is at its end;
- 40: the same, 0 when nothing remains to be done about what was taken out;
- 48: the number of the next one with this address, from 1. -/
def weakSize : USize := 56
@[inline] private def weakIn (t i : USize) : USize := t + 8 + weakSize * i
/-- `foldM`, without a call for each empty bucket: there are up to three for each key. -/
@[inline] private def eachKey {σ : Type} (tab : Std.HashMap USize (Array U)) (init : σ) (f : σ → USize → Array U → BaseIO σ) : BaseIO σ :=
  tab.inner.inner.buckets.foldlM (init := init) fun s b => match b with
    | .nil => pure s
    | .cons k ws rest => do rest.foldlM f (← f s k ws)
/-- Make it of `weakTab`, and take the fields out of the references whose objects are not at their end. `showWeak` ends it. 0 if there are no references,
1 without memory. -/
@[noinline] private def weakTable (weakTab : Cell (Std.HashMap USize (Array U))) : BaseIO USize := do
  let tab ← weakTab.get
  let ended ← endedKeys
  let n ← eachKey tab (0 : USize) fun n _ ws => pure (n + ws.usize)
  if n == 0 then return 0
  let t ← lend (weakSize * n + 8) false
  if t == 0 then return 1
  wr t n
  let (clsAt, primAt, addrAt, aliveAt) := weakAt
  let quiet := ended.isEmpty
  discard <| eachKey tab (t + 8) fun e k ws => do
    let intact := if quiet then true else !ended.contains k
    ws.foldlM (init := e) fun e w => do
      let w := w.raw
      let d ← rd (w + 8)
      wr e w
      wr (e + 8) 0
      wr (e + 32) 0
      wr (e + 40) 0
      if intact && d != 0 && d &&& 1 == 0 then if (← rd8 (d + aliveAt)) != 0 then
        let a ← rd (d + addrAt)
        wr (e + 32) a
        let c ← rd (d + clsAt)
        let p ← rd (d + primAt)
        let rc := (← rd d) &&& 0xFFFFFFFF
        if (c &&& 1 == 0 || p &&& 1 == 0) && rc != 0 then
          wr (e + 8) d
          wr (e + 16) c
          wr (e + 24) p
          -- when something else holds the `WeakData`, it may use the fields: they count as held from elsewhere
          if rc == 1 then wr (e + 40) a
          wr (e + 48) 0
          wr (d + clsAt) 1
          wr (d + primAt) 1
      return e + weakSize
  return t
/-- Put back what `weakTable` took. -/
@[noinline] private partial def showWeak (t : USize) : BaseIO Unit := do
  if t ≤ 1 then return
  let (clsAt, primAt, _) := weakAt
  let n ← rd t
  let rec go (i : USize) : BaseIO Unit := do
    if i < n then
      let e := weakIn t i
      let d ← rd (e + 8)
      if d != 0 then
        wr (d + clsAt) (← rd (e + 16))
        wr (d + primAt) (← rd (e + 24))
      go (i + 1)
  go 0
  freePrim t
/-- The attributes are alive: so is what the reference holds. -/
@[inline] private def wake (top e : USize) : BaseIO Unit := do
  let c ← rd (e + 16)
  if c &&& 1 == 0 then reach top c (← rd c)
  let p ← rd (e + 24)
  if p &&& 1 == 0 then reach top p (← rd p)
  wr (e + 40) 0

/-- Anchor the cell `c`, which `o` refers to, itself reached from the `i`th anchored cell. Not anchored: the slots of frames and what closures hold,
which are not written by `Cell.set`; and so what only they lead to, but for the frames that run (`inFrames`). An array is one of these unless a value that is a list refers to it. -/
@[inline] private def take (t room listHead cellHead : USize) (count : Cell USize) (i o c : USize) : BaseIO Unit := do
  let h ← rd c
  if h &&& (anchorBits ||| 0x80000000) != 0 then return
  let v ← rd (c + 8)
  if v == 0 || v &&& 1 == 1 then return
  let tag := (← rd v) >>> 56
  let by_ := ((← rd o) &&& ~~~metBit) >>> 32
  if (if tag == 246 then by_ == listHead else tag ≤ 245 && by_ != cellHead) then
    let n ← count.get
    if n < room then
      wr c (h ||| anchorBit ||| oldBit)
      wr (t + 16 * n) c
      wr (t + 16 * n + 8) i
      count.set (n + 1)

/-- What the running frames hold, while a search or `anchor` runs (`withFrames`, `Obj.lean`), and nothing the rest of the time. One of the first cells (`worlds`), so that what the
variables of a function lead to may be anchored: no write of a slot is marked, but this cell is given its content before each search, and so counts as written each time (`loosen`). A tuple,
of the values of one frame after the other from the outermost, for `followFrames`. -/
initialize inFrames : U ← mkU Value.none

/-- Follow the table from its `i`th cell on: anchor what each leads to, then what that leads to, and so on. All but `inFrames`, at the address `fr`. -/
private partial def follow (own log total t room listHead cellHead fr : USize) (count : Cell USize) (i : USize) : BaseIO Unit := do
  if i < (← count.get) then
    let c ← rd (t + 16 * i)
    if c != fr then around own c log total true fun o c => take t room listHead cellHead count i o c
    follow own log total t room listHead cellHead fr count (i + 1)

/-- Anchor what `inFrames`, the `j`th cell of the table, leads to: after all else, and all that one frame leads to before what the next one, called by it, has. A cell is reached by the
path that will last longest, for it loses its anchor with this path, as does all that was reached through it: the variable of a request that refers to a registry, or
the argument of a function that is a part of what its caller has, does not take them along when it goes. -/
private partial def followFrames (own log total t room listHead cellHead fr : USize) (count : Cell USize) (j : USize) : BaseIO Unit := do
  let v ← rd (fr + 8)
  if v == 0 || v &&& 1 == 1 then return
  let a ← rd (v + 8)
  let rec go (k : USize) : BaseIO Unit := do
    if k < (← rd (a + 8)) then
      let i ← count.get
      aroundAt own a (← rd (a + 24 + 8 * k)) log total true fun o c => take t room listHead cellHead count j o c
      follow own log total t room listHead cellHead fr count i
      go (k + 1)
  go 0

/-- At the end of a search about `n` cells: anchor what the anchored cells written before it (`grew`) lead to and has no anchor yet, so that the
next one is not about it. Returns how many. `log` is room for `total` objects. With `early`, at the beginning of the search: nothing is anchored if one of them leads to an owner that has no
place among those found alive, which only this search can give it. -/
@[noinline] private partial def extend (own n log total : USize) (early := false) : BaseIO USize := do
  let (ws, numW) ← grew.get
  if numW == 0 || n == 0 then return 0
  let (t, m) ← table.get
  let room := m + n
  let t ← reallocPrim t (16 * room) (16 * m)
  if t == 0 then return 0
  wr log 0
  let some_ ← mkCell ()
  let listHead ← headLike (.list some_.ref)
  let cellHead ← headLike (.cell some_.ref)
  let count ← mkCell m
  let fr := inFrames.raw
  noPlace.set false
  -- the place of `inFrames`, 0 if it is not there: this is the root
  let rec first (j at_ : USize) : BaseIO USize := do
    if j < numW then
      let c ← rd (ws + 16 * j)
      let i ← rd (ws + 16 * j + 8)
      if c == fr then first (j + 1) i
      else
        around own c log total true fun o c => take t room listHead cellHead count i o c
        first (j + 1) at_
    else return at_
  let at_ ← first 0 0
  follow own log total t room listHead cellHead fr count m
  if at_ != 0 then followFrames own log total t room listHead cellHead fr count at_
  cleanLog log 0
  let k ← count.get
  if early then if ← noPlace.get then
    for i in [m.toNat:k.toNat] do
      let c ← rd (t + 16 * i.toUSize)
      wr c ((← rd c) &&& ~~~anchorBit)
    table.set (t, m)
    return 0
  -- what is left over goes back
  let less ← reallocPrim t (16 * k + 16) (16 * k)
  table.set (if less == 0 then t else less, k)
  forgetGrew
  return k - m

/-- After a search: did it leave so many cells without an anchor that `anchor` is worth its time? At once if there are twice as many as `anchor` left itself. But that may have been
a lot, because a function was building something big at that time; or the path by which half of the heap had been reached was cut, and there is another one, which no
write shows. So it is tried again, too, once the searches have gone through twice as many cells for nothing as it goes through itself; and when that is of no use, after twice as long the
next time, up to 32 times as many cells: whatever the program does, this costs a part of what the searches cost, and these do not cost for ever what `anchor` could spare.
It takes memory of its own: this second try, which can wait, is not made near a limit (`roomy`). -/
def manySeen (roomy : BaseIO Bool) : BaseIO Bool := do
  let n ← seen.get
  if n ≥ 2 * (← base.get) + 4000 then return true
  if n < 4000 then return false
  let (sum, times) ← spent.get
  let again := sum + n ≥ times * (n + (← table.get).2.toNat)
  spent.set (if again then 0 else sum + n, times)
  if again then roomy else return false
/-- Anchor all that `root` leads to, after a search that was about many cells (`manySeen`). See `take`; `weakTab`: see `search`. -/
@[noinline] partial def anchor (own : USize) (root : U) (weakTab : Cell (Std.HashMap USize (Array U))) : BaseIO Unit := do
  let weak ← weakTable weakTab
  if weak == 1 then return
  anchorAll own root
  showWeak weak
where anchorAll (own : USize) (root : U) : BaseIO Unit := do
  let cells ← visit usual usual
  if cells == 0 then return
  let room := (← rd (cells + 16)) + (← rd (← anchoredOf cells)) + 1
  dropAnchors cells
  classLeft.set {}
  let (log, total) ← listRoom cells 8
  let t ← mallocPrim (16 * room)
  if log == 0 || t == 0 then
    freePrim cells; freePrim log; freePrim t
    return
  wr log 0
  let listHead ← headLike (.list root)
  let cellHead ← headLike (.cell root)
  let r := root.raw
  wr r ((← rd r) ||| anchorBit)
  wr t r
  let count ← mkCell (1 : USize)
  let fr := inFrames.raw
  follow own log total t room listHead cellHead fr count 0
  -- it stands among the first ones
  let rec place (i : USize) : BaseIO USize := do
    if i == (← count.get) then return 0
    else if (← rd (t + 16 * i)) == fr then return i
    else place (i + 1)
  let at_ ← place 1
  if at_ != 0 then followFrames own log total t room listHead cellHead fr count at_
  cleanLog log 0
  let n ← count.get
  let less ← reallocPrim t (16 * n + 16) (16 * n)
  table.set (if less == 0 then t else less, n)
  base.set (room.toNat - n.toNat)
  let was ← seen.get
  let left := (room - n).toNat
  spent.modify fun (_, times) => (0, if 2 * left ≤ was then 2 else min 32 (2 * times))
  let new := was - left
  nextCost.modify fun c => c - new + new / 16
  work.modify (· + room.toNat)
  freePrim cells
  freePrim log

/-- Where the `i`th of the cells stands. Not a local function: a loop would get it as a closure, and allocate at each turn. -/
@[inline] private def cellPlace (cells i : USize) : USize := cells + 24 + 8 * i

/-- Before a search: how many cells it is about, room for the objects (0 if there is none), and for how many. -/
@[noinline] private def prepare (own cells : USize) (all : Bool) (extra : USize) : BaseIO (USize × USize × USize) := do
  let small : USize := (← countPrim) >>> 32
  if small != 0 then share.set (min 256 (((← rd (cells + 16)) + (← rd (← anchoredOf cells))) * 256 / small + 1))
  let n ← if all then unanchored cells else loosen own cells
  let (objs, total) ← listRoom cells extra
  if objs != 0 || all || (← table.get).1 == 0 then return (n, objs, total)
  -- the table of the anchored cells may take what is lacking
  let n ← unanchored cells
  forgetGrew
  dropAnchors cells
  return (n, ← listRoom cells extra)

/-- What `CWorld.graph` answers without memory. -/
def noGraph : USize := 1
/-- Room that the search has besides that for the objects. -/
private def spare : USize := 256
/-- Look for unreachable objects. `own` is the class of the owners (`mkOwner`). `weakTab` has the weak references, by the keys of
their objects: it does not keep them alive, nor does a reference its object. None without garbage, or without memory (`lacking`).
With `keep`, an owner that is not disarmed counts as alive, and so does all it leads to; that of another interpreter always does. `held` are the objects of C that the caller holds. -/
@[noinline] partial def search (own : USize) (all : Bool) (weakTab : Cell (Std.HashMap USize (Array U))) (keep := false) (held : Array USize := #[]) : BaseIO (Option Found) := do
  let world ← cWorld.get
  -- C code runs here, before the counts are touched
  let g ← match world with | some w => w.graph held | none => pure 0
  if g != noGraph then
    let was ← lacking.get
    lacking.set false
    let r ← searchWith own all weakTab keep world g
    if g == 0 || !(← lacking.get) then
      lacking.modify (· || was)
      return r
  -- without memory for the graph, or for the search with it, what C has is held from elsewhere: only the garbage that does not go through C is found
  lacking.set true
  searchWith own all weakTab keep world 0
where searchWith (own : USize) (all : Bool) (weakTab : Cell (Std.HashMap USize (Array U))) (keep : Bool) (world : Option CWorld) (g : USize) : BaseIO (Option Found) := do
  let refCls := match world with | some w => w.refs | none => 0
  let numNodes : USize ← if g == 0 then pure 0 else rd g
  let nodes : USize ← if g == 0 then pure 0 else rd (g + 8)
  let weak ← weakTable weakTab
  -- two copies of the loops, so that programs without extension modules do not pay for them
  let r ← if weak == 1 then do
      lacking.set true
      pure none
    else if g == 0 then searchIn own all weak keep 0 0 0 (fun _ _ => pure 0)
    else searchIn own all weak keep g numNodes nodes (fun cls o => if cls == refCls then rd (o + 16) else pure 0)
  showWeak weak
  if g != 0 then if let some w := world then w.free g
  return r
      @[specialize] searchIn (own : USize) (all : Bool) (weak : USize) (keep : Bool) (g numNodes nodes : USize)
    (ext : USize → USize → BaseIO USize) : BaseIO (Option Found) := do
  let cells ← visit usual usual
  if cells == 0 then
    lacking.set true
    return none
  let (numCells, objs, total) ← prepare own cells all (8 * spare + 40)
  if objs == 0 then
    freePrim cells
    lacking.set true
    return none
  seen.set numCells.toNat
  let again := (← grew.get).2
  -- A program that builds something: nearly all that is new is alive, and gets an anchor at the end. So this comes first, and the three passes that follow are about what
  -- is left. Not where they have more to say than what is garbage: which objects lived through this (`grownUp`), and the place of owners among those found alive (`noPlace`).
  let (young, sooner) ← if all || numCells < 4000 && !gcCheck then pure (numCells, 0) else do
    if (← grownUp.get).isSome || (← ownersMade.get) != (← placedOwners.get) then pure (numCells, 0) else do
      let new ← extend own numCells objs total (early := true)
      if new == 0 then pure (numCells, 0) else
        let rec left (i k : USize) : BaseIO USize := do
          if i < numCells then
            let c ← rd (cellPlace cells i)
            if (← rd c) &&& anchorBits != 0 then left (i + 1) k
            else wr (cellPlace cells k) c; left (i + 1) (k + 1)
          else return k
        pure (← left 0 0, new)
  let light := (← rd (← anchoredOf cells)) + (← bigWords.get) / 4
  work.modify (· + numCells.toNat + light.toNat / 16)
  -- after them: see `push`, then the number of objects, and how many owners were ever found alive
  let top := objs + 8 * (total + spare)
  let count := top + 24
  wr (top + 32) (← metOwners.get).toUSize
  let rec cellsIn (i : USize) : BaseIO Unit := do
    if i < young then
      let c ← rd (cellPlace cells i)
      wr c ((← rd c) ||| metBit)
      wr (objs + 8 * i) c
      cellsIn (i + 1)
  cellsIn 0
  wr count young
  let rec cEdges (i : USize) : BaseIO Unit := do
    if i < numNodes then
      cKids g (nodes + 56 * i) (fun _ => pure ()) fun c h => meet objs total count c h
      cEdges (i + 1)
  cEdges 0
  -- the table refers to each weak reference, and these to what was taken out of them: this is explained, and what they lead to is gone through as the rest
  let numWeak : USize ← if weak == 0 then pure 0 else rd weak
  let rec weakEdges (i : USize) : BaseIO Unit := do
    if i < numWeak then
      let e := weakIn weak i
      let w ← rd e
      meet objs total count w (← rd w)
      if (← rd (e + 40)) != 0 then
        let c ← rd (e + 16)
        if c &&& 1 == 0 then meet objs total count c (← rd c)
        let p ← rd (e + 24)
        if p &&& 1 == 0 then meet objs total count p (← rd p)
      weakEdges (i + 1)
  weakEdges 0
  let rec @[specialize] edges (i : USize) : BaseIO Unit := do
    if i < (← rd count) then
      ahead (← rd (objs + 8 * i + 64))
      kids own (← rd (objs + 8 * i)) g ext (fun n => do wr (n + 8) ((← rd (n + 8)) - 1)) fun c h => meet objs total count c h
      edges (i + 1)
  edges 0
  let num ← rd count
  -- What is held from elsewhere, and all it leads to: the counts are restored on the way. What is to be gone through is noted in the room that is left after the
  -- objects. There may not be enough: what found no place has a count again, though it is not alive, so that it is taken for something held from elsewhere, now or
  -- in another pass. `LEANPYTHON_GCCHECK` has nearly no room for one of the two searches, to check this too.
  let stack := objs + 8 * num
  wr top stack
  wr (top + 8) (if all then stack + 8 * 4 else top)
  let rec @[specialize] spread (alive : USize) : BaseIO USize := do
    let p ← rd top
    if p == stack then return alive
    wr top (p - 8)
    let o ← rd (p - 8)
    if g != 0 && o &&& 1 == 1 then
      cKids g (o - 1) (fun n => cAlive top n) fun c h => reach top c h
      spread alive
    else
      kids own o g ext (fun n => cAlive top n) (fun c h => reach top c h) fun o => do if (← rd (o + 24)) >>> 32 == 0 then noteMet (top + 32) o
      spread (alive + 1)
  let here ← place.get
  let rec roots (i alive : USize) : BaseIO USize := do
    if i < num then
      let o ← rd (objs + 8 * i)
      let h ← rd o
      let held ← if h &&& aliveBit != 0 then pure false
        else if h &&& 0xFFFFFFFF != 0 then pure true
        else if h >>> 56 != 254 then pure false
        else if (← rd (o + 8)) != own then pure false
        else
          let d ← rd (o + 16)
          pure (if keep || d &&& placeBits != here then d &&& ~~~placeBits != 0 else false)
      if held then
        wr o (h ||| aliveBit)
        discard <| push top o
        roots (i + 1) (← spread alive)
      else roots (i + 1) alive
    else return alive
  let rec cRoots (i alive : USize) : BaseIO USize := do
    if i < numNodes then
      let n := nodes + 56 * i
      if (← rd (n + 8)) != 0 || keep && (← rd (n + 48)) != 0 then  -- read anyway: a whole node
        cAlive top n
        cRoots (i + 1) (← spread alive)
      else cRoots (i + 1) alive
    else return alive
  let rec passes (alive : USize) : BaseIO USize := do
    wr (top + 16) 0
    let alive ← roots 0 (← cRoots 0 alive)
    if (← rd (top + 16)) != 0 then passes alive else return alive
  let alive ← passes 0
  -- Then what the weak references to the objects that are alive hold: how many of the others there are.
  let rec weakAlive (i left : USize) : BaseIO USize := do
    if i < numWeak then
      let e := weakIn weak i
      let a ← rd (e + 40)
      if a == 0 then weakAlive (i + 1) left
      -- an anchored one has no mark
      else if (← rd a) &&& (metBit ||| aliveBit) != metBit then
        wake top e
        weakAlive (i + 1) left
      else weakAlive (i + 1) (left + 1)
    else return left
  let rec index (tab last i : USize) : BaseIO Unit := do
    if i < numWeak then
      let e := weakIn weak i
      let a ← rd (e + 40)
      if a != 0 then
        let q ← slotOf tab last a
        wr q a
        wr (e + 48) (← rd (q + 8))
        wr (q + 8) (i + 1)
      index tab last (i + 1)
  let rec wakeAll (i : USize) : BaseIO Unit := do
    if i != 0 then
      let e := weakIn weak (i - 1)
      if (← rd (e + 40)) != 0 then wake top e
      wakeAll (← rd (e + 48))
  let rec @[specialize] spreadOn (tab last alive : USize) : BaseIO USize := do
    let p ← rd top
    if p == stack then return alive
    wr top (p - 8)
    let o ← rd (p - 8)
    if g != 0 && o &&& 1 == 1 then
      cKids g (o - 1) (fun n => cAlive top n) fun c h => reach top c h
      spreadOn tab last alive
    else
      kids own o g ext (fun n => cAlive top n) (fun c h => reach top c h) fun o => do if (← rd (o + 24)) >>> 32 == 0 then noteMet (top + 32) o
      if tab != 0 then if (← rd o) >>> 56 == 253 then
        let q ← slotOf tab last o
        if (← rd q) != 0 then wakeAll (← rd (q + 8))
      spreadOn tab last (alive + 1)
  -- Nearly always, all that these hold was known to be alive. If not, it may lead to the object of another one, and so on: these are found by their address when
  -- they are gone through, so that a chain of them takes a time in its length. Without memory for that, or without room on the way, they are found by the next turn.
  let rec weakOn (alive : USize) : BaseIO (USize × USize) := do
    let left ← weakAlive 0 0
    if (← rd top) == stack && (← rd (top + 16)) == 0 then return (alive, left)  -- read anyway: both are always there
    let size := powerFrom (2 * left + 2) 16
    let tab ← if left == 0 then pure 0 else callocPrim (16 * size)
    if tab != 0 then index tab (size - 1) 0
    let alive ← spreadOn tab (size - 1) alive
    freePrim tab
    weakOn (← if (← rd (top + 16)) != 0 then passes alive else pure alive)
  let (alive, left) ← if numWeak == 0 then pure (alive, 0) else weakOn alive
  -- most of the time there is no garbage
  let allAlive := alive == num
  let metNow ← rd (top + 32)
  let rec weakBack (i : USize) : BaseIO Unit := do
    if i < numWeak then
      let e := weakIn weak i
      giveOne (← rd e)
      if left != 0 then if (← rd (e + 40)) != 0 then
        let c ← rd (e + 16)
        if c &&& 1 == 0 then giveOne c
        let p ← rd (e + 24)
        if p &&& 1 == 0 then giveOne p
      weakBack (i + 1)
  weakBack 0
  let rec @[specialize] dead (i : USize) (out : Array USize) : BaseIO (Array USize) := do
    if i < num then
      let o ← rd (objs + 8 * i)
      let h ← rd o
      if h &&& aliveBit == 0 then
        kids own o g ext (fun _ => pure ()) fun c h => if h &&& metBit != 0 then wr32 c ((h &&& 0xFFFFFFFF) + 1).toUInt32 else pure ()
        let owner ← if h >>> 56 != 254 then pure false else if (← rd (o + 8)) != own then pure false else pure ((← rd (o + 16)) &&& ~~~placeBits != 0)
        dead (i + 1) (if owner then out.push o else out)
      else dead (i + 1) out
    else return out
  let owners ← if allAlive then pure #[] else dead 0 #[]
  let shapes ← shown.get
  let mut boxes := #[]
  if !allAlive && !shapes.isEmpty then
    for i in [0:num.toNat] do
      let o ← rd (objs + 8 * i.toUSize)
      let h ← rd o
      if h &&& aliveBit == 0 && shapes.contains ((h &&& ~~~(metBit ||| aliveBit)) >>> 32) then boxes := boxes.push o
  let rec cDead (i : USize) (out mirrors : Array USize) : BaseIO (Array USize × Array USize) := do
    if i < numNodes then
      let n := nodes + 56 * i
      if (← rd (n + 32)) == 0 then
        cKids g n (fun _ => pure ()) fun c h => if h &&& metBit != 0 then wr32 c ((h &&& 0xFFFFFFFF) + 1).toUInt32 else pure ()
        let kind ← rd (n + 40)
        if kind == 1 then cDead (i + 1) (out.push (← rd n)) mirrors
        else if kind == 2 then cDead (i + 1) out (mirrors.push (← rd n))
        else cDead (i + 1) out mirrors
      else cDead (i + 1) out mirrors
    else return (out, mirrors)
  let (natives, mirrors) ← cDead 0 #[] #[]
  let rec weakDead (i : USize) (gone : Std.HashSet USize) : BaseIO (Std.HashSet USize) := do
    if i < numWeak then
      let e := weakIn weak i
      let w ← rd e
      let gone := if (← rd w) &&& (metBit ||| aliveBit) == metBit then gone.insert w else gone
      let a ← rd (e + 32)
      weakDead (i + 1) (← if a == 0 then pure gone else if (← rd a) &&& (metBit ||| aliveBit) == metBit then pure (gone.insert a) else pure gone)
    else return gone
  let gone ← if allAlive then pure {} else weakDead 0 {}
  -- what refers to what in the garbage, for the order of the finalizers
  let mut graph : Order.Graph := {}
  let mut places := #[]
  -- the objects that the owners lead to, in the order in which they are met, then the counts of references of these; the number of each stands in the place of its
  -- count meanwhile, with the highest bit, which no count has here (`meet`): nothing else uses the garbage now
  let near ← if owners.size < 2 then pure 0 else take' (12 * num) false false
  if near != 0 then
    let counts := near + 8 * num
    let place ← mkCell (0 : USize)
    let out ← mkCell (#[] : Array Nat)
    -- The number of a dead object. CPython goes through a list and a tuple from the end: here they are the array in a cell, and the one in a value of a tuple.
    let number (c h : USize) (backwards : Bool) : BaseIO USize := do
      let n := h &&& 0xFFFFFFFF
      if n &&& 0x80000000 != 0 then return n &&& 0x7FFFFFFF
      let i ← place.get
      wr (near + 8 * i) (if backwards && h >>> 56 == 246 then c ||| 1 else c)
      wr32 (counts + 4 * i) n.toUInt32
      wr32 c (i ||| 0x80000000).toUInt32
      place.set (i + 1)
      return i
    let edge (backwards : Bool) (c h : USize) : BaseIO Unit := do
      if h &&& (metBit ||| aliveBit) == metBit then
        let i ← number c h backwards
        out.modify (·.push i.toNat)
    for o in owners do
      places := places.push ((← number o (← rd o) false).toNat, ← rd (o + 24))
    let mut starts := #[0]
    for i in [0:num.toNat] do
      if i.toUSize == (← place.get) then break
      let o ← rd (near + 8 * i.toUSize)
      if o &&& 1 != 0 then
        let o := o - 1
        let n ← rd (o + 8)
        for i in [0:n.toNat] do
          let c ← rd (o + 24 + 8 * (n - 1 - i.toUSize))
          if c &&& 1 == 0 && c != 0 then edge false c (← rd c)
      else
        let tag := (← rd o) >>> 56
        kids own o g ext (fun _ => pure ()) (edge (tag == 253 || tag == tupleTag))
      starts := starts.push (← out.get).size
    for i in [0:(← place.get).toNat] do wr32 ((← rd (near + 8 * i.toUSize)) &&& ~~~1) (← rd32 (counts + 4 * i.toUSize))
    freePrim near
    graph := { starts, kids := ← out.get }
  let rec pack (i n : USize) : BaseIO USize := do
    if i < young then
      let c ← rd (cellPlace cells i)
      if (← rd c) &&& aliveBit == 0 then wr (cellPlace cells n) c; pack (i + 1) (n + 1)
      else pack (i + 1) n
    else return n
  let n ← if allAlive then pure 0 else pack 0 0
  -- garbage is looked at once: what was made pays for it, and it does not put off the next collection (`pace`)
  work.modify (· - n.toNat)
  if let some was := ← grownUp.get then
    let mut now := was
    for i in [0:num.toNat] do
      let o ← rd (objs + 8 * i.toUSize)
      let h ← rd o
      if h &&& (aliveBit ||| oldBit) == aliveBit && (h >>> 56 == 253 || h >>> 56 == 246) then now := now.push o
    grownUp.set (some now)
  let rec clean (i : USize) : BaseIO Unit := do
    if i < num then
      let o ← rd (objs + 8 * i)
      let h ← rd o
      wr o ((h &&& ~~~(metBit ||| aliveBit)) ||| (if h >>> 56 == 253 || h >>> 56 == 246 then oldBit else 0))
      clean (i + 1)
  clean 0
  metOwners.set metNow.toNat
  placedOwners.set (← ownersMade.get)
  if !all then
    let new := sooner + (← extend own (young - n) objs total)
    seen.set (numCells - n - new).toNat
    nextCost.set (numCells - n - new + (light + new) / 16).toNat
    work.modify (· + new.toNat)
  if telling then
    discard <| (IO.eprintln s!"gc: {numCells} cells gone through, {(← table.get).2} anchored, {again} of them read again, {num} objects met, {n} cells of garbage").toBaseIO
  -- the list serves for the contents of the garbage
  let contents ← if n == 0 then do freePrim objs; pure 0 else do
    let less ← reallocPrim objs (8 * n) (8 * n)
    pure (if less == 0 then objs else less)
  return some { cells, contents, numCells := n, owners, graph, places, boxes, weak := gone, natives, mirrors }

/-- Did the cell or array at this address live through a collection? -/
@[noinline] def isOld (a : USize) : BaseIO Bool := return (← rd a) &&& oldBit != 0

/-- Is this weak reference garbage, or are these the attributes of an object that is? -/
def Found.isDead (f : Found) (a : USize) : Bool := f.weak.contains a

/-- The owners in the order in which CPython finalizes (`Order.lean`). `file`: which part of a file the content of an owner is (`Order.Item.file`); `fresh`: nothing was
made that would have made CPython collect since the last search. -/
@[noinline] def Found.inOrder (f : Found) (file : U → BaseIO Nat) (fresh : Bool) : BaseIO Found := do
  if f.places.size < 2 || f.places.size != f.owners.size then return f
  let mut items := #[]
  let mut at_ := Array.replicate f.graph.size 0
  for (node, w) in f.places, o in f.owners do
    at_ := at_.set! node o
    let c ← cellAt ((← rd (o + 16)) &&& ~~~placeBits)
    items := items.push { node, made := (w &&& 0xFFFFFFFF).toNat, met := (w >>> 32).toNat, file := ← file c }
  let sorted := Order.order f.graph items fresh
  -- none may be missed: it would never be finalized
  if sorted.size != items.size then return f
  return { f with owners := sorted.map (at_[·.node]!), graph := {}, places := #[] }

/-- Has the owner at this address nothing to own? -/
def disarmed (o : USize) : BaseIO Bool := return (← rd (o + 16)) &&& ~~~placeBits == 0
/-- What the garbage owners own. -/
@[noinline] def Found.owns (f : Found) : BaseIO (Array U) := do
  f.owners.mapM fun o => do cellAt ((← rd (o + 16)) &&& ~~~placeBits)

/-- Contents of the garbage owners, but of those where `skip` says so; the owners are disarmed, and `after` gets each with its content. What it answers is taken in place
of this one. -/
@[noinline] def Found.owned (f : Found) (skip : U → BaseIO Bool := fun _ => pure false) (after : Guard → U → BaseIO U := fun _ u => pure u) :
    BaseIO (Array (Cell Unit)) := do
  let mut out := #[]
  for o in f.owners do
    if ← skip (← cellAt ((← rd (o + 16)) &&& ~~~placeBits)) then continue
    -- the reference held by the owner is handed over
    let u := (← rd (o + 16)) &&& ~~~placeBits
    wr (o + 16) 0
    let c ← cellAt u
    decPrim u
    out := out.push ⟨← after (← reviveGuard o) c, ⟨()⟩⟩
  return out

/-- Empty the garbage cells, which frees them; `before` runs while they are held and still full. What reads a cell later must find something of its kind
there (`CWorld.void`): an emptied one has 1. -/
@[noinline] partial def Found.clear (f : Found) (before : BaseIO Unit := pure ()) : BaseIO Unit := do
  -- the cells outlive their contents, whose release may refer to them
  hold 0
  before
  keep 0
  if let some w ← cWorld.get then w.void f.natives (f.cells + 24) f.contents f.numCells
  drop f.contents f.numCells
  drop (f.cells + 24) f.numCells
where
  hold (i : USize) : BaseIO Unit := do
    if i < f.numCells then
      let c ← rd (f.cells + 24 + 8 * i)
      wr32 c ((← rd32 c) + 1)
      hold (i + 1)
  keep (i : USize) : BaseIO Unit := do
    if i < f.numCells then
      let c ← rd (f.cells + 24 + 8 * i)
      let x ← rd (c + 8)
      -- bytes refer to nothing (`LeanScalarArray`): they stay, as in CPython, whose bytearrays the collector does not know
      let bytes ← if x == 0 || x &&& 1 != 0 then pure false else pure ((← rd x) >>> 56 == 248)
      if bytes then wr (f.contents + 8 * i) 1 else
        wr (f.contents + 8 * i) x
        wr (c + 8) 1
      keep (i + 1)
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
  ownersMade.modify (· - 1)
  return c

/-- Set by `tick` when it is time to collect, or to see if it is (`overdue`). -/
initialize due : Cell Bool ← mkCell false
@[export lp_gc_due] private def setDue : BaseIO Unit := do due.set true; attention.set true
/-- Count one more object that may belong to a cycle; also sets how many remain before a collection when `n` is not 0. `due` is set when none remains, and
every 1024 objects. The biggest `n` asks how many were counted since, also when that went on after the time to collect; the one before, whether that time came.
With the highest bit alone, the rest of `n` is how many may remain at most: what was counted stays counted. -/
@[extern c inline "({ extern lean_object* lp_gc_due(); static size_t left_ = 200000, all_ = 200000; size_t n_ = #1; if (n_ == (size_t)-1) n_ = all_ - left_; else if (n_ == (size_t)-2) n_ = left_ == 0 || left_ > all_; else if (n_ >> 63) { n_ = n_ << 1 >> 1; if (left_ - 1 >= n_) { all_ -= left_ - n_; left_ = n_; } } else if (n_) left_ = all_ = n_; else if ((--left_ & 1023) == 0) lp_gc_due(); n_; })"]
private opaque tickPrim (n : USize) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld USize // Lists (fun _ => False) w o.state } := ⟨⟨0, w⟩, .refl _ w⟩
@[noinline] private def tickAny (n : USize) : BaseIO USize := fun w => (tickPrim n w).1
def tick (n : USize) : BaseIO Unit := discard <| tickAny n
/-- Objects counted since the last collection. -/
def made : BaseIO USize := tickAny (0 - 1)
/-- Were as many objects made as `tick` was told? It stays so until `tick` is told again: the count is that of the process, and an interpreter that wants
no collection leaves its turn to another one. -/
def overdue : BaseIO Bool := return (← tickAny (0 - 2)) != 0
/-- The collection comes after `n` objects, or sooner if fewer remained; also when its time came already. What was counted is kept. -/
def within (n : USize) : BaseIO Unit := discard <| tickAny (n ||| 0x8000000000000000)
/-- See at the next safe point if it is time to collect. -/
def remind : BaseIO Unit := setDue
/-- Memory of the process in KB: the most that it had, or what it has now, which takes ten times longer to know. 0 if the system does not tell. -/
@[extern c inline "({\n%:ifdef __APPLE__\nextern int getrusage(int, void*); extern unsigned mach_task_self_; extern int task_info(unsigned, unsigned, void*, unsigned*); size_t k_ = 0; \
  if (#1) { long u_[40] = {0}; if (getrusage(0, u_) == 0) k_ = (size_t)u_[4] / 1024; } else { /* TASK_VM_INFO, phys_footprint */ uint32_t t_[100]; unsigned c_ = 38; if (task_info(mach_task_self_, 22, t_, &c_) == 0) k_ = *(uint64_t*)(t_ + 36) / 1024; } k_;\n%:else\n extern int getrusage(int, void*); extern int open(const char*, int, ...); extern long read(int, void*, size_t); extern int close(int); extern long sysconf(int); size_t k_ = 0; if (#1) { long u_[40] = {0}; if (getrusage(0, u_) == 0) k_ = u_[4]; } else { char b_[100]; int f_ = open(\"/proc/self/statm\", 02000000); if (f_ >= 0) { long n_ = read(f_, b_, 99); close(f_); if (n_ > 0) { b_[n_] = 0; char* p_ = b_; while (*p_ && *p_ != ' ') p_++; while (*p_ == ' ') p_++; while (*p_ >= '0' && *p_ <= '9') k_ = 10 * k_ + (*p_++ - '0'); k_ *= sysconf(30) / 1024; } } } k_; \n%:endif\n})"]
private opaque memoryPrim (most : Bool) : BaseIO USize
@[noinline] def memory (most : Bool) : BaseIO Nat := return (← memoryPrim most).toNat
/-- Addresses that the process has, in KB; 0 if the system does not tell (macOS, which has no limit of them either). -/
@[extern c inline "({ size_t k_ = 0;\n%:ifndef __APPLE__\nextern int open(const char*, int, ...); extern long read(int, void*, size_t); extern int close(int); extern long sysconf(int); char b_[32]; \
  int f_ = open(\"/proc/self/statm\", 02000000); if (f_ >= 0) { long n_ = read(f_, b_, 31); close(f_); for (long i_ = 0; i_ < n_ && b_[i_] >= '0' && b_[i_] <= '9'; i_++) k_ = 10 * k_ + (b_[i_] - '0'); k_ *= sysconf(30) / 1024; }\n%:endif\n k_; })"]
private opaque addressesPrim : BaseIO USize
@[noinline] def addresses : BaseIO Nat := return (← addressesPrim).toNat
/-- Processor time of the process, in microseconds. -/
@[extern c inline "({ extern int clock_gettime(int, void*); long t_[2] = {0}; clock_gettime(\n%:ifdef __APPLE__\n12\n%:else\n2\n%:endif\n, t_); (size_t)(t_[0] * 1000000 + t_[1] / 1000); })"]
private opaque cpuPrim : BaseIO USize
@[noinline] def cpu : BaseIO Nat := return (← cpuPrim).toNat
/-- Limits in KB, 0 if there is none: of addresses (`RLIMIT_AS`, `RLIMIT_DATA`), or of memory, for the control group of the process, as a container shows it. -/
@[extern c inline "({ extern int getrlimit(int, void*); extern int open(const char*, int, ...); extern long read(int, void*, size_t); extern int close(int); size_t k_ = 0; \
  if (#1) { size_t a_[2], b_[2]; if (getrlimit(\n%:ifdef __APPLE__\n5\n%:else\n9\n%:endif\n, a_)) a_[0] = -1; if (getrlimit(2, b_) == 0 && b_[0] < a_[0]) a_[0] = b_[0]; \
    k_ = a_[0] >= (size_t)-1 >> 1 ? 0 : a_[0] / 1024; } \
  else {\n%:ifndef __APPLE__\n char b_[32]; int f_ = open(\"/sys/fs/cgroup/memory.max\", 02000000); if (f_ < 0) f_ = open(\"/sys/fs/cgroup/memory/memory.limit_in_bytes\", 02000000); \
    if (f_ >= 0) { long n_ = read(f_, b_, 31); close(f_); for (long i_ = 0; i_ < n_ && b_[i_] >= '0' && b_[i_] <= '9'; i_++) k_ = 10 * k_ + (b_[i_] - '0'); k_ /= 1024; if (k_ >> 40) k_ = 0; }\n%:endif\n } k_; })"]
private opaque limitPrim (addresses : Bool) : BaseIO USize
@[noinline] def limit (addresses : Bool) : BaseIO Nat := return (← limitPrim addresses).toNat
@[extern c inline "({ extern void mi_collect(_Bool); mi_collect(1); lean_box(0); })"] private opaque giveBackPrim : BaseIO Unit
/-- Give the pages that have nothing any more to the system now, which the allocator would do some time later: about 0.1 ms for a MB. -/
def giveBack : BaseIO Unit := do
  discard <| keepAside 4
  giveBackPrim
  discard <| keepAside 5

end LeanPython.VM.Gc
