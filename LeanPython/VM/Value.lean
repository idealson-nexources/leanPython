import Std.Data.HashSet
import LeanPython.VM.Fast

/-
Runtime values.

Mutable objects are real references. Lean's kernel rejects `IO.Ref (… Value …)` inside
`inductive Value`, so constructors carry the untyped handle that `IO.Ref` itself wraps
(`ST.RefPointed.type`); `U.ref α` puts the type back. Every constructor below documents
its payload type: reading a handle at another type is a bug.
-/
set_option autoImplicit false

namespace LeanPython.VM

/-- Untyped handle to a mutable cell. -/
abbrev U : Type := ST.RefPointed.type
instance : Nonempty U := ST.RefPointed.property

@[extern c inline "({ extern void _Z22_mi_theap_options_initP10mi_theap_s(mi_theap_t*) __attribute__((weak)); \
  mi_option_set_default(mi_option_page_full_retain, 0); \
  if (_Z22_mi_theap_options_initP10mi_theap_s) _Z22_mi_theap_options_initP10mi_theap_s(mi_theap_get_default()); lean_box(0); })"]
private opaque keepPagePrim : BaseIO Unit
/- The allocator gives a page back as soon as it is empty, unless it is the only one of its size in the queue; but it also leaves two full pages in
there. An object made and dropped at each turn of a loop then takes a page and gives it back each time (2500 instructions) when all others are full:
which programs, and which runs, are concerned depends on how many objects they happen to have. So full pages leave the queue. Threads read
this when they start; the second call is for the one that is running. `MIMALLOC_PAGE_FULL_RETAIN` still has the last word. -/
initialize keepPagePrim

/- GMP takes the digits of its numbers from `malloc`, which costs more than the operation itself for numbers of a few words: it is given the
allocator of the other objects. What it allocated before that still goes back to where it came from. A word 0 goes before the digits: whoever walks the
heap (`Gc.block`, `Gc.oldBlock`) takes the first word of a block for the header of an object, and digits may look like any header. -/
@[extern c inline "({ size_t* p_ = (size_t*)mi_malloc(#1 + 8); if (__builtin_expect(!p_, 0)) lean_internal_panic_out_of_memory(); *p_ = 0; (size_t)(p_ + 1); })"]
private opaque digitsPrim (n : USize) : USize
@[extern c inline "({ extern void* realloc(void*, size_t); size_t* o_ = (size_t*)#1; size_t r_; \
  if (mi_is_in_heap_region(o_)) { size_t* p_ = (size_t*)mi_realloc(o_ - 1, #2 + 8); r_ = p_ ? (size_t)(p_ + 1) : 0; } else r_ = (size_t)realloc(o_, #2); \
  if (__builtin_expect(!r_, 0)) lean_internal_panic_out_of_memory(); r_; })"]
private opaque moreDigitsPrim (p n : USize) : USize
@[extern c inline "({ extern void free(void*); size_t* o_ = (size_t*)#1; if (__builtin_expect(mi_is_in_heap_region(o_), 1)) mi_free(o_ - 1); else free(o_); (size_t)0; })"]
private opaque dropDigitsPrim (p : USize) : USize
@[export lp_digits] private def digits (n : USize) : USize := digitsPrim n
@[export lp_more_digits] private def moreDigits (p _ n : USize) : USize := moreDigitsPrim p n
@[export lp_drop_digits] private def dropDigits (p _ : USize) : USize := dropDigitsPrim p
@[extern c inline "({ extern void __gmp_set_memory_functions(void* (*)(size_t), void* (*)(void*, size_t, size_t), void (*)(void*, size_t)); \
  extern size_t lp_digits(size_t); extern size_t lp_more_digits(size_t, size_t, size_t); extern size_t lp_drop_digits(size_t, size_t); \
  __gmp_set_memory_functions((void* (*)(size_t))lp_digits, (void* (*)(void*, size_t, size_t))lp_more_digits, (void (*)(void*, size_t))lp_drop_digits); lean_box(0); })"]
private opaque ownDigitsPrim : BaseIO Unit
initialize ownDigitsPrim

-- Lean marks every value stored in a reference that is reachable from a global (`initialize`)
-- as shared between threads, and such values are copied on each update. That covers nearly the
-- whole Python heap (`sys.modules`, classes, frames), while the interpreter runs on a single
-- thread. These accessors read and write the same reference objects without the marking.
-- **What the type of `cellGet` says is believed of the line of C below**, not proved: that it leaves the world as it was (`o.state = w`; `Cell.get_state`, `Kernel.get_keeps`). The line writes no cell and no mark of a cell. It reads
-- `m_value`, and counts one reference more to what stands there: `lean_inc` does nothing to a scalar nor to an object whose count is 0 or stuck, adds 1 for an object of one thread, and for one that threads share it changes the
-- count in one atomic step. Only the thread that has the turn reads or writes a cell, so that nobody writes `m_value` meanwhile, but for one place:
-- `anyhow` (`Capi/State.lean`) goes on without the turn after a second, for C code that makes or ends a thread state (CPython lets it make one without the turn), and may write `stateCount`, `states'`, `stash` and `sentinel`, of which no law speaks.
-- **Not of the cells that the end of an object, the allocator or a signal writes**: between two reads of one of these the compiler may let go of an object, and what its end writes would belong to no step. They are `Late`, read in another way.
-- **The world is what the cells hold, and what waits; the counts of references are not in it**, and were not before: Lean takes and gives back references where the proofs see nothing (`let b := #[a]`). So what a primitive answers that
-- looks at a count (`lean_is_exclusive`, `m_rc`) follows from no world, and a law on it has to be true whatever the counts are.
-- `cellRead` says nothing of the kind, and must not: where the mark 1 stands, it writes the cell. What it does say, that `cellGet` would then give the same, its last line does: it reads the same word, after that write.
@[extern c inline "({ lean_object* v_ = ((lean_ref_object*)#3)->m_value; lean_inc(v_); v_; })"]
private opaque cellGet {α : Type} [Nonempty α] (c : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld α // o.state = w } := ⟨⟨Classical.ofNonempty, w⟩, rfl⟩
-- `m_other`, a byte of the header that the runtime does not use for cells, marks the cells of lists, dicts and sets that C code has a block for:
-- 1, C may have changed the block of this list since it was compared; 2, tell when the cell changes (`Capi/Core.lean`).
-- 4, the object has a block that sleeps. For the collector (`Gc.lean`): 8, the cell is anchored; it becomes 16 when the cell is written.
-- Code that writes the content of a cell without `cellSet` owes these marks itself. When it changes what the cell refers to:
-- `if (r->m_other & 8) r->m_other ^= 24` (`parkPrim` in `Eval.lean`), and `lp_lent_out` for 2 if C may have a block for the cell. What is written into
-- the cell of a dict always goes through `cellSet`, which tells those who watch it (128).
-- Without a mark: `slotSetPrim` and `slotIntPrim`, since slots of frames and closures are never anchored (`Gc.anchor`); `iterStepPrim`,
-- `putStatusPrim` and `setPosPrim`, which change numbers only. A miss keeps garbage: `LEANPYTHON_GCCHECK=1` stops at it.
-- For `tracemalloc`, on texts and arrays too: 32, known. The runtime uses 128 in texts and arrays, and the whole of it in bytes and constructors;
-- on the attributes of a code object: 128, `sys.monitoring` has events for it (`Mon.watched`).
-- On the cell of any other dict: 128, C code watches it (`PyDict_Watch`, `Capi/Observe.lean`), and has to know what is written before it is there. No
-- program reaches the attributes of a code object as a dict, so that C cannot watch them; `watchTake` and `watchSet` are called for them, and find nothing.
-- Lean sets the whole byte to 0 when it makes a cell; the two marks of a search of `Gc.lean` lie below it, in the size.
/-- Is C to be called before this cell is read or written (1, 2, 128)? No code of the interpreter asks: `cellRead`, `cellTake` and `cellSet` look at the marks themselves. It stands here so that their types can speak of it. -/
@[extern c inline "((uint8_t)((((lean_object*)#1)->m_other & 131) != 0))"]
private opaque owedPrim (c : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Bool // o.state = w } := ⟨⟨false, w⟩, rfl⟩
/-- What the cell holds in this world, read as `α`. -/
noncomputable def content (α : Type) [Nonempty α] (c : U) (w : ST.Internal.Void IO.RealWorld) : α := (cellGet c w).1.val
def isDue (c : @& U) : BaseIO Bool := fun w => (owedPrim c w).1
noncomputable def dueC (c : U) (w : ST.Internal.Void IO.RealWorld) : Bool := (isDue c w).val
/-- Every debt is as it was, and every other cell gives what it gave, read as anything. -/
def Rest (c : U) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  (∀ d, dueC d w' = dueC d w) ∧ ∀ (α : Type) [Nonempty α] (d : U), d ≠ c → content α d w' = content α d w
theorem Rest.refl (c : U) (w : ST.Internal.Void IO.RealWorld) : Rest c w w := ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
/-- Every debt is as it was, and every cell gives what it gave. Not that the world is the same: of two steps of which that is said it is proved that they give the same, which is false of a count, or of a cell that is `Late`. -/
def Still (w w' : ST.Internal.Void IO.RealWorld) : Prop := (∀ d, dueC d w' = dueC d w) ∧ ∀ (α : Type) [Nonempty α] (d : U), content α d w' = content α d w
theorem Still.refl (w : ST.Internal.Void IO.RealWorld) : Still w w := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
-- **What the types of `cellRead`, `cellTake` and `cellSet` say is believed of their C**: of a cell on which nothing is owed, that no mark 1, 2, 128 of any cell and no other cell changes, and that a take gives what was there. The lines
-- call C at the marks 1, 2, 128 only. What a write lets go of (`lean_dec`) runs no code of a program: its end is noted in cells that are `Late`, of which `content` is not asked, and in the mark 8, of which `dueC` does not speak.
@[extern c inline "({ extern lean_object* lp_lent_in(size_t); lean_object* r_ = #3; if (__builtin_expect(r_->m_other & 1, 0)) lp_lent_in((size_t)r_); lean_object* v_ = ((lean_ref_object*)r_)->m_value; lean_inc(v_); v_; })"]
private opaque cellRead {α : Type} [Nonempty α] (c : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld α // content α c o.state = o.val ∧ (dueC c w = false → o.state = w) } := ⟨⟨content α c w, w⟩, rfl, fun _ => rfl⟩
-- For the cells that are `Late`: its type promises nothing.
@[extern c inline "({ lean_object* v_ = ((lean_ref_object*)#3)->m_value; lean_inc(v_); v_; })"]
private opaque latePrim {α : Type} [Nonempty α] (c : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld α // Still w o.state } := ⟨⟨content α c w, w⟩, .refl w⟩
@[inline] private def lateGet {α : Type} [Nonempty α] (c : @& U) : BaseIO α := fun w => (latePrim c w).1
@[extern c inline "({ extern lean_object* lp_lent_out(size_t); extern size_t lp_watch_set(size_t, size_t); lean_object* a_ = #3; if (__builtin_expect(((lean_object*)#2)->m_other & 138, 0)) { lean_object* m_ = (lean_object*)#2; \
  if (m_->m_other & 128) a_ = (lean_object*)lp_watch_set((size_t)m_, (size_t)a_); if (m_->m_other & 2) lp_lent_out((size_t)m_); if (m_->m_other & 8) m_->m_other ^= 24; } \
  lean_object* o_ = ((lean_ref_object*)#2)->m_value; ((lean_ref_object*)#2)->m_value = a_; lean_dec(o_); lean_box(0); })"]
private opaque cellSet {α : Type} (c : @& U) (a : α) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Unit // dueC c w = false → Rest c w o.state } := ⟨⟨(), w⟩, fun _ => .refl c w⟩
-- writes: `Cell.set` puts something back
-- (the seventh byte of the header is `m_other`: one instruction tests it, as before 128 was added)
@[extern c inline "({ extern lean_object* lp_lent_in(size_t); extern lean_object* lp_watch_take(size_t); if (__builtin_expect(((uint8_t*)#3)[6] & 129, 0)) { lean_object* m_ = (lean_object*)#3; \
  if (m_->m_other & 1) lp_lent_in((size_t)m_); if (m_->m_other & 128) lp_watch_take((size_t)m_); } lean_object* o_ = ((lean_ref_object*)#3)->m_value; ((lean_ref_object*)#3)->m_value = lean_box(0); o_; })"]
private opaque cellTake {α : Type} [Nonempty α] (c : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld α // dueC c w = false → o.val = content α c w ∧ Rest c w o.state } := ⟨⟨content α c w, w⟩, fun _ => ⟨rfl, .refl c w⟩⟩

@[extern c inline "({ ((lean_object*)#1)->m_other &= 127; lean_box(0); })"] private opaque unwatchPrim (c : @& U) : BaseIO Unit

/-- A mutable reference for single-threaded use. -/
structure Cell (α : Type) where
  ref : U
  h : Nonempty α

/-- `memmem` for macOS, whose own compares every place anew and does not find an empty text: long texts are searched in linear time, by the algorithm
"Two-Way" of Crochemore and Perrin, with a table of shifts. The address found, or 0. Named `lp_memmem` in C. -/
@[extern c inline "({ extern void* memmem(const void*, size_t, const void*, size_t); const uint8_t *h_ = (const uint8_t*)#1, *z_ = h_ + #2, *n_ = (const uint8_t*)#3; size_t l_ = #4, r_ = 0; \
  if (l_ == 0) r_ = (size_t)h_; else if (l_ <= #2) { if (l_ == 1) r_ = (size_t)__builtin_memchr(h_, *n_, #2); else if (l_ < 16 || #2 < 1024) r_ = (size_t)memmem(h_, #2, n_, l_); else { \
    size_t t_[256] = {0}, i_, j_, k_, p_, s_ = 0, q_ = 1, m_ = 0, m0_; for (i_ = 0; i_ < l_; i_++) t_[n_[i_]] = i_ + 1; \
    for (int o_ = 0; o_ < 2; o_++) { i_ = (size_t)-1; j_ = 0; k_ = p_ = 1; \
      while (j_ + k_ < l_) { uint8_t a_ = n_[i_ + k_], b_ = n_[j_ + k_]; if (a_ == b_) { if (k_ == p_) { j_ += p_; k_ = 1; } else k_++; } \
        else if (o_ ? a_ < b_ : a_ > b_) { j_ += k_; k_ = 1; p_ = j_ - i_; } else { i_ = j_++; k_ = p_ = 1; } } \
      if (!o_ || i_ + 1 > s_) { s_ = i_ + 1; q_ = p_; } } \
    if (__builtin_memcmp(n_, n_ + q_, s_)) { m0_ = 0; q_ = s_ > l_ - s_ ? s_ : l_ - s_ + 1; } else m0_ = l_ - q_; \
    while ((size_t)(z_ - h_) >= l_) { k_ = l_ - t_[h_[l_ - 1]]; if (k_) { if (k_ < m_) k_ = m_; h_ += k_; m_ = 0; continue; } \
      for (k_ = s_ > m_ ? s_ : m_; k_ < l_ && n_[k_] == h_[k_]; k_++); if (k_ < l_) { h_ += k_ - s_ + 1; m_ = 0; continue; } \
      for (k_ = s_; k_ > m_ && n_[k_ - 1] == h_[k_ - 1]; k_--); if (k_ <= m_) { r_ = (size_t)h_; break; } h_ += q_; m_ = m0_; } } } r_; })"]
private opaque searchPrim (h n p k : USize) : USize
@[export lp_memmem] private def search (h n p k : USize) : USize := searchPrim h n p k

namespace Cell
variable {α : Type}
instance [Nonempty α] : Nonempty (Cell α) := ⟨⟨Classical.ofNonempty, inferInstance⟩⟩
@[inline] private def getImpl [Nonempty α] (c : @& U) : BaseIO α := fun w => (cellGet c w).1
@[noinline] private def setImpl (c : @& U) (a : α) : BaseIO Unit := fun w => (cellSet c a w).1
@[noinline] private def takeImpl [Nonempty α] (c : @& U) : BaseIO α := fun w => (cellTake c w).1
@[inline] def get (c : Cell α) : BaseIO α := have := c.h; getImpl c.ref
/-- **A read leaves the world as it was**: `cellGet` says it in its type, and what is believed there stands beside its code. -/
theorem get_state (c : Cell α) (w : ST.Internal.Void IO.RealWorld) : (c.get w).state = w := have := c.h; (cellGet c.ref w).2
/-- `get` for the items of a list, which C code may have changed in place. -/
@[inline] def read (c : Cell α) : BaseIO α := have := c.h; fun w => (cellRead c.ref w).1
/-- **After `read`, `get` gives the same.** -/
theorem get_read (c : Cell α) (w : ST.Internal.Void IO.RealWorld) : (c.get (c.read w).state).val = (c.read w).val := by
  have := c.h
  exact (cellRead c.ref w).2.1
/-- A cell on which nothing is owed: a read gives what is there and changes nothing. -/
theorem read_free (c : Cell α) (w : ST.Internal.Void IO.RealWorld) (h : dueC c.ref w = false) : have := c.h; (c.read w).val = content α c.ref w ∧ (c.read w).state = w := by
  have := c.h
  have e := (cellRead (α := α) c.ref w).2
  exact ⟨e.1.symm.trans (congrArg (content α c.ref) (e.2 h)), e.2 h⟩
@[inline] def set (c : Cell α) (a : α) : BaseIO Unit := setImpl c.ref a
/-- The value, out of the cell: another must be put back. -/
@[inline] def take (c : Cell α) : BaseIO α := have := c.h; takeImpl c.ref
/-- And a take gives what is there; the other cells and the debts stay. -/
theorem take_free (c : Cell α) (w : ST.Internal.Void IO.RealWorld) (h : dueC c.ref w = false) : have := c.h; (c.take w).val = content α c.ref w ∧ Rest c.ref w (c.take w).state := have := c.h; (cellTake c.ref w).2 h
/-- The content of the dict of a cell that ends with this. C code that watches the dict (mark 128) is not told: it would keep the content until the write that
follows a `take`, and none does. It hears of the end by the guard. -/
@[inline] def last (c : Cell α) : BaseIO α := do
  unwatchPrim c.ref
  c.take
@[inline] def modify (c : Cell α) (f : α → α) : BaseIO Unit := do
  have := c.h
  set c (f (← takeImpl c.ref))
@[inline] def modifyGet {β : Type} (c : Cell α) (f : α → β × α) : BaseIO β := do
  have := c.h
  let (b, a) := f (← takeImpl c.ref)
  set c a
  return b
end Cell

-- The C of `IO.mkRef`, with a type that says what it leaves alone. Where nothing is owed on the cell that comes out, if there is such a handle at all. What a new list holds: `listNewPrim`.
open Classical in
@[extern "lean_st_mk_ref"] private opaque newPrim {α : Type} (a : α) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld U // (∃ c, dueC c w = false) → dueC o.val o.state = false ∧ Rest o.val w o.state } :=
  if h : ∃ c, dueC c w = false then ⟨⟨h.choose, w⟩, fun _ => ⟨h.choose_spec, .refl _ w⟩⟩ else ⟨⟨Classical.ofNonempty, w⟩, fun e => absurd e h⟩
@[inline] def mkCell {α : Type} (a : α) : BaseIO (Cell α) := do return ⟨← fun w => (newPrim a w).1, ⟨a⟩⟩

/-- **A cell that is written where no statement stands**: by the end of an object (the three functions that `lean_register_external_class` is given), by the allocator when it finds nothing more
(`lp_low_memory`), by the handler of a signal. The compiler lets go of an object between two statements, where the proofs see nothing: two reads of such a cell with nothing between them may give
two values. So it is no `Cell`, whose `get` says that the world is as it was: its read, `lateGet`, says nothing (`LeanPythonTest/Reads.lean` has the case; `tests/cells.py` looks at what those functions write).
Its handle is private: a `Cell` made of it would be read as one (`U.ref`), and the proofs would be wrong again. What is written in C takes the `Late` itself, which is its handle when the program runs. -/
structure Late (α : Type) where
  private mk ::
  private ref : U
  h : Nonempty α
namespace Late
variable {α : Type}
instance [Nonempty α] : Nonempty (Late α) := ⟨⟨Classical.ofNonempty, inferInstance⟩⟩
@[inline] def get (c : Late α) : BaseIO α := have := c.h; lateGet c.ref
@[inline] def set (c : Late α) (a : α) : BaseIO Unit := Cell.setImpl c.ref a
@[inline] def modify (c : Late α) (f : α → α) : BaseIO Unit := do
  have := c.h
  set c (f (← Cell.takeImpl c.ref))
@[inline] def modifyGet {β : Type} (c : Late α) (f : α → β × α) : BaseIO β := do
  have := c.h
  let (b, a) := f (← Cell.takeImpl c.ref)
  set c a
  return b
end Late
@[inline] def mkLate {α : Type} (a : α) : BaseIO (Late α) := do
  let r ← IO.mkRef a
  return ⟨r.ref, ⟨a⟩⟩

/-- View a handle as a typed reference. -/
@[inline] def U.ref (α : Type) [h : Nonempty α] (u : U) : Cell α := ⟨u, h⟩

/-- Address of a handle; stable for the lifetime of the object, so usable as `id()`. -/
unsafe def U.addrImpl (u : U) : USize := ptrAddrUnsafe u
@[implemented_by U.addrImpl] opaque U.addr (u : U) : USize
/-- Address of the value that it holds, for code in C. -/
@[inline] def Late.addr {α : Type} (c : Late α) : BaseIO USize := do return U.addr c.ref + 8

@[inline] def mkU {α : Type} (a : α) : BaseIO U := do return (← mkCell a).ref

/-- What to do with a marked cell, given by its address: before it is read, before it is changed (set by `Capi/Core.lean`). -/
initialize lentIn : Cell (USize → BaseIO Unit) ← mkCell fun _ => pure ()
initialize lentOut : Cell (USize → BaseIO Unit) ← mkCell fun _ => pure ()
@[export lp_lent_in] private def lentInC (r : USize) : BaseIO Unit := do (← lentIn.get) r
@[export lp_lent_out] private def lentOutC (r : USize) : BaseIO Unit := do (← lentOut.get) r
/-- Has C code a block for this cell, given by its address, also one that sleeps? The marks do not say it once the cell was changed (set by `Capi/Core.lean`). -/
initialize hasBlock : Cell (USize → BaseIO Bool) ← mkCell fun _ => pure false
/-- The cell of a dict that C code watches (set by `Capi/Observe.lean`): before its content is taken out, to be changed. -/
initialize watchTake : Cell (USize → BaseIO Unit) ← mkCell fun _ => pure ()
/-- Before another content is written, whose address is given: what is written, that one or another. The word is a reference; who gives back another one has
seen to the first. -/
initialize watchSet : Cell (USize → USize → BaseIO USize) ← mkCell fun _ new => pure new
@[export lp_watch_take] private def watchTakeC (r : USize) : BaseIO Unit := do (← watchTake.get) r
@[export lp_watch_set] private def watchSetC (r new : USize) : BaseIO USize := do (← watchSet.get) r new

-- ============================================================
-- Finalizers: Lean's reference counting tells when an object dies
-- ============================================================

opaque GuardPointed : NonemptyType
/-- An object whose release is reported (see `mkGuard`, `mkOwner`). -/
structure Guard where
  ext : GuardPointed.type
instance : Nonempty Guard := ⟨⟨Classical.choice GuardPointed.property⟩⟩

/-- Keys of released guards, waiting for weak references to be cleared. -/
initialize deadKeys : Late (Array USize) ← mkLate #[]
/-- Contents of released owners, waiting for `__del__` or `close` to run. -/
initialize deadObjs : Late (Array (Cell Unit)) ← mkLate #[]

/-- Something must be looked at before the next statement: released objects, signals, tracing. -/
initialize attention : Late Bool ← mkLate false
/-- Read `attention`, which signal handlers change behind the compiler's back. It is never read in another way: see `refsWait`. -/
@[extern c inline "(uint8_t)lean_unbox(*(lean_object* volatile*)((char*)(#1) + 8))"]
private opaque attnPrimW (r : @& Late Bool) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld UInt8 // Still w o.state } := ⟨⟨0, w⟩, .refl w⟩
@[inline] private def attnPrim (r : @& Late Bool) : BaseIO UInt8 := fun w => (attnPrimW r w).1
@[inline] def attending : BaseIO Bool := do return (← attnPrim attention) != 0
/-- The cell holds 2 when nothing waits but references to objects of C (`deadRefs`): any other cause writes `true` over it, a signal handler too, and so the change
from one value to another is made in one step. -/
@[extern c inline "((uint8_t)({ size_t o_ = (size_t)lean_box(#2); __atomic_compare_exchange_n((size_t*)((char*)(#1) + 8), &o_, (size_t)lean_box(#3), 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST); }))"]
private opaque attnSwap (r : @& Late Bool) (old new : UInt8) : BaseIO Bool
/-- Does something wait that `attendHook` may have to deal with? -/
@[inline] def hailed : BaseIO Bool := do return (← attnPrim attention) == 1
theorem attending_still (w : ST.Internal.Void IO.RealWorld) : Still w (attending w).state := (attnPrimW attention w).2
theorem hailed_still (w : ST.Internal.Void IO.RealWorld) : Still w (hailed w).state := (attnPrimW attention w).2
/-- A reference to an object of C waits. -/
@[inline] def refsWait : BaseIO Unit := do discard <| attnSwap attention 0 2
/-- Does nothing else wait? Then `attention` is false from now on: what comes later sets it again. -/
@[inline] def onlyRefs : BaseIO Bool := attnSwap attention 2 0
/-- Something waits for `attendHook`, which `runPending` alone does not deal with: `attention` stays set until then. -/
initialize owed : Late Bool ← mkLate false
/-- Have the running thread call `attendHook` before its next statement. -/
def alert : BaseIO Unit := do owed.set true; attention.set true

-- Memory that the system refuses (`RLIMIT_AS`, mostly). Lean's runtime stops the program when an allocation fails, so:
-- - what a program asks for at once is tried first (`sizeOk`), and `MemoryError` raised;
-- - for all the rest, once there is a limit, 1/16 of it is kept aside, in 8 parts. When the allocator finds nothing more it calls `lowMemory`, which gives
--   half of them back: what was running succeeds, and `MemoryError` is raised before the next statement. They are kept aside again as soon as the program
--   has freed enough. When the system has no more addresses to give, a part is made of blocks of 8 KB in a heap of its own: the allocator never puts a
--   small object where a large one was the first of its 32 MB, so a part in one piece could be given back for nothing. What such a heap had is not always found by the
--   request that waits (four of them given, and it still failed), so one part of the system's goes with them as long as there is one.
/-- 0: keep memory aside if there is a limit, from the system or, since the allocator never gives addresses back, from what is free there; 1: nothing is
left: give some back, 1 if that was done; 2: 1 once after that; 3: keep aside again what was given back; 4: what this thread does from now on is no sign that
nothing is left; 5: end of 4; 6: 3, then 1 if there is a limit and less than half
of that is kept aside; 7: 3 after a collection: if half is, what was lacking before is forgotten; 8: lend what is more than half, until 3 or 7: 1 if there was some; 9: 3, then 1 if
all of it is kept aside; 10: 1 if 2 would say so, which is not changed. -/
@[extern c inline "({ extern int getrlimit(int, void*); extern void* mmap(void*, size_t, int, int, int, long); extern int munmap(void*, size_t); extern int madvise(void*, size_t, int); extern lean_object* lp_low_memory(uint8_t, uint64_t, size_t); \
  static struct { void* at; int ours; } part_[8]; static size_t size_; static int parts_, given_, busy_, known_, rest_; static __thread int quiet_; uint8_t op_ = #1, r_ = 0; \
  if (op_ == 4 || op_ == 5) quiet_ = op_ == 4; \
  else if (op_ == 2) { if (given_) { given_ = 0; r_ = 1; } } else if (op_ == 10) r_ = given_; \
  else if (op_ == 8 ? parts_ <= 4 : op_ >= 3 ? !size_ || (given_ && op_ != 7) || parts_ == 8 : op_ == 1 && (!parts_ || quiet_)) ; \
  else if (!__atomic_exchange_n(&busy_, 1, __ATOMIC_ACQUIRE)) { int left_ = parts_; \
    if (op_ == 1) { void* p_ = mmap(0, size_ * 4, 3, \n%:ifdef __APPLE__\n0x1002\n%:else\n0x22\n%:endif\n, -1, 0); if (p_ != (void*)-1) munmap(p_, size_ * 4); else { left_ = parts_ / 2; given_ = r_ = 1; } } \
    if (op_ == 0) { left_ = 0; \
      while (parts_ > 0) { parts_--; if (part_[parts_].ours) munmap(part_[parts_].at, size_); else mi_heap_destroy((mi_heap_t*)part_[parts_].at); } \
      size_t a_[2], b_[2]; if (getrlimit(\n%:ifdef __APPLE__\n5\n%:else\n9\n%:endif\n, a_)) a_[0] = -1; size_t room_ = -1; \n%:ifndef __APPLE__\n if (a_[0] < (size_t)-1 >> 1) { extern int open(const char*, int, ...); extern long read(int, void*, size_t); extern int close(int); extern long sysconf(int); char m_[32]; \
        int f_ = open(\"/proc/self/statm\", 02000000); long n_ = f_ < 0 ? 0 : read(f_, m_, 31); if (f_ >= 0) close(f_); size_t k_ = 0; for (long i_ = 0; i_ < n_ && m_[i_] >= '0' && m_[i_] <= '9'; i_++) k_ = 10 * k_ + (m_[i_] - '0'); \
        if (k_) { k_ *= sysconf(30); room_ = a_[0] > k_ ? a_[0] - k_ : 0; } }\n%:endif\n if (getrlimit(2, b_) == 0 && b_[0] < a_[0]) a_[0] = b_[0]; \
      size_ = a_[0] >= (size_t)-1 >> 1 /* no limit on macOS */ ? 0 : a_[0] / 128 & ~(size_t)0xffff; size_ = size_ > 0x2000000 ? 0x2000000 : size_ && size_ < 0x200000 ? 0x200000 : size_; \
      if (room_ / 32 < size_) size_ = room_ / 32 > 0x200000 ? room_ / 32 & ~(size_t)0xffff : 0x200000; \
      if (size_ && !known_) { known_ = 1; mi_register_deferred_free((mi_deferred_free_fun*)lp_low_memory, 0); } } \
    if (op_ == 8) { left_ = 4; r_ = 1; } \
    else if (op_ == 3 && rest_ > 0) rest_--; \
    else if (op_ != 1 && size_) { while (parts_ < 8) { void* p_ = mmap(0, size_, 3, \n%:ifdef __APPLE__\n0x1042\n%:else\n0x4022\n%:endif\n, -1, 0); part_[parts_].ours = p_ != (void*)-1; \
        if (!part_[parts_].ours) { if (!(p_ = mi_malloc(size_))) break; \
          mi_free(p_); mi_heap_theap(mi_heap_main()); if (!(p_ = mi_heap_new())) break; { void** t_ = (void**)mi_heap_theap((mi_heap_t*)p_); if (!t_[0] || t_[1] != p_) { mi_heap_destroy((mi_heap_t*)p_); break; } } \
          char *from_ = 0, *last_ = 0; size_t k_ = size_ / 8192; \
          for (;; k_--) { char* q_ = k_ ? (char*)mi_heap_malloc((mi_heap_t*)p_, 8192) : 0; if (k_ && !q_) break; \
            if (last_ && q_ != last_ + 8192) { uintptr_t a_ = ((uintptr_t)from_ + 0x3FFF) & ~(uintptr_t)0x3FFF, b_ = ((uintptr_t)last_ + 8192) & ~(uintptr_t)0x3FFF; if (a_ < b_) madvise((void*)a_, b_ - a_, 4); from_ = q_; } \
            else if (!last_) from_ = q_; \
            if (!k_) break; last_ = q_; } \
          if (k_) { rest_ = 4; mi_heap_destroy((mi_heap_t*)p_); break; } } \
        part_[parts_++].at = p_; } \
      left_ = parts_ == 8 ? 8 : (left_ + parts_) / 2; } \
    int sys_ = op_ != 1 || !r_ || !part_[0].ours; while (parts_ > left_ || (!sys_ && parts_)) { parts_--; if (part_[parts_].ours) { munmap(part_[parts_].at, size_); sys_ = 1; } else mi_heap_destroy((mi_heap_t*)part_[parts_].at); } \
    __atomic_store_n(&busy_, 0, __ATOMIC_RELEASE); } \
  if (op_ == 6) r_ = size_ && parts_ < 4; else if (op_ == 9) r_ = parts_ == 8; else if (op_ == 7 && parts_ >= 4) given_ = 0; r_; })"]
private opaque keepAsidePrim (op : UInt8) : BaseIO UInt8
@[noinline, export lp_keep_aside] def keepAside (op : UInt8) : BaseIO UInt8 := keepAsidePrim op
/-- Called by the allocator now and then, and when it finds nothing (`force`): nothing is allocated here. -/
@[export lp_low_memory] private def lowMemory (force : Bool) (_ : UInt64) (_ : USize) : BaseIO Unit := do
  if force then
    if (← keepAside 1) != 0 then alert
  else discard <| keepAside 3

-- With several interpreters, an object that ends is dealt with by the one that made it: the number of that one (0 for the main one, never given
-- again) is in the high bits of keys and of what owners have, above any address.
def placeBits : USize := 0xFFFF000000000000
/-- The running interpreter, in the same bits. -/
initialize place : Cell USize ← mkCell 0
/-- What ended while another interpreter ran, until its own runs again (`enterInterp`, `Capi/State.lean`). -/
initialize awayKeys : Late (Array USize) ← mkLate #[]
initialize awayObjs : Late (Array (USize × U)) ← mkLate #[]

/-- Keys whose end was told while the object is still there, whole: by the collector, which tells weak references before it clears, and by what comes before `tp_del`.
A key is here from then on until its guard is released, with the object. Nothing in memory tells the two cases apart: something else may stand at the place of
an object that is gone. -/
initialize intact : Late (Std.HashSet USize) ← mkLate {}
-- The place 6 of the pool, beside what the ends of frames read: does the order in which things end show?
@[extern c inline "({ extern void* lp_pool_[8]; (uint8_t)(lp_pool_[6] != 0); })"] private opaque orderlyPrim (u : Unit) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Bool // o.state = w } := ⟨⟨false, w⟩, rfl⟩
@[extern c inline "({ extern void* lp_pool_[8]; lp_pool_[6] = (void*)(((size_t)lp_pool_[6] & ~(size_t)#1) | #2); lean_box(0); })"] private opaque setOrderlyPrim (clear bits : USize) : BaseIO Unit
/-- Is there an object that a weak reference with a callback looks at, or has there been an instance with `__del__`? -/
@[noinline] def orderly : BaseIO Bool := fun w => (orderlyPrim () w).1
/-- It reads one word of C. Those who write it (`setOrderlyPrim`) are steps, none of them in the end of an object: `LeanPythonTest/Reads.lean` looks. -/
theorem orderly_state (w : ST.Internal.Void IO.RealWorld) : (orderly w).state = w := (orderlyPrim () w).2
/-- There is an instance with `__del__`: from now on. -/
@[noinline] def beOrderly : BaseIO Unit := setOrderlyPrim 0 2
/-- The keys of the objects that a weak reference with a callback looked at, until they end. An import looks so at the lock of the module, which goes at once
(`_get_module_lock`): nothing would be asked for the rest of the program. A reference may go before its object, whose key stays. -/
initialize watched : Cell (Std.HashSet USize) ← mkCell {}
@[noinline] def watch (k : USize) : BaseIO Unit := do
  watched.modify (·.insert k)
  setOrderlyPrim 0 1
/-- The callbacks for the object with this key are taken, to be called. -/
@[noinline] def unwatch (k : USize) : BaseIO Unit := do
  if (← watched.get).contains k then
    watched.modify (·.erase k)
    if (← watched.get).isEmpty then setOrderlyPrim 1 0
/-- The object with this key has ended. -/
@[export lp_guard_dead] def guardDead (k : USize) : BaseIO Unit := do
  if !(← intact.get).isEmpty then intact.modify (·.erase k)
  if k &&& placeBits == (← place.get) then
    deadKeys.modify (·.push k)
    -- its place among those that wait for a finalizer: a cell that holds nothing (`unbound`, for a value)
    if ← orderly then deadObjs.modify (·.push ⟨← mkU (), ⟨()⟩⟩)
    attention.set true
  else awayKeys.modify (·.push k)
@[export lp_guard_scan] private def guardScan (_ : USize) (_ : U) : BaseIO Unit := pure ()
/-- Objects of C code that lost their last reference, and what gives them back: a chain of blocks, `noteDead` in `Capi/Core.lean`; the first one, or 0, and the last one. -/
initialize deadRefs : Late USize ← mkLate 0
initialize lastDead : Late USize ← mkLate 0
initialize releaseRefs : Cell (BaseIO Unit) ← mkCell (pure ())

-- What ended and was not dealt with yet is asked for by these three only (`tests/cells.py`): it may wait for another interpreter than the one that asks,
-- and what is missed here brings a dead object back. A key is in one list only, which its own bits tell: what waits for the others can be long, and is not
-- gone through for an object of the interpreter that runs, whose own list is empty after each statement.
def madeHere (k : USize) : BaseIO Bool := return k &&& placeBits == (← place.get)
/-- Has the object with this key ended? -/
def hasEnded (k : USize) : BaseIO Bool := do
  if ← madeHere k then return (← deadKeys.get).contains k
  return (← awayKeys.get).contains k
/-- The keys of all those objects. -/
def endedKeys : BaseIO (Std.HashSet USize) := return Std.HashSet.insertMany (Std.HashSet.insertMany {} (← deadKeys.get)) (← awayKeys.get)
/-- The objects that wait for their finalizers, among those that the interpreter of this key made. -/
def waitingObjs (k : USize) : BaseIO (Array U) := do
  if ← madeHere k then return (← deadObjs.get).map (·.ref)
  return (← awayObjs.get).map (·.2)

/-- Has something ended here that was not dealt with yet? -/
def anyEnded : BaseIO Bool := do return !(← deadObjs.get).isEmpty || !(← deadKeys.get).isEmpty

/-- Fresh object reporting `k` in `deadKeys` when it is released; the running interpreter is in `k`. -/
@[extern c inline "({ extern lean_object* lp_guard_dead(size_t); extern lean_object* lp_guard_scan(size_t, lean_object*); static lean_external_class* g_ = 0; if (!g_) g_ = lean_register_external_class((void(*)(void*))lp_guard_dead, (void(*)(void*, b_lean_obj_arg))lp_guard_scan); lean_alloc_external(g_, (void*)#1); })"]
private opaque guardPrim (k : USize) : BaseIO Guard
@[noinline] def mkGuard (k : USize) : BaseIO Guard := guardPrim k

@[extern c inline "((lean_object*)#1)"] private opaque fromWord (o : USize) : BaseIO U
/-- The word is a reference owned by the guard, 0 once disarmed, and the interpreter that made it. -/
@[export lp_owner_free] private def ownerFree (o : USize) : BaseIO Unit := do
  let at_ := o &&& ~~~placeBits
  if at_ == 0 then return
  let u ← fromWord at_
  if o &&& placeBits == (← place.get) then deadObjs.modify (·.push ⟨u, ⟨()⟩⟩); attention.set true
  else awayObjs.modify (·.push (o &&& placeBits, u))

/-- Fresh object owning `o`, which goes to `deadObjs` when the object is released. After its two fields, in a word that the allocator would leave empty, stand two numbers
for the order of finalizers (`Order.lean`): in the low half how many owners were made before it, in the high half its place among those that a collection found alive
(`Gc.search`), 0 before. Both begin again after 4294967295: only the order of what was made before and after that is mistaken then. -/
@[extern c inline "({ extern lean_object* lp_owner_free(size_t); extern lean_object* lp_guard_scan(size_t, lean_object*); static lean_external_class* g_ = 0; static uint32_t made_ = 0; \
  if (!g_) g_ = lean_register_external_class((void(*)(void*))lp_owner_free, (void(*)(void*, b_lean_obj_arg))lp_guard_scan); \
  lean_external_object* x_ = (lean_external_object*)lean_alloc_small_object(sizeof(lean_external_object) + 8); lean_set_st_header((lean_object*)x_, LeanExternal, 0); \
  x_->m_class = g_; x_->m_data = (void*)((size_t)#1 | #2); *(size_t*)(x_ + 1) = made_++; (lean_object*)x_; })"]
private opaque ownerPrim (o : U) (place : USize) : BaseIO Guard
/-- How many there were. -/
initialize ownersMade : Cell USize ← mkCell 0
@[noinline] def mkOwner (o : U) : BaseIO Guard := do
  ownersMade.modify (· + 1)
  ownerPrim o (← place.get)
/-- Release the contents of an owner without reporting them. -/
-- writes: no cell is anchored through a guard
@[extern c inline "({ lean_object* d_ = (lean_object*)((size_t)lean_to_external(#1)->m_data & 0xFFFFFFFFFFFF); lean_to_external(#1)->m_data = 0; if (d_) lean_dec(d_); lean_box(0); })"]
private opaque disarmPrim (g : @& Guard) : BaseIO Unit
/-- Give a disarmed owner something to own again: the references to its object that stay carry it. -/
-- writes: no cell is anchored through a guard
@[extern c inline "({ lean_to_external(#1)->m_data = (void*)((size_t)#2 | #3); lean_box(0); })"]
private opaque armPrim (g : @& Guard) (o : U) (place : USize) : BaseIO Unit
@[noinline] def arm (g : @& Guard) (o : U) : BaseIO Unit := do armPrim g o (← place.get)
/-- The guard at an address known to be alive (see `revive`). -/
@[extern c inline "({ lean_object* o_ = (lean_object*)#1; if (__builtin_expect(!lean_is_external(o_), 0)) lean_internal_panic(\"a guard was asked for after its end\"); lean_inc(o_); o_; })"]
private opaque reviveGuardPrim (a : USize) : BaseIO Guard
@[noinline] def reviveGuard (a : USize) : BaseIO Guard := reviveGuardPrim a
@[extern c inline "((size_t)#1)"] private opaque guardAddrPrim (g : @& Guard) : USize
@[noinline] def Guard.addr (g : @& Guard) : USize := guardAddrPrim g
@[noinline] def disarm (g : @& Guard) : BaseIO Unit := disarmPrim g
/-- The other kind of guard is a reference to an object of C (`mkRef`, `Capi/Core.lean`): the address of that object. -/
@[extern c inline "({ extern lean_object* lp_owner_free(size_t); extern lean_object* lp_guard_dead(size_t); lean_external_object* x_ = lean_to_external(#1); void(*f_)(void*) = x_->m_class->m_finalize; \
  f_ == (void(*)(void*))lp_owner_free || f_ == (void(*)(void*))lp_guard_dead || !x_->m_data ? 0 : *(size_t*)x_->m_data; })"]
private opaque blockPrim (g : @& Guard) : BaseIO USize
@[noinline] def Guard.block (g : @& Guard) : BaseIO USize := blockPrim g
/-- Is there one? In `M`, a yes or no is no new object; an address is (`docs/kernel.md`). -/
@[inline] def Guard.hasBlock (g : @& Guard) : BaseIO Bool := return (← g.block) != 0

@[extern c inline "({ extern lean_object* lp_owner_free(size_t); lean_external_object* x_ = lean_to_external(#1); (uint8_t)(x_->m_class->m_finalize == (void(*)(void*))lp_owner_free && x_->m_data != 0); })"]
private opaque ownsPrim (g : @& Guard) : BaseIO Bool
/-- Does this guard still own something (`mkOwner`)? -/
@[noinline] def Guard.owns (g : @& Guard) : BaseIO Bool := ownsPrim g

/-- Address of a cell, without keeping it alive. -/
@[extern c inline "((size_t)#1)"] private opaque addrPrim (u : @& U) : USize
@[noinline] def U.raw (u : @& U) : USize := addrPrim u
/-- Cell (or bound method, for a weak reference to one) at an address known to be alive. A block that was given back has neither a tag nor fields: to count references in it would damage the list of free blocks, which
shows much later and somewhere else, and only for some places of the heap. So that ends the process here. -/
@[extern c inline "({ lean_object* o_ = (lean_object*)#1; if (__builtin_expect(!(*(size_t*)o_ >> 48), 0)) lean_internal_panic(\"a cell was asked for after its end\"); lean_inc(o_); o_; })"]
private opaque revivePrim (a : USize) : BaseIO U
@[noinline] def revive (a : USize) : BaseIO U := revivePrim a
@[extern c inline "((size_t)lean_to_external(#1)->m_data)"] private opaque keyPrim (g : @& Guard) : BaseIO USize
/-- Key given to `mkGuard`. An action: that of an owner is 0 once it is disarmed. -/
@[noinline] def Guard.key (g : @& Guard) : BaseIO USize := keyPrim g

@[extern c inline "((size_t)(lean_array_get_core(#1, #2)->m_rc))"] private opaque elemRefsPrim (a : @& Array U) (i : USize) : BaseIO USize
/-- Reference count of an array element, the array itself included. An action: the same array has another answer later. -/
@[noinline] def elemRefs (a : @& Array U) (i : USize) : BaseIO USize := elemRefsPrim a i

-- Actions, as all that asks where a value stands: equal ones may stand in two places.
@[extern c inline "((size_t)#1)"] opaque strAddr (a : @& String) : BaseIO USize
@[extern c inline "((size_t)#1)"] opaque bytesAddr (a : @& ByteArray) : BaseIO USize
@[extern c inline "((size_t)#2)"] opaque arrAddr {α : Type} (a : @& Array α) : BaseIO USize

/-- No character of the text is the mark of a reserved character (`Points.lean`). -/
def Plain (s : String) : Prop := s.toList.all (· != escC) = true
instance (s : String) : Decidable (Plain s) := inferInstanceAs (Decidable (_ = true))
theorem Plain.append {a b : String} (h : Plain a) (g : Plain b) : Plain (a ++ b) := by unfold Plain at *; rw [String.toList_append, List.all_append, h, g]; rfl
theorem Plain.one {c : Char} (h : c ≠ escC) : Plain (String.singleton c) := by simp [Plain, h]
theorem plain_of {s : String} (h : ¬ hasEsc s = true) : Plain s := by
  rw [hasEsc_eq, any_list, Bool.not_eq_true, List.any_eq_false] at h
  exact List.all_eq_true.mpr fun c m => by simpa using h c m
/-- A text without a mark. The proof takes no place when the program runs: this is the `String`. -/
def Text : Type := { s : String // Plain s }
instance : DecidableEq Text := fun a b => if h : a.1 = b.1 then .isTrue (Subtype.ext h) else .isFalse fun e => h (congrArg _ e)
theorem Plain.part {s : String} (h : Plain s) (i j : Nat) : Plain (Ref.part s i j) := by
  unfold Plain Ref.part; rw [String.toList_ofList]
  exact List.all_eq_true.mpr fun c m => List.all_eq_true.mp h c (List.mem_of_mem_take (List.mem_of_mem_drop m))
instance (s : String) : Decidable (Ref.Fits s) := inferInstanceAs (Decidable (_ < _))
theorem Plain.any {s : String} (h : Plain s) : s.any (· == escC) = false := by
  rw [any_list, List.any_eq_false]; exact fun c m => by simpa using List.all_eq_true.mp h c m
private theorem ordC_lt {c d : Char} (h : c < d) (hc : c ≠ escC) (hd : isReserved d = false) : ordC c < ordC d := by
  have h : c.toNat < d.toNat := h
  have n : c.toNat ≠ escN := fun e => hc (by rw [escC, show (0x10F800 : Nat) = c.toNat from e.symm, Char.ofNat_toNat])
  unfold ordC isReserved surrBase escN at *
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split <;> split <;> omega
private theorem lt_ordC (a b : List Char) (h : a < b) (ha : a.all (· != escC) = true) (hb : b.any isReserved = false) : a.map ordC < b.map ordC := by
  induction a generalizing b with
  | nil => cases b with
    | nil => exact absurd h (List.lt_irrefl _)
    | cons => simp
  | cons c a ih => cases b with
    | nil => exact absurd h (List.not_lt_nil _)
    | cons d b =>
      simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at ha
      simp only [List.any_cons, Bool.or_eq_false_iff] at hb
      rw [List.map_cons, List.map_cons]
      rcases List.cons_lt_cons_iff.mp h with h | ⟨e, h⟩
      · exact List.cons_lt_cons_iff.mpr (.inl (ordC_lt h ha.1 hb.1))
      · exact List.cons_lt_cons_iff.mpr (.inr ⟨congrArg _ e, ih b h ha.2 hb.2⟩)
/-- `ltP` for two texts without a mark. The order of the characters is that of the code points but for a surrogate, which stands higher than it is: if one is where the two
differ, it is in the one that is not below. So only this one is read. -/
@[inline] def Text.lt (a b : Text) : Bool := if a.1 < b.1 then !hasSurr b.1 || ltP a.1 b.1 else hasSurr a.1 && ltP a.1 b.1
theorem Text.lt_eq (a b : Text) : a.lt b = ltP a.1 b.1 := by
  have low {a b : Text} (h : a.1 < b.1) (g : b.1.any isReserved = false) : ltP a.1 b.1 = true := by
    rw [ltP_eq, points_plain _ a.2.any, points_plain _ b.2.any, decide_eq_true_iff]
    exact lt_ordC _ _ (String.toList_lt_toList_iff.mpr h) a.2 (by rwa [← any_list])
  unfold Text.lt
  split
  · rename_i h
    cases g : hasSurr b.1 with
    | true => rfl
    | false => rw [hasSurr_eq] at g; rw [low h g]; rfl
  · rename_i h
    cases g : hasSurr a.1 with
    | true => rfl
    | false =>
      rw [hasSurr_eq] at g
      symm; rw [Bool.false_and, ← Bool.not_eq_true]; intro l
      by_cases e : a = b
      · subst e; rw [ltP_eq, decide_eq_true_iff] at l; exact List.lt_irrefl _ l
      · have k : b.1 < a.1 := Classical.byContradiction fun x => e (Subtype.ext (String.le_antisymm (String.not_lt.mp x) (String.not_lt.mp h)))
        have k := low k g
        rw [ltP_eq, decide_eq_true_iff] at l k
        exact List.lt_irrefl _ (List.lt_trans l k)
inductive Value where
  /-- Unassigned local slot / deleted dict entry. Never visible to Python code. -/
  | unbound
  /-- Deleted marker in set tables. Never visible to Python code. -/
  | dummy
  | none
  | bool (b : Bool)
  | int (n : Int)
  | float (f : Float)
  | complex (re im : Float)
  | text (t : Text)
  | bytes (b : ByteArray)
  | ellipsis
  | notImpl
  | tuple (a : Array Value)
  /-- `Array Value` -/
  | list (r : U)
  /-- `Dict` -/
  | dict (r : U)
  /-- `PSet` -/
  | set (r : U)
  /-- `PSet` -/
  | fset (r : U)
  /-- `ByteArray` -/
  | bytearray (r : U)
  /-- `MView` -/
  | mview (r : U)
  | slice (a b c : Value)
  | range (start stop step : Int)
  /-- `ClassData` -/
  | cls (r : U)
  /-- Instance: class, `Dict` of attributes, underlying builtin value or `unbound`. -/
  | obj (c : Value) (attrs : U) (prim : Value)
  /-- `FuncData` -/
  | func (r : U)
  /-- Native function (`NFn`); kind 0 function, 1 method, 2 slot wrapper such as `__add__`, 3 class method. -/
  | bi (name : String) (kind : Nat) (f : U)
  /-- Bound method. The guard comes with the first weak reference (`weakOf`), and is looked at by nothing else. -/
  | meth (self f : Value) (guard : Option Guard := Option.none)
  /-- Closure cell (`Value`). Only found in frame slots. -/
  | cell (r : U)
  /-- Native iterator (`Iter`), with its Python type name. -/
  | iter (kind : String) (r : U)
  /-- Generator or coroutine (`GenState`); kind 0 generator, 1 coroutine, 2 async generator. -/
  | gen (kind : Nat) (r : U)
  /-- Module, as its namespace `Dict`. -/
  | module (r : U)
  /-- Below: payloads of `obj`. `property` (`PropData`), `staticmethod` and `classmethod` (`Value`). -/
  | prop (r : U)
  | staticm (r : U)
  | classm (r : U)
  /-- State of an exception (`ExcData`). -/
  | exc (r : U)
  /-- State of a weak reference (`WeakData`). -/
  | weak (r : U)
  /-- Descriptor of a native attribute or slot (`DescData`). -/
  | desc (member : Bool) (r : U)
  /-- Payload whose type depends on the class (`Frame`, `Code`, …). -/
  | opq (r : U)
  /-- Payload of an instance whose class defines `__del__`. -/
  | owned (g : Guard) (p : Value)
  /-- Read-only view of a mapping. -/
  | mproxy (v : Value)
  /-- Dict view: 0 keys, 1 values, 2 items; 4 more if the dict is an instance of a subclass (its sets are not made in the same way). -/
  | dview (kind : Nat) (r : U)
  /-- `super(cls, self)`; `type`: the class by which it looks, found when it is made (`supercheck`), `None` without `self`. -/
  | super (cls self type : Value)
  /-- A text with a character that is written as two (`Points.lean`), and only such a text: `mkText` makes it. A `.str` has as many characters as code points. -/
  | wide (s : String)
  deriving Nonempty

instance : Inhabited Value := ⟨.none⟩

/-- `w'` is `w` with these items in the cell `c`, and nothing else changed. -/
def Wrote (c : U) (a : Array Value) (w w' : ST.Internal.Void IO.RealWorld) : Prop := content (Array Value) c w' = a ∧ Rest c w w'
/-- **The lists stay**, but for those of `P`: on no cell is anything owed after on which nothing was, and every other list on which nothing is owed holds what it held. This is all that the types of the primitives below say of the world after them, and what
is believed of their C. Less than `Rest`, on purpose: where the end of a value is put in the order of CPython (`endOf`), it writes in cells that are no lists (a weak reference, the dict of a frame object), and C may be told of these. -/
def Lists (P : U → Prop) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∀ d, dueC d w = false → dueC d w' = false ∧ (¬ P d → content (Array Value) d w' = content (Array Value) d w)
theorem Lists.refl (P : U → Prop) (w : ST.Internal.Void IO.RealWorld) : Lists P w w := fun _ h => ⟨h, fun _ => rfl⟩
theorem Lists.trans {P : U → Prop} {u v w : ST.Internal.Void IO.RealWorld} (a : Lists P u v) (b : Lists P v w) : Lists P u w :=
  fun d h => let ⟨h1, e1⟩ := a d h; let ⟨h2, e2⟩ := b d h1; ⟨h2, fun no => (e2 no).trans (e1 no)⟩
theorem Rest.lists {c : U} {w w' : ST.Internal.Void IO.RealWorld} (h : Rest c w w') : Lists (· = c) w w' := fun d e => ⟨(h.1 d).trans e, fun no => h.2 _ d no⟩
theorem Still.lists {P : U → Prop} {w w' : ST.Internal.Void IO.RealWorld} (h : Still w w') : Lists P w w' := fun d e => ⟨(h.1 d).trans e, fun _ => h.2 _ d⟩
-- The write of a list. **The C of `cellSet`, letter for letter but for the numbers of the arguments** (`LeanPythonTest/Owed.lean` compares), with a type of its own: of a cell on which nothing is owed, that the world after is the one where these items stand there, *if there is such a world*.
-- That there is one, no type says: it is the hypothesis `WorldMemory` of the theorems (`KernelMemory.lean`). For lists only: of a content of any type, there cannot always be one.
open Classical in
@[extern c inline "({ extern lean_object* lp_lent_out(size_t); extern size_t lp_watch_set(size_t, size_t); lean_object* a_ = #2; if (__builtin_expect(((lean_object*)#1)->m_other & 138, 0)) { lean_object* m_ = (lean_object*)#1; \
  if (m_->m_other & 128) a_ = (lean_object*)lp_watch_set((size_t)m_, (size_t)a_); if (m_->m_other & 2) lp_lent_out((size_t)m_); if (m_->m_other & 8) m_->m_other ^= 24; } \
  lean_object* o_ = ((lean_ref_object*)#1)->m_value; ((lean_ref_object*)#1)->m_value = a_; lean_dec(o_); lean_box(0); })"]
private opaque listSetPrim (c : @& U) (a : Array Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Unit // dueC c w = false → (∃ v, Wrote c a w v) → Wrote c a w o.state } :=
  if h : ∃ v, Wrote c a w v then ⟨⟨(), h.choose⟩, fun _ _ => h.choose_spec⟩ else ⟨⟨(), w⟩, fun _ e => absurd e h⟩
@[noinline] def listSet (c : @& U) (a : Array Value) : BaseIO Unit := fun w => (listSetPrim c a w).1
-- The cell of a new list, by the C of `IO.mkRef`: *if* there is a world where these items stand in some cell on which nothing is owed, and nothing else changed, it gives such a cell and such a world.
open Classical in
@[extern "lean_st_mk_ref"] private opaque listNewPrim (a : Array Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld U // (∃ c v, dueC c w = false ∧ Wrote c a w v) → dueC o.val w = false ∧ Wrote o.val a w o.state } :=
  if h : ∃ c v, dueC c w = false ∧ Wrote c a w v then ⟨⟨h.choose, h.choose_spec.choose⟩, fun _ => h.choose_spec.choose_spec⟩ else ⟨⟨Classical.ofNonempty, w⟩, fun e => absurd e h⟩
@[inline] def listNew (a : Array Value) : BaseIO U := fun w => (listNewPrim a w).1
theorem listNew_wrote {a : Array Value} {c : U} {w v : ST.Internal.Void IO.RealWorld} (free : dueC c w = false) (e : Wrote c a w v) :
    dueC (listNew a w).val w = false ∧ Wrote (listNew a w).val a w (listNew a w).state := (listNewPrim a w).2 ⟨c, v, free, e⟩
theorem listSet_wrote {c : U} {a : Array Value} {w v : ST.Internal.Void IO.RealWorld} (h : dueC c w = false) (e : Wrote c a w v) : Wrote c a w (listSet c a w).state := (listSetPrim c a w).2 h ⟨v, e⟩
/-- A text without a mark, with the proof; as a pattern, `.str s`. The proof is no field of `Value` itself: `v@(.str _) => v` would make the value again, another object. -/
@[match_pattern, inline] def Value.str (s : String) {h : Plain s} : Value := .text ⟨s, h⟩  -- one form: the definition
/-- A literal: the kernel reads its characters. -/
@[inline] def Value.lit (s : String) (h : Plain s := by decide +kernel) : Value := .text ⟨s, h⟩  -- one form: the definition

/-- The value of a text. -/
@[inline] def mkText (s : String) : Value := if h : hasEsc s then .wide s else .str s (h := plain_of h)
/-- The text of a value that is one. -/
@[inline] def Value.text? : Value → Option String | .str s | .wide s => some s | _ => Option.none
@[inline] def Value.isWide : Value → Bool | .wide _ => true | _ => false
@[inline] def Value.isText : Value → Bool | .str _ | .wide _ => true | _ => false
/-- One value for each text: two values of texts are equal when the texts are. -/
theorem mkText_inj (a b : String) : mkText a = mkText b ↔ a = b := by
  constructor
  · intro h; unfold mkText at h; split at h <;> split at h <;> cases h <;> rfl
  · rintro rfl; rfl
/-- Where a text is known to have no mark, there is nothing to look for. -/
theorem mkText_plain {s : String} (h : Plain s) : mkText s = .str s (h := h) := by
  have : ¬ hasEsc s = true := by
    rw [hasEsc_eq, any_list, Bool.not_eq_true, List.any_eq_false]
    exact fun c m => by simpa using List.all_eq_true.mp h c m
  unfold mkText; rw [dite_eq_right this]
theorem text_mkText (s : String) : (mkText s).text? = some s := by unfold mkText; split <;> rfl

@[extern c inline "((size_t)(lean_is_scalar(lean_array_get_core(#1, #2)) ? 1 : lean_array_get_core(#1, #2)->m_rc))"] private opaque valueRefsPrim (a : @& Array Value) (i : USize) : BaseIO USize
/-- `elemRefs` for a value, whose cell other values may share. -/
@[noinline] def valueRefs (a : @& Array Value) (i : USize) : BaseIO USize := valueRefsPrim a i

/-- Outcome of an `M`, without allocation. Seen from Lean: `some (some a)` is a value; `some none` an exception, which is then in `pendErr`; `none` says that the
computation never ends. This last one is for the logic alone (`VM/Recur.lean`): what never ends gives nothing back, so no program ever holds it.
At run time an outcome is the value itself, or else the address of an object that is never freed (its reference count is 0). -/
def Res (α : Type) : Type := Option (Option α)
namespace Res
@[extern c inline "({ extern lean_object leanpy_err_; lean_object* o_ = #2; if (o_ == &leanpy_err_) __builtin_unreachable(); o_; })"]
def ok {α : Type} (a : α) : Res α := some (some a)
@[extern c inline "({ extern lean_object leanpy_err_; #2 == &leanpy_err_; })"]
def isErr {α : Type} (r : @& Res α) : Bool := match r with | some (some _) => false | _ => true
/-- There is no value because the computation never ends. The answer is no whenever there is an outcome to ask about, so the program does not ask. -/
@[extern c inline "((uint8_t)0)"] def never {α : Type} (r : @& Res α) : Bool := Option.isNone r
@[extern c inline "#2"] def get {α : Type} (r : Res α) (h : ¬r.isErr) : α :=
  match r, h with | some (some a), _ => a | some none, h => absurd rfl h | none, h => absurd rfl h
/-- The exception of one computation as the outcome of another. -/
@[extern c inline "#3"] def fail {α β : Type} (r : Res α) (_ : r.isErr) : Res β := match r with | none => none | some _ => some none
@[extern c inline "({ extern lean_object leanpy_err_; &leanpy_err_; })"]
private def err {α : Type} (_ : Unit) : Res α := some none
end Res
attribute [irreducible] Res
@[extern c inline "({\n%:ifdef __APPLE__\n__asm__(\".comm _leanpy_err_,64,4\");\n%:else\n__asm__(\".comm leanpy_err_,64,16\");\n%:endif\n lean_box(0); })"]
private opaque defineErr (u : Unit) : BaseIO Unit
@[noinline] private def initErr : BaseIO Unit := defineErr ()
initialize initErr

/-- Exception on its way out. -/
initialize pendErr : Cell Value ← mkCell .none
@[noinline] def takeErr : BaseIO Value := pendErr.modifyGet fun v => (v, .none)
/-- The outcome for the exception in `pendErr`. -/
@[noinline] def failed {α : Type} : BaseIO (Res α) := return .err ()
@[noinline] def fail {α : Type} (e : Value) : BaseIO (Res α) := do pendErr.set e; return .err ()

/-- Interpreter monad: errors are Python exception instances. -/
def M (α : Type) : Type := BaseIO (Res α)
namespace M
variable {α β : Type}
@[inline] def run (x : M α) : BaseIO (Res α) := x
@[inline] def of (x : BaseIO (Res α)) : M α := x
attribute [irreducible] M
@[always_inline, inline] protected def bind (x : M α) (f : α → M β) : M β := of do
  let r ← x.run
  if h : r.isErr then return r.fail h else (f (r.get h)).run
@[always_inline, inline] protected def pure (a : α) : M α := of (return .ok a)
@[always_inline, inline] protected def tryCatch (x : M α) (h : Value → M α) : M α := of do
  let r ← x.run
  if r.isErr then
    if r.never then return r else (h (← takeErr)).run
  else return r
/-- What never ends counts as an exception here, for want of another word in `Except`: a function that asks this of a call of itself has no equation. -/
@[always_inline, inline] def toBaseIO (x : M α) : BaseIO (Except Value α) := do
  let r ← x.run
  if h : r.isErr then return .error (← takeErr) else return .ok (r.get h)
/-- Go on with the value or with the exception, without wrapping either. -/
@[always_inline, inline] def cases (x : M α) (ok : α → M β) (err : Value → M β) : M β := of do
  let r ← x.run
  if h : r.isErr then
    if r.never then return r.fail h else (err (← takeErr)).run
  else (ok (r.get h)).run
/-- The outcome as a value. Unlike `toBaseIO`, it does not end if `x` does not: a function may ask this of a call of itself and have an equation. -/
@[always_inline, inline] def result (x : M α) : M (Except Value α) := x.cases (fun a => .of (return .ok (.ok a))) fun e => .of (return .ok (.error e))
/-- The same where no exception can go on. -/
@[always_inline, inline] def casesIO (x : M α) (ok : α → BaseIO β) (err : Value → BaseIO β) : BaseIO β := do
  let r ← x.run
  if h : r.isErr then err (← takeErr) else ok (r.get h)
@[always_inline, inline] protected def lift (x : BaseIO α) : M α := of do return .ok (← x)
/-- Go on with a machine number: `let i ← x` would make an object of it, as of all results of `M`. -/
@[always_inline, inline] def withNum (x : BaseIO USize) (f : USize → M β) : M β := of do (f (← x)).run
end M
@[always_inline] instance : Monad M where
  pure := M.pure
  bind := M.bind
@[always_inline] instance : MonadExceptOf Value M := ⟨fun e => .of (fail e), M.tryCatch⟩
@[always_inline] instance : MonadLift BaseIO M := ⟨M.lift⟩
@[always_inline] instance : MonadFinally M where
  tryFinally' x f := x.cases (fun a => do return (a, ← f (some a))) fun e => do discard <| f none; throw e
abbrev Kw := Array (String × Value)
abbrev Fn := Array Value → Kw → M Value

instance {α : Type} : Inhabited (M α) := ⟨throw .none⟩

-- ============================================================
-- Hashing (CPython-compatible for numbers and tuples)
-- ============================================================

/-- CPython reduces numeric hashes modulo the Mersenne prime 2^61 - 1. -/
def hashModulus : Nat := 2305843009213693951

/-- Bits of a float, those of a NaN included (`Float.toBits` gives the same ones for all NaNs). -/
@[extern c inline "({ union { double d; uint64_t u; } x_; x_.d = #1; x_.u; })"] opaque rawBits (f : Float) : UInt64
@[extern c inline "({ union { float d; uint32_t u; } x_; x_.d = #1; x_.u; })"] opaque rawBits32 (f : Float32) : UInt32

/-- The float with these bits, those of a NaN included (`Float.ofBits` makes all NaNs the same). -/
@[extern c inline "({ union { double d; uint64_t u; } x_; x_.u = #1; x_.d; })"] opaque ofRawBits (b : UInt64) : Float
@[extern c inline "({ union { float d; uint32_t u; } x_; x_.u = #1; x_.d; })"] opaque ofRawBits32 (b : UInt32) : Float32

def intToU64 (n : Int) : UInt64 := n.toInt64.toUInt64

-- size of an `mpz_t`: after the 8 bytes of the header and its `int` of allocation
@[extern c inline "(lean_is_scalar(#1) || (((int*)((char*)#1 + 8))[1] != 1 && ((int*)((char*)#1 + 8))[1] != -1) ? (uint64_t)0 : **(uint64_t**)((char*)#1 + 16))"]
private opaque oneLimbPrim (n : @& Int) : UInt64
/-- Absolute value of an integer that is not a small object of Lean and fits in 64 bits, else 0. -/
@[noinline] def oneLimb (n : @& Int) : UInt64 := oneLimbPrim n

def hashInt (n : Int) : UInt64 :=
  let l := oneLimb n
  if l != 0 && l < 0x1FFFFFFFFFFFFFFF then (if n < 0 then 0 - l else l) else
  if n.natAbs < 0x7fffffff then (if n == -1 then intToU64 (-2) else intToU64 n) else
  let a := n.natAbs
  let m := (if a < hashModulus then a else a % hashModulus).toUInt64
  if n < 0 then (if m == 1 then 0 - 2 else 0 - m) else m

/-- Exact rational value `m * 2^e` of a finite float. -/
def floatParts (f : Float) : Bool × Nat × Int :=
  let b := f.toBits.toNat
  let neg := b >>> 63 == 1
  let ex := (b >>> 52) &&& 0x7FF
  let man := b &&& 0xFFFFFFFFFFFFF
  if ex == 0 then (neg, man, -1074) else (neg, man ||| 0x10000000000000, (ex : Int) - 1075)

def powMod (b e m : Nat) : Nat := Id.run do
  let mut r := 1 % m
  let mut b := b % m
  let mut e := e
  while e > 0 do
    if e % 2 == 1 then r := r * b % m
    b := b * b % m
    e := e / 2
  return r

def hashFloat (f : Float) : UInt64 :=
  if f.isNaN then 0
  else if f.isInf then (if f > 0 then 314159 else intToU64 (-314159))
  else
    let (neg, m, e) := floatParts f
    let p := hashModulus
    -- 2 has order 61 modulo 2^61 - 1
    let r := m % p * powMod 2 (e % 61).toNat p % p
    let r : Int := if neg then -(r : Int) else r
    intToU64 (if r == -1 then -2 else r)

/-- Key of the hashes of strings and bytes, as in CPython: from `PYTHONHASHSEED`, or random. -/
def hashSeedOf (args : List String) (env : Option String) (random : UInt64 × UInt64) : UInt64 × UInt64 :=
  -- `-E` and `-I` ignore the environment
  let rec ignored (fuel : Nat) (l : List String) : Bool := match fuel, l with
    | 0, _ => false
    | fuel + 1, a :: rest => if a.startsWith "-" && !a.startsWith "--" && a != "-" then
        let opts := a.toList.drop 1
        let own := opts.takeWhile fun c => !['c', 'm', 'W', 'X'].contains c
        if own.contains 'E' || own.contains 'I' then true
        else if own.length < opts.length then
          if opts.contains 'c' || opts.contains 'm' then false else if own.length + 1 == opts.length then ignored fuel (rest.drop 1) else ignored fuel rest
        else ignored fuel rest
      else false
    | _, [] => false
  match (if ignored args.length (args.drop 1) then none else env) with
  | none | some "" | some "random" => random
  | some s => match s.toNat? with
    | some 0 => (0, 0)
    | some n => Id.run do
      let mut x := n.toUInt32
      let mut ks := #[]
      for _ in [0:16] do
        x := x * 214013 + 2531011
        ks := ks.push ((x >>> 16) &&& 0xFF).toUInt64
      let word (o : Nat) : UInt64 := (List.range 8).foldl (fun w i => w ||| (ks[o + i]! <<< (8 * i).toUInt64)) 0
      return (word 0, word 8)
    | none => random
/-- The arguments of the program, each followed by a zero: `/proc/self/cmdline`, or what macOS keeps. Empty if the system does not tell. -/
@[extern c inline "({ lean_object* s_ = 0; (void)#1;\n%:ifdef __APPLE__\nextern int* _NSGetArgc(void); extern char*** _NSGetArgv(void); size_t n_ = 0; int k_ = *_NSGetArgc(); char** v_ = *_NSGetArgv(); \
  for (int i_ = 0; i_ < k_; i_++) n_ += __builtin_strlen(v_[i_]) + 1; s_ = lean_alloc_sarray(1, n_, n_); uint8_t* p_ = lean_sarray_cptr(s_); \
  for (int i_ = 0; i_ < k_; i_++) { size_t l_ = __builtin_strlen(v_[i_]) + 1; __builtin_memcpy(p_, v_[i_], l_); p_ += l_; }\n%:else\ns_ = lean_alloc_sarray(1, 0, 0);\n%:endif\ns_; })"]
private opaque cmdlinePrim (u : Unit) : BaseIO ByteArray
def cmdline : BaseIO ByteArray := do
  if System.Platform.isOSX then cmdlinePrim () else
    match ← (IO.FS.readBinFile "/proc/self/cmdline").toBaseIO with | .ok b => return b | .error _ => return .empty

/-- What a program that embeds the interpreter wants before the modules are initialized: 1 a random seed, 2 the seed `n`; 0 nothing. `op` 0 reads it, 3 reads `n`. -/
@[extern c inline "({ static size_t want_, n_; size_t op_ = #1; if (op_ == 1 || op_ == 2) { want_ = op_; n_ = #2; } op_ == 3 ? n_ : want_; })"] private opaque seedPrim (op n : USize) : BaseIO USize
@[noinline] def wantSeed (op n : USize) : BaseIO USize := seedPrim op n

initialize hashKeys : UInt64 × UInt64 ← do
  let want ← wantSeed 0 0
  let args ← cmdline
  let args := (String.fromUTF8? args).getD ""
  let rnd ← try IO.getRandomBytes 16 catch _ => pure .empty
  let word (b : ByteArray) := b.foldl (fun n b => n * 256 + b.toUInt64) 0
  let random := (word (rnd.extract 0 8), word (rnd.extract 8 16))
  if want == 1 then return random
  if want == 2 then return hashSeedOf [] (some (toString (← wantSeed 3 0).toNat)) random
  return hashSeedOf (args.splitOn "\x00") (← IO.getEnv "PYTHONHASHSEED") random
/-- Are the hashes those of `PYTHONHASHSEED=n`? -/
def sameSeed (n : Nat) : Bool := hashSeedOf [] (some (toString n)) (0, 0) == hashKeys
initialize hashKey0 : UInt64 ← pure hashKeys.1
initialize hashKey1 : UInt64 ← pure hashKeys.2

/-- SipHash-1-3 of the `n` bytes at `p`, never -1. -/
@[extern c inline "({ const uint8_t* p_ = (const uint8_t*)#1; size_t n_ = #2; uint64_t k0_ = #3, k1_ = #4, m_, b_ = (uint64_t)n_ << 56; \
  uint64_t a_ = k0_ ^ 0x736f6d6570736575ULL, c_ = k1_ ^ 0x646f72616e646f6dULL, d_ = k0_ ^ 0x6c7967656e657261ULL, e_ = k1_ ^ 0x7465646279746573ULL; \
  int f_ = 3; \
  for (;;) { \
    if (n_ >= 8) { __builtin_memcpy(&m_, p_, 8); p_ += 8; n_ -= 8; } \
    else if (f_ == 3) { m_ = b_; \
      switch (n_) { case 7: m_ |= (uint64_t)p_[6] << 48; /* fall through */ case 6: m_ |= (uint64_t)p_[5] << 40; /* fall through */ case 5: m_ |= (uint64_t)p_[4] << 32; /* fall through */ \
        case 4: m_ |= (uint64_t)p_[3] << 24; /* fall through */ case 3: m_ |= (uint64_t)p_[2] << 16; /* fall through */ case 2: m_ |= (uint64_t)p_[1] << 8; /* fall through */ case 1: m_ |= (uint64_t)p_[0]; } \
      n_ = 0; f_ = 4; } \
    else { if (f_ == 4) d_ ^= 0xff; m_ = 0; if (f_++ == 7) break; } \
    e_ ^= m_; \
    a_ += c_; d_ += e_; c_ = (c_ << 13 | c_ >> 51) ^ a_; e_ = (e_ << 16 | e_ >> 48) ^ d_; a_ = a_ << 32 | a_ >> 32; \
    d_ += c_; a_ += e_; c_ = (c_ << 17 | c_ >> 47) ^ d_; e_ = (e_ << 21 | e_ >> 43) ^ a_; d_ = d_ << 32 | d_ >> 32; \
    a_ ^= m_; } \
  a_ ^= c_ ^ d_ ^ e_; a_ == ~(uint64_t)0 ? ~(uint64_t)1 : a_; })"]
opaque sip (p n : USize) (k0 k1 : UInt64) : UInt64
@[extern c inline "((size_t)lean_string_cstr(#1))"] private opaque strData (s : @& String) : USize
@[extern c inline "(lean_string_size(#1) - 1)"] private opaque strBytes (s : @& String) : USize
@[extern c inline "((uint8_t)(lean_string_size(#1) - 1 == lean_string_len(#1)))"] private opaque strAscii (s : @& String) : Bool
@[extern c inline "((size_t)lean_sarray_cptr(#1))"] private opaque bytesData (b : @& ByteArray) : USize
@[extern c inline "#2"] private opaque after (b : @& ByteArray) (h : UInt64) : UInt64
@[extern c inline "#2"] private opaque afterS (s : @& String) (h : UInt64) : UInt64
@[noinline] def hashBytes (b : ByteArray) : UInt64 := if b.isEmpty then 0 else after b (sip (bytesData b) b.usize hashKey0 hashKey1)
/-- CPython hashes the units a string is made of, all as wide as the widest character requires. -/
@[noinline] def hashWide (s : String) : UInt64 := Id.run do
  let l := points s
  let most := l.foldl max 0
  let mut b := ByteArray.emptyWithCapacity (s.length * 2)
  for n in l do
    b := b.push n.toUInt8
    if most ≥ 0x100 then b := b.push (n >>> 8).toUInt8
    if most ≥ 0x10000 then b := (b.push (n >>> 16).toUInt8).push 0
  return hashBytes b
-- table of the hashes of short texts, by their contents; `h` = 0 looks one up (0: not there), else it is kept
@[extern c inline "({ static __thread struct { uint64_t a, b, n, h; } t_[1024]; const char* p_ = lean_string_cstr(#1); size_t n_ = lean_string_size(#1) - 1; uint64_t a_ = 0, b_ = 0, h_ = #2; \
  if (n_ >= 8) { __builtin_memcpy(&a_, p_, 8); __builtin_memcpy(&b_, p_ + n_ - 8, 8); } else if (n_ >= 4) { __builtin_memcpy(&a_, p_, 4); __builtin_memcpy(&b_, p_ + n_ - 4, 4); } \
  else a_ = (uint64_t)(uint8_t)p_[0] | (uint64_t)(uint8_t)p_[n_ >> 1] << 8 | (uint64_t)(uint8_t)p_[n_ - 1] << 16; \
  size_t i_ = ((a_ ^ (b_ << 7 | b_ >> 57) ^ n_) * 0x9E3779B97F4A7C15ULL) >> 54; \
  if (h_) { t_[i_].a = a_; t_[i_].b = b_; t_[i_].n = n_; t_[i_].h = h_; } else if (t_[i_].a == a_ && t_[i_].b == b_ && t_[i_].n == n_) h_ = t_[i_].h; h_; })"]
private opaque hashMemoPrim (s : @& String) (h : UInt64) : UInt64
/-- For texts of 1 to 16 bytes. -/
@[noinline] private def hashMemo (s : @& String) (h : UInt64) : UInt64 := hashMemoPrim s h
@[noinline] def hashStr (s : @& String) : UInt64 :=
  if strAscii s then
    let n := strBytes s
    if n == 0 then 0 else if n > 16 then afterS s (sip (strData s) n hashKey0 hashKey1) else
    let h := hashMemo s 0
    if h != 0 then h else hashMemo s (afterS s (sip (strData s) n hashKey0 hashKey1))
  else hashWide s

/-- A name with its hash, which is computed once for a literal. -/
structure Nm where
  s : String
  h : UInt64
  deriving Inhabited
-- The interned texts, as in CPython: all names of programs, the constants made of the characters of names, and what `sys.intern` is given. Whoever asks for a
-- text has the one object that stands for it, a `Nm`, whose text is one block. The code of a large program names 130,000 things in 560,000 places of its modules.
-- A table of hashes and objects, half full at most. When it is, or when long texts came for 4 MB, those that nothing else refers to are let go, which no
-- program can see, and it gets the room that the others need. Reference counts tell: 0 is an object that never ends, below 0 one that threads share.
@[extern c inline "({ static uint64_t* tab_; static size_t cap_, num_, big_; extern void *calloc(size_t, size_t), free(void*); \
  lean_object* s_ = #1; uint64_t h_ = #2; lean_object* r_ = 0; size_t i_ = 0; \
  if (cap_) { i_ = (h_ ^ (h_ >> 16) ^ (h_ >> 32)) & (cap_ - 1); \
    for (; tab_[2 * i_ + 1]; i_ = (i_ + 1) & (cap_ - 1)) if (tab_[2 * i_] == h_) { lean_object* o_ = (lean_object*)tab_[2 * i_ + 1]; if (lean_string_eq(lean_ctor_get(o_, 0), s_)) { r_ = o_; break; } } } \
  if (r_) { lean_inc(r_); lean_dec(s_); } \
  else if (#3) { r_ = lean_alloc_ctor(0, 1, 8); lean_ctor_set(r_, 0, lean_mk_string_unchecked(lean_string_cstr(s_), lean_string_size(s_) - 1, lean_string_len(s_))); lean_ctor_set_uint64(r_, sizeof(void*), h_); lean_dec(s_); } \
  else { \
    if (num_ * 2 >= cap_ || big_ > 4194304) { \
      size_t n_ = 0; for (size_t j_ = 0; j_ < cap_; j_++) { lean_object* o_ = (lean_object*)tab_[2 * j_ + 1]; if (o_ && !(o_->m_rc == 1 && lean_ctor_get(o_, 0)->m_rc == 1)) n_++; } \
      size_t c_ = 32768; while (c_ < 4 * n_) c_ *= 2; \
      uint64_t* t_ = (uint64_t*)calloc(c_, 16); \
      if (t_) { \
        for (size_t j_ = 0; j_ < cap_; j_++) { lean_object* o_ = (lean_object*)tab_[2 * j_ + 1]; if (!o_) continue; \
          if (o_->m_rc == 1 && lean_ctor_get(o_, 0)->m_rc == 1) { lean_dec(o_); continue; } \
          uint64_t g_ = tab_[2 * j_]; size_t k_ = (g_ ^ (g_ >> 16) ^ (g_ >> 32)) & (c_ - 1); while (t_[2 * k_ + 1]) k_ = (k_ + 1) & (c_ - 1); \
          t_[2 * k_] = g_; t_[2 * k_ + 1] = (uint64_t)o_; } \
        free(tab_); tab_ = t_; cap_ = c_; num_ = n_; big_ = 0; } \
      else if (num_ + 1 >= cap_) lean_internal_panic_out_of_memory(); \
      i_ = (h_ ^ (h_ >> 16) ^ (h_ >> 32)) & (cap_ - 1); while (tab_[2 * i_ + 1]) i_ = (i_ + 1) & (cap_ - 1); } \
    r_ = lean_alloc_ctor(0, 1, 8); lean_ctor_set(r_, 0, s_); lean_ctor_set_uint64(r_, sizeof(void*), h_); lean_inc(r_); \
    tab_[2 * i_] = h_; tab_[2 * i_ + 1] = (uint64_t)r_; num_++; if (lean_string_size(s_) > 256) big_ += lean_string_size(s_); } r_; })"]
private opaque shareNmPrim (s : String) (h : UInt64) (look : Bool) : { n : Nm // n = ⟨s, h⟩ } := ⟨⟨s, h⟩, rfl⟩
/-- The one object that stands for this name; if `look` and there is none, a copy that the table does not have. In one place only: the table is a static
variable of this expression. -/
@[noinline] private def shareNm' (s : String) (h : UInt64) (look : Bool) : Nm := (shareNmPrim s h look).1
@[inline] def shareNm (s : String) (h : UInt64) : Nm := shareNm' s h false
def Nm.of (s : String) : Nm := shareNm s (hashStr s)
/-- What the type of the primitive says: this text, and its hash. -/
theorem Nm.of_eq (s : String) : Nm.of s = ⟨s, hashStr s⟩ := (shareNmPrim s (hashStr s) false).2
/-- A text with its hash, as it is: for the key of a dict that is not to be interned (`f(**d)`, `json.loads`). -/
def Nm.plain (s : String) : Nm := ⟨s, hashStr s⟩
/-- `sys.intern`: the one text equal to this one. -/
def interned (s : String) : String := (Nm.of s).s
/-- Are these the characters of a name (`all_name_chars`)? Constants made of them are interned. -/
def nameChars (s : String) : Bool := s.toUTF8.data.all fun c => (c ≥ 97 && c ≤ 122) || (c ≥ 65 && c ≤ 90) || c == 95 || (c ≥ 48 && c ≤ 57)
instance : Coe Nm String := ⟨Nm.s⟩
instance : Coe String Nm := ⟨Nm.of⟩
instance : BEq Nm := ⟨fun a b => a.s == b.s⟩
instance : ToString Nm := ⟨Nm.s⟩

/-- CPython's tuple hash (xxHash-derived). -/
def tupleSeed : UInt64 := 2870177450012600261
@[inline] def tupleStep (acc h : UInt64) : UInt64 :=
  let acc := acc + h * 14029467366897019727
  ((acc <<< 31) ||| (acc >>> 33)) * 11400714785074694791
@[inline] def tupleEnd (acc : UInt64) (n : Nat) : UInt64 :=
  let acc := acc + ((UInt64.ofNat n) ^^^ (2870177450012600261 ^^^ 3527539))
  if acc == 0xFFFFFFFFFFFFFFFF then 1546275796 else acc

/- Comparisons of addresses. Each is an action, not a function: equal values may stand at two addresses, so nothing may follow from `a = b`. What the
logic knows of an answer is the other direction: the same address means the same value. Each type has its own, since the rule does not hold for a
type that has propositions or types inside: they are erased, and all have the same address. -/
@[extern c inline "((uint8_t)(#1 == #2))"] private opaque sameObjPrim (a b : @& Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld { r : Bool // r = true → a = b } // Still w o.state } := ⟨⟨⟨false, nofun⟩, w⟩, .refl w⟩
/-- Is it the same block of memory? `Value.is` says whether it is the same object. -/
@[inline] def sameObj (a b : @& Value) : BaseIO { r : Bool // r = true → a = b } := fun w => (sameObjPrim a b w).1
@[extern c inline "((uint8_t)(#1 == #2))"] private opaque sameArrPrim (a b : @& Array Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld { r : Bool // r = true → a = b } // Still w o.state } := ⟨⟨⟨false, nofun⟩, w⟩, .refl w⟩
/-- Are these the same array in memory? -/
@[inline] def sameArr (a b : @& Array Value) : BaseIO { r : Bool // r = true → a = b } := fun w => (sameArrPrim a b w).1
@[extern c inline "((uint8_t)(#1 == #2))"] private opaque sameStrPrim (a b : @& String) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld { r : Bool // r = true → a = b } // Still w o.state } := ⟨⟨⟨false, nofun⟩, w⟩, .refl w⟩
/-- Are these the same text in memory? -/
@[inline] def sameStr (a b : @& String) : BaseIO { r : Bool // r = true → a = b } := fun w => (sameStrPrim a b w).1
@[extern c inline "((uint8_t)(#1 == #2))"] private opaque sameBytesPrim (a b : @& ByteArray) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld { r : Bool // r = true → a = b } // Still w o.state } := ⟨⟨⟨false, nofun⟩, w⟩, .refl w⟩
/-- Is this very text the interned one? -/
def isInterned (s : String) : BaseIO Bool := return (← sameStr (shareNm' s (hashStr s) true).s s).1
@[inline] def sameBytes (a b : @& ByteArray) : BaseIO { r : Bool // r = true → a = b } := fun w => (sameBytesPrim a b w).1
@[extern c inline "((uint8_t)(#1 == #2))"] private opaque sameCellPrim (a b : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld { r : Bool // r = true ↔ a = b } // Still w o.state } := open Classical in ⟨⟨⟨decide (a = b), decide_eq_true_iff⟩, w⟩, .refl w⟩
/-- Both directions for a handle: it is an address and nothing else, never copied nor made again from what it holds, so that one handle has one address. A value may be made again (`.func r`, twice), and says less (`sameObj`). -/
@[inline] def sameCell (a b : @& U) : BaseIO { r : Bool // r = true ↔ a = b } := fun w => (sameCellPrim a b w).1

/-- Key equality decidable without running Python code; `none` if user code may be needed. -/
@[inline] def keyEqFast : Value → Value → Option Bool
  | .str a, .str b | .wide a, .wide b => some (a == b)
  | .int a, .int b => some (a == b)
  | .none, .none => some true
  | .bytes a, .bytes b => some (a == b)
  | .str _, .int _ | .int _, .str _ | .str _, .wide _ | .wide _, .str _ | .wide _, .int _ | .int _, .wide _ => some false
  -- a number that is not equal to itself: only the identity tells (`eqv`)
  | .float x, .float y => if x == y then some true else if x.isNaN && y.isNaN then Option.none else some false
  | _, _ => Option.none

-- ============================================================
-- Dict: insertion-ordered hash table
-- ============================================================

structure Entry where
  h : UInt64
  k : Value
  v : Value

instance : Inhabited Entry := ⟨⟨0, .unbound, .unbound⟩⟩
/-- A dict in columns. The value of the entry `i` is `vals[i]`, `unbound` if it was erased; its key is `ks[i]`, its hash is in `tab`. `tab` begins with the
number of slots of a table, eight bytes: 0 for at most 8 entries, where a scan is faster. Then comes the table, open addressing, of positions + 1 (0 = free), four bytes
each; then the hashes, eight bytes each.
A dict has no more entries than values: `ks` and `tab` may hold others beyond. So the instances of a class have their keys in common while they get them one after the
other, and nobody writes into arrays that several dicts have: who adds something else gets its own (`push`). The keys beyond the values are texts, all different (`common`).
An erased entry keeps its hash, its position, and in a small dict its key if that is a short text (`eraseAt`). -/
structure Dict where
  vals : Array Value
  tab : ByteArray
  live : Nat
  /-- Values of `__slots__`, for the attributes of an instance. -/
  slots : Array Value := #[]
  /-- The attributes of an instance whose `__dict__` was set: held by that other dict, this one staying empty.
  In the dict of a class, `Dict.ofClass`. -/
  fwd : Option U := none
  /-- Released with the dict; reports its death to weak references. -/
  guard : Option Guard := none
  ks : Array Value := #[]

@[extern c inline "({ lean_object* r_ = (lean_object*)#1; lean_object* d_ = ((lean_ref_object*)r_)->m_value; (uint8_t)(!(r_->m_other & 1) && !lean_is_scalar(d_) && lean_ctor_get(d_, 0) == lean_ctor_get((lean_object*)#2, 0)); })"]
private opaque holdsPrim (r : @& U) (d : @& Dict) : BaseIO Bool
/-- Does the `Dict` of a cell still have the entries of this one, which the caller holds, so that a change makes other values? Read in place; `false` too when C
may have changed it (then `Cell.get` says). -/
@[noinline] def holdsEntries (r : @& U) (d : @& Dict) : BaseIO Bool := holdsPrim r d
@[extern c inline "((uint8_t)(lean_ctor_get((lean_object*)#1, 0) == lean_ctor_get((lean_object*)#2, 0)))"] private opaque sameEntriesPrim (a b : @& Dict) : BaseIO Bool
/-- Are these the same values in memory? -/
@[noinline] def sameEntries (a b : @& Dict) : BaseIO Bool := sameEntriesPrim a b

namespace Dict
private def noTab : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩
def empty : Dict := ⟨#[], noTab, 0, #[], none, none, #[]⟩
/-- The same items, for another object. -/
def copy (d : Dict) : Dict := { d with slots := #[], guard := none, fwd := none }
instance : Inhabited Dict := ⟨empty⟩

/-- How many entries there are, with those that were erased. -/
@[inline] def size (d : Dict) : Nat := d.vals.size

/-- The value of the entry `i`; `unbound` if that was erased, or is not there. -/
@[inline] def valAt (d : @& Dict) (i : USize) : Value := if h : i.toNat < d.vals.size then d.vals[i] else .unbound
/-- The key of the entry `i`; `unbound` like its value. -/
@[noinline] def keyAt (d : @& Dict) (i : USize) : Value :=
  match d.valAt i with
  | .unbound => .unbound
  | _ => if h : i.toNat < d.ks.size then d.ks[i] else .unbound
-- The two reads of the bytes of `tab`, as `addHashPrim` and `tablePrim` write them.
/-- Slots of the table, 0 without one. -/
@[extern c inline "(*(size_t*)lean_sarray_cptr((lean_object*)#1))"] private opaque widthPrim (tab : @& ByteArray) : USize
/-- The hash at the place `i`, 0 if there is none. -/
@[extern c inline "({ lean_object* ix_ = (lean_object*)#1; size_t b_ = 8 + 4 * *(size_t*)lean_sarray_cptr(ix_) + 8 * #2; b_ + 8 <= lean_sarray_size(ix_) ? *(uint64_t*)(lean_sarray_cptr(ix_) + b_) : 0; })"]
private opaque hashPrim (tab : @& ByteArray) (i : USize) : UInt64
@[inline] private def width (d : @& Dict) : USize := widthPrim d.tab
@[inline] def hashAt (d : @& Dict) (i : USize) : UInt64 := hashPrim d.tab i
/-- The entry `i`. -/
def at! (d : @& Dict) (i : Nat) : Entry :=
  match d.vals[i]! with
  | .unbound => ⟨d.hashAt i.toUSize, .unbound, .unbound⟩
  | v => ⟨d.hashAt i.toUSize, d.ks[i]!, v⟩
@[inline] def at? (d : Dict) (i : Nat) : Option Entry := if i < d.size then some (d.at! i) else Option.none
/-- The first position that is not erased, from `i` on; `size` if there is none. An erased one may say where to go on (`dropFirst`). -/
def skip (d : @& Dict) (i : Nat) : Nat :=
  if h : i < d.vals.size then
    match d.vals[i] with
    | .unbound => match d.ks[i]! with
      | .int (.ofNat n) => if i < n then d.skip n else d.skip (i + 1)
      | _ => d.skip (i + 1)
    | _ => i
  else d.vals.size
termination_by d.vals.size - i
theorem le_skip (d : Dict) (i : Nat) (h : d.skip i < d.vals.size) : i ≤ d.skip i := by
  fun_induction skip d i with
  | case1 i _ _ n _ lt ih => exact Nat.le_trans (Nat.le_of_lt lt) (ih h)
  | case2 i _ _ n _ lt ih | case3 i _ _ no ih => exact Nat.le_of_succ_le (ih h)
  | case4 i => exact Nat.le_refl _
  | case5 i _ => exact absurd h (Nat.lt_irrefl _)
@[specialize] def foldEntries {α : Type} (d : Dict) (f : α → Entry → α) (a : α) (i : Nat := 0) : α :=
  let j := d.skip i
  if h : j < d.size then foldEntries d f (f a (d.at! j)) (j + 1) else a
termination_by d.size - i
decreasing_by have := d.le_skip i h; simp only [size] at *; omega
@[specialize] partial def allKeys (d : Dict) (p : Value → Bool) (i : Nat := 0) : Bool :=
  let i := d.skip i
  if i < d.size then p (d.keyAt i.toUSize) && allKeys d p (i + 1) else true
/-- All the entries that were not erased, each made anew: `at!` is for what is asked often. -/
@[noinline] def entries (d : Dict) : Array Entry := d.foldEntries (·.push ·) (Array.mkEmpty d.live)

-- The first slot for a hash is scattered: with the hash itself, successive integers would fill a long run of slots, and any key
-- that falls into it would be compared with all that follow. The functions below and those that read a dict in place agree on it.
/-- `tab` for the entries that are not erased, `n` of them, after `free` places without a key, with room for one more. At most a third of the slots are taken, and `push` lets half of them be: with a new
table that is nearly full already, a dict where one key goes each time another comes would get a new one at each turn. A position has 4 bytes: dicts end at 2^31
entries, as they do when there is no memory left. -/
@[extern c inline "({ lean_object* d_ = (lean_object*)#1; lean_object* es_ = lean_ctor_get(d_, 0); lean_object* ix_ = lean_ctor_get(d_, 1); size_t l_ = #2 + #3, L_ = lean_array_size(es_), N_ = 0; if (l_ > 0x55555555) lean_internal_panic_out_of_memory(); \
  const uint64_t* hs_ = (const uint64_t*)lean_sarray_cptr(ix_); size_t n_ = *hs_++; const uint32_t* tb_ = (const uint32_t*)hs_; hs_ += n_ / 2; if (l_ >= 8) { N_ = 32; while (N_ < 3 * (l_ + 1)) N_ *= 2; } size_t c_ = N_ ? N_ / 2 < l_ + l_ / 2 + 2 ? N_ / 2 : l_ + l_ / 2 + 2 : l_ < 4 ? 4 : 8, b_ = 8 + 4 * N_; \
  lean_object* r_ = lean_alloc_sarray(1, b_ + 8 * l_, b_ + 8 * c_); uint8_t* q_ = lean_sarray_cptr(r_); uint32_t* t_ = (uint32_t*)(q_ + 8); uint64_t* g_ = (uint64_t*)(q_ + b_); size_t m_ = N_ - 1, k_ = 0; for (; k_ < #3; k_++) g_[k_] = 0; \
  *(uint64_t*)q_ = N_; for (size_t i_ = 0; i_ < N_; i_++) t_[i_] = 0; \
  for (size_t p_ = 0; p_ < L_ && k_ < l_; p_++) if (lean_array_get_core(es_, p_) != lean_box(0)) { uint64_t h_ = hs_[p_]; g_[k_++] = h_; if (N_) { size_t i_ = (size_t)((((h_ ^ (h_ >> 32)) * 0x9E3779B97F4A7C15ull) >> 32) & m_); while (t_[i_]) i_ = (i_ + 1) & m_; t_[i_] = (uint32_t)k_; } } r_; })"]
private opaque tablePrim (d : @& Dict) (n free : USize) : ByteArray
/-- `tab` with the hash `h` for the place `p`: that after the last one, or one without a value. Its position goes to an empty slot, or to that of an entry of `vs` that was erased. -/
-- writes: numbers, in a table that nothing else has
@[extern c inline "({ lean_object* ix_ = (lean_object*)#1; lean_object* es_ = (lean_object*)#2; uint64_t h_ = #3; size_t p_ = #4, z_ = lean_sarray_size(ix_), n_ = *(size_t*)lean_sarray_cptr(ix_), b_ = 8 + 4 * n_; int end_ = b_ + 8 * p_ == z_; \
  if (!lean_is_exclusive(ix_) || (end_ && z_ + 8 > lean_sarray_capacity(ix_))) { size_t c_ = n_ ? z_ + (z_ - b_) / 2 + 16 : z_ == 8 ? 24 : z_ <= 24 ? 40 : 72; \
    lean_object* o_ = lean_alloc_sarray(1, z_, c_); __builtin_memcpy(lean_sarray_cptr(o_), lean_sarray_cptr(ix_), z_); lean_dec(ix_); ix_ = o_; } \
  uint32_t* t_ = (uint32_t*)(lean_sarray_cptr(ix_) + 8); if (n_) { size_t m_ = n_ - 1, i_ = (size_t)((((h_ ^ (h_ >> 32)) * 0x9E3779B97F4A7C15ull) >> 32) & m_); \
    while (t_[i_] && lean_array_get_core(es_, t_[i_] - 1) != lean_box(0)) i_ = (i_ + 1) & m_; t_[i_] = (uint32_t)p_ + 1; } \
  ((uint64_t*)(t_ + n_))[p_] = h_; if (end_) lean_to_sarray(ix_)->m_size = z_ + 8; ix_; })"]
private opaque addHashPrim (tab : ByteArray) (vs : @& Array Value) (h : UInt64) (p : USize) : ByteArray

/-- Are there keys beyond the values, those of another dict? -/
@[inline] def begun (d : @& Dict) : Bool := d.vals.size < d.ks.size
/-- The same entries without the erased ones, in keys and a table of its own, with room for one more. -/
private def rebuild (d : Dict) : Dict :=
  let tab := tablePrim d d.live.toUSize 0
  if d.live == d.vals.size && !d.begun then { d with tab } else
  let ks := d.foldEntries (fun a e => a.push e.k) (Array.mkEmpty (d.live + d.live / 2 + 2))
  let ⟨vs, _, live, sl, fw, g, _⟩ := d
  ⟨if live == vs.size then vs else vs.filter fun | .unbound => false | _ => true, tab, live, sl, fw, g, ks⟩

/-- No slot, no position. -/
abbrev nowhere : USize := 0xFFFFFFFFFFFFFFFF
/-- The slot after `i` that holds an entry with the hash `h`, `nowhere` if there is none; the first one if `i` is `nowhere`. A dict without a table
has its entries for slots. -/
@[extern c inline "({ lean_object* d_ = (lean_object*)#1; uint64_t h_ = #2; size_t i_ = #3; lean_object* es_ = lean_ctor_get(d_, 0); lean_object* ix_ = lean_ctor_get(d_, 1); \
  const uint64_t* hs_ = (const uint64_t*)lean_sarray_cptr(ix_); size_t n_ = *hs_++; const uint32_t* tb_ = (const uint32_t*)hs_; hs_ += n_ / 2; size_t m_ = n_ - 1, l_ = lean_array_size(es_); i_ = n_ && i_ == (size_t)-1 ? (size_t)((((h_ ^ (h_ >> 32)) * 0x9E3779B97F4A7C15ull) >> 32) & m_) : i_ + 1; \
  for (;; i_++) { size_t p_; if (n_) { i_ &= m_; p_ = tb_[i_]; if (!p_) { i_ = (size_t)-1; break; } p_--; } else { if (i_ >= l_) { i_ = (size_t)-1; break; } p_ = i_; } \
    if (hs_[p_] == h_ && p_ < l_ && lean_array_get_core(es_, p_) != lean_box(0)) break; } i_; })"]
private opaque seekPrim (d : @& Dict) (h : UInt64) (i : USize) : USize
@[noinline] private def seek (d : @& Dict) (h : UInt64) (i : USize) : USize := seekPrim d h i
/-- The position of the entry that a slot found by `seek` holds. -/
@[extern c inline "({ lean_object* ix_ = lean_ctor_get((lean_object*)#1, 1); size_t i_ = #2; *(size_t*)lean_sarray_cptr(ix_) ? (size_t)((uint32_t*)(lean_sarray_cptr(ix_) + 8))[i_] - 1 : i_; })"]
private opaque entryPrim (d : @& Dict) (i : USize) : USize

-- See `dictStr` below about reading structures in place.
/-- What `findStrU` answers when a key with the same hash must be asked: the numbers below it are positions. -/
abbrev unsure : USize := 0xFFFFFFFFFFFFFFFE
/-- The text of a key that is an instance of a class derived from `str`, as an address; 0 when only its `__eq__` can tell what it is equal to: a class that is
not built in defines it (`ownEq`), or the key is no text. -/
@[extern c inline "({ lean_object* k_ = (lean_object*)#1; size_t t_ = 0; if (!lean_is_scalar(k_) && lean_ptr_tag(k_) == 21) { lean_object* c_ = lean_ctor_get(k_, 0); k_ = lean_ctor_get(k_, 2); \
  if (!lean_is_scalar(k_) && lean_ptr_tag(k_) == 36) k_ = lean_ctor_get(k_, 1); if (!lean_is_scalar(k_) && lean_ptr_tag(k_) == 7 && !lean_is_scalar(c_) && lean_ptr_tag(c_) == 20) { \
  lean_object* d_ = ((lean_ref_object*)lean_ctor_get(c_, 0))->m_value; if (!lean_is_scalar(d_) && !((uint8_t*)(lean_ctor_obj_cptr(d_) + lean_ctor_num_objs(d_)))[12]) t_ = (size_t)lean_ctor_get(k_, 0); } } t_; })"]
private opaque keyTextPrim (k : USize) : USize
@[export lp_key_text] private def keyText (k : USize) : USize := keyTextPrim k
-- The searches in C stop at the first key that has the hash of a name and is no `str`: this one, which looks at every key, takes over. In their loops, which are
-- most of the cost of a name, the call of a function would cost something to all.
@[extern c inline "({ lean_object* d_ = (lean_object*)#1; uint64_t h_ = #2; lean_object* S_ = (lean_object*)#3; size_t v_ = (size_t)-1; lean_object* es_ = lean_ctor_get(d_, 0); lean_object* ix_ = lean_ctor_get(d_, 1); const uint64_t* hs_ = (const uint64_t*)lean_sarray_cptr(ix_); size_t n_ = *hs_++; const uint32_t* tb_ = (const uint32_t*)hs_; hs_ += n_ / 2; lean_object* ks_ = lean_ctor_get(d_, 6); size_t m_ = n_ - 1, i_ = n_ ? (size_t)((((h_ ^ (h_ >> 32)) * 0x9E3779B97F4A7C15ull) >> 32) & m_) : 0, l_ = lean_array_size(es_); for (;;) { size_t p_; if (n_) { p_ = tb_[i_]; if (!p_) break; p_--; i_ = (i_ + 1) & m_; } else { if (i_ >= l_) break; p_ = i_++; } if (hs_[p_] != h_ || p_ >= l_ || lean_array_get_core(es_, p_) == lean_box(0)) continue; lean_object* k_ = lean_array_get_core(ks_, p_); if (lean_is_scalar(k_)) continue; if (lean_ptr_tag(k_) == 7) k_ = lean_ctor_get(k_, 0); else { extern size_t lp_key_text(size_t); k_ = (lean_object*)lp_key_text((size_t)k_); if (!k_) { v_ = (size_t)-2; break; } } if (lean_string_eq(k_, S_)) { v_ = p_; break; } } v_; })"]
private opaque findOddPrim (d : USize) (h : UInt64) (s : USize) : USize
@[export lp_find_odd] private def findOdd (d : USize) (h : UInt64) (s : USize) : USize := findOddPrim d h s
-- `w_`, here and in the searches of names and attributes: where a name with these bits in its hash was found last, in whatever dict. A guess: it is taken only if this dict
-- has this very text there, with a value. Nothing ends it but another place.
@[extern c inline "({ lean_object* d_ = (lean_object*)#1; uint64_t h_ = #2; lean_object* S_ = (lean_object*)#3; size_t v_ = (size_t)-1; lean_object* es_ = lean_ctor_get(d_, 0); lean_object* ix_ = lean_ctor_get(d_, 1); const uint64_t* hs_ = (const uint64_t*)lean_sarray_cptr(ix_); size_t n_ = *hs_++; const uint32_t* tb_ = (const uint32_t*)hs_; hs_ += n_ / 2; lean_object* ks_ = lean_ctor_get(d_, 6); size_t m_ = n_ - 1, i_ = n_ ? (size_t)((((h_ ^ (h_ >> 32)) * 0x9E3779B97F4A7C15ull) >> 32) & m_) : 0, l_ = lean_array_size(es_); static uint8_t w_[4096]; size_t j_ = n_ > 64 ? l_ : w_[h_ & 4095]; if (j_ < l_) { lean_object* k_ = lean_array_get_core(ks_, j_); if (!lean_is_scalar(k_) && lean_ptr_tag(k_) == 7 && lean_ctor_get(k_, 0) == S_ && lean_array_get_core(es_, j_) != lean_box(0)) v_ = j_; } if (v_ == (size_t)-1) for (;;) { size_t p_; if (n_) { p_ = tb_[i_]; if (!p_) break; p_--; i_ = (i_ + 1) & m_; } else { if (i_ >= l_) break; p_ = i_++; } if (hs_[p_] != h_ || p_ >= l_ || lean_array_get_core(es_, p_) == lean_box(0)) continue; lean_object* k_ = lean_array_get_core(ks_, p_); if (lean_is_scalar(k_)) continue; if (lean_ptr_tag(k_) != 7) { extern size_t lp_find_odd(size_t, uint64_t, size_t); [[clang::noinline]] v_ = lp_find_odd((size_t)d_, h_, (size_t)S_); break; } if (lean_string_eq(lean_ctor_get(k_, 0), S_)) { v_ = p_; if (n_ <= 64) w_[h_ & 4095] = (uint8_t)p_; break; } } v_; })"]
private opaque findStrPrim (d : USize) (h : UInt64) (s : USize) : USize
@[export lp_find_str] private def findStrAt (d : USize) (h : UInt64) (s : USize) : USize := findStrPrim d h s
/-- Position of the key `s`; `nowhere` if there is none; `unsure` if a key that comes before it is no text, or has an `__eq__` of its own. Its type says too much: where a key of a subclass of `str` has the hash of `s`,
the answer may be a position or `unsure`, by the last place where some dict had this name (`w_`) and by what the class of that key is now (`docs/kernel.md`, "What a function without an action promises"). -/
@[extern c inline "({ extern size_t lp_find_str(size_t, uint64_t, size_t); lp_find_str((size_t)#1, #2, (size_t)#3); })"]
opaque findStrU (d : @& Dict) (h : UInt64) (s : @& String) : USize
/-- Position of a key with the text `s`, whatever the `__eq__` of its class says: for names that the interpreter alone uses. -/
@[noinline] partial def findText (d : Dict) (h : UInt64) (s : String) : Option Nat := go (d.seek h nowhere) Option.none
where
  -- a plain text comes first, wherever it stands: `findStrU` may have found it by its guess, past a key with an `__eq__` of its own, and the answer must be the same
  go (i : USize) (odd : Option Nat) : Option Nat :=
    if i == nowhere then odd else
    let p := (entryPrim d i).toNat
    match d.keyAt p.toUSize with
    | .str t | .wide t => if t == s then some p else go (d.seek h i) odd
    | .obj _ _ (.str t) | .obj _ _ (.owned _ (.str t)) | .obj _ _ (.wide t) | .obj _ _ (.owned _ (.wide t)) => go (d.seek h i) (if t == s then odd <|> some p else odd)
    | _ => go (d.seek h i) odd
@[inline] def findStr (d : Dict) (h : UInt64) (s : String) : Option Nat :=
  let i := findStrU d h s
  if i < unsure then some i.toNat else if i == nowhere then Option.none else d.findText h s

/-- Is there an entry with this hash? -/
def hasHash (d : Dict) (h : UInt64) : Bool := d.seek h nowhere != nowhere

/-- Slots read to learn that there is no other entry with this hash: what an operation on it costs (for the tests). -/
partial def steps (d : Dict) (h : UInt64) : Nat :=
  if d.width == 0 then d.size else count (((h ^^^ (h >>> 32)) * 0x9E3779B97F4A7C15) >>> 32).toNat 1
where
  count (i n : Nat) : Nat :=
    let i := i % (d.width).toNat
    if entryPrim d i.toUSize == nowhere then n else count (i + 1) (n + 1)

/-- Position of the key `k`, with hash `h`, where no `__eq__` is needed to tell: else `nowhere` or `unsure`, as for `findStrU`. -/
def findFast (d : @& Dict) (h : UInt64) (k : @& Value) : USize :=
  match k with
  | .str s => findStrU d h s  -- one form: the other goes the general way
  | _ => go (d.seek h nowhere)
where
  go (i : USize) : USize :=
    if i == nowhere then i else
    let p := entryPrim d i
    -- `seek` finds entries that were not erased
    match keyEqFast d.ks[p.toNat]! k with
    | some true => p
    | some false => go (d.seek h i)
    | Option.none => unsure
  partial_fixpoint

partial def find (d : Dict) (h : UInt64) (k : Value) (eq : Value → Value → M Bool) : M (Option Nat) :=
  let i := d.findFast h k
  if i < unsure then pure (some i.toNat) else if i == nowhere then pure Option.none else from_ (d.seek h nowhere)
where
  from_ (i : USize) : M (Option Nat) := do
    if i == nowhere then return Option.none
    let p := (entryPrim d i).toNat
    let ek := d.keyAt p.toUSize
    let same ← match keyEqFast ek k with
      | some b => pure b
      | Option.none => eq ek k
    if same then return some p else from_ (d.seek h i)

/-- Stands in the dicts of classes: a name added to one of them, whoever adds it, voids what is remembered of the attributes of classes (`clsGrew`). -/
initialize ofClass : U ← mkU ()
@[extern c inline "({ extern lean_object* lp_class_grew(void); lp_class_grew(); (lean_object*)#1; })"] private opaque grown (fwd : Option U) : Option U
/-- Is this very text `s`, whose hash is `h`, the key that comes next in those that the dict began with? They are texts, all different, so it is not in the dict then. An equal
text that is another object is not taken for it: a program may ask which one the dict has (`is`). -/
@[noinline] def nextIs (d : @& Dict) (h : UInt64) (s : @& String) : BaseIO Bool := do
  let n := d.vals.size
  if _ : n < d.ks.size then
    match d.ks[n] with
    | .str t => if (← sameStr t s).1 then return d.hashAt n.toUSize == h else return false  -- one form: the two forms are never equal
    | _ => return false
  else return false
/-- `a.push x`. The array grows by half at the sizes 4, 6, 9, 14, 21, 32 and 48, where `Array.push` would double its room: most dicts stay small, and get nothing more once
they are made. -/
@[inline] private def pushTight (a : Array Value) (x : Value) : Array Value :=
  if a.usize < 64 && (0x1000100204250 : UInt64) >>> a.usize.toUInt64 &&& 1 == 1 then widen a x else a.push x
where
  @[noinline] widen (a : Array Value) (x : Value) : Array Value := (a.foldl (·.push ·) (Array.mkEmpty (a.size + (a.size + 1) / 2))).push x
/-- With a value for the key that comes next. -/
@[inline] def fill (d : Dict) (v : Value) : Dict :=
  let ⟨vs, tab, live, sl, fw, g, ks⟩ := d
  let fw := if fw.isSome then grown fw else fw
  ⟨vs.push v, tab, live + 1, sl, fw, g, ks⟩
/-- Append a key known to be absent. Whoever has found that it is the next one of another dict (`nextIs`) says `fill`. -/
@[noinline] def push (d : Dict) (h : UInt64) (k v : Value) : Dict :=
  let w := d.width
  let n := d.vals.size
  -- at most half of the slots are taken
  let d := if d.begun || (if w == 0 then n ≥ 8 else (n + 1) * 2 > w.toNat) then rebuild d else d
  let ⟨vs, tab, live, sl, fw, g, ks⟩ := d
  let fw := if fw.isSome then grown fw else fw
  let tab := addHashPrim tab vs h vs.usize
  ⟨pushTight vs v, tab, live + 1, sl, fw, g, pushTight ks k⟩
/-- The same dict without the keys that it began with and has not. -/
def own (d : Dict) : Dict := if d.begun then rebuild d else d
/-- `push` for C code: the dict gets this very key, not an equal one that it began with, since C may give up its reference and go on with the address. -/
def pushOwn (d : Dict) (h : UInt64) (k v : Value) : Dict := d.own.push h k v

/-- Store the value in place if nothing else refers to the dict and its values; tells if it did. -/
-- writes: a dict that nothing else has, which `Cell.modify` puts back
@[extern c inline "({ lean_object* d_ = (lean_object*)#1; lean_object* es_ = lean_ctor_get(d_, 0); uint8_t r_ = 0; if (lean_is_exclusive(d_) && lean_is_exclusive(es_)) { \
  lean_object* o_ = lean_array_get_core(es_, #2); lean_inc(#3); lean_to_array(es_)->m_data[#2] = #3; lean_dec(o_); r_ = 1; } r_; })"]
private opaque setAtPrim (d : @& Dict) (i : USize) (v : @& Value) : Bool
@[noinline] private def setAtFast (d : @& Dict) (i : USize) (v : @& Value) : Bool := setAtPrim d i v
def setAt (d : Dict) (i : Nat) (v : Value) : Dict :=
  if i < d.vals.size && setAtFast d i.toUSize v then d else
  let ⟨vs, tab, live, sl, fw, g, ks⟩ := d
  ⟨vs.set! i v, tab, live, sl, fw, g, ks⟩

def eraseAt (d : Dict) (i : Nat) : Dict :=
  let ⟨vs, tab, live, sl, fw, g, ks⟩ := d
  -- the key may stay where it costs little: others may have this array too (`o.__dict__.pop(…)`), and the one that writes into it gets its own
  let stays := ks.size ≤ 30 && (match ks[i]! with | .str s => s.utf8ByteSize ≤ 100 | _ => false)  -- one form: only decides what to keep
  let d := ⟨vs.set! i .unbound, tab, live - 1, sl, fw, g, if stays then ks else ks.set! i .unbound⟩
  if d.vals.size > 2 * d.live + 8 then rebuild d else d

/-- A dict that has nothing yet, with room for `n` values, which begins with the keys of `t`. -/
def like (t : @& Dict) (n : Nat) : Dict := { vals := Array.mkEmpty n, tab := t.tab, live := 0, ks := t.ks }
/-- May other dicts begin with its keys? All are texts of at most 100 bytes, which a cache can keep, none was erased, and they are not more than 30. -/
@[noinline] def common (d : @& Dict) : Bool :=
  d.ks.size ≤ 30 && d.vals.size == d.ks.size && d.live == d.ks.size && d.ks.all fun | .str s => s.utf8ByteSize ≤ 100 | _ => false  -- one form: only decides what to keep
/-- The keys alone. -/
def keysOnly (d : Dict) : Dict := { empty with tab := d.tab, ks := d.ks }

/- The two ends. A program that takes the first or the last key again and again would pass each time over all those that it took before. So the place of the key of an entry
that was erased may say where the search goes on (`skip`, `last`): the int `n > 0`, forwards at the place `n`; `-n`, backwards with the `n` first places. This stays
true, since a place that was erased is never taken again. The one exception are places left free for this in front of the others (`toFront`), where `dummy` stands. -/
private def hint (d : Dict) (at_ : Nat) (n : Int) : Dict :=
  match d.valAt at_.toUSize with
  | .unbound => let ⟨vs, tab, live, sl, fw, g, ks⟩ := d; ⟨vs, tab, live, sl, fw, g, ks.set! at_ (.int n)⟩
  | _ => d
/-- Erase the first key, at the place `i`. What was before it is told before: a size kept for later would keep the entries, and have them copied. -/
def dropFirst (d : Dict) (i : Nat) : Dict := (if i == 0 then d else d.hint 0 (i + 1)).eraseAt i
/-- Erase the last key, at the place `i`. -/
def dropLast (d : Dict) (i : Nat) : Dict := (if i == 0 then d else d.hint (d.size - 1) (-i)).eraseAt i
/-- The first place from `i` on that has a key. -/
def first (d : Dict) (i : Nat) : Option (Nat × Entry) :=
  let i := d.skip i
  if i < d.size then some (i, d.at! i) else Option.none
/-- Like `first` from the end; `i` counts the places already passed. -/
def last (d : Dict) (i : Nat) : Option (Nat × Entry) :=
  if h : i < d.size then
    let j := d.size - 1 - i
    match d.valAt j.toUSize with
    | .unbound => match d.ks[j]! with
      | .int (.negSucc n) => if h : i < d.size - (n + 1) then d.last (d.size - (n + 1)) else d.last (i + 1)
      | _ => d.last (i + 1)
    | _ => some (i, d.at! j)
  else Option.none
termination_by d.size - i
/-- Put the key of the place `i` before all others. -/
def toFront (d : Dict) (i : Nat) : Dict :=
  let ⟨h, k, v⟩ := d.at! i
  let d := d.eraseAt i
  let ⟨vs, tab, live, sl, fw, g, ks⟩ := match d.first 0 with
    | some (f + 2, _) => if d.ks[f + 1]! matches .dummy then d else room d
    | _ => room d
  -- the first place keeps saying where the first key is
  let p := match ks[0]! with | .int n => n.toNat - 1 | _ => 0
  let tab := addHashPrim tab vs h p.toUSize
  ⟨vs.set! p v, tab, live + 1, sl, fw, g, (ks.set! p k).set! 0 (.int p)⟩
where
  /-- With free places in front, half as many as there are keys. -/
  room (d : Dict) : Dict :=
    let n := d.live / 2 + 2
    let tab := tablePrim d d.live.toUSize n.toUSize
    let ks := d.foldEntries (fun a e => a.push e.k) ((Array.replicate n .dummy).set! 0 (.int n))
    let vs := d.foldEntries (fun a e => a.push e.v) (Array.replicate n .unbound)
    { d with vals := vs, tab, ks }

/-- For names that the interpreter alone uses: see `ask` for the others. -/
@[inline] def getStr? (d : Dict) (n : Nm) : Option Value :=
  match d.findStr n.h n.s with
  | some i => some (d.valAt i.toUSize)
  | Option.none => Option.none

def setStr (d : Dict) (n : Nm) (v : Value) : Dict :=
  match d.findStr n.h n.s with
  | some i => d.setAt i v
  | Option.none => d.push n.h (mkText n.s) v

/-- `setStr` for a dict that may have begun with the keys of another one. -/
def putStr (d : Dict) (n : Nm) (v : Value) : BaseIO Dict := do
  if ← d.nextIs n.h n.s then return d.fill v else return d.setStr n v

def eraseStr (d : Dict) (n : Nm) : Dict :=
  match d.findStr n.h n.s with
  | some i => d.eraseAt i
  | Option.none => d

def get? (d : Dict) (h : UInt64) (k : Value) (eq : Value → Value → M Bool) : M (Option Value) := do
  match ← d.find h k eq with
  | some i => return some (d.valAt i.toUSize)
  | Option.none => return Option.none

def items (d : Dict) : Array (Value × Value) := go (d.skip 0) (Array.mkEmpty d.live)
where
  go (i : Nat) (a : Array (Value × Value)) : Array (Value × Value) :=
    if h : i < d.size then
      match d.valAt i.toUSize with
      | .unbound => go (i + 1) a
      | v => go (i + 1) (a.push (d.ks[i]!, v))
    else a
  termination_by d.size - i
def keys (d : Dict) : Array Value := d.foldEntries (fun a e => a.push e.k) (Array.mkEmpty d.live)
def values (d : Dict) : Array Value := if d.live == d.size then d.vals else d.vals.filter fun | .unbound => false | _ => true

/-- The keys of dicts made lately, by their first key and their number: the next one that begins so probably has the same (dict displays, objects of JSON).
What is kept: empty dicts (`keysOnly`), whose keys are texts, which lead to no object. When it is true: always, since nobody writes into arrays that several have, and that
a dict begins with keys says nothing of what it has (`Dict`): each is compared with the one that comes (`nextIs`) and left at the first that differs. What ends it:
another dict at the same place. -/
initialize shapes : Cell (Array Dict) ← mkCell (Array.replicate 256 empty)
@[inline] private def shapeAt (h : UInt64) (n : Nat) : Nat := ((h + n.toUInt64 * 0x9E3779B1) >>> 7 &&& 255).toNat
/-- An empty dict for `n` keys, the first of which has the hash `h`; `n` = 0: it is not known how many. -/
def begin (h : UInt64) (n : Nat) : BaseIO Dict := do
  let t := (← shapes.get)[shapeAt h n]!
  return t.like (if n == 0 then t.ks.size else n)
/-- `d` was begun with `h` and `n`, and is complete: the next one has its keys. -/
def finish (d : Dict) (h : UInt64) (n : Nat) : BaseIO Unit := do
  let i := shapeAt h n
  if !(← sameArr d.ks (← shapes.get)[i]!.ks).1 && d.common then shapes.modify (·.set! i d.keysOnly)

/-- A place in `known`, made of the hashes of the entries. -/
@[noinline] private def sum (d : @& Dict) : Nat := go 0 d.vals.size.toUInt64
where
  go (i : Nat) (r : UInt64) : Nat :=
    if i < d.vals.size then go (i + 1) ((r ^^^ d.hashAt i.toUSize) * 0x9E3779B97F4A7C15) else (r >>> 54).toNat
  termination_by d.vals.size - i
/-- Does `t` begin with the keys of `d`, these very texts, in the same order? -/
@[noinline] private def same (d t : @& Dict) : BaseIO Bool := if d.width == t.width && d.vals.size ≤ t.ks.size then go 0 else return false
where
  go (i : Nat) : BaseIO Bool := do
    if i < d.vals.size then
      match d.ks[i]!, t.ks[i]! with
      | .str a, .str b => if (← sameStr a b).1 then go (i + 1) else return false  -- one form: the other goes the general way
      | _, _ => return false
    else return true
  termination_by d.vals.size - i
/-- Keys that dicts have, by their hashes: for those that got theirs from another dict (`dictUpdate`) or left those of the class (`putAttr`).
What is kept, when it is true and what ends it: as for `shapes`; `same` compares all the keys before they are taken. -/
initialize known : Cell (Array Dict) ← mkCell (Array.replicate 1024 empty)
/-- The same dict; its keys are those of another one that has the same, if there is one. -/
private def share (d : Dict) : BaseIO Dict := do
  let d := if d.live == d.size then d else rebuild d
  if !d.common then return d
  let i := d.sum
  let t := (← known.get)[i]!
  if (← sameArr d.ks t.ks).1 then return d
  if ← d.same t then return { d with tab := t.tab, ks := t.ks }
  known.modify (·.set! i d.keysOnly)
  return d
/-- 4 entries at least and 30 at most, in a plain dict that has not the keys of another one. -/
@[noinline] private def alone (d : @& Dict) : Bool := d.live > 3 && d.live ≤ 30 && !d.begun && d.fwd.isNone && d.slots.isEmpty
/-- `share` for the dict of a cell. Not if C code has a block for it: the addresses of keys that it was given (`PyDict_Next`) stay good as long as the dict
has these keys, these very ones (`tests/capi/firm.c`). -/
def shareIn (r : U) : BaseIO Unit := do
  if alone (← (r.ref Dict).get) then
    if ← (← hasBlock.get) r.raw then return
    let d ← (r.ref Dict).take
    (r.ref Dict).set (← share d)

def ofStrs (l : List (String × Value)) : Dict := l.foldl (fun d (k, v) => d.setStr k v) empty
end Dict

-- What a program can see of the names in a dict goes through the functions below: a key that is an object of its own may say itself what it is equal to.
/-- `a is b or a == b` (`eqv` in `Ops.lean`). -/
initialize eqHook : Cell (Value → Value → M Bool) ← mkCell fun _ _ => return false

namespace Dict
/-- Position of this very key, with hash `h`. -/
partial def placeOf (d : Dict) (h : UInt64) (k : Value) : BaseIO (Option Nat) := go (d.seek h nowhere)
where
  go (i : USize) : BaseIO (Option Nat) := do
    if i == nowhere then return Option.none
    let p := (entryPrim d i).toNat
    if (← sameObj (d.keyAt p.toUSize) k).1 then return some p else go (d.seek h i)

section
variable (r : U) (h : UInt64) (k : Value) (eq : Value → Value → M Bool)
-- `findIn` where the first look does not tell. It stands before it, so that `findIn`, which does not call itself, has an equation.
mutual
  private partial def findIn.again : M (Option Nat) := do
    let d ← (r.ref Dict).get
    let i := d.findFast h k
    if i < unsure then return some i.toNat else if i == nowhere then return Option.none else findIn.go d (d.seek h nowhere)
  partial def findIn.go (d : Dict) (i : USize) : M (Option Nat) := do
    if i == nowhere then return Option.none
    let p := (entryPrim d i).toNat
    let ek := d.ks[p]!
    match keyEqFast ek k with
    | some true => return some p
    | some false => findIn.go d (d.seek h i)
    | Option.none =>
      let same ← eq ek k
      let now ← (r.ref Dict).get
      let there ← if now.width == d.width && p < now.size && (d.width == 0 || (entryPrim now i).toNat == p) then (·.1) <$> sameObj (now.keyAt p.toUSize) ek else pure false
      if !there then if now.slots.isEmpty then findIn.again else findIn.moved now ek same
      else if same then return some p
      else findIn.go now (now.seek h i)
  /-- The same, for an `OrderedDict`: a key put elsewhere meanwhile (`move_to_end`) has not left the table of CPython, which goes on. -/
  partial def findIn.moved (now : Dict) (ek : Value) (same : Bool) : M (Option Nat) := do
    match ← now.placeOf h ek with
    | Option.none => findIn.again
    | some p => if same then return some p else findIn.past now (now.seek h nowhere) #[ek]
  /-- Search that leaves aside the keys compared already. -/
  partial def findIn.past (d : Dict) (i : USize) (seen : Array Value) : M (Option Nat) := do
    if i == nowhere then return Option.none
    let p := (entryPrim d i).toNat
    let ek := d.keyAt p.toUSize
    if ← seen.anyM fun x => (·.1) <$> sameObj x ek then return ← findIn.past d (d.seek h i) seen
    let same ← match keyEqFast ek k with
      | some b => pure b
      | Option.none => eq ek k
    let now ← (r.ref Dict).get
    if same then
      match ← now.placeOf h ek with
      | some p => return some p
      | Option.none => findIn.again
    else findIn.past now (now.seek h nowhere) (seen.push ek)
end
/-- Position of the key `k` in the dict of a cell. As in CPython, the search starts again when the `__eq__` of a key changed the dict under it. -/
def findIn : M (Option Nat) := do
  let d ← (r.ref Dict).get
  let i := d.findFast h k
  if i < unsure then return some i.toNat else if i == nowhere then return Option.none else findIn.go r h k eq d (d.seek h nowhere)
end

@[noinline] private def askAll (d : Dict) (n : Nm) : M (Option Value) := do d.get? n.h (mkText n.s) (← eqHook.get)
/-- The value of a name. -/
@[inline] def ask (d : Dict) (n : Nm) : M (Option Value) := do
  let i := d.findStrU n.h n.s
  if i < unsure then return some (d.valAt i) else if i == nowhere then return Option.none else d.askAll n
end Dict

@[extern c inline "({ extern size_t lp_find_str(size_t, uint64_t, size_t); lean_object* d_ = ((lean_ref_object*)#1)->m_value; lean_is_scalar(d_) ? (size_t)-1 : lp_find_str((size_t)d_, #2, (size_t)#3); })"]
private opaque strAtPrimW (d : @& U) (h : UInt64) (s : @& String) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld USize // Lists (fun _ => False) w o.state } := ⟨⟨0, w⟩, .refl _ w⟩
@[inline] private def strAtPrim (d : @& U) (h : UInt64) (s : @& String) : BaseIO USize := fun w => (strAtPrimW d h s w).1
@[noinline] private def askAt (d : U) (n : Nm) : M (Option Nat) := do Dict.findIn d n.h (mkText n.s) (← eqHook.get)
@[noinline] private def putRare (d : U) (n : Nm) (v : Value) : M Unit := do
  match ← askAt d n with
  | some i => (d.ref Dict).modify (·.setAt i v)
  | none => (d.ref Dict).modify (·.push n.h (mkText n.s) v)
/-- `endOf` (`Release.lean`): the end of a value, in the order of CPython. -/
@[extern "lp_let_go"] private opaque letGoPrimW (v : Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Unit // Lists (fun _ => False) w o.state } := ⟨⟨(), w⟩, .refl _ w⟩
@[inline] private def letGoPrim (v : Value) : BaseIO Unit := fun w => (letGoPrimW v w).1
/-- Let a value go. The caller must not hold it any more. -/
@[noinline] def letEnd (v : Value) : BaseIO Unit := do if ← orderly then letGoPrim v
theorem letEnd_lists (v : Value) (w : ST.Internal.Void IO.RealWorld) : Lists (fun _ => False) w (letEnd v w).state := by
  unfold letEnd
  show Lists _ w ((if (orderly w).val then letGoPrim v else pure ()) (orderly w).state).state
  rw [orderly_state]; split
  · exact (letGoPrimW v w).2
  · exact .refl _ w

-- The value of a name that is there, in place if nothing else has the dict, its entries or this one, and C does not look at it; else like `strAtPrim`.
@[extern c inline "({ extern void* lp_pool_[8]; extern lean_object* lp_let_go(lean_object*); extern size_t lp_find_str(size_t, uint64_t, size_t); lean_object* c_ = (lean_object*)#1; lean_object* d_ = ((lean_ref_object*)c_)->m_value; size_t r_ = (size_t)-1; \
  if (!lean_is_scalar(d_)) { r_ = lp_find_str((size_t)d_, #2, (size_t)#3); lean_object* es_ = lean_ctor_get(d_, 0); if (r_ < (size_t)-2 && !(c_->m_other & 131) && lean_is_exclusive(d_) && lean_is_exclusive(es_)) { \
      lean_object* o_ = lean_array_get_core(es_, r_); if (c_->m_other & 8) c_->m_other ^= 24; lean_inc(#4); lean_to_array(es_)->m_data[r_] = #4; if (!lean_is_scalar(o_)) { if (lean_is_exclusive(o_)) { if (__builtin_expect(lp_pool_[6] != 0, 0) && (0xB203800u >> lean_ptr_tag(o_)) & 1) lp_let_go(o_); else lean_dec_ref_cold(o_); } else lean_dec_ref(o_); } r_ = (size_t)-3; } } r_; })"]
private opaque putAtPrim (c : @& U) (h : UInt64) (s : @& String) (v : @& Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld USize // Lists (· = c) w o.state } := ⟨⟨0, w⟩, .refl _ w⟩
@[noinline] private def putAt (d : @& U) (h : UInt64) (s : @& String) (v : @& Value) : BaseIO USize := fun w => (putAtPrim d h s v w).1
-- Reads only: the content of the dict, its entries, the value of one, whose address is compared.
@[extern c inline "({ lean_object* d_ = ((lean_ref_object*)#1)->m_value; uint8_t r_ = 0; if (!lean_is_scalar(d_)) { lean_object* es_ = lean_ctor_get(d_, 0); size_t i_ = #2; \
  r_ = i_ < lean_array_size(es_) && lean_array_get_core(es_, i_) == (lean_object*)#3; } r_; })"]
private opaque hasAtPrim (d : @& U) (i : USize) (v : @& Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Bool // Lists (fun _ => False) w o.state } := ⟨⟨false, w⟩, .refl _ w⟩
/-- Is the value at the place `i` this very one already? Then nothing is written: what C keeps of the dict stays good, its version too. -/
@[inline] def hasAt (d : @& U) (i : Nat) (v : @& Value) : BaseIO Bool := fun w => (hasAtPrim d i.toUSize v w).1
def putStr (d : U) (n : Nm) (v : Value) : M Unit := do
  .withNum (putAt d n.h n.s v) fun i => do
  if i == (0 : USize) - 3 then return
  else if i < Dict.unsure then
    if ← hasAt d i.toNat v then return
    (d.ref Dict).modify (·.setAt i.toNat v)
  else if i == Dict.nowhere then (d.ref Dict).modify (·.push n.h (mkText n.s) v) else putRare d n v
/-- Take a name out; tells if it was there. -/
def dropStr (d : U) (n : Nm) : M Bool := do
  .withNum (strAtPrim d n.h n.s) fun i => do
  if i == Dict.nowhere then return false
  let some i ← if i < Dict.unsure then pure (some i.toNat) else askAt d n | return false
  let old ← if ← orderly then pure ((← (d.ref Dict).get).valAt i.toUSize) else pure .unbound
  (d.ref Dict).modify (·.eraseAt i)
  letEnd old
  return true

-- ============================================================
-- Set: CPython's table layout, so iteration order matches for ints
-- ============================================================

structure SEntry where
  h : UInt64
  k : Value
instance : Inhabited SEntry := ⟨⟨0, .unbound⟩⟩
@[inline] def SEntry.isLive (e : SEntry) : Bool := match e.k with | .unbound | .dummy => false | _ => true

structure PSet where
  tab : Array SEntry
  fill : Nat
  used : Nat
  guard : Option Guard := none
  /-- Where `pop` resumes; in a constant, the order of its items in the source (`constSet`). -/
  finger : Nat := 0

namespace PSet
def empty : PSet := ⟨Array.replicate 8 default, 0, 0, none, 0⟩
instance : Inhabited PSet := ⟨empty⟩

private partial def probeClean (tab : Array SEntry) (h : UInt64) : Nat :=
  go (h &&& mask) h
where
  mask : UInt64 := UInt64.ofNat (tab.size - 1)
  free (i : Nat) : Bool := match tab[i]!.k with | .unbound => true | _ => false
  run (i lim : Nat) : Option Nat :=
    if free i then some i else if i < lim then run (i + 1) lim else Option.none
  go (i perturb : UInt64) : Nat :=
    let j := i.toNat
    match run j (if j + 9 ≤ tab.size - 1 then j + 9 else j) with
    | some r => r
    | Option.none =>
      let p := perturb >>> 5
      go ((i * 5 + 1 + p) &&& mask) p

/-- The elements of a table, in its order, in a new one with `cap` places. -/
private def spread (old : Array SEntry) (cap : Nat) : Array SEntry := Id.run do
  let mut tab := Array.replicate cap default
  for e in old do
    match e.k with
    | .unbound | .dummy => pure ()
    | _ => tab := tab.set! (probeClean tab e.h) e
  return tab
private partial def above (n cap : Nat) : Nat := if cap ≤ n then above n (cap * 2) else cap
/-- `set_table_resize`: the smallest table with more than `minused` places. One of 8 places stays if that is the size, without marks of deleted elements. -/
private def resize (s : PSet) (minused : Nat) : PSet :=
  let cap := above minused 8
  if cap == 8 && s.tab.size == 8 && s.fill == s.used then s
  else ⟨spread s.tab cap, s.used, s.used, s.guard, s.finger⟩
/-- The same when a table is too full, or has too many of these marks. -/
private def rebuild (s : PSet) : PSet := resize s (if s.used > 50000 then s.used * 2 else s.used * 4)

/-- Bytes of the table that one more element asks for, if this one is too full for it. -/
def growth (s : @& PSet) : Nat := if (s.fill + 1) * 5 < (s.tab.size - 1) * 3 then 0 else 8 * above (if s.used ≥ 50000 then 2 * (s.used + 1) else 4 * (s.used + 1)) 8

/-- Where `k` is, as long as nothing has to be asked: twice the position, plus 1 when `k` is there; 0 if only an `__eq__` can tell, else one more. -/
partial def quick (s : PSet) (h : UInt64) (k : Value) : Nat :=
  go (h &&& mask) h 0
where
  mask : UInt64 := UInt64.ofNat (s.tab.size - 1)
  next (j p : UInt64) : UInt64 := (j * 5 + 1 + p) &&& mask
  /-- Look at place `i` of a run that ends at `lim`; `j` is where it started, `p` what remains of the hash, `free` the last mark of a deleted
  element on the way, plus 1. -/
  run (i lim : Nat) (j p : UInt64) (free : Nat) : Nat :=
    let e := s.tab[i]!
    match e.k with
    | .unbound => 2 * (if free == 0 then i else free - 1) + 1
    | .dummy => if i < lim then run (i + 1) lim j p (i + 1) else go (next j (p >>> 5)) (p >>> 5) (i + 1)
    | ek =>
      let on (_ : Unit) := if i < lim then run (i + 1) lim j p free else go (next j (p >>> 5)) (p >>> 5) free
      if e.h == h then
        match keyEqFast ek k with
        | some true => 2 * i + 2
        | some false => on ()
        | Option.none => 0
      else on ()
  go (i p : UInt64) (free : Nat) : Nat :=
    let j := i.toNat
    run j (if j + 9 ≤ s.tab.size - 1 then j + 9 else j) i p free
/-- The same search with `eq` to ask; the answer has no 1 more. What `eq` does to the set in the cell `r` counts, as in `set_lookkey`: the search goes
on in the table as it is then, or starts again if this is another one, or if the key that was compared left its place. To add an element (`add`), an
equal key is enough, whatever became of it (`set_add_entry`). -/
private partial def slow (s : PSet) (h : UInt64) (k : Value) (eq : Value → Value → M Bool) (r : Option (Cell PSet)) (add : Bool) : M Nat :=
  go s (h &&& mask s) h 0
where
  mask (s : PSet) : UInt64 := UInt64.ofNat (s.tab.size - 1)
  next (s : PSet) (j p : UInt64) : UInt64 := (j * 5 + 1 + p) &&& mask s
  run (s : PSet) (i lim : Nat) (j p : UInt64) (free : Nat) : M Nat := do
    let on (s : PSet) (free : Nat) : M Nat :=
      if i < lim then run s (i + 1) lim j p free else go s (next s j (p >>> 5)) (p >>> 5) free
    let e := s.tab[i]!
    match e.k with
    | .unbound => return 2 * (if free == 0 then i else free - 1)
    | .dummy => on s (i + 1)
    | ek =>
      if e.h != h then return ← on s free
      match keyEqFast ek k with
      | some true => return 2 * i + 1
      | some false => on s free
      | Option.none =>
        let same ← eq ek k
        if same && add then return 2 * i + 1
        let some c := r | if same then return 2 * i + 1 else on s free
        let now ← c.get
        if ← if now.tab.size != s.tab.size then pure true else (!·.1) <$> sameObj now.tab[i]!.k ek then slow now h k eq r add
        else if same then return 2 * i + 1
        else on now free
  go (s : PSet) (i p : UInt64) (free : Nat) : M Nat :=
    let j := i.toNat
    run s j (if j + 9 ≤ s.tab.size - 1 then j + 9 else j) i p free
/-- Table position of `k`, or where `set_add_entry` puts it: the last mark of a deleted element that is met before a free place, or this place. For a
set that nothing else can see, or that cannot change. -/
@[inline] def locate (s : PSet) (h : UInt64) (k : Value) (eq : Value → Value → M Bool) : M (Bool × Nat) := do
  let n := s.quick h k
  if n != 0 then return (n % 2 == 0, (n - 1) / 2)
  let n ← s.slow h k eq none false
  return (n % 2 == 1, n / 2)
/-- `locate` in the set of a cell. The position is right for the set as it is after the search. -/
@[inline] def locateIn (c : Cell PSet) (h : UInt64) (k : Value) (eq : Value → Value → M Bool) (add : Bool := false) : M (Bool × Nat) := do
  let n := (← c.get).quick h k
  if n != 0 then return (n % 2 == 0, (n - 1) / 2)
  let n ← (← c.get).slow h k eq (some c) add
  return (n % 2 == 1, n / 2)

/-- Put a new element where `locate` says. In the place of a deleted one it takes no more room. -/
def insertAt (s : PSet) (i : Nat) (h : UInt64) (k : Value) : PSet :=
  let ⟨tab, fill, used, g, fg⟩ := s
  let again := used < fill && tab[i]!.k matches .dummy
  let tab := tab.set! i ⟨h, k⟩
  if again then ⟨tab, fill, used + 1, g, fg⟩
  else if (fill + 1) * 5 < (tab.size - 1) * 3 then ⟨tab, fill + 1, used + 1, g, fg⟩
  else rebuild ⟨tab, fill + 1, used + 1, g, fg⟩

def eraseAt (s : PSet) (i : Nat) : PSet :=
  let ⟨tab, fill, used, g, fg⟩ := s
  ⟨tab.set! i ⟨0, .dummy⟩, fill, used - 1, g, fg⟩

def elems (s : PSet) : Array Value :=
  s.tab.filterMap fun e => match e.k with | .unbound | .dummy => Option.none | k => some k
def live (s : PSet) : Array SEntry := s.tab.filter SEntry.isLive
/-- `set_next`: the first element from place `i` on, after the place that follows its own. -/
partial def next? (s : PSet) (i : Nat) : Option (Nat × SEntry) :=
  if h : i < s.tab.size then if s.tab[i].isLive then some (i + 1, s.tab[i]) else next? s (i + 1) else none

/-- Make room before `n` elements are added, as `set_update_internal` does. -/
def reserve (s : PSet) (n : Nat) : PSet :=
  if (s.fill + n) * 5 ≥ (s.tab.size - 1) * 3 then resize s ((s.used + n) * 2) else s
/-- `set_merge` as far as nothing is compared: room for the elements of `o`; if there was nothing before, also these elements, in a table like that
of `o` or in the order of it. The rest is to be done when the answer is false. -/
def absorb (s o : PSet) : Bool × PSet :=
  if o.used == 0 then (true, s) else
  let ⟨tab, fill, used, g, fg⟩ := s
  let grow := (fill + o.used) * 5 ≥ (tab.size - 1) * 3
  if fill == 0 || (grow && used == 0) then
    let cap := if grow then above (o.used * 2) 8 else tab.size
    (true, ⟨if cap == o.tab.size && o.fill == o.used then o.tab else spread o.tab cap, o.used, o.used, g, fg⟩)
  else (false, reserve ⟨tab, fill, used, g, fg⟩ o.used)
/-- `set_copy`. -/
def copy (s : PSet) : PSet := (empty.absorb s).2
/-- `set_clear_internal`. -/
def clear (s : PSet) : PSet := { empty with guard := s.guard, finger := s.finger }
/-- After elements were removed: too many marks of them go away. -/
def purge (s : PSet) : PSet := if s.fill - s.used ≤ (s.tab.size - 1) / 4 then s else rebuild s
end PSet

-- ============================================================
-- Classes
-- ============================================================

structure ClassData where
  name : String
  /-- `__qualname__`, empty when it is the name. -/
  qual : String := ""
  bases : Array Value
  /-- Linearisation, starting with the class itself. -/
  mro : Array Value
  /-- `Dict` -/
  ns : U
  /-- Metaclass, `unbound` for `type`. -/
  mcls : Value
  builtin : Bool := false
  /-- Module given when it was created, for classes that are not made by a program. -/
  module : String := "builtins"
  /-- A built-in class whose attributes can be set. -/
  openT : Bool := false
  -- `clsKind` below reads these by their position among the `Bool`s: add new ones after `abstract`
  /-- Some class in the MRO defines these in Python. -/
  hasGetattribute : Bool := false
  hasSetattr : Bool := false
  /-- Some class in the MRO defines `__del__`. -/
  hasDel : Bool := false
  /-- Instances have a `__dict__`; instances can be weakly referenced. -/
  hasDict : Bool := true
  hasWeak : Bool := true
  /-- Number of slot values in an instance. -/
  nslots : Nat := 0
  /-- Names of those that this class adds, in their order. -/
  members : Array String := #[]
  /-- Built-in class giving instances their payload, and the last class adding slots. -/
  layout : Value := .unbound
  /-- Can be subclassed; can be modified. -/
  final : Bool := false
  abstract : Bool := false
  /-- A type made by C code. -/
  native : Bool := false
  /-- `Py_TPFLAGS_DISALLOW_INSTANTIATION`, or no `tp_new`: a program cannot make an instance. -/
  noNew : Bool := false
  /-- Some class in the MRO has several bases: the first `__new__` may not be the one of `tp_new` (`newOf`). -/
  mixed : Bool := false
  /-- Some class in the MRO that is not built in defines `__eq__`: `keyText` reads this, the thirteenth `Bool`. -/
  ownEq : Bool := false
  /-- A class written in Python whose instances are blocks of C: its base is a type of C, or its metaclass. -/
  inC : Bool := false
  /-- `Py_TPFLAGS_METHOD_DESCRIPTOR` of a type made by C code: `o.f(x)` is `f(o, x)`, no method is bound (`plainMethod`). -/
  methDescr : Bool := false
  /-- A `__new__` written in Python was taken away: `tp_new` stays the one that looks for it (`pyNew`). -/
  hadNew : Bool := false
  /-- Some class in the MRO has, or had, a `__getattr__`: `clsKind` reads this, the seventeenth `Bool`. -/
  hasGetattr : Bool := false
  /-- 1 for sequences and 2 for mappings, as seen by `match`. -/
  seqMap : Nat := 0
  /-- Addresses of the direct subclasses, with the key of their guard. -/
  subs : Array (USize × USize) := #[]
  /-- Version (`tp_version_tag`) of a class that C code does not see, 0 for none. -/
  vtag : Nat := 0
  guard : Option Guard := none
  /-- Native state attached by a metaclass (`ctypes`). -/
  ext : Option U := none
  /-- Reference to the type that C code knows for a class written in Python, which ends with the class (`typeC` in `Capi/Core.lean`). -/
  cref : Option Guard := none
  /-- An empty dict that has the keys of the instances, texts all: what a new instance begins with. It is a guess, never an answer: whether an instance has an attribute
  is known from its own dict (see `Dict.shapes`). It is replaced when an instance has got more of them (`learn`), and ends with the class. -/
  keys : Dict := .empty
  /-- `tp_new` where it is no attribute `__new__` of its own, so that a program finds the one of `object` or `dict`: the class, or one of its bases, makes its
  instances in its own way, and tells nobody (`regMaker`). -/
  tpNew : Value := .unbound
  /-- What `tp_dealloc` does besides, in the class and then in its bases (`regEnd`). For each instance it runs once: when the last reference is gone, after the `__del__`
  found in the class, and not while something has brought the instance back, whose next end it waits for. In a cycle all the `__del__` run first,
  in the order of `Order.lean`, then this for those that none of them brought back, just before they are emptied (`endsLater`, `collect`). No program sees it: `gc.is_finalized` and `hasattr` do not tell of it. -/
  ends : Array Value := #[]
instance : Nonempty ClassData := ⟨{ name := "", bases := #[], mro := #[], ns := Classical.choice inferInstance, mcls := .none }⟩

/-- The class `c` learns the keys of the dict `d` of an instance, if that has more of them than the class knows. Those of a dict of more than 30, or with one that is no text, or
was erased, are its own, as in CPython. `false`: they are other keys. -/
def learn (c d : U) : BaseIO Bool := do
  let t := (← (c.ref ClassData).get).keys
  let x ← (d.ref Dict).get
  if (← sameArr x.ks t.ks).1 then return true
  if x.size ≤ t.ks.size || !x.common then return false
  (c.ref ClassData).modify fun cd => { cd with keys := x.keysOnly }
  return true
/-- `putStr` for an attribute of an instance of the class `c`. -/
def putAttr (c d : U) (n : Nm) (v : Value) : M Unit := do
  -- mostly the instance gets the name that comes next in its class
  if ← (← (d.ref Dict).get).nextIs n.h n.s then return ← (d.ref Dict).modify (·.fill v)
  .withNum (putAt d n.h n.s v) fun i => do
  if i == (0 : USize) - 3 then return
  else if i == Dict.nowhere then
    (d.ref Dict).modify (·.push n.h (mkText n.s) v)
    -- it left the keys of its class, or lost one: others did the same perhaps
    if !(← learn c d) then Dict.shareIn d
  else putStr d n v

/-- Addresses of the classes that an object left since the last collection: a value was changed in place, not through its cell, and this may have been the path by which
the collector knows this class (see `Gc.loosen`). -/
initialize classLeft : Cell (Std.HashSet USize) ← mkCell {}

-- Assignment to `__class__` changes the object seen through every reference, so the class is
-- replaced inside the shared constructor object.
-- writes: `setObjClass` notes the class that is left (`classLeft`)
@[extern c inline "({ lean_object* o_ = (lean_object*)#1; lean_object* c_ = #2; if (!lean_is_st(o_)) lean_mark_mt(c_); lean_object* old_ = lean_ctor_get(o_, 0); lean_ctor_set(o_, 0, c_); lean_dec(old_); lean_box(0); })"]
private opaque setClsPrim (v : @& Value) (c : Value) : BaseIO Unit
-- A copy of a one-field constructor with room for three.
@[extern c inline "({ lean_object* m_ = #1; lean_object* o_ = lean_alloc_ctor_memory(sizeof(lean_ctor_object) + 3 * sizeof(void*)); lean_set_st_header(o_, lean_ptr_tag(m_), 1); lean_object* r_ = lean_ctor_get(m_, 0); lean_inc(r_); lean_ctor_set(o_, 0, r_); lean_dec(m_); o_; })"]
private opaque roomyPrim (v : Value) : BaseIO Value
-- writes: the dictionary stays and a class is added: no path is cut
@[extern c inline "({ lean_object* o_ = (lean_object*)#1; lean_object* c_ = #3; uint8_t ok_ = lean_small_object_size(o_) >= sizeof(lean_ctor_object) + 3 * sizeof(void*); if (ok_) { if (!lean_is_st(o_)) lean_mark_mt(c_); lean_object* r_ = lean_ctor_get(o_, 0); o_->m_other = 3; o_->m_tag = lean_ptr_tag((lean_object*)#2); lean_ctor_set(o_, 1, r_); lean_ctor_set(o_, 0, c_); lean_ctor_set(o_, 2, #4); } else lean_dec(c_); ok_; })"]
private opaque becomePrim (v like : @& Value) (c p : Value) : BaseIO Bool

/-- Change the class of `.obj c d p`. -/
@[noinline] def setObjClass (v c : Value) : BaseIO Unit := do
  if let .obj (.cls r) _ _ := v then classLeft.modify (·.insert r.raw)
  setClsPrim v c
/-- The module with dictionary `r`, whose `__class__` can be assigned. -/
@[noinline] def mkModule (r : U) : BaseIO Value := roomyPrim (.module r)
/-- Turn a module into an instance of a module subclass; false if `mkModule` did not make it. -/
@[noinline] def moduleToObj (v c : Value) : BaseIO Bool := do
  match v with
  | .module r => becomePrim v (.obj c r .none) c .unbound
  | _ => return false

@[inline] def Value.prim : Value → Value
  | v@(.obj _ _ .unbound) => v
  | v@(.obj _ _ (.owned _ p)) => match p with | .unbound => v | p => p
  | .obj _ _ p => p
  | v => v

/-- Address of the value itself, which identifies those that are no handle of something. -/
@[extern c inline "((size_t)#1)"] opaque Value.raw (v : @& Value) : BaseIO USize

/-- Handle identifying a heap object, for `is` and `id()`. -/
@[inline] def Value.handle? : Value → Option U
  | .list r | .dict r | .set r | .fset r | .bytearray r | .cls r | .obj _ r _ | .func r
  | .mview r | .bi _ _ r | .iter _ r | .gen _ r | .module r | .cell r | .desc _ r => some r
  | _ => Option.none

def Value.addr (v : Value) : USize := match v.handle? with | some u => u.addr | _ => 0

/-- One object for all its uses in CPython: an integer from -5 to 256, a text of one character up to U+00FF or of none. -/
@[inline] def oneInt (n : Int) : Bool := -5 ≤ n && n ≤ 256
@[inline] def oneText (s : String) : Bool := s.utf8ByteSize ≤ 2 && (s.utf8ByteSize < 2 || s.length == 1 && s.front.toNat < 256)

/-- A new number, where the compiler would find that the one there is as good. -/
@[noinline] def freshInt (n : Int) : Value := .int n
@[noinline] def freshFloat (f : Float) : Value := .float f

/-- What two references to one object have in common: they are the same value, or have the same cell. -/
def OneObject (a b : Value) : Prop := a = b ∨ ∃ u, a.handle? = some u ∧ b.handle? = some u

private abbrev Same (a b : Value) := BaseIO { r : Bool // r = true → OneObject a b }
@[inline] private def isEqual {α : Type} [DecidableEq α] (f : α → Value) (one : α → Bool) (x y : α) : Same (f x) (f y) :=
  return if h : one x = true ∧ x = y then ⟨true, fun _ => .inl (congrArg f h.2)⟩ else ⟨false, nofun⟩
@[inline] private def isBlock {α : Type} [DecidableEq α] (f : α → Value) (one : α → Bool) (x y : α) (same : BaseIO { r : Bool // r = true → x = y }) : Same (f x) (f y) := do
  let ⟨r, h⟩ ← same
  if r then return ⟨r, fun t => .inl (congrArg f (h t))⟩ else isEqual f one x y
@[inline] private def isCell {a b : Value} (x y : @& U) (hx : a.handle? = some x) (hy : b.handle? = some y) : Same a b := do
  let ⟨r, h⟩ ← sameCell x y
  return ⟨r, fun t => .inr ⟨x, hx, h.1 t ▸ hy⟩⟩

/-- The values of which there is one object each: `None`, `...`, `NotImplemented`, `True`, `False` and two marks. -/
def Value.IsConst : Value → Prop
  | .none | .ellipsis | .notImpl | .unbound | .dummy | .bool _ => True
  | _ => False
/-- Two such values that are equal are one object: the code says so itself, so that nothing has to be believed of the answers of C (`Kernel.is_const`). -/
@[noinline] private def isConst (a b : @& Value) : Same a b :=
  match a, b with
  | .none, .none | .ellipsis, .ellipsis | .notImpl, .notImpl | .unbound, .unbound | .dummy, .dummy => return ⟨true, fun _ => .inl rfl⟩
  | .bool x, .bool y => isEqual .bool (fun _ => true) x y
  | _, _ => return ⟨false, nofun⟩

/-- `Value.is` where the two are not one block, and no constant. The attributes of an object, or of a module, have its cell and are another object. -/
@[noinline] private def isOther (a b : @& Value) : Same a b :=
  match a, b with
  | .text x, .text y => isBlock .text (fun t => oneText t.1) x y (do let ⟨r, h⟩ ← sameStr x.1 y.1; return ⟨r, fun t => Subtype.ext (h t)⟩)
  | .wide x, .wide y => isBlock .wide (fun _ => false) x y (sameStr x y)
  | .int x, .int y => isEqual .int oneInt x y
  | .bool x, .bool y => isEqual .bool (fun _ => true) x y
  | .tuple x, .tuple y => do
    let ⟨r, h⟩ ← sameArr x y
    if r then return ⟨r, fun t => .inl (congrArg Value.tuple (h t))⟩
    return if h : x.size = 0 ∧ y.size = 0 then ⟨true, fun _ => .inl (congrArg Value.tuple (by rw [Array.eq_empty_of_size_eq_zero h.1, Array.eq_empty_of_size_eq_zero h.2]))⟩ else ⟨false, nofun⟩
  | .bytes x, .bytes y => isBlock .bytes (·.size ≤ 1) x y (sameBytes x y)
  | .obj _ x _, .obj _ y _ | .list x, .list y | .dict x, .dict y | .set x, .set y | .fset x, .fset y | .bytearray x, .bytearray y | .cls x, .cls y
  | .func x, .func y | .mview x, .mview y | .bi _ _ x, .bi _ _ y | .iter _ x, .iter _ y | .gen _ x, .gen _ y | .module x, .module y | .cell x, .cell y
  | .desc _ x, .desc _ y => isCell x y rfl rfl
  | a, b => isConst a b

@[extern c inline "((uint8_t)(lean_is_scalar(#1) || lean_is_scalar(#2)))"] private opaque anyConst (a b : @& Value) : BaseIO { r : Bool // r = true → a.IsConst ∨ b.IsConst } := pure ⟨false, nofun⟩
/-- `a is b`: one object? An action, since equal values may be two objects. What is known of the answer: one object has one value, or one cell. What is not:
that a value that is passed on stays the same object. That is for the compiler of Lean to keep, and for `tests/conformance/identity_*.py` to tell. -/
@[inline] def Value.isSame (a b : @& Value) : BaseIO { r : Bool // r = true → OneObject a b } := do
  let ⟨r, h⟩ ← sameObj a b
  if r then return ⟨r, fun t => .inl (h t)⟩
  -- `None`, `...`, `NotImplemented` and the marks are no blocks
  let ⟨c, _⟩ ← anyConst a b
  if c then return ← isConst a b
  isOther a b
@[inline] def Value.is (a b : @& Value) : BaseIO Bool := return (← a.isSame b).1
/-- **A constant is itself**, `None is None` and `True is True`: yes, in every world, whatever C answers of addresses. -/
theorem Value.is_const {v : Value} (c : v.IsConst) (w : ST.Internal.Void IO.RealWorld) : (v.is v w).val = true := by
  have const (w) : (isConst v v w).val.1 = true := by
    unfold isConst; cases v <;> first | exact c.elim | rfl | (unfold isEqual; simp; rfl)
  have other (w) : (isOther v v w).val.1 = true := by
    unfold isOther; cases v <;> first | exact c.elim | exact const w | (unfold isEqual; simp; rfl)
  have bind {α β} (x : BaseIO α) (f : α → BaseIO β) (w) : (x >>= f) w = f (x w).val (x w).state := rfl
  unfold Value.is Value.isSame
  rw [bind, bind]
  rcases (sameObj v v w).val with ⟨_ | _, _⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, bind]
    rcases (anyConst v v _).val with ⟨_ | _, _⟩
    · exact other _
    · exact const _
  · rfl
/-- **What is known by a cell alone is itself**: a function, a built-in one, a class, an object, a list… In every world. A number, a text or a tuple is not always: it may be made again, at another place. -/
theorem Value.is_handle {v : Value} {u : U} (h : v.handle? = some u) (w : ST.Internal.Void IO.RealWorld) : (v.is v w).val = true := by
  have no : ¬v.IsConst := by cases v <;> simp [Value.handle?, Value.IsConst] at h ⊢
  have cell {a b : Value} (x : U) (hx : a.handle? = some x) (hy : b.handle? = some x) (w) : (isCell x x hx hy w).val.1 = true := by
    show (sameCell x x w).val.1 = true
    exact (sameCell x x w).val.2.2 rfl
  have other (w) : (isOther v v w).val.1 = true := by
    unfold isOther; cases v <;> first | exact cell _ _ _ _ | simp [Value.handle?] at h
  have bind {α β} (x : BaseIO α) (f : α → BaseIO β) (w) : (x >>= f) w = f (x w).val (x w).state := rfl
  unfold Value.is Value.isSame
  rw [bind, bind]
  rcases (sameObj v v w).val with ⟨_ | _, _⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, bind]
    rcases (anyConst v v _).val with ⟨_ | _, n⟩
    · exact other _
    · exact absurd (n rfl) (by simp [no])
  · rfl
/-- Is it one of these objects? -/
def Value.isIn (v : @& Value) (a : @& Array Value) : BaseIO Bool := a.anyM (·.is v)
/-- The place of this object among others. -/
def Value.placeIn (v : @& Value) (a : @& Array Value) : BaseIO (Option Nat) := do
  for h : i in [0:a.size] do if ← a[i].is v then return some i
  return Option.none

-- ============================================================
-- Payloads
-- ============================================================

structure PropData where
  get : Value := .none
  set : Value := .none
  del : Value := .none
  doc : Value := .none
  /-- The docstring comes from the getter. -/
  getDoc : Bool := false
  name : Value := .none
instance : Inhabited PropData := ⟨{}⟩

structure ExcData where
  args : Array Value := #[]
  cause : Value := .none
  context : Value := .none
  suppress : Bool := false
  tb : Value := .none
  /-- Native attributes such as `errno`. -/
  fields : Dict := Dict.empty
instance : Inhabited ExcData := ⟨{}⟩

structure WeakData where
  /-- Weakly held object: its variant, address and strongly held companions; `unbound` once dead. -/
  kind : Nat := 0
  addr : USize := 0
  cls : Value := .none
  prim : Value := .unbound
  /-- Address of the owner guard in the payload, if any. -/
  own : USize := 0
  /-- Address of the native state of an object with an owner, which must not be held: it may refer to the object. -/
  state : USize := 0
  alive : Bool := false
  /-- What is called when the object is gone, for a reference that stands in a block of C. The others have it in their first slot (`called`), so that it
  goes with them: this state stays in `weakTab` for some time after. -/
  callback : Value := .none
  called : Bool := false
  /-- Address of the reference object's own cell, and its class. -/
  self : USize := 0
  selfCls : Value := .none
  /-- Address of its block, if its class is made by C. -/
  selfNative : USize := 0
  key : USize := 0
  hash : Option UInt64 := none
  /-- A plain `ref` (1) or proxy (2) without callback, shared by all who ask for one. -/
  basic : Nat := 0
  /-- Address of the object when it is one of C, whose proxies come and go. -/
  native : USize := 0
  /-- Another weak reference is made to this one, and has its address. -/
  watched : Bool := false
instance : Inhabited WeakData := ⟨{}⟩

structure DescData where
  name : String
  /-- Class it belongs to. -/
  owner : Value
  get : Value → M Value := fun _ => pure .none
  /-- `unbound` deletes. -/
  set : Option (Value → Value → M Unit) := none
  doc : Value := .none
  /-- Of a name in `__slots__` (`mkMember`): its place in `Dict.slots`, plus 1. Read by `attrPrim` and `slotPutPrim`, as the field 5. -/
  slot : Nat := 0
  /-- Address of the `PyMemberDef` or `PyGetSetDef` of C. -/
  cdef : USize := 0
instance : Inhabited DescData := ⟨{ name := "", owner := .none }⟩

/-- Native function. -/
structure NFn where
  fn : Fn
  /-- Class of a method, or module name of a function. -/
  owner : Value := .none
  doc : Value := .unbound
  guard : Option Guard := none
  /-- Of functions of extension modules: `__text_signature__`, first argument, address of the `PyMethodDef`. -/
  sig : Value := .unbound
  self : Value := .unbound
  /-- The same for a call with one argument, or two, and nothing else: no array is made. -/
  one : Option (Value → M Value) := none
  two : Option (Value → Value → M Value) := none
  cdef : USize := 0
  /-- The `__new__` of an exception that only keeps its arguments. -/
  keeps : Bool := false
instance : Inhabited NFn := ⟨{ fn := fun _ _ => pure .none }⟩

-- Accesses made for nearly every name, attribute and variable of a program: they read the structures above
-- in place, without counting references to what is only passed through. The numbers of constructors
-- and fields they rely on are checked here.
example : (Value.lit "").ctorIdx = 7 := rfl
example : (Value.int 0).ctorIdx = 4 := rfl
example : (Value.obj .none (Classical.choice inferInstance) .none).ctorIdx = 21 := rfl
example : (Value.cls (Classical.choice inferInstance)).ctorIdx = 20 := rfl
example : (Value.cell (Classical.choice inferInstance)).ctorIdx = 25 := rfl
example : Value.unbound.ctorIdx = 0 := rfl
example : Value.none.ctorIdx = 2 := rfl
example : (Value.desc true (Classical.choice inferInstance)).ctorIdx = 34 := rfl
example : Value.dummy.ctorIdx = 1 := rfl
example : (Value.owned (Classical.choice inferInstance) .none).ctorIdx = 36 := rfl
example : (Value.wide "").ctorIdx = 40 := rfl

-- `w_`: for a hash, the place where a name was last found. It is only where to look first: the key there says whether it is the one. The same in `findStrPrim` and `attrPrim`, for tables of 64
-- slots at most: in a large one, two reads cost as much as the search.
@[extern c inline "({ lean_object* d_ = ((lean_ref_object*)#1)->m_value; uint64_t h_ = #2; lean_object* S_ = (lean_object*)#3; lean_object* v_ = lean_box(0); if (!lean_is_scalar(d_)) { lean_object* es_ = lean_ctor_get(d_, 0); lean_object* ix_ = lean_ctor_get(d_, 1); const uint64_t* hs_ = (const uint64_t*)lean_sarray_cptr(ix_); size_t n_ = *hs_++; const uint32_t* tb_ = (const uint32_t*)hs_; hs_ += n_ / 2; lean_object* ks_ = lean_ctor_get(d_, 6); size_t m_ = n_ - 1, i_ = n_ ? (size_t)((((h_ ^ (h_ >> 32)) * 0x9E3779B97F4A7C15ull) >> 32) & m_) : 0, l_ = lean_array_size(es_); static uint16_t w_[4096]; size_t j_ = w_[h_ & 4095]; if (j_ < l_) { lean_object* k_ = lean_array_get_core(ks_, j_); if (!lean_is_scalar(k_) && lean_ptr_tag(k_) == 7 && lean_ctor_get(k_, 0) == S_ && lean_array_get_core(es_, j_) != lean_box(0)) { v_ = lean_array_get_core(es_, j_); } } if (v_ == lean_box(0)) for (;;) { size_t p_; if (n_) { p_ = tb_[i_]; if (!p_) break; p_--; i_ = (i_ + 1) & m_; } else { if (i_ >= l_) break; p_ = i_++; } if (hs_[p_] != h_ || p_ >= l_ || lean_array_get_core(es_, p_) == lean_box(0)) continue; lean_object* k_ = lean_array_get_core(ks_, p_); if (lean_is_scalar(k_)) continue; if (lean_ptr_tag(k_) != 7) { extern size_t lp_find_odd(size_t, uint64_t, size_t); [[clang::noinline]] p_ = lp_find_odd((size_t)d_, h_, (size_t)S_); if (p_ == (size_t)-2) v_ = lean_box(1); else if (p_ != (size_t)-1) v_ = lean_array_get_core(es_, p_); break; } if (lean_string_eq(lean_ctor_get(k_, 0), S_)) { v_ = lean_array_get_core(es_, p_); if (p_ < 65536) w_[h_ & 4095] = (uint16_t)p_; break; } } } lean_inc(v_); v_; })"]
private opaque dictStrPrim (d : @& U) (h : UInt64) (s : @& String) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Value // Still w o.state } := ⟨⟨.unbound, w⟩, .refl w⟩
/-- Value of string key `s`, with hash `h`, in a `Dict`; `unbound` if there is none; `dummy` if a key must be asked (`askStr`). -/
@[noinline] def dictStr (d : @& U) (h : UInt64) (s : @& String) : BaseIO Value := fun w => (dictStrPrim d h s w).1
theorem dictStr_still (d : U) (h : UInt64) (s : String) (w : ST.Internal.Void IO.RealWorld) : Still w (dictStr d h s w).state := (dictStrPrim d h s w).2
@[noinline] private def askRare (d : U) (n : Nm) : M Value := do
  match ← askAt d n with
  | some i => return (← (d.ref Dict).get).valAt i.toUSize
  | none => return .unbound
/-- The value of a name in the dict of a cell; `unbound` if there is none. -/
def askStr (d : U) (n : Nm) : M Value := do
  match ← dictStr d n.h n.s with
  | .dummy => askRare d n
  | v => return v
/-- Which of 32 names at most may be keys: a bit for each, by their hashes, eight bytes each in `hs`, whose last six bits make the set `few`. All bits if a key
may say itself what it is equal to. This costs less than two searches for a small dict. -/
@[extern c inline "({ lean_object* d_ = ((lean_ref_object*)#1)->m_value; const uint64_t* t_ = (const uint64_t*)lean_sarray_cptr(#2); size_t m_ = lean_sarray_size(#2) / 8; uint64_t w_ = #3; uint32_t r_ = 0; \
  if (!lean_is_scalar(d_)) { lean_object* es_ = lean_ctor_get(d_, 0); lean_object* ks_ = lean_ctor_get(d_, 6); lean_object* ix_ = lean_ctor_get(d_, 1); const uint64_t* hs_ = (const uint64_t*)lean_sarray_cptr(ix_); size_t n_ = *hs_++; const uint32_t* tb_ = (const uint32_t*)hs_; hs_ += n_ / 2; size_t l_ = lean_array_size(es_); for (size_t i_ = 0; i_ < l_; i_++) { if (lean_array_get_core(es_, i_) == lean_box(0)) continue; \
    lean_object* k_ = lean_array_get_core(ks_, i_); if (lean_is_scalar(k_)) continue; if (lean_ptr_tag(k_) != 7) { r_ = 0xFFFFFFFF; break; } uint64_t h_ = hs_[i_]; if (!(w_ >> (h_ & 63) & 1)) continue; \
    for (size_t j_ = 0; j_ < m_; j_++) if (t_[j_] == h_) r_ |= (uint32_t)1 << j_; } } r_; })"]
private opaque whichPrim (d : @& U) (hs : @& ByteArray) (few : UInt64) : BaseIO UInt32
@[noinline] def whichNames (d : @& U) (hs : @& ByteArray) (few : UInt64) : BaseIO UInt32 := whichPrim d hs few
def nameHashes (l : Array String) : ByteArray × UInt64 :=
  l.foldl (fun (b, w) s => let h := hashStr s; ((List.range 8).foldl (fun b i => b.push (h >>> (8 * i).toUInt64).toUInt8) b, w ||| (1 <<< (h &&& 63)))) (.empty, 0)

@[inline] def hasStr (d : U) (n : Nm) : M Bool := do return !((← askStr d n) matches .unbound)

@[extern c inline "({ lean_object* mro_ = lean_ctor_get(((lean_ref_object*)#1)->m_value, 3); size_t n_ = lean_array_size(mro_); uint8_t r_ = 0; \
  for (size_t i_ = 0; 2 * i_ < n_ && !r_; i_++) { lean_object* c_ = lean_array_cptr(mro_)[i_]; lean_object* e_ = lean_array_cptr(mro_)[n_ - 1 - i_]; \
    r_ = (!lean_is_scalar(c_) && lean_ctor_get(c_, 0) == #2) || (!lean_is_scalar(e_) && lean_ctor_get(e_, 0) == #2); } r_; })"]
private opaque inMroPrim (c d : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Bool // o.state = w } := ⟨⟨false, w⟩, rfl⟩
/-- Is the class `d` in the MRO of the class `c`? It is looked for from both ends: the class that has the slots of the others is often one of the last. -/
@[noinline] def inMro (c d : @& U) : BaseIO Bool := fun w => (inMroPrim c d w).1
/-- It reads the record of `c`, and compares addresses of cells with that of `d`: the world stays. -/
theorem inMro_state (c d : U) (w : ST.Internal.Void IO.RealWorld) : (inMro c d w).state = w := (inMroPrim c d w).2

@[extern c inline "({ lean_object* a_ = ((lean_ref_object*)#1)->m_value; size_t i_ = lean_unbox(#2); lean_object* v_ = lean_box(0); if (i_ < lean_array_size(a_)) { v_ = lean_array_get_core(a_, i_); if (!lean_is_scalar(v_) && lean_ptr_tag(v_) == 25) v_ = ((lean_ref_object*)lean_ctor_get(v_, 0))->m_value; } lean_inc(v_); v_; })"]
private opaque slotReadPrim (c : @& U) (i : @& Nat) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Value // o.state = w } := ⟨⟨.unbound, w⟩, rfl⟩
/-- What stands in the slot: in the array that the cell holds, or in the cell of a variable that is captured. Two reads, nothing else: the world stays. -/
@[inline] def slotGetPrim (c : @& U) (i : @& Nat) : BaseIO Value := fun w => (slotReadPrim c i w).1
theorem slotGet_state (c : U) (i : Nat) (w : ST.Internal.Void IO.RealWorld) : (slotGetPrim c i w).state = w := (slotReadPrim c i w).2
/-- Element of an `Array Value`; for a closure cell, what it holds. -/
@[noinline] def slotGet (c : @& U) (i : @& Nat) : BaseIO Value := slotGetPrim c i

-- writes: the slots of frames and the variables of closures are never anchored; C code may know a variable of a closure (2)
@[extern c inline "({ extern void* lp_pool_[8]; extern lean_object* lp_let_go(lean_object*); lean_ref_object* r_ = (lean_ref_object*)#1; size_t i_ = lean_unbox(#2); lean_object* v_ = #3; if (i_ < lean_array_size(r_->m_value)) { lean_object* o_ = lean_array_get_core(r_->m_value, i_); if (!lean_is_scalar(o_) && lean_ptr_tag(o_) == 25) { lean_ref_object* t_ = (lean_ref_object*)lean_ctor_get(o_, 0); if (__builtin_expect(((lean_object*)t_)->m_other & 2, 0)) { extern lean_object* lp_lent_out(size_t); lp_lent_out((size_t)t_); } o_ = t_->m_value; t_->m_value = v_; } else { if (!lean_is_exclusive(r_->m_value)) { r_->m_value = lean_ensure_exclusive_array(r_->m_value); } o_ = lean_array_get_core(r_->m_value, i_); lean_to_array(r_->m_value)->m_data[i_] = v_; } v_ = o_; } if (!lean_is_scalar(v_)) { if (lean_is_exclusive(v_) && lean_ptr_tag(v_) == 4 && lean_is_scalar(lean_ctor_get(v_, 0))) lean_free_object(v_); else if (lean_is_exclusive(v_)) { if (__builtin_expect(lp_pool_[6] != 0, 0) && (0xB203800u >> lean_ptr_tag(v_)) & 1) lp_let_go(v_); else lean_dec_ref_cold(v_); } else lean_dec_ref(v_); } lean_box(0); })"]
private opaque slotSetPrim (c : @& U) (i : @& Nat) (v : Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Unit // Lists (fun d => d = c ∨ (content (Array Value) c w)[i]? = some (.cell d)) w o.state } := ⟨⟨(), w⟩, .refl _ w⟩
-- writes: a number
@[extern c inline "({ lean_object* a_ = ((lean_ref_object*)#1)->m_value; size_t i_ = lean_unbox(#2); lean_object* n_ = #3; uint8_t r_ = 0; if (i_ < lean_array_size(a_) && lean_is_scalar(n_)) { lean_object* v_ = lean_array_get_core(a_, i_); \
  if (!lean_is_scalar(v_) && lean_is_exclusive(v_) && lean_is_exclusive(a_) && lean_ptr_tag(v_) == 4 && lean_is_scalar(lean_ctor_get(v_, 0))) { lean_ctor_set(v_, 0, n_); r_ = 1; } } r_; })"]
private opaque slotIntPrimW (c : @& U) (i : @& Nat) (n : @& Int) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Bool // Lists (· = c) w o.state } := ⟨⟨false, w⟩, .refl _ w⟩
@[inline] def slotIntPrim (c : @& U) (i : @& Nat) (n : @& Int) : BaseIO Bool := fun w => (slotIntPrimW c i n w).1
/-- Change what `slotGet` reads. -/
@[noinline] def slotSet (c : @& U) (i : @& Nat) (v : Value) : BaseIO Unit := fun w => (slotSetPrim c i v w).1

example : (Value.func (Classical.choice inferInstance)).ctorIdx = 22 := rfl
example : (Value.bi "" 0 (Classical.choice inferInstance)).ctorIdx = 23 := rfl
example : (Value.mview (Classical.choice inferInstance)).ctorIdx = 17 := rfl
example : (Value.bool true).ctorIdx = 3 := rfl

-- Where a name is found along the MRO of a class, or that it is nowhere, is remembered in a table of C, as CPython does (`_PyType_Lookup`): the cell of the dict
-- that has it, the place in there and the key. The value is read again each time, as it may be set without a word to anybody. Nothing in the table is owned: the cell
-- of the dict lives as long as the class it was found for lives and has the same MRO, and a line is right as long as no name is added to a class before that place.
-- `Dict.push` calls `clsGrew` for the dicts of classes, and so does, before anything else runs, whoever makes a class, sets an MRO or gives a class another dict;
-- nothing that was remembered counts after that. The array of the MRO is compared all the same: a line that outlives its class would read freed memory.
-- Operations: 0 what an instance has in its own dictionary, or in a slot, 1 a function of its class, 2 what a class has, 3 what it has after the class at the address `d`, 4 `clsGrew`,
-- 5 tell `classSought` of each search that the table does not answer (`d` 1) or not (0).
-- When a key must be asked (`Dict.unsure`), 0 and 1 find nothing, 2 asks, and 3 answers `dummy`.
@[extern c inline "({ typedef struct { lean_object *c_, *m_, *s_, *k_, *n_; size_t d_; uint64_t h_; uint32_t e_, p_; } mro_line_; static mro_line_ tab_[4096] __attribute__((aligned(64))); static uint32_t epoch_ = 1; static uint8_t ask_ = 0; \
  lean_object* o_ = (lean_object*)#2; size_t after_ = #3; uint64_t h_ = #4; lean_object* S_ = (lean_object*)#5; uint8_t op_ = #6; lean_object* v_ = lean_box(0); lean_object* cell_ = 0; \
  if (op_ >= 2) { if (op_ < 4) cell_ = o_; else if (op_ == 5) ask_ = (uint8_t)after_; else if (!++epoch_) { for (int i_ = 0; i_ < 4096; i_++) tab_[i_].c_ = 0; epoch_ = 1; } } \
  else { lean_object* cl_ = !lean_is_scalar(o_) && lean_ptr_tag(o_) == 21 ? lean_ctor_get(o_, 0) : lean_box(0); if (!lean_is_scalar(cl_) && lean_ptr_tag(cl_) == 20) cell_ = lean_ctor_get(cl_, 0); } \
  if (cell_) { lean_object* cd_ = ((lean_ref_object*)cell_)->m_value; uint8_t* f_ = (uint8_t*)(lean_ctor_obj_cptr(cd_) + lean_ctor_num_objs(cd_)); if (op_ >= 2 || !f_[2]) { \
  lean_object* mro_ = lean_ctor_get(cd_, 3); lean_object* a_ = 0; \
  mro_line_* t_ = &tab_[(((size_t)cell_ >> 4) * 37 ^ (after_ >> 3) ^ h_) & 4095]; int known_ = 0; \
  if (t_->c_ == cell_ && t_->h_ == h_ && t_->e_ == epoch_ && t_->m_ == mro_ && t_->d_ == after_) { \
    if (!t_->s_) known_ = t_->p_ == (uint32_t)lean_string_size(S_); else { \
      lean_object* ns_ = ((lean_ref_object*)t_->s_)->m_value; lean_object* es_ = lean_is_scalar(ns_) ? 0 : lean_ctor_get(ns_, 0); \
      if (es_ && t_->p_ < lean_array_size(es_)) { lean_object* e_ = lean_array_get_core(es_, t_->p_); if (e_ != lean_box(0) && lean_array_get_core(lean_ctor_get(ns_, 6), t_->p_) == t_->k_) { \
        if (t_->n_ != S_ && lean_string_eq(lean_ctor_get(t_->k_, 0), S_)) t_->n_ = S_; if (t_->n_ == S_) { a_ = e_; known_ = 1; } } } } } \
  if (!known_) { if (__builtin_expect(ask_, 0)) { extern lean_object* lp_class_sought(lean_object*); lean_inc(cell_); lp_class_sought(cell_); \
    cd_ = ((lean_ref_object*)cell_)->m_value; f_ = (uint8_t*)(lean_ctor_obj_cptr(cd_) + lean_ctor_num_objs(cd_)); mro_ = lean_ctor_get(cd_, 3); } \
  size_t c_ = lean_array_size(mro_); lean_object *at_ = 0, *key_ = 0; uint32_t pos_ = (uint32_t)lean_string_size(S_); int in_ = !after_; int plain_ = 1; \
  for (size_t j_ = 0; j_ < c_ && !a_; j_++) { lean_object* t_ = lean_array_get_core(mro_, j_); if (lean_is_scalar(t_) || lean_ptr_tag(t_) != 20) continue; if (!in_) { in_ = (size_t)lean_ctor_get(t_, 0) == after_; continue; } \
  lean_object* u_ = lean_ctor_get(((lean_ref_object*)lean_ctor_get(t_, 0))->m_value, 4); lean_object* d_ = ((lean_ref_object*)u_)->m_value; if (lean_is_scalar(d_)) { plain_ = 0; continue; } lean_object* es_ = lean_ctor_get(d_, 0); lean_object* ix_ = lean_ctor_get(d_, 1); const uint64_t* hs_ = (const uint64_t*)lean_sarray_cptr(ix_); size_t n_ = *hs_++; const uint32_t* tb_ = (const uint32_t*)hs_; hs_ += n_ / 2; lean_object* ks_ = lean_ctor_get(d_, 6); size_t m_ = n_ - 1, i_ = n_ ? (size_t)((((h_ ^ (h_ >> 32)) * 0x9E3779B97F4A7C15ull) >> 32) & m_) : 0, l_ = lean_array_size(es_); \
  for (;;) { size_t p_; if (n_) { p_ = tb_[i_]; if (!p_) break; p_--; i_ = (i_ + 1) & m_; } else { if (i_ >= l_) break; p_ = i_++; } \
    if (hs_[p_] != h_ || p_ >= l_ || lean_array_get_core(es_, p_) == lean_box(0)) continue; lean_object* k_ = lean_array_get_core(ks_, p_); if (lean_is_scalar(k_)) continue; \
    if (lean_ptr_tag(k_) != 7) { extern size_t lp_find_odd(size_t, uint64_t, size_t); plain_ = 0; [[clang::noinline]] p_ = lp_find_odd((size_t)d_, h_, (size_t)S_); \
      if (p_ == (size_t)-2) { if (op_ >= 2) v_ = lean_box(1); goto odd_; } \
      if (p_ != (size_t)-1) a_ = lean_array_get_core(es_, p_); break; } \
    if (lean_ctor_get(k_, 0) == S_ || lean_string_eq(lean_ctor_get(k_, 0), S_)) { a_ = lean_array_get_core(es_, p_); at_ = u_; key_ = k_; pos_ = (uint32_t)p_; break; } } } \
  if (plain_) { t_->c_ = cell_; t_->m_ = mro_; t_->s_ = at_; t_->k_ = key_; t_->n_ = S_; t_->d_ = after_; t_->h_ = h_; t_->e_ = epoch_; t_->p_ = pos_; } } \
  if (op_ >= 2) { if (a_) v_ = a_; } else if (!op_ && a_ && !lean_is_scalar(a_) && lean_ptr_tag(a_) == 34) { \
  lean_object* q_ = ((lean_ref_object*)lean_ctor_get(a_, 0))->m_value; size_t i_ = lean_unbox(lean_ctor_get(q_, 5)); lean_object* pr_ = lean_ctor_get(o_, 2); \
  if (i_ && (lean_is_scalar(pr_) || lean_ptr_tag(pr_) != 36)) { lean_object* w_ = lean_ctor_get(q_, 1); int y_ = !lean_is_scalar(w_) && lean_ptr_tag(w_) == 20; if (y_ && lean_ctor_get(w_, 0) != cell_) { y_ = 0; \
    lean_object* mr_ = lean_ctor_get(((lean_ref_object*)cell_)->m_value, 3); for (size_t j_ = lean_array_size(mr_); j_-- > 0 && !y_;) { lean_object* t_ = lean_array_get_core(mr_, j_); y_ = !lean_is_scalar(t_) && lean_ctor_get(t_, 0) == lean_ctor_get(w_, 0); } } \
  if (y_) { lean_object* d_ = ((lean_ref_object*)lean_ctor_get(o_, 1))->m_value; if (!lean_is_scalar(d_)) { lean_object* sl_ = lean_ctor_get(d_, 3); if (i_ <= lean_array_size(sl_)) v_ = lean_array_get_core(sl_, i_ - 1); } } } } else { \
  int fn_ = a_ && !lean_is_scalar(a_) && (lean_ptr_tag(a_) == 22 || (lean_ptr_tag(a_) == 23 && (lean_ctor_get(a_, 1) == lean_box(1) || lean_ctor_get(a_, 1) == lean_box(2)))); \
  if (op_ ? fn_ : (!a_ || lean_is_scalar(a_) || fn_ || lean_ptr_tag(a_) <= 17)) { lean_object* w_ = 0; int ok_ = 1; \
  if (f_[5]) { lean_object* d_ = ((lean_ref_object*)lean_ctor_get(o_, 1))->m_value; if (!lean_is_scalar(lean_ctor_get(d_, 4))) ok_ = 0; else { lean_object* es_ = lean_ctor_get(d_, 0); lean_object* ix_ = lean_ctor_get(d_, 1); const uint64_t* hs_ = (const uint64_t*)lean_sarray_cptr(ix_); size_t n_ = *hs_++; const uint32_t* tb_ = (const uint32_t*)hs_; hs_ += n_ / 2; lean_object* ks_ = lean_ctor_get(d_, 6); size_t m_ = n_ - 1, i_ = n_ ? (size_t)((((h_ ^ (h_ >> 32)) * 0x9E3779B97F4A7C15ull) >> 32) & m_) : 0, l_ = lean_array_size(es_); static uint8_t own_[4096]; size_t j_ = n_ > 64 ? l_ : own_[t_ - tab_]; if (j_ < l_) { lean_object* k_ = lean_array_get_core(ks_, j_); if (!lean_is_scalar(k_) && lean_ptr_tag(k_) == 7 && lean_ctor_get(k_, 0) == S_ && lean_array_get_core(es_, j_) != lean_box(0)) w_ = lean_array_get_core(es_, j_); } if (!w_) \
  for (;;) { size_t p_; if (n_) { p_ = tb_[i_]; if (!p_) break; p_--; i_ = (i_ + 1) & m_; } else { if (i_ >= l_) break; p_ = i_++; } \
    if (hs_[p_] != h_ || p_ >= l_ || lean_array_get_core(es_, p_) == lean_box(0)) continue; lean_object* k_ = lean_array_get_core(ks_, p_); if (lean_is_scalar(k_)) continue; \
    if (lean_ptr_tag(k_) != 7) { extern size_t lp_find_odd(size_t, uint64_t, size_t); [[clang::noinline]] p_ = lp_find_odd((size_t)d_, h_, (size_t)S_); if (p_ == (size_t)-2) goto odd_; if (p_ != (size_t)-1) w_ = lean_array_get_core(es_, p_); break; } \
    if (lean_ctor_get(k_, 0) == S_ || lean_string_eq(lean_ctor_get(k_, 0), S_)) { w_ = lean_array_get_core(es_, p_); if (n_ <= 64) own_[t_ - tab_] = (uint8_t)p_; break; } } } } \
  if (ok_) { if (op_) { if (!w_) v_ = a_; } else if (w_) v_ = w_; } } } } } lean_inc(v_); odd_:; v_; })"]
private opaque attrPrim {α : Type} (o : @& α) (d : USize) (h : UInt64) (s : @& String) (op : UInt8) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Value // Lists (fun _ => False) w o.state } := ⟨⟨.unbound, w⟩, .refl _ w⟩
-- `n_` is the text asked for last, only compared: another one at its address would need the same hash to pass for it.
-- In one place only: the table is a static variable of this expression.
@[noinline] private def attrOp {α : Type} (o : @& α) (d : USize) (h : UInt64) (s : @& String) (op : UInt8) : BaseIO Value := fun w => (attrPrim o d h s op w).1
/-- The same for what follows the class `d` in the MRO: `unbound` too when `d` is not there; `dummy` if a key must be asked (`mroAsk`). -/
def mroStrAfter (c d : @& U) (h : UInt64) (s : @& String) : BaseIO Value := attrOp c d.raw h s 3
/-- Attribute `s` along the MRO of a class, after the class at the address `after` if that is not 0, where the keys of the dicts are asked. -/
def mroAsk (c : U) (after : USize) (n : Nm) : M Value := do
  let mut on := after == 0
  for k in (← (c.ref ClassData).get).mro do
    let .cls r := k | continue
    if !on then on := r.raw == after; continue
    match ← askStr (← (r.ref ClassData).get).ns n with
    | .unbound => pure ()
    | v => return v
  return .unbound
/-- `_PyType_Lookup` where a key must be asked: an exception means that there is no such attribute. -/
@[noinline] private def mroAsked (c : U) (h : UInt64) (s : String) : BaseIO Value :=
  (mroAsk c 0 ⟨s, h⟩).casesIO pure fun _ => return .unbound
/-- Attribute `s`, with hash `h`, along the MRO of a class; `unbound` if there is none. Where a key must be asked, whose `__eq__` is a program's, it is asked here: `attrPrim` runs no program. -/
def mroStr (c : @& U) (h : UInt64) (s : @& String) : BaseIO Value := do
  let v ← attrOp c 0 h s 2
  if v matches .dummy then mroAsked c h s else return v
/-- A name was added to a class, its MRO or its dict was set, or a class was made, maybe at the address of one that ended. -/
@[export lp_class_grew] def clsGrew : BaseIO Unit := discard <| attrOp () 0 0 "" 4
/-- Told of the classes in which something is looked for that the table above does not know, while `askSought` is on. It must not look for attributes. -/
initialize classSought : Cell (U → BaseIO Unit) ← mkCell fun _ => pure ()
@[export lp_class_sought] private def clsSought (c : U) : BaseIO Unit := do (← classSought.get) c
def askSought (on : Bool) : BaseIO Unit := discard <| attrOp () (if on then 1 else 0) 0 "" 5
/-- Attribute `s`, with hash `h`, that an instance has in its own dictionary while its class has none that comes first; `unbound` if it takes
more than that to find it. -/
def ownStr (o : @& Value) (h : UInt64) (s : @& String) : BaseIO Value := attrOp o 0 h s 0
/-- The function in the class of an instance that `s` names, if the instance has nothing by that name; `unbound` for all others. -/
def methStr (o : @& Value) (h : UInt64) (s : @& String) : BaseIO Value := attrOp o 0 h s 1

-- The value of a slot, in place if nothing else has the slots of this instance and the first one was set already.
@[extern c inline "({ lean_object* o_ = #1; lean_object* q_ = ((lean_ref_object*)#2)->m_value; size_t i_ = lean_unbox(lean_ctor_get(q_, 5)); uint8_t r_ = 0; \
  if (i_ && !lean_is_scalar(o_) && lean_ptr_tag(o_) == 21) { lean_object* k_ = lean_ctor_get(o_, 0); lean_object* pr_ = lean_ctor_get(o_, 2); if (!lean_is_scalar(k_) && lean_ptr_tag(k_) == 20 && (lean_is_scalar(pr_) || lean_ptr_tag(pr_) != 36)) { \
  k_ = lean_ctor_get(k_, 0); lean_object* w_ = lean_ctor_get(q_, 1); int y_ = !lean_is_scalar(w_) && lean_ptr_tag(w_) == 20; if (y_ && lean_ctor_get(w_, 0) != k_) { y_ = 0; \
    lean_object* mr_ = lean_ctor_get(((lean_ref_object*)k_)->m_value, 3); for (size_t j_ = lean_array_size(mr_); j_-- > 0 && !y_;) { lean_object* t_ = lean_array_get_core(mr_, j_); y_ = !lean_is_scalar(t_) && lean_ctor_get(t_, 0) == lean_ctor_get(w_, 0); } } \
  lean_object* c_ = lean_ctor_get(o_, 1); lean_object* d_ = ((lean_ref_object*)c_)->m_value; if (y_ && !(c_->m_other & 131) && !lean_is_scalar(d_) && lean_is_exclusive(d_)) { \
    lean_object* sl_ = lean_ctor_get(d_, 3); if (i_ <= lean_array_size(sl_) && lean_is_exclusive(sl_)) { lean_object* b_ = lean_array_get_core(sl_, i_ - 1); if (c_->m_other & 8) c_->m_other ^= 24; \
      lean_inc(#3); lean_to_array(sl_)->m_data[i_ - 1] = #3; lean_dec(b_); r_ = 1; } } } } r_; })"]
private opaque slotPutPrim (o : @& Value) (r : @& U) (v : @& Value) : BaseIO Bool
/-- Set the slot that the descriptor `r` stands for, the usual way; tells if it did. -/
@[noinline] def slotPut (o : @& Value) (r : @& U) (v : @& Value) : BaseIO Bool := slotPutPrim o r v

@[extern c inline "({ lean_object* d_ = ((lean_ref_object*)#1)->m_value; uint8_t* p_ = (uint8_t*)(lean_ctor_obj_cptr(d_) + lean_ctor_num_objs(d_)); (uint8_t)(p_[2] | (p_[5] << 1) | (p_[3] << 2) | (p_[16] << 3)); })"]
private opaque clsKindPrim (c : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld UInt8 // o.state = w } := ⟨⟨0, w⟩, rfl⟩
/-- 1 if a class has a `__getattribute__` of its own, plus 2 if its instances have a `__dict__`, plus 4 for a `__setattr__`, plus 8 if it
may have a `__getattr__`. -/
@[noinline] def clsKind (c : @& U) : BaseIO UInt8 := fun w => (clsKindPrim c w).1
/-- It reads the record of the class: the world stays. -/
theorem clsKind_state (c : U) (w : ST.Internal.Void IO.RealWorld) : (clsKind c w).state = w := (clsKindPrim c w).2

-- Blocks of memory that calls use again: a call needs four, which would otherwise go to the allocator and come back. `lp_pool_`: for each of three sizes the first free
-- block, which begins with the address of the next one, and how many there are (64 at most). Sizes: 16 bytes (a cell, a `some`), a `Frame`, an array for 13 values.
-- Whoever holds the turn has them for itself. To the collector they look like free blocks: a word that is an address, never the header of an object.
@[extern c inline "({\n%:ifdef __APPLE__\n__asm__(\".comm _lp_pool_,64,4\");\n%:else\n__asm__(\".comm lp_pool_,64,16\");\n%:endif\n lean_box(0); })"]
private opaque definePool (u : Unit) : BaseIO Unit
@[noinline] private def initPool : BaseIO Unit := definePool ()
initialize initPool

/-- An empty array for the arguments of a call of `f`, with room for `n` values; if `f` is written in Python, for all its variables too. In `FuncData` the code is the
field 0, in `Code` its `CodeInfo` is, where `slotNames` is the field 10. -/
@[extern c inline "({ extern void* lp_pool_[8]; lean_object* f_ = #1; size_t c_ = lean_unbox(#2); lean_object* r_; if (!lean_is_scalar(f_) && lean_ptr_tag(f_) == 22) { \
  size_t m_ = lean_array_size(lean_ctor_get(lean_ctor_get(lean_ctor_get(((lean_ref_object*)lean_ctor_get(f_, 0))->m_value, 0), 0), 10)) + 2; if (m_ > c_) c_ = m_; if (c_ < 13) c_ = 13; } \
  if (c_ == 13 && lp_pool_[4]) { r_ = (lean_object*)lp_pool_[4]; lp_pool_[4] = *(void**)r_; lp_pool_[5] = (void*)((size_t)lp_pool_[5] - 1); r_->m_cs_sz = 128; lean_set_st_header(r_, LeanArray, 0); \
    lean_to_array(r_)->m_size = 0; lean_to_array(r_)->m_capacity = 13; } else r_ = lean_alloc_array(0, c_); r_; })"]
private opaque argArrPrim (f : @& Value) (n : @& Nat) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld (Array Value) // Still w o.state } := ⟨⟨#[], w⟩, .refl w⟩
@[noinline] def argArr (f : @& Value) (n : @& Nat) : BaseIO (Array Value) := fun w => (argArrPrim f n w).1
/-- It makes an array, and writes in no cell. -/
theorem argArr_still (f : Value) (n : Nat) (w : ST.Internal.Void IO.RealWorld) : Still w (argArr f n w).state := (argArrPrim f n w).2

-- writes: an array that nothing else has
@[extern c inline "({ lean_object* a_ = #1; size_t n_ = lean_unbox(#2), s_ = lean_array_size(a_); if (s_ < n_) { if (!lean_is_exclusive(a_) || lean_array_capacity(a_) < n_) { lean_object* r_ = lean_mk_empty_array_with_capacity(#2); size_t k_ = 0; if (lean_is_exclusive(a_)) { for (; k_ < s_; k_++) lean_to_array(r_)->m_data[k_] = lean_to_array(a_)->m_data[k_]; lean_to_array(a_)->m_size = 0; } else for (; k_ < s_; k_++) { lean_object* e_ = lean_array_get_core(a_, k_); lean_inc(e_); lean_to_array(r_)->m_data[k_] = e_; } lean_dec(a_); a_ = r_; } for (size_t k_ = s_; k_ < n_; k_++) lean_to_array(a_)->m_data[k_] = lean_box(0); lean_to_array(a_)->m_size = n_; } a_; })"]
private opaque padPrim (a : Array Value) (n : @& Nat) : { r : Array Value // r = a ++ Array.replicate (n - a.size) .unbound } := ⟨_, rfl⟩
/-- `a` extended to `n` elements with `unbound`. The type says it for every `n`; for one that no memory holds, the process ends, and there is no answer. -/
@[noinline] def padArr (a : Array Value) (n : @& Nat) : Array Value := (padPrim a n).1
theorem padArr_eq (a : Array Value) (n : Nat) : padArr a n = a ++ Array.replicate (n - a.size) .unbound := (padPrim a n).2

-- writes: a new array, and one that nothing else has
@[extern c inline "({ lean_object* a_ = #2; size_t n_ = lean_array_size(a_); lean_object* r_ = lean_alloc_array(n_ + 1, n_ + 5); lean_object** p_ = lean_array_cptr(a_); lean_object** q_ = lean_array_cptr(r_); q_[0] = #1; \
  for (size_t i_ = 0; i_ < n_; i_++) q_[i_ + 1] = p_[i_]; if (lean_is_exclusive(a_)) lean_to_array(a_)->m_size = 0; else for (size_t i_ = 0; i_ < n_; i_++) lean_inc(p_[i_]); lean_dec(a_); r_; })"]
private opaque consPrim (v : Value) (a : Array Value) : { r : Array Value // r = #[v] ++ a } := ⟨_, rfl⟩
/-- `#[v] ++ a`, with room for the variables of a function. -/
@[noinline] def consArr (v : Value) (a : Array Value) : Array Value := (consPrim v a).1
theorem consArr_eq (v : Value) (a : Array Value) : consArr v a = #[v] ++ a := (consPrim v a).2

-- writes: an array that nothing else has
@[extern c inline "({ lean_object* a_ = #2; if (lean_is_exclusive(a_)) { size_t n_ = lean_array_size(a_); lean_object** p_ = lean_array_cptr(a_); lean_to_array(a_)->m_size = 0; \
  for (size_t i_ = 0; i_ < n_; i_++) lean_dec(p_[i_]); } lean_dec_ref(a_); lean_box(0); })"]
private opaque releasePrim {α : Type} (a : Array α) : BaseIO Unit
/-- Drop an array from its first element to the last, the order of CPython for the items of a dict. Lean, like CPython's lists, begins with the last. -/
@[noinline] def release {α : Type} (a : Array α) : BaseIO Unit := releasePrim a
/-- Drop a value here: Lean alone may keep it until the end of the function that borrows it. -/
@[extern c inline "({ lean_dec(#2); lean_box(0); })"]
opaque letGo {α : Type} (a : α) : BaseIO Unit
/-- `release` for values that a program takes out of a container: each of them ends as `letEnd` does it. -/
@[noinline] partial def releaseVals (a : Array Value) : BaseIO Unit := do
  if ← orderly then go a 0 else release a
where
  go (a : Array Value) (i : Nat) : BaseIO Unit := do
    if h : i < a.size then
      let v := a[i]
      let a := a.set i .unbound
      letEnd v
      go a (i + 1)

-- writes: an array that nothing else has
@[extern c inline "({ lean_object* a_ = #1; size_t n_ = lean_array_size(a_); if (n_ > 0) { lean_object** p_ = lean_array_cptr(a_); \
  if (lean_is_exclusive(a_)) { lean_object* x_ = p_[0]; __builtin_memmove(p_, p_ + 1, (n_ - 1) * sizeof(void*)); lean_to_array(a_)->m_size = n_ - 1; lean_dec(x_); } \
  else { lean_object* b_ = lean_alloc_array(n_ - 1, n_ + 2); for (size_t i_ = 1; i_ < n_; i_++) { lean_inc(p_[i_]); lean_array_cptr(b_)[i_ - 1] = p_[i_]; } lean_dec_ref(a_); a_ = b_; } } a_; })"]
private opaque restPrim (a : Array Value) : { r : Array Value // r = a.extract 1 } := ⟨_, rfl⟩
/-- `a` without its first element, moved in place if possible. -/
@[noinline] def restArr (a : Array Value) : Array Value := (restPrim a).1
theorem restArr_eq (a : Array Value) : restArr a = a.extract 1 := (restPrim a).2

@[extern c inline "({ __asm__ volatile(\"\" :: \"r\"(#1)); lean_box(0); })"]
private opaque keepPrim (v : @& Value) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Unit // o.state = w } := ⟨⟨(), w⟩, rfl⟩
/-- Names `v`, so that it stays until here. No instruction. -/
@[inline] def keepOn (v : Value) : BaseIO Unit := fun w => (keepPrim v w).1
theorem keepOn_state (v : Value) (w : ST.Internal.Void IO.RealWorld) : (keepOn v w).state = w := (keepPrim v w).2
/-- `x`, during which `v` stays alive: its finalizer may only run afterwards. -/
@[inline] def holding {α : Type} (v : Value) (x : M α) : M α := .of do
  let r ← x.run
  keepOn v
  return r

@[extern c inline "({ const unsigned char* p_ = (const unsigned char*)lean_string_cstr(#1); size_t n_ = lean_string_size(#1) - 1, i_ = #2; int m_ = #3; size_t r_ = 0; \
  if (m_ == 0) { const unsigned char* q_ = i_ < n_ ? (const unsigned char*)__builtin_memchr(p_ + i_, 10, n_ - i_) : 0; if (q_) r_ = q_ - p_ + 1; } \
  else for (; i_ < n_; i_++) { unsigned char c_ = p_[i_]; if (c_ == 10 && m_ == 1) { r_ = i_ + 1; break; } \
    if (c_ == 13) { int f_ = i_ + 1 < n_ && p_[i_ + 1] == 10; if (m_ == 2 || (m_ == 1 && !f_)) { r_ = i_ + 1; break; } if (f_ && m_ != 2) { r_ = i_ + 2; break; } } } r_; })"]
private opaque strLineEndPrim (s : @& String) (i : USize) (mode : UInt8) : USize
/-- End of the line of `s` starting at byte `i`, 0 when no newline ends it. `mode` says what does: 0 `\n`, 1 any newline, 2 `\r`, 3 `\r\n`. -/
@[noinline] def strLineEnd (s : @& String) (i : USize) (mode : UInt8) : USize := strLineEndPrim s i mode
@[extern c inline "({ const signed char* p_ = (const signed char*)lean_string_cstr(#1); size_t k_ = 0; for (size_t i_ = #2; i_ < (size_t)#3; i_++) k_ += p_[i_] >= -64; k_; })"]
private opaque strCountPrim (s : @& String) (i j : USize) : USize
/-- Number of characters between two bytes. -/
@[noinline] def strCount (s : @& String) (i j : USize) : USize := strCountPrim s i j
@[extern c inline "({ const unsigned char* p_ = (const unsigned char*)lean_string_cstr(#1); size_t n_ = lean_string_size(#1) - 1, i_ = 0; unsigned m_ = #2; \
  while (i_ < n_ && p_[i_] >= 32 && p_[i_] != 34 && p_[i_] != 92 && p_[i_] <= m_) i_++; (uint8_t)(i_ == n_); })"]
private opaque plainTextPrim (s : @& String) (max : UInt8) : Bool
/-- Only bytes up to `max`, without control characters, quotes and backslashes? -/
@[noinline] def plainText (s : @& String) (max : UInt8) : Bool := plainTextPrim s max

@[extern c inline "({ const unsigned char* p_ = lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#1), i_ = #2; int m_ = #3; size_t r_ = 0; \
  if (m_ == 0) { const unsigned char* q_ = i_ < n_ ? (const unsigned char*)__builtin_memchr(p_ + i_, 10, n_ - i_) : 0; if (q_) r_ = q_ - p_ + 1; } \
  else for (; i_ < n_; i_++) { unsigned char c_ = p_[i_]; if (c_ == 10 && m_ == 1) { r_ = i_ + 1; break; } \
    if (c_ == 13) { int f_ = i_ + 1 < n_ && p_[i_ + 1] == 10; if (m_ == 2 || (m_ == 1 && !f_)) { r_ = i_ + 1; break; } if (f_ && m_ != 2) { r_ = i_ + 2; break; } } } r_; })"]
private opaque bytesLineEndPrim (s : @& ByteArray) (i : USize) (mode : UInt8) : USize
/-- `strLineEnd` for bytes. -/
@[noinline] def bytesLineEnd (s : @& ByteArray) (i : USize) (mode : UInt8) : USize := bytesLineEndPrim s i mode
@[extern c inline "({ const char* p_ = (const char*)lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#1), j_ = #3, i_ = #2; if (j_ > n_) j_ = n_; if (i_ > j_) i_ = j_; \
  size_t k_ = 0; for (size_t t_ = i_; t_ < j_; t_++) k_ += (signed char)p_[t_] >= -64; lean_mk_string_unchecked(p_ + i_, j_ - i_, k_); })"]
private opaque textOfPrim (b : @& ByteArray) (i j : USize) : String
/-- Text of the bytes from `i` to `j`, which are known to be well-formed UTF-8. -/
@[noinline] def textOf (b : @& ByteArray) (i j : USize) : String := textOfPrim b i j
@[extern c inline "({ const unsigned char* p_ = (const unsigned char*)lean_string_cstr(#1); size_t n_ = lean_string_size(#1) - 1, l_ = lean_string_len(#1), k_ = 0; \
  lean_object* r_ = lean_alloc_array(l_, l_); lean_object** o_ = lean_array_cptr(r_); \
  for (size_t i_ = 0; i_ < n_ && k_ < l_;) { unsigned c_ = p_[i_++]; if (c_ >= 0x80) { int e_ = c_ >= 0xF0 ? 3 : c_ >= 0xE0 ? 2 : 1; c_ &= 0x3F >> e_; while (e_-- && i_ < n_) c_ = c_ << 6 | (p_[i_++] & 0x3F); } o_[k_++] = lean_box(c_); } \
  lean_to_array(r_)->m_size = k_; r_; })"]
private opaque charsPrim (s : @& String) : Array Char
/-- The characters of a string. -/
@[noinline] def String.chars! (s : @& String) : Array Char := charsPrim s

/-- `True` or `False`, without allocating. -/
@[inline] def Value.ofBool (b : Bool) : Value := if b then .bool true else .bool false


end LeanPython.VM
