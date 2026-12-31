/- `_tracemalloc`: which line made the objects that are alive.

Nothing is asked of the objects themselves. The evaluator tells the values it gets (results and arguments of calls, values assigned,
returned or yielded) while `memOn` is set; one that was not known yet is noted with the lines that run, and with what it holds. A bit of the
header of its cell, text or array says that it is known. When the object dies, the allocator writes over its header: an address whose header
does not have the bit any more has lost its object. (The head of a free block is an address, whose last byte is 0; that of a new object is written
whole. Only constructors are changed in place into others, and none is ever marked.) So nothing is kept alive, and nothing is copied that would be
changed in place.

What differs from CPython:
- an object counts once, for the size that `sys.getsizeof` would give when it is asked for, and for the line that made it: CPython gives
  the items of a list to the line that made it grow last; likewise a text that `+=` makes longer in place counts for the line that began it;
- numbers do not count, nor what the interpreter keeps for itself (compiled code, names, the method of an object until it is called);
  a constant counts for the line that uses it first;
- objects that a function in Lean puts at once into a container that is known already are seen when a line first gets hold of them;
- the greatest size is known to about 3 % between two readings.
The memory that C code asks for (`PyMem_Malloc`, `PyObject_Malloc`, `PyTraceMalloc_Track`…) is counted exactly. -/
import LeanPython.VM.Lib.Sys
set_option autoImplicit false

namespace LeanPython.VM.Tracemalloc

/- The mark: known, or older than `start`. It is 32 in `m_other` (see `cellSet`), except for bytes, which have the size of their items there: 0x2000 in
`m_cs_sz`, of which nobody asks the size of an array (it is 4096 at most). -/
@[extern c inline "({ lean_object* o_ = (lean_object*)#1; uint8_t b_ = o_->m_tag == LeanScalarArray; uint8_t r_ = o_->m_rc == 0 || (b_ ? o_->m_cs_sz & 0x2000 : o_->m_other & 32); \
  if (!r_) { if (b_) o_->m_cs_sz |= 0x2000; else o_->m_other |= 32; } r_; })"] private opaque markPrim (a : USize) : BaseIO Bool
/-- Mark an object as known; true if it was already, or is a constant of the interpreter. -/
@[noinline] private def mark (a : USize) : BaseIO Bool := markPrim a
@[extern c inline "({ lean_object* v_ = (lean_object*)#1; lean_is_scalar(v_) ? 0 : (size_t)lean_ctor_get(v_, 0); })"] private opaque fieldPrim (v : @& Value) : BaseIO USize
/-- Address of what a `str`, a `bytes` or a tuple holds. -/
@[noinline] private def field (v : @& Value) : BaseIO USize := fieldPrim v
@[extern c inline "({ lean_object* o_ = (lean_object*)#3; lean_inc(o_); o_; })"] private opaque heldPrim (α : Type) [Nonempty α] (a : USize) : BaseIO α
@[noinline] private def held (α : Type) [Nonempty α] (a : USize) : BaseIO α := heldPrim α a

@[extern c inline "({ extern void* calloc(size_t, size_t); (size_t)calloc(#1, 8); })"] private opaque roomPrim (n : USize) : BaseIO USize
@[extern c inline "({ extern void free(void*); free((void*)#1); lean_box(0); })"] private opaque freePrim (p : USize) : BaseIO Unit
@[extern c inline "(*(size_t*)#1)"] private opaque rd (a : USize) : BaseIO USize
@[extern c inline "({ *(size_t*)#1 = #2; lean_box(0); })"] private opaque wr (a v : USize) : BaseIO Unit
/- Put the headers of `n` objects (256 at most) in the place of their addresses. The memory of a big object may have been given back to the system:
the system reads it for us into `room` (64 KB), and stops where there is nothing (14 is `EFAULT`; where it refuses to do this at all, the headers are
read directly). Addresses of the same page that follow each other are read at once: this is what makes it cheap. -/
@[extern c inline "({\n%:ifdef __APPLE__\nextern unsigned mach_task_self_; extern int mach_vm_read_overwrite(unsigned, uint64_t, uint64_t, uint64_t, uint64_t*); size_t* a_ = (size_t*)#1; (void)#3; \
  for (size_t i_ = 0, n_ = #2; i_ < n_; i_++) { uint64_t v_ = 0, g_ = 0; a_[i_] = mach_vm_read_overwrite(mach_task_self_, a_[i_], 8, (uint64_t)&v_, &g_) == 0 ? v_ : 0; } lean_box(0);\n%:else\n extern long process_vm_readv(int, const void*, unsigned long, const void*, unsigned long, unsigned long); extern int getpid(void); extern int* __errno_location(void); \
  size_t* a_ = (size_t*)#1; size_t n_ = #2, i_ = 0, room_ = #3, at_[256], end_[256]; struct { size_t b, l; } loc_, rem_[256]; int pid_ = getpid(); \
  while (i_ < n_) { size_t k_ = 0, len_ = 0, j_ = i_; \
    while (j_ < n_) { size_t lo_ = a_[j_], hi_ = lo_, m_ = j_ + 1; \
      while (m_ < n_ && a_[m_] >> 12 == lo_ >> 12) { if (a_[m_] < lo_) lo_ = a_[m_]; if (a_[m_] > hi_) hi_ = a_[m_]; m_++; } \
      size_t l_ = hi_ - lo_ + 8; if (len_ + l_ > 65536) break; \
      rem_[k_].b = lo_; rem_[k_].l = l_; at_[k_] = len_; end_[k_++] = m_; len_ += l_; j_ = m_; } \
    loc_.b = room_; loc_.l = len_; long r_ = process_vm_readv(pid_, &loc_, 1, rem_, k_, 0); \
    if (r_ < 0 && *__errno_location() != 14) { for (; i_ < j_; i_++) a_[i_] = *(size_t*)a_[i_]; continue; } \
    size_t d_ = r_ < 0 ? 0 : (size_t)r_; \
    for (size_t e_ = 0; e_ < k_; e_++) { int ok_ = at_[e_] + rem_[e_].l <= d_; \
      for (; i_ < end_[e_]; i_++) a_[i_] = ok_ ? *(size_t*)(room_ + at_[e_] + (a_[i_] - rem_[e_].b)) : 0; \
      if (!ok_) break; } } lean_box(0); \n%:endif\n})"]
private opaque headsPrim (a n room : USize) : BaseIO Unit

/-- What an object is, for its size: a list, dict, set, frozenset, bytearray, instance, text, bytes, tuple, or anything else. -/
private inductive Kind where
  | list | dict | set | fset | barr | inst | str | bytes | tuple | other
deriving BEq, Inhabited
private def Kind.code : Kind → USize
  | .list => 0 | .dict => 1 | .set => 2 | .fset => 3 | .barr => 4 | .inst => 5 | .str => 6 | .bytes => 7 | .tuple => 8 | .other => 9
private def Kind.of (n : USize) : Kind :=
  if n == 0 then .list else if n == 1 then .dict else if n == 2 then .set else if n == 3 then .fset else if n == 4 then .barr else if n == 5 then .inst
  else if n == 6 then .str else if n == 7 then .bytes else if n == 8 then .tuple else .other
/-- First byte of the header of an object of that kind. -/
@[inline] private def Kind.tag : Kind → USize
  | .str => 249 | .bytes => 248 | .tuple => 246 | _ => 253
/-- Where the mark is in the header. -/
@[inline] private def Kind.mark : Kind → USize
  | .bytes => 0x200000000000 | _ => 0x20000000000000

/- The table of the objects of Lean, by address, in plain memory: it is gone through often (`sweep`), and nothing of it is to be counted. Three words:
its number of places (a power of two), of objects, of places ever used; then four words for each place: the address (0: never used, 1: free again),
the size, the size of the attributes of an instance, the kind and 256 times the number of the trace. -/
initialize table : Cell USize ← mkCell 0
@[inline] private def place (t i : USize) : USize := t + 24 + 32 * i
/-- Where to look for an address first. The objects of a page of memory are neighbours, for `headsPrim`: each page has 256 places that follow each other,
begun anywhere in them. -/
@[inline] private def hash (cap a : USize) : USize :=
  let x := (a >>> 12) * 0x9E3779B97F4A7C15
  (((x >>> 32) <<< 8) ||| (((a >>> 4) + (x >>> 24)) &&& 0xFF)) &&& (cap - 1)
private partial def seek (t cap a i : USize) : BaseIO USize := do
  let x ← rd (place t i)
  if x == a then return place t i
  if x == 0 then return 0
  seek t cap a ((i + 1) &&& (cap - 1))
/-- The place of an object, 0 if it has none. -/
private def find (a : USize) : BaseIO USize := do
  let t ← table.get
  if t == 0 then return 0
  let cap ← rd t
  seek t cap a (hash cap a)
private partial def vacant (t cap i : USize) : BaseIO USize := do
  if (← rd (place t i)) ≤ 1 then return place t i
  vacant t cap ((i + 1) &&& (cap - 1))
/-- Put an object that is not there. -/
private def enter (t a size more info : USize) : BaseIO Unit := do
  let cap ← rd t
  let e ← vacant t cap (hash cap a)
  if (← rd e) == 0 then wr (t + 16) ((← rd (t + 16)) + 1)
  wr (t + 8) ((← rd (t + 8)) + 1)
  wr e a
  wr (e + 8) size
  wr (e + 16) more
  wr (e + 24) info
/-- Call `f` on each place in use. -/
@[specialize] private partial def eachPlace (f : USize → BaseIO Unit) : BaseIO Unit := do
  let t ← table.get
  if t != 0 then go t (← rd t) 0
where
  go (t cap i : USize) : BaseIO Unit := do
    if i < cap then
      if (← rd (place t i)) > 1 then f (place t i)
      go t cap (i + 1)
/-- Note an object: a new one, or one that has the address of one that ended. False if there is no memory for the table. -/
private def note (a size more info : USize) : BaseIO Bool := do
  let e ← find a
  if e != 0 then
    wr (e + 8) size
    wr (e + 16) more
    wr (e + 24) info
    return true
  let t ← table.get
  let cap ← if t == 0 then pure 0 else rd t
  let used ← if t == 0 then pure 0 else rd (t + 16)
  if 2 * (used + 1) ≤ cap then enter t a size more info; return true
  let live ← if t == 0 then pure 0 else rd (t + 8)
  let cap' := if cap == 0 then 1024 else if 4 * live ≥ cap then 2 * cap else cap
  let t' ← roomPrim (3 + 4 * cap')
  if t' == 0 then return false
  wr t' cap'
  eachPlace fun e => do enter t' (← rd e) (← rd (e + 8)) (← rd (e + 16)) (← rd (e + 24))
  if t != 0 then freePrim t
  table.set t'
  enter t' a size more info
  return true
private def count : BaseIO Nat := do
  let t ← table.get
  if t == 0 then return 0 else return (← rd (t + 8)).toNat

/-- Memory of C by address and domain, with its size and lines. -/
initialize blocks : Cell (Std.HashMap (USize × UInt32) (Nat × Nat)) ← mkCell {}
/-- Lines of an allocation, the last call first, and how many there were in all: numbered, each once. -/
initialize traces : Cell (Array (Value × Nat)) ← mkCell #[]
initialize numbers : Cell (Std.HashMap (Array (String × Nat) × Nat) Nat) ← mkCell {}
initialize limit : Cell Nat ← mkCell 1
/-- Bytes now, as far as is known, and at most. -/
initialize now : Cell Nat ← mkCell 0
initialize peak : Cell Nat ← mkCell 0
/-- Objects and bytes since the last `sweep`. -/
initialize fresh : Cell (Nat × Nat) ← mkCell (0, 0)

/-- The lines that run, from a frame and a place in it on. -/
private def trace (from_ : Option Frame) (at_ : Nat) : BaseIO Nat := do
  let most ← limit.get
  let mut fs := #[]
  let mut n := 0
  let mut cur := from_
  let mut pos := at_
  repeat
    let some f := cur | break
    if n < most then fs := fs.push (f.code.info.file, posLine pos)
    n := n + 1
    pos := f.callPos
    cur := f.back
  if n == 0 then
    fs := #[("<unknown>", 0)]
    n := 1
  let key := (fs, min n 65535)
  if let some i := (← numbers.get)[key]? then return i
  let i := (← traces.get).size
  numbers.modify (·.insert key i)
  traces.modify (·.push (.tuple (fs.map fun (f, l) => .tuple #[mkText f, .int l]), key.2))
  return i

private def kindOf (v : Value) : BaseIO (Kind × USize) := do
  if let some u := cell? v then return (.other, u.raw)
  if let .obj _ _ (.owned g _) := v then if (← g.block) != 0 then return (.other, 0)  -- memory of C, counted there
  let a ← match v with | .str _ | .wide _ | .bytes _ | .tuple _ => field v | _ => pure 0
  return match v with
  | .str _ | .wide _ => (.str, a) | .bytes _ => (.bytes, a) | .tuple _ => (.tuple, a)
  | .list r => (.list, r.raw) | .dict r => (.dict, r.raw) | .set r => (.set, r.raw) | .fset r => (.fset, r.raw)
  | .bytearray r => (.barr, r.raw)
  | .obj _ d _ => (.inst, d.raw)
  | .meth .. | .mproxy _ | .module _ => (.other, 0)
  | _ => match v.handle? with | some r => (.other, r.raw) | none => (.other, 0)

/-- Bytes of a text at this address: `sys.getsizeof`, without going through it if it is ASCII. -/
private def textSize (a : USize) : BaseIO USize := do
  let n ← rd (a + 24)
  if (← rd (a + 8)) == n + 1 then return 41 + n
  let p := points (← held String a)
  let n := p.size.toUSize
  let m := p.foldl max 0
  return if m < 256 then 57 + n else if m < 65536 then 58 + 2 * n else 60 + 4 * n
/-- Bytes of an object, without calling a `__sizeof__` written in Python, nor its attributes. -/
private def bytesOf (v : Value) (kind : Kind) (a : USize) : BaseIO USize := do
  match kind, v with
  | .str, _ => textSize a
  | .bytes, _ => return 33 + (← rd (a + 8))
  | .tuple, _ => return 40 + 8 * (← rd (a + 8))
  | .list, .list r => return 56 + 8 * (← (r.ref (Array Value)).get).usize
  | .dict, .dict r => return 64 + (tableSize (← (r.ref Dict).get)).1.toUSize
  | .set, .set r | .fset, .fset r =>
    let n := (← (r.ref PSet).get).tab.size
    return 216 + if n ≤ 8 then 0 else 16 * n.toUSize
  | .barr, .bytearray r =>
    let n := (← (r.ref ByteArray).get).usize
    return 56 + if n == 0 then 0 else n + 1
  | _, _ =>
    let r ← (do
      match ← lookupMro (typeOf v) "__sizeof__" with
      | some (.bi ..) => sizeOf v
      | _ => match ← lookupMro objectT "__sizeof__" with
        | some f => call f #[v]
        | none => return .int 16 : M Value).toBaseIO
    return match r with | .ok (.int n) => n.toNat.toUSize | _ => 16
/-- Bytes of the attributes of an instance. -/
private def attrsOf (d : U) : BaseIO USize := do
  let d ← (d.ref Dict).get
  return if d.fwd.isSome || d.live == 0 then 0 else 16 + 8 * d.live.toUSize

/-- Read the size of the object at a place again, if it may have changed; gives it with that of its attributes. -/
private def again (e : USize) (kind : Kind) : BaseIO USize := do
  let a ← rd e
  let known (n : USize) : BaseIO USize := do wr (e + 8) n; return n
  match kind with
  -- a text may have been made longer in place
  | .str => known (← textSize a)
  | .list => known (← bytesOf (.list (← revive a)) kind a)
  | .dict => known (← bytesOf (.dict (← revive a)) kind a)
  | .set => known (← bytesOf (.set (← revive a)) kind a)
  | .barr => known (← bytesOf (.bytearray (← revive a)) kind a)
  | .inst => do
    let n ← attrsOf (← revive a)
    wr (e + 16) n
    return (← rd (e + 8)) + n
  | .bytes | .tuple | .fset | .other => rd (e + 8)

/-- `sweep` for the `n` places whose addresses are in the second half of `p`, and whose objects are in the first one; adds up the sizes. -/
private partial def sweepPart (t p n : USize) : BaseIO USize := do
  if n == 0 then return 0
  headsPrim p n (p + 4096)
  go 0 0
where
  go (i sum : USize) : BaseIO USize := do
    if i == n then return sum
    let h ← rd (p + 8 * i)
    let e ← rd (p + 2048 + 8 * i)
    let kind := Kind.of ((← rd (e + 24)) &&& 0xFF)
    if h >>> 56 == kind.tag && h &&& kind.mark != 0 && h &&& 0xFFFFFFFF != 0 then
      let k ← again e kind
      go (i + 1) (sum + k)
    else
      wr e 1
      wr (t + 8) ((← rd (t + 8)) - 1)
      go (i + 1) sum
/-- Forget the objects that ended, and read the sizes of the others again. -/
partial def sweep : BaseIO Unit := do
  fresh.set (0, 0)
  let blocks := (← blocks.get).fold (fun n _ (s, _) => n + s) 0
  let t ← table.get
  if t == 0 then now.set blocks; return
  let p ← roomPrim (512 + 8192)
  if p == 0 then return
  let sum ← go t (← rd t) p 0 0 0
  freePrim p
  now.set (blocks + sum.toNat)
where
  go (t cap p i n sum : USize) : BaseIO USize := do
    if i == cap then return sum + (← sweepPart t p n)
    if n == 256 then
      let k ← sweepPart t p n
      go t cap p i 0 (sum + k)
    else
      let a ← rd (place t i)
      if a ≤ 1 then go t cap p (i + 1) n sum else
      wr (p + 8 * n) a
      wr (p + 2048 + 8 * n) (place t i)
      go t cap p (i + 1) (n + 1) sum

/-- Count `n` more bytes. -/
private def grown (n : Nat) : BaseIO Unit := do
  now.modify (· + n)
  let (k, s) ← fresh.get
  fresh.set (k + 1, s + n)
  if (← now.get) > (← peak.get) then
    -- those that ended since are still counted
    if 32 * (s + n) ≥ (← now.get) || 8 * k ≥ (← count) + 800 then
      sweep
      if (← now.get) > (← peak.get) then peak.set (← now.get)

/-- The frame that made this cell for one of its variables, if it still runs: the others that have it got it from the function around them. -/
private partial def makerOf (u : U) (cur : Option Frame) : BaseIO (Option Frame) := do
  let some f := cur | return none
  if let some k := (← f.locals.get).findIdx? fun v => if let .cell c := v then c.raw == u.raw else false then
    if !f.code.info.caps.any (·.2 == k) then return some f
  makerOf u f.back

/-- Note a value that the program got, and what it holds, unless it is known. -/
partial def seen (v : Value) : BaseIO Unit := do
  if v matches .int _ | .none | .bool _ | .float _ | .unbound then return
  let t ← mkCell (none : Option Nat)
  let todo ← mkCell #[v]
  repeat
    let some v := (← todo.get).back? | break
    let v := cellV v
    todo.modify (·.pop)
    if let .meth s _ _ := v then todo.modify (·.push s); continue
    let (kind, a) ← kindOf v
    if a == 0 || a &&& 1 != 0 then continue
    if ← mark a then continue
    -- a function makes the cells of its variables before it runs: they belong to the line of the call
    let maker ← match cell? v with | some u => makerOf u (← curFrame.get) | none => pure none
    let i ← match maker, ← t.get with
      | some { back := some b, callPos, .. }, _ => trace (some b) callPos
      | _, some i => pure i
      | _, none => do let i ← trace (← curFrame.get) (← curPos.get); t.set (some i); pure i
    let size ← bytesOf v kind a
    let more ← match v with | .obj _ d _ => if kind == .inst then attrsOf d else pure 0 | _ => pure 0
    let old ← find a
    if old != 0 then
      let gone := (← rd (old + 8)) + (← rd (old + 16))
      now.modify (· - gone.toNat)
    if !(← note a size more (kind.code ||| i.toUSize <<< 8)) then continue
    if let some u := cell? v then todo.modify (·.push (← (u.ref Value).get)) else
    match v with
    | .tuple xs => todo.modify (· ++ xs)
    | .list r => let xs ← (r.ref (Array Value)).read; todo.modify (· ++ xs)
    | .dict r => let d ← (r.ref Dict).get; todo.modify fun a => d.foldEntries (fun a e => (a.push e.k).push e.v) a
    | .set r | .fset r => let s ← (r.ref PSet).get; todo.modify fun a => s.tab.foldl (fun a e => a.push e.k) a
    | .obj _ d p =>
      let d ← (d.ref Dict).get
      todo.modify fun a => d.foldEntries (fun a e => a.push e.v) (a ++ d.slots)
      match p with
      | .tuple _ | .str _ | .wide _ | .bytes _ | .list _ | .dict _ | .set _ | .fset _ => todo.modify (·.push p)
      | _ => pure ()
    | _ => pure ()
    grown (size + more).toNat

def clear : BaseIO Unit := do
  -- those that are known keep their mark: they are older than what comes now
  let t ← table.get
  if t != 0 then freePrim t
  table.set 0
  blocks.set {}
  traces.set #[]
  numbers.set {}
  now.set 0
  peak.set 0
  fresh.set (0, 0)

/-- What C needs to do when tracing begins, and ends. -/
initialize whenC : Cell (Bool → BaseIO Unit) ← mkCell fun _ => pure ()

def start (n : Nat) : BaseIO Unit := do
  if ← memOn.get then return
  limit.set n
  Gc.markOld
  memSeen.set seen
  memOn.set true
  attention.set true
  (← whenC.get) true
def stop : BaseIO Unit := do
  if !(← memOn.get) then return
  (← whenC.get) false
  memOn.set false
  clear

/-- What this module makes to tell of the others is not told of. -/
partial def ours (v : Value) : BaseIO Unit := do
  let (_, a) ← kindOf v
  if a == 0 || a &&& 1 != 0 then return
  if ← mark a then return
  match v with
  | .tuple xs => xs.forM ours
  | .list r => (← (r.ref (Array Value)).get).forM ours
  | _ => pure ()

/-- Memory of C. -/
def track (domain : UInt32) (p : USize) (n : Nat) : BaseIO Unit := do
  if let some (s, _) := (← blocks.get)[(p, domain)]? then now.modify (· - s)
  let t ← trace (← curFrame.get) (← curPos.get)
  blocks.modify (·.insert (p, domain) (n, t))
  grown n
def untrack (domain : UInt32) (p : USize) : BaseIO Unit := do
  if let some (s, _) := (← blocks.get)[(p, domain)]? then
    now.modify (· - s)
    blocks.modify (·.erase (p, domain))
def framesOf (t : Nat) : BaseIO Value := return (← traces.get)[t]?.elim .none (·.1)
def blockTrace (domain : UInt32) (p : USize) : BaseIO Value := do
  match (← blocks.get)[(p, domain)]? with | some (_, t) => framesOf t | none => return .none
def objTrace (v : Value) : BaseIO Value := do
  if let .obj _ _ (.owned g _) := v then if (← g.block) != 0 then return ← blockTrace 0 (← g.block)
  let (_, a) ← kindOf v
  let e ← find a
  if e == 0 then return .none
  framesOf ((← rd (e + 24)) >>> 8).toNat

initialize defMod "_tracemalloc" do
  let f := fnS "_tracemalloc"
  return [
    ← f "is_tracing" "" fun _ => return .bool (← memOn.get),
    ← f "clear_traces" "" fun _ => do if ← memOn.get then clear; return .none else return .none,
    ← f "stop" "" fun _ => do stop; return .none,
    ← f "reset_peak" "" fun _ => do
      if ← memOn.get then sweep; peak.set (← now.get)
      return .none,
    ← f "start" "nframe=1, /" fun a => do
      let n ← if a[0]! matches .unbound then pure 1 else cInt a[0]!
      if n < 1 || n > 65535 then valueError "the number of frames must be in range [1; 65535]"
      -- `Gc.markOld` writes into all the heap
      if ← hosted.get then raise "NotImplementedError" "tracemalloc is not supported in a program written in Lean"
      start n.toNat
      return .none,
    ← f "get_traceback_limit" "" fun _ => return .int (← limit.get),
    -- the table of the objects, and the others by the size of what they hold
    ← f "get_tracemalloc_memory" "" fun _ => do
      let t ← table.get
      let cap ← if t == 0 then pure 0 else rd t
      return .int (24 + 32 * cap.toNat + 88 * (← blocks.get).size + 160 * (← traces.get).size : Nat),
    ← f "get_traced_memory" "" fun _ => do
      if !(← memOn.get) then return .tuple #[.int 0, .int 0]
      sweep
      if (← now.get) > (← peak.get) then peak.set (← now.get)
      return .tuple #[.int (← now.get), .int (← peak.get)],
    ← f "_get_traces" "" fun _ => do
      if !(← memOn.get) then return ← mkList #[]
      sweep
      let ts ← traces.get
      let row (domain : UInt32) (size t : Nat) : Value := .tuple #[.int domain.toNat, .int size, ts[t]!.1, .int ts[t]!.2]
      let out ← mkCell (#[] : Array Value)
      eachPlace fun e => do
        let size := (← rd (e + 8)) + (← rd (e + 16))
        let i := (← rd (e + 24)) >>> 8
        out.modify (·.push (row 0 size.toNat i.toNat))
      let l ← mkList ((← blocks.get).fold (fun a (_, d) (n, t) => a.push (row d n t)) (← out.get))
      ours l
      return l,
    ← f "_get_object_traceback" "obj, /" fun a => do objTrace a[0]!]

end LeanPython.VM.Tracemalloc
