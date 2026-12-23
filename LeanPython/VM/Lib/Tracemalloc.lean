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
@[extern c inline "({ lean_object* v_ = (lean_object*)#1; lean_is_scalar(v_) ? 0 : (size_t)lean_ctor_get(v_, 0); })"] private opaque fieldPrim (v : @& Value) : USize
/-- Address of what a `str`, a `bytes` or a tuple holds. -/
@[noinline] private def field (v : @& Value) : USize := fieldPrim v
@[extern c inline "({ lean_object* o_ = (lean_object*)#3; lean_inc(o_); o_; })"] private opaque heldPrim (α : Type) [Nonempty α] (a : USize) : BaseIO α
@[noinline] private def held (α : Type) [Nonempty α] (a : USize) : BaseIO α := heldPrim α a

@[extern c inline "({ extern void* calloc(size_t, size_t); (size_t)calloc(#1, 8); })"] private opaque roomPrim (n : USize) : BaseIO USize
@[extern c inline "({ extern void free(void*); free((void*)#1); lean_box(0); })"] private opaque freePrim (p : USize) : BaseIO Unit
@[extern c inline "({ ((size_t*)#1)[#2] = #3; lean_box(0); })"] private opaque putPrim (p i v : USize) : BaseIO Unit
@[extern c inline "(((size_t*)#1)[#2])"] private opaque getPrim (p i : USize) : BaseIO USize
@[noinline] private def room (n : USize) : BaseIO USize := roomPrim n
@[noinline] private def free (p : USize) : BaseIO Unit := freePrim p
@[noinline] private def put (p i v : USize) : BaseIO Unit := putPrim p i v
@[noinline] private def at_ (p i : USize) : BaseIO USize := getPrim p i
/- Put the headers of the objects in the place of their addresses. The memory of a big object may have been given back to the system: the
system reads it for us, and stops where there is nothing (14 is `EFAULT`; where it refuses to do this at all, the headers are read directly). -/
@[extern c inline "({ extern long process_vm_readv(int, const void*, unsigned long, const void*, unsigned long, unsigned long); extern int getpid(void); extern int* __errno_location(void); \
  size_t* a_ = (size_t*)#1; size_t n_ = #2, i_ = 0; struct { void* b; size_t l; } loc_, rem_[256]; size_t out_[256]; int pid_ = getpid(); \
  while (i_ < n_) { size_t k_ = n_ - i_ < 256 ? n_ - i_ : 256; for (size_t j_ = 0; j_ < k_; j_++) { rem_[j_].b = (void*)a_[i_ + j_]; rem_[j_].l = 8; } loc_.b = out_; loc_.l = 8 * k_; \
    long r_ = process_vm_readv(pid_, &loc_, 1, rem_, k_, 0); \
    if (r_ < 0 && *__errno_location() != 14) { for (size_t j_ = 0; j_ < k_; j_++) a_[i_ + j_] = *(size_t*)a_[i_ + j_]; i_ += k_; continue; } \
    size_t d_ = r_ < 0 ? 0 : (size_t)r_ / 8; for (size_t j_ = 0; j_ < d_; j_++) a_[i_ + j_] = out_[j_]; i_ += d_; if (d_ < k_) a_[i_++] = 0; } lean_box(0); })"]
private opaque headsPrim (a n : USize) : BaseIO Unit
@[noinline] private def heads (a n : USize) : BaseIO Unit := headsPrim a n

/-- What an object is, for its size: a list, dict, set, frozenset, bytearray, instance, text, bytes, tuple, or anything else. -/
private inductive Kind where
  | list | dict | set | fset | barr | inst | str | bytes | tuple | other
deriving BEq
/-- First byte of the header of an object of that kind. -/
private def Kind.tag : Kind → USize
  | .str => 249 | .bytes => 248 | .tuple => 246 | _ => 253
/-- Where the mark is in the header. -/
private def Kind.mark : Kind → USize
  | .bytes => 0x200000000000 | _ => 0x20000000000000

private structure Rec where
  kind : Kind
  /-- Bytes; for an instance, those of its attributes are in `more`. -/
  size : Nat
  more : Nat
  trace : Nat

/-- Objects of Lean by address; memory of C by address and domain, with its size and lines. -/
initialize objs : Cell (Std.HashMap USize Rec) ← mkCell {}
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

/-- The lines that run. -/
private def trace : BaseIO Nat := do
  let most ← limit.get
  let mut fs := #[]
  let mut n := 0
  let mut cur ← curFrame.get
  let mut pos ← curPos.get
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
  traces.modify (·.push (.tuple (fs.map fun (f, l) => .tuple #[.str f, .int l]), key.2))
  return i

private def kindOf (v : Value) : Kind × USize := if let some u := cell? v then (.other, u.raw) else match v with
  | .str _ => (.str, field v) | .bytes _ => (.bytes, field v) | .tuple _ => (.tuple, field v)
  | .list r => (.list, r.raw) | .dict r => (.dict, r.raw) | .set r => (.set, r.raw) | .fset r => (.fset, r.raw)
  | .bytearray r => (.barr, r.raw)
  -- memory of C, counted there
  | .obj _ d (.owned g _) => if g.block != 0 then (.other, 0) else (.inst, d.raw)
  | .obj _ d _ => (.inst, d.raw)
  | .meth .. | .mproxy _ | .module _ => (.other, 0)
  | _ => match v.handle? with | some r => (.other, r.raw) | none => (.other, 0)

/-- Bytes of an object, without calling a `__sizeof__` written in Python, nor its attributes. -/
private def bytesOf (v : Value) : BaseIO Nat := do
  let r ← (do
    match ← lookupMro (typeOf v) "__sizeof__" with
    | some (.bi ..) => sizeOf v
    | _ => match ← lookupMro objectT "__sizeof__" with
      | some f => call f #[v]
      | none => return .int 16 : M Value).toBaseIO
  return match r with | .ok (.int n) => n.toNat | _ => 16
/-- Bytes of the attributes of an instance. -/
private def attrsOf (d : U) : BaseIO Nat := do
  let d ← (d.ref Dict).get
  return if d.fwd.isSome || d.live == 0 then 0 else 16 + 8 * d.live

/-- The object at an address, if its size may have changed. -/
private def again (r : Rec) (a : USize) : BaseIO Rec := do
  let of (v : Value) : BaseIO Rec := return { r with size := ← bytesOf v }
  match r.kind with
  | .list => of (.list (← revive a)) | .dict => of (.dict (← revive a)) | .set => of (.set (← revive a)) | .barr => of (.bytearray (← revive a))
  | .inst => return { r with more := ← attrsOf (← revive a) }
  -- a text may have been made longer in place
  | .str => of (.str (← held String a))
  | .bytes => of (.bytes (← held ByteArray a))
  | .tuple | .fset | .other => return r

/-- Forget the objects that ended, and read the sizes of the others again. -/
def sweep : BaseIO Unit := do
  let mut tab ← objs.modifyGet fun t => (t, {})
  let keys := tab.fold (fun a k _ => a.push k) (Array.mkEmpty tab.size)
  let p ← room keys.size.toUSize
  if p != 0 then
    for h : i in [0:keys.size] do put p i.toUSize keys[i]
    heads p keys.size.toUSize
    let mut sum := (← blocks.get).fold (fun n _ (s, _) => n + s) 0
    for h : i in [0:keys.size] do
      let a := keys[i]
      let some r := tab[a]? | continue
      let h ← at_ p i.toUSize
      if h >>> 56 == r.kind.tag && h &&& r.kind.mark != 0 && h &&& 0xFFFFFFFF != 0 then
        let r' ← again r a
        sum := sum + r'.size + r'.more
        if r'.size != r.size || r'.more != r.more then tab := tab.insert a r'
      else tab := tab.erase a
    free p
    now.set sum
  objs.set tab
  fresh.set (0, 0)

/-- Count `n` more bytes. -/
private def grown (n : Nat) : BaseIO Unit := do
  now.modify (· + n)
  let (k, s) ← fresh.get
  fresh.set (k + 1, s + n)
  if (← now.get) > (← peak.get) then
    -- those that ended since are still counted
    if 32 * (s + n) ≥ (← now.get) || 8 * k ≥ (← objs.get).size + 800 then
      sweep
      if (← now.get) > (← peak.get) then peak.set (← now.get)

/-- Note a value that the program got, and what it holds, unless it is known. -/
partial def seen (v : Value) : BaseIO Unit := do
  let t ← mkCell (none : Option Nat)
  let todo ← mkCell #[v]
  repeat
    let some v := (← todo.get).back? | break
    todo.modify (·.pop)
    if let .meth s _ := v then todo.modify (·.push s); continue
    let (kind, a) := kindOf v
    if a == 0 || a &&& 1 != 0 then continue
    if ← mark a then continue
    let i ← match ← t.get with
      | some i => pure i
      | none => do let i ← trace; t.set (some i); pure i
    let size ← bytesOf v
    let more ← match v with | .obj _ d _ => if kind == .inst then attrsOf d else pure 0 | _ => pure 0
    let old := (← objs.get)[a]?
    if let some r := old then now.modify (· - (r.size + r.more))
    objs.modify (·.insert a { kind, size, more, trace := i })
    if let some u := cell? v then todo.modify (·.push (← (u.ref Value).get)) else
    match v with
    | .tuple xs => todo.modify (· ++ xs)
    | .list r => let xs ← (r.ref (Array Value)).read; todo.modify (· ++ xs)
    | .dict r => let d ← (r.ref Dict).get; todo.modify fun a => d.entries.foldl (fun a e => (a.push e.k).push e.v) a
    | .set r | .fset r => let s ← (r.ref PSet).get; todo.modify fun a => s.tab.foldl (fun a e => a.push e.k) a
    | .obj _ d p =>
      let d ← (d.ref Dict).get
      todo.modify fun a => d.entries.foldl (fun a e => a.push e.v) (a ++ d.slots)
      match p with
      | .tuple _ | .str _ | .bytes _ | .list _ | .dict _ | .set _ | .fset _ => todo.modify (·.push p)
      | _ => pure ()
    | _ => pure ()
    grown (size + more)

def clear : BaseIO Unit := do
  -- those that are known keep their mark: they are older than what comes now
  objs.set {}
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

/-- Memory of C. -/
def track (domain : UInt32) (p : USize) (n : Nat) : BaseIO Unit := do
  if let some (s, _) := (← blocks.get)[(p, domain)]? then now.modify (· - s)
  let t ← trace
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
  if let .obj _ _ (.owned g _) := v then if g.block != 0 then return ← blockTrace 0 g.block
  let (_, a) := kindOf v
  match (← objs.get)[a]? with
  | some r => framesOf r.trace
  | none => return .none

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
      start n.toNat
      return .none,
    ← f "get_traceback_limit" "" fun _ => return .int (← limit.get),
    -- the tables, by the size of what they hold
    ← f "get_tracemalloc_memory" "" fun _ => return .int (80 * (← objs.get).size + 88 * (← blocks.get).size + 160 * (← traces.get).size : Nat),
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
      let out := (← objs.get).fold (fun a _ r => a.push (row 0 (r.size + r.more) r.trace)) #[]
      mkList ((← blocks.get).fold (fun a (_, d) (n, t) => a.push (row d n t)) out),
    ← f "_get_object_traceback" "obj, /" fun a => do objTrace a[0]!]

end LeanPython.VM.Tracemalloc
