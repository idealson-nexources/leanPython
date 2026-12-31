/- Memory shared with the system and other processes: `mmap`, `_multiprocessing`, `_posixshmem`; `_crypt` and `spwd`. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Memview
import LeanPython.VM.Lib.Time
import LeanPython.VM.Lib.Thread
set_option autoImplicit false

namespace LeanPython.VM.MmapMod
open Ffi

-- ============================================================
-- mmap
-- ============================================================

/-- State of a map; `addr` is 0 once closed. -/
structure Map where
  addr : USize
  size : Nat
  pos : Nat := 0
  offset : Int := 0
  fd : Int := -1
  /-- 0 default, 1 read, 2 write, 3 copy -/
  access : Nat := 0
  /-- Identifies the memory for the views on it. -/
  key : U
instance : Nonempty Map := ⟨⟨0, 0, 0, 0, -1, 0, Classical.choice inferInstance⟩⟩

initialize mmapT : Value ← do
  let t ← mkCls "mmap" "mmap" (weak := true)
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t

/-- The state of an open map. -/
def openMap (v : Value) : M (Cell Map × Map) := do
  let c ← payload Map v
  let m ← c.get
  if m.addr == 0 then valueError "mmap closed or invalid"
  return (c, m)
def Map.read (m : Map) (i n : Nat) : BaseIO ByteArray := memRead (m.addr + i.toUSize) n
def Map.write (m : Map) (i : Nat) (b : ByteArray) : BaseIO Unit := memWrite (m.addr + i.toUSize) b
def writable (m : Map) : M Unit := do if m.access == 1 then typeError "mmap can't modify a readonly memory map."
def closeMap (c : Cell Map) : M Unit := do
  let m ← c.get
  if ← exported m.key then raise "BufferError" "cannot close exported pointers exist"
  c.modify ({ · with addr := 0, fd := -1 })
  if m.fd ≥ 0 then discard <| c? "close" #[.i m.fd]
  if m.addr != 0 then discard <| c? "munmap" #[.p m.addr, .i m.size]

def newMap (cls : Value) (a : Array Value) : M Value := do
  let fd ← cInt a[0]!
  let size ← ssize a[1]!
  let int (i : Nat) (d : Int) : M Int := do if a[i]! matches .unbound then return d else cInt a[i]!
  let flags ← int 2 1
  let prot ← int 3 3
  let access ← int 4 0
  let offset ← if a[5]! matches .unbound then pure 0 else index a[5]!
  if size < 0 then raise "OverflowError" "memory mapped length must be positive"
  if offset < 0 then raise "OverflowError" "memory mapped offset must be positive"
  if access != 0 && (flags != 1 || prot != 3) then valueError "mmap can't specify both access and flags, prot."
  let (flags, prot, access) ← match access with
    | 1 => pure (1, 1, 1)
    | 2 => pure (1, 3, 2)
    | 3 => pure (2, 3, 3)
    | 0 => pure (flags, prot, if prot.toNat &&& 3 == 3 then 0 else if prot.toNat &&& 2 != 0 then 2 else 1)
    | _ => valueError "mmap invalid access parameter."
  audit "mmap.__new__" #[.int fd, .int size, .int access, .int offset]
  let mut size := size
  if fd != -1 then
    let st ← room 144
    if (← ci "fstat" #[.i fd, .b st]) == 0 && (if isMac then getN st 4 2 else u32 st 24) &&& 0xF000 == 0x8000 then
      let len := i64 st (plat 48 96)
      if size == 0 then
        if len == 0 then valueError "cannot mmap an empty file"
        if offset ≥ len then valueError "mmap offset is greater than file size"
        size := len - offset
      else if offset > len || len - offset < size then valueError "mmap length is greater than file size"
  let own ← if fd == -1 then pure (-1) else do
    let n ← ci "fcntl" #[.i fd, .i (plat 1030 67), .i 0]
    if n == -1 then osErr
    pure n
  let p ← c "mmap" #[.null, .i size, .i prot, .i (if fd == -1 then (flags.toNat ||| plat 32 0x1000 : Nat) else flags), .i fd, .i offset]
  if p == -1 then
    let e ← errno
    if own ≥ 0 then discard <| c? "close" #[.i own]
    osErrN e
  mkInst cls ({ addr := usz p, size := size.toNat, offset, fd := own, access := access.toNat, key := ← mkU () } : Map)

def mapFind (rev : Bool) (v : Value) (a : Array Value) : M Value := do
  let (_, m) ← openMap v
  let pat ← (← needBuf a[0]!).bytes
  let clip (n : Int) : Nat := (max 0 (min (if n < 0 then n + m.size else n) m.size)).toNat
  let i := clip (← if a[1]! matches .unbound then pure (m.pos : Int) else ssize a[1]!)
  let j := clip (← if a[2]! matches .unbound then pure (m.size : Int) else ssize a[2]!)
  let (_, m) ← openMap v
  if j < i then return .int (-1)
  let b ← m.read i (j - i)
  match if rev then rfindBytes b pat (b.size - pat.size) else findBytes b pat 0 with
  | some k => if pat.size > b.size then return .int (-1) else return .int (i + k : Nat)
  | none => return .int (-1)

def initMmap : BaseIO Unit := do
  regNew mmapT "fileno, length, flags=, prot=, access=, offset=" newMap "function"
  regBuffer mmapT true (fun v => do
    let (c, m) ← openMap v
    let raw : RawMem := { size := m.size, read := fun i n => do (← c.get).read i n, write := fun i b => do (← c.get).write i b, addr := some (return (← c.get).addr) }
    return { owner := v, store := .mem raw, token := some (← exportOf m.key), shape := #[m.size], strides := #[1], ro := m.access == 1 })
  regS mmapT "close" "" fun v _ => do closeMap (← payload Map v); return .none
  regEnd mmapT fun v => do closeMap (← payload Map v); return .none
  regS mmapT "__enter__" "" fun v _ => do discard <| openMap v; return v
  reg mmapT "__exit__" fun a _ => do closeMap (← payload Map a[0]!); return .none
  regGet mmapT "closed" fun v => do return .bool ((← (← payload Map v).get).addr == 0)
  regS mmapT "find" "sub, start=, end=, /" (mapFind false)
  regS mmapT "rfind" "sub, start=, end=, /" (mapFind true)
  regS mmapT "__len__" "" fun v _ => do return .int (← openMap v).2.size
  regS mmapT "tell" "" fun v _ => do return .int (← openMap v).2.pos
  regS mmapT "size" "" fun v _ => do
    let (_, m) ← openMap v
    let st ← room 144
    discard <| sys "fstat" #[.i m.fd, .b st]
    return .int (i64 st (plat 48 96))
  regS mmapT "read_byte" "" fun v _ => do
    let (c, m) ← openMap v
    if m.pos ≥ m.size then valueError "read byte out of range"
    c.modify ({ · with pos := m.pos + 1 })
    return .int (← m.read m.pos 1)[0]!.toNat
  regS mmapT "read" "n=, /" fun v a => do
    let (c, m) ← openMap v
    let left := m.size - m.pos
    let n ← match a[0]! with | .unbound | .none => pure (-1) | x => ssize x
    discard <| openMap v
    let n := if n < 0 || n > left then left else n.toNat
    c.modify ({ · with pos := m.pos + n })
    return .bytes (← m.read m.pos n)
  regS mmapT "readline" "" fun v _ => do
    let (c, m) ← openMap v
    let left := m.size - m.pos
    if left == 0 then return .bytes .empty
    let p := m.addr + m.pos.toUSize
    let e ← Ffi.c "memchr" #[.p p, .i 10, .i left]
    let n := if e == 0 then left else (e - toI p + 1).toNat
    c.modify ({ · with pos := m.pos + n })
    return .bytes (← m.read m.pos n)
  regS mmapT "write" "bytes, /" fun v a => do
    let (c, m) ← openMap v
    let b ← (← needBuf a[0]!).bytes
    writable m
    if m.pos + b.size > m.size then valueError "data out of range"
    discard <| openMap v
    m.write m.pos b
    c.modify ({ · with pos := m.pos + b.size })
    return .int b.size
  regS mmapT "write_byte" "byte, /" fun v a => do
    let (c, m) ← openMap v
    let n ← index a[0]!
    if n < 0 then raise "OverflowError" "unsigned byte integer is less than minimum"
    if n > 255 then raise "OverflowError" "unsigned byte integer is greater than maximum"
    writable m
    discard <| openMap v
    if m.pos ≥ m.size then valueError "write byte out of range"
    m.write m.pos ⟨#[n.toNat.toUInt8]⟩
    c.modify ({ · with pos := m.pos + 1 })
    return .none
  regS mmapT "resize" "newsize, /" fun v a => do
    let (c, m) ← openMap v
    let n ← ssize a[0]!
    discard <| openMap v
    if ← exported m.key then raise "BufferError" "mmap can't resize with extant buffers exported."
    if m.access == 1 || m.access == 3 then typeError "mmap can't resize a readonly or copy-on-write memory map."
    if n < 0 || n + m.offset > 0x7FFFFFFFFFFFFFFF then valueError "new size out of range"
    if isMac then raise "SystemError" "mmap: resizing not available--no mremap()"
    if m.fd != -1 then if (← ci "ftruncate" #[.i m.fd, .i (m.offset + n)]) == -1 then osErr
    let p ← Ffi.c "mremap" #[.p m.addr, .i m.size, .i n, .i 1]
    if p == -1 then osErr
    c.modify ({ · with addr := usz p, size := n.toNat })
    return .none
  regS mmapT "flush" "offset=, size=, /" fun v a => do
    let (_, m) ← openMap v
    let o ← if a[0]! matches .unbound then pure 0 else ssize a[0]!
    let n ← if a[1]! matches .unbound then pure (m.size : Int) else ssize a[1]!
    discard <| openMap v
    if n < 0 || o < 0 || m.size - o < n then valueError "flush values out of range"
    if m.access == 1 || m.access == 3 then return .none
    sys0 "msync" #[.p (m.addr + usz o), .i n, .i (plat 4 0x10)]
  regS mmapT "seek" "pos, whence=, /" fun v a => do
    let (c, m) ← openMap v
    let d ← ssize a[0]!
    let p ← match ← (if a[1]! matches .unbound then pure 0 else cInt a[1]!) with
      | 0 => pure d
      | 1 => pure (m.pos + d)
      | 2 => pure (m.size + d)
      | _ => valueError "unknown seek type"
    if p < 0 || p > m.size then valueError "seek out of range"
    c.modify ({ · with pos := p.toNat })
    return .none
  regS mmapT "move" "dest, src, count, /" fun v a => do
    let (_, m) ← openMap v
    let (d, s, n) := (← ssize a[0]!, ← ssize a[1]!, ← ssize a[2]!)
    writable m
    discard <| openMap v
    if d < 0 || s < 0 || n < 0 || m.size - d < n || m.size - s < n then valueError "source, destination, or count out of range"
    discard <| Ffi.c "memmove" #[.p (m.addr + usz d), .p (m.addr + usz s), .i n]
    return .none
  regS mmapT "madvise" "option, start=, length=, /" fun v a => do
    let (_, m) ← openMap v
    let o ← cInt a[0]!
    let s ← if a[1]! matches .unbound then pure 0 else ssize a[1]!
    let n ← if a[2]! matches .unbound then pure (m.size : Int) else ssize a[2]!
    discard <| openMap v
    if s < 0 || s ≥ m.size then valueError "madvise start out of bounds"
    if n < 0 then valueError "madvise length invalid"
    if s + n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "madvise length too large"
    sys0 "madvise" #[.p (m.addr + usz s), .i (min n (m.size - s)), .i o]
  regS mmapT "__repr__" "" fun v _ => do
    let m ← (← payload Map v).get
    let n ← if isCls (typeOf v) mmapT then pure "mmap.mmap" else typeName v
    if m.addr == 0 then return mkText s!"<{n} closed=True>"
    return mkText s!"<{n} closed=False, access={["ACCESS_DEFAULT", "ACCESS_READ", "ACCESS_WRITE", "ACCESS_COPY"][m.access]!}, length={m.size}, pos={m.pos}, offset={m.offset}>"
  regS mmapT "__sizeof__" "" fun _ _ => return .int 88
  let pos (m : Map) (i : Int) : M Nat := do
    let j := if i < 0 then i + m.size else i
    if j < 0 || j ≥ m.size then indexError "mmap index out of range"
    return j.toNat
  regS mmapT "__getitem__" "key, /" fun v a => do
    let (_, m) ← openMap v
    match a[0]! with
    | .slice x y z =>
      let (x, y, z) ← sliceNums x y z
      let (_, m) ← openMap v
      let (s, st, n) ← sliceSpan x y z m.size
      if n == 0 then return .bytes .empty
      sizeOk n
      if st == 1 then return .bytes (← m.read s.toNat n)
      let lo := min s (s + st * (n - 1 : Nat))
      -- a long step: one byte at a time, and not all that lies between
      if st.natAbs > 64 then return .bytes (← (List.range n).foldlM (fun (o : ByteArray) (i : Nat) => return o.push (← m.read (s + st * i).toNat 1)[0]!) .empty)
      sizeOk (st.natAbs * (n - 1) + n)
      let b ← m.read lo.toNat ((st.natAbs * (n - 1)) + 1)
      return .bytes ((Array.range n).foldl (fun (o : ByteArray) (i : Nat) => o.push b[(s + st * i - lo).toNat]!) .empty)
    | k =>
      let some i ← index? k | typeError "mmap indices must be integers"
      let (_, m) ← openMap v
      return .int (← m.read (← pos m i) 1)[0]!.toNat
  regS mmapT "__setitem__" "key, value, /" fun v a => do
    let (_, m) ← openMap v
    writable m
    match a[0]! with
    | .slice x y z =>
      let (x, y, z) ← sliceNums x y z
      let b ← (← needBuf a[1]!).bytes
      let (_, m) ← openMap v
      let (s, st, n) ← sliceSpan x y z m.size
      if b.size != n then indexError "mmap slice assignment is wrong size"
      if st == 1 then m.write s.toNat b
      else for i in [0:n] do m.write (s + st * i).toNat (b.extract i (i + 1))
    | k =>
      let some i ← index? k | typeError "mmap indices must be integers"
      let (_, m) ← openMap v
      let p ← pos m i
      let some x ← index? a[1]! | typeError "mmap item value must be an int"
      if x < 0 || x > 255 then valueError "mmap item value must be in range(0, 256)"
      -- it may be smaller now
      let (_, m) ← openMap v
      m.write (← pos m p) ⟨#[x.toNat.toUInt8]⟩
    return .none
  regS mmapT "__delitem__" "key, /" fun v a => do
    writable (← openMap v).2
    typeError (if a[0]! matches .slice .. then "mmap object doesn't support slice deletion" else "mmap doesn't support item deletion")
  defMod "mmap" do return (Consts.parse "mmap").map (fun (k, n) => (k, Value.int n)) ++ [("mmap", mmapT), ("error", excT "OSError")]

-- ============================================================
-- _multiprocessing, _posixshmem
-- ============================================================

structure Sem where
  handle : USize
  /-- 0 for a recursive mutex, 1 for a semaphore -/
  kind : Int
  count : Int := 0
  owner : Nat := 0
  max : Int
  name : Value
  deriving Nonempty

initialize semT : Value ← do
  let t ← mkCls "_multiprocessing" "SemLock"
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t

def cName (v : Value) (fn arg : String) : M ByteArray := do
  let some s := v.prim.text? | typeError s!"{fn}() argument {arg} must be str, not {← typeName v}"
  noNul (← fsEncode s)

/-- `sem_timedwait`, which macOS lacks: it is tried again and again, less and less often. -/
partial def semTimedWait (h : USize) (stop : Int) (us : Int := 0) : M Int := do
  if !isMac then return ← blockingInt "sem_timedwait" #[.p h, .b (struct [(stop / 1000000000, 8), (stop % 1000000000, 8)])]
  let r ← ci "sem_trywait" #[.p h]
  if r == 0 || (← errno) != 35 then return r
  let left := (stop - (← clockNs 0)) / 1000
  if left ≤ 0 then
    discard <| errnoOp 1 60
    return -1
  let us := min left (min (us + 1000) 20000)
  if (← blockingInt "usleep" #[.i us]) != 0 then return -1
  semTimedWait h stop us

partial def semAcquire (v : Value) (block : Bool) (timeout : Value) : M Value := do
  let c ← payload Sem v
  let s ← c.get
  let me ← ident
  if s.kind == 0 && s.count > 0 && s.owner == me then
    c.modify fun s => { s with count := s.count + 1 }
    return .bool true
  let deadline ← match timeout with
    | .none => pure none
    | t => do
      let n := (← clockNs 0) + (← floatToInt (max (← toFloat t) 0 * 1e9))
      pure (some n)
  let h := Arg.p s.handle
  let rec go (first : Bool) : M Bool := do
    let r ← if first then ci "sem_trywait" #[h] else match deadline with
      | none => blockingInt "sem_wait" #[h]
      | some d => semTimedWait s.handle d
    if r == 0 then return true
    match linuxErr (← errno) with
    | 4 => (← signalHook.get); go first
    | 11 => if block then go false else return false
    | 110 => return false
    | _ => osErr
  if !(← go true) then return .bool false
  c.modify fun s => { s with count := s.count + 1, owner := me }
  return .bool true

def semValue (s : Sem) : M Int := do
  if isMac then raise "NotImplementedError" ""
  let b ← room 4
  if (← ci "sem_getvalue" #[.p s.handle, .b b]) < 0 then osErr
  return i32 b 0

def semRelease (v : Value) : M Value := do
  let c ← payload Sem v
  let s ← c.get
  if s.kind == 0 then
    if !(s.count > 0 && s.owner == (← ident)) then raise "AssertionError" "attempt to release recursive lock not owned by thread"
    if s.count > 1 then
      c.modify fun s => { s with count := s.count - 1 }
      return .none
  else if isMac then
    -- the value cannot be read: only a lock is checked, by taking it
    if s.max == 1 then
      if (← ci "sem_trywait" #[.p s.handle]) == 0 then
        if (← ci "sem_post" #[.p s.handle]) < 0 then osErr
        valueError "semaphore or lock released too many times"
      else if (← errno) != 35 then osErr
  else if (← semValue s) ≥ s.max then valueError "semaphore or lock released too many times"
  if (← ci "sem_post" #[.p s.handle]) < 0 then osErr
  c.modify fun s => { s with count := s.count - 1 }
  return .none

def initMp : BaseIO Unit := do
  regNew semT "kind, value, maxvalue, name, unlink" fun cls a => do
    let (kind, value, mx) := (← cInt a[0]!, ← cInt a[1]!, ← cInt a[2]!)
    let nm ← cName a[3]! "SemLock" "'name'"
    let unlink ← truthy a[4]!
    if kind != 0 && kind != 1 then valueError "unrecognized kind"
    let h ← c "sem_open" #[z nm, .i (plat 0o300 0xA00), .i 0o600, .i value]
    if h == plat 0 (-1) then osErr
    if unlink then if (← ci "sem_unlink" #[z nm]) < 0 then osErr
    mkInst cls ({ handle := usz h, kind, max := mx, name := if unlink then .none else a[3]! } : Sem)
  regSClass semT "_rebuild" "handle, kind, maxvalue, name, /" fun cls a => do
    let h ← if a[3]! matches .none then index a[0]! else do
      let h ← c "sem_open" #[z (← cName a[3]! "_rebuild" "4"), .i 0]
      if h == plat 0 (-1) then osErr
      pure h
    mkInst cls ({ handle := usz h, kind := ← cInt a[1]!, max := ← cInt a[2]!, name := a[3]! } : Sem)
  regS semT "acquire" "block=, timeout=" fun v a => do semAcquire v (← optBool a[0]! true) (dUnb a[1]! .none)
  regS semT "release" "" fun v _ => semRelease v
  regS semT "__enter__" "" fun v _ => semAcquire v true .none
  regS semT "__exit__" "exc_type=, exc_value=, exc_tb=, /" fun v _ => semRelease v
  let st (v : Value) : M Sem := do (← payload Sem v).get
  regS semT "_count" "" fun v _ => do return .int (← st v).count
  regS semT "_is_mine" "" fun v _ => do let s ← st v; return .bool (s.count > 0 && s.owner == (← ident))
  regS semT "_get_value" "" fun v _ => do return .int (max 0 (← semValue (← st v)))
  regS semT "_is_zero" "" fun v _ => do
    if isMac then
      let h := (← st v).handle
      if (← ci "sem_trywait" #[.p h]) < 0 then if (← errno) == 35 then return .bool true else osErr
      if (← ci "sem_post" #[.p h]) < 0 then osErr
      return .bool false
    return .bool ((← semValue (← st v)) == 0)
  regS semT "_after_fork" "" fun v _ => do (← payload Sem v).modify ({ · with count := 0 }); return .none
  regEnd semT fun v => do
    let c ← payload Sem v
    let s ← c.get
    if s.handle != 0 then discard <| c? "sem_close" #[.p s.handle]
    c.modify ({ · with handle := 0 })
    return .none
  regGet semT "handle" (fun v => do return .int (toI (← st v).handle)) (member := true)
  regGet semT "kind" (fun v => do return .int (← st v).kind) (member := true)
  regGet semT "maxvalue" (fun v => do return .int (← st v).max) (member := true)
  regGet semT "name" (fun v => do return (← st v).name) (member := true)
  regV semT "SEM_VALUE_MAX" (.int (plat 2147483647 32767))
  defMod "_multiprocessing" do
    return [("SemLock", semT), ("flags", ← mkDict (Dict.ofStrs [("HAVE_SEM_OPEN", .int 1), (plat "HAVE_SEM_TIMEDWAIT" "HAVE_BROKEN_SEM_GETVALUE", .int 1)])),
      ← fnS "_multiprocessing" "sem_unlink" "name, /" fun a => do
        if (← ci "sem_unlink" #[z (← cName a[0]! "sem_unlink" "1")]) < 0 then osErr
        return .none]
  defMod "_posixshmem" do
    return [← fnS "_posixshmem" "shm_open" "path, flags, mode=" fun a => do
        let m ← if a[2]! matches .unbound then pure 0o777 else cInt a[2]!
        return .int (int32 (← sys "shm_open" #[z (← cName a[0]! "shm_open" "'path'"), .i (← cInt a[1]!), .i m] a[0]!)),
      ← fnS "_posixshmem" "shm_unlink" "path" fun a => do sys0 "shm_unlink" #[z (← cName a[0]! "shm_unlink" "'path'")] a[0]!]

-- ============================================================
-- _crypt, spwd
-- ============================================================

/-- `crypt` of the system's libcrypt, if it is installed. -/
initialize cryptAddr : Cell (Option USize) ← mkCell none
def findCrypt : BaseIO (Option USize) := do
  if let some p := ← cryptAddr.get then return if p == 0 then none else some p
  -- macOS has it in its C library
  let mut r : Int ← if isMac then pure (toI ((← sym? "crypt").getD 0)) else pure 0
  for f in ["libcrypt.so.1", "libcrypt.so.2"] do
    if r == 0 then
      let h := (← c? "dlopen" #[z f.toUTF8, .i 2]).getD 0
      if h != 0 then r := (← c? "dlsym" #[.i h, z "crypt".toUTF8]).getD 0
  cryptAddr.set (some (usz r))
  return if r == 0 then none else some (usz r)

def spFields : List String := "sp_namp sp_pwdp sp_lstchg sp_min sp_max sp_warn sp_inact sp_expire sp_flag sp_nam sp_pwd".splitOn " "
initialize spwdT : Value ← mkStructSeq "spwd" "struct_spwd" spFields 9
def spAt (p : Int) : M Value := do
  let b ← memRead (usz p) 72
  let s (o : Nat) : M Value := do if u64 b o == 0 then return .none else return mkText (fsDecode (← cstrAt (u64 b o).toUSize))
  let i (o : Nat) : Value := .int (i64 b o)
  structSeq spwdT 9 #[← s 0, ← s 8, i 16, i 24, i 32, i 40, i 48, i 56, i 64, ← s 0, ← s 8]

def initOld : BaseIO Unit := do
  nativeCond.modify (·.insert "_crypt" (return (← findCrypt).isSome))
  defMod "_crypt" do
    return [← fnS "_crypt" "crypt" "word, salt, /" fun a => do
      let w ← cName a[0]! "crypt" "1"
      let s ← cName a[1]! "crypt" "2"
      let some f ← findCrypt | raise "NotImplementedError" "crypt() needs the system's libcrypt, which is not installed"
      let p ← callAddr f #[z w, z s]
      if p == 0 then osErr
      return mkText (fsDecode (← cstrAt (usz p)))]
  if !isMac then defMod "spwd" do
    issue "DeprecationWarning" "'spwd' is deprecated and slated for removal in Python 3.13"
    return [("struct_spwd", spwdT),
      ← fnS "spwd" "getspnam" "arg, /" fun a => do
        let p ← c "getspnam" #[z (← cName a[0]! "getspnam" "")]
        if p == 0 then if (← errno) != 0 then osErr else keyError (.lit "getspnam(): name not found")
        spAt p,
      ← fnS "spwd" "getspall" "" fun _ => do
        discard <| c "setspent"
        let mut out := #[]
        repeat
          let p ← c "getspent"
          if p == 0 then break
          out := out.push (← spAt p)
        discard <| c "endspent"
        mkList out]

initialize
  initMmap
  initMp
  initOld

end LeanPython.VM.MmapMod
