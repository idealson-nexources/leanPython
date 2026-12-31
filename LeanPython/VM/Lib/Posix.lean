/- `posix` and `errno`. -/
import LeanPython.VM.Vfs
import LeanPython.VM.Memview
import LeanPython.VM.Lib.Consts
set_option autoImplicit false
set_option maxRecDepth 4000

namespace LeanPython.VM
open Ffi

/-- Path given to a system call: bytes, whether results are bytes, descriptor instead of a path, and the object for messages. -/
structure Path where
  b : ByteArray := .empty
  isB : Bool := false
  fd : Option Int := none
  v : Value := .none

def fspathV (v : Value) : M Value := do
  match v.prim with
  | .str _ | .wide _ | .bytes _ => return v
  | _ =>
    let some f ← special v "__fspath__" | typeError s!"expected str, bytes or os.PathLike object, not {← typeName v}"
    let r ← call f #[v]
    match r.prim with
    | .str _ | .wide _ | .bytes _ => return r
    | _ => typeError s!"expected {← typeName v}.__fspath__() to return str or bytes, not {← typeName r}"

def noNul (b : ByteArray) (what : String := "embedded null character") : M ByteArray := do
  if b.data.contains 0 then valueError what
  return b

/-- `PyUnicode_FSConverter`: other words than those of `pathOf`. -/
def fsPath (v : Value) : M Path := do
  match (← fspathV v).prim with
  | .str s | .wide s => return { b := ← noNul (← fsEncode s) "embedded null byte", v }
  | .bytes b => return { b := ← noNul b "embedded null byte", isB := true, v }
  | _ => return { v }

/-- Argument naming a file; `v` is then what an object of `os.PathLike` gave: errors and audit events name this, not the object. -/
def pathOf (v : Value) (fn : String) (arg : String := "path") (fd none : Bool := false) : M Path := do
  let bad {α : Type} (v : Value) : M α := do
    typeError s!"{fn}: {arg} should be {if fd && none then "string, bytes, os.PathLike, integer or None" else if fd then "string, bytes, os.PathLike or integer" else if none then "string, bytes, os.PathLike or None" else "string, bytes or os.PathLike"}, not {← typeName v}"
  match v.prim with
  | .str s | .wide s => return { b := ← noNul (← fsEncode s) s!"{fn}: embedded null character in {arg}", v }
  | .bytes b => return { b := ← noNul b s!"{fn}: embedded null character in {arg}", isB := true, v }
  | .none | .unbound => if none then return { b := ".".toUTF8 } else bad v
  | _ =>
    if fd then if (← special v "__index__").isSome then
      return { fd := some (← cInt v), v }
    let some f ← special v "__fspath__" | bad v
    let r ← call f #[v]
    match r.prim with
    | .str s | .wide s => return { b := ← noNul (← fsEncode s) s!"{fn}: embedded null character in {arg}", v := r }
    | .bytes b => return { b := ← noNul b s!"{fn}: embedded null character in {arg}", isB := true, v := r }
    | _ => typeError s!"expected {← typeName v}.__fspath__() to return str or bytes, not {← typeName r}"

def AT_FDCWD : Int := if isMac then -2 else -100
def dirFd (v : Value) : M Int := do
  match v with
  | .unbound | .none => return AT_FDCWD
  | v => if (← special v "__index__").isNone then typeError s!"argument should be integer or None, not {← typeName v}" else cInt v

def nameOf (p : Path) (b : ByteArray) : Value := if p.isB then .bytes b else mkText (fsDecode b)

/-- File descriptor, or the result of `fileno()`. -/
def fdArg (v : Value) : M Int := do
  match v.prim with
  | .int n => small n
  | .bool _ => cInt v
  | _ =>
    let some f ← tryAttr v "fileno" | typeError "argument must be an int, or have a fileno() method."
    let r ← call f #[]
    let .int n := r.prim | typeError "fileno() returned a non-integer"
    small n
where small (n : Int) : M Int := do
  if n > 0x7FFFFFFF || n < -0x80000000 then raise "OverflowError" "Python int too large to convert to C int"
  return n
def fdPos (v : Value) : M Int := do
  let n ← fdArg v
  if n < 0 then valueError s!"file descriptor cannot be a negative integer ({n})"
  return n

initialize statT : Value ← mkStructSeq "os" "stat_result" (["st_mode", "st_ino", "st_dev", "st_nlink", "st_uid", "st_gid", "st_size", "$1", "$2", "$3",
  "st_atime", "st_mtime", "st_ctime", "st_atime_ns", "st_mtime_ns", "st_ctime_ns", "st_blksize", "st_blocks", "st_rdev"] ++ if isMac then ["st_flags", "st_gen", "st_birthtime"] else []) 10 3
initialize statvfsT : Value ← mkStructSeq "os" "statvfs_result" ["f_bsize", "f_frsize", "f_blocks", "f_bfree", "f_bavail", "f_files", "f_ffree", "f_favail", "f_flag", "f_namemax", "f_fsid"] 10
initialize timesT : Value ← mkStructSeq "posix" "times_result" ["user", "system", "children_user", "children_system", "elapsed"] 5
initialize unameT : Value ← mkStructSeq "posix" "uname_result" ["sysname", "nodename", "release", "version", "machine"] 5
initialize waitidT : Value ← mkStructSeq "posix" "waitid_result" ["si_pid", "si_uid", "si_signo", "si_status", "si_code"] 5
initialize termSizeT : Value ← mkStructSeq "os" "terminal_size" ["columns", "lines"] 2
initialize schedParamT : Value ← mkStructSeq "posix" "sched_param" ["sched_priority"] 1
initialize rusageT : Value ← mkStructSeq "resource" "struct_rusage" ["ru_utime", "ru_stime", "ru_maxrss", "ru_ixrss", "ru_idrss", "ru_isrss", "ru_minflt", "ru_majflt",
  "ru_nswap", "ru_inblock", "ru_oublock", "ru_msgsnd", "ru_msgrcv", "ru_nsignals", "ru_nvcsw", "ru_nivcsw"] 16
initialize dirEntryT : Value ← mkCls "posix" "DirEntry"
initialize scandirT : Value ← mkCls "posix" "ScandirIterator"

def secs (s : Int) (ns : Nat) : Float := Float.ofInt s + ns.toFloat * 1e-9
def makedev (ma mi : Nat) : Nat := if isMac then ((ma &&& 0xff) <<< 24) ||| (mi &&& 0xffffff) else ((ma &&& 0xfff) <<< 8) ||| (mi &&& 0xff) ||| ((mi &&& 0xffffff00) <<< 12) ||| ((ma &&& 0xfffff000) <<< 32)

/-- `struct stat` of macOS, put in the places where `statx` writes; after them, from 144 on: `st_dev`, `st_rdev`, `st_flags`, `st_gen`. -/
def statOfMac (s : ByteArray) : BaseIO ByteArray := do
  let mut b := zeroPad .empty 256
  for (src, dst, n) in [(112, 4, 4), (6, 16, 2), (16, 20, 4), (20, 24, 4), (4, 28, 2), (8, 32, 8), (96, 40, 8), (104, 48, 8), (32, 64, 12), (80, 80, 12), (64, 96, 12),
      (48, 112, 12), (0, 144, 4), (24, 148, 4), (116, 152, 4), (120, 156, 4)] do b := s.copySlice src b dst n
  return b
/-- Buffer of `statx`; `none` when the call fails. -/
def statRaw (dir : Int) (p : ByteArray) (flags : Int) : M (Option ByteArray) := do
  if p.size > 0 then match ← Vfs.find p with
    | none => pure ()
    | some (some n, id) => return some (Vfs.stat n id)
    | some (none, _) => discard <| ci "access" #[z "/nonexistent/x".toUTF8, .i 0]; return none
  let b ← room 256
  if isMac then
    let r ← if flags == 0x1000 then ci "fstat" #[.i dir, .b b] else ci "fstatat" #[.i (if dir == -100 then -2 else dir), z p, .b b, .i (if flags == 0x100 then 0x20 else 0)]
    if r == -1 then return none else return some (← statOfMac b)
  let r ← ci "statx" #[.i dir, z p, .i flags, .i 0x7ff, .b b]
  return if r == -1 then none else some b
def statMode (b : ByteArray) : Nat := getN b 28 2
def statSize (b : ByteArray) : Nat := u64 b 40
def statIno (b : ByteArray) : Nat := u64 b 32
def statDev (b : ByteArray) : Int := if isMac then i32 b 144 else makedev (u32 b 136) (u32 b 140)
def statRes (b : ByteArray) : BaseIO Value := do
  let t (o : Nat) : Int × Nat := (i64 b o, u32 b (o + 8))
  let (a, m, c) := (t 64, t 112, t 96)
  let ns (x : Int × Nat) : Value := .int (x.1 * 1000000000 + x.2)
  let i (n : Nat) : Value := .int n
  structSeq statT 10 (#[i (statMode b), i (statIno b), .int (statDev b), i (u32 b 16), i (u32 b 20), i (u32 b 24), i (statSize b), .int a.1, .int m.1, .int c.1,
    .float (secs a.1 a.2), .float (secs m.1 m.2), .float (secs c.1 c.2), ns a, ns m, ns c, i (u32 b 4), i (u64 b 48)] ++ if isMac then #[.int (i32 b 148), i (u32 b 152), i (u32 b 156), .float (secs (i64 b 80) (u32 b 88))]
      else #[i (makedev (u32 b 128) (u32 b 132))])
def statPath (p : Path) (dir : Int) (follow : Bool) : M Value := do
  let r ← match p.fd with
    | some fd => statRaw fd .empty 0x1000
    | none => statRaw dir p.b (if follow then 0 else 0x100)
  match r with
  | some b => statRes b
  | none => osErr p.v

/-- Array of C strings; the strings must be kept alive with the result. -/
def cstrArray (xs : Array ByteArray) : BaseIO (ByteArray × Array ByteArray) := do
  let keep := xs.map (·.push 0)
  let mut a := ByteArray.empty
  for x in keep do a := a ++ leBytes (toI (← dataPtr x)) 8
  return (a ++ leBytes 0 8, keep)

structure DirEnt where
  dir : Path
  name : ByteArray
  type : Nat
  ino : Nat
  stat : Option Value := none
  lstat : Option Value := none
instance : Nonempty DirEnt := ⟨⟨{}, .empty, 0, 0, none, none⟩⟩

def DirEnt.path (d : DirEnt) : Value :=
  if d.dir.fd.isSome then nameOf d.dir d.name else
  if d.dir.v matches .none | .unbound then nameOf d.dir ("./".toUTF8 ++ d.name) else
  nameOf d.dir ((if d.dir.b.size > 0 && d.dir.b[d.dir.b.size - 1]! == 47 then d.dir.b else d.dir.b.push 47) ++ d.name)

/-- A directory that is read: what `opendir` gives. -/
structure DirScan where
  dir : Path
  /-- The descriptor, or the `DIR*` on macOS; -1 for a directory of the embedded library, all of which is in `rest`. -/
  fd : Int := -1
  opened : Bool := true
  /-- What was read and not given yet, the last one first: name, type, inode. -/
  rest : Array (ByteArray × Nat × Nat) := #[]
instance : Nonempty DirScan := ⟨{ dir := {} }⟩

def openDir (p : Path) : M DirScan := do
  if p.fd.isNone then match ← Vfs.find p.b with
    | none => pure ()
    | some (none, _) => osErrN 2 p.v
    | some (some (.file _), _) => osErrN 20 p.v
    | some (some (.dir es), id) => return { dir := p, rest := (es.mapIdx fun i (n, d) => (n.toUTF8, if d then 4 else 8, id + i + 1)).reverse }
  let fd ← match p.fd with
    | some fd => do let n ← ci "dup" #[.i fd]; if n == -1 then osErr else pure n
    | none => sys "open" #[z p.b, .i (if isMac then 0x1100000 else 0o2200000)] p.v
  if isMac then
    let d ← c "fdopendir" #[.i (int32 fd)]
    if d == 0 then
      let e ← errno
      discard <| c "close" #[.i (int32 fd)]
      osErrN e p.v
    return { dir := p, fd := d }
  return { dir := p, fd := int32 fd }
/-- A descriptor of the program is left at the beginning, as by `rewinddir`. -/
def closeDir (s : DirScan) : M Unit := do
  if !s.opened || s.fd == -1 then return
  if isMac then
    if s.dir.fd.isSome then discard <| c "rewinddir" #[.i s.fd]
    discard <| c "closedir" #[.i s.fd]
  else
    if s.dir.fd.isSome then discard <| c "lseek" #[.i s.fd, .i 0, .i 0]
    discard <| c "close" #[.i s.fd]
/-- The next names, the last one first: as many as `readdir` of glibc reads at once, one on macOS; none at the end. -/
partial def moreDir (s : DirScan) : M (Array (ByteArray × Nat × Nat)) := do
  if s.fd == -1 then return #[]
  let mut out := #[]
  if isMac then
    let q ← c "readdir" #[.i s.fd]
    if q == 0 then
      let e ← errno
      if e != 0 then osErrN e s.dir.v
      return #[]
    let e ← memAt (usz q) 21
    let name ← memRead (usz q + 21) (getN e 18 2)
    if !(name.data == #[46] || name.data == #[46, 46]) then out := out.push (name, (e[20]!).toNat, u64 e 0)
  else
    let buf ← room 32768
    let n ← c "getdents64" #[.i s.fd, .b buf, .i 32768]
    if n < 0 then osErrN (← errno) s.dir.v
    if n == 0 then return #[]
    let cur := buf.extract 0 n.toNat
    let mut o := 0
    while Nat.blt o cur.size do
      let len := getN cur (o + 16) 2
      if len == 0 then break
      let name := upToNul (cur.extract (o + 19) (o + len))
      if !(name.data == #[46] || name.data == #[46, 46]) then out := out.push (name, (cur[o + 18]!).toNat, u64 cur o)
      o := o + len
  -- nothing but `.` and `..`
  if out.isEmpty then moreDir s else return out.reverse

/-- Contents of a directory: name, type, inode. -/
def readDir (p : Path) : M (Array (ByteArray × Nat × Nat)) := do
  let s ← openDir p
  let mut out := s.rest.reverse
  try
    repeat
      let more ← moreDir s
      if more.isEmpty then break
      out := out ++ more.reverse
  catch e => closeDir s; throw e
  closeDir s
  return out

/-- Read at most `n` bytes. -/
def fdRead (fd : Int) (n : Nat) : M ByteArray := do
  sizeOk n
  let b ← room n
  let r ← sys "read" #[.i fd, .b b, .i n]
  return b.extract 0 r.toNat
def fdWrite (fd : Int) (b : ByteArray) : M Nat := do return (← sys "write" #[.i fd, .b b, .i b.size]).toNat

def bufArg (v : Value) : M ByteArray := do
  match ← bytesOf? v with
  | some b => return b
  | none => typeError s!"a bytes-like object is required, not '{← typeName v}'"
/-- Store into a writable buffer, from its start. -/
def bufStore (v : Value) (b : ByteArray) : M Unit := do (← needWritable v).write b
def bufLen (v : Value) : M Nat := do return (← needWritable v).nbytes

initialize forkHooks : Cell (Array Value × Array Value × Array Value) ← mkCell (#[], #[], #[])
/-- Work of the runtime itself in a new process. Only the thread that forks goes on there, and it had its turn: what threads touch in
their turn is whole. What they touch at other times must need no lock (`Ffi.sym?`), or be made anew here before it is used: a lock taken by a
thread that is gone stays so. That is true of an `IO.Ref` too, where `get` and even `set` wait. -/
initialize afterForkChild : Cell (BaseIO Unit) ← mkCell (pure ())

/-- Threads of the process, 0 if nobody says it: 20th field of `/proc/self/stat`, or `task_threads` of macOS. Called before the runtime starts too
(`LibPython.lean`): no object of Lean. -/
@[extern c inline "({ size_t r_ = 0;\n%:ifdef __APPLE__\nextern unsigned mach_task_self_; extern int task_threads(unsigned, unsigned**, unsigned*); extern int mach_port_deallocate(unsigned, unsigned); extern int vm_deallocate(unsigned, size_t, size_t); \
  unsigned* l_; unsigned n_ = 0; if (task_threads(mach_task_self_, &l_, &n_) == 0) { r_ = n_; for (unsigned i_ = 0; i_ < n_; i_++) mach_port_deallocate(mach_task_self_, l_[i_]); vm_deallocate(mach_task_self_, (size_t)l_, n_ * 4); }\n%:else\n \
  extern int open(const char*, int, ...); extern long read(int, void*, size_t); extern int close(int); char b_[512]; int f_ = open(\"/proc/self/stat\", 0x80000); \
  long n_ = f_ < 0 ? 0 : read(f_, b_, 511); if (f_ >= 0) close(f_); b_[n_ > 0 ? n_ : 0] = 0; \
  char* p_ = 0; for (char* q_ = b_; *q_; q_++) if (*q_ == ')') p_ = q_; \
  int w_ = 2; for (; p_ && *p_ && w_ < 20; p_++) if (*p_ == ' ') w_++; \
  if (p_ && w_ == 20) for (; *p_ >= '0' && *p_ <= '9'; p_++) r_ = r_ * 10 + (*p_ - '0');\n%:endif\n(void)#1; r_; })"]
private opaque osThreadsPrim (u : Unit) : BaseIO USize
@[export lp_os_threads, noinline] def osThreads (u : Unit) : BaseIO USize := osThreadsPrim u
/-- A process, and how many of its threads belong to Lean's runtime: none in a process copied from it. Set where a program starts; 0 if nobody did. -/
initialize runtimeThreads : Cell (Int × Nat) ← mkCell (0, 0)
def myPid : BaseIO Int := do return int32 ((← c? "getpid" #[]).getD 0)
def countRuntime (n : Nat) : BaseIO Unit := do runtimeThreads.set (← myPid, n)
/-- Threads that this interpreter told to end and that are still there, where CPython waits for their end. -/
initialize leavingThreads : Cell (BaseIO Nat) ← mkCell (pure 0)

/-- Does the process have other threads than this one, those of the runtime apart? -/
def otherThreads : M Bool := do
  let n := (← osThreads ()).toNat
  let (pid, own) ← runtimeThreads.get
  if n > 0 && pid != 0 then
    let own := if pid == (← myPid) then own else 0
    return n > 1 + own + (← (← leavingThreads.get))
  let some m := (← rdDict sysModules).getStr? "threading" | return false
  let known ← pyLen (← getattr m "_active")
  return known + (← pyLen (← getattr m "_limbo")) > 1
/-- `warn_about_fork_with_threads`: an exception made of the warning is lost, for the child is there already. -/
def warnFork (name : String) : M Unit := do
  try
    if ← otherThreads then
      issue "DeprecationWarning" s!"This process (pid={← myPid}) is multi-threaded, use of {name}() may lead to deadlocks in the child."
  catch _ => pure ()

/-- May this interpreter copy the process? `alone`: only the main one may. -/
def canFork (alone := false) : M Unit := do
  if ← finalizing.get then raise "RuntimeError" "can't fork at interpreter shutdown"
  let i ← curInterp.get
  if alone then if i.id != 0 then raise "RuntimeError" "fork not supported for subinterpreters"
  if i.flags &&& 0x8000 == 0 then raise "RuntimeError" "fork not supported for isolated subinterpreters"
/-- Fork by `act`, with the hooks of `os.register_at_fork` around it; `name` is what a warning about other threads says. -/
def forkWith (name : Option String) (act : M Int) : M Int := do
  let (b, p, ch) ← forkHooks.get
  let run (fs : Array Value) : M Unit := do for f in fs do try discard <| call f #[] catch e => (← unraisableHook.get) e "Exception ignored in: " f
  run b.reverse
  io (do (← IO.getStdout).flush)
  -- a module half imported by another thread would stay so in the child
  acquireImport
  let r ← act
  let e ← errno
  -- in the parent, with the import lock and before the hooks, even if there is no child
  if r != 0 then if let some n := name then warnFork n
  releaseImport
  if r == 0 then (← afterForkChild.get)
  run (if r == 0 then ch else p)
  if r == -1 then osErrN e
  return r

def waitRusage (b : ByteArray) : BaseIO Value := do
  let tv (o : Nat) : Value := .float (Float.ofInt (i64 b o) + ((if isMac then i32 b (o + 8) else i64 b (o + 8)) |> Float.ofInt) * 1e-6)
  structSeq rusageT 16 (#[tv 0, tv 16] ++ (Array.range 14).map fun i => .int (i64 b (32 + 8 * i)))

def exitCode (st : Int) : Option Int :=
  let s := st.toNat
  if s &&& 0x7f == 0 then some ((s >>> 8) &&& 0xff : Nat)
  else if (s &&& 0xff) != 0x7f then some (-((s &&& 0x7f : Nat) : Int)) else none

partial def normpath (s : String) : String := Id.run do
  if s.isEmpty then return "."
  let n := (s.toList.takeWhile (· == '/')).length
  let init := if n == 2 then "//" else if n > 0 then "/" else ""
  let mut out : Array String := #[]
  for c in s.splitOn "/" do
    if c.isEmpty || c == "." then continue
    if c != ".." || (n == 0 && out.isEmpty) || out.back? == some ".." then out := out.push c
    else if !out.isEmpty then out := out.pop
  let r := init ++ "/".intercalate out.toList
  return if r.isEmpty then "." else r

def confName (table : String) (v : Value) : M Int := do
  match v.prim with
  | .int n => return n
  | .str s | .wide s => match (Consts.parse table).lookup s with
    | some n => return n
    | none => valueError "unrecognized configuration name"
  | _ => typeError "configuration names must be strings or integers"

def idArg (v : Value) (what : String) : M Int := do
  match ← index? v with
  | none => typeError s!"{what} should be integer, not {← typeName v}"
  | some n =>
    if n < -1 then raise "OverflowError" s!"{what} is less than minimum"
    if n > 0xFFFFFFFF then raise "OverflowError" s!"{what} is greater than maximum"
    return n

/-- The items of any sequence, by its length and its indexes. -/
def seqItems (v : Value) (msg : String) : M (Array Value) := do
  if isSeqV v then return ← toArr v
  if v.prim matches .dict _ || (← special v "__getitem__").isNone then typeError msg
  (Array.range (← pyLen v)).mapM fun (i : Nat) => getitem v (.int i)
/-- Arguments and environment of `exec`. -/
def argvOf (fn : String) (v : Value) : M (Array ByteArray) := do
  if !(v.prim matches .list _ | .tuple _) then typeError s!"{fn}() arg 2 must be a tuple or list"
  let xs ← toArr v
  if xs.isEmpty then valueError s!"{fn}() arg 2 must not be empty"
  let out ← xs.mapM fun x => return (← fsPath x).b
  if out[0]!.isEmpty then valueError s!"{fn}() arg 2 first element cannot be empty"
  return out
def envOf (v : Value) : M (Array ByteArray) := do
  discard <| pyLen v
  let ks ← keysOf v (← getattr v "keys")
  let vs ← keysOf v (← getattr v "values") "values"
  let mut out := #[]
  for k in ks, x in vs do
    let k := (← fsPath k).b
    let x := (← fsPath x).b
    if k.isEmpty || k.data.contains 61 then valueError "illegal environment variable name"
    out := out.push (k ++ "=".toUTF8 ++ x)
  return out

/-- File actions, attributes for `posix_spawn`. -/
def spawn (search : Bool) (a : Array Value) : M Value := do
  let fn := if search then "posix_spawnp" else "posix_spawn"
  let p ← pathOf a[0]! fn
  let a := a.set! 0 p.v
  if !(a[1]!.prim matches .list _ | .tuple _) then typeError s!"{fn}: argv must be a tuple or list"
  let args ← toArr a[1]!
  if args.isEmpty then valueError s!"{fn}: argv must not be empty"
  let args ← args.mapM fun x => return (← fsPath x).b
  if args[0]!.isEmpty then valueError s!"{fn}: argv first element cannot be empty"
  audit "os.posix_spawn" #[a[0]!, a[1]!, a[2]!]
  if !(a[2]!.prim matches .none) && (← special a[2]! "__getitem__").isNone then typeError s!"{fn}: environment must be a mapping object or None"  -- read anyway: `None` has no such attribute
  let env ← if a[2]! matches .none then pure none else pure (some (← envOf a[2]!))
  let fa ← room 80
  let at_ ← room 336
  let chk (r : Int) : M Unit := do if r != 0 then osErrN r a[0]!
  chk (← ci "posix_spawn_file_actions_init" #[.b fa])
  chk (← ci "posix_spawnattr_init" #[.b at_])
  let mut keep := #[]
  if !(a[3]! matches .unbound | .none) then
    for act in ← toArr a[3]! do
      let .tuple t := act.prim | typeError "Each file_actions element must be a non-empty tuple"
      if t.isEmpty then typeError "Each file_actions element must be a non-empty tuple"
      match ← index t[0]! with
      | 0 =>
        if t.size != 5 then typeError "A open file_action tuple must have 5 elements"
        let q ← pathOf t[2]! fn
        let qb := q.b.push 0
        keep := keep.push qb
        chk (← ci "posix_spawn_file_actions_addopen" #[.b fa, .i (← cInt t[1]!), .b qb, .i (← cInt t[3]!), .i (← cInt t[4]!)])
      | 1 =>
        if t.size != 2 then typeError "A close file_action tuple must have 2 elements"
        chk (← ci "posix_spawn_file_actions_addclose" #[.b fa, .i (← cInt t[1]!)])
      | 2 =>
        if t.size != 3 then typeError "A dup2 file_action tuple must have 3 elements"
        chk (← ci "posix_spawn_file_actions_adddup2" #[.b fa, .i (← cInt t[1]!), .i (← cInt t[2]!)])
      | _ => typeError "Unknown file_actions identifier"
  let mut flags := 0
  if !(a[4]! matches .unbound) then flags := flags ||| 2; chk (← ci "posix_spawnattr_setpgroup" #[.b at_, .i (← cInt a[4]!)])
  if ← optBool a[5]! false then flags := flags ||| 1
  if ← optBool a[6]! false then flags := flags ||| plat 0x80 0x400
  let sigs (v : Value) : M ByteArray := do
    let mut m := 0
    for s in ← toArr v do
      let n ← index s
      if n < 1 || n > plat 64 31 then valueError s!"signal number out of range [1; {plat 64 31}]"
      m := m ||| (1 <<< (n.toNat - 1))
    return leBytes m 128
  if !(a[7]! matches .unbound) then flags := flags ||| 8; chk (← ci "posix_spawnattr_setsigmask" #[.b at_, .b (← sigs a[7]!)])
  if !(a[8]! matches .unbound) then flags := flags ||| 4; chk (← ci "posix_spawnattr_setsigdefault" #[.b at_, .b (← sigs a[8]!)])
  if !(a[9]! matches .unbound | .none) then
    if isMac then raise "NotImplementedError" "The scheduler option is not supported in this system."
    let .tuple #[pol, par] := a[9]!.prim | typeError "A scheduler tuple must have two elements"
    if !(pol matches .none) then flags := flags ||| 0x20; chk (← ci "posix_spawnattr_setschedpolicy" #[.b at_, .i (← cInt pol)])
    flags := flags ||| 0x10
    chk (← ci "posix_spawnattr_setschedparam" #[.b at_, .b (leBytes (← index (← getattr par "sched_priority")) 4)])
  chk (← ci "posix_spawnattr_setflags" #[.b at_, .i flags])
  let (av, k1) ← cstrArray args
  let (ev, k2) ← cstrArray (env.getD #[])
  let envp ← match env with
    | some _ => pure (Arg.b ev)
    | none => match ← sym? "environ" with | some e => pure (Arg.p (← peek e)) | none => pure .null
  let pid ← room 8
  io (do (← IO.getStdout).flush)
  discard <| stackLimit 1
  let r ← ci fn #[.b pid, z p.b, .b fa, .b at_, .b av, envp]
  discard <| stackLimit 2
  if keep.size + k1.size + k2.size == 0 then return .none
  if r != 0 then osErrN r a[0]!
  return .int (i32 pid 0)

/-- `system` of the C library, which would give our limit of the stack to the command (`stackLimit`) or leave the first thread without it until the end. -/
partial def system (cmd : ByteArray) : M Int := do
  let ign := leBytes 1 152
  let (oint, oquit, old) := (← room 152, ← room 152, ← room 128)
  discard <| c "pthread_sigmask" #[.i (plat 0 1), .b (leBytes (1 <<< plat 16 19) 128), .b old]
  discard <| c "sigaction" #[.i 2, .b ign, .b oint]
  discard <| c "sigaction" #[.i 3, .b ign, .b oquit]
  let at_ ← room 336
  discard <| c "posix_spawnattr_init" #[.b at_]
  discard <| c "posix_spawnattr_setsigmask" #[.b at_, .b old]
  discard <| c "posix_spawnattr_setsigdefault" #[.b at_, .b (leBytes ((if u64 oint 0 == 1 then 0 else 2) + if u64 oquit 0 == 1 then 0 else 4) 128)]
  discard <| c "posix_spawnattr_setflags" #[.b at_, .i 12]
  let (av, keep) ← cstrArray #["sh".toUTF8, "-c".toUTF8, cmd]
  let envp ← match ← sym? "environ" with | some e => pure (Arg.p (← peek e)) | none => pure .null
  let pid ← room 8
  discard <| stackLimit 1
  let r ← ci "posix_spawn" #[.b pid, z "/bin/sh".toUTF8, .null, .b at_, .b av, envp]
  discard <| stackLimit 2
  let st ← room 8
  let rec wait : M Int := do
    if int32 (← blocking "waitpid" #[.i (i32 pid 0), .b st, .i 0]) == i32 pid 0 then return i32 st 0
    if (← errno) == 4 then wait else return -1
  let st ← if r != 0 || keep.isEmpty then pure 0x7F00 else wait
  discard <| c "sigaction" #[.i 2, .b oint, .null]
  discard <| c "sigaction" #[.i 3, .b oquit, .null]
  discard <| c "pthread_sigmask" #[.i (plat 2 3), .b old, .null]
  return st

def passwdStr (p : ByteArray) (o : Nat) : BaseIO Value := do
  let q := u64 p o
  if q == 0 then return .none else return mkText (fsDecode (← cstrAt q.toUSize))

def initPosix : BaseIO Unit := do
  let ent (v : Value) : M (Cell DirEnt) := payload DirEnt v
  regNoNew [dirEntryT]
  regStatic schedParamT "__new__" fun a kw => do
    let x ← bindSig "sched_param" "sched_param" (parseSig "sched_priority") (a.extract 1 a.size) kw
    structSeq schedParamT 1 #[x[0]!]
  reg schedParamT "__reduce__" fun a _ => do return .tuple #[schedParamT, .tuple (← toArr a[0]!)]
  regNoNew [scandirT]
  regGet dirEntryT "name" (fun v => do let e ← (← ent v).get; return nameOf e.dir e.name) none true
  regGet dirEntryT "path" (fun v => return (← (← ent v).get).path) none true
  regS dirEntryT "__fspath__" "" fun v _ => return (← (← ent v).get).path
  regS dirEntryT "__repr__" "" fun v _ => do let e ← (← ent v).get; return mkText s!"<DirEntry {← reprV (nameOf e.dir e.name)}>"
  regS dirEntryT "inode" "" fun v _ => return .int (← (← ent v).get).ino
  regClass dirEntryT "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  let entStat (v : Value) (follow : Bool) : M Value := do
    let c ← ent v
    let e ← c.get
    if follow && e.type != 10 && e.type != 0 then if let some s := e.lstat then return s
    if let some s := (if follow then e.stat else e.lstat) then return s
    let r ← match e.dir.fd with
      | some fd => statPath { b := e.name, v := e.path } fd follow
      | none => match e.path with
        | .str s | .wide s => statPath { b := ← fsEncode s, v := e.path } AT_FDCWD follow
        | .bytes b => statPath { b, v := e.path } AT_FDCWD follow
        | _ => return .none
    c.modify fun e => if follow then { e with stat := some r } else { e with lstat := some r }
    return r
  regS dirEntryT "stat" "*, follow_symlinks=" fun v a => do entStat v (← optBool a[0]! true)
  let test (v : Value) (follow : Bool) (dt mode : Nat) : M Value := do
    let e ← (← ent v).get
    if e.type != 0 && !(follow && e.type == 10) then return .bool (e.type == dt)
    try
      let s ← entStat v follow
      let .int m ← getattr s "st_mode" | return .bool false
      return .bool (m.toNat &&& 0o170000 == mode)
    catch x => if ← isExc x "FileNotFoundError" then return .bool false else throw x
  regS dirEntryT "is_dir" "*, follow_symlinks=" fun v a => do test v (← optBool a[0]! true) 4 0o040000
  regS dirEntryT "is_file" "*, follow_symlinks=" fun v a => do test v (← optBool a[0]! true) 8 0o100000
  regS dirEntryT "is_symlink" "" fun v _ => test v false 10 0o120000
  regS dirEntryT "is_junction" "" fun _ _ => return .bool false
  let sc (v : Value) : M (Cell DirScan) := payload DirScan v
  let shut (v : Value) : M Unit := do
    let r ← sc v
    let s ← r.get
    -- closed for the others first: another thread may come in
    r.set { s with opened := false, rest := #[] }
    closeDir s
  regS scandirT "__iter__" "" fun v _ => return v
  regS scandirT "__next__" "" fun v _ => do
    let r ← sc v
    let s ← r.get
    if s.rest.isEmpty && s.opened then
      let more ← try moreDir s catch e => shut v; throw e
      if more.isEmpty then shut v else r.modify ({ · with rest := more })
    match ← r.modifyGet fun s => (s.rest.back?, { s with rest := s.rest.pop }) with
    | none => throw (← mkExc (excT "StopIteration") #[])
    | some (name, type, ino) => mkInst dirEntryT ({ dir := s.dir, name, type, ino } : DirEnt)
  reg scandirT "__del__" fun a _ => do
    if (← (← sc a[0]!).get).opened then
      shut a[0]!
      try issue "ResourceWarning" s!"unclosed scandir iterator {← reprV a[0]!}" catch e => (← unraisableHook.get) e "Exception ignored in: " a[0]!
    return .none
  regS scandirT "close" "" fun v _ => do shut v; return .none
  regS scandirT "__enter__" "" fun v _ => return v
  regS scandirT "__exit__" "a=, b=, c=, /" fun v _ => do shut v; return .none
  regV scandirT "__reduce__" .none

  defMod "errno" do
    let cs := Consts.parse "errno"
    let mut d := Dict.empty
    -- a number with two names (EWOULDBLOCK, EAGAIN) keeps the last: the table is in the order of `errnomodule.c`
    for (k, n) in cs do d := (← dictSetPure d n k)
    return cs.map (fun (k, n) => (k, Value.int n)) ++ [("errorcode", .dict (← mkU d))]
  defMod "posix" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "posix" n sig g
    let orNone (v : Value) : Value := if v matches .unbound then .none else v
    let dirA (v : Value) : Value := if v matches .unbound | .none then .int (-1) else v
    let int0 (n : String) := f n "" fun _ => return .int (← ci n)
    let uid0 (n : String) := f n "" fun _ => return .int ((← ci n) % 0x100000000)
    let st (n : String) (g : Int → Value) := f n "status" fun a => return g (← cInt a[0]!)
    let ints (n sig : String) := f n sig fun a => do sys0 n (← a.mapM fun v => return Arg.i (← cInt v))
    let ids (n sig : String) := f n sig fun a => do sys0 n (← a.mapM fun v => return Arg.i (← idArg v (if n.endsWith "gid" then "gid" else "uid")))
    let follow (n : String) (p : Path) (dir : Value) (fl : Bool) : M Unit := do
      if p.fd.isSome then
        if !(dir matches .unbound | .none) then valueError s!"{n}: can't specify dir_fd without matching path"
        if !fl then valueError s!"{n}: cannot use fd and follow_symlinks together"
    let nofollow (b : Bool) : Int := if b then 0 else plat 0x100 0x20
    let xattr (n : String) (p : Path) (fl : Bool) (rest : Array Arg) (attr : ByteArray := .empty) (size flags : Int := 0) : M Int := do
      match p.fd with
      | some x =>
        if !fl then valueError s!"{n}: cannot use fd and follow_symlinks together"
        if n == "setxattr" || n == "removexattr" then if ← Vfs.isMem x then return ← Vfs.xattr n attr size flags false p.v
        sys ("f" ++ n) (#[.i x] ++ rest) p.v
      | none =>
        if let some (node, _) ← Vfs.find p.b then return ← Vfs.xattr n attr size flags node.isNone p.v
        sys (if fl then n else "l" ++ n) (#[z p.b] ++ rest) p.v
    let spawnSig := "path, argv, env, /, *, file_actions=, setpgroup=, resetids=, setsid=, setsigmask=, setsigdef=, scheduler="
    let envD ← mkU Dict.empty
    -- the environment as bytes
    if let some e ← sym? "environ" then
      let mut p ← peek e
      if p != 0 then
        repeat
          let q ← peek p
          if q == 0 then break
          let s ← cstrAt q
          match s.data.findIdx? (· == 61) with
          | some i => if i > 0 then dictSetPureB envD (s.extract 0 i) (s.extract (i + 1) s.size)
          | none => pure ()
          p := p + 8
    let rename (n : String) := f n "src, dst, *, src_dir_fd=, dst_dir_fd=" fun a => do
      let s ← pathOf a[0]! n "src"
      let a := a.set! 0 s.v
      let d ← pathOf a[1]! n "dst"
      let a := a.set! 1 d.v
      audit "os.rename" #[a[0]!, a[1]!, dirA a[2]!, dirA a[3]!]
      sys0 "renameat" #[.i (← dirFd a[2]!), z s.b, .i (← dirFd a[3]!), z d.b] a[0]! a[1]!
    let unlink (n : String) := f n "path, *, dir_fd=" fun a => do
      let p ← pathOf a[0]! n
      let a := a.set! 0 p.v
      audit "os.remove" #[a[0]!, dirA a[1]!]
      sys0 "unlinkat" #[.i (← dirFd a[1]!), z p.b, .i 0] a[0]!
    -- the buffers of a sequence are in use from here to the end of the call
    let gather (v : Value) (fn : String) (write : ByteArray → M Value) : M Value := do
      let ms ← (← seqItems v s!"{fn}() arg 2 must be a sequence").mapM (needBuf ·)
      let r ← write (← ms.foldlM (fun b m => return b ++ (← m.bytes)) ByteArray.empty)
      Gc.hold ms
      return r
    let scatter (v : Value) (fn : String) (read : Nat → M ByteArray) : M Value := do
      let ms ← (← seqItems v s!"{fn}() arg 2 must be a sequence").mapM (needWritable ·)
      let data ← read (ms.foldl (fun n m => n + m.nbytes) 0)
      let mut o := 0
      for m in ms do
        let part := data.extract o (min data.size (o + m.nbytes))
        if part.size > 0 then m.write part
        o := o + m.nbytes
      return .int data.size
    let two (r : Int) (b : ByteArray) : Value := .tuple #[.int r, .int (i32 b 0)]
    let pwByName (n : String) (b : ByteArray) (off : Nat) : M (Option Int) := do
      let p ← c n #[z b]
      if p == 0 then return none
      return some (← peek32 (usz p + off.toUSize)).toNat
    let _ := pwByName
    let part1 : List (String × Value) := [
      ("DirEntry", dirEntryT), ("error", excT "OSError"), ("environ", .dict envD),
      ("stat_result", statT), ("statvfs_result", statvfsT), ("times_result", timesT), ("uname_result", unameT), ("waitid_result", waitidT),
      ("terminal_size", termSizeT), ("sched_param", schedParamT),
      ("_have_functions", ← mkList ((if isMac then ["HAVE_FACCESSAT", "HAVE_FCHDIR", "HAVE_FCHMOD", "HAVE_FCHMODAT", "HAVE_FCHOWN", "HAVE_FCHOWNAT", "HAVE_FDOPENDIR", "HAVE_FPATHCONF", "HAVE_FSTATAT",
        "HAVE_FSTATVFS", "HAVE_FTRUNCATE", "HAVE_FUTIMENS", "HAVE_FUTIMES", "HAVE_LINKAT", "HAVE_LCHFLAGS", "HAVE_LCHMOD", "HAVE_LCHOWN", "HAVE_LSTAT", "HAVE_LUTIMES",
        "HAVE_MKDIRAT", "HAVE_MKFIFOAT", "HAVE_MKNODAT", "HAVE_OPENAT", "HAVE_READLINKAT", "HAVE_RENAMEAT", "HAVE_SYMLINKAT", "HAVE_UNLINKAT", "HAVE_UTIMENSAT"]
        else ["HAVE_EVENTFD", "HAVE_FACCESSAT", "HAVE_FCHDIR", "HAVE_FCHMOD", "HAVE_FCHMODAT", "HAVE_FCHOWN", "HAVE_FCHOWNAT",
        "HAVE_FEXECVE", "HAVE_FDOPENDIR", "HAVE_FPATHCONF", "HAVE_FSTATAT", "HAVE_FSTATVFS", "HAVE_FTRUNCATE", "HAVE_FUTIMENS", "HAVE_FUTIMES", "HAVE_FUTIMESAT", "HAVE_LINKAT",
        "HAVE_LCHOWN", "HAVE_LSTAT", "HAVE_LUTIMES", "HAVE_MEMFD_CREATE", "HAVE_MKDIRAT", "HAVE_MKFIFOAT", "HAVE_MKNODAT", "HAVE_OPENAT", "HAVE_READLINKAT", "HAVE_RENAMEAT",
        "HAVE_SYMLINKAT", "HAVE_UNLINKAT", "HAVE_UTIMENSAT"]).toArray.map mkText)),
      ← f "WCOREDUMP" "status, /" fun a => return .bool ((← cInt a[0]!).toNat &&& 0x80 != 0),
      ← st "WEXITSTATUS" fun s => .int ((s.toNat >>> 8) &&& 0xff : Nat),
      ← st "WIFCONTINUED" fun s => .bool (if isMac then s.toNat &&& 0xff == 0x7f && s.toNat >>> 8 == 0x13 else s == 0xffff),
      ← st "WIFEXITED" fun s => .bool (s.toNat &&& 0x7f == 0),
      ← st "WIFSIGNALED" fun s => .bool (s.toNat &&& 0x7f != 0 && s.toNat &&& 0x7f != 0x7f),
      ← st "WIFSTOPPED" fun s => .bool (s.toNat &&& 0xff == 0x7f && !(isMac && s.toNat >>> 8 == 0x13)),
      ← st "WSTOPSIG" fun s => .int ((s.toNat >>> 8) &&& 0xff : Nat),
      ← st "WTERMSIG" fun s => .int (s.toNat &&& 0x7f : Nat),
      ← f "waitstatus_to_exitcode" "status" fun a => do
        let s ← cInt a[0]!
        match exitCode s with
        | some n => return .int n
        | none => if s.toNat &&& 0xff == 0x7f then valueError s!"process stopped by delivery of signal {s.toNat >>> 8}" else valueError s!"invalid wait status: {s}",
      ← f "_exit" "status" fun a => do discard <| c "_exit" #[.i (← cInt a[0]!)]; return .none,
      ← f "abort" "" fun _ => do discard <| c "abort"; return .none,
      ← f "_path_normpath" "path" fun a => do
        match (← fspathV a[0]!).prim with
        | .str s | .wide s => return mkText (normpath s)
        | .bytes b => return .bytes (← fsEncode (normpath (fsDecode b)))
        | v => typeError s!"expected str, bytes or os.PathLike object, not {← typeName v}",
      ← f "fspath" "path" fun a => fspathV a[0]!,
      ← f "access" "path, mode, *, dir_fd=, effective_ids=, follow_symlinks=" fun a => do
        let p ← pathOf a[0]! "access"
        if let some (n, _) ← Vfs.find p.b then
          let m := (← cInt a[1]!).toNat
          return .bool (match n with | none => false | some (.file _) => m &&& 3 == 0 | some (.dir _) => m &&& 2 == 0)
        let fl := (if ← optBool a[3]! false then plat 0x200 0x10 else 0) + nofollow (← optBool a[4]! true)
        return .bool ((← ci "faccessat" #[.i (← dirFd a[2]!), z p.b, .i (← cInt a[1]!), .i fl]) == 0),
      ← f "chdir" "path" fun a => do
        let p ← pathOf a[0]! "chdir" (fd := true)
        let a := a.set! 0 p.v
        audit "os.chdir" #[a[0]!]
        match p.fd with | some fd => sys0 "fchdir" #[.i fd] a[0]! | none => sys0 "chdir" #[z p.b] a[0]!,
      ← f "fchdir" "fd" fun a => do audit "os.chdir" #[a[0]!]; sys0 "fchdir" #[.i (← fdArg a[0]!)],
      ← f "chmod" "path, mode, *, dir_fd=, follow_symlinks=" fun a => do
        let p ← pathOf a[0]! "chmod" (fd := true)
        let a := a.set! 0 p.v
        let fl ← optBool a[3]! true
        follow "chmod" p a[2]! fl
        if !fl && !isMac then raise "NotImplementedError" "chmod: follow_symlinks unavailable on this platform"
        audit "os.chmod" #[a[0]!, a[1]!, dirA a[2]!]
        match p.fd with
        | some fd => sys0 "fchmod" #[.i fd, .i (← cInt a[1]!)] a[0]!
        | none => sys0 "fchmodat" #[.i (← dirFd a[2]!), z p.b, .i (← cInt a[1]!), .i (nofollow fl)] a[0]!,
      ← f "fchmod" "fd, mode" fun a => do
        audit "os.chmod" #[a[0]!, a[1]!, .int (-1)]
        sys0 "fchmod" #[.i (← cInt a[0]!), .i (← cInt a[1]!)],
      ← f "chown" "path, uid, gid, *, dir_fd=, follow_symlinks=" fun a => do
        let p ← pathOf a[0]! "chown" (fd := true)
        let a := a.set! 0 p.v
        let u ← idArg a[1]! "uid"
        let g ← idArg a[2]! "gid"
        let fl ← optBool a[4]! true
        follow "chown" p a[3]! fl
        audit "os.chown" #[a[0]!, .int (u % 0x100000000), .int (g % 0x100000000), dirA a[3]!]
        match p.fd with
        | some fd => sys0 "fchown" #[.i fd, .i u, .i g] a[0]!
        | none => sys0 "fchownat" #[.i (← dirFd a[3]!), z p.b, .i u, .i g, .i (nofollow fl)] a[0]!,
      ← f "fchown" "fd, uid, gid" fun a => do audit "os.chown" #[a[0]!, .int ((← idArg a[1]! "uid") % 0x100000000), .int ((← idArg a[2]! "gid") % 0x100000000), .int (-1)]; sys0 "fchown" #[.i (← cInt a[0]!), .i (← idArg a[1]! "uid"), .i (← idArg a[2]! "gid")],
      ← f "lchown" "path, uid, gid" fun a => do let p ← pathOf a[0]! "lchown"; let a := a.set! 0 p.v; audit "os.chown" #[a[0]!, .int ((← idArg a[1]! "uid") % 0x100000000), .int ((← idArg a[2]! "gid") % 0x100000000), .int (-1)]; sys0 "lchown" #[z p.b, .i (← idArg a[1]! "uid"), .i (← idArg a[2]! "gid")] a[0]!,
      ← f "chroot" "path" fun a => do let p ← pathOf a[0]! "chroot"; let a := a.set! 0 p.v; sys0 "chroot" #[z p.b] a[0]!,
      ← f "close" "fd" fun a => do
        if (← ci "close" #[.i (← cInt a[0]!)]) == -1 && (← errno) != 4 then osErr else return .none,
      ← f "closerange" "fd_low, fd_high, /" fun a => do
        let lo := max 0 (← cInt a[0]!)
        let hi ← cInt a[1]!
        if hi > lo then closeRange lo (hi - 1)
        return .none,
      ← f "confstr" "name, /" fun a => do
        let n ← confName "confstr_names" a[0]!
        let l ← c "confstr" #[.i n, .null, .i 0]
        if l == 0 then if (← errno) != 0 then osErr else return .none
        let b ← roomM l.toNat
        discard <| c "confstr" #[.i n, .b b, .i l]
        return mkText (fsDecode (b.extract 0 (l.toNat - 1))),
      ← f "cpu_count" "" fun _ => return .int (← c "sysconf" #[.i (plat 84 58)]),
      ← f "ctermid" "" fun _ => return .lit "/dev/tty",
      ← f "device_encoding" "fd" fun a => do
        let fd ← cInt a[0]!
        if (← ci "isatty" #[.i fd]) == 1 then return mkText (← textEnc)
        return .none,
      ← f "dup" "fd, /" fun a => return .int (int32 (← sys "fcntl" #[.i (← cInt a[0]!), .i (plat 1030 67), .i 0])),
      ← f "dup2" "fd, fd2, inheritable=" fun a => do
        let x ← cInt a[0]!
        let y ← cInt a[1]!
        if x < 0 || y < 0 then osErrN 9
        if ← optBool a[2]! true then return .int (int32 (← sys "dup2" #[.i x, .i y]))
        if isMac then
          let r ← sys "dup2" #[.i x, .i y]
          discard <| sys "fcntl" #[.i y, .i 2, .i 1]
          return .int (int32 r)
        return .int (int32 (← sys "dup3" #[.i x, .i y, .i 0x80000])),
      ← f "eventfd" "initval, flags=" fun a => return .int (int32 (← sys "eventfd" #[.i (← index a[0]!), .i (← optInt a[1]! 0x80000)])),
      ← f "eventfd_read" "fd" fun a => do let b ← room 8; discard <| sys "read" #[.i (← cInt a[0]!), .b b, .i 8]; return .int (u64 b 0),
      ← f "eventfd_write" "fd, value" fun a => do sys0 "write" #[.i (← cInt a[0]!), .b (leBytes (← index a[1]!) 8), .i 8],
      ← f "execv" "path, argv, /" fun a => do
        if (← curInterp.get).flags &&& 0x10000 == 0 then raise "RuntimeError" "exec not supported for isolated subinterpreters"
        let p ← pathOf a[0]! "execv"
        let a := a.set! 0 p.v
        let (av, keep) ← cstrArray (← argvOf "execv" a[1]!)
        audit "os.exec" #[a[0]!, a[1]!, .none]
        io (do (← IO.getStdout).flush)
        discard <| stackLimit 1
        discard <| c "execv" #[z p.b, .b av]
        discard <| stackLimit 2
        if keep.isEmpty then return .none
        osErr,
      ← f "execve" "path, argv, env" fun a => do
        if (← curInterp.get).flags &&& 0x10000 == 0 then raise "RuntimeError" "exec not supported for isolated subinterpreters"
        let p ← pathOf a[0]! "execve" (fd := !isMac)
        let a := a.set! 0 p.v
        let (av, k1) ← cstrArray (← argvOf "execve" a[1]!)
        if (← special a[2]! "__getitem__").isNone then typeError "execve: environment must be a mapping object"
        let (ev, k2) ← cstrArray (← envOf a[2]!)
        audit "os.exec" #[a[0]!, a[1]!, a[2]!]
        io (do (← IO.getStdout).flush)
        discard <| stackLimit 1
        match p.fd with
        | some fd => discard <| c "fexecve" #[.i fd, .b av, .b ev]
        | none => discard <| c "execve" #[z p.b, .b av, .b ev]
        discard <| stackLimit 2
        if k1.isEmpty && k2.size > 100000 then return .none
        osErr a[0]!,
      ← f "fork" "" fun _ => do
        canFork
        audit "os.fork" #[]
        return .int (← forkWith "fork" (ci "fork")),
      ← f "forkpty" "" fun _ => do
        canFork (alone := true)
        audit "os.forkpty" #[]
        let b ← room 8
        let r ← forkWith "forkpty" (ci "forkpty" #[.b b, .null, .null, .null])
        return .tuple #[.int r, .int (i32 b 0)],
      ← f "register_at_fork" "*, before=, after_in_child=, after_in_parent=" fun a => do
        if a.all (· matches .unbound) then typeError "At least one argument is required."
        for (n, x) in ["before", "after_in_child", "after_in_parent"].zip a.toList do
          if !(x matches .unbound) then if !(← isCallable x) then typeError s!"'{n}' must be callable, not {← typeName x}"
        forkHooks.modify fun (b, p, ch) =>
          let add (l : Array Value) (x : Value) := if x matches .unbound then l else l.push x
          (add b a[0]!, add p a[2]!, add ch a[1]!)
        return .none,
      ← f "fpathconf" "fd, name, /" fun a => do
        let n ← confName "pathconf_names" a[1]!
        let r ← c "fpathconf" #[.i (← fdArg a[0]!), .i n]
        if r == -1 && (← errno) != 0 then osErr else return .int r,
      ← f "pathconf" "path, name" fun a => do
        let p ← pathOf a[0]! "pathconf" (fd := true)
        let a := a.set! 0 p.v
        let n ← confName "pathconf_names" a[1]!
        let r ← match p.fd with | some fd => c "fpathconf" #[.i fd, .i n] | none => c "pathconf" #[z p.b, .i n]
        if r == -1 && (← errno) != 0 then osErr a[0]! else return .int r,
      ← f "sysconf" "name, /" fun a => do
        let r ← c "sysconf" #[.i (← confName "sysconf_names" a[0]!)]
        if r == -1 && (← errno) != 0 then osErr else return .int r,
      ← f "stat" "path, *, dir_fd=, follow_symlinks=" fun a => do
        let p ← pathOf a[0]! "stat" (fd := true)
        let fl ← optBool a[2]! true
        follow "stat" p a[1]! fl
        statPath p (← dirFd a[1]!) fl,
      ← f "lstat" "path, *, dir_fd=" fun a => do statPath (← pathOf a[0]! "lstat") (← dirFd a[1]!) false,
      ← f "fstat" "fd" fun a => do statPath { fd := some (← cInt a[0]!) } 0 true,
      ← f "statvfs" "path" fun a => do
        let p ← pathOf a[0]! "statvfs" (fd := true)
        let a := a.set! 0 p.v
        let b ← room 112
        match p.fd with | some fd => discard <| sys "fstatvfs" #[.i fd, .b b] a[0]! | none => discard <| sys "statvfs" #[z p.b, .b b] a[0]!
        statvfs b,
      ← f "fstatvfs" "fd, /" fun a => do let b ← room 112; discard <| sys "fstatvfs" #[.i (← cInt a[0]!), .b b]; statvfs b,
      ← f "fsync" "fd" fun a => do sys0 "fsync" #[.i (← fdPos a[0]!)], ← f "fdatasync" "fd" fun a => do sys0 "fdatasync" #[.i (← fdPos a[0]!)],
      ← f "sync" "" fun _ => do discard <| c "sync"; return .none,
      ← f "ftruncate" "fd, length, /" fun a => do audit "os.truncate" #[a[0]!, a[1]!]; sys0 "ftruncate" #[.i (← cInt a[0]!), .i (← ssize a[1]!)],
      ← f "truncate" "path, length" fun a => do
        let p ← pathOf a[0]! "truncate" (fd := true)
        let a := a.set! 0 p.v
        audit "os.truncate" #[a[0]!, a[1]!]
        match p.fd with | some fd => sys0 "ftruncate" #[.i fd, .i (← ssize a[1]!)] a[0]! | none => sys0 "truncate" #[z p.b, .i (← ssize a[1]!)] a[0]!,
      ← f "get_blocking" "fd, /" fun a => return .bool ((← sys "fcntl" #[.i (← cInt a[0]!), .i 3]).toNat &&& plat 0x800 4 == 0),
      ← f "set_blocking" "fd, blocking, /" fun a => do
        let fd ← cInt a[0]!
        let fl := (← sys "fcntl" #[.i fd, .i 3]).toNat
        let fl := if ← truthy a[1]! then fl &&& plat 0x7FFFF7FF 0x7FFFFFFB else fl ||| plat 0x800 4
        sys0 "fcntl" #[.i fd, .i 4, .i fl],
      ← f "get_inheritable" "fd, /" fun a => return .bool ((← sys "fcntl" #[.i (← cInt a[0]!), .i 1]).toNat &&& 1 == 0),
      ← f "set_inheritable" "fd, inheritable, /" fun a => do sys0 "fcntl" #[.i (← cInt a[0]!), .i 2, .i (if ← truthy a[1]! then 0 else 1)],
      ← f "get_terminal_size" "fd=, /" fun a => do
        let b ← room 8
        discard <| sys "ioctl" #[.i (← optInt a[0]! 1), .i (plat 0x5413 0x40087468), .b b]
        structSeq termSizeT 2 #[.int (getN b 2 2), .int (getN b 0 2)]]
    let part2 : List (String × Value) := [
      ← f "getcwd" "" fun _ => return mkText (fsDecode (← cwd)), ← f "getcwdb" "" fun _ => return .bytes (← cwd),
      ← uid0 "getuid", ← uid0 "geteuid", ← uid0 "getgid", ← uid0 "getegid", ← int0 "getpid", ← int0 "getppid", ← int0 "getpgrp",
      ← f "getgroups" "" fun _ => do
        let b ← room 262144
        let n ← ci "getgroups" #[.i 65536, .b b]
        if n == -1 then osErr
        mkList ((Array.range n.toNat).map fun i => .int (u32 b (4 * i))),
      ← f "getgrouplist" "user, group, /" fun a => do
        let u ← fsEncode (← strArg a[0]! "user")
        let b ← room 262144
        let n ← fresh (leBytes 65536 4)
        let r ← ci "getgrouplist" #[z u, .i (← idArg a[1]! "gid"), .b b, .b n]
        if r == -1 then osErr
        mkList ((Array.range (u32 n 0)).map fun i => .int (u32 b (4 * i))),
      ← f "initgroups" "username, gid, /" fun a => do sys0 "initgroups" #[z (← fsEncode (← strArg a[0]! "username")), .i (← idArg a[1]! "gid")],
      ← f "setgroups" "groups, /" fun a => do
        let gs ← (← seqItems a[0]! "setgroups argument must be a sequence").mapM fun g => do
          if (← index? g).isNone then typeError "groups must be integers"
          idArg g "gid"
        if gs.size > 65536 then valueError "too many groups"
        sys0 "setgroups" #[.i gs.size, .b (gs.foldl (fun b g => b ++ leBytes g 4) .empty)],
      ← f "getloadavg" "" fun _ => do
        let b ← room 24
        if (← ci "getloadavg" #[.b b, .i 3]) != 3 then raise "OSError" "Load averages are unobtainable"
        return .tuple ((Array.range 3).map fun i => .float (Float.ofBits (getN b (8 * i) 8).toUInt64)),
      ← f "getlogin" "" fun _ => do
        let p ← c "getlogin"
        if p == 0 then osErr
        return mkText (fsDecode (← cstrAt (usz p))),
      ← f "getpgid" "pid" fun a => return .int (int32 (← sys "getpgid" #[.i (← cInt a[0]!)])),
      ← f "getsid" "pid, /" fun a => return .int (int32 (← sys "getsid" #[.i (← cInt a[0]!)])),
      ← f "getpriority" "which, who" fun a => do
        let r ← ci "getpriority" #[.i (← cInt a[0]!), .i (← cInt a[1]!)]
        if (← errno) != 0 then osErr else return .int r,
      ← ints "setpriority" "which, who, priority",
      ← f "getresuid" "" fun _ => do let b ← room 16; let (x, y, w) ← ptr3 b; discard <| sys "getresuid" #[x, y, w]; return res3 b,
      ← f "getresgid" "" fun _ => do let b ← room 16; let (x, y, w) ← ptr3 b; discard <| sys "getresgid" #[x, y, w]; return res3 b,
      ← ids "setuid" "uid, /", ← ids "setgid" "gid, /", ← ids "seteuid" "euid, /", ← ids "setegid" "egid, /", ← ids "setreuid" "ruid, euid, /", ← ids "setregid" "rgid, egid, /",
      ← ids "setresuid" "ruid, euid, suid, /", ← ids "setresgid" "rgid, egid, sgid, /",
      ← ints "setpgid" "pid, pgrp, /", ← f "setpgrp" "" fun _ => sys0 "setpgid" #[.i 0, .i 0], ← f "setsid" "" fun _ => sys0 "setsid" #[],
      ← f "getxattr" "path, attribute, *, follow_symlinks=" fun a => do
        let p ← pathOf a[0]! "getxattr" (fd := true)
        let a := a.set! 0 p.v
        let n ← pathOf a[1]! "getxattr" "attribute"
        let a := a.set! 1 n.v
        audit "os.getxattr" #[a[0]!, a[1]!]
        let fl ← optBool a[2]! true
        let b ← room 65536
        let r ← xattr "getxattr" p fl #[z n.b, .b b, .i 65536] n.b
        return .bytes (b.extract 0 r.toNat),
      ← f "listxattr" "path=, *, follow_symlinks=" fun a => do
        let p ← pathOf a[0]! "listxattr" (fd := true) (none := true)
        let a := a.set! 0 p.v
        audit "os.listxattr" #[orNone a[0]!]
        let fl ← optBool a[1]! true
        let b ← room 65536
        let r ← xattr "listxattr" p fl #[.b b, .i 65536]
        let names := (fsDecode (b.extract 0 r.toNat)).splitOn "\x00"
        mkList ((names.filter (!·.isEmpty)).toArray.map mkText),
      ← f "setxattr" "path, attribute, value, flags=, *, follow_symlinks=" fun a => do
        let p ← pathOf a[0]! "setxattr" (fd := true)
        let a := a.set! 0 p.v
        let n ← pathOf a[1]! "setxattr" "attribute"
        let a := a.set! 1 n.v
        withBytes a[2]! fun v => do
          audit "os.setxattr" #[a[0]!, a[1]!, .bytes v, .int (← optInt a[3]! 0)]
          let how ← optInt a[3]! 0
          discard <| xattr "setxattr" p (← optBool a[4]! true) #[z n.b, .b v, .i v.size, .i how] n.b v.size how
          return .none,
      ← f "removexattr" "path, attribute, *, follow_symlinks=" fun a => do
        let p ← pathOf a[0]! "removexattr" (fd := true)
        let a := a.set! 0 p.v
        let n ← pathOf a[1]! "removexattr" "attribute"
        let a := a.set! 1 n.v
        audit "os.removexattr" #[a[0]!, a[1]!]
        discard <| xattr "removexattr" p (← optBool a[2]! true) #[z n.b] n.b
        return .none,
      ← f "isatty" "fd, /" fun a => return .bool ((← ci "isatty" #[.i (← cInt a[0]!)]) == 1),
      ← f "ttyname" "fd, /" fun a => do
        let b ← room 1024
        let r ← ci "ttyname_r" #[.i (← cInt a[0]!), .b b, .i 1024]
        if r != 0 then osErrN r
        return mkText (fsDecode (upToNul b)),
      ← f "kill" "pid, signal, /" fun a => do
        let pid ← cInt a[0]!
        let sig ← cInt a[1]!
        audit "os.kill" #[.int pid, .int sig]
        -- to itself: the signal has to be seen before the call returns, so it goes to this thread unless blocked here
        if pid == (← ci "getpid" #[]) then
          let set ← room 128
          let r ← ci "pthread_sigmask" #[.i 0, .null, .b set]
          if r == 0 && sig > 0 && sig ≤ plat 64 31 && (getN set ((sig.toNat - 1) / 8) 1) >>> ((sig.toNat - 1) % 8) &&& 1 == 0 then
            let r ← ci "raise" #[.i sig]
            if r != 0 then osErr
            return .none
        sys0 "kill" #[.i pid, .i sig],
      ← f "killpg" "pgid, signal, /" fun a => do
        audit "os.killpg" #[a[0]!, a[1]!]
        sys0 "killpg" #[.i (← cInt a[0]!), .i (← cInt a[1]!)],
      ← f "link" "src, dst, *, src_dir_fd=, dst_dir_fd=, follow_symlinks=" fun a => do
        let s ← pathOf a[0]! "link" "src"
        let a := a.set! 0 s.v
        let d ← pathOf a[1]! "link" "dst"
        let a := a.set! 1 d.v
        audit "os.link" #[a[0]!, a[1]!, dirA a[2]!, dirA a[3]!]
        sys0 "linkat" #[.i (← dirFd a[2]!), z s.b, .i (← dirFd a[3]!), z d.b, .i (if ← optBool a[4]! true then plat 0x400 0x40 else 0)] a[0]! a[1]!,
      ← f "symlink" "src, dst, target_is_directory=, *, dir_fd=" fun a => do
        let s ← pathOf a[0]! "symlink" "src"
        let a := a.set! 0 s.v
        let d ← pathOf a[1]! "symlink" "dst"
        let a := a.set! 1 d.v
        audit "os.symlink" #[a[0]!, a[1]!, dirA a[3]!]
        sys0 "symlinkat" #[z s.b, .i (← dirFd a[3]!), z d.b] a[0]! a[1]!,
      ← f "readlink" "path, *, dir_fd=" fun a => do
        let p ← pathOf a[0]! "readlink"
        let a := a.set! 0 p.v
        let b ← room 4097
        let r ← sys "readlinkat" #[.i (← dirFd a[1]!), z p.b, .b b, .i 4096] a[0]!
        return nameOf p (b.extract 0 r.toNat),
      ← f "listdir" "path=" fun a => do
        let p ← pathOf a[0]! "listdir" (fd := true) (none := true)
        let a := a.set! 0 p.v
        audit "os.listdir" #[orNone a[0]!]
        mkList ((← readDir p).map fun (n, _) => nameOf p n),
      ← f "scandir" "path=" fun a => do
        let p ← pathOf a[0]! "scandir" (fd := true) (none := true)
        let a := a.set! 0 p.v
        audit "os.scandir" #[orNone a[0]!]
        mkInst scandirT (← openDir p),
      ← f "lockf" "fd, command, length, /" fun a => do audit "os.lockf" #[a[0]!, a[1]!, a[2]!]; sys0 "lockf" #[.i (← cInt a[0]!), .i (← cInt a[1]!), .i (← ssize a[2]!)],
      ← f "login_tty" "fd, /" fun a => do sys0 "login_tty" #[.i (← cInt a[0]!)],
      ← f "lseek" "fd, position, whence, /" fun a => do
        -- a directory that was read to its end may be at a place above 2^63
        let r ← c "lseek" #[.i (← cInt a[0]!), .i (← ssize a[1]!), .i (← cInt a[2]!)]
        if r == -1 then osErr else return .int r,
      ← f "major" "device, /" fun a => do
        let d ← device a[0]!
        if d == noDev && !isMac then return .int (-1)
        return .int (if isMac then (d >>> 24) &&& 0xff else ((d >>> 8) &&& 0xfff) ||| ((d >>> 32) &&& 0xfffff000) : Nat),
      ← f "minor" "device, /" fun a => do
        let d ← device a[0]!
        if d == noDev && !isMac then return .int (-1)
        return .int (if isMac then d &&& 0xffffff else (d &&& 0xff) ||| ((d >>> 12) &&& 0xffffff00) : Nat),
      ← f "makedev" "major, minor, /" fun a => do
        let part (v : Value) : M Nat := do
          let n ← device v
          if n ≥ 2 ^ 32 && n != noDev then raise "OverflowError" s!"Python int too large to convert to C {plat "unsigned int" "dev_t"}"
          return n
        let (x, y) := (← part a[0]!, ← part a[1]!)
        if x == noDev && y == x then return .int (-1)
        return .int (makedev x y),
      ← f "memfd_create" "name, flags=" fun a => do return .int (int32 (← sys "memfd_create" #[z (← fsPath a[0]!).b, .i (← optInt a[1]! 1)])),
      ← f "mkdir" "path, mode=, *, dir_fd=" fun a => do
        let p ← pathOf a[0]! "mkdir"
        let a := a.set! 0 p.v
        audit "os.mkdir" #[a[0]!, .int (← optInt a[1]! 0o777), dirA a[2]!]
        sys0 "mkdirat" #[.i (← dirFd a[2]!), z p.b, .i (← optInt a[1]! 0o777)] a[0]!,
      ← f "mkfifo" "path, mode=, *, dir_fd=" fun a => do
        let p ← pathOf a[0]! "mkfifo"
        sys0 "mkfifoat" #[.i (← dirFd a[2]!), z p.b, .i (← optInt a[1]! 0o666)],
      ← f "mknod" "path, mode=, device=, *, dir_fd=" fun a => do
        let p ← pathOf a[0]! "mknod"
        sys0 "mknodat" #[.i (← dirFd a[3]!), z p.b, .i (← optInt a[1]! 0o600), .i (← optInt a[2]! 0)],
      ← f "rmdir" "path, *, dir_fd=" fun a => do
        let p ← pathOf a[0]! "rmdir"
        let a := a.set! 0 p.v
        audit "os.rmdir" #[a[0]!, dirA a[1]!]
        sys0 "unlinkat" #[.i (← dirFd a[1]!), z p.b, .i (plat 0x200 0x80)] a[0]!,
      ← unlink "unlink", ← unlink "remove", ← rename "rename", ← rename "replace",
      ← f "nice" "increment, /" fun a => do
        let r ← ci "nice" #[.i (← cInt a[0]!)]
        if r == -1 && (← errno) != 0 then osErr else return .int r,
      ← f "open" "path, flags, mode=, *, dir_fd=" fun a => do
        let p ← pathOf a[0]! "open"
        let a := a.set! 0 p.v
        audit "open" #[a[0]!, .none, .int (int32 ((← cInt a[1]!).toNat ||| plat 0x80000 0x1000000 : Nat))]
        if let some fd ← Vfs.open? p.b (← cInt a[1]!) a[0]! then return .int fd
        return .int (int32 (← sys "openat" #[.i (← dirFd a[3]!), z p.b, .i ((← cInt a[1]!).toNat ||| plat 0x80000 0x1000000 : Nat), .i (← optInt a[2]! 0o777)] a[0]!)),
      ← f "openpty" "" fun _ => do
        let x ← room 8
        let y ← room 8
        discard <| sys "openpty" #[.b x, .b y, .null, .null, .null]
        for b in [x, y] do discard <| c "fcntl" #[.i (i32 b 0), .i 2, .i 1]
        return .tuple #[.int (i32 x 0), .int (i32 y 0)],
      ← f "pidfd_open" "pid, flags=" fun a => return .int (int32 (← sys "syscall" #[.i 434, .i (← cInt a[0]!), .i (← optInt a[1]! 0)])),
      ← f "pipe" "" fun _ => do let b ← room 8; discard <| sys "pipe2" #[.b b, .i (plat 0x80000 0x1000000)]; return two (i32 b 0) (b.extract 4 8),
      ← f "pipe2" "flags, /" fun a => do let b ← room 8; discard <| sys "pipe2" #[.b b, .i (← cInt a[0]!)]; return two (i32 b 0) (b.extract 4 8),
      ← f "posix_fadvise" "fd, offset, length, advice, /" fun a => do
        let r ← ci "posix_fadvise" #[.i (← cInt a[0]!), .i (← ssize a[1]!), .i (← ssize a[2]!), .i (← cInt a[3]!)]
        if r != 0 then osErrN r else return .none,
      ← f "posix_fallocate" "fd, offset, length, /" fun a => do
        let r ← ci "posix_fallocate" #[.i (← cInt a[0]!), .i (← ssize a[1]!), .i (← ssize a[2]!)]
        if r != 0 then osErrN r else return .none,
      ← f "posix_spawn" spawnSig (spawn false), ← f "posix_spawnp" spawnSig (spawn true)]
    let part3 : List (String × Value) := [
      ← f "read" "fd, length, /" fun a => do
        let n ← ssize a[1]!
        if n < 0 then osErrN 22
        let fd ← cInt a[0]!
        sizeOk n.toNat
        return .bytes (← fdRead fd (min n.toNat 0x7ffff000)),
      ← f "write" "fd, data, /" fun a => do
        let fd ← cInt a[0]!
        withBytes a[1]! fun b => return .int (← fdWrite fd b),
      ← f "pread" "fd, length, offset, /" fun a => do
        let n ← ssize a[1]!
        if n < 0 then osErrN 22
        let b ← roomM n.toNat
        let r ← sys "pread" #[.i (← cInt a[0]!), .b b, .i n, .i (← ssize a[2]!)]
        return .bytes (b.extract 0 r.toNat),
      ← f "pwrite" "fd, buffer, offset, /" fun a => do
        let fd ← cInt a[0]!
        withBytes a[1]! fun b => do return .int (← sys "pwrite" #[.i fd, .b b, .i b.size, .i (← ssize a[2]!)]),
      ← f "readv" "fd, buffers, /" fun a => do
        let fd ← cInt a[0]!
        scatter a[1]! "readv" (fdRead fd ·),
      ← f "writev" "fd, buffers, /" fun a => do
        let fd ← cInt a[0]!
        gather a[1]! "writev" fun b => return .int (← fdWrite fd b),
      ← f "preadv" "fd, buffers, offset, flags=, /" fun a => do
        let (fd, off, fl) := (← cInt a[0]!, ← ssize a[2]!, ← optInt a[3]! 0)
        if isMac && fl != 0 then raise "NotImplementedError" "preadv2: flags unavailable on this platform"
        scatter a[1]! "preadv2" fun n => do
          let b ← roomM n
          let io ← fresh (leBytes (toI (← dataPtr b)) 8 ++ leBytes n 8)
          let r ← sys (plat "preadv2" "preadv") (#[.i fd, .b io, .i 1, .i off] ++ if isMac then #[] else #[.i fl])
          return b.extract 0 r.toNat,
      ← f "pwritev" "fd, buffers, offset, flags=, /" fun a => do
        let (fd, off, fl) := (← cInt a[0]!, ← ssize a[2]!, ← optInt a[3]! 0)
        if isMac && fl != 0 then raise "NotImplementedError" "pwritev2: flags unavailable on this platform"
        gather a[1]! "pwritev2" fun b => do
          let io ← pure (leBytes (toI (← dataPtr b)) 8 ++ leBytes b.size 8)
          let r ← sys (plat "pwritev2" "pwritev") (#[.i fd, .b io, .i 1, .i off] ++ if isMac then #[] else #[.i fl])
          Gc.hold b
          return .int r,
      ← f "putenv" "name, value, /" fun a => do
        let k := (← fsPath a[0]!).b
        let v := (← fsPath a[1]!).b
        if k.data.contains 61 then valueError "illegal environment variable name"
        audit "os.putenv" #[.bytes k, .bytes v]
        sys0 "setenv" #[z k, z v, .i 1],
      ← f "unsetenv" "name, /" fun a => do
        let k := (← fsPath a[0]!).b
        audit "os.unsetenv" #[.bytes k]
        sys0 "unsetenv" #[z k],
      ← f "sched_get_priority_max" "policy" fun a => return .int (int32 (← sys "sched_get_priority_max" #[.i (← cInt a[0]!)])),
      ← f "sched_get_priority_min" "policy" fun a => return .int (int32 (← sys "sched_get_priority_min" #[.i (← cInt a[0]!)])),
      ← f "sched_getaffinity" "pid, /" fun a => do
        let b ← room 1024
        discard <| sys "sched_getaffinity" #[.i (← cInt a[0]!), .i 1024, .b b]
        let mut s := PSet.empty
        for i in [0:8192] do if (b[i / 8]!.toNat >>> (i % 8)) &&& 1 == 1 then s ← setAdd s (.int i)
        return .set (← mkU s),
      ← f "sched_setaffinity" "pid, mask, /" fun a => do
        let mut m : Nat := 0
        for x in ← toArr a[1]! do
          let n ← index x
          if n < 0 then valueError "negative CPU number"
          if n > 8191 then raise "OverflowError" "CPU number too large"
          m := m ||| (1 <<< n.toNat)
        sys0 "sched_setaffinity" #[.i (← cInt a[0]!), .i 1024, .b (leBytes m 1024)],
      ← f "sched_getparam" "pid, /" fun a => do let b ← room 4; discard <| sys "sched_getparam" #[.i (← cInt a[0]!), .b b]; structSeq schedParamT 1 #[.int (i32 b 0)],
      ← f "sched_setparam" "pid, param, /" fun a => do sys0 "sched_setparam" #[.i (← cInt a[0]!), .b (← param a[1]!)],
      ← f "sched_getscheduler" "pid, /" fun a => return .int (int32 (← sys "sched_getscheduler" #[.i (← cInt a[0]!)])),
      ← f "sched_setscheduler" "pid, policy, param, /" fun a => do sys0 "sched_setscheduler" #[.i (← cInt a[0]!), .i (← cInt a[1]!), .b (← param a[2]!)],
      ← f "sched_rr_get_interval" "pid, /" fun a => do let b ← room 16; discard <| sys "sched_rr_get_interval" #[.i (← cInt a[0]!), .b b]; return .float (secs (i64 b 0) (u64 b 8)),
      ← f "sched_yield" "" fun _ => sys0 "sched_yield" #[],
      ← if isMac then f "sendfile" "out_fd, in_fd, offset, count, headers=, trailers=, flags=" fun a => do
        let (out, inp, off, n) := (← cInt a[0]!, ← cInt a[1]!, ← ssize a[2]!, ← ssize a[3]!)
        let bufs (v : Value) (what : String) : M (Array ByteArray) := do
          if v matches .unbound then return #[]
          if !(isSeqV v) then typeError s!"sendfile() {what} must be a sequence"
          (← toArr v).mapM bufArg
        let (hs, ts) := (← bufs a[4]! "headers", ← bufs a[5]! "trailers")
        let vec (l : Array ByteArray) : M ByteArray := l.foldlM (fun o b => return o ++ leBytes (toI (← dataPtr b)) 8 ++ leBytes b.size 8) .empty
        let (hv, tv) := (← vec hs, ← vec ts)
        let at_ (l : Array ByteArray) (v : ByteArray) : M Int := do if l.isEmpty then return 0 else return toI (← dataPtr v)
        let hdr := struct [(← at_ hs hv, 8), (hs.size, 4), (0, 4), (← at_ ts tv, 8), (ts.size, 4), (0, 4)]
        let sent ← fresh (leBytes (if n == 0 then 0 else n + ((hs.foldl (fun k b => k + b.size) 0 : Nat) : Int)) 8)
        let fl ← optInt a[6]! 0
        let r ← blockingInt "sendfile" (#[.i inp, .i out, .i off, .b sent, if hs.isEmpty && ts.isEmpty then .null else .b hdr, .i fl, .b hv, .b tv] ++ (hs ++ ts).map .b)
        -- what was sent before it would have waited counts
        if r == -1 then
          let e ← errno
          if !((e == 35 || e == 16) && i64 sent 0 != 0) then osErrN e
        return .int (i64 sent 0)
      else f "sendfile" "out_fd, in_fd, offset, count" fun a => do
        let off ← match a[2]! with | .none => pure Arg.null | v => do pure (Arg.b (← fresh (leBytes (← ssize v) 8)))
        return .int (← sys "sendfile" #[.i (← cInt a[0]!), .i (← cInt a[1]!), off, .i (← ssize a[3]!)]),
      ← f "splice" "src, dst, count, offset_src=, offset_dst=, flags=" fun a => do
        let off (v : Value) : M Arg := do match v with | .none | .unbound => pure Arg.null | v => do pure (Arg.b (← fresh (leBytes (← ssize v) 8)))
        let n ← ssize a[2]!
        if n < 0 then valueError "count cannot be negative"
        return .int (← sys "splice" #[.i (← cInt a[0]!), ← off a[3]!, .i (← cInt a[1]!), ← off a[4]!, .i n, .i (← optInt a[5]! 0)]),
      ← f "copy_file_range" "src, dst, count, offset_src=, offset_dst=" fun a => do
        let off (v : Value) : M Arg := do match v with | .none | .unbound => pure Arg.null | v => do pure (Arg.b (← fresh (leBytes (← ssize v) 8)))
        let n ← ssize a[2]!
        if n < 0 then valueError "negative value for 'count' not allowed"
        return .int (← sys "copy_file_range" #[.i (← cInt a[0]!), ← off a[3]!, .i (← cInt a[1]!), ← off a[4]!, .i n, .i 0]),
      ← f "getrandom" "size, flags=" fun a => do
        let n ← ssize a[0]!
        if n < 0 then osErrN 22
        let b ← roomM n.toNat
        let r ← sys "getrandom" #[.b b, .i n, .i (← optInt a[1]! 0)]
        return .bytes (b.extract 0 r.toNat),
      ← ints "setns" "fd, nstype=", ← ints "unshare" "flags",
      ← f "strerror" "code, /" fun a => return mkText (← Ffi.strerror (← cInt a[0]!)),
      ← f "system" "command" fun a => do
        let p ← fsPath a[0]!
        audit "os.system" #[.bytes p.b]
        io (do (← IO.getStdout).flush)
        return .int (← system p.b),
      ← f "tcgetpgrp" "fd, /" fun a => return .int (int32 (← sys "tcgetpgrp" #[.i (← cInt a[0]!)])),
      ← ints "tcsetpgrp" "fd, pgid, /",
      ← f "times" "" fun _ => do
        let b ← room 32
        let r ← c "times" #[.b b]
        let t (n : Int) : Value := .float (Float.ofInt n / 100.0)
        structSeq timesT 5 #[t (i64 b 0), t (i64 b 8), t (i64 b 16), t (i64 b 24), t r],
      ← f "umask" "mask, /" fun a => return .int (← ci "umask" #[.i (← cInt a[0]!)]),
      ← f "uname" "" fun _ => do
        let w := plat 65 256
        let b ← room (6 * w)
        discard <| sys "uname" #[.b b]
        structSeq unameT 5 ((Array.range 5).map fun i => mkText (fsDecode (upToNul (b.extract (w * i) (w * i + w))))),
      ← f "urandom" "size, /" fun a => do
        let n ← ssize a[0]!
        if n < 0 then valueError "negative argument not allowed"
        sizeOk n.toNat
        return .bytes (← io (IO.getRandomBytes n.toNat.toUSize)),
      ← f "utime" "path, times=, *, ns=, dir_fd=, follow_symlinks=" fun a => do
        let p ← pathOf a[0]! "utime" (fd := true)
        let a := a.set! 0 p.v
        let hasT := !(a[1]! matches .unbound | .none)
        if hasT && !(a[2]! matches .unbound) then valueError "utime: you may specify either 'times' or 'ns' but not both"
        let ts ← if hasT then do
            let .tuple #[x, y] := a[1]!.prim | typeError "utime: 'times' must be either a tuple of two ints or None"
            pure (Arg.b ((← timespec x) ++ (← timespec y)))
          else match a[2]! with
            | .unbound => pure Arg.null
            | v => do
              let .tuple #[x, y] := v.prim | typeError "utime: 'ns' must be a tuple of two ints"
              let g (v : Value) : M ByteArray := do let n ← index v; return leBytes (n.fdiv 1000000000) 8 ++ leBytes (n.fmod 1000000000) 8
              pure (Arg.b ((← g x) ++ (← g y)))
        let fl ← optBool a[4]! true
        follow "utime" p a[3]! fl
        audit "os.utime" #[a[0]!, orNone a[1]!, orNone a[2]!, dirA a[3]!]
        match p.fd with
        -- CPython names no file here
        | some fd => sys0 "futimens" #[.i fd, ts]
        | none => sys0 "utimensat" #[.i (← dirFd a[3]!), z p.b, ts, .i (nofollow fl)],
      ← f "wait" "" fun _ => do let b ← room 8; let r ← sys "wait4" #[.i (-1), .b b, .i 0, .null]; return two (int32 r) b,
      ← f "waitpid" "pid, options, /" fun a => do let b ← room 8; let r ← sys "wait4" #[.i (← cInt a[0]!), .b b, .i (← cInt a[1]!), .null]; return two (int32 r) b,
      ← f "wait3" "options" fun a => do
        let b ← room 8
        let u ← room 144
        let r ← sys "wait4" #[.i (-1), .b b, .i (← cInt a[0]!), .b u]
        return .tuple #[.int (int32 r), .int (i32 b 0), ← waitRusage u],
      ← f "wait4" "pid, options" fun a => do
        let b ← room 8
        let u ← room 144
        let r ← sys "wait4" #[.i (← cInt a[0]!), .b b, .i (← cInt a[1]!), .b u]
        return .tuple #[.int (int32 r), .int (i32 b 0), ← waitRusage u],
      ← f "waitid" "idtype, id, options, /" fun a => do
        let b ← room 128
        discard <| sys "waitid" #[.i (← cInt a[0]!), .i (← index a[1]!), .b b, .i (← cInt a[2]!)]
        if i32 b 16 == 0 then return .none
        structSeq waitidT 5 #[.int (i32 b 16), .int (u32 b 20), .int (i32 b 0), .int (i32 b 24), .int (i32 b 8)]]
    -- what macOS has and Linux has not
    let macOnly : List (String × Value) ← if !isMac then pure [] else pure [
      ← f "chflags" "path, flags, follow_symlinks=" fun a => do
        let p ← pathOf a[0]! "chflags"
        let a := a.set! 0 p.v
        audit "os.chflags" #[a[0]!, a[1]!]
        sys0 (if ← optBool a[2]! true then "chflags" else "lchflags") #[z p.b, .i (← index a[1]!)] a[0]!,
      ← f "lchflags" "path, flags" fun a => do
        let p ← pathOf a[0]! "lchflags"
        let a := a.set! 0 p.v
        audit "os.chflags" #[a[0]!, a[1]!]
        sys0 "lchflags" #[z p.b, .i (← index a[1]!)] a[0]!,
      ← f "lchmod" "path, mode" fun a => do
        let p ← pathOf a[0]! "lchmod"
        let a := a.set! 0 p.v
        audit "os.chmod" #[a[0]!, a[1]!, .int (-1)]
        sys0 "lchmod" #[z p.b, .i (← cInt a[1]!)] a[0]!,
      ← f "_fcopyfile" "in_fd, out_fd, flags, /" fun a => do sys0 "fcopyfile" #[.i (← cInt a[0]!), .i (← cInt a[1]!), .null, .i (← cInt a[2]!)]]
    return (Consts.parse "posix").map (fun (k, n) => (k, Value.int n)) ++
      without absentOnMac (part1 ++ part2 ++ part3) ++ macOnly ++ [
      ("sysconf_names", ← names "sysconf_names"), ("confstr_names", ← names "confstr_names"), ("pathconf_names", ← names "pathconf_names")]
where
  absentOnMac : String := "waitid_result sched_param eventfd eventfd_read eventfd_write fdatasync getresuid getresgid setresuid setresgid getxattr listxattr setxattr removexattr \
    memfd_create pidfd_open posix_fadvise posix_fallocate sched_getaffinity sched_setaffinity sched_getparam sched_setparam sched_getscheduler sched_setscheduler \
    sched_rr_get_interval splice copy_file_range getrandom setns unshare waitid"
  /-- `NODEV`, whose parts are all ones too -/
  noDev : Nat := 2 ^ 64 - 1
  device (v : Value) : M Nat := do
    let n ← index v
    if n == -1 then return noDev
    if n < 0 then raise "OverflowError" "can't convert negative int to unsigned"
    if n ≥ 2 ^ 64 then raise "OverflowError" "int too big to convert"
    return n.toNat
  names (t : String) : BaseIO Value := do return .dict (← mkU (Dict.ofStrs ((Consts.parse t).map fun (k, n) => (k, Value.int n))))
  dictSetPure (d : Dict) (n : Int) (k : String) : BaseIO Dict := do
    match ← (dictWith d (.int n) (mkText k)).toBaseIO with | .ok d => return d | .error _ => return d
  dictSetPureB (d : U) (k v : ByteArray) : BaseIO Unit := do
    match ← (dictSetR d (.bytes k) (.bytes v)).toBaseIO with | _ => pure ()
  dictWith (d : Dict) (k v : Value) : M Dict := do let r ← mkU d; dictSetR r k v; rdDict r
  cwd : M ByteArray := do
    let b ← room 4097
    if (← c "getcwd" #[.b b, .i 4096]) == 0 then osErr
    return upToNul b
  statvfs (b : ByteArray) : M Value := do
    let g (i : Nat) : Value := .int (u64 b (8 * i))
    if isMac then
      let h (o : Nat) : Value := .int (u32 b o)
      return ← structSeq statvfsT 10 #[g 0, g 1, h 16, h 20, h 24, h 28, h 32, h 36, g 6, g 7, g 5]
    structSeq statvfsT 10 #[g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 9, g 10, g 8]
  ptr3 (b : ByteArray) : M (Arg × Arg × Arg) := do let p ← dataPtr b; return (.b b, .p (p + 4), .p (p + 8))
  res3 (b : ByteArray) : Value := .tuple #[.int (u32 b 0), .int (u32 b 4), .int (u32 b 8)]
  param (v : Value) : M ByteArray := do
    if !isCls (typeOf v) schedParamT then typeError "must have a sched_param object"
    return leBytes (← cInt (← getattr v "sched_priority")) 4
  timespec (v : Value) : M ByteArray := do
    match v.prim with
    | .float f =>
      let s := f.floor
      let ns := ((f - s) * 1e9).floor
      if f.isNaN then valueError "Invalid value NaN (not a number)"
      return leBytes s.toInt64.toInt 8 ++ leBytes ns.toInt64.toInt 8
    | _ => return leBytes (← index v) 8 ++ leBytes 0 8

initialize
  initPosix
  likeHook.set fun src file => do
    let some s ← statRaw AT_FDCWD src.toUTF8 0 | return
    discard <| c? "chmod" #[z file.toUTF8, .i ((statMode s ||| 0o200) &&& 0o777 : Nat)]

end LeanPython.VM
