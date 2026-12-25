/- `faulthandler`: tracebacks of the threads on fatal signals, on chosen signals, and after a delay.

A fatal signal is reported from its handler, whatever the state of the interpreter: the process is about to die. Other
reports resume the program afterwards, so they are made between two statements, or by the watching thread while the
interpreter waits in a system call. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Lib.Thread
set_option autoImplicit false

namespace LeanPython.VM.Fault
open Ffi

def hexId (n : Nat) : String := "0x" ++ hexPad n 16
/-- At most 500 characters, those outside ASCII escaped. -/
def plain (s : String) : String := Id.run do
  let cs := s.toList
  let mut r := ""
  for ch in cs.take 500 do
    let n := ordC ch
    r := if n ≥ 32 && n < 127 then r.push ch else if n < 256 then r ++ "\\x" ++ hexPad n 2 else if n < 65536 then r ++ "\\u" ++ hexPad n 4 else r ++ "\\U" ++ hexPad n 8
  return if cs.length > 500 then r ++ "..." else r

/-- Text of a stack, the innermost frame first; it runs at `pos`. -/
def stackText (f : Option Frame) (pos : Nat) : BaseIO String := do
  if f.isNone then return "  <no Python frame>\n"
  let mut out := ""
  let mut f := f
  let mut pos := pos
  let mut n := 0
  repeat
    let some fr := f | break
    if n ≥ 100 then return out ++ "  ...\n"
    n := n + 1
    out := out ++ s!"  File \"{plain fr.code.info.file}\", line {posLine pos} in {plain fr.code.info.name}\n"
    pos := fr.callPos
    f := fr.back
  return out

/-- Stacks of the threads; `me` is the one the report is about. -/
def allText (me : Option Nat) : BaseIO String := do
  let run ← curThread.get
  let others := (← states.get).toList.filter fun (p : Nat × TState) => p.1 != run
  let ss := others.map fun (p : Nat × TState) => (p.1, p.2.frame, p.2.pos)
  -- a thread that gave its turn is known by its state
  let top ← curFrame.get
  let pos ← curPos.get
  let own := (← states.get)[run]?
  let ss : List (Nat × Option Frame × Nat) := ss ++ [match own with | some s => (run, s.frame, s.pos) | none => (run, top, pos)]
  let ss : List (Nat × Option Frame × Nat) := match me with | some m => ss.filter (fun p => p.1 != m) ++ ss.filter (fun p => p.1 == m) | none => ss
  let mut out := []
  for (id, f, p) in ss do
    let gc := if some id == me && (← collecting.get) then "  Garbage-collecting\n" else ""
    out := out ++ [s!"{if some id == me then "Current thread" else "Thread"} {hexId id} (most recent call first):\n{gc}{← stackText f p}"]
  return "\n".intercalate out
def oneText : BaseIO String := do
  return "Stack (most recent call first):\n" ++ (if ← collecting.get then "  Garbage-collecting\n" else "") ++ (← stackText (← curFrame.get) (← curPos.get))
def text (all : Bool) (me : Option Nat) : BaseIO String := if all then allText me else oneText

def write (fd : Int) (s : String) : BaseIO Unit := do
  let b := s.toUTF8
  discard <| c? "write" #[.i fd, .b b, .i b.size]

/-- Descriptor of a file argument; the object is returned to be kept. -/
def fdOf (v : Value) : M (Int × Value) := do
  let ofFile (f : Value) : M Int := do
    let n ← index (← callMeth f "fileno" #[])
    if n < 0 then raise "RuntimeError" "file.fileno() is not a valid file descriptor"
    try discard <| callMeth f "flush" #[] catch _ => pure ()
    return n
  if v matches .unbound | .none then
    let e ← match ← tryAttr (← importModule "sys") "stderr" with
      | some e => pure e
      | none => raise "RuntimeError" "unable to get sys.stderr"
    if e matches .none then raise "RuntimeError" "sys.stderr is None"
    return (← ofFile e, e)
  if v.prim matches .int _ | .bool _ then
    let n ← cInt v
    if n < 0 then valueError "file is not a valid file descripter"
    return (n, .none)
  return (← ofFile v, v)

-- ============================================================
-- Fatal signals
-- ============================================================

structure On where
  fd : Int := 2
  file : Value := .none
  all : Bool := true
instance : Nonempty On := ⟨{}⟩
/-- Set while fatal signals are reported. -/
initialize on : Cell (Option On) ← mkCell none
def fatal : List (Nat × String) := [(plat 7 10, "Bus error"), (4, "Illegal instruction"), (8, "Floating-point exception"), (6, "Aborted"), (11, "Segmentation fault")]
/-- Actions that were in place, and the alternate stack. -/
initialize before : Cell (Array (Nat × ByteArray)) ← mkCell #[]
initialize altStack : Cell (Option (USize × ByteArray)) ← mkCell none

def extensions : BaseIO String := do
  let mods ← rdDict sysModules
  let known ← match mods.getStr? "sys" with
    | some (.module m) => match (← rdDict m).getStr? "stdlib_module_names" with
      | some (.set s) | some (.fset s) => return ← go mods (← (s.ref PSet).get)
      | _ => pure PSet.empty
    | _ => pure PSet.empty
  go mods known
where
  go (mods : Dict) (known : PSet) : BaseIO String := do
    let hidden := known.live.filterMap fun e => match e.k with | .str s => some s | _ => none
    let nat ← natives.get
    let mut names := #[]
    for (k, m) in mods.items do
      let .str s := k | continue
      if hidden.contains s || s == "_embed" || s == "_tools" then continue
      -- extension modules in C are known by their file
      let file ← match m with
        | .module m => do pure <| match (← rdDict m).getStr? "__file__" with | some (.str f) => f.endsWith ".so" | _ => false
        | _ => pure false
      if file || nat.contains s || s == "sys" || s == "builtins" then names := names.push s
    if names.isEmpty then return ""
    return s!"\nExtension modules: {", ".intercalate names.toList} (total: {names.size})\n"

@[export lp_fault_signal] def onFatal (s : UInt32) : BaseIO UInt32 := do
  let n := s.toNat
  -- a fault in what follows must kill
  for (k, old) in ← before.get do if k == n then discard <| c? "sigaction" #[.i n, .b old, .null]
  let o := (← on.get).getD {}
  write o.fd s!"Fatal Python error: {(fatal.lookup n).getD "Unknown"}\n\n"
  let me := ((← c? "pthread_self" #[]).getD 0).toNat
  write o.fd (← text o.all (some me))
  write o.fd (← extensions)
  discard <| c? "raise" #[.i n]
  -- the runtime's handler of SIGSEGV returns when the stack is not at fault, leaving the default action
  discard <| c? "raise" #[.i n]
  return 0
@[extern c inline "({ extern uint32_t lp_fault_signal(uint32_t); (size_t)lp_fault_signal; })"] private opaque fatalAddrPrim (u : Unit) : BaseIO USize
@[noinline] def fatalAddr (u : Unit) : BaseIO USize := fatalAddrPrim u

def disable : BaseIO Unit := do
  if (← on.get).isNone then return
  on.set none
  for (n, old) in ← before.get do discard <| c? "sigaction" #[.i n, .b old, .null]
  before.set #[]
  if let some (p, old) ← altStack.get then
    discard <| c? "sigaltstack" #[.b old, .null]
    discard <| c? "free" #[.p p]
    altStack.set none
def enable (o : On) : M Unit := do
  let was ← on.get
  on.set (some o)
  if was.isSome then return
  -- the report needs room even when the stack is exhausted
  let p := usz (← c "malloc" #[.i 0x100000])
  if p != 0 then
    let old ← room 24
    if (← ci "sigaltstack" #[.b (leBytes (toI p) 8 ++ plat (leBytes 0 8 ++ leBytes 0x100000 8) (leBytes 0x100000 8 ++ leBytes 0 8)), .b old]) == 0 then altStack.set (some (p, old))
    else discard <| c "free" #[.p p]
  -- SA_NODEFER | SA_ONSTACK
  let act := sigactionOf (leBytes (toI (← fatalAddr ())) 8) 0x48000000
  for (n, _) in fatal do
    let old ← room 152
    if (← ci "sigaction" #[.i n, .b act, .b old]) != 0 then osErr
    before.modify (·.push (n, old))

/-- `Py_FatalError`: `known` when a thread of Python is at fault. -/
def fatalError (known : Bool) (msg : String) : BaseIO Unit := do
  discard <| (do (← IO.getStderr).flush : IO Unit).toBaseIO
  disable
  write 2 s!"Fatal Python error: {msg}\nPython runtime state: {if ← finalizing.get then "finalizing" else "initialized"}\n\n"
  let me := ((← c? "pthread_self" #[]).getD 0).toNat
  write 2 (← allText (if known then some me else none))
  write 2 (← extensions)
  discard <| c? "abort" #[]
initialize fatalReport.set (fatalError true)

-- ============================================================
-- Chosen signals
-- ============================================================

def signumOf (v : Value) : M Nat := do
  let n ← cInt v
  if fatal.any fun (k, _) => (k : Int) == n then raise "RuntimeError" s!"signal {n} cannot be registered, use enable() instead"
  if n < 1 || n > maxSig then valueError "signal number out of range"
  return n.toNat
/-- Action in place before `register`, by signal. -/
initialize former : Cell (Std.HashMap Nat ByteArray) ← mkCell {}

def register (n : Nat) (o : On) (chain : Bool) : M Unit := do
  let act := sigactionOf (leBytes (toI (← onSignalAddr ())) 8) (if chain then 0x40000000 else 0x10000000)
  let old ← room 152
  if (← ci "sigaction" #[.i n, .b act, .b old]) != 0 then osErr
  if !(← sigWatch.get).contains n then former.modify (·.insert n old)
  sigWatch.modify fun m => m.insert n do
    write o.fd (← text o.all (some (← curThread.get)))
    if !chain then return false
    let some old := (← former.get)[n]? | return false
    if u64 old 0 == (← onSignalAddr ()).toNat then return true
    discard <| ci "sigaction" #[.i n, .b old, .null]
    discard <| ci "raise" #[.i n]
    discard <| ci "sigaction" #[.i n, .b act, .null]
    return false
def unregister (n : Nat) : M Bool := do
  if !(← sigWatch.get).contains n then return false
  sigWatch.modify (·.erase n)
  if let some old := (← former.get)[n]? then
    former.modify (·.erase n)
    discard <| ci "sigaction" #[.i n, .b old, .null]
  return true

-- ============================================================
-- After a delay
-- ============================================================

initialize watchFile : Cell Value ← mkCell .none
/-- What to write when the time has come: descriptor, first line, whether to exit afterwards. -/
initialize due : Cell (Int × String × Bool) ← mkCell (2, "", false)

@[export lp_fault_report] def report : BaseIO Unit := do
  let (fd, head, exit) ← due.get
  write fd (head ++ (← allText none))
  if exit then discard <| c? "_exit" #[.i 1]

/-- 0: a new number for the current watch; the one that was there ends within 20 ms. 1: a thread for the watch `no`; 0 if the system refuses it. 3: how many
threads of former watches have yet to end. 4: 0 in a process copied from another, where there is none. The word `now_` has the number of the watch, how many
former threads there are (31 bits), and whether the current one has its thread (1 bit). 2: what that thread does. It is in C, for it must not wait for a turn: the interpreter may be in a long operation from the start. When `ns` nanoseconds have passed, it
sets the mark 0 of the state of signals: the interpreter reports before its next statement. If no statement comes for 0.1 s, the interpreter waits, or is in
that operation, and this thread reports. The report counts objects, hence the turn; if this does not come soon, whoever has it is in the operation, and what
is read may change meanwhile, as in CPython: the one place where that can happen. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define LP_MONO 6\n%:else\n%:define LP_MONO 1\n%:endif\n static uint64_t now_; uint64_t o_ = 0, w_ = 0; extern size_t lp_turn(uint8_t, size_t); extern uint32_t leanpython_sig_state(uint32_t, size_t); extern int usleep(unsigned); extern int clock_gettime(int, void*); \
  extern void* malloc(size_t); extern void free(void*); extern int pthread_create(unsigned long*, void*, void*(*)(void*), void*); extern int pthread_detach(unsigned long); extern int pthread_attr_init(void*); \
  extern int pthread_attr_setstacksize(void*, size_t); extern int pthread_attr_destroy(void*); extern void lean_initialize_thread(void); \
  extern lean_object* lp_fault_report(void); extern size_t lp_fault_watch(size_t); size_t r_ = 0; \
  if (#1 == 0 || #1 == 4) { o_ = __atomic_load_n(&now_, __ATOMIC_SEQ_CST); do w_ = ((o_ >> 32) + 1) << 32 | (#1 == 4 ? 0 : ((o_ >> 1 & 0x7FFFFFFF) + (o_ & 1)) << 1); while (!__atomic_compare_exchange_n(&now_, &o_, w_, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)); r_ = w_ >> 32; } \
  else if (#1 == 3) r_ = __atomic_load_n(&now_, __ATOMIC_SEQ_CST) >> 1 & 0x7FFFFFFF; \
  else if (#1 == 1) { size_t at_[8]; unsigned long t_; size_t* a_ = (size_t*)malloc(24); if (a_) { a_[0] = #2; a_[1] = #3; a_[2] = #4; pthread_attr_init(at_); pthread_attr_setstacksize(at_, 0x800000); __atomic_fetch_add(&now_, 1, __ATOMIC_SEQ_CST); \
    r_ = pthread_create(&t_, at_, (void*(*)(void*))lp_fault_watch, a_) == 0; pthread_attr_destroy(at_); if (r_) pthread_detach(t_); else { __atomic_fetch_sub(&now_, 1, __ATOMIC_SEQ_CST); free(a_); } } } \
  else { size_t no_ = ((size_t*)#2)[0], ns_ = ((size_t*)#2)[1], again_ = ((size_t*)#2)[2]; free((void*)#2); int64_t t_[2], stop_, left_; \
    do { clock_gettime(LP_MONO, t_); stop_ = t_[0] * 1000000000 + t_[1] + (int64_t)ns_; \
      while (__atomic_load_n(&now_, __ATOMIC_SEQ_CST) >> 32 == no_ && (clock_gettime(LP_MONO, t_), left_ = stop_ - t_[0] * 1000000000 - t_[1]) > 0) usleep(left_ < 20000000 ? left_ / 1000 + 1 : 20000); \
      if (__atomic_load_n(&now_, __ATOMIC_SEQ_CST) >> 32 != no_) break; \
      leanpython_sig_state(4, 0); int n_ = 0; while (n_ < 100 && (usleep(1000), leanpython_sig_state(9, 0))) n_++; \
      if (n_ == 100 && leanpython_sig_state(3, 0)) { size_t mine_ = lp_turn(10, 20000000); if (!mine_) lean_initialize_thread(); lp_fault_report(); if (mine_) lp_turn(11, 0); } \
    } while (again_); o_ = __atomic_load_n(&now_, __ATOMIC_SEQ_CST); do w_ = o_ >> 32 == no_ ? o_ - 1 : o_ - 2; while (!__atomic_compare_exchange_n(&now_, &o_, w_, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)); } r_; })"]
private opaque watchPrim (op : UInt8) (no ns : USize) (again : Bool) : BaseIO USize
@[noinline] def watch (op : UInt8) (no ns : USize := 0) (again := false) : BaseIO USize := watchPrim op no ns again
@[export lp_fault_watch] private def watchMain (arg : USize) : BaseIO USize := watch 2 arg

def later (secs : Value) (again : Bool) (file : Value) (exit : Bool) : M Unit := do
  let ns ← nsOf secs true
  let us := ((ns + 999) / 1000).toNat
  if ns ≤ 0 then valueError "timeout must be greater than 0"
  if us ≥ 9223372036854775 then raise "OverflowError" "timeout value is too large"
  let (fd, keep) ← fdOf file
  let s := us / 1000000
  let two (n : Nat) : String := if n < 10 then s!"0{n}" else toString n
  let frac := if us % 1000000 == 0 then "" else "." ++ String.ofList ((toString (1000000 + us % 1000000)).toList.drop 1)
  due.set (fd, s!"Timeout ({s / 3600}:{two (s / 60 % 60)}:{two (s % 60)}{frac})!\n", exit)
  watchFile.set keep
  -- calls that wait give the turn from now on
  threaded.set true
  if (← watch 1 (← watch 0) (us * 1000).toUSize again) == 0 then raise "RuntimeError" "unable to start watchdog thread"
def cancel : BaseIO Unit := do
  discard <| watch 0
  discard <| sigState 3 0
  watchFile.set .none

@[extern c inline "({ volatile char x_; (size_t)&x_; })"] private opaque stackPtr (u : Unit) : BaseIO USize
/-- Go down the stack as far as `limit`; returns the calls made. -/
@[noinline] partial def descend (limit : USize) : BaseIO Nat := do
  if (← stackPtr ()) < limit then return 1
  let n ← descend limit
  return n + 1

def init : BaseIO Unit := do
  attendHook.modify fun old => do
    old
    if (← sigState 3 0) != 0 then report
  -- those told to end look at it every 20 ms
  leavingThreads.set do return (← watch 3).toNat
  -- no thread of the parent is there
  afterForkChild.modify fun old => do old; discard <| watch 4; cancel
  defMod "faulthandler" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "faulthandler" n sig g
    return [
      ← f "enable" "file=None, all_threads=True" fun a => do
        let (fd, file) ← fdOf a[0]!
        enable { fd, file, all := ← optBool a[1]! true }
        return .none,
      ← f "disable" "" fun _ => do let b := (← on.get).isSome; disable; return .bool b,
      ← f "is_enabled" "" fun _ => return .bool (← on.get).isSome,
      ← f "dump_traceback" "file=None, all_threads=True" fun a => do
        let (fd, _) ← fdOf a[0]!
        write fd (← text (← optBool a[1]! true) (some (← curThread.get)))
        return .none,
      ← f "dump_traceback_later" "timeout, repeat=False, file=None, exit=False" fun a => do
        later a[0]! (← optBool a[1]! false) a[2]! (← optBool a[3]! false)
        return .none,
      ← f "cancel_dump_traceback_later" "" fun _ => do cancel; return .none,
      ← f "register" "signum, file=None, all_threads=True, chain=False" fun a => do
        let n ← signumOf a[0]!
        let (fd, file) ← fdOf a[1]!
        register n { fd, file, all := ← optBool a[2]! true } (← optBool a[3]! false)
        return .none,
      ← f "unregister" "signum, /" fun a => do return .bool (← unregister (← signumOf a[0]!)),
      ← f "_read_null" "" fun _ => do discard <| c "strlen" #[.null]; return .none,
      ← f "_sigsegv" "release_gil=False, /" fun a => do
        for _ in [0:2] do
          if ← optBool a[0]! false then discard <| blocking "raise" #[.i 11] else discard <| c "raise" #[.i 11]
        return .none,
      ← f "_fatal_error_c_thread" "" fun _ => do
        let t ← (IO.asTask (prio := .dedicated) (fatalError false "faulthandler_fatal_error_thread: in new thread" : BaseIO Unit) : BaseIO _)
        discard <| IO.wait t
        return .none,
      ← f "_sigabrt" "" fun _ => do discard <| c "abort"; return .none,
      ← f "_sigfpe" "" fun _ => do discard <| c "raise" #[.i 8]; return .none,
      ← f "_stack_overflow" "" fun _ => do
        let p ← stackPtr ()
        let n ← descend (p - 0x6400000)
        raise "RuntimeError" s!"unable to raise a stack overflow (allocated {0x6400000} bytes on the stack, {n} recursive calls)"]
initialize init

end LeanPython.VM.Fault
