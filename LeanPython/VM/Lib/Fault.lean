/- `faulthandler`: tracebacks of the threads on fatal signals, on chosen signals, and after a delay.

A fatal signal is reported from its handler, whatever the state of the interpreter: the process is about to die. Other
reports resume the program afterwards, so they are made between two statements, or by the watching thread while the
interpreter waits in a system call. What writes a report allocates nothing. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Lib.Thread
set_option autoImplicit false

namespace LeanPython.VM.Fault
open Ffi

-- ============================================================
-- The report. It goes out piece by piece, and nothing here makes an object, not even an `Option` or a large number: the allocator may be what is at
-- fault. To check after a change: no `lean_alloc`, `lean_mk` or `lean_apply` in the C code of these functions (`.lake/build/ir`).
-- ============================================================

/-- Write a text; if it is `plain`, 500 characters of it at most, those outside ASCII escaped. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define __errno_location __error\n%:endif\n extern long write(int, const void*, size_t); extern int* __errno_location(void); const uint8_t* s_ = (const uint8_t*)lean_string_cstr(#2); size_t n_ = lean_string_size(#2) - 1, k_ = 0; char b_[5008]; \
  if (#3) { size_t i_ = 0; int c_ = 0; for (; i_ < n_ && c_ < 500; c_++) { uint32_t x_ = s_[i_++]; if (x_ >= 0x80) { int e_ = x_ >= 0xF0 ? 3 : x_ >= 0xE0 ? 2 : 1; x_ &= 0x3F >> e_; while (e_-- && i_ < n_) x_ = x_ << 6 | (s_[i_++] & 0x3F); } \
      if (x_ >= 0xF1800 && x_ < 0xF2000) x_ = x_ - 0xF1800 + 0xD800; if (x_ >= 32 && x_ < 127) b_[k_++] = (char)x_; \
      else { int w_ = x_ < 0x100 ? 2 : x_ < 0x10000 ? 4 : 8; b_[k_++] = 92; b_[k_++] = w_ == 2 ? 'x' : w_ == 4 ? 'u' : 'U'; while (w_--) b_[k_++] = \"0123456789abcdef\"[x_ >> 4 * w_ & 15]; } } \
    if (i_ < n_) { b_[k_++] = '.'; b_[k_++] = '.'; b_[k_++] = '.'; } s_ = (const uint8_t*)b_; n_ = k_; } \
  while (n_) { long r_ = write((int)#1, s_, n_); if (r_ > 0) { s_ += r_; n_ -= r_; } else if (r_ == 0 || *__errno_location() != 4) break; } lean_box(0); })"]
private opaque putPrim (fd : UInt32) (s : @& String) (plain : Bool) : BaseIO Unit
@[noinline] def put (fd : UInt32) (s : @& String) (plain : Bool := false) : BaseIO Unit := putPrim fd s plain
/-- Write a number: 0, the line of a position (`posLine`), which is a large number from line 2,048 on; 1, the number itself; 2, an address. -/
@[extern c inline "({ extern long write(int, const void*, size_t); lean_object* o_ = (lean_object*)#2; int w_ = #3; size_t v_; char b_[24]; int k_ = 24; \
  if (lean_is_scalar(o_)) v_ = w_ ? lean_unbox(o_) : lean_unbox(o_) >> 52; \
  else { int l_ = ((int*)((char*)o_ + 8))[1]; const uint64_t* d_ = *(const uint64_t**)((char*)o_ + 16); v_ = w_ ? d_[0] : d_[0] >> 52 | (l_ > 1 ? d_[1] << 12 : 0); } \
  if (w_ == 2) { for (int i_ = 0; i_ < 16; i_++) { b_[--k_] = \"0123456789abcdef\"[v_ & 15]; v_ >>= 4; } b_[--k_] = 'x'; b_[--k_] = '0'; } else do { b_[--k_] = '0' + v_ % 10; v_ /= 10; } while (v_); \
  long r_ = write((int)#1, b_ + k_, 24 - k_); (void)r_; lean_box(0); })"]
private opaque putNumPrim (fd : UInt32) (n : @& Nat) (kind : UInt8) : BaseIO Unit
@[noinline] def putNum (fd : UInt32) (n : @& Nat) (kind : UInt8) : BaseIO Unit := putNumPrim fd n kind

/-- A stack, the innermost frame first; it runs at `pos`. `n` frames came before. -/
partial def putStack (fd : UInt32) (f : Option Frame) (pos : Nat) (n : Nat := 0) : BaseIO Unit := do
  match f with
  | none => if n == 0 then put fd "  <no Python frame>\n"
  | some fr =>
    if n ≥ 100 then put fd "  ...\n" else
    put fd "  File \""
    put fd fr.code.info.file true
    put fd "\", line "
    putNum fd pos 0
    put fd " in "
    put fd fr.code.info.name true
    put fd "\n"
    putStack fd fr.back fr.callPos (n + 1)

/-- The stack of the thread `id`; `me`: the report is about it. -/
def putThread (fd : UInt32) (id : Nat) (me first : Bool) (f : Option Frame) (pos : Nat) : BaseIO Unit := do
  if !first then put fd "\n"
  put fd (if me then "Current thread " else "Thread ")
  putNum fd id 2
  put fd " (most recent call first):\n"
  if me then if ← collecting.get then put fd "  Garbage-collecting\n"
  putStack fd f pos

/-- A bucket of the table of threads. -/
abbrev Bucket := Std.DHashMap.Internal.AssocList Nat fun _ => TState
/-- The stack of the thread `a` if `one`, else those of all but `a` and `b`; `n`: how many were written before, and the result, after. -/
partial def putBucket (fd : UInt32) (one me : Bool) (a b : Nat) (l : Bucket) (n : Nat) : BaseIO Nat := do
  match l with
  | .nil => return n
  | .cons id s rest =>
    if (id == a) == one && (one || id != b) then
      putThread fd id me (n == 0) s.frame s.pos
      putBucket fd one me a b rest (n + 1)
    else putBucket fd one me a b rest n
partial def putBuckets (fd : UInt32) (one me : Bool) (a b : Nat) (ls : Array Bucket) (i n : Nat) : BaseIO Nat := do
  if h : i < ls.size then putBuckets fd one me a b ls (i + 1) (← putBucket fd one me a b ls[i] n) else return n
/-- The one that runs. A thread that gave its turn is known by its state. -/
def putRunning (fd : UInt32) (run : Nat) (me : Bool) (ls : Array Bucket) (n : Nat) : BaseIO Nat := do
  let k ← putBuckets fd true me run run ls 0 n
  if k == n then putThread fd run me (n == 0) (← curFrame.get) (← curPos.get)
  return n + 1
/-- Stacks of the threads; the report is about `me`, which comes last; 0: about none. -/
def putAll (fd : UInt32) (me : Nat) : BaseIO Unit := do
  let run ← curThread.get
  let ls := (← states.get).inner.inner.buckets
  let n ← putBuckets fd false false run me ls 0 0
  if run == me then discard <| putRunning fd run true ls n
  else
    let n ← putRunning fd run false ls n
    discard <| putBuckets fd true true me me ls 0 n
/-- The stacks of all threads or that of this one. -/
def putText (fd : UInt32) (all : Bool) (me : Nat) : BaseIO Unit := do
  if all then putAll fd me else
  put fd "Stack (most recent call first):\n"
  if ← collecting.get then put fd "  Garbage-collecting\n"
  putStack fd (← curFrame.get) (← curPos.get)

@[extern c inline "({ size_t n_ = lean_string_size(#1) - 1; const char* s_ = lean_string_cstr(#1); (uint8_t)(n_ > 2 && s_[n_ - 3] == '.' && s_[n_ - 2] == 's' && s_[n_ - 1] == 'o'); })"]
private opaque endsSo (s : @& String) : Bool
/-- Is `s` a key of the set? -/
partial def among (s : String) (es : Array SEntry) (i : Nat) : Bool :=
  if h : i < es.size then if (match es[i].k with | .str t => s == t | _ => false) then true else among s es (i + 1) else false
/-- Does the dict of a module say that it comes from a shared library? -/
partial def fromC (es : Array Entry) (i : Nat) : Bool :=
  if h : i < es.size then
    match es[i].k with
    | .str k => if k == "__file__" then (match es[i].v with | .str f => endsSo f | _ => false) else fromC es (i + 1)
    | _ => fromC es (i + 1)
  else false
/-- The names of the standard library, from the dict of `sys`. -/
partial def libNames (es : Array Entry) (i : Nat) : BaseIO (Array SEntry) := do
  if h : i < es.size then
    match es[i].k with
    | .str k =>
      if k == "stdlib_module_names" then match es[i].v with
        | .set s | .fset s => return (← (s.ref PSet).get).tab
        | _ => return #[]
      else libNames es (i + 1)
    | _ => libNames es (i + 1)
  else return #[]
/-- The modules that are neither of the standard library nor in Python. Extension modules in C are known by their file. -/
partial def putExtensions (fd : UInt32) (es : Array Entry) (known : Array SEntry) (native : Std.HashMap String (M Dict)) (i n : Nat) : BaseIO Unit := do
  if h : i < es.size then
    let shown ← match es[i].k with
      | .str s =>
        if among s known 0 || s == "_embed" || s == "_tools" then pure false
        else if native.contains s || s == "sys" || s == "builtins" then pure true
        else match es[i].v with
          | .module m => pure (fromC (← rdDict m).entries 0)
          | _ => pure false
      | _ => pure false
    if shown then
      put fd (if n == 0 then "\nExtension modules: " else ", ")
      if let .str s := es[i].k then put fd s
      putExtensions fd es known native (i + 1) (n + 1)
    else putExtensions fd es known native (i + 1) n
  else if n != 0 then
    put fd " (total: "
    putNum fd n 1
    put fd ")\n"
partial def putModules (fd : UInt32) (es : Array Entry) (i : Nat) : BaseIO Unit := do
  if h : i < es.size then
    match es[i].k with
    | .str k =>
      if k == "sys" then match es[i].v with
        | .module m => putExtensions fd es (← libNames (← rdDict m).entries 0) (← natives.get) 0 0
        | _ => pure ()
      else putModules fd es (i + 1)
    | _ => putModules fd es (i + 1)

/-- Descriptor of a file argument; the object is returned to be kept. -/
def fdOf (v : Value) : M (UInt32 × Value) := do
  let ofFile (f : Value) : M UInt32 := do
    let n ← index (← callMeth f "fileno" #[])
    if n < 0 then raise "RuntimeError" "file.fileno() is not a valid file descriptor"
    try discard <| callMeth f "flush" #[] catch _ => pure ()
    return n.toNat.toUInt32
  if v matches .unbound | .none then
    let e ← match ← tryAttr (← importModule "sys") "stderr" with
      | some e => pure e
      | none => raise "RuntimeError" "unable to get sys.stderr"
    if e matches .none then raise "RuntimeError" "sys.stderr is None"
    return (← ofFile e, e)
  if v.prim matches .int _ | .bool _ then
    let n ← cInt v
    if n < 0 then valueError "file is not a valid file descripter"
    return (n.toNat.toUInt32, .none)
  return (← ofFile v, v)

-- ============================================================
-- Fatal signals
-- ============================================================

structure On where
  fd : UInt32 := 2
  file : Value := .none
  all : Bool := true
instance : Nonempty On := ⟨{}⟩
/-- Set while fatal signals are reported. -/
initialize on : Cell (Option On) ← mkCell none
/-- 0: report the signal `s` to `fd` from now on; 1: put back the action that was in place; 2: the same in the handler, then the first line of the report:
false within another report; 3: the end of it, by the signal itself; 4: another `fd`. All this is in C, with memory of its own: a fault in what follows must kill. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define LP_BUS 10\n%:define LP_ACT 0x11\nstruct act_ { void* f_; unsigned mask_; int flags_; };\n%:else\n%:define LP_BUS 7\n%:define LP_ACT 0x48000000\nstruct act_ { void* f_; char mask_[128]; int flags_; void* r_; };\n%:endif\n static struct act_ was_[32]; static uint32_t set_; static int fd_, busy_; extern int sigaction(int, const void*, void*); extern int raise(int); \
  extern long write(int, const void*, size_t); extern uint32_t lp_fault_signal(uint32_t); uint8_t op_ = #1, r_ = 0; int s_ = (int)#2 & 31; \
  if (op_ == 0) { struct act_ a_ = {(void*)lp_fault_signal}; a_.flags_ = LP_ACT; r_ = sigaction(s_, &a_, &was_[s_]) == 0; if (r_) { set_ |= 1u << s_; fd_ = (int)#3; } } \
  else if (op_ == 4) { fd_ = (int)#3; r_ = 1; } \
  else if (op_ == 3) { __atomic_store_n(&busy_, 0, __ATOMIC_SEQ_CST); raise(s_); raise(s_); } \
  else if (set_ >> s_ & 1) { set_ &= ~(1u << s_); sigaction(s_, &was_[s_], 0); r_ = 1; \
    if (op_ == 2) { char b_[80]; const char* p_[3] = {\"Fatal Python error: \", s_ == LP_BUS ? \"Bus error\" : s_ == 4 ? \"Illegal instruction\" : s_ == 8 ? \"Floating-point exception\" : s_ == 6 ? \"Aborted\" : \"Segmentation fault\", \"\\n\\n\"}; \
      int k_ = 0; for (int i_ = 0; i_ < 3; i_++) for (const char* q_ = p_[i_]; *q_; q_++) b_[k_++] = *q_; long w_ = write(fd_, b_, k_); (void)w_; r_ = !__atomic_exchange_n(&busy_, 1, __ATOMIC_SEQ_CST); } } r_; })"]
private opaque actPrim (op : UInt8) (s fd : UInt32) : BaseIO Bool
-- the handler of SIGSEGV that is in place (`segvPrim`) ends the process when it returns: the second `raise` is for one that a program has put there
@[noinline] def act (op : UInt8) (s : UInt32) (fd : UInt32 := 0) : BaseIO Bool := actPrim op s fd
def fatal : List Nat := [plat 7 10, 4, 8, 6, 11]
/-- The alternate stack. -/
initialize altStack : Cell (Option (USize × ByteArray)) ← mkCell none

@[extern c inline "({ extern unsigned long pthread_self(void); (size_t)pthread_self(); })"] private opaque selfPrim (u : Unit) : BaseIO USize

@[export lp_fault_signal] def onFatal (s : UInt32) : BaseIO UInt32 := do
  if ← act 2 s then
    match ← on.get with
    | some o =>
      putText o.fd o.all (← selfPrim ()).toNat
      putModules o.fd (← rdDict sysModules).entries 0
    | none => pure ()
  discard <| act 3 s
  return 0

def disable : BaseIO Unit := do
  if (← on.get).isNone then return
  on.set none
  for n in fatal do discard <| act 1 n.toUInt32
  if let some (p, old) ← altStack.get then
    discard <| c? "sigaltstack" #[.b old, .null]
    discard <| c? "free" #[.p p]
    altStack.set none
def enable (o : On) : M Unit := do
  let was ← on.get
  on.set (some o)
  if was.isSome then
    discard <| act 4 0 o.fd
    return
  -- the report needs room even when the stack is exhausted
  let p := usz (← c "malloc" #[.i 0x100000])
  if p != 0 then
    let old ← room 24
    if (← ci "sigaltstack" #[.b (leBytes (toI p) 8 ++ plat (leBytes 0 8 ++ leBytes 0x100000 8) (leBytes 0x100000 8 ++ leBytes 0 8)), .b old]) == 0 then altStack.set (some (p, old))
    else discard <| c "free" #[.p p]
  for n in fatal do if !(← act 0 n.toUInt32 o.fd) then osErr

/-- SIGSEGV and SIGBUS. The handler of Lean's runtime tells an exhausted stack from the rest; for the rest it puts back the default action and returns, for the
instruction at fault to fail again. A signal that was sent (`kill`, `raise`) has no such instruction, and the program went on. 0: put this handler before
that one; 1: what it does: the former one, then the signal again, delivered when the handler returns. On macOS `si_code` does not say what was sent. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define LP_BUS2 10\n%:define LP_ACT2 0x41\n%:define LP_SENT(c_) 1\nstruct act2_ { void* f_; unsigned mask_; int flags_; };\n%:else\n%:define LP_BUS2 7\n%:define LP_ACT2 0x08000004\n%:define LP_SENT(c_) ((c_) <= 0)\nstruct act2_ { void* f_; char mask_[128]; int flags_; void* r_; };\n%:endif\n \
  static struct act2_ was2_[2]; extern int sigaction(int, const void*, void*); extern int raise(int); extern uint32_t lp_segv_signal(uint32_t, size_t, size_t); uint8_t r2_ = 0; int s2_ = (int)#2; struct act2_* w2_ = &was2_[s2_ == LP_BUS2]; \
  if (#1 == 0) { if (sigaction(s2_, 0, w2_) == 0 && (size_t)w2_->f_ > 1) { struct act2_ a_ = {(void*)lp_segv_signal}; a_.flags_ = LP_ACT2; r2_ = sigaction(s2_, &a_, 0) == 0; } } \
  else { ((void (*)(int, void*, void*))w2_->f_)(s2_, (void*)#3, (void*)#4); if (LP_SENT(((int*)#3)[2])) raise(s2_); } r2_; })"]
private opaque segvPrim (op : UInt8) (s : UInt32) (info ctx : USize) : BaseIO Bool
@[noinline] def segv (op : UInt8) (s : UInt32) (info ctx : USize) : BaseIO Bool := segvPrim op s info ctx
@[export lp_segv_signal] private def onSegv (s : UInt32) (info ctx : USize) : BaseIO UInt32 := do
  discard <| segv 1 s info ctx
  return 0
initialize do
  discard <| segv 0 11 0 0
  discard <| segv 0 (plat 7 10) 0 0

/-- `Py_FatalError`: `known` when a thread of Python is at fault. -/
def fatalError (known : Bool) (msg : String) : BaseIO Unit := do
  discard <| (do (← IO.getStderr).flush : IO Unit).toBaseIO
  disable
  put 2 "Fatal Python error: "
  put 2 msg
  put 2 (if ← finalizing.get then "\nPython runtime state: finalizing\n\n" else "\nPython runtime state: initialized\n\n")
  let me ← selfPrim ()
  putAll 2 (if known then me.toNat else 0)
  putModules 2 (← rdDict sysModules).entries 0
  discard <| c? "abort" #[]
initialize fatalReport.set (fatalError true)

-- ============================================================
-- Chosen signals
-- ============================================================

def signumOf (v : Value) : M Nat := do
  let n ← cInt v
  if fatal.any fun k => (k : Int) == n then raise "RuntimeError" s!"signal {n} cannot be registered, use enable() instead"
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
    putText o.fd o.all (← curThread.get)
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
/-- What to write when the time has come: descriptor and first line. -/
initialize due : Cell (UInt32 × String) ← mkCell (2, "")
/-- Does the process end then? -/
initialize exits : Cell Bool ← mkCell false

@[export lp_fault_report] def report : BaseIO Unit := do
  let d ← due.get
  put d.1 d.2
  putAll d.1 0

/-- 0: a new number for the current watch; the one that was there ends within 20 ms. 1: a thread for the watch `no`; 0 if the system refuses it. 3: how many
threads of former watches have yet to end. 4: 0 in a process copied from another, where there is none. The word `now_` has the number of the watch, how many
former threads there are (31 bits), and whether the current one has its thread (1 bit). 2: what that thread does. It is in C, for it must not wait for a turn:
the interpreter may be in a long operation from the start. When `ns` nanoseconds have passed, it sets the mark 0 of the state of signals: the interpreter
reports before its next statement. If no statement comes for 0.1 s, the interpreter waits, or is in that operation, and this thread reports. The report changes
counts of objects, hence the turn; if this does not come soon, whoever has it is in the operation, and a child reports, from its copy of the memory: made by
the system call `clone` (56 on x86-64) and not by `fork`, which would wait for locks and tell the program by `SIGCHLD`, it is no child that `os.wait` finds.
Only if there can be none, and on macOS, this thread reports without the turn, as in CPython: the one place where that can happen. `flags`: 1, again and
again; 2, the process ends then. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define LP_MONO 6\n%:define __errno_location __error\n%:else\n%:define LP_MONO 1\n%:endif\n static uint64_t now_; uint64_t o_ = 0, w_ = 0; extern size_t lp_turn(uint8_t, size_t); extern uint32_t leanpython_sig_state(uint32_t, size_t); extern int usleep(unsigned); extern int clock_gettime(int, void*); \
  extern void* malloc(size_t); extern void free(void*); extern int pthread_create(unsigned long*, void*, void*(*)(void*), void*); extern int pthread_detach(unsigned long); extern int pthread_attr_init(void*); \
  extern int pthread_attr_setstacksize(void*, size_t); extern int pthread_attr_destroy(void*); extern int* __errno_location(void); \
  extern lean_object* lp_fault_report(void); extern size_t lp_fault_watch(size_t); size_t r_ = 0; \
  extern long syscall(long, ...); extern int waitpid(int, int*, int); extern void _exit(int); \
  if (#1 == 0 || #1 == 4) { o_ = __atomic_load_n(&now_, __ATOMIC_SEQ_CST); do w_ = ((o_ >> 32) + 1) << 32 | (#1 == 4 ? 0 : ((o_ >> 1 & 0x7FFFFFFF) + (o_ & 1)) << 1); while (!__atomic_compare_exchange_n(&now_, &o_, w_, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)); r_ = w_ >> 32; } \
  else if (#1 == 3) r_ = __atomic_load_n(&now_, __ATOMIC_SEQ_CST) >> 1 & 0x7FFFFFFF; \
  else if (#1 == 1) { size_t at_[8]; unsigned long t_; size_t* a_ = (size_t*)malloc(24); if (a_) { a_[0] = #2; a_[1] = #3; a_[2] = #4; pthread_attr_init(at_); pthread_attr_setstacksize(at_, 0x800000); __atomic_fetch_add(&now_, 1, __ATOMIC_SEQ_CST); \
    r_ = pthread_create(&t_, at_, (void*(*)(void*))lp_fault_watch, a_) == 0; pthread_attr_destroy(at_); if (r_) pthread_detach(t_); else { __atomic_fetch_sub(&now_, 1, __ATOMIC_SEQ_CST); free(a_); } } } \
  else { size_t no_ = ((size_t*)#2)[0], ns_ = ((size_t*)#2)[1], flags_ = ((size_t*)#2)[2]; free((void*)#2); int64_t t_[2], stop_, left_; \
    do { clock_gettime(LP_MONO, t_); stop_ = t_[0] * 1000000000 + t_[1] + (int64_t)ns_; \
      while (__atomic_load_n(&now_, __ATOMIC_SEQ_CST) >> 32 == no_ && (clock_gettime(LP_MONO, t_), left_ = stop_ - t_[0] * 1000000000 - t_[1]) > 0) usleep(left_ < 20000000 ? left_ / 1000 + 1 : 20000); \
      if (__atomic_load_n(&now_, __ATOMIC_SEQ_CST) >> 32 != no_) break; \
      leanpython_sig_state(4, 0); int n_ = 0; while (n_ < 100 && (usleep(1000), leanpython_sig_state(9, 0))) n_++; \
      if (n_ == 100 && leanpython_sig_state(3, 0)) { \
        if (lp_turn(10, 20000000)) { lp_fault_report(); lp_turn(11, 0); } else { \n%:ifdef __APPLE__\nlp_fault_report();\n%:else\nint e_; long p_ = syscall(56, 0, 0, 0, 0, 0); \
          if (p_ <= 0) lp_fault_report(); if (p_ == 0) _exit(0); if (p_ > 0) while (waitpid((int)p_, &e_, 0x40000000) < 0 && *__errno_location() == 4);\n%:endif\n } \
        if (flags_ & 2) _exit(1); } \
    } while (flags_ & 1); o_ = __atomic_load_n(&now_, __ATOMIC_SEQ_CST); do w_ = o_ >> 32 == no_ ? o_ - 1 : o_ - 2; while (!__atomic_compare_exchange_n(&now_, &o_, w_, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)); } r_; })"]
private opaque watchPrim (op : UInt8) (no ns : USize) (flags : UInt8) : BaseIO USize
@[noinline] def watch (op : UInt8) (no ns : USize := 0) (flags : UInt8 := 0) : BaseIO USize := watchPrim op no ns flags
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
  due.set (fd, s!"Timeout ({s / 3600}:{two (s / 60 % 60)}:{two (s % 60)}{frac})!\n")
  exits.set exit
  watchFile.set keep
  -- calls that wait give the turn from now on
  threaded.set true
  if (← watch 1 (← watch 0) (us * 1000).toUSize ((if again then 1 else 0) + if exit then 2 else 0)) == 0 then raise "RuntimeError" "unable to start watchdog thread"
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
    if (← sigState 3 0) != 0 then
      report
      if ← exits.get then discard <| c? "_exit" #[.i 1]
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
        putText fd (← optBool a[1]! true) (← curThread.get)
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
