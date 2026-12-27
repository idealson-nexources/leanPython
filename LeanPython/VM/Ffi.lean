/- Calls to functions of the C library, found by name at run time.

Only this file knows about C: a function is looked up with `dlsym` and called with integer (or floating-point) arguments.
Memory given to C is held by `ByteArray`s. -/
import LeanPython.VM.Mod
import Std.Data.TreeMap
set_option autoImplicit false

namespace LeanPython.VM.Ffi

@[extern "dlsym"] private opaque dlsym (handle name : USize) : BaseIO USize
@[extern c inline "((size_t)lean_string_cstr(#1))"] private opaque strPtr (s : @& String) : BaseIO USize
/-- Address of the contents. -/
@[extern c inline "((size_t)lean_sarray_cptr(#1))"] opaque dataPtr (b : @& ByteArray) : BaseIO USize
@[extern c inline "((size_t(*)(size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t))#1)(#2,#3,#4,#5,#6,#7,#8,#9)"]
private opaque call8 (f a b c d e g h i : USize) : BaseIO USize
/-- For a variadic function on macOS (ARM64): the arguments after the fixed ones are read on the stack, never in registers. -/
@[extern c inline "((size_t(*)(size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t))#1)(#2,#3,#4,#5,#6,#7,#8,#9,#10,#11,#12,#13,#14,#15)"]
private opaque call14 (f a b c d e g h i s0 s1 s2 s3 s4 s5 : USize) : BaseIO USize
/-- macOS: other names, numbers and structures than Linux. -/
@[inline] def isMac : Bool := System.Platform.isOSX
/-- A number of the C library: on Linux, on macOS. -/
@[inline] def plat {α : Type} (linux mac : α) : α := if isMac then mac else linux
/-- `struct sigaction`: handler, signals blocked meanwhile, flags by their numbers of Linux (`SA_ONSTACK`, `SA_RESTART`, `SA_NODEFER`, `SA_SIGINFO`). -/
def sigactionOf (handler : ByteArray) (flags : Nat) : ByteArray :=
  let le (v n : Nat) := (List.range n).foldl (fun (b : ByteArray) i => b.push (v >>> (8 * i)).toUInt8) .empty
  let on (l m : Nat) := if flags &&& l != 0 then m else 0
  if isMac then handler ++ le 0 4 ++ le (on 0x08000000 1 ||| on 0x10000000 2 ||| on 0x40000000 0x10 ||| on 4 0x40) 4
  else handler ++ le 0 128 ++ le flags 8 ++ le 0 8
/-- How many fixed arguments the variadic functions called by name have. -/
def fixedArgs : List (String × Nat) := [("open", 2), ("openat", 3), ("fcntl", 2), ("ioctl", 2), ("semctl", 3), ("shm_open", 2), ("sem_open", 2), ("syscall", 1),
  ("syslog", 2), ("snprintf", 3), ("printf", 1), ("fprintf", 2), ("sqlite3_config", 1), ("sqlite3_db_config", 2), ("curl_easy_setopt", 2), ("BIO_printf", 2), ("ulimit", 1)]
@[extern c inline "((double(*)(double,double))#1)(#2,#3)"] private opaque callDD (f : USize) (a b : Float) : BaseIO Float
@[extern c inline "((double(*)(double,double,double))#1)(#2,#3,#4)"] private opaque callDDD (f : USize) (a b c : Float) : BaseIO Float
@[extern c inline "((int32_t*)#1)[0]"] opaque peek32 (p : USize) : BaseIO UInt32
@[extern c inline "((uint8_t*)#1)[0]"] opaque peek8 (p : USize) : BaseIO UInt8
@[extern c inline "((size_t*)#1)[0]"] opaque peek (p : USize) : BaseIO USize
@[extern c inline "(((uint8_t*)#1)[0]=#2, lean_box(0))"] opaque poke8 (p : USize) (v : UInt8) : BaseIO Unit
@[extern c inline "(((int32_t*)#1)[0]=#2, lean_box(0))"] opaque poke32 (p : USize) (v : UInt32) : BaseIO Unit
@[extern c inline "lean_box(0)"] private opaque touch (b : @& ByteArray) : BaseIO Unit
@[extern c inline "lean_box(0)"] private opaque touchS (b : @& String) : BaseIO Unit

/-- State shared with the signal handler: operation 7 makes the thread interrupted by a signal block all others but the two of the C library, given its
context (the mask is at another place on x86-64), 6 counts those done; 8 takes the error of the last failed write to the
wake-up descriptor; operation 5 makes the calling thread the one whose blocking calls signals interrupt; operation 0 handles a signal, 1 sets the wake-up descriptor, 2 the address of the
attention flag, 3 takes the pending mark of a signal, 4 sets it without waking anybody, 9 reads it; 10: is any signal marked? 12 only sets the attention flag; 13: is
anything marked? The marks are those of signals, from 1 to 64, 0 for a report of `faulthandler`, 65 for a call that C code asks for. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define __errno_location __error\n%:endif\n enum { LP_MASK = sizeof(__builtin_va_list) == 24 ? 296 : 40,\n%:ifdef __APPLE__\nLP_MAC = 1\n%:else\nLP_MAC = 0\n%:endif\n}; static volatile uint32_t marks[66], masked; static volatile int wake = -1; static volatile uint32_t werr; static uint8_t * volatile flag; \
  extern long write(int, const void*, unsigned long); extern int* __errno_location(void); \
  extern unsigned long pthread_self(void); extern int pthread_kill(unsigned long, int); static volatile unsigned long target; static volatile int known; \
  uint32_t r = 0; size_t v = #2; \
  switch (#1) { \
  case 6: r = masked; break; case 8: r = werr; werr = 0; break; \
  case 7: { if (LP_MAC) { *(uint32_t*)(v + 4) = 0xffffffffu; masked++; break; } uint8_t* m = (uint8_t*)v + LP_MASK; for (int i = 0; i < 8; i++) m[i] = i == 3 ? 0x7f : i == 4 ? 0xfe : 0xff; masked++; break; } \
  case 5: target = pthread_self(); known = 1; break; \
  case 0: { int e = *__errno_location(); if (known && pthread_self() != target) { pthread_kill(target, (int)v); *__errno_location() = e; break; } marks[v % 66] = 1; if (flag) *(lean_object* volatile*)flag = lean_box(1); \
    if (wake >= 0) { uint8_t c = (uint8_t)v; if (write(wake, &c, 1) < 0) werr = (uint32_t)*__errno_location(); } *__errno_location() = e; break; } \
  case 1: r = (uint32_t)wake; wake = (int)v; break; \
  case 2: flag = (uint8_t*)v; break; \
  case 3: r = __atomic_exchange_n(&marks[v % 66], 0, __ATOMIC_SEQ_CST); break; case 9: r = marks[v % 66]; break; \
  case 10: for (int i = 1; i < 65; i++) r |= marks[i]; break; case 13: for (int i = 0; i < 66; i++) r |= marks[i]; break; case 12: if (flag) *(lean_object* volatile*)flag = lean_box(1); break; \
  case 4: marks[v % 66] = 1; if (flag) *(lean_object* volatile*)flag = lean_box(1); break; \
  } r; })"]
private opaque sigOp (op : UInt32) (v : USize) : UInt32
@[noinline, export leanpython_sig_state] def sigStatePure (op : UInt32) (v : USize) : UInt32 := sigOp op v
@[export leanpython_on_signal] def onSignal (s : UInt32) : UInt32 := sigStatePure 0 s.toUSize
@[export leanpython_on_mask] def onMask (_ : UInt32) (_ ctx : USize) : UInt32 := sigStatePure 7 ctx
/-- The same as an action, which the compiler can neither drop nor move. -/
@[extern c inline "({ extern uint32_t leanpython_sig_state(uint32_t, size_t); leanpython_sig_state(#1, #2); })"]
opaque sigState (op : UInt32) (v : USize) : BaseIO UInt32
@[extern c inline "((size_t)leanpython_on_signal)"] private opaque onSignalAddrPrim (u : Unit) : BaseIO USize
@[extern c inline "((size_t)leanpython_on_mask)"] private opaque onMaskAddrPrim (u : Unit) : BaseIO USize
@[noinline] def onMaskAddr (u : Unit) : BaseIO USize := onMaskAddrPrim u
@[noinline] def onSignalAddr (u : Unit) : BaseIO USize := onSignalAddrPrim u

/-- Which of the descriptors 0, 1 and 2 were closed (bits 0 to 2) when the process began: the runtime then opens
`/dev/null` in their place, so the loader calls this before anything else. -/
@[extern c inline "({ extern uint32_t leanpython_closed_std(uint32_t); extern int fcntl(int, int, ...); static uint32_t st; \
  static uint32_t (*const at_load)(uint32_t) __attribute__((used,\n%:ifdef __APPLE__\nsection(\"__DATA,__mod_init_func,mod_init_funcs\")\n%:else\nsection(\".init_array\")\n%:endif\n)) = leanpython_closed_std; (void)at_load; \
  if (!(st & 8)) { st = 8; for (int i = 0; i < 3; i++) if (fcntl(i, 1) < 0) st |= 1u << i; } st + (#1 & 0); })"]
private opaque closedOp (x : UInt32) : UInt32
@[noinline, export leanpython_closed_std] def closedStdPure (x : UInt32) : UInt32 := closedOp x
/-- In the place of `initialize_libuv` of Lean's runtime (`lakefile.lean`, Linux), which would open seven descriptors, that a program sees, and start a
thread for the timers and sockets of `Std.Async`: nothing here asks for them. -/
@[noinline, export leanpython_no_event_loop] def noEventLoop (x : UInt32) : UInt32 := x
def closedStd : BaseIO Nat := do return (closedStdPure 0).toNat &&& 7

/-- Address of the value held by a reference. -/
def refValueAddr (r : U) : BaseIO USize := do return r.addr + 8

/-- Addresses already found, plus one; 0 for a name not seen yet. `v` other than 0 is kept for this name. Threads come here without
their turn, hence neither a value of Lean, whose reference would be taken in turn, nor a lock: a process copied by `fork` in the meantime would
wait for ever for a thread that it does not have. A name is put in a free place, then its address; between the two it is looked for again. -/
@[extern c inline "({ static struct { char* n; size_t a; } t_[4096]; extern int strcmp(const char*, const char*); extern char* strdup(const char*); extern void free(void*); \
  char const* n_ = lean_string_cstr(#1); size_t v_ = #2, r_ = 0; uint32_t h_ = 2166136261u; for (char const* p_ = n_; *p_; p_++) h_ = (h_ ^ (uint8_t)*p_) * 16777619u; \
  for (uint32_t k_ = 0; k_ < 4096; k_++) { size_t i_ = (h_ + k_) & 4095; char* m_ = __atomic_load_n(&t_[i_].n, __ATOMIC_ACQUIRE); \
    if (!m_) { char* c_ = v_ ? strdup(n_) : 0; if (!c_) break; \
      if (__atomic_compare_exchange_n(&t_[i_].n, &m_, c_, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) m_ = c_; else free(c_); } \
    if (strcmp(m_, n_) == 0) { if (v_) __atomic_store_n(&t_[i_].a, v_, __ATOMIC_RELAXED); r_ = __atomic_load_n(&t_[i_].a, __ATOMIC_RELAXED); break; } } r_; })"]
private opaque symsPrim (n : @& String) (v : USize) : BaseIO USize
@[noinline] private def symsOp (n : String) (v : USize) : BaseIO USize := symsPrim n v

/-- The libraries that `openLib` loaded on macOS: `h` is added; `h` = 0: the address of `n` in the first that has it, or 0. They come before what is loaded for all:
the shared library of Lean, which programs that embed the interpreter use, shows an OpenSSL of its own. -/
@[extern c inline "({ static size_t t_[32]; static uint32_t n_; extern size_t dlsym(size_t, size_t); size_t h_ = #1, r_ = 0; \
  if (h_) { uint32_t i_ = __atomic_fetch_add(&n_, 1, __ATOMIC_ACQ_REL); if (i_ < 32) __atomic_store_n(&t_[i_], h_, __ATOMIC_RELEASE); } \
  else for (uint32_t i_ = 0; i_ < 32 && !r_; i_++) { size_t l_ = __atomic_load_n(&t_[i_], __ATOMIC_ACQUIRE); if (!l_) break; r_ = dlsym(l_, (size_t)lean_string_cstr(#2)); } r_; })"]
private opaque inLibsPrim (h : USize) (n : @& String) : BaseIO USize
@[noinline] private def inLibs (h : USize) (n : String) : BaseIO USize := inLibsPrim h n

def sym? (n : String) : BaseIO (Option USize) := do
  let known ← symsOp n 0
  if known != 0 then return if known == 1 then none else some (known - 1)
  let p ← if isMac then inLibs 0 n else pure 0
  let p ← if p != 0 then pure p else dlsym (if isMac then 0 - 2 else 0) (← strPtr n)  -- `RTLD_DEFAULT`
  touchS n
  discard <| symsOp n (p + 1)
  return if p == 0 then none else some p

/-- Argument of a C function. -/
inductive Arg where
  | i (n : Int)
  | p (a : USize)
  /-- Memory: input ending with a zero when C needs it, or room for output. -/
  | b (b : ByteArray)
  | null

def usz (n : Int) : USize := if n ≥ 0 then n.toNat.toUSize else 0 - n.natAbs.toUSize
def toI (u : USize) : Int := u.toUInt64.toInt64.toInt
/-- Results that are a C `int`. -/
def int32 (n : Int) : Int := (n % 0x100000000).toNat.toUInt32.toInt32.toInt

/-- `n` bytes that nobody has written yet: what they are is unknown, to the logic too. -/
@[extern c inline "lean_alloc_sarray(1, #1, #1)"] private opaque allocRaw (n : USize) : BaseIO ByteArray

/-- Fresh memory filled with zeros. -/
@[noinline] def room (n : Nat) : BaseIO ByteArray := do
  let some f ← sym? "memset" | return ByteArray.empty
  let b := ByteArray.mk (Array.replicate 8 0)
  if n ≤ 8 then return ByteArray.mk (Array.replicate n 0)
  -- grown through a size only known at run time, so that no two buffers are shared
  let mut b := b
  if n < 256 then
    for _ in [8:n] do b := b.push 0
    return b
  let r ← allocRaw n.toUSize
  let _ ← call8 f (← dataPtr r) 0 n.toUSize 0 0 0 0 0
  return r

/-- The same for a size that a program chose. -/
def roomM (n : Nat) : M ByteArray := do
  sizeOk n
  room n

/-- Copy that C may write to: a constant expression would be computed once and shared by all calls. -/
@[noinline] def fresh (b : ByteArray) : BaseIO ByteArray := return b.copySlice 0 (← room b.size) 0 b.size

/-- `errno` of the last call made by this thread; operation 1 sets it. -/
@[extern c inline "({ static __thread uint32_t e_; if (#1) e_ = #2; e_; })"] private opaque errnoPrim (op v : UInt32) : BaseIO UInt32
@[noinline, export lp_errno] def errnoOp (op v : UInt32) : BaseIO UInt32 := errnoPrim op v
/-- Is this the main thread (of Python)? -/
initialize inMain : Cell Bool ← mkCell true
/-- Signals, and the calls that wait for the main thread, are for the main thread while it runs the main interpreter. -/
def mayHandle : BaseIO Bool := return (← inMain.get) && (← curInterp.get).id == 0

-- ============================================================
-- Turns, and the calls made without one
-- ============================================================

/- One thread at a time has the turn (the GIL of CPython). **A thread that does not have it touches no object of Lean**: it counts none, makes none, frees
none. Counts are changed without any lock, so that two threads that take or drop the same bytes at the same time leave a wrong count, and those bytes
are freed too early or never; the collector too changes counts and headers for a while, and reads the heap of all threads. So the turn is given and taken
back in C, right around the call (`outPrim`), and a function that C calls takes it before all else (`withTurn`). -/

/-- Counters and conditions of the turns, in memory of C. Operations: 0 make, 1 take the turn: 1, or 0 if this thread has it already, 2 give it, 3 give it to a
thread that waits, then take it back, 4 give it, wait for the release of the lock named by 13 or `ns` nanoseconds, take it back, 5 the lock `ns` was released: the
thread that waits for it since the longest time is woken, and no other, which would only ask for the turn; 6 was the
turn asked for?, 7 set the share of a thread to `ns`: one that has waited so long while no other got the turn asks for it, by the attention flag,
8 wait until a thread that was just made says its number by 9, and return it, 10 take the turn unless this takes `ns` nanoseconds: was it taken?,
11 give the turn, for a thread that ends or may do so: first it hands its pages of the heap over, for the collector may read them while it has no turn, and
takes out of its `pthread` keys the heap that is gone: mimalloc leaves it there, and would read it again when the thread ends, though another may have that memory,
12 this thread is the one that has the turn: the modules may have been initialized by another, 13 the next wait is for the lock `ns`,
14 the lock `ns` is released, as 5, but if the thread that waits for it since the longest time has done so for 1 ms, the lock is handed to it: the result is then
the number of that thread, whose operation 4 returns 2 (the rule is at `handed`, `Lib/Thread.lean`), and the others that wait for this lock are handed none
for 1 ms, so that a lock that many want does not change hands at each release; 15 the next operation 4 begins a new wait: those that follow without it go on with
the same one, and keep their place.
A thread that takes the turn for the first time, or again after 11, also makes ready what the runtime and the allocator keep for each thread. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define LP_MONO 6\n%:define LP_KEY unsigned long\n%:define LP_KEYS 767\n%:define LP_CLOCK(a)\n%:define LP_WAIT(c, m, t, ns) ({ extern int pthread_cond_timedwait_relative_np(void*, void*, const void*); int64_t rel_[2] = {(ns) / 1000000000, (ns) % 1000000000}; (void)(t); pthread_cond_timedwait_relative_np(c, m, rel_); })\n%:else\n%:define LP_MONO 1\n%:define LP_KEY unsigned\n%:define LP_KEYS 1023\n%:define LP_CLOCK(a) ({ extern int pthread_condattr_setclock(void*, int); pthread_condattr_setclock(a, 1); })\n%:define LP_WAIT(c, m, t, ns) pthread_cond_timedwait(c, m, t)\n%:endif\n static struct { size_t m[8], c[4][8]; int held; size_t owner, waiting, switches, begun; int64_t share; int asked; } g_; struct W_ { struct W_* next; size_t key, on, who; int64_t since, due; size_t c[8]; }; static struct W_* list_; static __thread size_t key_; static __thread int64_t since_, due_; int hand_ = 0; extern int pthread_cond_destroy(void*); extern unsigned long pthread_self(void); extern uint32_t leanpython_sig_state(uint32_t, size_t); \
  extern int pthread_mutex_init(void*, void*); extern int pthread_mutex_lock(void*); extern int pthread_mutex_unlock(void*); \
  extern int pthread_condattr_init(void*); extern int pthread_cond_init(void*, void*); \
  extern int pthread_cond_wait(void*, void*); extern int pthread_cond_timedwait(void*, void*, void*); extern int pthread_cond_signal(void*); \
  extern int pthread_cond_broadcast(void*); extern int clock_gettime(int, void*); \
  extern void lean_initialize_thread(void); extern void lean_finalize_thread(void); extern uint8_t lp_keep_aside(uint8_t); static __thread int ready_; \
  extern void* pthread_getspecific(LP_KEY); extern int pthread_setspecific(LP_KEY, const void*); \
  uint8_t op_ = #1; int64_t ns_ = (int64_t)#2; size_t r_ = 0; \
  if (op_ == 11) { static LP_KEY key_; void* heap_ = mi_theap_get_default(); lp_keep_aside(4); lean_finalize_thread(); mi_thread_done(); lp_keep_aside(5); \
    if (pthread_getspecific(key_) != heap_) for (key_ = LP_KEYS; key_ && pthread_getspecific(key_) != heap_; key_--) ; \
    if (pthread_getspecific(key_) == heap_) pthread_setspecific(key_, 0); ready_ = 0; op_ = 2; } \
  if (op_ == 0) { size_t a_[8]; pthread_mutex_init(g_.m, 0); __atomic_store_n(&list_, (struct W_*)0, __ATOMIC_RELAXED); pthread_condattr_init(a_); LP_CLOCK(a_); \
    for (int i_ = 0; i_ < 4; i_++) pthread_cond_init(g_.c[i_], a_); ready_ = g_.held = 1; g_.owner = pthread_self(); g_.waiting = 0; g_.begun = 0; g_.asked = 0; if (!g_.share) g_.share = 5000000; } \
  else if (op_ == 12) { ready_ = g_.held = 1; g_.owner = pthread_self(); } \
  else if (op_ == 7) __atomic_store_n(&g_.share, ns_, __ATOMIC_RELAXED); \
  else if (op_ == 6) r_ = __atomic_load_n(&g_.asked, __ATOMIC_RELAXED); \
  else if (op_ == 13) key_ = #2; \
  else if (op_ == 15) since_ = 0; \
  else if ((op_ == 5 || op_ == 14) && !__atomic_load_n(&list_, __ATOMIC_RELAXED)) ; \
  else { pthread_mutex_lock(g_.m); \
    if (op_ == 5 || op_ == 14) for (struct W_** p_ = &list_; *p_; p_ = &(*p_)->next) if ((*p_)->key == #2) { struct W_* w_ = *p_; __atomic_store_n(p_, w_->next, __ATOMIC_RELAXED); w_->on = 0; \
      if (op_ == 14) { int64_t t_[2]; clock_gettime(LP_MONO, t_); int64_t now_ = t_[0] * 1000000000 + t_[1]; if (now_ >= w_->due) { w_->on = 2; r_ = w_->who; \
        for (struct W_* o_ = w_->next; o_; o_ = o_->next) if (o_->key == #2 && o_->due < now_ + 1000000) o_->due = now_ + 1000000; } } \
      pthread_cond_signal(w_->c); break; } \
    if (op_ == 8) { while (!g_.begun) pthread_cond_wait(g_.c[3], g_.m); r_ = g_.begun; g_.begun = 0; } \
    if (op_ == 9) { g_.begun = (size_t)ns_; pthread_cond_signal(g_.c[3]); } \
    if (op_ == 2 || op_ == 3 || op_ == 4) { g_.held = 0; g_.owner = 0; pthread_cond_signal(g_.c[0]); } \
    if (op_ == 3) { size_t n_ = g_.switches; while (g_.switches == n_ && g_.waiting > 0) pthread_cond_wait(g_.c[1], g_.m); } \
    if (op_ == 4) { int64_t t_[2]; clock_gettime(LP_MONO, t_); if (!since_) { since_ = t_[0] * 1000000000 + t_[1]; due_ = since_ + 1000000; } \
      struct W_ w_ = {0, key_, 1, pthread_self(), since_, due_, {0}}, **p_ = &list_; size_t a_[8]; pthread_condattr_init(a_); LP_CLOCK(a_); pthread_cond_init(w_.c, a_); \
      while (*p_ && (*p_)->since <= since_) p_ = &(*p_)->next; w_.next = *p_; __atomic_store_n(p_, &w_, __ATOMIC_RELAXED); if (ns_ < 0) pthread_cond_wait(w_.c, g_.m); \
      else { t_[1] += ns_ % 1000000000; t_[0] += ns_ / 1000000000 + t_[1] / 1000000000; t_[1] %= 1000000000; \
        LP_WAIT(w_.c, g_.m, t_, ns_); } \
      hand_ = w_.on == 2; due_ = w_.due; if (w_.on == 1) { for (p_ = &list_; *p_ != &w_; p_ = &(*p_)->next) ; __atomic_store_n(p_, w_.next, __ATOMIC_RELAXED); } pthread_cond_destroy(w_.c); } \
    if (op_ == 3 || op_ == 4 || (op_ == 1 || op_ == 10) && !(g_.held && g_.owner == pthread_self())) { r_ = 1; int64_t t_[2], end_ = 0; if (op_ == 10) { clock_gettime(LP_MONO, t_); end_ = t_[0] * 1000000000 + t_[1] + ns_; } \
      g_.waiting++; while (g_.held) { size_t n_ = g_.switches; int64_t s_ = __atomic_load_n(&g_.share, __ATOMIC_RELAXED); clock_gettime(LP_MONO, t_); \
        if (end_ && t_[0] * 1000000000 + t_[1] >= end_) { r_ = 0; break; } \
        t_[1] += s_ % 1000000000; t_[0] += s_ / 1000000000 + t_[1] / 1000000000; t_[1] %= 1000000000; \
        if (LP_WAIT(g_.c[0], g_.m, t_, s_) && g_.held && g_.switches == n_) { __atomic_store_n(&g_.asked, 1, __ATOMIC_RELAXED); leanpython_sig_state(12, 0); } } g_.waiting--; if (r_) { g_.held = 1; g_.owner = pthread_self(); g_.switches++; __atomic_store_n(&g_.asked, 0, __ATOMIC_RELAXED); } \
      if (hand_) r_ = 2; pthread_cond_broadcast(g_.c[1]); } \
    pthread_mutex_unlock(g_.m); if ((op_ == 1 || op_ == 10) && r_ && !ready_) { ready_ = 1; lean_initialize_thread(); } } r_; })"]
private opaque gilPrim (op : UInt8) (ns : USize) : BaseIO USize
@[noinline, export lp_turn] def gilOp (op : UInt8) (ns : USize := 0) : BaseIO USize := gilPrim op ns

/-- What the thread that has the turn does before it gives it for a call of C (false: nobody else can want it, it is kept), and once it has it again
(set by the thread module). -/
initialize releaseHook : Cell (BaseIO Bool × BaseIO Unit) ← mkCell (pure false, pure ())
/-- What a thread does once it has taken the turn for C code that calls us (1: this thread is known, 2: C started it), and before it gives it, told what the
first one returned (set by the thread module). -/
initialize enterHook : Cell (BaseIO UInt8) ← mkCell (pure 1)
initialize leaveHook : Cell (UInt8 → BaseIO Unit) ← mkCell fun _ => pure ()

/-- Call `f` with `errno` set to `e`; without the turn if `give`. This is all that a thread does without it. The new `errno` is kept (`Ffi.errno`). -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define __errno_location __error\n%:endif\n extern size_t lp_turn(uint8_t, size_t); extern uint32_t lp_errno(uint32_t, uint32_t); extern int* __errno_location(void); int give_ = #1; \
  if (give_) lp_turn(2, 0); int* p_ = __errno_location(); *p_ = (int)#2; \
  size_t r_ = ((size_t(*)(size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t))#3)(#4,#5,#6,#7,#8,#9,#10,#11,#12,#13); \
  uint32_t k_ = (uint32_t)*p_; if (give_) lp_turn(1, 0); lp_errno(1, k_); r_; })"]
private opaque outPrim (give : Bool) (e : UInt32) (f a b c d g h i j k l : USize) : BaseIO USize
/-- Call the function of C at `f`, while other threads may run. The memory that these words are the addresses of is kept by the caller until after this
(`keepArgs`). `e`: what `errno` is before. -/
@[noinline] def callOut (f a : USize) (b c d g h i j k l : USize := 0) (e : UInt32 := 0) : BaseIO USize := do
  let (before, after) ← releaseHook.get
  let give ← before
  let r ← outPrim give e f a b c d g h i j k l
  if give then after
  return r

/-- What C gets for one of these arguments: a number, or the address of memory that lives as long as the arguments do. -/
def word (args : Array Arg) (i : Nat) : BaseIO USize := do match args[i]? with
  | some (.i n) => return usz n
  | some (.p a) => return a
  | some (.b b) => dataPtr b
  | _ => return 0
/-- Keep the memory of these arguments until here. -/
@[inline] def keepArgs (args : Array Arg) : BaseIO Unit := do for a in args do if let .b b := a then touch b

/-- Call a C function; its `errno` is kept (see `errno`). `fixed`: the function is variadic, with this many fixed arguments. -/
def callAddr (f : USize) (args : Array Arg) (fixed : Option Nat := none) : BaseIO Int := do
  let v := word args
  let some e ← sym? (if isMac then "__error" else "__errno_location") | return -1
  let ep ← call8 e 0 0 0 0 0 0 0 0
  let (a0, a1, a2, a3) := (← v 0, ← v 1, ← v 2, ← v 3)
  let (a4, a5, a6, a7) := (← v 4, ← v 5, ← v 6, ← v 7)
  poke32 ep 0
  let r ← match if isMac then fixed else none with
    | some k => call14 f a0 a1 a2 a3 a4 a5 a6 a7 (← v k) (← v (k + 1)) (← v (k + 2)) (← v (k + 3)) (← v (k + 4)) (← v (k + 5))
    | none => call8 f a0 a1 a2 a3 a4 a5 a6 a7
  let en ← peek32 ep
  keepArgs args
  discard <| errnoOp 1 en
  return toI r

def c? (name : String) (args : Array Arg) : BaseIO (Option Int) := do
  match ← sym? name with
  | some f => return some (← callAddr f args (if isMac then fixedArgs.lookup name else none))
  | none => return none
/-- Call returning a wide integer or pointer. -/
def c (name : String) (args : Array Arg := #[]) : M Int := do
  match ← c? name args with
  | some r => return r
  | none => raise "NotImplementedError" s!"{name}() is not available on this platform"
/-- Call returning a C `int`. -/
def ci (name : String) (args : Array Arg := #[]) : M Int := return int32 (← c name args)
/-- `c` for a function that may take time: other threads run meanwhile (`callOut`). One call only: what must follow it comes once the turn is back, or is part
of a function in C (`SqliteMod.drain`). -/
def blocking (name : String) (args : Array Arg := #[]) : M Int := do
  let some f ← sym? name | raise "NotImplementedError" s!"{name}() is not available on this platform"
  let v := word args
  -- on macOS what a variadic function takes after its fixed arguments is on the stack: two such words at most
  let k := if isMac then (fixedArgs.lookup name).getD 8 else 8
  let r ← callOut f (← v 0) (← v 1) (← v 2) (← v 3) (← v 4) (← v 5) (← v 6) (← v 7) (← v k) (← v (k + 1))
  keepArgs args
  return toI r
def blockingInt (name : String) (args : Array Arg := #[]) : M Int := return int32 (← blocking name args)

def math2 (name : String) (x : Float) (y : Float := 0) : BaseIO Float := do
  match ← sym? name with | some f => callDD f x y | none => return 0.0 / 0.0
def math3 (name : String) (x y z : Float) : BaseIO Float := do
  match ← sym? name with | some f => callDDD f x y z | none => return 0.0 / 0.0

/-- The calling thread is the first one of the process. -/
def isMainThread : BaseIO Bool := do
  if isMac then return ((← c? "pthread_main_np" #[]).map int32) == some 1
  return (← c? "gettid" #[]) == (← c? "getpid" #[])
/-- Number that the system gives to the calling thread. -/
@[extern c inline "({ uint64_t t_ = 0;\n%:ifdef __APPLE__\nextern int pthread_threadid_np(void*, uint64_t*); pthread_threadid_np(0, &t_);\n%:else\nextern long syscall(long, ...); t_ = (uint64_t)syscall(sizeof(__builtin_va_list) == 24 ? 186 : 178);\n%:endif\n(size_t)t_; })"]
private opaque gettidPrim (u : Unit) : BaseIO USize
@[noinline] def gettid : BaseIO Int := do return (← gettidPrim ()).toNat

-- little-endian access
def getN (b : ByteArray) (o n : Nat) : Nat := if o + n ≤ b.size then natAt b o (o + n) false else (List.range n).foldr (fun i a => a * 256 + (b[o + i]?.getD 0).toNat) 0
def u32 (b : ByteArray) (o : Nat) : Nat := getN b o 4
def i32 (b : ByteArray) (o : Nat) : Int := (getN b o 4).toUInt32.toInt32.toInt
def u64 (b : ByteArray) (o : Nat) : Nat := getN b o 8
def i64 (b : ByteArray) (o : Nat) : Int := (getN b o 8).toUInt64.toInt64.toInt
def leBytes (v : Int) (n : Nat) : ByteArray := putNat (if v < 0 then (v % (256 ^ n : Nat)).toNat else v.toNat) n false (ByteArray.emptyWithCapacity n)
/-- Structure made of (value, size) fields. -/
def struct (fs : List (Int × Nat)) : ByteArray := fs.foldl (fun b (v, n) => b ++ leBytes v n) .empty
def zeroPad (b : ByteArray) (n : Nat) : ByteArray := (List.range (n - b.size)).foldl (fun b _ => b.push 0) b

def memAt (p : USize) (n : Nat) : BaseIO ByteArray := do
  let mut b := ByteArray.empty
  for i in [0:n] do b := b.push (← peek8 (p + i.toUSize))
  return b
/-- Copies between memory and bytes, by `memcpy`. -/
def memRead (p : USize) (n : Nat) : BaseIO ByteArray := do
  let b ← room n
  discard <| c? "memcpy" #[.b b, .p p, .i n]
  return b
def memWrite (p : USize) (b : ByteArray) : BaseIO Unit := discard <| c? "memcpy" #[.p p, .b b, .i b.size]
/-- Bytes up to the first zero. -/
def upToNul (b : ByteArray) : ByteArray := b.extract 0 ((List.range b.size).find? (b[·]! == 0) |>.getD b.size)
def z (b : ByteArray) : Arg := .b (b.push 0)
/-- The bytes of a text of C, without the zero that ends it. -/
def cstrAt (p : USize) : BaseIO ByteArray := do
  if p == 0 then return .empty
  let mut n : USize := 0
  repeat
    if (← peek8 (p + n)) == 0 then break
    n := n + 1
  memRead p n.toNat

-- ============================================================
-- Text and bytes of the system: UTF-8 with surrogate escapes
-- ============================================================

partial def fsDecode (b : ByteArray) : String := Id.run do
  if let some s := utf8? b then return ofRaw s
  let mut out := ""
  let mut i := 0
  while i < b.size do
    let x := b[i]!.toNat
    let n := if x < 0x80 then 1 else if x < 0xC2 then 0 else if x < 0xE0 then 2 else if x < 0xF0 then 3 else if x < 0xF5 then 4 else 0
    match if n == 0 || i + n > b.size then none else String.fromUTF8? (b.extract i (i + n)) with
    | some s => out := out ++ spellRaw s; i := i + n
    | none => out := pushN out (0xDC00 + x); i := i + 1
  return out
def fsEncode (s : String) : M ByteArray := do
  if !(hasSurr s) then return s.toUTF8
  let mut b := ByteArray.empty
  for (n, i) in (points s).toList.zipIdx do
    if n ≥ 0xDC80 && n ≤ 0xDCFF then b := b.push (n - 0xDC00).toUInt8
    else if isSurrN n then throw (← mkExc (excT "UnicodeEncodeError") #[.str "utf-8", mkText s, .int i, .int (i + (((points s).toList.drop i).takeWhile isSurrN).length), .str "surrogates not allowed"])
    else b := b ++ (Char.ofNat n).toString.toUTF8
  return b

def strerror (n : Int) : BaseIO String := do
  match ← c? "strerror" #[.i n] with
  | some p => return fsDecode (← cstrAt (usz p))
  | none => return s!"Unknown error {n}"

/-- `OSError` for an error number. -/
def osErrN {α : Type} (n : Int) (file file2 : Value := .none) : M α := do
  let msg := Value.str (← strerror n)  -- one form: ASCII
  let args := if file matches .none then #[.int n, msg] else if file2 matches .none then #[.int n, msg, file] else #[.int n, msg, file, .none, file2]
  throw (← call (excT "OSError") args)
def errno : BaseIO Nat := return (← errnoOp 0 0).toNat
def osErr {α : Type} (file file2 : Value := .none) : M α := do osErrN (← errno) file file2

/-- What C code asked to do last, when an extension module was loaded. -/
initialize endHook : Cell (BaseIO Unit) ← mkCell (pure ())
/-- The program is over: its last objects go away. -/
initialize finalizing : Cell Bool ← mkCell false

/-- UTF-8 mode, the encoding of the `LC_CTYPE` locale, and whether files names and arguments follow it (as `ascii`). -/
initialize utf8Mode : Cell Bool ← mkCell true
initialize localeEnc : Cell String ← mkCell "UTF-8"
/-- Encoding of the files opened without saying which. -/
def textEnc : BaseIO String := do if ← utf8Mode.get then return "utf-8" else localeEnc.get

/-- Runs the Python handlers of the signals received. -/
initialize signalHook : Cell (M Unit) ← mkCell (pure ())

/-- How many functions of Python C code has from ctypes: a thread that C started may call them at any time. -/
initialize lentCalls : Cell Nat ← mkCell 0
/-- The stack of the first thread is the one that the system makes longer as it is used, up to a limit (`RLIMIT_STACK`): its addresses count only once
they are used. That limit is raised here, as far as nothing else stands below; other programs, and `resource`, know the one that was given.
0: raise it, to `n` at most; 1: put the given one back, for a program that takes our place; 2: raise it again; 3: the given one; 4: ours, 0 if it is not
in place; 5: the one in place is ours and `n` the given one. -/
@[extern c inline "({\n%:ifdef __APPLE__\n/* the size of the first stack is fixed when the program is linked: nothing to raise */ extern int getrlimit(int, void*); uint8_t op_ = #1; size_t l_[2]; (void)#2; if (getrlimit(3, l_) != 0) l_[0] = 0; op_ == 3 ? l_[0] : (size_t)0;\n%:else\n extern int getrlimit(int, void*); extern int setrlimit(int, const void*); extern void* mmap(void*, size_t, int, int, int, long); extern int munmap(void*, size_t); extern unsigned long getauxval(unsigned long); \
  static size_t given_, ours_; uint8_t op_ = #1; size_t n_ = #2, r_ = 0, l_[2]; if (getrlimit(3, l_) != 0) l_[0] = l_[1] = 0; \
  if (op_ == 0) { if (l_[0] < n_ && !ours_) { char* top_ = (char*)((getauxval(31) | 0xFFF) + 1); size_t w_ = n_ < l_[1] ? n_ : l_[1]; \
    for (; w_ > l_[0]; w_ -= w_ > 0x800000 ? 0x800000 : w_) { size_t z_ = (w_ - l_[0]) & ~(size_t)0xFFF; if (!z_) break; char* a_ = top_ - (l_[0] & ~(size_t)0xFFF) - z_; \
      char* m_ = (char*)mmap(a_, z_, 0, 0x104022, -1, 0); if (m_ != (char*)-1) munmap(m_, z_); if (m_ == a_) { given_ = l_[0]; l_[0] = w_; if (setrlimit(3, l_) == 0) ours_ = w_; break; } } } } \
  else if (op_ == 4) r_ = ours_ && l_[0] == ours_ ? ours_ : 0; \
  else if (op_ == 5) { given_ = n_; ours_ = l_[0]; } \
  else if (op_ == 2) { if (ours_ && l_[0] == given_) { l_[0] = ours_; setrlimit(3, l_); } } \
  else if (ours_ && l_[0] == ours_) { r_ = given_; if (op_ == 1) { l_[0] = given_; setrlimit(3, l_); } } else r_ = l_[0]; r_; \n%:endif\n})"]
private opaque stackLimitPrim (op : UInt8) (n : USize) : BaseIO USize
@[noinline] def stackLimit (op : UInt8) (n : USize := 0) : BaseIO USize := stackLimitPrim op n

@[extern c inline "({ extern unsigned long pthread_self(void); (size_t)pthread_self(); })"] private opaque selfPrim (u : Unit) : BaseIO USize
@[noinline] def thisThread : BaseIO Nat := do return (← selfPrim ()).toNat
/-- Take the turn for the C code that called us, unless this thread has kept it (0): in a finalizer, or in a function of C that was called without giving
the turn. To give it then would let this thread and another one run at the same time. -/
@[noinline] def enterTurn : BaseIO UInt8 := do
  if (← gilOp 1) == 0 then return 0
  (← enterHook.get)
@[noinline] def leaveTurn (how : UInt8) : BaseIO Unit := do
  if how == 0 then return
  (← leaveHook.get) how
  discard <| gilOp (if how == 2 then 11 else 2)
/-- Run `act` for the C code that called us. Inlined, and `act` is a function, so that the one that C calls makes and frees nothing before `enterTurn` and after
`leaveTurn` (`tests/turns.py` looks at the C code). -/
@[always_inline, inline] def withTurn {α : Type} (act : Unit → BaseIO α) : BaseIO α := do
  let how ← enterTurn
  let r ← act ()
  leaveTurn how
  return r

/-- The import lock of `imp`: the thread that holds it (`pthread_self`) and how many times. -/
initialize importLock : Cell (Nat × Nat) ← mkCell (0, 0)
def acquireImport : M Unit := do
  let me := (← c "pthread_self" #[]).toNat
  repeat
    let (o, n) ← importLock.get
    if n == 0 || o == me then importLock.set (me, n + 1); break
    discard <| blocking "usleep" #[.i 500]
def releaseImport : BaseIO Unit := importLock.modify fun (o, n) => (o, n - 1)

/-- System call that returns -1 on error, repeated when interrupted by a signal. -/
partial def sys (name : String) (args : Array Arg) (file file2 : Value := .none) : M Int := do
  let r ← blocking name args
  if int32 r == -1 then
    if (← errno) == 4 then (← signalHook.get); return ← sys name args file file2
    osErr file file2
  return r
def sys0 (name : String) (args : Array Arg) (file file2 : Value := .none) : M Value := do let _ ← sys name args file file2; return .none

def brew (n : String) : List String := if n.startsWith "/" then [n] else ["/opt/homebrew/opt/" ++ n, "/usr/local/opt/" ++ n]
/-- Load a library for all (RTLD_NOW | RTLD_GLOBAL; the second flag has another number on macOS): the first of these files that is there. Homebrew's
directories are not searched by the system, so they are written in full. -/
def openLib (linux mac : List String) : BaseIO Bool := do
  for n in (if isMac then mac.flatMap brew else linux) do
    let h := (← c? "dlopen" #[z n.toUTF8, .i (plat 0x102 0xA)]).getD 0
    if h != 0 then
      if isMac then discard <| inLibs (usz h) ""
      return true
  return false

/-- Close the descriptors from `lo` to `hi`. macOS has no `close_range`: it is asked which ones are open (`PROC_PIDLISTFDS`). -/
def closeRange (lo hi : Int) : M Unit := do
  if !isMac then
    discard <| c "close_range" #[.i lo, .i hi, .i 0]
    return
  let pid ← ci "getpid" #[]
  let n ← ci "proc_pidinfo" #[.i pid, .i 1, .i 0, .null, .i 0]
  let b ← room (max n 0 + 1024).toNat
  let n ← ci "proc_pidinfo" #[.i pid, .i 1, .i 0, .b b, .i b.size]
  for i in [0:n.toNat / 8] do
    let fd := i32 b (8 * i)
    if lo ≤ fd && fd ≤ hi then discard <| c "close" #[.i fd]

/-- The functions of a module without those that this system does not have. -/
def without {α : Type} (names : String) (l : List (String × α)) : List (String × α) :=
  if isMac then let ns := names.splitOn " "; l.filter fun (n, _) => !ns.contains n else l

end LeanPython.VM.Ffi
