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
attention flag, 3 takes the pending mark of a signal, 4 sets it without waking anybody, 9 reads it; 10: is any signal marked? 12 only sets the attention flag. -/
@[extern c inline "({ enum { LP_MASK = sizeof(__builtin_va_list) == 24 ? 296 : 40 }; static volatile uint32_t marks[65], masked; static volatile int wake = -1; static volatile uint32_t werr; static uint8_t * volatile flag; \
  extern long write(int, const void*, unsigned long); extern int* __errno_location(void); \
  extern unsigned long pthread_self(void); extern int pthread_kill(unsigned long, int); static volatile unsigned long target; static volatile int known; \
  uint32_t r = 0; size_t v = #2; \
  switch (#1) { \
  case 6: r = masked; break; case 8: r = werr; werr = 0; break; \
  case 7: { uint8_t* m = (uint8_t*)v + LP_MASK; for (int i = 0; i < 8; i++) m[i] = i == 3 ? 0x7f : i == 4 ? 0xfe : 0xff; masked++; break; } \
  case 5: target = pthread_self(); known = 1; break; \
  case 0: { int e = *__errno_location(); if (known && pthread_self() != target) { pthread_kill(target, (int)v); *__errno_location() = e; break; } marks[v & 63] = 1; if (flag) *(lean_object* volatile*)flag = lean_box(1); \
    if (wake >= 0) { uint8_t c = (uint8_t)v; if (write(wake, &c, 1) < 0) werr = (uint32_t)*__errno_location(); } *__errno_location() = e; break; } \
  case 1: r = (uint32_t)wake; wake = (int)v; break; \
  case 2: flag = (uint8_t*)v; break; \
  case 3: r = __atomic_exchange_n(&marks[v & 63], 0, __ATOMIC_SEQ_CST); break; case 9: r = marks[v & 63]; break; \
  case 10: for (int i = 0; i < 64; i++) r |= marks[i]; break; case 12: if (flag) *(lean_object* volatile*)flag = lean_box(1); break; \
  case 4: marks[v & 63] = 1; if (flag) *(lean_object* volatile*)flag = lean_box(1); break; \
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
  static uint32_t (*const at_load)(uint32_t) __attribute__((used, section(\".init_array\"))) = leanpython_closed_std; (void)at_load; \
  if (!(st & 8)) { st = 8; for (int i = 0; i < 3; i++) if (fcntl(i, 1) < 0) st |= 1u << i; } st + (#1 & 0); })"]
private opaque closedOp (x : UInt32) : UInt32
@[noinline, export leanpython_closed_std] def closedStdPure (x : UInt32) : UInt32 := closedOp x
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

def sym? (n : String) : BaseIO (Option USize) := do
  let known ← symsOp n 0
  if known != 0 then return if known == 1 then none else some (known - 1)
  let p ← dlsym 0 (← strPtr n)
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
@[noinline] def errnoOp (op v : UInt32) : BaseIO UInt32 := errnoPrim op v
/-- Is this the main thread (of Python)? -/
initialize inMain : Cell Bool ← mkCell true
/-- Signals, and the calls that wait for the main thread, are for the main thread while it runs the main interpreter. -/
def mayHandle : BaseIO Bool := return (← inMain.get) && (← curInterp.get).id == 0

/-- Call a C function; its `errno` is kept (see `errno`). -/
def callAddr (f : USize) (args : Array Arg) : BaseIO Int := do
  let v (i : Nat) : BaseIO USize := do match args[i]? with
    | some (.i n) => return usz n
    | some (.p a) => return a
    | some (.b b) => dataPtr b
    | _ => return 0
  let some e ← sym? "__errno_location" | return -1
  let ep ← call8 e 0 0 0 0 0 0 0 0
  let (a0, a1, a2, a3) := (← v 0, ← v 1, ← v 2, ← v 3)
  let (a4, a5, a6, a7) := (← v 4, ← v 5, ← v 6, ← v 7)
  poke32 ep 0
  let r ← call8 f a0 a1 a2 a3 a4 a5 a6 a7
  let en ← peek32 ep
  for a in args do if let .b b := a then touch b
  discard <| errnoOp 1 en
  return toI r

def c? (name : String) (args : Array Arg) : BaseIO (Option Int) := do
  match ← sym? name with
  | some f => return some (← callAddr f args)
  | none => return none
/-- Call returning a wide integer or pointer. -/
def c (name : String) (args : Array Arg := #[]) : M Int := do
  match ← c? name args with
  | some r => return r
  | none => raise "NotImplementedError" s!"{name}() is not available on this platform"
/-- Call returning a C `int`. -/
def ci (name : String) (args : Array Arg := #[]) : M Int := return int32 (← c name args)

def math2 (name : String) (x : Float) (y : Float := 0) : BaseIO Float := do
  match ← sym? name with | some f => callDD f x y | none => return 0.0 / 0.0
def math3 (name : String) (x y z : Float) : BaseIO Float := do
  match ← sym? name with | some f => callDDD f x y z | none => return 0.0 / 0.0

/-- The calling thread is the first one of the process. -/
def isMainThread : BaseIO Bool := do return (← c? "gettid" #[]) == (← c? "getpid" #[])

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

def cstrAt (p : USize) : BaseIO ByteArray := do
  let mut b := ByteArray.empty
  if p == 0 then return b
  let mut q := p
  repeat
    let x ← peek8 q
    if x == 0 then break
    b := b.push x
    q := q + 1
  return b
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

-- ============================================================
-- Text and bytes of the system: UTF-8 with surrogate escapes
-- ============================================================

partial def fsDecode (b : ByteArray) : String := Id.run do
  if let some s := utf8? b then return s
  let mut out := ""
  let mut i := 0
  while i < b.size do
    let x := b[i]!.toNat
    let n := if x < 0x80 then 1 else if x < 0xC2 then 0 else if x < 0xE0 then 2 else if x < 0xF0 then 3 else if x < 0xF5 then 4 else 0
    match if n == 0 || i + n > b.size then none else String.fromUTF8? (b.extract i (i + n)) with
    | some s => out := out ++ s; i := i + n
    | none => out := out.push (chrN (0xDC00 + x)); i := i + 1
  return out
def fsEncode (s : String) : M ByteArray := do
  if !(hasSurr s) then return s.toUTF8
  let mut b := ByteArray.empty
  for (c, i) in s.toList.zipIdx do
    let n := ordC c
    if n ≥ 0xDC80 && n ≤ 0xDCFF && isSurr c then b := b.push (n - 0xDC00).toUInt8
    else if isSurr c then throw (← mkExc (excT "UnicodeEncodeError") #[.str "utf-8", .str s, .int i, .int (i + 1), .str "surrogates not allowed"])
    else b := b ++ (String.singleton c).toUTF8
  return b

def strerror (n : Int) : BaseIO String := do
  match ← c? "strerror" #[.i n] with
  | some p => return fsDecode (← cstrAt (usz p))
  | none => return s!"Unknown error {n}"

/-- `OSError` for an error number. -/
def osErrN {α : Type} (n : Int) (file file2 : Value := .none) : M α := do
  let msg := Value.str (← strerror n)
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

/-- Lets other threads run during a blocking call (set by the thread module). -/
initialize releaseHook : Cell (BaseIO Unit × BaseIO Unit) ← mkCell (pure (), pure ())
/-- Takes the turn for C code that calls us; the result gives it back (set by the thread module). -/
initialize enterHook : Cell (BaseIO (BaseIO Unit)) ← mkCell (pure (pure ()))
/-- How many functions of Python C code has from ctypes: a thread that C started may call them at any time. -/
initialize lentCalls : Cell Nat ← mkCell 0
/-- The stack of the first thread is the one that the system makes longer as it is used, up to a limit (`RLIMIT_STACK`): its addresses count only once
they are used. That limit is raised here, as far as nothing else stands below; other programs, and `resource`, know the one that was given.
0: raise it, to `n` at most; 1: put the given one back, for a program that takes our place; 2: raise it again; 3: the given one; 4: ours, 0 if it is not
in place; 5: the one in place is ours and `n` the given one. -/
@[extern c inline "({ extern int getrlimit(int, void*); extern int setrlimit(int, const void*); extern void* mmap(void*, size_t, int, int, int, long); extern int munmap(void*, size_t); extern unsigned long getauxval(unsigned long); \
  static size_t given_, ours_; uint8_t op_ = #1; size_t n_ = #2, r_ = 0, l_[2]; if (getrlimit(3, l_) != 0) l_[0] = l_[1] = 0; \
  if (op_ == 0) { if (l_[0] < n_ && !ours_) { char* top_ = (char*)((getauxval(31) | 0xFFF) + 1); size_t w_ = n_ < l_[1] ? n_ : l_[1]; \
    for (; w_ > l_[0]; w_ -= w_ > 0x800000 ? 0x800000 : w_) { size_t z_ = (w_ - l_[0]) & ~(size_t)0xFFF; if (!z_) break; char* a_ = top_ - (l_[0] & ~(size_t)0xFFF) - z_; \
      char* m_ = (char*)mmap(a_, z_, 0, 0x104022, -1, 0); if (m_ != (char*)-1) munmap(m_, z_); if (m_ == a_) { given_ = l_[0]; l_[0] = w_; if (setrlimit(3, l_) == 0) ours_ = w_; break; } } } } \
  else if (op_ == 4) r_ = ours_ && l_[0] == ours_ ? ours_ : 0; \
  else if (op_ == 5) { given_ = n_; ours_ = l_[0]; } \
  else if (op_ == 2) { if (ours_ && l_[0] == given_) { l_[0] = ours_; setrlimit(3, l_); } } \
  else if (ours_ && l_[0] == ours_) { r_ = given_; if (op_ == 1) { l_[0] = given_; setrlimit(3, l_); } } else r_ = l_[0]; r_; })"]
private opaque stackLimitPrim (op : UInt8) (n : USize) : BaseIO USize
@[noinline] def stackLimit (op : UInt8) (n : USize := 0) : BaseIO USize := stackLimitPrim op n

@[extern c inline "({ extern unsigned long pthread_self(void); (size_t)pthread_self(); })"] private opaque selfPrim (u : Unit) : BaseIO USize
@[noinline] def thisThread : BaseIO Nat := do return (← selfPrim ()).toNat
/-- Run `act` for the C code that called us. The turn is taken for it and given back, unless this thread has kept it: in a finalizer, or in a
function of C that was called without giving the turn. To give it then would let this thread and another one run at the same time. -/
def withTurn {α : Type} (act : BaseIO α) : BaseIO α := do
  if (← holder.get) == (← thisThread) then act
  else
    let leave ← (← enterHook.get)
    let r ← act
    leave
    return r
def blocking {α : Type} (act : M α) : M α := do
  let (rel, acq) ← releaseHook.get
  rel
  try
    let r ← act
    let e ← errnoOp 0 0
    acq
    discard <| errnoOp 1 e
    return r
  catch e => acq; throw e

/-- The import lock of `imp`: the thread that holds it (`pthread_self`) and how many times. -/
initialize importLock : Cell (Nat × Nat) ← mkCell (0, 0)
def acquireImport : M Unit := do
  let me := (← c "pthread_self" #[]).toNat
  repeat
    let (o, n) ← importLock.get
    if n == 0 || o == me then importLock.set (me, n + 1); break
    discard <| blocking (c "usleep" #[.i 500])
def releaseImport : BaseIO Unit := importLock.modify fun (o, n) => (o, n - 1)

/-- System call that returns -1 on error, repeated when interrupted by a signal. -/
partial def sys (name : String) (args : Array Arg) (file file2 : Value := .none) : M Int := do
  let r ← blocking (c name args)
  if int32 r == -1 then
    if (← errno) == 4 then (← signalHook.get); return ← sys name args file file2
    osErr file file2
  return r
def sys0 (name : String) (args : Array Arg) (file file2 : Value := .none) : M Value := do let _ ← sys name args file file2; return .none

end LeanPython.VM.Ffi
