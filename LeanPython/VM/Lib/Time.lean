/- `time`, `_signal`, `select`, `fcntl`, `resource`, `pwd`, `grp`, `_posixsubprocess`, `termios`, `syslog`. -/
import LeanPython.VM.Lib.Posix
set_option autoImplicit false
set_option maxRecDepth 4000

namespace LeanPython.VM
open Ffi

initialize structTimeT : Value ← mkStructSeq "time" "struct_time" ["tm_year", "tm_mon", "tm_mday", "tm_hour", "tm_min", "tm_sec", "tm_wday", "tm_yday", "tm_isdst", "tm_zone", "tm_gmtoff"] 9

/-- Seconds as nanoseconds, rounded away from zero for time-outs, down otherwise. -/
def nsOf (v : Value) (up : Bool := false) : M Int := do
  match v.prim with
  | .float f =>
    if f.isNaN then valueError "Invalid value NaN (not a number)"
    let x := f * 1e9
    let r := if up then (if x < 0 then x.floor else x.ceil) else x.floor
    if !(-9.223372036854775808e18 ≤ r && r < 9.223372036854775808e18) then raise "OverflowError" "timestamp out of range for platform time_t"
    return r.toInt64.toInt
  | _ =>
    let some n ← index? v | typeError s!"'{← typeName v}' object cannot be interpreted as an integer"
    if n.natAbs > 9223372036 then raise "OverflowError" "timestamp too large to convert to C _PyTime_t"
    return n * 1000000000
def timespecOf (ns : Int) : ByteArray := leBytes (ns.fdiv 1000000000) 8 ++ leBytes (ns.fmod 1000000000) 8
@[extern c inline "({ extern int clock_gettime(int, long*); long t_[2] = {0, 0}; int r_ = clock_gettime(#1, t_); (uint64_t)(r_ ? 0 : t_[0] * 1000000000L + t_[1]); })"]
private opaque clockPrim (id : UInt32) : BaseIO UInt64
@[noinline] private def clockQuick (id : UInt32) : BaseIO UInt64 := clockPrim id
def clockNs (id : Int) : M Int := do
  if 0 ≤ id && id < plat 4 17 then let t ← clockQuick id.toNat.toUInt32; if t != 0 then return t.toNat
  let b ← room 16
  discard <| sys "clock_gettime" #[.i id, .b b]
  return i64 b 0 * 1000000000 + i64 b 8
/-- Nanoseconds to seconds, as `_PyTime_AsSecondsDouble`: they have 64 bits. (`Float.ofInt` takes 8 µs for the number of today.) -/
def nsFloat (n : Int) : Float := let t := n.toInt64; if t % 1000000000 == 0 then (t / 1000000000).toFloat else t.toFloat / 1e9
/-- Numbers of the clocks: on macOS the monotonic one is that of `mach_absolute_time`, as in CPython. -/
def monoClock : Int := plat 1 8
def procClock : Int := plat 2 12
def threadClock : Int := plat 3 16
def monoNs : M Int := clockNs monoClock

def tmRes (b : ByteArray) : M Value := do
  let i (k : Nat) : Int := i32 b (4 * k)
  let zone ← cstrAt (u64 b 48).toUSize
  structSeq structTimeT 9 #[.int (i 5 + 1900), .int (i 4 + 1), .int (i 3), .int (i 2), .int (i 1), .int (i 0), .int ((i 6 + 6) % 7), .int (i 7 + 1), .int (i 8), .str (fsDecode zone), .int (i64 b 40)]
def timeArg (v : Value) : M Int := do
  match v with
  | .unbound | .none => return (← clockNs 0).fdiv 1000000000
  | _ => match v.prim with
    | .float f =>
      if f.isNaN then valueError "Invalid value NaN (not a number)"
      if f.abs ≥ 9.3e18 then raise "OverflowError" "timestamp out of range for platform time_t"
      return f.floor.toInt64.toInt
    | _ =>
      let n ← index v
      if n.natAbs ≥ 1 <<< 63 then raise "OverflowError" "timestamp out of range for platform time_t"
      return n
def brokenDown (fn : String) (t : Int) : M ByteArray := do
  let b ← room 64
  if fn == "localtime_r" then discard <| c "tzset"
  if (← c fn #[.b (leBytes t 8), .b b]) == 0 then osErr
  return b

/-- `struct tm` from a time tuple. -/
def tmOf (v : Value) (fn : String) : M (ByteArray × Array Int) := do
  let .tuple t := v.prim | typeError "Tuple or struct_time argument required"
  if t.size != 9 then typeError s!"{fn}(): illegal time tuple argument"
  let x ← t.mapM fun v => cInt v
  let y := x[0]! - 1900
  if y < -0x80000000 then raise "OverflowError" "year out of range"
  let f := #[x[5]!, x[4]!, x[3]!, x[2]!, x[1]! - 1, y, (x[6]! + 1).tmod 7, x[7]! - 1, x[8]!]
  let (off, zone) ← match v with
    | .obj c _ _ => if isCls c structTimeT then pure ((← getattr v "tm_gmtoff"), ← getattr v "tm_zone") else pure (.none, .none)
    | _ => pure (.none, .none)
  let zp ← match zone with
    | .str s => do
      -- names live as long as the process
      let k := s.toUTF8.push 0
      let p ← c "strdup" #[.b k]
      pure p
    | _ => pure 0
  let off ← match off with | .int n => pure n | _ => pure 0
  return (f.foldl (fun b n => b ++ leBytes n 4) .empty ++ leBytes 0 4 ++ leBytes off 8 ++ leBytes zp 8 ++ leBytes 0 8, f)
def checkTm (b : ByteArray) (f : Array Int) : M ByteArray := do
  let mut f := f
  if f[4]! == -1 then f := f.set! 4 0 else if f[4]! < 0 || f[4]! > 11 then valueError "month out of range"
  if f[3]! == 0 then f := f.set! 3 1 else if f[3]! < 0 || f[3]! > 31 then valueError "day of month out of range"
  if f[2]! < 0 || f[2]! > 23 then valueError "hour out of range"
  if f[1]! < 0 || f[1]! > 59 then valueError "minute out of range"
  if f[0]! < 0 || f[0]! > 61 then valueError "seconds out of range"
  if f[6]! < 0 then valueError "day of week out of range"
  if f[7]! == -1 then f := f.set! 7 0 else if f[7]! < 0 || f[7]! > 365 then valueError "day of year out of range"
  return f.foldl (fun b n => b ++ leBytes n 4) .empty ++ b.extract 36 b.size
def asctime (f : Array Int) : String :=
  let pad (n : Int) (k : Nat) (c : Char) : String := let s := toString n; "".pushn c (k - s.length) ++ s
  let d := #["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"][f[6]!.toNat]!
  let m := #["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][f[4]!.toNat]!
  s!"{d} {m}{pad f[3]! 3 ' '} {pad f[2]! 2 '0'}:{pad f[1]! 2 '0'}:{pad f[0]! 2 '0'} {f[5]! + 1900}"
def tmFields (b : ByteArray) : Array Int := (Array.range 9).map fun k => i32 b (4 * k)

def initTime : BaseIO Unit := do
  defMod "time" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "time" n sig g
    let clk (n : String) (id : Int) : BaseIO (List (String × Value)) := do
      return [← f n "" fun _ => return .float (nsFloat (← clockNs id)), ← f (n ++ "_ns") "" fun _ => return .int (← clockNs id)]
    let zones : M (List (String × Value)) := do
      let y : Int := 31557600
      let now := (← clockNs 0).fdiv 1000000000
      let t0 := now - now % y
      let one (t : Int) : M (Int × String) := do
        let b ← brokenDown "localtime_r" t
        return (i64 b 40, fsDecode (← cstrAt (u64 b 48).toUSize))
      let (jz, jn) ← one t0
      let (sz, sn) ← one (t0 + y / 2)
      let (std, alt, names) := if jz < sz then (jz, sz, (jn, sn)) else (sz, jz, (sn, jn))
      return [("timezone", .int (-std)), ("altzone", .int (-alt)), ("daylight", .int (if jz != sz then 1 else 0)), ("tzname", .tuple #[.str names.1, .str names.2])]
    let zs ← match ← zones.toBaseIO with | .ok z => pure z | .error _ => pure []
    let strftime (a : Array Value) : M Value := do
      let fmt ← match a[0]!.prim with | .str s => pure s | _ => typeError s!"strftime() argument 1 must be str, not {← typeName a[0]!}"
      let (b, fs) ← match a[1]! with
        | .unbound => do let b ← brokenDown "localtime_r" (← timeArg .none); pure (b, tmFields b)
        | v => tmOf v "strftime"
      let b ← checkTm b fs
      let b := if i32 b 32 < -1 then b.copySlice 0 b 0 0 |> fun b => (b.extract 0 32 ++ leBytes (-1) 4 ++ b.extract 36 b.size) else if i32 b 32 > 1 then b.extract 0 32 ++ leBytes 1 4 ++ b.extract 36 b.size else b
      let run (p : List Char) : M String := do
        let w := p.foldl (fun b ch => b ++ leBytes ch.toNat 4) .empty ++ leBytes 0 4
        let mut n := 1024
        repeat
          let r ← room (4 * n)
          let k ← c "wcsftime" #[.b r, .i n, .b w, .b b]
          if k > 0 || n > 256 * p.length + 4096 then return String.ofList ((List.range k.toNat).map fun i => chrN (u32 r (4 * i)))
          n := n * 4
        return ""
      -- only ASCII text goes through the C function; the rest is copied up to the next directive
      let mut out := ""
      let mut cs := fmt.toList
      while !cs.isEmpty do
        let (asc, rest) := cs.span fun ch => ch.toNat != 0 && ch.toNat < 128
        if !asc.isEmpty then out := out ++ (← run asc)
        let (raw, rest) := rest.span (· != '%')
        out := out ++ String.ofList raw
        cs := rest
      return .str out
    return without "pthread_getcpuclockid" <| zs ++ (if isMac then (Consts.parse "time").filterMap fun (k, n) => if k.startsWith "CLOCK_" then some (k, Value.int n) else none else [("CLOCK_REALTIME", .int 0), ("CLOCK_MONOTONIC", .int 1), ("CLOCK_PROCESS_CPUTIME_ID", .int 2), ("CLOCK_THREAD_CPUTIME_ID", .int 3), ("CLOCK_MONOTONIC_RAW", .int 4),
      ("CLOCK_BOOTTIME", .int 7), ("CLOCK_TAI", .int 11)]) ++ [
      ("struct_time", structTimeT), ("_STRUCT_TM_ITEMS", .int 11)] ++
      (← clk "time" 0) ++ (← clk "monotonic" monoClock) ++ (← clk "perf_counter" monoClock) ++ (← clk "process_time" procClock) ++ (← clk "thread_time" threadClock) ++ [
      ← f "sleep" "seconds, /" fun a => do
        let n ← nsOf a[0]! true
        if n < 0 then valueError "sleep length must be non-negative"
        let stop := (← monoNs) + n
        repeat
          let r : Int ← if isMac then do
              let left := stop - (← monoNs)
              if left ≤ 0 then pure 0 else
                let r ← blockingInt "nanosleep" #[.b (timespecOf left), .null]
                if r == 0 then pure (0 : Int) else errno
            else blockingInt "clock_nanosleep" #[.i 1, .i 1, .b (timespecOf stop), .null]
          if r == 0 then break
          if r != 4 then osErrN r
          (← signalHook.get)
        return .none,
      ← f "clock_gettime" "clk_id, /" fun a => return .float (nsFloat (← clockNs (← cInt a[0]!))),
      ← f "clock_gettime_ns" "clk_id, /" fun a => return .int (← clockNs (← cInt a[0]!)),
      ← f "clock_settime" "clk_id, time, /" fun a => do sys0 "clock_settime" #[.i (← cInt a[0]!), .b (timespecOf (← nsOf a[1]!))],
      ← f "clock_settime_ns" "clk_id, time, /" fun a => do sys0 "clock_settime" #[.i (← cInt a[0]!), .b (timespecOf (← index a[1]!))],
      ← f "clock_getres" "clk_id, /" fun a => do
        let b ← room 16
        discard <| sys "clock_getres" #[.i (← cInt a[0]!), .b b]
        return .float (secs (i64 b 0) (u64 b 8)),
      ← f "pthread_getcpuclockid" "thread_id, /" fun a => do
        let b ← room 8
        let r ← ci "pthread_getcpuclockid" #[.i (← index a[0]!), .b b]
        if r != 0 then osErrN r
        return .int (i32 b 0),
      ← f "gmtime" "seconds=, /" fun a => do
        let b ← brokenDown "gmtime_r" (← timeArg a[0]!)
        tmRes b,
      ← f "localtime" "seconds=, /" fun a => do tmRes (← brokenDown "localtime_r" (← timeArg a[0]!)),
      ← f "mktime" "tuple, /" fun a => do
        let (b, _) ← tmOf a[0]! "mktime"
        -- a week day out of reach tells errors from the result -1
        let b := b.extract 0 24 ++ leBytes (-1) 4 ++ b.extract 28 b.size ++ .empty
        discard <| c "tzset"
        let r ← c "mktime" #[.b b]
        if r == -1 && i32 b 24 == -1 then raise "OverflowError" "mktime argument out of range"
        return .float (Float.ofInt r),
      ← f "asctime" "tuple=, /" fun a => do
        let fs ← match a[0]! with
          | .unbound => do pure (tmFields (← brokenDown "localtime_r" (← timeArg .none)))
          | v => do let (b, fs) ← tmOf v "asctime"; pure (tmFields (← checkTm b fs))
        return .str (asctime fs),
      ← f "ctime" "seconds=, /" fun a => do return .str (asctime (tmFields (← brokenDown "localtime_r" (← timeArg a[0]!)))),
      ← f "strftime" "format, tuple=, /" strftime,
      ← f "strptime" "string, format=, /" fun a => do
        callMeth (← importModule "_strptime") "_strptime_time" (if a[1]! matches .unbound then #[a[0]!] else a),
      ← f "tzset" "" fun _ => do
        discard <| c "tzset"
        if let some (.module m) := (← rdDict sysModules).getStr? "time" then for (k, v) in ← zones do dictSetR m (.str k) v
        return .none,
      ← f "get_clock_info" "name, /" fun a => do
        let n ← strArg a[0]! "name"
        let (impl, mono, adj, id) ← match n with
          | "time" => pure ("clock_gettime(CLOCK_REALTIME)", false, true, 0)
          | "monotonic" | "perf_counter" => pure (plat "clock_gettime(CLOCK_MONOTONIC)" "mach_absolute_time()", true, false, monoClock)
          | "process_time" => pure ("clock_gettime(CLOCK_PROCESS_CPUTIME_ID)", true, false, procClock)
          | "thread_time" => pure ("clock_gettime(CLOCK_THREAD_CPUTIME_ID)", true, false, threadClock)
          | _ => valueError "unknown clock"
        let b ← room 16
        discard <| sys "clock_getres" #[.i id, .b b]
        callKw (typeOf (← rdNs)) #[] #[("implementation", .str impl), ("monotonic", .bool mono), ("adjustable", .bool adj), ("resolution", .float (secs (i64 b 0) (u64 b 8)))]]
where
  rdNs : M Value := do call (← getattr (← importModule "types") "SimpleNamespace") #[]
  encodeSurr (s : String) : M ByteArray := fsEncode s

-- ============================================================
-- Signals
-- ============================================================

/-- The last signal. -/
def maxSig : Int := plat 64 31
/-- Python handlers by signal number; `none` for signals whose handler is not known. -/
initialize sigHandlers : Cell (Array Value) ← mkCell (Array.replicate 65 .none)
initialize siginfoT : Value ← mkStructSeq "signal" "struct_siginfo" ["si_signo", "si_code", "si_errno", "si_pid", "si_uid", "si_status", "si_band"] 7
initialize itimerErrorT : Cell Value ← mkCell .none

/-- Kernel-independent `sigaction`: handler address and flags. -/
def sigInstall (n : Int) (h : USize) (restart : Bool := false) : M Unit := do
  let act := sigactionOf (leBytes (toI h) 8) (if restart then 0x10000000 else 0)
  discard <| sys "sigaction" #[.i n, .b act, .null]
def sigCurrent (n : Int) : M USize := do
  let b ← room 152
  if (← ci "sigaction" #[.i n, .null, .b b]) == -1 then return 0
  return (u64 b 0).toUSize

/-- `warn_on_full_buffer` of `set_wakeup_fd`. -/
initialize wakeWarn : Cell Bool ← mkCell true

/-- Signals `faulthandler` reports; the result tells whether their Python handler is called too. -/
initialize sigWatch : Cell (Std.HashMap Nat (M Bool)) ← mkCell {}

def runSignals : M Unit := do
  if !(← mayHandle) then return
  if (← sigState 10 0) == 0 then return
  let bad := (← sigState 8 0).toNat
  -- taken now: showing the error runs Python code, which would answer them
  let mut todo := []
  for i in [1:65] do if (← sigState 3 i.toUSize) != 0 then todo := i :: todo
  todo := todo.reverse
  if bad != 0 && (bad != plat 11 35 || (← wakeWarn.get)) then
    let e ← mkExc (excT "OSError") #[.int bad, .str (← strerror bad)]
    (← unraisableHook.get) e "Exception ignored when trying to write to the signal wakeup fd" .none
  repeat
    let i :: rest := todo | break
    todo := rest
    if let some act := (← sigWatch.get)[i]? then if !(← act) then continue
    let h := (← sigHandlers.get)[i]!
    if ← isCallable h then
      let fr ← match ← curFrame.get with | some f => frameObj f | none => pure .none
      -- the recursion limit is about Python frames: a native handler runs whatever the depth
      let d ← depth.get
      if h matches .bi .. then depth.set 0
      try
        try discard <| call h #[.int i, fr] finally depth.set d
      catch e =>
        for j in rest do discard <| sigState 4 j.toUSize
        throw e
    else
      -- the handler went away since the signal came
      (← unraisableHook.get) (← mkExc (excT "OSError") #[.str s!"Signal {i} ignored due to race condition"]) "Exception ignored in: " .none

def signum (v : Value) : M Int := do
  let n ← cInt v
  if n < 1 || n > maxSig then valueError "signal number out of range"
  return n
def sigsetOf (v : Value) : M ByteArray := do
  let mut m := 0
  for s in ← toArr v do
    let n ← index s
    if n < 1 || n > maxSig then valueError s!"signal number {n} out of range [1; {maxSig}]"
    m := m ||| (1 <<< (n.toNat - 1))
  return leBytes m 128
def sigsetRes (b : ByteArray) : M Value := do
  let m := if isMac then u32 b 0 else u64 b 0
  let mut s := PSet.empty
  for i in [1:maxSig.toNat + 1] do if (m >>> (i - 1)) &&& 1 == 1 && i != 32 && i != 33 then s ← setAdd s (.int i)
  return .set (← mkU s)

initialize sigReady : Cell Bool ← mkCell false
initialize defaultInt : Cell Value ← mkCell .none
/-- macOS: send this signal to all threads but the calling one; how many got it. -/
@[extern c inline "({ size_t r_ = 0;\n%:ifdef __APPLE__\nextern unsigned mach_task_self_; extern int task_threads(unsigned, unsigned**, unsigned*); extern int mach_port_deallocate(unsigned, unsigned); extern int vm_deallocate(unsigned, size_t, size_t); \
  extern unsigned long pthread_from_mach_thread_np(unsigned); extern unsigned long pthread_self(void); extern int pthread_kill(unsigned long, int); \
  unsigned* l_; unsigned n_ = 0; if (task_threads(mach_task_self_, &l_, &n_) == 0) { \
    for (unsigned i_ = 0; i_ < n_; i_++) { unsigned long t_ = pthread_from_mach_thread_np(l_[i_]); if (t_ && t_ != pthread_self() && pthread_kill(t_, (int)#1) == 0) r_++; mach_port_deallocate(mach_task_self_, l_[i_]); } \
    vm_deallocate(mach_task_self_, (size_t)l_, n_ * 4); }\n%:endif\n(void)#1; r_; })"]
private opaque killOthersPrim (sig : USize) : BaseIO USize

/-- Make the threads of the runtime block all signals: those sent to the process are for Python code, which may wait for them. -/
def quietRuntime : M Unit := do
  if isMac then
    -- SIGINFO, which does nothing by default
    let old ← room 16
    if (← ci "sigaction" #[.i 29, .b (sigactionOf (leBytes (toI (← onMaskAddr ())) 8) 0x10000004), .b old]) != 0 then return
    let n := (← killOthersPrim 29).toNat
    for _ in [0:2000] do
      if (← sigState 6 0).toNat ≥ n then break
      discard <| ci "usleep" #[.i 20]
    if (← sigState 6 0).toNat ≥ n then discard <| ci "sigaction" #[.i 29, .b old, .null]
    return
  let me ← gettid
  let pid ← ci "getpid" #[]
  let ts ← match ← (System.FilePath.readDir "/proc/self/task").toBaseIO with
    | .ok ds => pure (ds.filterMap fun d => d.fileName.toInt?)
    | .error _ => return
  let act := leBytes (toI (← onMaskAddr ())) 8 ++ leBytes 0 128 ++ leBytes 0x10000004 8 ++ leBytes 0 8
  if (← ci "sigaction" #[.i 64, .b act, .null]) != 0 then return
  let mut n := 0
  for t in ts do
    if t != me then if (← ci "tgkill" #[.i pid, .i t, .i 64]) == 0 then n := n + 1
  for _ in [0:2000] do
    if (← sigState 6 0).toNat ≥ n then break
    discard <| ci "usleep" #[.i 20]
  if (← sigState 6 0).toNat ≥ n then sigInstall 64 0
  -- those signals were not for Python
  discard <| sigState 3 64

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

/-- The handler of SIGSEGV and SIGBUS that is ours and Lean's (`segvPrim`): the default action, for a program. -/
@[extern c inline "({ extern uint32_t lp_segv_signal(uint32_t, size_t, size_t); (size_t)lp_segv_signal; })"] private opaque onSegvAddrPrim (u : Unit) : BaseIO USize
@[noinline] def onSegvAddr (u : Unit) : BaseIO USize := onSegvAddrPrim u

/-- Take note of the handlers in place, and make SIGINT raise KeyboardInterrupt. -/
def sigSetup : BaseIO Unit := do
  if ← sigReady.get then return
  sigReady.set true
  match ← quietRuntime.toBaseIO with | _ => pure ()
  let dflt ← defaultInt.get
  -- a closed pipe or a file size limit is reported by the system call
  for n in [13, 25] do match ← (sigInstall n 1).toBaseIO with | _ => pure ()
  for i in [1:65] do
    let h ← match ← (sigCurrent i).toBaseIO with | .ok h => pure h | .error _ => pure 0
    let h := if h == (← onSegvAddr ()) then 0 else h
    sigHandlers.modify fun a => a.set! i (if h == 0 then .int 0 else if h == 1 then .int 1 else .none)
  if (← sigHandlers.get)[2]! matches .int 0 then
    sigHandlers.modify (·.set! 2 dflt)
    let act : M Unit := do sigInstall 2 (← onSignalAddr ())
    match ← act.toBaseIO with | _ => pure ()

def initSignals : BaseIO Unit := do
  signalHook.set runSignals
  attendHook.modify fun old => do old; runSignals
  discard <| (sigState 2 (← refValueAddr attention.ref))
  let ie ← mkExcClass "itimer_error" "signal" (excT "OSError")
  itimerErrorT.set ie
  let dflt ← fnS "_signal" "default_int_handler" "signalnum, frame, /" fun _ => do throw (← mkExc (excT "KeyboardInterrupt") #[])
  defaultInt.set dflt.2
  defMod "_signal" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_signal" n sig g
    sigSetup
    let info (b : ByteArray) : M Value :=
      structSeq siginfoT 7 #[.int (i32 b 0), .int (i32 b 8), .int (i32 b 4), .int (i32 b 16), .int (u32 b 20), .int (i32 b 24), .int (i64 b 16)]
    let tv (v : Value) : M ByteArray := do
      match v with
      | .unbound => return leBytes 0 16
      | v => let n ← nsOf v true; return leBytes (n.fdiv 1000000000) 8 ++ leBytes (n.fmod 1000000000 / 1000) 8
    let tvF (b : ByteArray) (o : Nat) : Value := .float (Float.ofInt (i64 b o) + Float.ofInt (i32 b (o + 8)) / 1e6)
    return without "pidfd_send_signal sigwaitinfo sigtimedwait struct_siginfo" <| (Consts.parse "_signal").map (fun (k, n) => (k, Value.int n)) ++ [dflt, ("ItimerError", ie), ("struct_siginfo", siginfoT),
      ← f "signal" "signalnum, handler, /" fun a => do
        let n ← cInt a[0]!
        let h := a[1]!
        if !(← mayHandle) then valueError "signal only works in main thread of the main interpreter"
        if n < 1 || n > maxSig then valueError "signal number out of range"
        let addr ← match h.prim with
          | .int 0 => pure (0 : USize)
          | .int 1 => pure 1
          | _ => if ← isCallable h then onSignalAddr () else typeError "signal handler must be signal.SIG_IGN, signal.SIG_DFL, or a callable object"
        (← signalHook.get)
        let old := (← sigHandlers.get)[n.toNat]!
        sigInstall n addr
        sigWatch.modify (·.erase n.toNat)
        sigHandlers.modify (·.set! n.toNat (if addr ≤ 1 then .int addr.toNat else h))
        return old,
      ← f "getsignal" "signalnum, /" fun a => do let n ← signum a[0]!; return (← sigHandlers.get)[n.toNat]!,
      ← f "raise_signal" "signalnum, /" fun a => do
        let r ← ci "raise" #[.i (← cInt a[0]!)]
        if r != 0 then osErr
        (← signalHook.get)
        return .none,
      ← f "strsignal" "signalnum, /" fun a => do
        let n ← signum a[0]!
        let s := fsDecode (← cstrAt (usz (← c "strsignal" #[.i n])))
        return if s.startsWith "Unknown signal" then .none else .str s,
      ← f "siginterrupt" "signalnum, flag, /" fun a => do sys0 "siginterrupt" #[.i (← signum a[0]!), .i (if ← truthy a[1]! then 1 else 0)],
      ← f "set_wakeup_fd" "fd, /, *, warn_on_full_buffer=" fun a => do
        let fd ← cInt a[0]!
        if !(← mayHandle) then valueError "set_wakeup_fd only works in main thread of the main interpreter"
        if fd != -1 then
          let fl ← ci "fcntl" #[.i fd, .i 3]
          if fl == -1 then osErr
          if fl.toNat &&& plat 0x800 4 == 0 then valueError s!"the fd {fd} must be in non-blocking mode"
        wakeWarn.set (← optBool a[1]! true)
        return .int (← sigState 1 (usz fd)).toInt32.toInt,
      ← f "alarm" "seconds, /" fun a => return .int (← ci "alarm" #[.i (← cInt a[0]!)]),
      ← f "setitimer" "which, seconds, interval=, /" fun a => do
        let new := (← tv a[2]!) ++ (← tv a[1]!)
        let old ← room 32
        if (← ci "setitimer" #[.i (← cInt a[0]!), .b new, .b old]) == -1 then itErr
        return .tuple #[tvF old 16, tvF old 0],
      ← f "getitimer" "which, /" fun a => do
        let old ← room 32
        if (← ci "getitimer" #[.i (← cInt a[0]!), .b old]) == -1 then itErr
        return .tuple #[tvF old 16, tvF old 0],
      ← f "pause" "" fun _ => do discard <| blocking "pause"; (← signalHook.get); return .none,
      ← f "pthread_kill" "thread_id, signalnum, /" fun a => do
        audit "signal.pthread_kill" #[a[0]!, a[1]!]
        let r ← ci "pthread_kill" #[.i (← index a[0]!), .i (← cInt a[1]!)]
        if r != 0 then osErrN r
        (← signalHook.get)
        return .none,
      ← f "pidfd_send_signal" "pidfd, signalnum, siginfo=, flags=, /" fun a => do
        if !(a[2]! matches .none | .unbound) then typeError "siginfo must be None"
        discard <| sys "syscall" #[.i 424, .i (← cInt a[0]!), .i (← cInt a[1]!), .null, .i (← optInt a[3]! 0)]
        -- a signal to this process may reach another of its threads first
        for _ in [0:20] do
          if (← sigState 10 0) != 0 then break
          discard <| ci "usleep" #[.i 100]
        return .none,
      ← f "pthread_sigmask" "how, mask, /" fun a => do
        let old ← room 128
        let r ← ci "pthread_sigmask" #[.i (← cInt a[0]!), .b (← sigsetOf a[1]!), .b old]
        if r != 0 then osErrN r
        (← signalHook.get)
        sigsetRes old,
      ← f "sigpending" "" fun _ => do let b ← room 128; discard <| sys "sigpending" #[.b b]; sigsetRes b,
      ← f "valid_signals" "" fun _ => do let b ← room 128; discard <| c "sigfillset" #[.b b]; sigsetRes b,
      ← f "sigwait" "sigset, /" fun a => do
        let b ← room 8
        let s ← sigsetOf a[0]!
        let r ← blockingInt "sigwait" #[.b s, .b b]
        if r != 0 then osErrN r
        return .int (i32 b 0),
      ← f "sigwaitinfo" "sigset, /" fun a => do let b ← room 128; discard <| sys "sigwaitinfo" #[.b (← sigsetOf a[0]!), .b b]; info b,
      ← f "sigtimedwait" "sigset, timeout, /" fun a => do
        let n ← nsOf a[1]! true
        if n < 0 then valueError "timeout must be non-negative"
        let b ← room 128
        let s ← sigsetOf a[0]!
        let stop := (← monoNs) + n
        repeat
          let r ← blockingInt "sigtimedwait" #[.b s, .b b, .b (timespecOf (max 0 (stop - (← monoNs))))]
          if r != -1 then return ← info b
          match ← errno with
          | 11 => return .none
          | 4 => (← signalHook.get)
          | _ => osErr
        return .none]
where
  itErr {α : Type} : M α := do throw (← call (← itimerErrorT.get) #[.int (← errno), .str (← Ffi.strerror (← errno))])

-- ============================================================
-- select
-- ============================================================

/-- An event of `kqueue`, as in `struct kevent`: ident, filter, flags, fflags, data, udata. -/
structure KEvent where
  f : Array Int := #[0, -1, 1, 0, 0, 0]
  deriving Inhabited
initialize keventT : Value ← mkCls "select" "kevent"
initialize kqueueT : Value ← mkCls "select" "kqueue"
/-- The queues that are open: the child of a fork does not have them. -/
initialize kqueues : Cell (Array (Cell Int)) ← mkCell #[]
initialize pollT : Value ← mkCls "select" "poll"
initialize epollT : Value ← mkCls "select" "epoll"

/-- Calls `f` with the remaining time in nanoseconds (`none`: no limit), again after each signal. -/
def waitLoop {α : Type} (timeout : Option Int) (f : Option Int → M (Option α)) : M α := do
  let stop ← timeout.mapM fun n => return (← monoNs) + n
  let mut left := timeout
  repeat
    if let some r ← f left then return r
    (← signalHook.get)
    left ← stop.mapM fun s => return max 0 (s - (← monoNs))
  valueError "unreachable"

def timeoutArg (v : Value) (msg : String := "timeout must be a real number or None") : M (Option Int) := do
  match v.prim with
  | .none | .unbound => return none
  | .float _ | .int _ | .bool _ => return some (← nsOf v true)
  | _ => match ← index? v with
    | some n => return some (← nsOf (.int n) true)
    | none => match ← special v "__float__" with
      | some f => return some (← nsOf (← call f #[v]) true)
      | none => typeError msg

/-- `poll(2)` on (descriptor, events) pairs: the results, in the same order. `none` when interrupted. -/
def pollRaw (fds : Array (Int × Nat)) (left : Option Int) : M (Option (Array Nat)) := do
  let b := fds.foldl (fun b (fd, ev) => b ++ leBytes fd 4 ++ leBytes ev 2 ++ leBytes 0 2) .empty
  let b := b.push 0
  let ts := match left with | some n => Arg.b (timespecOf n) | none => .null
  let r ← if isMac then blockingInt "poll" #[.b b, .i fds.size, .i (match left with | some n => min ((n + 999999).fdiv 1000000) 0x7FFFFFFF | none => -1)]
    else blockingInt "ppoll" #[.b b, .i fds.size, ts, .null]
  if r == -1 then if (← errno) == 4 then return none else osErr
  return some ((Array.range fds.size).map fun i => getN b (8 * i + 6) 2)

/-- `select(2)` on (descriptor, events) pairs, with the results of `pollRaw`: the `poll` of macOS does not know terminals and other devices. -/
def selectRaw (fds : Array (Int × Nat)) (left : Option Int) : M (Option (Array Nat)) := do
  let set (ev : Nat) : M ByteArray := do fresh (leBytes (fds.foldl (fun (m : Nat) (fd, e) => if e == ev then m ||| (1 <<< fd.toNat) else m) 0 : Nat) 128)
  let (x, y, w) := (← set 1, ← set 4, ← set 2)
  let tv := match left with | some n => let us := (n + 999).fdiv 1000; Arg.b (struct [(us / 1000000, 8), (us % 1000000, 8)]) | none => .null
  let r ← blockingInt "select" #[.i (fds.foldl (fun m (fd, _) => max m (fd + 1)) 0), .b x, .b y, .b w, tv]
  if r == -1 then if (← errno) == 4 then return none else osErr
  return some (fds.map fun (fd, e) => let b := if e == 1 then x else if e == 4 then y else w; if (b[fd.toNat / 8]!.toNat >>> (fd.toNat % 8)) &&& 1 == 1 then e else 0)

def initKqueue : BaseIO Unit := do
  let ev (v : Value) : M (Cell KEvent) := payload KEvent v
  let range (i : Nat) (n : Int) : M Int := do
    let (lo, hi, what) : Int × Int × String := match i with
      | 0 | 5 => (0, 2 ^ 64, "C unsigned long") | 1 => (-2 ^ 15, 2 ^ 15, "C short") | 2 => (0, 2 ^ 16, "C unsigned short") | 3 => (0, 2 ^ 32, "C unsigned int")
      | _ => (-2 ^ 63, 2 ^ 63, "C long long")
    if n < 0 && lo == 0 then raise "OverflowError" "can't convert negative int to unsigned"
    if n < lo || n ≥ hi then raise "OverflowError" s!"Python int too large to convert to {what}"
    return n
  regNew keventT "ident, filter=, flags=, fflags=, data=, udata=" fun c a => do
    let mut f : Array Int := #[← fdPos a[0]!]
    for (i, d) in ([(1, -1), (2, 1), (3, 0), (4, 0), (5, 0)] : List (Nat × Int)) do f := f.push (← range i (← optInt a[i]! d))
    mkInst c ({ f } : KEvent)
  for (n, i) in ["ident", "filter", "flags", "fflags", "data", "udata"].zipIdx do
    regGet keventT n (fun v => return .int (← (← ev v).get).f[i]!) (some fun v x => do
      let n ← range i (← index x)
      (← ev v).modify fun e => { e with f := e.f.set! i n }) true
  regS keventT "__repr__" "" fun v _ => do
    let f := (← (← ev v).get).f
    let hex (n : Int) : String := String.ofList (Nat.toDigits 16 (n % 2 ^ 64).toNat)
    return .str s!"<select.kevent ident={f[0]!} filter={f[1]!} flags=0x{hex f[2]!} fflags=0x{hex f[3]!} data=0x{hex f[4]!} udata=0x{hex f[5]!}>"
  let ops : List (String × (Ordering → Bool)) := [("__eq__", (· == .eq)), ("__ne__", (· != .eq)), ("__lt__", (· == .lt)), ("__le__", (· != .gt)), ("__gt__", (· == .gt)), ("__ge__", (· != .lt))]
  for (n, ok) in ops do
    regS keventT n "other, /" fun v a => do
      if !isCls (typeOf a[0]!) keventT then return .notImpl
      let (x, y) := ((← (← ev v).get).f, (← (← ev a[0]!).get).f)
      return .bool (ok ((x.zip y).foldl (fun o (p, q) => o.then (compare p q)) .eq))
  regV keventT "__hash__" .none
  -- queues: the descriptor, -1 when closed
  let kq (v : Value) : M (Cell Int) := payload Int v
  let kfd (v : Value) : M Int := do
    let n ← (← kq v).get
    if n < 0 then valueError "I/O operation on closed kqueue object"
    return n
  let close (v : Value) : M Unit := do
    let c ← kq v
    let n ← c.get
    if n ≥ 0 then
      c.set (-1)
      kqueues.set (← (← kqueues.get).filterM fun q => return (← q.get) ≥ 0)
      discard <| Ffi.c "close" #[.i n]
  let queue (c : Value) (fd : Int) : M Value := do
    let v ← mkInst c fd
    let q ← kq v
    kqueues.modify (·.push q)
    return v
  afterForkChild.modify fun old => do
    old
    for q in ← kqueues.get do q.set (-1)
    kqueues.set #[]
  regNew kqueueT "" fun c _ => do
    let fd ← sys "kqueue" #[]
    discard <| ci "fcntl" #[.i (int32 fd), .i 2, .i 1]
    queue c (int32 fd)
  regSClass kqueueT "fromfd" "fd, /" fun c a => do queue c (← cInt a[0]!)
  regS kqueueT "close" "" fun v _ => do close v; return .none
  regS kqueueT "__del__" "" fun v _ => do close v; return .none
  regS kqueueT "fileno" "" fun v _ => return .int (← kfd v)
  regGet kqueueT "closed" fun v => return .bool ((← (← kq v).get) < 0)
  regS kqueueT "control" "changelist, maxevents, timeout=, /" fun v a => do
    let fd ← kfd v
    let m ← cInt a[1]!
    if m < 0 then valueError s!"Length of eventlist must be 0 or positive, got {m}"
    let t ← timeoutArg a[2]! s!"timeout argument must be a number or None, got {← typeName a[2]!}"
    if t.any (· < 0) then valueError "timeout must be positive or None"
    let mut ch := ByteArray.empty
    if !(a[0]! matches .none) then
      for x in ← toArr a[0]! do
        if !isCls (typeOf x) keventT then typeError "changelist must be an iterable of select.kevent objects"
        let f := (← (← ev x).get).f
        ch := ch ++ struct [(f[0]!, 8), (f[1]!, 2), (f[2]!, 2), (f[3]!, 4), (f[4]!, 8), (f[5]!, 8)]
    let n := ch.size / 32
    let changes := ch
    let out ← roomM (32 * m.toNat)
    -- the changes are made once, even when a signal interrupts the wait
    let first ← mkCell true
    let k ← waitLoop t fun left => do
      let ts := match left with | some n => Arg.b (timespecOf n) | none => .null
      let n := if ← first.get then n else 0
      first.set false
      let r ← blockingInt "kevent" #[.i fd, .b changes, .i n, .b out, .i m, ts]
      if r == -1 then if (← errno) == 4 then return none else osErr
      return some r.toNat
    mkList (← (Array.range k).mapM fun i => do
      let o := 32 * i
      let filter : Int := let n := getN out (o + 8) 2; if n ≥ 0x8000 then (n : Int) - 0x10000 else n
      mkInst keventT ({ f := #[u64 out o, filter, getN out (o + 10) 2, u32 out (o + 12), i64 out (o + 16), u64 out (o + 24)] } : KEvent))

def initSelect : BaseIO Unit := do
  if isMac then initKqueue
  let reg_ (v : Value) : M (Cell (Array (Int × Nat))) := payload (Array (Int × Nat)) v
  let evs (v : Value) (d : Nat) : M Nat := do
    match v with
    | .unbound => return d
    | v =>
      let n ← index v
      if n < 0 then valueError "value must be positive"
      if n > 65535 then raise "OverflowError" "Python int too large for C unsigned short"
      return n.toNat
  regStatic pollT "__new__" fun _ _ => typeError "cannot create 'select.poll' instances"
  regS pollT "register" "fd, eventmask=, /" fun v a => do
    let fd ← fdPos a[0]!
    let e ← evs a[1]! 7
    (← reg_ v).modify fun l => if l.any (·.1 == fd) then l.map fun (x, y) => if x == fd then (x, e) else (x, y) else l.push (fd, e)
    return .none
  regS pollT "modify" "fd, eventmask, /" fun v a => do
    let fd ← fdPos a[0]!
    let e ← evs a[1]! 7
    if !((← (← reg_ v).get).any (·.1 == fd)) then osErrN 2
    (← reg_ v).modify (·.map fun (x, y) => if x == fd then (x, e) else (x, y))
    return .none
  regS pollT "unregister" "fd, /" fun v a => do
    let fd ← fdPos a[0]!
    if !((← (← reg_ v).get).any (·.1 == fd)) then keyError (.int fd)
    (← reg_ v).modify (·.filter (·.1 != fd))
    return .none
  let running ← mkCell (#[] : Array Nat)
  regS pollT "poll" "timeout=, /" fun v a => do
    let t ← match a[0]!.prim with
      | .none | .unbound => pure none
      | .float x => do
        -- away from zero: a tiny negative time still means for ever
        let n := if x < 0 then (x * 1e6).floor else (x * 1e6).ceil
        if n.abs > 9.2e18 then raise "OverflowError" "timeout is too large"
        pure (some n.toInt64.toInt)
      | _ => do
        let n ← match ← index? a[0]! with | some n => pure n | none => typeError "timeout must be an integer or None"
        if n > 0x7FFFFFFF then raise "OverflowError" "timeout is too large"
        pure (some (n * 1000000))
    let t := if t.any (· < 0) then none else t
    let c ← reg_ v
    let id := c.ref.addr.toNat
    if (← running.get).contains id then raise "RuntimeError" "concurrent poll() invocation"
    running.modify (·.push id)
    let l ← c.get
    let r ← try waitLoop t (pollRaw l) catch e => running.modify (·.erase id); throw e
    running.modify (·.erase id)
    let mut out := #[]
    for (fd, _) in l, e in r do if e != 0 then out := out.push (.tuple #[.int fd, .int e])
    mkList out
  -- epoll objects: descriptor, -1 when closed
  let ep (v : Value) : M (Cell Int) := payload Int v
  let efd (v : Value) : M Int := do
    let n ← (← ep v).get
    if n < 0 then valueError "I/O operation on closed epoll object"
    return n
  regNew epollT "sizehint=, flags=" fun c a => do
    let s ← if a[0]! matches .unbound then pure (-1) else cInt a[0]!
    if s < -1 || s == 0 then valueError "negative sizehint"
    let fl ← optInt a[1]! 0
    if fl != 0 && fl != 0x80000 then osErrN 22
    mkInst c (int32 (← sys "epoll_create1" #[.i 0x80000]) : Int)
  regSClass epollT "fromfd" "fd, /" fun c a => do mkInst c (← cInt a[0]!)
  let close (v : Value) : M Unit := do
    let c ← ep v
    let n ← c.get
    if n ≥ 0 then c.set (-1); discard <| Ffi.c "close" #[.i n]
  regS epollT "close" "" fun v _ => do close v; return .none
  regS epollT "fileno" "" fun v _ => return .int (← efd v)
  regGet epollT "closed" fun v => return .bool ((← (← ep v).get) < 0)
  regS epollT "__enter__" "" fun v _ => do discard <| efd v; return v
  regS epollT "__exit__" "a=, b=, c=, /" fun v _ => do close v; return .none
  regS epollT "__del__" "" fun v _ => do close v; return .none
  let ctl (op : Int) (v fd : Value) (e : Nat) : M Value := do
    let n ← efd v
    let fd ← fdPos fd
    sys0 "epoll_ctl" #[.i n, .i op, .i fd, .b (leBytes e 4 ++ leBytes fd 8)]
  regS epollT "register" "fd, eventmask=" fun v a => do ctl 1 v a[0]! (← optInt a[1]! 7).toNat
  regS epollT "modify" "fd, eventmask" fun v a => do ctl 3 v a[0]! (← index a[1]!).toNat
  regS epollT "unregister" "fd" fun v a => ctl 2 v a[0]! 0
  regS epollT "poll" "timeout=, maxevents=" fun v a => do
    let n ← efd v
    let t ← timeoutArg a[0]! "timeout must be an integer or None"
    let t := if t.any (· < 0) then none else t
    let m ← optInt a[1]! (-1)
    if m == 0 || m < -1 then valueError s!"maxevents must be greater than 0, got {m}"
    let m := if m == -1 then 1023 else m.toNat
    let b ← room (12 * m)
    let k ← waitLoop t fun left => do
      let ms : Int := match left with | none => -1 | some n => min 0x7FFFFFFF ((n + 999999) / 1000000)
      let r ← blockingInt "epoll_wait" #[.i n, .b b, .i m, .i ms]
      if r == -1 then if (← errno) == 4 then return none else osErr
      return some r.toNat
    mkList ((Array.range k).map fun i => .tuple #[.int (i32 b (12 * i + 4)), .int (u32 b (12 * i))])
  defMod "select" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "select" n sig g
    return (Consts.parse "select").map (fun (k, n) => (k, Value.int n)) ++ [("error", excT "OSError")] ++ (if isMac then [("kevent", keventT), ("kqueue", kqueueT)] else [("epoll", epollT)]) ++ [
      ← f "poll" "" fun _ => mkInst pollT (#[] : Array (Int × Nat)),
      ← f "select" "rlist, wlist, xlist, timeout=, /" fun a => do
        let t ← timeoutArg a[3]! "timeout must be a float or None"
        if t.any (· < 0) then valueError "timeout must be non-negative"
        let mut fds : Array (Int × Nat) := #[]
        let mut objs : Array (Value × Nat) := #[]
        for (l, ev, k) in [(a[0]!, 1, 0), (a[1]!, 4, 1), (a[2]!, 2, 2)] do
          let l ← match l with
            | .list _ => pure l
            | _ => match ← (try iterOpt l catch e => if ← isExc e "TypeError" then pure none else throw e) with
              | some it => mkList (← toArr it)
              | none => typeError s!"arguments 1-3 must be sequences"
          let .list xs := l | continue
          -- `fileno()` may shorten the list
          let mut i := 0
          while i < (← rdList xs).size do
            let x := (← rdList xs)[i]!
            i := i + 1
            let fd ← fdPos x
            if fd ≥ 1024 then valueError "filedescriptor out of range in select()"
            fds := fds.push (fd, ev)
            objs := objs.push (x, k)
        let r ← waitLoop t (if isMac then selectRaw fds else pollRaw fds)
        let mut out := #[#[], #[], #[]]
        for (x, k) in objs, e in r do
          if e &&& 0x20 != 0 then osErrN 9
          if e &&& (if k == 0 then 0x19 else if k == 1 then 0xC else 2) != 0 then out := out.modify k (·.push x)
        return .tuple (← out.mapM fun l => mkList l)]

-- ============================================================
-- fcntl, resource, users, processes, terminals
-- ============================================================

initialize passwdT : Value ← mkStructSeq "pwd" "struct_passwd" ["pw_name", "pw_passwd", "pw_uid", "pw_gid", "pw_gecos", "pw_dir", "pw_shell"] 7
initialize groupT : Value ← mkStructSeq "grp" "struct_group" ["gr_name", "gr_passwd", "gr_gid", "gr_mem"] 4

def pwAt (p : Int) : M Value := do
  -- on macOS two more fields come before the last three
  let o := plat 24 40
  let b ← memAt (usz p) (o + 24)
  structSeq passwdT 7 #[← passwdStr b 0, ← passwdStr b 8, .int (u32 b 16), .int (u32 b 20), ← passwdStr b o, ← passwdStr b (o + 8), ← passwdStr b (o + 16)]
def grAt (p : Int) : M Value := do
  let b ← memAt (usz p) 32
  let mut l := #[]
  let mut q := (u64 b 24).toUSize
  repeat
    let s ← peek q
    if s == 0 then break
    l := l.push (Value.str (fsDecode (← cstrAt s)))
    q := q + 8
  structSeq groupT 4 #[← passwdStr b 0, ← passwdStr b 8, .int (u32 b 16), ← mkList l]

/-- The child side of `subprocess`. Errors are sent as text through a pipe. -/
def forkExec (a : Array Value) : M Value := do
  let closeFds ← truthy a[2]!
  let .tuple pass := a[3]!.prim | typeError s!"fork_exec() argument 4 must be tuple, not {← typeName a[3]!}"
  let keep ← pass.mapM fun v => do match v.prim with | .int n => if n < 0 || n > 0x7FFFFFFF then valueError "bad value(s) in fds_to_keep" else pure n | _ => valueError "bad value(s) in fds_to_keep"
  for i in [1:keep.size] do if keep[i - 1]! ≥ keep[i]! then valueError "bad value(s) in fds_to_keep"
  -- `_PySequence_BytesToCharpArray`
  let n ← pyLen a[1]!
  if n > (2 ^ 63 - 1 - 8) / 8 then outOfMemory
  let mut execs := #[]
  for i in [0:n] do
    if (← special a[1]! "__getitem__").isNone then typeError s!"'{← typeName a[1]!}' object does not support indexing"
    execs := execs.push (← bufArg (← getitem a[1]! (.int i)))
  let args ← match a[0]!.prim with
    | .none => pure #[]
    | _ => (← toArr a[0]!).mapM fun x => return (← fsPath x).b
  let cwd ← match a[4]! with | .none => pure none | v => do pure (some (← fsPath v).b)
  let env ← match a[5]! with
    | .none => pure none
    | v => do pure (some (← (← toArr v).mapM fun x => bufArg x))
  let fd ← (a.extract 6 14).mapM cInt
  let restore ← truthy a[14]!
  let setsid ← truthy a[15]!
  let pgid ← cInt a[16]!
  let gid ← if a[17]! matches .none then pure none else some <$> idArg a[17]! "gid"
  let groups ← match a[18]! with
    | .none => pure none
    | v => do
      if !(v.prim matches .list _) then typeError "setgroups argument must be a sequence"
      let l ← toArr v
      if l.size > 65536 then valueError "too many extra_groups"
      pure (some (← l.mapM fun g => do try idArg g "gid" catch _ => valueError "invalid group id"))
  let uid ← if a[19]! matches .none then pure none else some <$> idArg a[19]! "uid"
  let umask ← cInt a[20]!
  let pre := a[21]!
  if !(pre matches .none) && (← finalizing.get) then raise "RuntimeError" "preexec_fn not supported at interpreter shutdown"
  if !(pre matches .none) && (← curInterp.get).id != 0 then raise "RuntimeError" "preexec_fn not supported within subinterpreters"
  if (args ++ env.getD #[]).any (·.data.contains 0) then valueError "embedded null byte"
  let (av, k1) ← cstrArray args
  let (ev, k2) ← cstrArray (env.getD #[])
  let xs := execs.map (·.push 0)
  let (p2r, p2w, c2r, c2w, er, ew, errR, errW) := (fd[0]!, fd[1]!, fd[2]!, fd[3]!, fd[4]!, fd[5]!, fd[6]!, fd[7]!)
  io (do (← IO.getStdout).flush)
  let hooks := !(pre matches .none)
  let pid ← if hooks then forkWith none (ci "fork") else ci "fork"
  if pid == -1 then osErr
  if pid != 0 then
    if k1.size + k2.size + xs.size == 1000000000 then return .none
    return .int pid
  -- in the child, alone: another thread may have held the lock of the turns (`forkWith` sees to it by itself)
  if !hooks then (← afterForkChild.get)
  let fail (m : String) : M Unit := do
    let b := m.toUTF8
    discard <| c "write" #[.i errW, .b b, .i b.size]
    discard <| c "_exit" #[.i 255]
  let hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
  let chk (r : Int) (what : String) : M Unit := do if r == -1 then fail s!"OSError:{(hex (← errno)).toUpper}:{what}"
  let chkE := fun r => chk r "noexec"
  let inheritable (fd : Int) : M Unit := do
    let r ← ci "fcntl" #[.i fd, .i 1]
    if r != -1 then discard <| ci "fcntl" #[.i fd, .i 2, .i (r.toNat &&& 0xFFFFFFFE : Nat)]
  try
    for k in keep do if k != errW then inheritable k
    if p2w ≥ 0 then discard <| c "close" #[.i p2w]
    if c2r ≥ 0 then discard <| c "close" #[.i c2r]
    if er ≥ 0 then discard <| c "close" #[.i er]
    discard <| c "close" #[.i errR]
    let c2w ← if c2w == 0 then ci "fcntl" #[.i 0, .i (plat 1030 67), .i 3] else pure c2w
    let ew ← if ew == 0 || ew == 1 then ci "fcntl" #[.i ew, .i (plat 1030 67), .i 3] else pure ew
    let dup (x to : Int) : M Unit := do if x == to then inheritable to else if x ≥ 0 then chkE (← ci "dup2" #[.i x, .i to])
    dup p2r 0
    dup c2w 1
    dup ew 2
    if let some d := cwd then if (← ci "chdir" #[z d]) == -1 then chk (-1) "noexec:chdir"
    if umask ≥ 0 then discard <| c "umask" #[.i umask]
    if restore then for s in [13, 25] do sigInstall s 0
    if setsid then discard <| c "setsid"
    if pgid ≥ 0 then chkE (← ci "setpgid" #[.i 0, .i pgid])
    if let some g := groups then chkE (← ci "setgroups" #[.i g.size, .b (g.foldl (fun b x => b ++ leBytes x 4) .empty)])
    if let some g := gid then chkE (← ci "setregid" #[.i g, .i g])
    if let some u := uid then chkE (← ci "setreuid" #[.i u, .i u])
    if hooks then
      try discard <| call pre #[]
      catch _ => fail "SubprocessError:0:Exception occurred in preexec_fn."
    if closeFds then
      let mut lo := 3
      for k in keep do
        if k ≥ lo then
          if k > lo then closeRange lo (k - 1)
          lo := k + 1
      closeRange lo (plat 0xFFFFFFFF 0x7FFFFFFF)
    let mut saved := 0
    discard <| stackLimit 1
    for x in xs do
      if env.isSome then discard <| c "execve" #[.b x, .b av, .b ev] else discard <| c "execv" #[.b x, .b av]
      let e ← errno
      if e != 2 && e != 20 && saved == 0 then saved := e
    if saved == 0 then saved ← errno
    -- (the pointer arrays refer to these)
    if k1.size + k2.size + xs.size == 1000000000 then return .none
    fail s!"OSError:{(hex saved).toUpper}:"
  catch _ => fail "SubprocessError:0:"
  return .none

/-- `openlog` was called, by the main interpreter. -/
initialize syslogOpen : Cell Bool ← mkCell false

def initSystem : BaseIO Unit := do
  let k (m : String) := (Consts.parse m).map fun (k, n) => (k, Value.int n)
  defMod "fcntl" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "fcntl" n sig g
    let ctl (n : String) (a : Array Value) : M Value := do
      let fd ← fdPos a[0]!
      let req := (← index a[1]!) % 0x100000000
      audit s!"fcntl.{n}" #[.int fd, .int req, if a[2]! matches .unbound then .none else a[2]!]
      match a[2]! with
      | .unbound => return .int (int32 (← sys n #[.i fd, .i req, .i 0]))
      | v => match v.prim with
        | .bytes b =>
          if b.size > 1024 then valueError s!"{n} {if n == "fcntl" then "string arg too long" else "bytes arg too long"}"
          let r := zeroPad b 1032
          discard <| sys n #[.i fd, .i req, .b r]
          return .bytes (r.extract 0 b.size)
        | .str s =>
          let b := s.toUTF8
          let r := zeroPad b 1032
          discard <| sys n #[.i fd, .i req, .b r]
          return .bytes (r.extract 0 b.size)
        | .int x => return .int (int32 (← sys n #[.i fd, .i req, .i x]))
        | .bool x => return .int (int32 (← sys n #[.i fd, .i req, .i (if x then 1 else 0)]))
        | _ =>
          let b ← bufArg v
          let mutate ← optBool (opt a 3 .unbound) true
          let r := zeroPad b (b.size + 8)
          let x ← sys n #[.i fd, .i req, .b r]
          if mutate then bufStore v (r.extract 0 b.size); return .int (int32 x)
          return .bytes (r.extract 0 b.size)
    return k "fcntl" ++ [← f "fcntl" "fd, cmd, arg=, /" (ctl "fcntl"), ← f "ioctl" "fd, request, arg=, mutate_flag=, /" (ctl "ioctl"),
      ← f "flock" "fd, operation, /" fun a => do
        audit "fcntl.flock" #[.int (← fdPos a[0]!), .int (← cInt a[1]!)]
        sys0 "flock" #[.i (← fdPos a[0]!), .i (← cInt a[1]!)],
      ← f "lockf" "fd, cmd, len=, start=, whence=, /" fun a => do
        let fd ← fdPos a[0]!
        let op ← cInt a[1]!
        let n := op.toNat
        let orNone (v : Value) : Value := if v matches .unbound then .none else v
        audit "fcntl.lockf" #[.int fd, .int op, orNone a[2]!, orNone a[3]!, .int (← optInt a[4]! 0)]
        let ty ← if n &&& 8 != 0 then pure 2 else if n &&& 1 != 0 then pure 0 else if n &&& 2 != 0 then pure 1 else valueError "unrecognized lockf argument"
        let (wh, start, len) := (← optInt a[4]! 0, ← optInt a[3]! 0, ← optInt a[2]! 0)
        let l ← fresh (if isMac then struct [(start, 8), (len, 8), (0, 4), (if ty == 2 then 2 else if ty == 0 then 1 else 3, 2), (wh, 2)]
          else struct [(ty, 2), (wh, 2), (0, 4), (start, 8), (len, 8), (0, 8)])
        sys0 "fcntl" #[.i fd, .i (if n &&& 4 != 0 then plat 6 8 else plat 7 9), .b l]]
  defMod "resource" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "resource" n sig g
    let lim (n : Nat) : Value := .int (if n == 0xFFFFFFFFFFFFFFFF then -1 else n)
    let pair (b : ByteArray) : Value := .tuple #[lim (u64 b 0), lim (u64 b 8)]
    let arg (v : Value) : M ByteArray := do
      let t ← toArr v
      if t.size != 2 then valueError "expected a tuple of 2 integers"
      let mut b := ByteArray.empty
      for x in t do
        let n ← index x
        if n < -2 ^ 63 || n ≥ 2 ^ 63 then raise "OverflowError" "Python int too large to convert to C long"
        b := b ++ leBytes n 8
      return b
    let res (v : Value) : M Int := do
      let n ← cInt v
      if n < 0 || n ≥ plat 16 9 then valueError "invalid resource specified"
      return n
    -- the limit of the stack is higher than the one given to this program (`stackLimit`)
    let told (r : Int) (b : ByteArray) : M Value := do
      if r != 3 then return pair b
      return pair (leBytes (toI (← stackLimit 3)) 8 ++ b.extract 8 16)
    let kept (r : Int) (new : ByteArray) : M ByteArray := do
      let ours := (← stackLimit 4).toNat
      if r != 3 || ours == 0 || u64 new 0 > u64 new 8 then return new
      return leBytes (toI (max (u64 new 0) (min ours (u64 new 8))).toUSize) 8 ++ new.extract 8 16
    let given (r : Int) (new : ByteArray) : M Unit := do
      if r == 3 then discard <| stackLimit 5 (u64 new 0).toUSize
    return without "prlimit" <| k "resource" ++ [("error", excT "OSError"), ("struct_rusage", rusageT),
      ← f "getpagesize" "" fun _ => return .int (← c "sysconf" #[.i (plat 30 29)]),
      ← f "getrusage" "who, /" fun a => do
        let u ← room 144
        let w ← cInt a[0]!
        if (← ci "getrusage" #[.i w, .b u]) == -1 then if (← errno) == 22 then valueError "invalid who parameter" else osErr
        waitRusage u,
      ← f "getrlimit" "resource, /" fun a => do
        let b ← room 16
        let r ← res a[0]!
        discard <| sys "getrlimit" #[.i r, .b b]
        return ← told r b,
      ← f "setrlimit" "resource, limits, /" fun a => do
        let r ← res a[0]!
        audit "resource.setrlimit" #[.int r, a[1]!]
        let new ← arg a[1]!
        if (← ci "setrlimit" #[.i r, .b (← kept r new)]) == -1 then
          match ← errno with
          | 22 => valueError "current limit exceeds maximum limit"
          | 1 => valueError "not allowed to raise maximum limit"
          | _ => osErr
        given r new
        limitSet
        return .none,
      ← f "prlimit" "pid, resource, limits=, /" fun a => do
        let b ← room 16
        audit "resource.prlimit" #[.int (← cInt a[0]!), .int (← res a[1]!), if a[2]! matches .unbound then .none else a[2]!]
        let new ← match a[2]! with | .unbound | .none => pure none | v => some <$> arg v
        let pid ← cInt a[0]!
        let r ← res a[1]!
        let r' := if pid == 0 || pid == (← ci "getpid" #[]) then r else -1
        let old ← if r' == -1 then pure .none else do discard <| sys "getrlimit" #[.i r, .b b]; told r b
        discard <| sys "prlimit" #[.i pid, .i r, ← match new with | some n => do pure (Arg.b (← kept r' n)) | none => pure .null, .b b]
        if r' == -1 then return pair b
        if let some n := new then given r n; limitSet
        return old]
  let listAll (set next end_ : String) (g : Int → M Value) : M Value := do
    discard <| c set
    let mut l := #[]
    repeat
      let p ← c next
      if p == 0 then break
      l := l.push (← g p)
    discard <| c end_
    mkList l
  let byId (fn : String) (v : Value) (m : String) (g : Int → M Value) : M Value := do
    let n ← match ← index? v with | some n => pure n | none => typeError s!"{m.dropEnd 2} should be integer, not {← typeName v}"
    if n < 0 || n > 0xFFFFFFFF then keyError (.str s!"{fn}(): uid not found: {n}")
    let p ← c fn #[.i n]
    if p == 0 then keyError (.str s!"{fn}(): {if fn == "getpwuid" then "uid" else "gid"} not found: {n}")
    g p
  let byName (fn : String) (v : Value) (g : Int → M Value) : M Value := do
    let s ← strArg v "name"
    let p ← c fn #[z (← noNul (← fsEncode s) "embedded null byte")]
    if p == 0 then keyError (.str s!"{fn}(): name not found: {← reprV (.str s)}")
    g p
  defMod "pwd" do
    return [("struct_passwd", passwdT), ← fnS "pwd" "getpwall" "" fun _ => listAll "setpwent" "getpwent" "endpwent" pwAt,
      ← fnS "pwd" "getpwuid" "uid, /" fun a => byId "getpwuid" a[0]! "uid" pwAt,
      ← fnS "pwd" "getpwnam" "name, /" fun a => byName "getpwnam" a[0]! pwAt]
  defMod "grp" do
    return [("struct_group", groupT), ← fnS "grp" "getgrall" "" fun _ => listAll "setgrent" "getgrent" "endgrent" grAt,
      ← fnS "grp" "getgrgid" "id" fun a => byId "getgrgid" a[0]! "gid" grAt,
      ← fnS "grp" "getgrnam" "name" fun a => byName "getgrnam" a[0]! grAt]
  defMod "_posixsubprocess" do
    return [("fork_exec", ← fnV "fork_exec" fun a _ => do
      if a.size != 23 then typeError s!"fork_exec expected 23 arguments, got {a.size}"
      forkExec a)]
  let te ← mkExcClass "error" "termios" (excT "Exception")
  defMod "termios" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "termios" n sig g
    let chk (r : Int) : M Value := do if r == -1 then throw (← call te #[.int (← errno), .str (← Ffi.strerror (← errno))]) else return .none
    let ints (n sig : String) := f n sig fun a => do chk (← ci n (#[.i (← fdPos a[0]!)] ++ (← (a.extract 1 a.size).mapM fun v => return Arg.i (← cInt v))))
    return k "termios" ++ [("error", te),
      ← f "tcgetattr" "fd, /" fun a => do
        let b ← room 72
        discard <| chk (← ci "tcgetattr" #[.i (← fdPos a[0]!), .b b])
        if isMac then
          let i (o : Nat) : Value := .int (u64 b o)
          let raw := u64 b 24 &&& 0x100 == 0
          let cc := (Array.range 20).map fun j => if raw && (j == 16 || j == 17) then Value.int (b[32 + j]!).toNat else .bytes (ByteArray.mk #[b[32 + j]!])
          return ← mkList #[i 0, i 8, i 16, i 24, i 56, i 64, ← mkList cc]
        let i (o : Nat) : Value := .int (u32 b o)
        let raw := u32 b 12 &&& 2 == 0
        let cc := (Array.range 32).map fun j => if raw && (j == 6 || j == 5) then Value.int (b[17 + j]!).toNat else .bytes (ByteArray.mk #[b[17 + j]!])
        mkList #[i 0, i 4, i 8, i 12, i 52, i 56, ← mkList cc],
      ← f "tcsetattr" "fd, when, attributes, /" fun a => do
        let l ← toArr a[2]!
        if !(a[2]!.prim matches .list _) || l.size != 7 then typeError "tcsetattr, arg 3: must be 7 element list"
        let cc ← toArr l[6]!
        if cc.size != plat 32 20 then typeError s!"tcsetattr: attributes[6] must be {plat 32 20} element list"
        let mut b := ByteArray.empty
        -- each of them is read as a C long
        for x in l.extract 0 6 do discard <| ssize x
        for i in [0:4] do b := b ++ leBytes (← index l[i]!) (plat 4 8)
        if !isMac then b := b.push 0
        for x in cc do
          match x with
          | .bytes y => if y.size == 1 then b := b.push y[0]! else typeError "tcsetattr: elements of attributes must be characters or integers"
          | .int n => discard <| ssize x; b := b ++ leBytes n 1
          | _ => typeError "tcsetattr: elements of attributes must be characters or integers"
        b := zeroPad b (plat 52 56) ++ leBytes (← index l[4]!) (plat 4 8) ++ leBytes (← index l[5]!) (plat 4 8)
        chk (← ci "tcsetattr" #[.i (← fdPos a[0]!), .i (← cInt a[1]!), .b b]),
      ← ints "tcsendbreak" "fd, duration, /", ← ints "tcdrain" "fd, /", ← ints "tcflush" "fd, queue, /", ← ints "tcflow" "fd, action, /",
      ← f "tcgetwinsize" "fd, /" fun a => do
        let b ← room 8
        discard <| chk (← ci "ioctl" #[.i (← fdPos a[0]!), .i (plat 0x5413 0x40087468), .b b])
        return .tuple #[.int (getN b 0 2), .int (getN b 2 2)],
      ← f "tcsetwinsize" "fd, winsize, /" fun a => do
        let l ← toArr a[1]!
        if l.size != 2 then typeError "tcsetwinsize, arg 2: must be a two-item sequence"
        for x in l do
          let n ← ssize x
          if n < 0 || n > 65535 then raise "OverflowError" "winsize value(s) out of range."
        chk (← ci "ioctl" #[.i (← fdPos a[0]!), .i (plat 0x5414 0x80087467), .b (leBytes (← index l[0]!) 2 ++ leBytes (← index l[1]!) 2 ++ leBytes 0 4)])]
  defMod "syslog" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "syslog" n sig g
    -- the name is kept for the C library, which does not copy it
    let ident ← mkCell ByteArray.empty
    let isOpen := syslogOpen
    -- the connection is of the process: only the main interpreter may open and close it
    let alone (what : String) : M Unit := do if (← curInterp.get).id != 0 then raise "RuntimeError" s!"subinterpreter can't use syslog.{what}()"
    let openlog (id : Value) (opt fac : Int) : M Unit := do
      alone "openlog"
      let id ← if !(id matches .unbound) then pure id else do
        let some l := (← rdDict sysD).getStr? "argv" | pure Value.none
        let .list r := l | pure Value.none
        match (← rdList r)[0]?.getD .none with
        | Value.str s => pure (if s.isEmpty then Value.none else .str (s.splitOn "/").getLast!)
        | _ => pure Value.none
      let raw ← match id with
        | .str s => do
          let b ← encodeS s "utf-8" "strict"
          if b.data.contains 0 then valueError "embedded null character"
          pure (some (b.push 0))
        | _ => pure none
      audit "syslog.openlog" #[id, .int opt, .int fac]
      if let some b := raw then ident.set b
      let kept ← ident.get
      discard <| c "openlog" #[if raw.isSome then .b kept else .null, .i opt, .i fac]
      isOpen.set true
    return k "syslog" ++ [
      ← f "openlog" "ident=, logoption=, facility=" fun a => do
        if !(a[0]! matches .unbound) then discard <| strArg a[0]! "openlog() argument 'ident'"
        openlog a[0]! (← optInt a[1]! 0) (← optInt a[2]! 8)
        return .none,
      ← f "syslog" "priority, message=, /" fun a => do
        let (p, m) := if a[1]! matches .unbound then (Value.int 6, a[0]!) else (a[0]!, a[1]!)
        let p ← cInt p
        let text ← strArg m "syslog() argument"
        let b ← encodeS text "utf-8" "strict"
        if b.data.contains 0 then valueError "embedded null character"
        audit "syslog.syslog" #[.int p, .str text]
        if !(← isOpen.get) then
          if (← curInterp.get).id != 0 then raise "RuntimeError" "subinterpreter can't use syslog.syslog() until the syslog is opened by the main interpreter"
          openlog .unbound 0 8
        discard <| c "syslog" #[.i p, z "%s".toUTF8, z b]; return .none,
      ← f "closelog" "" fun _ => do
        alone "closelog"
        audit "syslog.closelog" #[]
        if ← isOpen.get then discard <| c "closelog"
        isOpen.set false
        return .none,
      ← f "setlogmask" "maskpri, /" fun a => do
        let m ← index a[0]!
        audit "syslog.setlogmask" #[.int m]
        return .int (← ci "setlogmask" #[.i m]),
      ← f "LOG_MASK" "pri, /" fun a => return .int (1 <<< (← index a[0]!).toNat : Nat),
      ← f "LOG_UPTO" "pri, /" fun a => return .int ((1 <<< ((← index a[0]!).toNat + 1)) - 1 : Nat)]

initialize initTime
initialize initSignals
initialize initSelect
initialize initSystem

end LeanPython.VM
