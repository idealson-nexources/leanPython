/- C API: files, `PyOS_*`, numbers and their text, the locale, time, contexts (`fileobject.h`, `osmodule.h`, `pystrtod.h`, `pystrcmp.h`,
`fileutils.h`, `pytime.h`, `intrcheck.h`, `context.h`, `pyhash.h`). -/
import LeanPython.VM.Capi.Mem
import LeanPython.VM.Lib.Thread
import LeanPython.VM.Lib.Posix
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8)

def optText (p : USize) : M Value := do if p == 0 then return .none else utf8At p

-- ============================================================
-- Files
-- ============================================================

@[export PyFile_FromFd] def fileFromFd (fd : UInt32) (_name mode : USize) (buffering : UInt32) (encoding errors newline : USize) (closefd : UInt32) : BaseIO USize := obj do
  callKw (← getattr (← importModule "io") "open") #[.int fd.toInt32.toInt] #[("mode", ← utf8At mode), ("buffering", .int buffering.toInt32.toInt),
    ("encoding", ← optText encoding), ("errors", ← optText errors), ("newline", ← optText newline), ("closefd", .bool (closefd != 0))]
@[export PyFile_GetLine] def fileGetLine (f : USize) (n : UInt32) : BaseIO USize := obj do
  let n := n.toInt32.toInt
  let o ← fromC f
  let r ← callMeth o "readline" (if n > 0 then #[.int n] else #[])
  match r.prim with
  | .bytes b =>
    if n < 0 then
      if b.size == 0 then raise "EOFError" "EOF when reading a line"
      if b[b.size - 1]! == 10 then return .bytes (b.extract 0 (b.size - 1))
    return r
  | .str s | .wide s =>
    if n < 0 then
      if s.isEmpty then raise "EOFError" "EOF when reading a line"
      if s.endsWith "\n" then return mkText (s.dropEnd 1).toString
    return r
  | _ => typeError "object.readline() returned non-string"
@[export PyFile_WriteObject] def fileWriteObject (v f : USize) (flags : UInt32) : BaseIO USize := int0 do
  if f == 0 then typeError "writeobject with NULL file"
  let w ← getattr (← fromC f) "write"
  let s ← if v == 0 then pure "<NULL>" else do let x ← fromC v; if flags &&& 1 != 0 then strV x else reprV x
  discard <| call w #[mkText s]
@[export PyFile_WriteString] def fileWriteString (s f : USize) : BaseIO USize := do
  if ← errSet then return 0 - 1
  int0 do
    if f == 0 then raise "SystemError" "null file for PyFile_WriteString"
    discard <| callMeth (← fromC f) "write" #[← utf8At s]
@[export PyObject_AsFileDescriptor] def asFileDescriptor (p : USize) : BaseIO USize := api (0 - 1) do
  let o ← fromC p
  let toFd (v : Value) (msg : String) : M Int := do
    match v.prim with
    | .int n => pure n
    | .bool b => pure (if b then 1 else 0)
    | _ => typeError msg
  let fd ← match o.prim with
    | .int _ | .bool _ => toFd o ""
    | _ => match ← tryAttr o "fileno" with
      | some f => toFd (← call f #[]) "fileno() returned a non-integer"
      | none => typeError "argument must be an int, or have a fileno() method."
  if fd > 0x7fffffff || fd < -0x80000000 then raise "OverflowError" "Python int too large to convert to C int"
  if fd < 0 then valueError s!"file descriptor cannot be a negative integer ({fd})"
  return Ffi.usz fd
@[export PyLean_PyLong_FileDescriptor_Converter] def fdConverter (o p : USize) : BaseIO USize := do
  let fd ← asFileDescriptor o
  if fd == 0 - 1 then return 0
  poke32 p fd.toUInt32
  return 1
@[export PyFile_OpenCodeObject] def fileOpenCodeObject (path : USize) : BaseIO USize := obj do
  call (← getattr (← importModule "io") "open_code") #[← fromC path]
@[export PyFile_OpenCode] def fileOpenCode (path : USize) : BaseIO USize := obj do
  call (← getattr (← importModule "io") "open_code") #[← utf8At path]
@[export PyLean_on_PyFile_SetOpenCodeHook] def setOpenCodeHook (f data : USize) : BaseIO UInt32 := do
  let live ← started.get
  if live then if (← int0 (audit "setopencodehook" #[])) != 0 then return 0xFFFFFFFF
  if (← openCodeHook.get).isSome then
    if live then setErr (← mkExc (excT "SystemError") #[.str "failed to change existing open_code hook"])
    return 0xFFFFFFFF
  openCodeHook.set <| some fun path => do
    start
    let p ← toC path
    let r ← callC f p data
    decRef p
    result r (pure "the open_code hook")
  return 0
@[export PyOS_FSPath] def osFsPath (p : USize) : BaseIO USize := obj do
  if p == 0 then typeError "expected str, bytes or os.PathLike object, not NULL"
  call (← getattr (← importModule "os") "fspath") #[← fromC p]
/-- `FILE*` of a path. -/
@[export PyLean_Py_fopen_obj] def fopenObj (path mode : USize) : BaseIO USize := leaf 0 do
  let p ← callMeth (← importModule "os") "fsencode" #[← fromC path]
  let .bytes b := p.prim | badCall
  audit "open" #[← fromC path, ← utf8At mode, .int 0]
  let f ← Ffi.blocking "fopen" #[.b (b.push 0), .i (Ffi.toI mode)]
  if f == 0 then Ffi.osErr (← fromC path)
  return Ffi.usz f

-- ============================================================
-- Text of numbers, comparisons without case
-- ============================================================

@[extern c inline "({\n%:ifdef __APPLE__\n%:define __errno_location __error\n%:endif\n extern double strtod(const char*, char**); extern int* __errno_location(void); const char* s_ = (const char*)#1; char* e_ = 0; const char* q_ = s_; *__errno_location() = 0; \
  if (*q_ == '+' || *q_ == '-') q_++; double d_ = 0; \
  if ((*q_ >= '0' && *q_ <= '9') || (*q_ == '.' && q_[1] >= '0' && q_[1] <= '9')) { if (q_[0] == '0' && (q_[1] == 'x' || q_[1] == 'X')) { d_ = *s_ == '-' ? -0.0 : 0.0; e_ = (char*)q_ + 1; } else d_ = strtod(s_, &e_); } \
  else if ((*q_ | 32) == 'i' || (*q_ | 32) == 'n') { d_ = strtod(s_, &e_); size_t n_ = e_ - q_; if (e_ != s_ && n_ != 3 && n_ != 8) e_ = (char*)q_ + 3; } \
  else e_ = (char*)s_; \
  *(char**)#2 = e_; d_; })"]
private opaque strtodPrim (s endAt : USize) : BaseIO Float
/-- `-1.0` with an exception, or the number; `endAt` receives the address after it. -/
@[export PyOS_string_to_double] def stringToDouble (s endAt overflow : USize) : BaseIO Float := do
  let cell ← calloc 8
  let x ← strtodPrim s cell
  let stop ← peek cell
  cfree cell
  if endAt != 0 then poke endAt stop
  let msg (what : String) : M String := return s!"{what}: '{cut (← cstr s) 200}'"
  if stop == s || (endAt == 0 && (← peek8 stop) != 0) then  -- read anyway: `stop` is in the text
    discard <| leaf 0 do valueError (← msg "could not convert string to float")
    return -1.0
  if x.isInf && overflow != 0 then
    let c := (← peek8 (stop - 1)) ||| 32
    -- the text of an infinity is not an overflow
    if c != 'f'.toNat.toUInt8 && c != 'y'.toNat.toUInt8 then
      discard <| leaf 0 do throw (← mkExc (← fromC overflow) #[mkText (← msg "value too large to convert to float")])
      return -1.0
  return x
@[export PyOS_double_to_string] def doubleToString (x : Float) (code : UInt8) (prec flags : UInt32) (kind : USize) : BaseIO USize := leaf 0 do
  let c := Char.ofNat code.toNat
  if !("eEfFgGr".toList.contains c) then badCall
  if c == 'r' && prec != 0 then badCall
  if kind != 0 then poke32 kind (if x.isNaN then 2 else if x.isInf then 1 else 0)
  let x := if flags &&& 8 != 0 && x == 0 then 0.0 else x
  let s ←
    if x.isNaN then pure "nan"
    else if x.isInf then pure (if x < 0 then "-inf" else "inf")
    else if c == 'r' then
      let r := floatRepr x
      pure (if flags &&& 2 == 0 && r.endsWith ".0" then (r.dropEnd 2).toString else r)
    else do
      let neg := x.toBits >>> 63 == 1
      let b := fmtFloatBody x.abs c.toLower prec.toNat (flags &&& 4 != 0)
      let b := if flags &&& 2 != 0 && !(b.any fun d => d == '.' || d == 'e' || d == 'E') then b ++ ".0" else b
      pure (if neg then "-" ++ b else b)
  let s := if "EFG".toList.contains c then s.toUpper else s
  let s := if flags &&& 1 != 0 && !s.startsWith "-" then "+" ++ s else s
  cdup s
@[extern c inline "({ extern int strcasecmp(const char*, const char*); extern int strncasecmp(const char*, const char*, size_t); \
  (uint32_t)(#3 == (size_t)-1 ? strcasecmp((char*)#1, (char*)#2) : strncasecmp((char*)#1, (char*)#2, #3)); })"]
private opaque caseCmp (a b n : USize) : BaseIO UInt32
@[export PyOS_mystricmp] def mystricmp (a b : USize) : BaseIO UInt32 := caseCmp a b (0 - 1)
@[export PyOS_mystrnicmp] def mystrnicmp (a b n : USize) : BaseIO UInt32 := do if n == 0 then return 0 else caseCmp a b n
-- `PyOS_vsnprintf`: the `va_list` goes to the C library as it is
@[export PyOS_vsnprintf] def osVsnprintf (dst n fmt va : USize) : BaseIO UInt32 := do
  if n > 0x7fffffff then return (0 - 666)
  let r := (← Ffi.c? "vsnprintf" #[.i dst.toNat, .i n.toNat, .i fmt.toNat, .i va.toNat]).getD (-1)
  if n > 0 then poke8 (dst + n - 1) 0
  return (Ffi.usz r).toUInt32
@[extern c inline "({ extern long strtol(const char*, char**, int); extern unsigned long strtoul(const char*, char**, int); #4 ? (size_t)strtol((char*)#1, (char**)#2, (int)#3) : strtoul((char*)#1, (char**)#2, (int)#3); })"]
private opaque strtolPrim (s e : USize) (base : UInt32) (signed : UInt8) : BaseIO USize
@[export PyOS_strtoul] def osStrtoul (s e : USize) (base : UInt32) : BaseIO USize := strtolPrim s e base 0
@[export PyOS_strtol] def osStrtol (s e : USize) (base : UInt32) : BaseIO USize := strtolPrim s e base 1

-- ============================================================
-- Locale: file names, as `surrogateescape` does
-- ============================================================

/-- Text of wide characters. -/
def wideAt (p : USize) : BaseIO String := do
  let mut s := ""
  let mut q := p
  while (← peek32 q) != 0 do
    s := pushN s (← peek32 q).toNat
    q := q + 4
  return s
/-- Fresh copy in wide characters, to be freed. -/
def wideDup (s : String) : BaseIO USize := do
  let p ← rawMalloc ((lenP s + 1) * 4).toUSize
  let mut q := p
  for c in points s do
    poke32 q c.toUInt32
    q := q + 4
  poke32 q 0
  return p
/-- The characters of the bytes at `s` go to `p`, as `Ffi.fsDecode` finds them (UTF-8, `surrogateescape`); returns where they end. On the memory of C alone: C may ask
for it before Lean has started. -/
private partial def decodeTo (p s : USize) : BaseIO USize := do
  let x := (← peek8 s).toUInt32
  if x == 0 then return p
  let next (i : USize) : BaseIO UInt32 := return (← peek8 (s + i)).toUInt32
  let one (c : UInt32) (n : USize) : BaseIO USize := do poke32 p c; decodeTo (p + 4) (s + n)
  let tail (b : UInt32) : Bool := b &&& 0xC0 == 0x80
  if x < 0x80 then return ← one x 1
  if x ≥ 0xC2 && x < 0xF5 then
    let a ← next 1
    if tail a then
      if x < 0xE0 then return ← one ((x &&& 0x1F) <<< 6 ||| (a &&& 0x3F)) 2
      let b ← next 2
      if tail b then
        if x < 0xF0 then
          let c := (x &&& 0xF) <<< 12 ||| (a &&& 0x3F) <<< 6 ||| (b &&& 0x3F)
          if c ≥ 0x800 && c &&& 0xF800 != 0xD800 then return ← one c 3
        else
          let d ← next 3
          let c := (x &&& 7) <<< 18 ||| (a &&& 0x3F) <<< 12 ||| (b &&& 0x3F) <<< 6 ||| (d &&& 0x3F)
          if tail d && c ≥ 0x10000 && c < 0x110000 then return ← one c 4
  one (0xDC00 + x) 1
@[export Py_DecodeLocale] def decodeLocale (s size : USize) : BaseIO USize := do
  let n ← if s == 0 then pure 0 else strlen s
  let p ← rawMalloc ((n + 1) * 4)
  if p == 0 then
    if size != 0 then poke size (0 - 1)
    return 0
  let q ← if s == 0 then pure p else decodeTo p s
  poke32 q 0
  if size != 0 then poke size ((q - p) / 4)
  return p
@[export PyLean_on_Py_EncodeLocale] def encodeLocale (w errAt : USize) : BaseIO USize := do
  let s ← wideAt w
  if errAt != 0 then poke errAt (0 - 1)
  let .ok b ← (Ffi.fsEncode s).toBaseIO | return 0
  let p ← rawMalloc (b.usize + 1)
  putBytes p (b.push 0)
  return p

-- ============================================================
-- Signals, forks
-- ============================================================

/-- Has SIGINT come? It is then forgotten: its handler does not run. -/
@[export PyOS_InterruptOccurred] def interruptOccurred : BaseIO UInt32 := do
  if ← Ffi.mayHandle then return if (← Ffi.sigState 3 2) != 0 then 1 else 0 else return 0
@[export PyLean_PyOS_IsMainThread] def osIsMain : BaseIO UInt32 := return if ← Ffi.mayHandle then 1 else 0
@[extern c inline "({ extern void* signal(int, void*); extern int siginterrupt(int, int); size_t r_ = (size_t)signal(#1, (void*)#2); if (r_ != (size_t)-1) siginterrupt(#1, 1); r_; })"]
private opaque setsig (n : UInt32) (h : USize) : BaseIO USize
@[export PyOS_getsig] def osGetsig (n : UInt32) : BaseIO USize := getsig n
@[export PyOS_setsig] def osSetsig (n : UInt32) (h : USize) : BaseIO USize := setsig n h

-- ============================================================
-- Contexts
-- ============================================================

@[export PyContext_New] def contextNew : BaseIO USize := obj do mkInst contextT ({} : Ctx)
@[export PyContext_Copy] def contextCopy (p : USize) : BaseIO USize := obj do
  mkInst contextT ({ vars := (← (← ctxData (← fromC p)).get).vars.copy } : Ctx)
@[export PyContext_CopyCurrent] def contextCopyCurrent : BaseIO USize := obj do
  mkInst contextT ({ vars := (← (← ctxData (← curCtx.get)).get).vars.copy } : Ctx)
/-- `context_ver`: Cython and others compare it to know that a context changed. -/
def nextContext : BaseIO Unit := do
  let t ← tstate.get
  if t != 0 then poke (t + Off.ts.context + 8) ((← peek (t + Off.ts.context + 8)) + 1)
@[export PyContext_Enter] def contextEnter (p : USize) : BaseIO USize := int0 do
  let v ← fromC p
  let c ← ctxData v
  if (← c.get).entered then raise "RuntimeError" s!"cannot enter context: {← reprV v} is already entered"
  let old ← curCtx.get
  c.modify ({ · with entered := true, prev := some old })
  curCtx.set v
  nextContext
@[export PyContext_Exit] def contextExit (p : USize) : BaseIO USize := int0 do
  let v ← fromC p
  let c ← ctxData v
  let s ← c.get
  if !s.entered then raise "RuntimeError" s!"cannot exit context: {← reprV v} has not been entered"
  if !(← (← curCtx.get).is v) then raise "RuntimeError" "cannot exit context: thread state references a different context object"
  c.modify ({ · with entered := false, prev := none })
  if let some old := s.prev then curCtx.set old
  nextContext
@[export PyContextVar_New] def contextVarNew (name dflt : USize) : BaseIO USize := obj do
  callKw contextVarT #[← utf8At name] (← if dflt == 0 then pure #[] else do pure #[("default", ← fromC dflt)])
def isCVar (p : USize) : M Value := do
  let v ← fromC p
  if !isCls (← typeOfM v) contextVarT then typeError "an instance of ContextVar was expected"
  return v
@[export PyContextVar_Get] def contextVarGet (p dflt out : USize) : BaseIO USize := do
  poke out 0
  api (0 - 1) do
    let v ← isCVar p
    match ← cvarGet? v with
    | some x => poke out (← toC x)
    | none =>
      if dflt != 0 then
        incRef dflt
        poke out dflt
      else
        let d := (← (← payload CVar v).get).default
        if !(d matches .unbound) then poke out (← toC d)
    return 0
@[export PyContextVar_Set] def contextVarSet (p x : USize) : BaseIO USize := obj do
  let r ← callMeth (← isCVar p) "set" #[← fromC x]
  nextContext
  return r
@[export PyContextVar_Reset] def contextVarReset (p tok : USize) : BaseIO USize := int0 do
  discard <| callMeth (← isCVar p) "reset" #[← fromC tok]
  nextContext

-- ============================================================
-- Hashes of addresses and bytes, time
-- ============================================================

@[export PyLean_Py_HashPointerRaw] def hashPointerRaw (p : USize) : BaseIO USize := return (p >>> 4) ||| (p <<< 60)
@[export PyLean_Py_HashPointer] def hashPointer (p : USize) : BaseIO USize := do
  let h ← hashPointerRaw p
  return if h == 0 - 1 then 0 - 2 else h
@[export PyLean_Py_HashBytes] def hashBytes (p n : USize) : BaseIO USize := leaf (0 - 1) do return (← hashV (.bytes (← getBytes p n))).toUSize

@[export PyLean_PyTime_GetSystemClock] def timeSystem : BaseIO USize := do
  let b ← calloc 16
  discard <| Ffi.c? "clock_gettime" #[.i 0, .i b.toNat]
  let r := (← peek b) * 1000000000 + (← peek (b + 8))
  cfree b
  return r
@[export PyLean_PyTime_GetMonotonicClock] def timeMonotonic : BaseIO USize := return (← IO.monoNanosNow).toUSize
@[export PyLean_PyTime_GetPerfCounter] def timePerf : BaseIO USize := timeMonotonic
@[extern c inline "((size_t)(#1 ? \"clock_gettime(CLOCK_MONOTONIC)\" : \"clock_gettime(CLOCK_REALTIME)\"))"] private opaque clockName (mono : UInt32) : BaseIO USize
-- `_Py_clock_info_t`: implementation, monotonic, adjustable, resolution
private def clockInfo (t out info : USize) (mono adjustable : UInt32) : BaseIO USize := do
  poke out t
  if info != 0 then
    poke info (← clockName mono)
    poke32 (info + 8) mono
    poke32 (info + 12) adjustable
    pokeF (info + 16) 1e-9
  return 0
@[export PyLean_PyTime_GetMonotonicClockWithInfo] def monotonicInfo (t info : USize) : BaseIO USize := do clockInfo (← timeMonotonic) t info 1 0
@[export PyLean_PyTime_GetPerfCounterWithInfo] def perfInfo (t info : USize) : BaseIO USize := do clockInfo (← timeMonotonic) t info 1 0
@[export PyLean_PyTime_GetSystemClockWithInfo] def systemInfo (t info : USize) : BaseIO USize := do clockInfo (← timeSystem) t info 0 1
@[export PyLean_PyTime_AsSecondsDouble] def timeAsDouble (t : USize) : BaseIO Float := return Float.ofInt (Ffi.toI t) / 1e9
@[export PyLean_PyTime_FromSeconds] def timeFromSeconds (n : UInt32) : BaseIO USize := return Ffi.usz (n.toInt32.toInt * 1000000000)
@[export PyLean_PyTime_FromNanoseconds] def timeFromNs (n : USize) : BaseIO USize := return n
@[export PyLean_PyTime_AsNanoseconds] def timeAsNs (n : USize) : BaseIO USize := return n
@[export PyLean_PyTime_AsNanosecondsObject] def timeAsNsObject (n : USize) : BaseIO USize := toC (.int (Ffi.toI n))
@[export PyLean_PyLong_FromTime_t] def longFromTime (n : USize) : BaseIO USize := toC (.int (Ffi.toI n))
/-- Division with a way to round: 0 down, 1 up, 2 to even, 3 away from zero. -/
def divRound (t k : Int) (round : UInt32) : Int :=
  let q := t.tdiv k
  let r := t.tmod k
  if r == 0 then q else
  match round.toNat with
  | 0 => t.fdiv k
  | 1 => t.fdiv k + 1
  | 2 =>
    let a := 2 * r.natAbs
    if a > k.natAbs || a == k.natAbs && q % 2 != 0 then (if t < 0 then q - 1 else q + 1) else q
  | _ => if t < 0 then q - 1 else q + 1
@[export PyLean_PyTime_AsMilliseconds] def timeAsMs (t : USize) (round : UInt32) : BaseIO USize := return Ffi.usz (divRound (Ffi.toI t) 1000000 round)
@[export PyLean_PyTime_AsMicroseconds] def timeAsUs (t : USize) (round : UInt32) : BaseIO USize := return Ffi.usz (divRound (Ffi.toI t) 1000 round)
@[export PyLean_PyDeadline_Init] def deadlineInit (t : USize) : BaseIO USize := return (← timeMonotonic) + t
@[export PyLean_PyDeadline_Get] def deadlineGet (t : USize) : BaseIO USize := return t - (← timeMonotonic)

/-- Random bytes of the system: 0, or -1 with an exception. -/
@[export PyLean_PyOS_URandom] def osUrandom (p n : USize) : BaseIO USize := leaf (0 - 1) do
  let .bytes b := (← call (← getattr (← importModule "os") "urandom") #[.int n.toNat]).prim | badCall
  putBytes p b
  return 0
@[export PyLean_PyOS_URandomNonblock] def osUrandomNb (p n : USize) : BaseIO USize := osUrandom p n

underscored osNames "_PyLong_FileDescriptor_Converter _Py_fopen_obj _PyOS_IsMainThread _Py_HashPointerRaw _Py_HashPointer _Py_HashBytes _PyTime_GetSystemClock _PyTime_GetMonotonicClock _PyTime_GetPerfCounter _PyTime_GetMonotonicClockWithInfo _PyTime_GetPerfCounterWithInfo _PyTime_GetSystemClockWithInfo _PyTime_AsSecondsDouble _PyTime_FromSeconds _PyTime_FromNanoseconds _PyTime_AsNanoseconds _PyTime_AsNanosecondsObject _PyLong_FromTime_t _PyTime_AsMilliseconds _PyTime_AsMicroseconds _PyDeadline_Init _PyDeadline_Get _PyOS_URandom _PyOS_URandomNonblock"

/-- The function itself: `hash(b"")` is 0 without asking it. -/
@[export PyLean_siphash] def siphashC (p n : USize) : BaseIO USize := return (sip p n hashKey0 hashKey1).toUSize
/-- `PyHash_FuncDef`: the function, its name, the bits of a hash and of the seed. -/
@[extern c inline "({ static struct { size_t f; const char* name; int bits, seed; } d_ = {0, \"siphash13\", 64, 128}; d_.f = (size_t)PyLean_siphash; (size_t)&d_; })"]
private opaque hashFuncPrim (u : UInt8) : BaseIO USize
@[export PyHash_GetFuncDef] def hashFuncDef : BaseIO USize := hashFuncPrim 0

-- variables of the environment, unless they are to be ignored
@[extern c inline "({ extern int Py_IgnoreEnvironmentFlag; extern char* getenv(const char*); Py_IgnoreEnvironmentFlag ? 0 : (size_t)getenv((const char*)#1); })"]
private opaque getenvPrim (name : USize) : BaseIO USize
@[export Py_GETENV] def getenvC (name : USize) : BaseIO USize := getenvPrim name

/-- `signal.set_wakeup_fd`, without its checks. -/
@[export PySignal_SetWakeupFd] def signalSetWakeupFd (fd : UInt32) : BaseIO UInt32 := do
  wakeWarn.set true
  Ffi.sigState 1 (Ffi.usz (if fd >>> 31 != 0 then -1 else (fd.toNat : Int)))

startsLean osStarts "Py_EncodeLocale PyFile_SetOpenCodeHook"

end LeanPython.VM.Capi
