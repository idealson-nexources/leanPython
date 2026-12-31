/- `sys`, and the options the interpreter was started with. -/
import LeanPython.VM.Lib.Io
import LeanPython.VM.Lib.Sysmods
import LeanPython.VM.Lib.Generic
import LeanPython.VM.Watched
set_option autoImplicit false
set_option maxRecDepth 4000

namespace LeanPython.VM
open Ffi

/-- `confstr(_CS_GNU_LIBPTHREAD_VERSION)`: "NPTL 2.39"; nothing on a system that has no such name. -/
@[extern c inline "({ char b_[255] = \"\";\n%:ifndef __APPLE__\nextern size_t confstr(int, char*, size_t); size_t n_ = confstr(3, b_, 255); if (n_ < 2 || n_ > 254) b_[0] = 0;\n%:endif\nlean_mk_string(b_); })"]
private opaque threadsPrim (u : Unit) : String
@[extern c inline "(*(size_t*)#2 += ((size_t*)#1)[3], (uint8_t)1)"] private opaque usedAreaPrim (area arg : USize) : BaseIO Bool
/-- Called for each area of Lean's heap, whose blocks have one size: `arg` points to the number of those in use. -/
@[export lp_used_area] private def usedArea (_ area _b _size arg : USize) : BaseIO Bool := usedAreaPrim area arg
@[extern c inline "({ extern uint8_t lp_used_area(size_t, size_t, size_t, size_t, size_t); size_t n_ = 0; mi_heap_visit_blocks(mi_heap_main(), false, (mi_block_visit_fun*)lp_used_area, (void*)&n_); n_; })"]
private opaque usedPrim : BaseIO USize
/-- Blocks in use, for `sys.getallocatedblocks`: a number that grows for ever tells that something is lost (`tests/capi/test_leak.py`). -/
@[noinline] private def usedBlocks : BaseIO USize := usedPrim

/-- Where the interpreter and its library are, as `PyConfig` tells it. -/
structure Places where
  paths : Array String := #[]
  /-- Empty if not known. -/
  stdlib : String := ""
  exe : String := ""
  baseExe : String := ""
  prefix_ : String := ""
  basePrefix : String := ""
  execPrefix : String := ""
  baseExecPrefix : String := ""
deriving Inhabited

/-- Command line options and environment, as `PyConfig`. -/
structure Config where
  debug : Nat := 0
  inspect : Bool := false
  interactive : Bool := false
  optimize : Nat := 0
  dontWrite : Bool := false
  noUserSite : Bool := false
  noSite : Bool := false
  ignoreEnv : Bool := false
  verbose : Nat := 0
  bytesWarning : Nat := 0
  quiet : Bool := false
  hashRandom : Bool := true
  /-- `-R` was given. -/
  forceRandom : Bool := false
  isolated : Bool := false
  devMode : Bool := false
  warnEncoding : Bool := false
  safePath : Bool := false
  intMax : Nat := 4300
  unbuffered : Bool := false
  skipFirst : Bool := false
  xopts : Array (String × Option String) := #[]
  /-- Lines kept by `tracemalloc` for each object, 0 to leave it off. -/
  tracemalloc : Nat := 0
  warnopts : Array String := #[]
  argv : Array String := #[""]
  origArgv : Array String := #[]
  /-- Standard stream encoding and error handler, from `PYTHONIOENCODING`. -/
  ioEnc : String := "utf-8"
  ioErrors : String := "surrogateescape"
  pycachePrefix : Option String := none
  /-- The whole of `sys.path`, given by a `._pth` file. -/
  paths : Option (Array String) := none
  /-- `PYTHONHOME`: `sys.prefix`. -/
  home : Option String := none
  utf8 : Option Bool := none
  -- the rest is for programs that embed the interpreter
  embedded : Bool := false
  signals : Bool := true
  /-- Fields of `PyConfig` that the program gave: neither the environment nor `-X` changes them. -/
  given : List String := []
  programName : Option String := none
  exe : Option String := none
  pythonPath : Option String := none
  /-- `sys.path` was given by `Py_SetPath`, which leaves `sys.prefix` empty. -/
  bare : Bool := false
  /-- `use_frozen_modules` is 0 (`frozenOff`). -/
  noFrozen : Bool := false
  /-- `_init_main = 0`: the program finishes the start with `_Py_InitializeMain`. -/
  twoParts : Bool := false
  /-- `_config_init` of `PyConfig` and of `PyPreConfig`: 1 for the functions without a configuration, 2 as `python`, 3 isolated. -/
  api : Nat := 2
  preApi : Nat := 2
  parseArgv : Nat := 2
  preParse : Bool := true
  /-- `configure_locale`: follow the environment. -/
  setLocale : Bool := true
  /-- `coerce_c_locale`: may another locale stand in for `C`? What was done: 0 or 2. -/
  mayCoerce : Bool := true
  coerced : Nat := 0
  coerceWarn : Bool := false
  /-- `PyMemAllocatorName`, for `PYTHONMALLOC`: 0 if nothing was asked. -/
  allocator : Nat := 0
  cStdio : Bool := true
  pathWarnings : Bool := true
  faulthandler : Bool := false
  importTime : Bool := false
  noRanges : Bool := false
  refCount : Bool := false
  mallocStats : Bool := false
  /-- `PYTHONHASHSEED`. -/
  hashSeed : Option Nat := none
  /-- The hashes have the seed of an earlier start, whatever is asked now. -/
  seeded : Bool := false
  checkPycs : String := "default"
  platlib : String := "lib"
  /-- The filters of `PySys_AddWarnOption`, and those of `PyConfig.warnoptions`. -/
  sysWarn : Array String := #[]
  ownWarn : Array String := #[]
  /-- `run_command`, `run_module` or `run_filename`, with its value. -/
  run : Option (String × String) := none
  /-- The home was given by the program, not by `PYTHONHOME`. -/
  homeSet : Bool := false
  /-- `_is_python_build`: more than 0 if the program runs from the directory of a build (`pybuilddir.txt`). -/
  isBuild : Int := 0
  /-- What `PyConfig` says of the places; empty where it says nothing. -/
  gave : Places := {}
deriving Inhabited

initialize config : Cell Config ← mkCell {}

/-- As they were at the start, and as `_PyInterpreterState_SetConfig` left them. -/
initialize firstPlaces : Cell Places ← mkCell {}
/-- Those of a program that has a home, a `pyvenv.cfg` or a `pybuilddir.txt` (`findPlaces`). -/
initialize foundPlaces : Cell (Option Places) ← mkCell none
initialize places : Cell Places ← mkCell {}

/-- `config_init_warnoptions`: filters from the weakest to the strongest; those of the program itself keep their order. -/
def warnList (dev : Bool) (bytes : Nat) (env cmd sys own : Array String) : Array String :=
  let b := if bytes == 0 then #[] else #[if bytes > 1 then "error::BytesWarning" else "default::BytesWarning"]
  ((if dev then #["default"] else #[]) ++ env ++ cmd ++ b ++ sys).foldl (fun a o => if own.contains o || a.contains o then a else a.push o) #[] ++ own
/-- `PYTHONWARNINGS`. -/
def envWarn (s : String) : Array String := ((s.splitOn ",").filter (!·.isEmpty)).toArray
/-- `name` or `name=value`. -/
def xOption (s : String) : String × Option String :=
  match s.splitOn "=" with | k :: vs@(_ :: _) => (k, some ("=".intercalate vs)) | _ => (s, none)
def xOptions (xs : Array (String × Option String)) : Dict := xs.foldl (fun d (k, v) => d.setStr k (match v with | some v => mkText v | none => .bool true)) Dict.empty
/-- The encoding of file names. -/
def fsEnc : BaseIO String := return if (← textEnc) == "ANSI_X3.4-1968" then "ascii" else "utf-8"
/-- The interpreter is ready: `Py_IsInitialized`. -/
initialize running : Cell Bool ← mkCell false
/-- The shared library that holds the interpreter, when it is not in an executable. -/
initialize ownLibrary : Cell (Option String) ← mkCell none
initialize executable : Cell String ← mkCell ""
/-- The same, links followed. -/
initialize realExecutable : Cell String ← mkCell ""
/-- For a virtual environment: `home` of `pyvenv.cfg` and the executable it was made from. -/
def venvOf (exe : String) : BaseIO (Option (String × String)) := do
  let up (s : String) : String := "/".intercalate (s.splitOn "/").dropLast
  for d in [up exe, up (up exe)] do
    if let .ok s ← (IO.FS.readFile (d ++ "/pyvenv.cfg")).toBaseIO then
      let key (k : String) : Option String := (s.splitOn "\n").findSome? fun l => match l.splitOn "=" with
        | a :: b => if a.trimAscii.toString.toLower == k then some ("=".intercalate b).trimAscii.toString else none
        | _ => none
      let some home := key "home" | return none
      let same := home ++ "/" ++ (exe.splitOn "/").getLast!
      let base ← if ← System.FilePath.pathExists same then pure same else pure ((key "executable").getD (← realExecutable.get))
      return some (home, base)
  return none

def pyVersion : String := "3.12.16"
def compilerText : String := s!"[LeanPython, Lean {Lean.versionString}]"
def platformText : String := plat "linux" "darwin"
def buildText : String := "main, Jan  1 2026, 00:00:00"
def versionText : String := s!"{pyVersion} ({buildText}) {compilerText}"
def copyrightText : String := "LeanPython is an implementation of Python 3.12 in Lean 4.\n\nIts standard library comes from CPython:\nCopyright (c) 2001-2023 Python Software Foundation.\nAll Rights Reserved.\n\nCopyright (c) 2000 BeOpen.com.\nAll Rights Reserved.\n\nCopyright (c) 1995-2001 Corporation for National Research Initiatives.\nAll Rights Reserved.\n\nCopyright (c) 1991-1995 Stichting Mathematisch Centrum, Amsterdam.\nAll Rights Reserved."
def stdlibNames : Array String := (pieces (include_str "../stdlib_names.txt").trimAscii.toString 32).toArray

/-- Gives the other threads a trace function (true) or a profile function. -/
initialize allThreadsHook : Cell (Bool → Value → BaseIO Unit) ← mkCell fun _ _ => pure ()
initialize flagsT : Value ← mkStructSeq "sys" "flags" ["debug", "inspect", "interactive", "optimize", "dont_write_bytecode", "no_user_site", "no_site", "ignore_environment", "verbose", "bytes_warning", "quiet", "hash_randomization", "isolated", "dev_mode", "utf8_mode", "warn_default_encoding", "safe_path", "int_max_str_digits"] 18 (noNew := true)
initialize versionT : Value ← mkStructSeq "sys" "version_info" ["major", "minor", "micro", "releaselevel", "serial"] 5 (noNew := true)
initialize floatInfoT : Value ← mkStructSeq "sys" "float_info" ["max", "max_exp", "max_10_exp", "min", "min_exp", "min_10_exp", "dig", "mant_dig", "epsilon", "radix", "rounds"] 11
initialize intInfoT : Value ← mkStructSeq "sys" "int_info" ["bits_per_digit", "sizeof_digit", "default_max_str_digits", "str_digits_check_threshold"] 4
initialize hashInfoT : Value ← mkStructSeq "sys" "hash_info" ["width", "modulus", "inf", "nan", "imag", "algorithm", "hash_bits", "seed_bits", "cutoff"] 9
initialize threadInfoT : Value ← mkStructSeq "sys" "thread_info" ["name", "lock", "version"] 3
initialize agenHooksT : Value ← do
  let t ← mkStructSeq "builtins" "asyncgen_hooks" ["firstiter", "finalizer"] 2
  if let .cls r := t then modCls r ({ · with openT := false })
  return t

/-- The frame `n` calls above the running one. -/
def frameAt (n : Nat) : BaseIO (Option Frame) := do
  let mut f ← curFrame.get
  for _ in [0:n] do f := f.bind (·.back)
  return f

/-- Tell the audit hooks of an event; a trace function sees those that have a true `__cantrace__`. -/
def tellHooks (event : String) (args : Array Value) : M Unit := do
  for h in ← auditHooks.get do
    let quiet ← if ← tracing.get <||> Mon.watching.get then (do match ← tryAttr h "__cantrace__" with | some v => return !(← truthy v) | none => return true) else pure false
    if quiet then
      let back : BaseIO Unit := do untraced.modify (· - 1); startTracing
      untraced.modify (· + 1)
      tracing.set false
      try discard <| call h #[mkText event, .tuple args]
      catch e => back; throw e
      back
    else discard <| call h #[mkText event, .tuple args]
initialize tellHook.set tellHooks
initialize switchInterval : Cell Float ← mkCell 0.005
/-- Told when it changes. -/
initialize switchHook : Cell (BaseIO Unit) ← mkCell (pure ())
initialize dlFlags : Cell Int ← mkCell 2

/-- Text to `sys.stderr`, or to the descriptor when there is none. -/
def toStderr (s : String) : M Unit := do
  match ← stdNow "stderr" with
  | .none => writeErr s
  | f => writeTo f s

/-- Has an exception more than 4999 others behind it? CPython shows none of them then: its function calls itself, two calls for each, and stops
at 10000. -/
def tooChained (e : Value) : M Bool := do
  let mut e := e
  let mut seen : Std.HashSet Nat := {}
  for _ in [0:4999] do
    seen := seen.insert (← idOf e)
    let next ← match (← tryAttr e "__cause__").getD .none with
      | .none => if ← truthy ((← tryAttr e "__suppress_context__").getD .none) then return false else pure ((← tryAttr e "__context__").getD .none)
      | c => pure c
    if next matches .none || seen.contains (← idOf next) then return false
    e := next
  return true

/-- `file.write` for each piece of an exception, through `traceback` when it can be loaded. -/
def showExc (e : Value) (file : Value) : M Unit := do
  if !(e.prim matches .exc _) then
    let s := s!"TypeError: print_exception(): Exception expected for value, {← typeName e} found\n"
    if file matches .none then writeErr s else writeTo file s
    return
  if ← tooChained e then
    let r ← try reprV e catch _ => pure "<object repr() failed>"
    let n ← match (← rdDict sysD).getStr? "getrefcount" with
      | some f => strV (← call f #[e])
      | none => pure "1"
    writeErr s!"object address  : 0x{natBase (← idOf e) 16}\nobject refcount : {n}\nobject type     : 0x{natBase (← pyId (typeOf e)) 16}\nobject type name: {← typeName e}\nobject repr     : {r}\nlost sys.stderr\n"
    return
  let act : M Unit := do
    let pr ← getattr (← importModule "_excprint") "print_exception"
    match (← rdDict sysD).getStr? "tracebacklimit" with
    | some (.int n) =>
      -- the last calls are kept, unlike what the module does by itself
      if n ≤ 0 then discard <| callKw (← getattr (← importModule "traceback") "print_exception") #[typeOf e, e, .none] #[("file", file)]
      else discard <| callKw pr #[e] #[("file", file), ("limit", .int (-(min n 0x7FFFFFFF)))]
    | _ => discard <| callKw pr #[e] #[("file", file)]
  try act
  catch _ => if file matches .none then writeErr (← formatExc e) else writeTo file (← formatExc e)

def qualExc (t : Value) : M String := do
  let m ← tryAttr t "__module__"
  let q ← strV (← getattr t "__qualname__")
  match m with
  | some (.str m) | some (.wide m) => return if m == "builtins" || m == "__main__" then q else m ++ "." ++ q
  | _ => return "<unknown>" ++ "." ++ q

/-- `sys.unraisablehook` as it is by default. -/
def unraisable (args : Value) : M Value := do
  if !isCls (typeOf args) unraisT then typeError "sys.unraisablehook argument type must be UnraisableHookArgs"
  let .tuple #[tp, v, tb, msg, obj] := args.prim | typeError "sys.unraisablehook argument type must be UnraisableHookArgs"
  if (← stdNow "stderr") matches .none then return .none
  if !(obj matches .none) then
    match msg with
    | .none => toStderr "Exception ignored in: "
    | m => toStderr ((← strV m) ++ ": ")
    toStderr (← try reprV obj catch _ => pure "<object repr() failed>")
    toStderr "\n"
  else if !(msg matches .none) then toStderr ((← strV msg) ++ ":\n")
  if !(tb matches .none) then
    try discard <| callKw (← getattr (← importModule "traceback") "print_tb") #[tb] #[("file", ← stdNow "stderr")] |> fun (x : M Value) => do
      toStderr "Traceback (most recent call last):\n"; x
    catch _ => pure ()
  if tp matches .none then return .none
  toStderr (← qualExc tp)
  if !(v matches .none) then
    toStderr ": "
    toStderr (← try strV v catch _ => pure "<exception str() failed>")
  toStderr "\n"
  try discard <| callMeth (← stdNow "stderr") "flush" #[] catch _ => pure ()
  return .none

def displayhook (v : Value) : M Value := do
  if v matches .none then return .none
  modDict builtinsD (·.setStr "_" .none)
  match (← rdDict sysD).getStr? "stdout" with
  | none | some .none => raise "RuntimeError" "lost sys.stdout"
  | some f =>
    let s ← reprV v
    try writeTo f s
    catch e =>
      if !(← isExc e "UnicodeEncodeError") then throw e
      let enc ← strV (← getattr f "encoding")
      let b ← encodeS s enc "backslashreplace"
      match ← tryAttr f "buffer" with
      | some buf => discard <| callMeth buf "write" #[.bytes b]
      | none => writeTo f (← decodeB b enc "strict")
    writeTo f "\n"
  modDict builtinsD (·.setStr "_" v)
  return .none

def breakpointHook (a : Array Value) (kw : Kw) : M Value := do
  let env ← if (← config.get).ignoreEnv then pure none else (IO.getEnv "PYTHONBREAKPOINT" : BaseIO _)
  let env := match env with | none | some "" => "pdb.set_trace" | some s => s
  if env == "0" then return .none
  let parts := env.splitOn "."
  let (m, n) := if parts.length == 1 then ("builtins", env) else (".".intercalate parts.dropLast, parts.getLast!)
  let bad : M Value := do
    issue "RuntimeWarning" s!"Ignoring unimportable $PYTHONBREAKPOINT: \"{env}\""
    return .none
  if m.isEmpty then return ← bad
  let md ← try importModule m
    catch e => if ← isExc e "ImportError" then return ← bad else throw e
  match ← tryAttr md n with
  | some f => callKw f a kw
  | none => bad

def sysExitCode (e : Value) : M UInt32 := do
  match (← tryAttr e "code").getD .none with
  | .none => return 0
  | v => match v.prim with
    | .int n => return (n % 256).toNat.toUInt32
    | .bool b => return if b then 1 else 0
    | _ =>
      toStderr (← strV v)
      toStderr "\n"
      return 1

def sizeOf (v : Value) : M Value := do
  let some f ← lookupMro (typeOf v) "__sizeof__" | typeError s!"Type {← typeName v} doesn't define __sizeof__"
  let r ← call (← bind f v (typeOf v)) #[]
  let some n ← index? r | typeError s!"'{← typeName r}' object cannot be interpreted as an integer"
  if n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "Python int too large to convert to C ssize_t"
  if n < 0 then valueError "__sizeof__() should return >= 0"
  -- header of the objects known to the cyclic collector
  let gc ← match v with
    | .int _ | .float _ | .str _ | .wide _ | .bytes _ | .bytearray _ | .none | .bool _ | .complex .. | .range .. | .ellipsis | .notImpl => pure 0
    | _ => match ← tryAttr (typeOf v) "__flags__" with
      | some (.int f) => pure (if f.toNat &&& 0x4000 != 0 then 16 else 0)
      | _ => pure 16
  -- dict and weak references of an instance, in front of it
  let pre ← match v with
    | .obj c@(.cls r) _ _ => do if (← rdCls r).builtin then pure 0 else if (← dictOffset c) < 0 then pure 16 else if (← weakOffset c) < 0 then pure 16 else pure 0
    | _ => pure 0
  return .int (n + gc + pre)

/-- What the references of C add to those that Lean counts. -/
initialize cRefs : Cell (Value → BaseIO Int) ← mkCell fun _ => pure 0
@[extern c inline "({ lean_object* p_ = lean_ctor_get(lean_array_get_core(#1, #2), 0); (uint32_t)(lean_is_scalar(p_) ? 0 : p_->m_rc < 0 ? -p_->m_rc : p_->m_rc); })"] private opaque contentRefsPrim (a : @& Array Value) (i : USize) : BaseIO UInt32
/-- References to the contents of a `bytes` or a tuple, 0 for a constant of the interpreter. -/
@[noinline] def contentRefs (a : @& Array Value) (i : USize) : BaseIO UInt32 := contentRefsPrim a i

/-- Current frame of every thread (set by the thread module). -/
initialize framesHook : Cell (M (Array (Nat × Frame × Value))) ← mkCell do
  match ← curFrame.get with
  | some f => return #[(0, f, ← curExc.get)]
  | none => return #[]

/-- The same, for the threads of this interpreter only. -/
initialize framesHere : Cell (BaseIO (Array Frame)) ← mkCell do return (← curFrame.get).toArray

/-- `sys.monitoring` (see `Monitor.lean`). -/
def mkMonitoring : BaseIO Value := do
  let f (n sig : String) (g : Array Value → M Value) := fnS "sys.monitoring" n sig g
  let events ← mkU (Dict.ofStrs ([("NO_EVENTS", .int 0)] ++ (List.range Mon.names.size).map fun i => (Mon.names[i]!, Value.int (1 <<< i))))
  let tool (v : Value) : M Nat := do
    let n ← cInt v
    if n < 0 || n > 5 then valueError s!"invalid tool {n} (must be between 0 and 5)"
    return n.toNat
  let used (v : Value) : M Nat := do
    let t ← tool v
    if (← Mon.tools.get)[t]! matches .none then valueError s!"tool {t} is not in use"
    return t
  -- events told with others are left out of the set
  let evs (v : Value) (most : Nat) (what : String) : M Nat := do
    let n ← cInt v
    let bad {α : Type} : M α := valueError s!"invalid {what} set 0x{String.ofList (Nat.toDigits 16 (n % 4294967296).toNat)}"
    if most == 17 && (n < 0 || n ≥ 1 <<< 17) then bad
    let n' := (n % 4294967296).toNat
    if n' &&& 0x18000 != 0 && n' &&& 16 == 0 then valueError "cannot set C_RETURN or C_RAISE events independently"
    let n' := n' &&& (0xFFFFFFFF ^^^ 0x18000)
    if n' ≥ 1 <<< most then bad
    return n'
  let code (v : Value) : M Unit := do if !isCode v then typeError "code must be a code object"
  let d := Dict.ofStrs [("__name__", .lit "sys.monitoring"), ("__doc__", .none), ("__package__", .none), ("__loader__", .none), ("__spec__", .none),
    ("events", Value.obj nsT events .unbound),
    ("DISABLE", Mon.disableV), ("MISSING", Mon.missingV),
    ("DEBUGGER_ID", .int 0), ("COVERAGE_ID", .int 1), ("PROFILER_ID", .int 2), ("OPTIMIZER_ID", .int 5),
    ← f "use_tool_id" "tool_id, name, /" fun a => do
      let t ← tool a[0]!
      if !(a[1]!.prim matches .str _ | .wide _) then valueError "tool name must be a str"
      if !((← Mon.tools.get)[t]! matches .none) then valueError s!"tool {t} is already in use"
      Mon.tools.modify (·.set! t a[1]!)
      return .none,
    ← f "free_tool_id" "tool_id, /" fun a => do let t ← tool a[0]!; Mon.tools.modify (·.set! t .none); return .none,
    ← f "get_tool" "tool_id, /" fun a => do return (← Mon.tools.get)[← tool a[0]!]!,
    ← f "register_callback" "tool_id, event, func, /" fun a => do
      let t ← tool a[0]!
      let e := (← cInt a[1]!) % 4294967296
      let some ev := (List.range 32).find? fun i => e == 1 <<< i | valueError "The callback can only be set for one event at a time"
      if ev ≥ 17 then valueError s!"invalid event {← cInt a[1]!}"
      audit "sys.monitoring.register_callback" #[a[2]!]
      let old := (← Mon.callbacks.get)[(t, ev)]?.getD .none
      Mon.callbacks.modify fun m => if a[2]! matches .none then m.erase (t, ev) else m.insert (t, ev) a[2]!
      return old,
    ← f "get_events" "tool_id, /" fun a => do return .int (← Mon.globals.get)[← tool a[0]!]!,
    ← f "set_events" "tool_id, event_set, /" fun a => do
      let t ← tool a[0]!
      let n ← evs a[1]! 17 "event"
      discard <| used a[0]!
      let before ← Mon.begun
      Mon.setWide t n
      Mon.setWatching ((← frameEval.get) != 0)
      -- code that runs, in any thread, gets the change now; other code when it begins
      for f in ← (← framesHere.get) do
        let mut cur := some f
        repeat
          let some f := cur | break
          if let some o ← Mon.own? f.code.self then Mon.sync f.code.self o
          cur := f.back
      if (← Mon.begun) != before then beginFrames (Mon.since before)
      startTracing
      return .none,
    ← f "get_local_events" "tool_id, code, /" fun a => do
      code a[1]!
      let t ← tool a[0]!
      let some o ← Mon.own? a[1]! | return .int 0
      return .int (← o.get).sets[t]!,
    ← f "set_local_events" "tool_id, code, event_set, /" fun a => do
      code a[1]!
      let t ← tool a[0]!
      let n ← evs a[2]! 10 "local event"
      discard <| used a[0]!
      let before ← Mon.begun
      if ← Mon.setOwn a[1]! t n then beginFrames (Mon.since before)
      startTracing
      return .none,
    ← f "restart_events" "" fun _ => do
      let before ← Mon.begun
      Mon.restart
      beginFrames (Mon.since before)
      startTracing
      return .none,
    ← f "_all_events" "" fun _ => do
      let g ← Mon.globals.get
      let mut d := Dict.empty
      for ev in [0:15] do
        let s := (List.range 6).foldl (fun n t => if g[t]! >>> ev &&& 1 == 0 then n else n ||| (1 <<< t)) 0
        if s != 0 then d := d.setStr Mon.names[ev]! (.int s)
      return .dict (← mkU d)]
  return .module (← mkU d)
where
  nsT : Value := simpleNsT

/-- A package is there when it is installed: programs do not see the replacements of packages unless `LEANPYTHON_REPLACEMENTS` asks for them. -/
def hideReplacements : BaseIO Unit := do
  if !["", "0"].contains ((← IO.getEnv "LEANPYTHON_REPLACEMENTS").getD "") then return
  let gone ← replacements.get
  if gone.isEmpty then return
  let keep (n : String) : Bool := !gone.contains (n.takeWhile (· != '.')).toString
  embedded.modify (·.filter fun n _ => keep n)
  libPackages.modify (·.filter keep)
  replacements.set {}

/-- `sys.prefix` and `sys._base_executable`. -/
def prefixes (cf : Config) : BaseIO (String × String) := do
  let exe ← executable.get
  let venv ← venvOf exe
  let own ← realExecutable.get
  let real := match venv with | some (h, _) => h ++ "/python" | none => own
  let baseExe := match venv with | some (_, b) => b | none => exe
  if cf.bare then return ("", baseExe)
  let prefix_ := match cf.home with
    | some h => (h.splitOn ":").head!
    | none => ((System.FilePath.mk real).parent.bind (·.parent)).map (·.toString) |>.getD "/usr"
  return (prefix_, baseExe)

/-- Fill the namespace of `sys` for a new run. -/
def initSys (path : Array String) : M Unit := do
  let cf ← config.get
  let exe ← executable.get
  let vi ← structSeq versionT 5 #[.int 3, .int 12, .int 16, .lit "final", .int 0]
  let hexv : Value := .int 0x030C10F0
  let (prefix_, baseExe) ← prefixes cf
  let venv ← venvOf exe
  -- the library as an archive comes before its folder, there or not
  let first := (((← IO.getEnv "LEANPYTHON_LIB").getD "").splitOn ":").find? (!·.isEmpty)
  let lib := first.getD (← libRoot.get)
  let found ← foundPlaces.get
  let path := if cf.paths.isSome || found.isSome then path else match path.findIdx? (· == lib) with
    | some i => path.insertIdx! i (prefix_ ++ "/lib/python312.zip")
    | none => path
  let b (x : Bool) : Value := .int (if x then 1 else 0)
  bytesWarn.set (cf.bytesWarning != 0)
  let flags ← structSeq flagsT 18 #[.int cf.debug, b cf.inspect, b cf.interactive, .int cf.optimize, b cf.dontWrite, b cf.noUserSite, b cf.noSite, b cf.ignoreEnv, .int cf.verbose,
    .int cf.bytesWarning, b cf.quiet, b cf.hashRandom, b cf.isolated, .bool cf.devMode, b (← utf8Mode.get), b cf.warnEncoding, .bool cf.safePath, .int cf.intMax]
  let lst (xs : Array String) : BaseIO Value := mkList (xs.map mkText)
  let needLib ← nativeCond.get
  let f (n sig : String) (g : Array Value → M Value) := fnS "sys" n sig g
  let none1 (x : M Unit) : M Value := do x; return .none
  -- `name`: extension modules built for CPython 3.12 load here, and installers choose them by this name; `_leanpython` tells us apart
  let impl := Value.obj simpleNsT (← mkU (Dict.ofStrs [("name", .lit "cpython"), ("_leanpython", mkText Lean.versionString), ("cache_tag", .lit "leanpython-312-3"), ("version", vi), ("hexversion", hexv), ("_multiarch", mkText (plat "x86_64-linux-gnu" "darwin"))])) .unbound
  let excepthook ← f "excepthook" "exctype, value, traceback, /" fun a => do
    if !(a[1]!.prim matches .exc _) then
      toStderr s!"TypeError: print_exception(): Exception expected for value, {← typeName a[1]!} found\n"
      return .none
    if !(a[2]! matches .none) then if let .exc x := a[1]!.prim then if (← rdExc x).tb matches .none then modExc x ({ · with tb := a[2]! })
    let e ← stdNow "stderr"
    if e matches .none then return .none
    untold (showExc a[1]! e)
    return .none
  let display ← f "displayhook" "object, /" fun a => displayhook a[0]!
  let unr ← f "unraisablehook" "unraisable, /" fun a => untold (unraisable a[0]!)
  let brk := ("breakpointhook", ← fnV "breakpointhook" breakpointHook (owner := .lit "sys"))
  let trace (cell : Cell Value) (n : String) := f n "function, /" fun a => do
    audit s!"sys.{if n.endsWith "trace" || n == "_settraceallthreads" then "settrace" else "setprofile"}" #[]
    cell.set a[0]!
    if n.endsWith "trace" || n == "_settraceallthreads" then opcodesOn.set (← opcodesSet.get)
    if n.endsWith "threads" then (← allThreadsHook.get) (n == "_settraceallthreads") a[0]!
    if n == "settrace" then
      traceAll.set false
      syncLines
    startTracing
    return .none
  -- the library may be read from the disk
  let own ← libRoot.get
  let dirs := ((← IO.getEnv "LEANPYTHON_LIB").getD "").splitOn ":"
  let stdlib := (← dirs.filterM fun (d : String) => (System.FilePath.mk d / "os.py").pathExists).head?.getD (← libRoot.get)
  startDirs.set (if dirs != [""] then ((dirs.filter (!·.isEmpty)).map mkText).toArray else #[mkText own])
  let here : Places := found.getD <|
    let or_ (a b : String) : String := if a.isEmpty then b else a
    let prefix_ := or_ cf.gave.prefix_ prefix_
    let execPrefix := or_ cf.gave.execPrefix prefix_
    { paths := path, stdlib := if cf.bare then "" else stdlib, exe, baseExe := or_ cf.gave.baseExe baseExe, prefix_, execPrefix
      basePrefix := or_ cf.gave.basePrefix prefix_, baseExecPrefix := or_ cf.gave.baseExecPrefix execPrefix }
  firstPlaces.set here
  places.set here
  frozenOff.set cf.noFrozen
  if dirs != [""] then
    let dirs := dirs.filterMap fun d => if d.isEmpty then none else some (d ++ "/")
    devLib.set (some (!cf.dontWrite, dirs))
    Compile.libDirs.set dirs
  if cf.xopts.any (·.1 == "adaptive") || (!cf.ignoreEnv && !((← IO.getEnv "LEANPYTHON_ADAPTIVE").getD "").isEmpty) then Compile.observing.set 3
  let d := Dict.ofStrs [
    ("__name__", mkText (← newText "sys")), ("__doc__", docOf "sys"),
    ("__package__", .lit ""), ("__loader__", .none), ("__spec__", .none),
    ("modules", .dict sysModules), ("path", ← lst path), ("argv", ← lst cf.argv), ("orig_argv", ← lst cf.origArgv),
    ("version", mkText versionText), ("version_info", vi), ("hexversion", hexv), ("api_version", .int 1013),
    ("implementation", impl), ("flags", flags), ("maxsize", .int 0x7FFFFFFFFFFFFFFF), ("maxunicode", .int 0x10FFFF), ("byteorder", .lit "little"), ("platform", mkText platformText),
    ("executable", mkText exe), ("_base_executable", mkText here.baseExe), ("prefix", mkText here.prefix_), ("base_prefix", mkText here.basePrefix), ("exec_prefix", mkText here.execPrefix),
    ("base_exec_prefix", mkText here.baseExecPrefix),
    ("platlibdir", mkText cf.platlib), ("_stdlib_dir", if cf.bare then .none else mkText here.stdlib), ("_home", match venv with | some (h, _) => mkText h | none => .none), ("_framework", .lit ""), ("abiflags", .lit ""), ("float_repr_style", .lit "short"),
    ("copyright", mkText copyrightText),
    ("_git", .tuple #[.lit "LeanPython", .lit "", .lit ""]),
    -- no `.pyc` files while one works on the library
    ("dont_write_bytecode", .bool (cf.dontWrite || dirs != [""])), ("pycache_prefix", match cf.pycachePrefix with | some p => mkText p | none => .none),
    ("warnoptions", ← lst cf.warnopts), ("_xoptions", ← mkDict (xOptions cf.xopts)),
    ("stdlib_module_names", .fset (← mkU (← stdlibNames.foldlM (fun s n => setAdd s (mkText n)) PSet.empty))),
    -- `native?` adds those that need a library of the system
    ("builtin_module_names", .tuple ((((← natives.get).toArray.map (·.1)).filter (!needLib.contains ·) ++ #["builtins", "sys"]).qsort (· < ·) |>.map mkText)),
    -- 1.7976931348623157e308, 2.2250738585072014e-308 and 2.220446049250313e-16: Lean makes a number from such a text at each start, in 700,000 instructions
    ("float_info", ← structSeq floatInfoT 11 #[.float (Float.ofBits 0x7FEFFFFFFFFFFFFF), .int 1024, .int 308, .float (Float.ofBits 0x0010000000000000), .int (-1021), .int (-307), .int 15, .int 53, .float (Float.ofBits 0x3CB0000000000000), .int 2, .int 1]),
    ("int_info", ← structSeq intInfoT 4 #[.int 30, .int 4, .int 4300, .int 640]),
    ("hash_info", ← structSeq hashInfoT 9 #[.int 64, .int 2305843009213693951, .int 314159, .int 0, .int 1000003, .lit "siphash13", .int 64, .int 128, .int 0]),
    ("thread_info", ← structSeq threadInfoT 3 #[.lit "pthread", mkText (Ffi.plat "semaphore" "mutex+cond"), match threadsPrim () with | "" => .none | s => mkText s]),
    excepthook, ("__excepthook__", excepthook.2), display, ("__displayhook__", display.2), unr, ("__unraisablehook__", unr.2), brk, ("__breakpointhook__", brk.2),
    ("monitoring", ← mkMonitoring),
    ← f "exit" "status=, /" fun a => do throw (← mkExc (excT "SystemExit") (match a[0]! with | .unbound => #[] | v => match v.prim with | .tuple t => t | _ => #[v])),
    ← f "getrecursionlimit" "" fun _ => return .int (← recLimit.get),
    ← f "setrecursionlimit" "limit, /" fun a => do
      let n ← cInt a[0]!
      if n < 1 then valueError "recursion limit must be greater or equal than 1"
      let d ← depth.get
      if d ≥ n.toNat then raise "RecursionError" s!"cannot set the recursion limit to {n} at the recursion depth {d}: the limit is too low"
      recLimit.set n.toNat
      return .none,
    ← f "intern" "string, /" fun a => do
      if !(a[0]!.prim matches .str _ | .wide _) then typeError s!"intern() argument must be str, not {← typeName a[0]!}"
      let some s := a[0]!.text? | typeError s!"can't intern {← typeName a[0]!}"
      return mkText (interned s),
    ← f "getsizeof" "object, default=" fun a => do
      try sizeOf a[0]! catch e => if !(a[1]! matches .unbound) && (← isExc e "TypeError") then return a[1]! else throw e,
    ← f "getrefcount" "object, /" fun a => do
      let u : Option U := match a[0]! with
        | .obj _ d _ => some d
        | .list r | .dict r | .set r | .fset r | .module r | .func r | .cls r | .bytearray r | .gen _ r | .iter _ r => some r
        | _ => none
      match u with
      | some u =>
        let n := (← elemRefs #[u] 0).toUInt32.toInt32.toInt
        -- not counted: it lives as long as the program
        if n ≤ 0 then return .int 0xFFFFFFFF
        -- what will call `__del__` refers to the object too
        let own ← match a[0]! with | .obj _ _ (.owned g _) => pure (if ← g.owns then 1 else 0) | _ => pure 0
        return .int ((← valueRefs a 0).toNat + (n - 2 - own) + (← (← cRefs.get) a[0]!))
      | none =>
        let k ← valueRefs a 0
        let single := match a[0]! with | .str s | .wide s => oneText s | .bytes b => b.size ≤ 1 | .tuple t => t.isEmpty | _ => false
        if single then return .int 0xFFFFFFFF
        if a[0]! matches .bytes _ | .tuple _ | .str _ | .wide _ then
          -- one object of Python may be several values here, which share its contents
          let n ← contentRefs a 0
          if n != 0 && k != 0 && k < 0x7FFFFFFF then return .int (k.toNat + n.toNat - 1 + (← (← cRefs.get) a[0]!))
        else
          let own := match a[0]! with | .int n => !oneInt n | .float _ | .complex .. | .range .. | .slice .. => true | _ => false
          if own && k != 0 && k < 0x7FFFFFFF then return .int (k.toNat + (← (← cRefs.get) a[0]!))
        return .int 0xFFFFFFFF,
    ← f "exc_info" "" fun _ => do
      match ← curExc.get with
      | .none => return .tuple #[.none, .none, .none]
      | e => return .tuple #[typeOf e, e, (← tryAttr e "__traceback__").getD .none],
    ← f "exception" "" fun _ => curExc.get,
    ← trace traceFn "settrace", ← f "gettrace" "" fun _ => traceFn.get,
    ← trace profFn "setprofile", ← f "getprofile" "" fun _ => profFn.get,
    ← trace traceFn "_settraceallthreads", ← trace profFn "_setprofileallthreads",
    ← f "call_tracing" "func, args, /" fun a => do
      let .tuple t := a[1]!.prim | typeError s!"call_tracing() argument 2 must be tuple, not {← typeName a[1]!}"
      let old ← tracedFrame.get
      let back : BaseIO Unit := do
        tracedFrame.set old
        if old.isSome then tracing.set false
      tracedFrame.set none
      startTracing
      try let r ← call a[0]! t; back; return r
      catch e => back; throw e,
    ← f "_getframe" "depth=, /" fun a => do
      let some f ← frameAt (← optInt a[0]! 0).toNat | valueError "call stack is not deep enough"
      let o ← frameObj f
      audit "sys._getframe" #[o]
      return o,
    ← f "_getframemodulename" "depth=" fun a => do
      audit "sys._getframemodulename" #[.int (← optInt a[0]! 0)]
      let some f ← frameAt (← optInt a[0]! 0).toNat | return .none
      return ((← rdDict f.globals).getStr? "__name__").getD .none,
    ← f "_current_frames" "" fun _ => do
      audit "sys._current_frames" #[]
      let mut d := Dict.empty
      for (i, f, _) in ← (← framesHook.get) do d ← dictSet d (.int i) (← frameObj f)
      return ← mkDict d,
    ← f "_current_exceptions" "" fun _ => do
      audit "sys._current_exceptions" #[]
      let mut d := Dict.empty
      for (i, _, e) in ← (← framesHook.get) do d ← dictSet d (.int i) e
      return ← mkDict d,
    ← f "getdefaultencoding" "" fun _ => return .lit "utf-8",
    ← f "getfilesystemencoding" "" fun _ => return mkText (← fsEnc),
    ← f "getfilesystemencodeerrors" "" fun _ => return .lit "surrogateescape",
    ← f "get_int_max_str_digits" "" fun _ => return .int (← maxDigits.get),
    ← f "set_int_max_str_digits" "maxdigits" fun a => do
      let n ← cInt a[0]!
      if n != 0 && n < 640 then valueError "maxdigits must be 0 or larger than 640"
      maxDigits.set n.toNat
      return .none,
    ← f "is_finalizing" "" fun _ => return .bool (← finalizing.get),
    ← f "getswitchinterval" "" fun _ => return .float (← switchInterval.get),
    ← f "setswitchinterval" "interval, /" fun a => do
      let x ← toFloat a[0]!
      if !(x > 0) then valueError "switch interval must be strictly positive"
      switchInterval.set x
      (← switchHook.get)
      return .none,
    ← f "getdlopenflags" "" fun _ => return .int (← dlFlags.get), ← f "setdlopenflags" "flags, /" fun a => do none1 (dlFlags.set (← cInt a[0]!)),
    ← f "addaudithook" "hook" fun a => do
      try audit "sys.addaudithook" #[]
      catch e => if ← isExc e "Exception" then return .none else throw e
      auditHooks.modify (·.push a[0]!)
      audited.set true
      return .none,
    ("audit", ← fnV "audit" (owner := .lit "sys") fun a kw => do
      if !kw.isEmpty then typeError "sys.audit() takes no keyword arguments"
      if a.isEmpty then typeError "audit expected at least 1 argument, got 0"
      let some e := a[0]!.prim.text? | typeError s!"expected str for argument 'event', not {← typeName a[0]!}"
      audit e (a.extract 1 a.size)
      return .none),
    ← f "get_asyncgen_hooks" "" fun _ => do let (x, y) ← agenHooks.get; structSeq agenHooksT 2 #[x, y],
    ← f "set_asyncgen_hooks" "firstiter=, finalizer=" fun a => do
      for (v, n) in [(a[0]!, "firstiter"), (a[1]!, "finalizer")] do
        if !(v matches .none | .unbound) && !(← isCallable v) then typeError s!"callable {n} expected, got {← typeName v}"
      if !(a[1]! matches .unbound) then audit "sys.set_asyncgen_hook_finalizer" #[]
      if !(a[0]! matches .unbound) then audit "sys.set_asyncgen_hook_firstiter" #[]
      let (x, y) ← agenHooks.get
      agenHooks.set (dUnb a[0]! x, dUnb a[1]! y)
      return .none,
    ← f "get_coroutine_origin_tracking_depth" "" fun _ => return .int (← originDepth.get),
    ← f "set_coroutine_origin_tracking_depth" "depth" fun a => do
      let n ← cInt a[0]!
      if n < 0 then valueError "depth must be >= 0"
      originDepth.set n.toNat
      return .none,
    ← f "getallocatedblocks" "" fun _ => return .int (← usedBlocks).toNat,
    ← f "getunicodeinternedsize" "*, _only_immortal=" fun _ => return .int 0,
    ← f "_clear_type_cache" "" fun _ => return .none,
    ← f "_debugmallocstats" "" fun _ => do
      -- there are no lists of free objects, and what CPython says about pymalloc it does not say with another allocator
      let line (what : String) (size : Nat) : String :=
        let s := s!"0 free {what}s * {size} bytes each"
        "".pushn ' ' (48 - s.length) ++ s ++ " =                    0\n"
      let tuples := (List.range 20).map fun i => line s!"{i + 1}-sized PyTupleObject" (32 + 8 * i)
      discard <| ((do (← IO.getStderr).putStr (line "PyDictObject" 48 ++ line "PyFloatObject" 24 ++ line "PyListObject" 40 ++ String.join tuples)) : IO Unit).toBaseIO
      return .none,
    ← f "activate_stack_trampoline" "backend, /" fun _ => valueError "perf trampoline not available",
    ← f "deactivate_stack_trampoline" "" fun _ => return .none,
    ← f "is_stack_trampoline_active" "" fun _ => return .bool false]
  modDict sysD fun _ => d
  modDict sysModules (·.setStr "sys" (.module sysD))
  recLimit.set 1000
  maxDigits.set cf.intMax
  optLevel.set cf.optimize

/-- The three standard streams. -/
def initStreams : M Unit := do
  let cf ← config.get
  for (n, fd) in [("stdin", 0), ("stdout", 1), ("stderr", 2)] do
    let s ← try stdStream fd cf.ioEnc (if fd == 2 then "backslashreplace" else cf.ioErrors) cf.unbuffered
      catch e =>
        io (IO.eprint s!"Fatal Python error: init_stdio_encoding: failed to get the Python codec name of the stdio encoding\nPython runtime state: core initialized\n{← typeName e}: {← strV e}\n")
        io (IO.Process.exit 1)
    modDict sysD fun d => (d.setStr n s).setStr ("__" ++ n ++ "__") s

initialize
  stdWrite.set fun f s => do
    if !isCls (typeOf f) textIOT then return false
    if !s.isEmpty then textWrite f s
    return true

end LeanPython.VM
