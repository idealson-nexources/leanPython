/- C API: starting and ending the interpreter from a program written in C (`Python/pylifecycle.c`, `Python/initconfig.c`,
`Modules/main.c`), exported by the shared library `libpython3.12.so`. -/
import LeanPython.Interpreter.Cli
import LeanPython.Interpreter.ConfigPlaces
set_option autoImplicit false

namespace LeanPython.Embed
open LeanPython.VM LeanPython.VM.Capi LeanPython.Interpreter
open Ffi (peek peek32 poke32)

-- ============================================================
-- PyStatus: { int type; const char *func; const char *err_msg; int exitcode }, returned at the address given first
-- ============================================================

/-- Texts of statuses, which live for ever. -/
initialize texts : Cell (Std.HashMap String USize) ← mkCell {}
private def text (s : String) : BaseIO USize := do
  if let some p := (← texts.get)[s]? then return p
  let p ← cdup s
  texts.modify (·.insert s p)
  return p
private def setStatus (st : USize) (type : UInt32) (f msg : USize) (code : UInt32) : BaseIO USize := do
  poke st type.toUSize
  poke (st + 8) f
  poke (st + 16) msg
  poke (st + 24) code.toUSize
  return st
private def ok (st : USize) : BaseIO USize := setStatus st 0 0 0 0
private def exits (st : USize) (code : UInt32) : BaseIO USize := setStatus st 2 0 0 code
private def errs (st : USize) (f msg : String) : BaseIO USize := do setStatus st 1 (← text f) (← text msg) 0

private def die (type func msg code : USize) : BaseIO Unit := do
  if type.toUInt32 == 1 then
    let f ← if func == 0 then pure "" else do pure ((← cstr func) ++ ": ")
    discard <| (IO.eprint s!"Fatal Python error: {f}{← if msg == 0 then pure "<message not set>" else cstr msg}\nPython runtime state: {if ← running.get then "initialized" else "core initialized"}\n").toBaseIO
  discard <| Ffi.c? "exit" #[.i (if type.toUInt32 == 1 then 1 else code.toUInt32.toNat)]
@[export PyLean_on_Py_ExitStatusException] def exitStatus (p _b _c _d _e _f type func msg code : USize) : BaseIO Unit := do
  die (← ofStruct p type 0) (← ofStruct p func 1) (← ofStruct p msg 2) (← ofStruct p code 3)

-- ============================================================
-- Wide strings and lists of them: { Py_ssize_t length; wchar_t **items }
-- ============================================================

private def wideOpt (p : USize) : BaseIO (Option String) := do if p == 0 then return none else return some (← wideAt p)
private def listAt (l : USize) : BaseIO (Array String) := do
  let items ← peek (l + 8)
  let mut out := #[]
  for i in [0:(← peek l).toNat] do out := out.push (← wideAt (← peek (items + i.toUSize * 8)))
  return out
/- Lists made and freed on the memory of C alone: C may ask for it before Lean has started. -/
private partial def freeEach (items n : USize) : BaseIO Unit := do
  if n != 0 then
    cfree (← peek (items + (n - 1) * 8))
    freeEach items (n - 1)
private def listClear (l : USize) : BaseIO Unit := do
  let items ← peek (l + 8)
  freeEach items (← peek l)
  cfree items
  poke l 0
  poke (l + 8) 0
private partial def copyEach (dst src i n : USize) (wide : Bool) : BaseIO Unit := do
  if i < n then
    let s ← peek (src + i * 8)
    poke (dst + i * 8) (← if wide then rawWcsdup s else decodeLocale s 0)
    copyEach dst src (i + 1) n wide
/-- The list becomes a copy of `n` texts, of wide characters or of bytes. -/
private def listCopy (l n src : USize) (wide : Bool) : BaseIO Unit := do
  if n == 0 then listClear l else
    let items ← rawMalloc (n * 8)
    copyEach items src 0 n wide
    listClear l
    poke (l + 8) items
    poke l n
private def listSet (l : USize) (a : Array String) : BaseIO Unit := do
  listClear l
  if a.isEmpty then return
  let items ← rawMalloc (a.size * 8).toUSize
  for h : i in [0:a.size] do poke (items + i.toUSize * 8) (← wideDup a[i])
  poke l a.size.toUSize
  poke (l + 8) items
/-- A copy of `item` at the place `i`, or at the end. -/
private def listPut (l i item : USize) : BaseIO Unit := do
  let (n, old) := (← peek l, ← peek (l + 8))
  let i := if i < n then i else n
  let items ← rawMalloc ((n + 1) * 8)
  memcpy items old (i * 8)
  poke (items + i * 8) (← rawWcsdup item)
  memcpy (items + (i + 1) * 8) (old + i * 8) ((n - i) * 8)
  cfree old
  poke (l + 8) items
  poke l (n + 1)
@[export PyLean_st_PyWideStringList_Insert] def listInsert (st l index item : USize) : BaseIO USize := do
  if index >>> 63 != 0 then
    startLean
    return ← errs st "PyWideStringList_Insert" "PyWideStringList_Insert index must be >= 0"
  listPut l index item
  ok st
@[export PyLean_st_PyWideStringList_Append] def listAppend (st l item : USize) : BaseIO USize := do
  listPut l (0 - 1) item
  ok st

-- ============================================================
-- PyConfig
-- ============================================================

private def off (f : String) : USize := layout.1[f]!
private def int (p : USize) (f : String) : BaseIO Int := return Ffi.int32 (Ffi.toI (← peek32 (p + off f)).toUSize)
private def setInt (p : USize) (f : String) (n : Int) : BaseIO Unit := poke32 (p + off f) (Ffi.usz n).toUInt32
private def setInts (p : USize) (l : List (String × Int)) : BaseIO Unit := for (f, n) in l do setInt p f n
private def str (p : USize) (f : String) : BaseIO (Option String) := do wideOpt (← peek (p + off f))
private def flag (n : String) : BaseIO Int := do
  let some p ← Ffi.sym? n | return 0
  return Ffi.int32 (Ffi.toI (← peek32 p).toUSize)
private def setFlag (n : String) (x : Bool) : BaseIO Unit := do if let some p ← Ffi.sym? n then poke32 p (if x then 1 else 0)
private def setStr (p : USize) (f : String) (s : Option String) : BaseIO Unit := do
  cfree (← peek (p + off f))
  poke (p + off f) (← match s with | some s => wideDup s | none => pure 0)

@[export PyLean_PyConfig_InitCompatConfig] def initCompat (p : USize) : BaseIO Unit := do
  zero p size%
  ints% p "_config_init install_signal_handlers _install_importlib _init_main use_frozen_modules code_debug_ranges" 1
  ints% p "isolated use_environment dev_mode use_hash_seed faulthandler tracemalloc perf_profiling site_import bytes_warning inspect interactive optimization_level parser_debug write_bytecode verbose quiet user_site_directory buffered_stdio pathconfig_warnings int_max_str_digits" 0xFFFFFFFF
private def initDefaults (p : USize) : BaseIO Unit := do
  initCompat p
  ints% p "isolated bytes_warning inspect interactive optimization_level parser_debug verbose quiet" 0
  ints% p "use_environment site_import write_bytecode user_site_directory buffered_stdio pathconfig_warnings" 1
@[export PyConfig_InitPythonConfig] def initPython (p : USize) : BaseIO Unit := do
  initDefaults p
  ints% p "_config_init" 2
  ints% p "configure_c_stdio parse_argv" 1
@[export PyConfig_InitIsolatedConfig] def initIsolated (p : USize) : BaseIO Unit := do
  initDefaults p
  ints% p "_config_init" 3
  ints% p "isolated safe_path" 1
  ints% p "use_environment user_site_directory dev_mode install_signal_handlers use_hash_seed faulthandler tracemalloc perf_profiling pathconfig_warnings" 0
  ints% p "int_max_str_digits" 4300
/-- Write the fields of a table, except these. -/
private def writeTable (p : USize) (t : CfgTable) (skip : List String := []) : BaseIO Unit := do
  for (f, v) in t do
    if skip.contains f then continue
    match v with
    | .int n => if f == "hash_seed" then poke (p + off f) (Ffi.usz n) else setInt p f n
    | .str v => setStr p f v
    | .list l => listSet (p + off f) l
/-- All its fields. -/
private def readStruct (p : USize) : BaseIO CfgTable :=
  configFields.mapM fun (f, kind) => do
    let v ← match kind with
      | .nat | .int => do pure (CfgVal.int (← int p f))
      | .ulong => do pure (.int (← peek (p + off f)).toNat)
      | .text | .opt => do pure (.str (← str p f))
      | .list => do pure (.list (← listAt (p + off f)))
    return (f, v)
/-- The settings in use. -/
@[export PyLean_PyInterpreterState_GetConfigCopy] def getConfigCopy (p : USize) : BaseIO UInt32 :=
  return (← api (0 - 1) do writeTable p (← configTable); return 0).toUInt32
@[export PyLean_PyInterpreterState_SetConfig] def setConfig (p : USize) : BaseIO UInt32 :=
  return (← api (0 - 1) do setTable (← readStruct p); return 0).toUInt32

@[export PyLean_PyConfig_AsDict] def configAsDict (p : USize) : BaseIO USize := obj do ofTable (← readStruct p)
@[export PyLean_PyConfig_FromDict] def configFromDict (p d : USize) : BaseIO UInt32 :=
  return (← api (0 - 1) do writeTable p (← readTable (← fromC d)); return 0).toUInt32
@[export PyLean_Py_GetConfigsAsDict] def configsAsDict : BaseIO USize := obj configsDict
@[export PyLean_PyPathConfig_ClearGlobal] def pathConfigClear : BaseIO Unit := clearPlaces

private def dropText (at_ : USize) : BaseIO Unit := do
  cfree (← peek at_)
  poke at_ 0
@[export PyConfig_Clear] def configClear (p : USize) : BaseIO Unit := do
  words% p dropText
  lists% p listClear
  ints% p "module_search_paths_set" 0

@[export PyLean_st_PyConfig_SetString] def configSetString (st _config place s : USize) : BaseIO USize := do
  cfree (← peek place)
  poke place (← if s == 0 then pure 0 else rawWcsdup s)
  ok st
@[export PyLean_st_PyConfig_SetBytesString] def configSetBytes (st _config place s : USize) : BaseIO USize := do
  cfree (← peek place)
  poke place (← if s == 0 then pure 0 else decodeLocale s 0)
  ok st
private def textsAt (n : USize) (items : USize) (wide : Bool) : BaseIO (Array String) := do
  let mut out := #[]
  for i in [0:n.toNat] do
    let p ← peek (items + i.toUSize * 8)
    out := out.push (← if wide then wideAt p else cstr p)
  return out
private def small (n : USize) : USize := n.toUInt32.toUSize
@[export PyLean_st_PyConfig_SetArgv] def configSetArgv (st config argc argv : USize) : BaseIO USize := do
  listCopy (config + at% "argv") (small argc) argv true
  ok st
@[export PyLean_st_PyConfig_SetBytesArgv] def configSetBytesArgv (st config argc argv : USize) : BaseIO USize := do
  listCopy (config + at% "argv") (small argc) argv false
  ok st
@[export PyLean_st_PyConfig_SetWideStringList] def configSetList (st _config list n items : USize) : BaseIO USize := do
  listCopy list n items true
  ok st

-- ============================================================
-- PyPreConfig: ten integers
-- ============================================================

private def preInit (p : USize) (kind parse isolated env locale coerce warn utf8 dev : UInt32) : BaseIO Unit := do
  poke32 (p + pre% "_config_init") kind
  poke32 (p + pre% "parse_argv") parse
  poke32 (p + pre% "isolated") isolated
  poke32 (p + pre% "use_environment") env
  poke32 (p + pre% "configure_locale") locale
  poke32 (p + pre% "coerce_c_locale") coerce
  poke32 (p + pre% "coerce_c_locale_warn") warn
  poke32 (p + pre% "utf8_mode") utf8
  poke32 (p + pre% "dev_mode") dev
  poke32 (p + pre% "allocator") 0
@[export PyLean_PyPreConfig_InitCompatConfig] def preCompat (p : USize) : BaseIO Unit := preInit p 1 0 0xFFFFFFFF 0xFFFFFFFF 1 0 0 0 0xFFFFFFFF
@[export PyPreConfig_InitPythonConfig] def prePython (p : USize) : BaseIO Unit := preInit p 2 1 0 1 1 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF
@[export PyPreConfig_InitIsolatedConfig] def preIsolated (p : USize) : BaseIO Unit := preInit p 3 0 1 0 0 0 0 0 0

-- ============================================================
-- What was asked before the start
-- ============================================================

/-- `Py_SetProgramName`, `Py_SetPythonHome`, `Py_SetPath` and the first settings. -/
initialize early : Cell Config ← mkCell { embedded := true }
def setProgramName (w : USize) : BaseIO Unit := do
  let n ← wideOpt w
  early.modify ({ · with programName := n.filter (!·.isEmpty) })
  -- `Py_GetProgramName` gives it at once
  config.modify ({ · with programName := n.filter (!·.isEmpty) })
def setProgramFull (w : USize) : BaseIO Unit := do
  let n ← wideOpt w
  early.modify ({ · with exe := n.filter (!·.isEmpty) })
def setHome (w : USize) : BaseIO Unit := do
  let n ← wideOpt w
  early.modify ({ · with home := n.filter (!·.isEmpty) })
  config.modify ({ · with home := n.filter (!·.isEmpty) })
def setPath (w : USize) : BaseIO Unit := do
  let n ← wideOpt w
  match n with
  | some s => early.modify ({ · with paths := some (s.splitOn ":").toArray, bare := true, gave := {} })
  -- all that was given is forgotten (`_PyPathConfig_ClearGlobal`)
  | none => early.modify ({ · with paths := none, bare := false, gave := {}, programName := none, home := none, exe := none, isBuild := 0 })
def setStreams (enc errors : USize) : BaseIO UInt32 := do
  if ← running.get then return 0xFFFFFFFF
  let opt (p : USize) : BaseIO (Option String) := do if p == 0 then return none else return some (← cstr p)
  let (enc, errors) := (← opt enc, ← opt errors)
  early.modify fun c => { c with
    ioEnc := enc.getD c.ioEnc, ioErrors := errors.getD c.ioErrors
    given := c.given ++ (if enc.isSome then ["stdio_encoding"] else []) ++ (if errors.isSome then ["stdio_errors"] else []) }
  return 0
/-- `PyPreConfig` was read, once for each start. -/
initialize preDone : Cell Bool ← mkCell false
private def preRead (p : USize) : BaseIO Unit := do
  if ← preDone.get then return
  preDone.set true
  let at_ (f : String) : BaseIO Int := return Ffi.int32 (Ffi.toI (← peek32 (p + (preFields.idxOf f).toUSize * 4)).toUSize)
  let kind ← at_ "_config_init"
  let compat := kind == 1
  -- the functions without a configuration look at the variables of C
  let isolated ← at_ "isolated"
  let isolated ← if compat && isolated < 0 then flag "Py_IsolatedFlag" else pure isolated
  let env ← at_ "use_environment"
  let env ← if compat && env < 0 then pure (if (← flag "Py_IgnoreEnvironmentFlag") != 0 then 0 else 1) else pure env
  let utf8 ← if compat && (← flag "Py_UTF8Mode") > 0 then pure 1 else at_ "utf8_mode"
  let values := ((← at_ "parse_argv"), (← at_ "configure_locale"), (← at_ "coerce_c_locale"), (← at_ "coerce_c_locale_warn"), (← at_ "dev_mode"), (← at_ "allocator"))
  let (parse, locale, coerce, warn, dev, allocator) := values
  -- the functions without a configuration find there what was settled first
  setFlag "Py_IsolatedFlag" (isolated > 0)
  setFlag "Py_IgnoreEnvironmentFlag" (isolated > 0 || env == 0)
  early.modify fun c => { c with
    preApi := kind.toNat, preParse := parse > 0, setLocale := locale != 0, mayCoerce := coerce != 0, coerceWarn := warn > 0 && locale != 0, allocator := allocator.toNat
    utf8 := if utf8 > 0 then some true else if utf8 == 0 then some false else none
    isolated := isolated > 0, ignoreEnv := isolated > 0 || env == 0, devMode := dev > 0 }
  -- what is only settled later stays as it was given
  Capi.writePre (preFields.zip ([kind, parse, isolated, if isolated > 0 then 0 else env, locale, coerce, warn, utf8, dev, allocator].map .int))
/-- The same from a `PyConfig`, when nothing was asked before. -/
private def preFrom (config : USize) : BaseIO Unit := do
  if ← preDone.get then return
  let p ← calloc 40
  match ← int config "_config_init" with
  | 1 => preCompat p
  | 3 => preIsolated p
  | _ => prePython p
  for f in ["parse_argv", "isolated", "use_environment", "dev_mode"] do
    let n ← int config f
    if n != -1 then poke32 (p + (preFields.idxOf f).toUSize * 4) (Ffi.usz n).toUInt32
  preRead p
  cfree p
def preInitialize (st p : USize) : BaseIO USize := do
  if p == 0 then return ← errs st "_Py_PreInitializeFromPyArgv" "preinitialization config is NULL"
  preRead p; ok st

@[extern c inline "({ extern int Py_IsolatedFlag, Py_IgnoreEnvironmentFlag, Py_UTF8Mode; int* v_ = #1 == 0 ? &Py_IsolatedFlag : #1 == 1 ? &Py_IgnoreEnvironmentFlag : &Py_UTF8Mode; uint32_t o_ = *v_; if (#2 != 0xFFFFFFFF) *v_ = (int)#2; o_; })"]
private opaque earlyFlagPrim (which : UInt8) (v : UInt32) : BaseIO UInt32
/-- `Py_IsolatedFlag` (0), `Py_IgnoreEnvironmentFlag` (1), `Py_UTF8Mode` (2), which becomes `v` unless this is -1. -/
@[noinline] private def earlyFlag (which : UInt8) (v : UInt32 := 0xFFFFFFFF) : BaseIO UInt32 := earlyFlagPrim which v
@[extern c inline "({ static uint8_t once_; uint8_t r_ = once_; once_ = 1; r_; })"] private opaque askedPrim (u : UInt8) : BaseIO Bool
@[noinline] private def asked : BaseIO Bool := askedPrim 0
private def isSet (n : UInt32) : Bool := n != 0 && n < 0x80000000
/-- `Py_PreInitialize` before Lean has started: what depends on the variables of C is settled now, and these are set (`preRead` finds them so); the rest is for the start. -/
private def preLater (st p : USize) : BaseIO USize := do
  if p == 0 then
    startLean
    return ← preInitialize st p
  if !(← asked) then
    let q ← rawMalloc 40
    memcpy q p 40
    if (← peek32 (q + pre% "_config_init")) == 1 then
      if (← peek32 (q + pre% "isolated")) >>> 31 != 0 then poke32 (q + pre% "isolated") (← earlyFlag 0)
      if (← peek32 (q + pre% "use_environment")) >>> 31 != 0 then poke32 (q + pre% "use_environment") (if (← earlyFlag 1) != 0 then 0 else 1)
      if isSet (← earlyFlag 2) then poke32 (q + pre% "utf8_mode") 1
    let isolated := isSet (← peek32 (q + pre% "isolated"))
    if isolated then poke32 (q + pre% "use_environment") 0
    -- code compiled with CPython's internal headers looks there at once
    memcpy (← preconfigP) q 40
    discard <| earlyFlag 0 (if isolated then 1 else 0)
    discard <| earlyFlag 1 (if (← peek32 (q + pre% "use_environment")) == 0 then 1 else 0)
    discard <| later 1 q
  ok st
@[export PyLean_st_Py_PreInitialize] def preInitializeC (st p : USize) : BaseIO USize := do if ← unstarted then preLater st p else preInitialize st p
@[export PyLean_st_Py_PreInitializeFromBytesArgs] def preInitializeBytes (st p _argc _argv : USize) : BaseIO USize := preInitializeC st p
@[export PyLean_st_Py_PreInitializeFromArgs] def preInitializeArgs (st p _argc _argv : USize) : BaseIO USize := preInitializeC st p

private def copied (s : USize) : BaseIO USize := do if s == 0 then return 0 else rawWcsdup s
@[export Py_SetProgramName] def setProgramNameC (w : USize) : BaseIO Unit := do if ← unstarted then discard <| later 2 (← copied w) else setProgramName w
@[export PyLean_Py_SetProgramFullPath] def setProgramFullC (w : USize) : BaseIO Unit := do if ← unstarted then discard <| later 3 (← copied w) else setProgramFull w
@[export Py_SetPythonHome] def setHomeC (w : USize) : BaseIO Unit := do if ← unstarted then discard <| later 4 (← copied w) else setHome w
@[export Py_SetPath] def setPathC (w : USize) : BaseIO Unit := do if ← unstarted then discard <| later 5 (← copied w) else setPath w
@[export Py_SetStandardStreamEncoding] def setStreamsC (enc errors : USize) : BaseIO UInt32 := do
  if ← unstarted then
    let enc ← if enc == 0 then pure 0 else rawStrdup enc
    discard <| later 6 enc (← if errors == 0 then pure 0 else rawStrdup errors)
    return 0
  setStreams enc errors
/-- Do what was asked before Lean started (`later`). The copies made for it are not given back. -/
def replay : BaseIO Unit := do
  let mut i := 0
  while (← later 0 i 0) != 0 do
    let (a, b) := (← later 0 i 1, ← later 0 i 2)
    match (← later 0 i 0).toNat with
    | 1 => discard <| preInitialize (← calloc 32) a
    | 2 => setProgramName a
    | 3 => setProgramFull a
    | 4 => setHome a
    | 5 => setPath a
    | 6 => discard <| setStreams a b
    | 7 => sysAddWarn a
    | 8 => sysAddX a
    | 9 => sysResetWarn
    | 10 => discard <| sysAddAuditHook a b
    | 11 => discard <| importInittab a b
    | _ => allocatorsChanged
    i := i + 1

/-- The seed of the hashes for a start with this `PyConfig`, as `config_init_hash_seed` finds it: its own, that of `PYTHONHASHSEED`, or a random one. -/
private def askSeed (p : USize) : BaseIO Unit := do
  let use ← peek32 (p + at% "use_hash_seed")
  if isSet use then discard <| wantSeed 2 (← peek (p + at% "hash_seed"))
  else if use == 0 then discard <| wantSeed 1 0
  else
    let isolated ← peek32 (p + at% "isolated")
    let env ← peek32 (p + at% "use_environment")
    if isSet isolated || env == 0 || isSet (← earlyFlag 0) || isSet (← earlyFlag 1) then discard <| wantSeed 1 0

-- ============================================================
-- Start
-- ============================================================

/-- Lean gets to know the thread that calls: the one that loaded the library already is. -/
@[extern c inline "({ extern void lean_initialize_thread(void); static __thread char known_; extern long syscall(long, ...); extern int getpid(void); if (!known_ && syscall(186) != getpid()) lean_initialize_thread(); known_ = 1; lean_box(0); })"]
private opaque knownPrim (u : UInt8) : BaseIO Unit

/-- What `Py_RunMain` runs. -/
instance : Inhabited Program := ⟨.stdin⟩
initialize todo : Cell (Program × Config) ← mkCell (.stdin, {})

/-- Audit hooks given before the start. -/
private def startHooks_ : M Unit := do
  if (← earlyHooks.get).isEmpty then return
  Capi.start
  for (f, data) in ← earlyHooks.get do discard <| sysAddAuditHook f data
  earlyHooks.set #[]
initialize atStart.set startHooks_

/-- Between the two parts of a start with `_init_main = 0`: the settings. -/
initialize core : Cell (Option Config) ← mkCell none

/-- The status of a start that failed: `site` has a name of its own. -/
private def failed (st : USize) (f msg : String) : BaseIO USize := do
  if ← inSite.modifyGet fun b => (b, false) then errs st "init_import_site" siteFault else errs st f msg
private def fallible (body : M Unit) : BaseIO (Option String) := do
  match ← body.toBaseIO with
  | .ok _ => syncOut; return none
  | .error e =>
    match ← (report e).toBaseIO with | _ => pure ()
    return some "the interpreter could not start"
/-- Start the interpreter and the C API; the caller has the lock. -/
private def startUp (cf : Config) (prog : Program) : IO (Option String) := do
  let cf ← match ← Cli.settle (← IO.appPath).toString cf with | .ok cf => pure cf | .error e => return some ((e.splitOn "\nPython runtime").head!)
  let paths ← prepare cf
  todo.set (prog, cf)
  let write : M Unit := do (← flagsHook.get) (← configTable)
  fallible do
    if cf.twoParts then
      Interpreter.startCore paths
      let e ← mkInst printerT (2 : Int)
      modDict sysD fun d => (d.setStr "stderr" e).setStr "__stderr__" e
      core.set (some cf)
    else Interpreter.start paths
    discard <| newMain none
    Capi.start
    write
    startHooks_

def isInitialized : BaseIO UInt32 := return if ← running.get then 1 else 0
def isCoreInitialized : BaseIO UInt32 := return if (← running.get) || (← core.get).isSome then 1 else 0

@[export Py_IsInitialized] def isInitializedC : BaseIO UInt32 := do if ← unstarted then return 0 else isInitialized
@[export PyLean_Py_IsCoreInitialized] def isCoreInitializedC : BaseIO UInt32 := do if ← unstarted then return 0 else isCoreInitialized

/-- Settings and program of a `PyConfig`; or the status of the process, when its command line ends there. -/
private def configRead (p : USize) : IO ((Config × Program) ⊕ UInt32) := do
  preFrom p
  let e ← early.get
  let api ← int p "_config_init"
  -- the functions without a configuration look at the variables of C, which say the contrary of some fields
  if api == 1 then
    for (f, v) in [("isolated", "Py_IsolatedFlag"), ("bytes_warning", "Py_BytesWarningFlag"), ("inspect", "Py_InspectFlag"), ("interactive", "Py_InteractiveFlag"),
        ("optimization_level", "Py_OptimizeFlag"), ("parser_debug", "Py_DebugFlag"), ("verbose", "Py_VerboseFlag"), ("quiet", "Py_QuietFlag")] do
      if (← int p f) == -1 then setInt p f (← flag v)
    for (f, v) in [("use_environment", "Py_IgnoreEnvironmentFlag"), ("pathconfig_warnings", "Py_FrozenFlag"), ("buffered_stdio", "Py_UnbufferedStdioFlag"),
        ("site_import", "Py_NoSiteFlag"), ("write_bytecode", "Py_DontWriteBytecodeFlag"), ("user_site_directory", "Py_NoUserSiteDirectory")] do
      if (← int p f) == -1 then setInt p f (if (← flag v) != 0 then 0 else 1)
  let pos (f : String) (d : Nat := 0) : BaseIO Nat := do let n ← int p f; return if n < 0 then d else n.toNat
  let on (f : String) (d : Bool := false) : BaseIO Bool := do let n ← int p f; return if n < 0 then d else n != 0
  let isolated ← on "isolated" e.isolated
  let some_ (f : String) (d : Option String) : BaseIO (Option String) := return (← str p f).orElse fun _ => d
  let sysWarn ← earlyWarn.get
  let sysX ← earlyX.get
  earlyWarn.set #[]
  earlyX.set #[]
  let given ← ["dev_mode", "use_hash_seed", "faulthandler", "tracemalloc", "int_max_str_digits"].filterM fun f => return (← int p f) >= 0
  let texts ← ["stdio_encoding", "stdio_errors"].filterM fun f => return (← str p f).isSome
  let seed ← if (← int p "use_hash_seed") > 0 then pure (some (← peek (p + off "hash_seed")).toNat) else pure none
  let argv ← listAt (p + off "argv")
  let origArgv ← listAt (p + off "orig_argv")
  let mut cf := { e with
    api := api.toNat, isolated, ignoreEnv := isolated || !(← on "use_environment" !e.ignoreEnv), devMode := (← on "dev_mode" e.devMode), given := e.given ++ given ++ texts
    signals := (← on "install_signal_handlers" true), hashSeed := seed
    faulthandler := (← on "faulthandler"), tracemalloc := (← pos "tracemalloc"), importTime := (← on "import_time"), noRanges := !(← on "code_debug_ranges" true)
    refCount := (← on "show_ref_count"), mallocStats := (← on "malloc_stats"), pycachePrefix := (← str p "pycache_prefix"), parseArgv := (← pos "parse_argv")
    xopts := (← listAt (p + off "xoptions")).map xOption, warnopts := #[], sysWarn, ownWarn := (← listAt (p + off "warnoptions"))
    origArgv := if origArgv.isEmpty && argv != #[""] then argv else origArgv, argv
    noSite := !(← on "site_import" true), bytesWarning := (← pos "bytes_warning"), warnEncoding := (← on "warn_default_encoding"), inspect := (← on "inspect")
    interactive := (← on "interactive"), optimize := (← pos "optimization_level"), debug := (← pos "parser_debug"), dontWrite := !(← on "write_bytecode" true)
    verbose := (← pos "verbose"), quiet := (← on "quiet"), noUserSite := isolated || !(← on "user_site_directory" true), cStdio := (← on "configure_c_stdio")
    unbuffered := !(← on "buffered_stdio" true), ioEnc := (← some_ "stdio_encoding" none).getD e.ioEnc, ioErrors := (← some_ "stdio_errors" none).getD e.ioErrors
    checkPycs := (← some_ "check_hash_pycs_mode" none).getD "default", noFrozen := !(← on "use_frozen_modules" true), safePath := isolated || (← on "safe_path")
    intMax := (← pos "int_max_str_digits" 4300), pathWarnings := (← on "pathconfig_warnings" true), programName := (← some_ "program_name" e.programName)
    pythonPath := (← str p "pythonpath_env"), home := (← some_ "home" e.home), platlib := (← some_ "platlibdir" none).getD "lib", exe := (← some_ "executable" e.exe)
    skipFirst := (← on "skip_source_first_line"), twoParts := (← int p "_init_main") == 0 }
  let place (f given : String) : BaseIO String := return (← str p f).getD given
  let build ← int p "_is_python_build"
  cf := { cf with
    homeSet := cf.home.any (!·.isEmpty), isBuild := if build > 0 then build else e.isBuild
    gave := {
      prefix_ := ← place "prefix" e.gave.prefix_, execPrefix := ← place "exec_prefix" e.gave.execPrefix, basePrefix := ← place "base_prefix" ""
      baseExecPrefix := ← place "base_exec_prefix" "", baseExe := ← place "base_executable" "" } }
  if ← on "module_search_paths_set" then cf := { cf with paths := some (← listAt (p + off "module_search_paths")), bare := false }
  if cf.programName.isNone then if let some a := argv[0]? then if !a.isEmpty then cf := { cf with programName := some a }
  let mut prog := Program.stdin
  if !argv.isEmpty && cf.parseArgv == 1 then
    match ← Cli.parseOpts argv[0]! { cf := { cf with argv := #[] } } (argv.toList.drop 1) with
    | .inr code => return .inr code
    | .inl o =>
      if o.versions > 0 then return .inr (← Cli.mainArgs ["-" ++ String.ofList (List.replicate o.versions 'V')])
      cf := o.cf
      prog := o.prog
  if cf.parseArgv == 1 then cf := { cf with parseArgv := 2 }
  cf := { cf with xopts := cf.xopts ++ sysX.map xOption }
  -- what the fields ask for goes first
  if let some c ← str p "run_command" then prog := .command c
  else if let some m ← str p "run_module" then prog := .module m
  else if let some f ← str p "run_filename" then prog := .file f
  if cf.argv.isEmpty then cf := { cf with argv := #[""] }
  return .inl ({ cf with run := (← Cli.progField prog) }, prog)

/-- Run `act` on the settings that were read, or tell why not. -/
private def withConfig (st p : USize) (f : String) (act : Config → Program → IO (Option String)) : BaseIO USize := do
  knownPrim 0
  let r ← (do
    match ← configRead p with
    | .inr code => exits st code
    | .inl (cf, prog) =>
      match ← act cf prog with
      | none => ok st
      | some m => failed st f m : IO USize).toBaseIO
  match r with
  | .ok r => return r
  | .error e => errs st f e.toString
@[noinline] def configReadAll (st p : USize) : BaseIO USize := withConfig st p "PyConfig_Read" fun cf _ => do
  match ← Cli.settle (← IO.appPath).toString cf with
  | .error e => return some ((e.splitOn "\nPython runtime").head!)
  | .ok cf =>
    -- the paths are found when the interpreter starts
    writeTable p (← tableOf cf {}) ("module_search_paths_set" :: "_is_python_build" :: placeFields)
    return none
@[noinline] def initializeFromConfig (st p : USize) : BaseIO USize := do
  if p == 0 then return ← errs st "Py_InitializeFromConfig" "initialization config is NULL"
  if ← running.get then return ← ok st
  withConfig st p "Py_InitializeFromConfig" fun cf prog => startUp cf prog
@[export PyLean_st_PyConfig_Read] def configReadC (st p : USize) : BaseIO USize := do
  if ← unstarted then askSeed p
  startLean
  configReadAll st p
@[export PyLean_st_Py_InitializeFromConfig] def initializeFromConfigC (st p : USize) : BaseIO USize := do
  if p != 0 then if ← unstarted then askSeed p
  startLean
  initializeFromConfig st p
@[export PyLean_on_Py_InitializeEx] def initializeEx (signals : UInt32) : BaseIO Unit := do
  if ← running.get then return
  let config ← calloc layout.2
  let st ← calloc 32
  initCompat config
  setInt config "install_signal_handlers" (if signals != 0 then 1 else 0)
  discard <| initializeFromConfig st config
  configClear config
  if (← peek32 st) != 0 then die (← peek st) (← peek (st + 8)) (← peek (st + 16)) (← peek (st + 24))
  cfree config
  cfree st
@[export PyLean_on_Py_Initialize] def initialize_ : BaseIO Unit := initializeEx 1

/-- The second part, after `_init_main = 0`. -/
@[export PyLean_st__Py_InitializeMain] def initializeMain (st : USize) : BaseIO USize := do
  if (← core.get).isNone then
    return ← if ← running.get then ok st else errs st "_Py_InitializeMain" "runtime core not initialized"
  core.set none
  discard <| syncIn.toBaseIO
  match ← fallible Interpreter.startMain with
  | none => ok st
  | some m => failed st "_Py_InitializeMain" m
/-- The command line as it was given: `int *argc, wchar_t ***argv`. -/
@[export PyLean_on_Py_GetArgcArgv] def getArgcArgv (argc argv : USize) : BaseIO Unit := do
  let a := (← todo.get).2.origArgv
  let items ← calloc ((a.size + 1) * 8).toUSize
  for h : i in [0:a.size] do poke (items + i.toUSize * 8) (← wideDup a[i])
  if argc != 0 then poke32 argc a.size.toUInt32
  if argv != 0 then poke argv items

-- ============================================================
-- Run and end
-- ============================================================

private def lifted (act : IO UInt32) : BaseIO UInt32 := do
  match ← act.toBaseIO with
  | .ok n => return n
  | .error e => discard <| (IO.eprintln e.toString).toBaseIO; return 1

/-- The next start finds nothing of what an interpreter has of its own, nor what was asked before this one, but for its places (`_Py_path_config`)
when the program goes on (`keep`). -/
private def forget (keep : Bool) : BaseIO Unit := do
  let (cf, at_) := (← config.get, ← places.get)
  Interpreter.renew
  interpCount.set 0
  let text (s : String) : Option String := if s.isEmpty then none else some s
  early.set <| if !keep then { embedded := true, seeded := true } else {
    embedded := true, seeded := true, programName := some (cf.programName.getD "python3"), home := cf.home, exe := text at_.exe, isBuild := max cf.isBuild 0
    gave := { prefix_ := at_.prefix_, execPrefix := at_.execPrefix } }
  preDone.set false
/-- `Py_FinalizeEx`: 0, or -1 if the standard streams could not be written. -/
@[export PyLean_on_Py_FinalizeEx] def finalizeEx : BaseIO UInt32 := do
  if !(← running.get) then return 0
  discard <| syncIn.toBaseIO
  let good ← match ← finish.toBaseIO with | .ok b => pure b | .error _ => pure true
  match ← (audit "cpython._PySys_ClearAuditHooks" #[]).toBaseIO with | _ => pure ()
  cHooks.set #[]
  audited.set false
  discard <| lifted (closed 0)
  forget true
  return if good then 0 else 0xFFFFFFFF
@[export PyLean_on_Py_Finalize] def finalize : BaseIO Unit := discard finalizeEx

/-- As in CPython, `sys.exit` ends the process of the host too. -/
private def leave (code : UInt32) : BaseIO UInt32 := do
  if ← exited.get then discard <| Ffi.c? "exit" #[.i code.toNat]
  return code
@[export PyLean_on_Py_RunMain] def runMain : BaseIO UInt32 := do
  let (prog, cf) ← todo.get
  discard <| syncIn.toBaseIO
  let code ← runToEnd (runBody prog cf)
  discard <| lifted (closed code)
  forget false
  leave code

private def mainWith (args : Array String) : BaseIO UInt32 := do
  knownPrim 0
  leave (← lifted (Cli.mainArgs (args.toList.drop 1)))
@[export PyLean_on_Py_BytesMain] def bytesMain (argc argv : USize) : BaseIO UInt32 := do mainWith (← textsAt (small argc) argv false)
@[export PyLean_on_Py_Main] def wideMain (argc argv : USize) : BaseIO UInt32 := do mainWith (← textsAt (small argc) argv true)
/-- `Py_FrozenMain`: the program is the module `__main__` of `PyImport_FrozenModules`. -/
@[export PyLean_on_Py_FrozenMain] def frozenMain (argc argv : USize) : BaseIO UInt32 := do
  let config ← calloc layout.2
  let st ← calloc 32
  initPython config
  setInt config "parse_argv" 0
  let check : BaseIO Unit := do
    if (← peek32 st) != 0 then die (← peek st) (← peek (st + 8)) (← peek (st + 16)) (← peek (st + 24))
  discard <| configSetBytesArgv st config argc argv
  check
  discard <| initializeFromConfig st config
  check
  configClear config
  let n := (← importFrozenName (← text "__main__")).toUInt32.toInt32.toInt
  if n == 0 then fatal "Py_FrozenMain" "the __main__ module is not frozen"
  if n < 0 then errPrint
  let bad ← finalizeEx
  return if bad != 0 then 120 else if n < 0 then 1 else 0

startsLean embedStarts "Py_InitializeEx Py_Initialize Py_RunMain Py_BytesMain Py_Main Py_FrozenMain Py_ExitStatusException Py_GetArgcArgv Py_FinalizeEx Py_Finalize"
underscored embedNames "_PyConfig_AsDict _PyConfig_FromDict _Py_GetConfigsAsDict _PyPathConfig_ClearGlobal _PyInterpreterState_GetConfigCopy _PyInterpreterState_SetConfig _PyConfig_InitCompatConfig _PyPreConfig_InitCompatConfig _Py_SetProgramFullPath _Py_IsCoreInitialized"
returnsStatus embedStatuses "PyWideStringList_Insert PyWideStringList_Append PyConfig_SetString PyConfig_SetBytesString PyConfig_SetArgv PyConfig_SetBytesArgv PyConfig_SetWideStringList Py_PreInitialize Py_PreInitializeFromBytesArgs Py_PreInitializeFromArgs PyConfig_Read Py_InitializeFromConfig _Py_InitializeMain"

end LeanPython.Embed
