/- C API: starting and ending the interpreter from a program written in C (`Python/pylifecycle.c`, `Python/initconfig.c`,
`Modules/main.c`), exported by the shared library `libpython3.12.so`. -/
import LeanPython.Interpreter.Cli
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

@[export PyStatus_Ok] def statusOk (st : USize) : BaseIO USize := ok st
@[export PyStatus_Error] def statusError (st msg : USize) : BaseIO USize := setStatus st 1 0 msg 0
@[export PyStatus_NoMemory] def statusNoMemory (st : USize) : BaseIO USize := do setStatus st 1 0 (← text "memory allocation failed") 0
@[export PyStatus_Exit] def statusExit (st : USize) (code : UInt32) : BaseIO USize := exits st code
-- a structure of this size is passed on the stack, after the six arguments that would be in registers
@[export PyStatus_IsError] def statusIsError (_a _b _c _d _e _f type _func _msg _code : USize) : BaseIO UInt32 := return if type.toUInt32 == 1 then 1 else 0
@[export PyStatus_IsExit] def statusIsExit (_a _b _c _d _e _f type _func _msg _code : USize) : BaseIO UInt32 := return if type.toUInt32 == 2 then 1 else 0
@[export PyStatus_Exception] def statusException (_a _b _c _d _e _f type _func _msg _code : USize) : BaseIO UInt32 := return if type.toUInt32 != 0 then 1 else 0
private def die (type func msg code : USize) : BaseIO Unit := do
  if type.toUInt32 == 1 then
    let f ← if func == 0 then pure "" else do pure ((← cstr func) ++ ": ")
    discard <| (IO.eprint s!"Fatal Python error: {f}{← if msg == 0 then pure "<message not set>" else cstr msg}\nPython runtime state: {if ← running.get then "initialized" else "core initialized"}\n").toBaseIO
  discard <| Ffi.c? "exit" #[.i (if type.toUInt32 == 1 then 1 else code.toUInt32.toNat)]
@[export Py_ExitStatusException] def exitStatus (_a _b _c _d _e _f type func msg code : USize) : BaseIO Unit := die type func msg code
@[export PyLean_PyErr_SetFromPyStatus] def errFromStatus (_a _b _c _d _e _f type func msg _code : USize) : BaseIO USize := api 0 do
  if type.toUInt32 != 1 then raise "SystemError" "_PyErr_SetFromPyStatus() status is not an error"
  let m ← cstr msg
  let f ← if func == 0 then pure "" else do pure ((← cstr func) ++ ": ")
  raise "RuntimeError" (f ++ m)

-- ============================================================
-- Wide strings and lists of them: { Py_ssize_t length; wchar_t **items }
-- ============================================================

private def wideOpt (p : USize) : BaseIO (Option String) := do if p == 0 then return none else return some (← wideAt p)
private def listAt (l : USize) : BaseIO (Array String) := do
  let items ← peek (l + 8)
  let mut out := #[]
  for i in [0:(← peek l).toNat] do out := out.push (← wideAt (← peek (items + i.toUSize * 8)))
  return out
private def listClear (l : USize) : BaseIO Unit := do
  let items ← peek (l + 8)
  for i in [0:(← peek l).toNat] do cfree (← peek (items + i.toUSize * 8))
  cfree items
  poke l 0
  poke (l + 8) 0
private def listSet (l : USize) (a : Array String) : BaseIO Unit := do
  listClear l
  if a.isEmpty then return
  let items ← rawMalloc (a.size * 8).toUSize
  for h : i in [0:a.size] do poke (items + i.toUSize * 8) (← wideDup a[i])
  poke l a.size.toUSize
  poke (l + 8) items
@[export PyWideStringList_Insert] def listInsert (st l index item : USize) : BaseIO USize := do
  if Ffi.toI index < 0 then return ← errs st "PyWideStringList_Insert" "PyWideStringList_Insert index must be >= 0"
  let a ← listAt l
  listSet l (a.insertIdx! (min index.toNat a.size) (← wideAt item))
  ok st
@[export PyWideStringList_Append] def listAppend (st l item : USize) : BaseIO USize := do
  listSet l ((← listAt l).push (← wideAt item))
  ok st

-- ============================================================
-- PyConfig
-- ============================================================

/-- Fields of `PyConfig` with their sizes: `int`, a pointer or a `long`, a list. -/
private def fields : List (String × Nat) :=
  let ints (s : String) : List (String × Nat) := (s.splitOn " ").map (·, 4)
  let ptrs (s : String) : List (String × Nat) := (s.splitOn " ").map (·, 8)
  let lists (s : String) : List (String × Nat) := (s.splitOn " ").map (·, 16)
  ints "_config_init isolated use_environment dev_mode install_signal_handlers use_hash_seed" ++ ptrs "hash_seed" ++
  ints "faulthandler tracemalloc perf_profiling import_time code_debug_ranges show_ref_count dump_refs" ++ ptrs "dump_refs_file" ++ ints "malloc_stats" ++
  ptrs "filesystem_encoding filesystem_errors pycache_prefix" ++ ints "parse_argv" ++ lists "orig_argv argv xoptions warnoptions" ++
  ints "site_import bytes_warning warn_default_encoding inspect interactive optimization_level parser_debug write_bytecode verbose quiet user_site_directory configure_c_stdio buffered_stdio" ++
  ptrs "stdio_encoding stdio_errors check_hash_pycs_mode" ++ ints "use_frozen_modules safe_path int_max_str_digits pathconfig_warnings" ++
  ptrs "program_name pythonpath_env home platlibdir" ++ ints "module_search_paths_set" ++ lists "module_search_paths" ++
  ptrs "stdlib_dir executable base_executable prefix base_prefix exec_prefix base_exec_prefix" ++ ints "skip_source_first_line" ++
  ptrs "run_command run_module run_filename" ++ ints "_install_importlib _init_main _is_python_build"
/-- Places of the fields, and the size of the structure. -/
private def layout : Std.HashMap String USize × USize :=
  let (m, n) := fields.foldl (init := (({} : Std.HashMap String USize), 0)) fun (m, at_) (f, size) =>
    let align := min size 8
    let at_ := (at_ + align - 1) / align * align
    (m.insert f at_.toUSize, at_ + size)
  (m, ((n + 7) / 8 * 8).toUSize)
private def off (f : String) : USize := layout.1[f]!
private def int (p : USize) (f : String) : BaseIO Int := return Ffi.int32 (Ffi.toI (← peek32 (p + off f)).toUSize)
private def setInt (p : USize) (f : String) (n : Int) : BaseIO Unit := poke32 (p + off f) (Ffi.usz n).toUInt32
private def setInts (p : USize) (l : List (String × Int)) : BaseIO Unit := for (f, n) in l do setInt p f n
private def str (p : USize) (f : String) : BaseIO (Option String) := do wideOpt (← peek (p + off f))
private def setStr (p : USize) (f : String) (s : Option String) : BaseIO Unit := do
  cfree (← peek (p + off f))
  poke (p + off f) (← match s with | some s => wideDup s | none => pure 0)

@[export PyLean_PyConfig_InitCompatConfig] def initCompat (p : USize) : BaseIO Unit := do
  for i in [0:(layout.2 / 8).toNat] do poke (p + i.toUSize * 8) 0
  setInts p [("_config_init", 1), ("install_signal_handlers", 1), ("_install_importlib", 1), ("_init_main", 1), ("use_frozen_modules", 1), ("code_debug_ranges", 1)]
  for f in ["isolated", "use_environment", "dev_mode", "use_hash_seed", "faulthandler", "tracemalloc", "perf_profiling", "site_import", "bytes_warning",
      "inspect", "interactive", "optimization_level", "parser_debug", "write_bytecode", "verbose", "quiet", "user_site_directory", "buffered_stdio",
      "pathconfig_warnings", "int_max_str_digits"] do setInt p f (-1)
private def initDefaults (p : USize) : BaseIO Unit := do
  initCompat p
  setInts p [("isolated", 0), ("use_environment", 1), ("site_import", 1), ("bytes_warning", 0), ("inspect", 0), ("interactive", 0), ("optimization_level", 0),
    ("parser_debug", 0), ("write_bytecode", 1), ("verbose", 0), ("quiet", 0), ("user_site_directory", 1), ("buffered_stdio", 1), ("pathconfig_warnings", 1)]
@[export PyConfig_InitPythonConfig] def initPython (p : USize) : BaseIO Unit := do
  initDefaults p
  setInts p [("_config_init", 2), ("configure_c_stdio", 1), ("parse_argv", 1)]
@[export PyConfig_InitIsolatedConfig] def initIsolated (p : USize) : BaseIO Unit := do
  initDefaults p
  setInts p [("_config_init", 3), ("isolated", 1), ("use_environment", 0), ("user_site_directory", 0), ("dev_mode", 0), ("install_signal_handlers", 0),
    ("use_hash_seed", 0), ("faulthandler", 0), ("tracemalloc", 0), ("perf_profiling", 0), ("int_max_str_digits", 4300), ("safe_path", 1), ("pathconfig_warnings", 0)]
@[export PyConfig_Clear] def configClear (p : USize) : BaseIO Unit := do
  for (f, size) in fields do
    if size == 16 then listClear (p + off f)
    else if size == 8 && f != "hash_seed" then setStr p f none
  setInt p "module_search_paths_set" 0

@[export PyConfig_SetString] def configSetString (st _config place s : USize) : BaseIO USize := do
  cfree (← peek place)
  poke place (← if s == 0 then pure 0 else rawWcsdup s)
  ok st
@[export PyConfig_SetBytesString] def configSetBytes (st _config place s : USize) : BaseIO USize := do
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
@[export PyConfig_SetArgv] def configSetArgv (st config argc argv : USize) : BaseIO USize := do
  listSet (config + off "argv") (← textsAt (small argc) argv true)
  ok st
@[export PyConfig_SetBytesArgv] def configSetBytesArgv (st config argc argv : USize) : BaseIO USize := do
  listSet (config + off "argv") (← textsAt (small argc) argv false)
  ok st
@[export PyConfig_SetWideStringList] def configSetList (st _config list n items : USize) : BaseIO USize := do
  listSet list (← textsAt n items true)
  ok st

-- ============================================================
-- PyPreConfig: ten integers
-- ============================================================

private def preFields : List String := ["_config_init", "parse_argv", "isolated", "use_environment", "configure_locale", "coerce_c_locale", "coerce_c_locale_warn", "utf8_mode", "dev_mode", "allocator"]
private def preInit (p : USize) (values : List Int) : BaseIO Unit := for (v, i) in values.zipIdx do poke32 (p + i.toUSize * 4) (Ffi.usz v).toUInt32
@[export PyLean_PyPreConfig_InitCompatConfig] def preCompat (p : USize) : BaseIO Unit := preInit p [1, 0, -1, -1, 1, 0, 0, 0, -1, 0]
@[export PyPreConfig_InitPythonConfig] def prePython (p : USize) : BaseIO Unit := preInit p [2, 1, 0, 1, 1, -1, -1, -1, -1, 0]
@[export PyPreConfig_InitIsolatedConfig] def preIsolated (p : USize) : BaseIO Unit := preInit p [3, 0, 1, 0, 0, 0, 0, 0, 0, 0]

-- ============================================================
-- What was asked before the start
-- ============================================================

/-- `Py_SetProgramName`, `Py_SetPythonHome`, `Py_SetPath` and the first settings. -/
initialize early : Cell Config ← mkCell { embedded := true }
@[export Py_SetProgramName] def setProgramName (w : USize) : BaseIO Unit := do
  let n ← wideOpt w
  if (n.getD "") != "" then early.modify ({ · with programName := n })
@[export PyLean_Py_SetProgramFullPath] def setProgramFull (w : USize) : BaseIO Unit := do
  let n ← wideOpt w
  if (n.getD "") != "" then early.modify ({ · with exe := n })
@[export Py_SetPythonHome] def setHome (w : USize) : BaseIO Unit := do
  let n ← wideOpt w
  if (n.getD "") != "" then early.modify ({ · with home := n })
@[export Py_SetPath] def setPath (w : USize) : BaseIO Unit := do
  let n ← wideOpt w
  early.modify ({ · with paths := n.map fun s => (s.splitOn ":").toArray })
@[export Py_SetStandardStreamEncoding] def setStreams (enc errors : USize) : BaseIO UInt32 := do
  if ← running.get then return 0xFFFFFFFF
  let opt (p : USize) : BaseIO (Option String) := do if p == 0 then return none else return some (← cstr p)
  let (enc, errors) := (← opt enc, ← opt errors)
  -- an encoding without a way to treat errors is strict
  early.modify fun c => { c with ioEnc := enc.getD c.ioEnc, ioErrors := errors.getD (if enc.isSome then "strict" else c.ioErrors), ioFixed := true }
  return 0
private def preRead (p : USize) : BaseIO Unit := do
  let at_ (f : String) : BaseIO Int := do
    return Ffi.int32 (Ffi.toI (← peek32 (p + (preFields.idxOf f).toUSize * 4)).toUSize)
  let utf8 ← at_ "utf8_mode"
  let kind ← at_ "_config_init"
  let isolated := (← at_ "isolated") > 0
  let noEnv := isolated || (← at_ "use_environment") == 0
  let dev := (← at_ "dev_mode") > 0
  early.modify fun c => { c with utf8 := if utf8 > 0 then some true else if utf8 == 0 && kind != 1 then some false else c.utf8, isolated, ignoreEnv := noEnv, devMode := dev }
@[export Py_PreInitialize] def preInitialize (st p : USize) : BaseIO USize := do preRead p; ok st
@[export Py_PreInitializeFromBytesArgs] def preInitializeBytes (st p _argc _argv : USize) : BaseIO USize := do preRead p; ok st
@[export Py_PreInitializeFromArgs] def preInitializeArgs (st p _argc _argv : USize) : BaseIO USize := do preRead p; ok st

-- ============================================================
-- Start
-- ============================================================

/-- Lean gets to know the thread that calls: the one that loaded the library already is. -/
@[extern c inline "({ extern void lean_initialize_thread(void); static __thread char known_; extern long syscall(long, ...); extern int getpid(void); if (!known_ && syscall(186) != getpid()) lean_initialize_thread(); known_ = 1; lean_box(0); })"]
private opaque knownPrim (u : UInt8) : BaseIO Unit

/-- What `Py_RunMain` runs. -/
instance : Inhabited Program := ⟨.stdin⟩
initialize todo : Cell (Program × Config) ← mkCell (.stdin, {})

/-- Start the interpreter and the C API; the caller has the lock. -/
private def startUp (cf : Config) (prog : Program) : BaseIO (Option String) := do
  let act : IO (Except String Unit) := do
    let cf ← match ← Cli.settle (← IO.appPath).toString cf with | .ok cf => pure cf | .error e => return .error ((e.splitOn "\nPython runtime").head!)
    let paths ← prepare cf
    todo.set (prog, cf)
    let body : M Unit := do
      Interpreter.start paths
      discard <| newMain none
      Capi.start
      running.set true
    match ← body.toBaseIO with
    | .ok _ => syncOut; return .ok ()
    | .error e =>
      match ← (report e).toBaseIO with | _ => pure ()
      return .error "the interpreter could not start"
  match ← act.toBaseIO with
  | .ok (.ok _) => return none
  | .ok (.error e) => return some e
  | .error e => return some e.toString

@[export Py_IsInitialized] def isInitialized : BaseIO UInt32 := return if ← running.get then 1 else 0
@[export PyLean_Py_IsCoreInitialized] def isCoreInitialized : BaseIO UInt32 := isInitialized
@[export Py_InitializeEx] def initializeEx (signals : UInt32) : BaseIO Unit := do
  knownPrim 0
  if ← running.get then return
  let flag (n : String) : BaseIO Nat := do
    let some p ← Ffi.sym? n | return 0
    return (← peek32 p).toNat
  let on (n : String) : BaseIO Bool := return (← flag n) != 0
  let e ← early.get
  let cf := { e with
    signals := signals != 0, debug := (← flag "Py_DebugFlag"), inspect := (← on "Py_InspectFlag"), interactive := (← on "Py_InteractiveFlag")
    optimize := (← flag "Py_OptimizeFlag"), dontWrite := (← on "Py_DontWriteBytecodeFlag"), noUserSite := (← on "Py_NoUserSiteDirectory"), noSite := (← on "Py_NoSiteFlag")
    ignoreEnv := e.ignoreEnv || (← on "Py_IgnoreEnvironmentFlag"), verbose := (← flag "Py_VerboseFlag"), bytesWarning := (← flag "Py_BytesWarningFlag")
    quiet := (← on "Py_QuietFlag"), isolated := e.isolated || (← on "Py_IsolatedFlag"), unbuffered := (← on "Py_UnbufferedStdioFlag") }
  if let some m ← startUp cf .stdin then fatal "Py_InitializeEx" m
@[export Py_Initialize] def initialize_ : BaseIO Unit := initializeEx 1

/-- Settings and program of a `PyConfig`; or the status of the process, when its command line ends there. -/
private def configRead (p : USize) : IO ((Config × Program) ⊕ UInt32) := do
  let e ← early.get
  let compat := (← int p "_config_init") == 1
  let pos (f : String) (d : Nat := 0) : BaseIO Nat := do let n ← int p f; return if n < 0 then d else n.toNat
  let on (f : String) (d : Bool := false) : BaseIO Bool := do let n ← int p f; return if n < 0 then d else n != 0
  let isolated ← on "isolated"
  let mut cf := { e with
    isolated, ignoreEnv := isolated || !(← on "use_environment" true) || (compat && e.ignoreEnv)
    devMode := e.devMode || (← on "dev_mode")
    signals := (← on "install_signal_handlers" true)
    xopts := (← listAt (p + off "xoptions")).map fun v => match v.splitOn "=" with | k :: vs@(_ :: _) => (k, some ("=".intercalate vs)) | _ => (v, none)
    warnopts := (← listAt (p + off "warnoptions")), origArgv := (← listAt (p + off "orig_argv")), argv := (← listAt (p + off "argv"))
    noSite := !(← on "site_import" true), bytesWarning := (← pos "bytes_warning"), warnEncoding := (← on "warn_default_encoding"), inspect := (← on "inspect")
    interactive := (← on "interactive"), optimize := (← pos "optimization_level"), debug := (← pos "parser_debug"), dontWrite := !(← on "write_bytecode" true)
    verbose := (← pos "verbose"), quiet := (← on "quiet"), noUserSite := isolated || !(← on "user_site_directory" true), unbuffered := !(← on "buffered_stdio" true)
    safePath := isolated || (← on "safe_path"), intMax := (← pos "int_max_str_digits" 4300), skipFirst := (← on "skip_source_first_line")
    pycachePrefix := (← str p "pycache_prefix"), home := (← str p "home").orElse (fun _ => e.home), programName := (← str p "program_name").orElse (fun _ => e.programName)
    exe := (← str p "executable").orElse (fun _ => e.exe), pythonPath := (← str p "pythonpath_env") }
  if ← on "faulthandler" then cf := { cf with xopts := cf.xopts.push ("faulthandler", none) }
  if let some s ← str p "stdio_encoding" then cf := { cf with ioEnc := s }
  if let some s ← str p "stdio_errors" then cf := { cf with ioErrors := s }
  if ← on "module_search_paths_set" then cf := { cf with paths := some (← listAt (p + off "module_search_paths")) }
  let mut prog := Program.stdin
  if !cf.argv.isEmpty && (← int p "parse_argv") == 1 then
    let all := cf.argv
    match ← Cli.parseOpts all[0]! { cf := { cf with argv := #[] } } (all.toList.drop 1) with
    | .inr code => return .inr code
    | .inl o =>
      if o.versions > 0 then return .inr (← Cli.mainArgs ["-" ++ String.ofList (List.replicate o.versions 'V')])
      if cf.programName.isNone then cf := { cf with programName := some all[0]! }
      cf := { o.cf with programName := cf.programName, origArgv := if cf.origArgv.isEmpty then all else cf.origArgv }
      prog := o.prog
  -- what the fields ask for goes first
  if let some c ← str p "run_command" then prog := .command c
  else if let some m ← str p "run_module" then prog := .module m
  else if let some f ← str p "run_filename" then prog := .file f
  if cf.argv.isEmpty then cf := { cf with argv := #[""] }
  return .inl (cf, prog)

/-- Write the settings back where they came from. -/
private def configWrite (p : USize) (cf : Config) (prog : Program) : IO Unit := do
  let b (x : Bool) : Int := if x then 1 else 0
  setInts p [("isolated", b cf.isolated), ("use_environment", b !cf.ignoreEnv), ("dev_mode", b cf.devMode), ("site_import", b !cf.noSite), ("bytes_warning", cf.bytesWarning),
    ("warn_default_encoding", b cf.warnEncoding), ("inspect", b cf.inspect), ("interactive", b cf.interactive), ("optimization_level", cf.optimize), ("parser_debug", cf.debug),
    ("write_bytecode", b !cf.dontWrite), ("verbose", cf.verbose), ("quiet", b cf.quiet), ("user_site_directory", b !cf.noUserSite), ("buffered_stdio", b !cf.unbuffered),
    ("safe_path", b cf.safePath), ("int_max_str_digits", cf.intMax), ("skip_source_first_line", b cf.skipFirst),
    ("faulthandler", b (cf.xopts.any (·.1 == "faulthandler"))), ("tracemalloc", 0), ("perf_profiling", 0), ("use_hash_seed", 0)]
  if (← int p "parse_argv") == 1 then setInt p "parse_argv" 2
  if (← int p "pathconfig_warnings") < 0 then setInt p "pathconfig_warnings" 1
  listSet (p + off "xoptions") (cf.xopts.map fun (k, v) => match v with | some v => s!"{k}={v}" | none => k)
  listSet (p + off "warnoptions") cf.warnopts
  listSet (p + off "orig_argv") cf.origArgv
  listSet (p + off "argv") cf.argv
  match prog with
  | .command c => setStr p "run_command" (some c)
  | .module m => setStr p "run_module" (some m)
  | .file f => setStr p "run_filename" (some f)
  | .stdin => pure ()
  -- the paths are found when the interpreter starts
  for (f, v) in [("filesystem_encoding", "utf-8"), ("filesystem_errors", "surrogateescape"), ("stdio_encoding", cf.ioEnc), ("stdio_errors", cf.ioErrors),
      ("check_hash_pycs_mode", "default"), ("program_name", cf.programName.getD "python3"), ("platlibdir", "lib")] do setStr p f (some v)
  setStr p "pycache_prefix" cf.pycachePrefix
  setStr p "home" cf.home

/-- Run `act` on the settings that were read, or tell why not. -/
private def withConfig (st p : USize) (f : String) (act : Config → Program → IO (Option String)) : BaseIO USize := do
  knownPrim 0
  let r ← (do
    match ← configRead p with
    | .inr code => exits st code
    | .inl (cf, prog) =>
      match ← act cf prog with
      | none => ok st
      | some m => errs st f m : IO USize).toBaseIO
  match r with
  | .ok r => return r
  | .error e => errs st f e.toString
@[export PyConfig_Read] def configReadAll (st p : USize) : BaseIO USize := withConfig st p "PyConfig_Read" fun cf prog => do
  match ← Cli.settle (← IO.appPath).toString cf with
  | .error e => return some ((e.splitOn "\nPython runtime").head!)
  | .ok cf => configWrite p cf prog; return none
@[export Py_InitializeFromConfig] def initializeFromConfig (st p : USize) : BaseIO USize := do
  if p == 0 then return ← errs st "Py_InitializeFromConfig" "initialization config is NULL"
  if ← running.get then return ← ok st
  if (← int p "_init_main") == 0 then return ← errs st "Py_InitializeFromConfig" "an initialization in two parts (_init_main = 0) is not supported"
  let seed ← int p "use_hash_seed"
  if seed > 0 then return ← errs st "Py_InitializeFromConfig" "hash_seed is not supported: set PYTHONHASHSEED before the library is loaded"
  withConfig st p "Py_InitializeFromConfig" fun cf prog => startUp cf prog

@[export PyLean_Py_InitializeMain] def initializeMain (st : USize) : BaseIO USize := do
  if ← running.get then ok st else errs st "_Py_InitializeMain" "runtime core not initialized"
/-- The command line as it was given: `int *argc, wchar_t ***argv`. -/
@[export Py_GetArgcArgv] def getArgcArgv (argc argv : USize) : BaseIO Unit := do
  let a := (← todo.get).2.origArgv
  let items ← calloc ((a.size + 1) * 8).toUSize
  for h : i in [0:a.size] do poke (items + i.toUSize * 8) (← wideDup a[i])
  if argc != 0 then poke32 argc a.size.toUInt32
  if argv != 0 then poke argv items
@[export Py_EndInterpreter] def endInterpreter (_t : USize) : BaseIO Unit := fatal "Py_EndInterpreter" "sub-interpreters are not supported"

-- ============================================================
-- Run and end
-- ============================================================

private def lifted (act : IO UInt32) : BaseIO UInt32 := do
  match ← act.toBaseIO with
  | .ok n => return n
  | .error e => discard <| (IO.eprintln e.toString).toBaseIO; return 1

/-- `Py_FinalizeEx`: 0, or -1 if the standard streams could not be written. -/
@[export Py_FinalizeEx] def finalizeEx : BaseIO UInt32 := do
  if !(← running.get) then return 0
  discard <| syncIn.toBaseIO
  let good ← match ← finish.toBaseIO with | .ok b => pure b | .error _ => pure true
  discard <| lifted (closed 0)
  early.set { embedded := true }
  return if good then 0 else 0xFFFFFFFF
@[export Py_Finalize] def finalize : BaseIO Unit := discard finalizeEx

/-- As in CPython, `sys.exit` ends the process of the host too. -/
private def leave (code : UInt32) : BaseIO UInt32 := do
  if ← exited.get then discard <| Ffi.c? "exit" #[.i code.toNat]
  return code
@[export Py_RunMain] def runMain : BaseIO UInt32 := do
  let (prog, cf) ← todo.get
  discard <| syncIn.toBaseIO
  let code ← runToEnd (runBody prog cf)
  discard <| lifted (closed code)
  early.set { embedded := true }
  leave code

private def mainWith (args : Array String) : BaseIO UInt32 := do
  knownPrim 0
  leave (← lifted (Cli.mainArgs (args.toList.drop 1)))
@[export Py_BytesMain] def bytesMain (argc argv : USize) : BaseIO UInt32 := do mainWith (← textsAt (small argc) argv false)
@[export Py_Main] def wideMain (argc argv : USize) : BaseIO UInt32 := do mainWith (← textsAt (small argc) argv true)

underscored embedNames "_PyErr_SetFromPyStatus _PyConfig_InitCompatConfig _PyPreConfig_InitCompatConfig _Py_SetProgramFullPath _Py_IsCoreInitialized _Py_InitializeMain"

end LeanPython.Embed
