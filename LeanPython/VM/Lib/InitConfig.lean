/- `PyConfig` and `PyPreConfig` as tables: `_testinternalcapi.get_configs` and `set_config`, and what a program written in C reads of the
settings in use (`Python/initconfig.c`). -/
import LeanPython.VM.Lib.Sys
import LeanPython.VM.Bytecode.TestApi
set_option autoImplicit false

namespace LeanPython.VM
open Ffi (utf8Mode)

/-- Value of a field: `int`, `wchar_t*` that may be NULL, `PyWideStringList`. -/
inductive CfgVal where
  | int (n : Int)
  | str (s : Option String)
  | list (l : Array String)
deriving Inhabited

abbrev CfgTable := List (String × CfgVal)

namespace CfgTable
def int (t : CfgTable) (k : String) : Int := match t.lookup k with | some (.int n) => n | _ => 0
def on (t : CfgTable) (k : String) : Bool := t.int k > 0
def str (t : CfgTable) (k : String) : Option String := match t.lookup k with | some (.str s) => s | _ => none
def list (t : CfgTable) (k : String) : Array String := match t.lookup k with | some (.list l) => l | _ => #[]
def put (t : CfgTable) (k : String) (v : CfgVal) : CfgTable := t.map fun (n, w) => (n, if n == k then v else w)
end CfgTable

/-- What a field may hold: a number that is not negative, any number, an `unsigned long`, a text, a text or nothing, a list of texts. -/
inductive CfgKind where
  | nat | int | ulong | text | opt | list
deriving BEq

/-- Fields of `PyConfig` in the order of `_PyConfig_AsDict`. -/
def configFields : List (String × CfgKind) :=
  let k (kind : CfgKind) (s : String) := (pieces s 32).map (·, kind)
  k .nat "_config_init isolated use_environment dev_mode install_signal_handlers use_hash_seed" ++ k .ulong "hash_seed" ++
  k .nat "faulthandler tracemalloc perf_profiling import_time code_debug_ranges show_ref_count dump_refs malloc_stats" ++
  k .text "filesystem_encoding filesystem_errors" ++ k .opt "pycache_prefix" ++ k .text "program_name" ++ k .nat "parse_argv" ++
  k .list "argv xoptions warnoptions" ++ k .opt "pythonpath_env home" ++ k .nat "module_search_paths_set" ++ k .list "module_search_paths" ++
  k .opt "stdlib_dir executable base_executable prefix base_prefix exec_prefix base_exec_prefix" ++ k .text "platlibdir" ++
  k .nat "site_import bytes_warning warn_default_encoding inspect interactive optimization_level parser_debug write_bytecode verbose quiet user_site_directory configure_c_stdio buffered_stdio" ++
  k .text "stdio_encoding stdio_errors" ++ k .nat "skip_source_first_line" ++ k .opt "run_command run_module run_filename" ++ k .nat "_install_importlib" ++
  k .text "check_hash_pycs_mode" ++ k .nat "pathconfig_warnings _init_main" ++ k .list "orig_argv" ++ k .nat "use_frozen_modules safe_path _is_python_build" ++ k .int "int_max_str_digits"

/-- The fields that are known once the interpreter has found its library. -/
def placeFields : List String := ["module_search_paths", "stdlib_dir", "executable", "base_executable", "prefix", "base_prefix", "exec_prefix", "base_exec_prefix"]

/-- The settings of the interpreter as `PyConfig` gives them. -/
def tableOf (cf : Config) (p : Places) : BaseIO CfgTable := do
  let b (x : Bool) : CfgVal := .int (if x then 1 else 0)
  let n (x : Nat) : CfgVal := .int x
  let s (x : String) : CfgVal := .str (some x)
  let place (x : String) : CfgVal := .str (if x.isEmpty then none else some x)
  let run (k : String) : CfgVal := .str (cf.run.bind fun (f, v) => if f == k then some v else none)
  return [("_config_init", n cf.api), ("isolated", b cf.isolated), ("use_environment", b !cf.ignoreEnv), ("dev_mode", b cf.devMode), ("install_signal_handlers", b cf.signals),
    ("use_hash_seed", b cf.hashSeed.isSome), ("hash_seed", n (cf.hashSeed.getD 0)), ("faulthandler", b cf.faulthandler), ("tracemalloc", n cf.tracemalloc), ("perf_profiling", n 0),
    ("import_time", b cf.importTime), ("code_debug_ranges", b !cf.noRanges), ("show_ref_count", b cf.refCount), ("dump_refs", n 0), ("malloc_stats", b cf.mallocStats),
    ("filesystem_encoding", s (← fsEnc)), ("filesystem_errors", s "surrogateescape"), ("pycache_prefix", .str cf.pycachePrefix), ("program_name", s (cf.programName.getD "python3")),
    ("parse_argv", n cf.parseArgv), ("argv", .list cf.argv), ("xoptions", .list (cf.xopts.map fun (k, v) => match v with | some v => s!"{k}={v}" | none => k)),
    ("warnoptions", .list cf.warnopts), ("pythonpath_env", .str cf.pythonPath), ("home", .str cf.home), ("module_search_paths_set", n 1), ("module_search_paths", .list p.paths),
    ("stdlib_dir", if cf.bare then s "" else place p.stdlib), ("executable", s p.exe), ("base_executable", s p.baseExe), ("prefix", s p.prefix_), ("base_prefix", s p.basePrefix),
    ("exec_prefix", s p.execPrefix), ("base_exec_prefix", s p.baseExecPrefix), ("platlibdir", s cf.platlib), ("site_import", b !cf.noSite), ("bytes_warning", n cf.bytesWarning),
    ("warn_default_encoding", b cf.warnEncoding), ("inspect", b cf.inspect), ("interactive", b cf.interactive), ("optimization_level", n cf.optimize), ("parser_debug", n cf.debug),
    ("write_bytecode", b !cf.dontWrite), ("verbose", n cf.verbose), ("quiet", b cf.quiet), ("user_site_directory", b !cf.noUserSite), ("configure_c_stdio", b cf.cStdio),
    ("buffered_stdio", b !cf.unbuffered), ("stdio_encoding", s cf.ioEnc), ("stdio_errors", s cf.ioErrors), ("skip_source_first_line", b cf.skipFirst),
    ("run_command", run "run_command"), ("run_module", run "run_module"), ("run_filename", run "run_filename"), ("_install_importlib", n 1), ("check_hash_pycs_mode", s cf.checkPycs),
    ("pathconfig_warnings", b cf.pathWarnings), ("_init_main", b !cf.twoParts), ("orig_argv", .list cf.origArgv), ("use_frozen_modules", b !cf.noFrozen), ("safe_path", b cf.safePath),
    ("_is_python_build", .int cf.isBuild), ("int_max_str_digits", n cf.intMax)]

/-- What `_PyInterpreterState_SetConfig` gave. -/
initialize givenTable : Cell (Option CfgTable) ← mkCell none

/-- The settings in use; encodings have the name of their codec, as after `_PyUnicode_InitEncodings`. -/
def configTable : M CfgTable := do
  if let some t ← givenTable.get then return t
  let cf ← config.get
  let enc ← try match ← getattr (← callMeth (← importModule "codecs") "lookup" #[mkText cf.ioEnc]) "name" with | .str s | .wide s => pure s | _ => pure cf.ioEnc
    catch _ => pure cf.ioEnc
  tableOf { cf with ioEnc := enc } (← places.get)

/-- `sys.flags`. -/
def flagsOf (t : CfgTable) : BaseIO Value := do
  let n (k : String) : Value := .int (t.int k)
  let b (x : Bool) : Value := .int (if x then 1 else 0)
  structSeq flagsT 18 #[n "parser_debug", n "inspect", n "interactive", n "optimization_level", b (t.int "write_bytecode" == 0), b (t.int "user_site_directory" == 0),
    b (t.int "site_import" == 0), b (t.int "use_environment" == 0), n "verbose", n "bytes_warning", n "quiet", b (t.int "use_hash_seed" == 0 || t.int "hash_seed" != 0), n "isolated",
    .bool (t.on "dev_mode"), b (← utf8Mode.get), n "warn_default_encoding", .bool (t.on "safe_path"), n "int_max_str_digits"]

/-- The variables of C that repeat the settings (`Py_VerboseFlag`…), with their values (`_Py_GetGlobalVariablesAsDict`). -/
def sysGlobalsOf (t : CfgTable) : BaseIO CfgTable := do
  let n (g k : String) : String × CfgVal := (g, .int (t.int k))
  let no (g k : String) : String × CfgVal := (g, .int (if t.int k == 0 then 1 else 0))
  return [("Py_FileSystemDefaultEncoding", .str (t.str "filesystem_encoding")), ("Py_HasFileSystemDefaultEncoding", .int 0),
    ("Py_FileSystemDefaultEncodeErrors", .str (t.str "filesystem_errors")), ("_Py_HasFileSystemDefaultEncodeErrors", .int 0), ("Py_UTF8Mode", .int (if ← utf8Mode.get then 1 else 0)),
    n "Py_DebugFlag" "parser_debug", n "Py_VerboseFlag" "verbose", n "Py_QuietFlag" "quiet", n "Py_InteractiveFlag" "interactive", n "Py_InspectFlag" "inspect",
    n "Py_OptimizeFlag" "optimization_level", no "Py_NoSiteFlag" "site_import", n "Py_BytesWarningFlag" "bytes_warning", no "Py_FrozenFlag" "pathconfig_warnings",
    no "Py_IgnoreEnvironmentFlag" "use_environment", no "Py_DontWriteBytecodeFlag" "write_bytecode", no "Py_NoUserSiteDirectory" "user_site_directory",
    no "Py_UnbufferedStdioFlag" "buffered_stdio", ("Py_HashRandomizationFlag", .int (if t.int "use_hash_seed" == 0 || t.int "hash_seed" != 0 then 1 else 0)), n "Py_IsolatedFlag" "isolated"]

/-- `PyPreConfig`. -/
def preTable (cf : Config) (t : CfgTable) : BaseIO CfgTable := do
  let b (x : Bool) : CfgVal := .int (if x then 1 else 0)
  let same (k : String) : String × CfgVal := (k, .int (t.int k))
  return [("_config_init", .int cf.preApi), ("parse_argv", b cf.preParse), same "isolated", same "use_environment", ("configure_locale", b cf.setLocale), ("coerce_c_locale", .int cf.coerced),
    ("coerce_c_locale_warn", b cf.coerceWarn), ("utf8_mode", b (← utf8Mode.get)), same "dev_mode", ("allocator", .int cf.allocator)]

/-- Write the variables of C; set by the C API. -/
initialize flagsHook : Cell (CfgTable → BaseIO Unit) ← mkCell fun _ => pure ()

/-- `_PyInterpreterState_SetConfig`: the settings that the program gives, and what `sys` says of them. -/
def setTable (t : CfgTable) : M Unit := do
  if t.int "parse_argv" == 1 then raise "NotImplementedError" "a configuration with parse_argv = 1 is only read when the interpreter starts"
  let first ← firstPlaces.get
  let mut t := t
  if t.on "isolated" then t := ((t.put "safe_path" (.int 1)).put "use_environment" (.int 0)).put "user_site_directory" (.int 0)
  let env ← if t.on "use_environment" then IO.getEnv "PYTHONWARNINGS" else pure none
  t := t.put "warnoptions" (.list (warnList (t.on "dev_mode") (t.int "bytes_warning").toNat (envWarn (env.getD "")) #[] #[] (t.list "warnoptions")))
  if t.list "orig_argv" matches #[] then if t.list "argv" != #[""] then t := t.put "orig_argv" (.list (t.list "argv"))
  if t.list "argv" matches #[] then t := t.put "argv" (.list #[""])
  if !t.on "module_search_paths_set" then t := (t.put "module_search_paths_set" (.int 1)).put "module_search_paths" (.list first.paths)
  for (k, d) in [("executable", first.exe), ("prefix", first.prefix_), ("exec_prefix", first.execPrefix), ("stdlib_dir", first.stdlib)] do
    if (t.str k).isNone && !d.isEmpty then t := t.put k (.str (some d))
  for (k, k') in [("base_executable", "executable"), ("base_prefix", "prefix"), ("base_exec_prefix", "exec_prefix")] do
    if (t.str k).isNone then t := t.put k (.str (t.str k'))
  let text (k : String) : String := (t.str k).getD ""
  givenTable.set (some t)
  frozenOff.set (!t.on "use_frozen_modules")
  places.set {
    paths := t.list "module_search_paths"
    stdlib := text "stdlib_dir"
    exe := text "executable"
    baseExe := text "base_executable"
    prefix_ := text "prefix"
    basePrefix := text "base_prefix"
    execPrefix := text "exec_prefix"
    baseExecPrefix := text "base_exec_prefix" }
  config.modify ({ · with interactive := t.on "interactive", ignoreEnv := !t.on "use_environment", programName := t.str "program_name", home := t.str "home" })
  optLevel.set (t.int "optimization_level").toNat
  maxDigits.set (t.int "int_max_str_digits").toNat
  warnDefaultEnc.set (t.on "warn_default_encoding")
  let set (k : String) (v : Value) : M Unit := modDict sysD (·.setStr k v)
  for (k, f) in [("path", "module_search_paths"), ("argv", "argv"), ("orig_argv", "orig_argv"), ("warnoptions", "warnoptions")] do
    set k (← mkList ((t.list f).map mkText))
  for (k, f) in [("executable", "executable"), ("_base_executable", "base_executable"), ("prefix", "prefix"), ("base_prefix", "base_prefix"), ("exec_prefix", "exec_prefix"),
      ("base_exec_prefix", "base_exec_prefix"), ("platlibdir", "platlibdir")] do
    if let some s := t.str f then set k (mkText s)
  for (k, f) in [("pycache_prefix", "pycache_prefix"), ("_stdlib_dir", "stdlib_dir")] do set k (match t.str f with | some s => mkText s | none => .none)
  set "_xoptions" (← mkDict (xOptions ((t.list "xoptions").map xOption)))
  set "flags" (← flagsOf t)
  set "dont_write_bytecode" (.bool (t.int "write_bytecode" == 0))
  (← flagsHook.get) t

def ofTable (t : CfgTable) : M Value := do
  let mut d := Dict.empty
  for (k, v) in t do
    d := d.setStr k (← match v with
      | .int n => pure (.int n)
      | .str none => pure .none
      | .str (some s) => pure (mkText s)
      | .list l => mkList (l.map mkText))
  mkDict d

/-- `_PyConfig_FromDict`. -/
def readTable (v : Value) : M CfgTable := do
  let .dict r := v.prim | typeError "dict expected"
  let d ← rdDict r
  configFields.mapM fun (k, kind) => do
    let some x := d.getStr? k | valueError s!"missing config key: {k}"
    let bad {α : Type} : M α := valueError s!"invalid config value: {k}"
    let other {α : Type} : M α := typeError s!"invalid config type: {k}"
    let v ← match kind, x.prim with
      | .nat, _ | .int, _ | .ulong, _ =>
        let some n ← index? x | other
        let (low, high) := if kind == .ulong then ((0 : Int), 0xFFFFFFFF) else (-0x80000000, 0x7FFFFFFF)
        if n < low || n > high || (kind == .nat && n < 0) then bad
        if k == "_config_init" && (n < 1 || n > 3) then bad
        pure (CfgVal.int n)
      | .text, .none => bad
      | .opt, .none => pure (.str none)
      | .text, .str s | .opt, .str s | .text, .wide s | .opt, .wide s => pure (.str (some s))
      | .list, .list l => do
        if !isExactList x then other
        pure (.list (← (← rdList l).mapM fun y => match y.prim with | .str s | .wide s => pure s | .none => bad | _ => other))
      | _, _ => other
    return (k, v)
where
  isExactList (v : Value) : Bool := v matches .list _

/-- `_Py_GetConfigsAsDict`. -/
def configsDict : M Value := do
  let t ← configTable
  mkDict (Dict.ofStrs [("global_config", ← ofTable (← sysGlobalsOf t)), ("pre_config", ← ofTable (← preTable (← config.get) t)), ("config", ← ofTable t)])
/-- `_PyPathConfig_ClearGlobal`. -/
def clearPlaces : BaseIO Unit := do places.set (← firstPlaces.get)

initialize Bytecode.moreTests.modify fun old => do return (← old) ++ [
  ← fnS "_testinternalcapi" "get_config" "" fun _ => do ofTable (← configTable),
  ← fnS "_testinternalcapi" "get_configs" "" fun _ => configsDict,
  ← fnS "_testinternalcapi" "set_config" "config, /" fun a => do setTable (← readTable a[0]!); return .none,
  ← fnS "_testinternalcapi" "reset_path_config" "" fun _ => do clearPlaces; return .none]

end LeanPython.VM
