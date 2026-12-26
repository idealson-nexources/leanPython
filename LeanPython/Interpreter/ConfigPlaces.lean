/- Where the fields of `PyConfig` and `PyPreConfig` are, as numbers written when this is compiled: what touches these structures before Lean has started
(`startsLean`, `Capi/Core.lean`) can look nothing up. -/
import Lean
import LeanPython.VM.Capi.Core
set_option autoImplicit false

namespace LeanPython.Embed

/-- Fields of `PyConfig` with their sizes: `int`, a pointer or a `long`, a list. -/
def fields : List (String × Nat) :=
  let of_ (n : Nat) (s : String) : List (String × Nat) := ((s.splitOn " ").filter (!·.isEmpty)).map (·, n)
  let (ints, ptrs, lists) := (of_ 4, of_ 8, of_ 16)
  ints "_config_init isolated use_environment dev_mode install_signal_handlers use_hash_seed" ++ ptrs "hash_seed" ++
  ints "faulthandler tracemalloc perf_profiling import_time code_debug_ranges show_ref_count dump_refs" ++ ptrs "dump_refs_file" ++ ints "malloc_stats" ++
  ptrs "filesystem_encoding filesystem_errors pycache_prefix" ++ ints "parse_argv" ++ lists "orig_argv argv xoptions warnoptions" ++
  ints "site_import bytes_warning warn_default_encoding inspect interactive optimization_level parser_debug write_bytecode verbose quiet user_site_directory configure_c_stdio buffered_stdio" ++
  ptrs "stdio_encoding stdio_errors check_hash_pycs_mode" ++ ints "use_frozen_modules safe_path int_max_str_digits pathconfig_warnings" ++
  ptrs "program_name pythonpath_env home platlibdir" ++ ints "module_search_paths_set" ++ lists "module_search_paths" ++
  ptrs "stdlib_dir executable base_executable prefix base_prefix exec_prefix base_exec_prefix" ++ ints "skip_source_first_line" ++
  ptrs "run_command run_module run_filename" ++ ints "_install_importlib _init_main _is_python_build"
/-- Places of the fields, and the size of the structure. -/
def layout : Std.HashMap String USize × USize :=
  let (m, n) := fields.foldl (init := (({} : Std.HashMap String USize), 0)) fun (m, at_) (f, size) =>
    let align := min size 8
    let at_ := (at_ + align - 1) / align * align
    (m.insert f at_.toUSize, at_ + size)
  (m, ((n + 7) / 8 * 8).toUSize)
def preFields : List String := ["_config_init", "parse_argv", "isolated", "use_environment", "configure_locale", "coerce_c_locale", "coerce_c_locale_warn", "utf8_mode", "dev_mode", "allocator"]

open Lean Elab Term
private def number (n : Nat) : TermElabM Expr := do elabTermEnsuringType (← `(($(quote n) : USize))) (mkConst ``USize)
/-- `at% "f"`: place of a field of `PyConfig`; `size%`: its size; `pre% "f"`: place of a field of `PyPreConfig`. -/
elab "at% " s:str : term => do
  let some n := layout.1[s.getString]? | throwErrorAt s "no field {s}"
  number n.toNat
elab "size%" : term => number layout.2.toNat
elab "pre% " s:str : term => do
  let some i := preFields.idxOf? s.getString | throwErrorAt s "no field {s}"
  number (4 * i)

private def eachOf (s : TSyntax `str) (f : TSyntax `str → TermElabM (TSyntax `term)) : TermElabM (TSyntax `term) := do
  ((s.getString.splitOn " ").filter (!·.isEmpty)).foldrM (init := (← `((pure () : BaseIO Unit)))) fun x rest => do `(bind $(← f (Syntax.mkStrLit x)) fun (_ : Unit) => $rest)
/-- `ints% p "a b" v`: these fields of the `PyConfig` at `p` become `v`. -/
elab "ints% " p:term:max ppSpace s:str ppSpace v:term:max : term => do
  elabTerm (← eachOf s fun f => `(VM.Ffi.poke32 ($p + at% $f) $v)) none
/-- `words% p g`: `g` is given the place of each pointer to a text; `lists% p g`: that of each list. -/
private def allOf (size : Nat) : String := " ".intercalate ((fields.filter fun (f, n) => n == size && f != "hash_seed").map (·.1))
elab "words% " p:term:max ppSpace g:term:max : term => do elabTerm (← eachOf (Syntax.mkStrLit (allOf 8)) fun f => `($g ($p + at% $f))) none
elab "lists% " p:term:max ppSpace g:term:max : term => do elabTerm (← eachOf (Syntax.mkStrLit (allOf 16)) fun f => `($g ($p + at% $f))) none

end LeanPython.Embed
