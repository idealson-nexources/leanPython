/- The command line: options, environment variables, `main`. -/
import LeanPython.Interpreter.Core
set_option autoImplicit false

namespace LeanPython.Cli

open LeanPython.VM LeanPython.Interpreter LeanPython.VM.Ffi

def usageTexts : List String := (include_str "../VM/usage.txt").splitOn "\x01"
def usageLine (exe : String) : String := s!"usage: {exe} [option] ... [-c cmd | -m mod | file | -] [arg] ...\n"

/-- State of option parsing. -/
structure Opts where
  cf : Config := {}
  prog : Program := .stdin
  args : List String := []
  versions : Nat := 0

def failOpt (exe m : String) : IO UInt32 := do
  IO.eprint (m ++ "\n" ++ usageLine exe ++ s!"Try `python -h' for more information.\n")
  return 2

/-- Options up to the program; an exit status when there is nothing to run. -/
partial def parseOpts (exe : String) (o : Opts) : List String → IO (Opts ⊕ UInt32)
  | [] => return .inl { o with cf := { o.cf with argv := #[""] } }
  | a :: rest => do
    let help (parts : List Nat) : IO (Opts ⊕ UInt32) := do
      IO.print (usageLine exe ++ "\n".intercalate (parts.map fun i => usageTexts[i]!))
      return .inr 0
    match a with
    | "--help" => return ← help [0]
    | "--help-all" => return ← help [0, 2, 1]
    | "--help-env" => IO.print usageTexts[2]!; return .inr 0
    | "--help-xoptions" => IO.print usageTexts[1]!; return .inr 0
    | "--version" => return ← parseOpts exe { o with versions := o.versions + 1 } rest
    | "--check-hash-based-pycs" =>
      match rest with
      | v :: rest => if ["always", "default", "never"].contains v then return ← parseOpts exe { o with cf := { o.cf with checkPycs := v } } rest else return .inr (← failOpt exe "--check-hash-based-pycs must be one of 'default', 'always', or 'never'")
      | [] => return .inr (← failOpt exe "Argument expected for the --check-hash-based-pycs option")
    | "-" => return .inl { o with prog := .stdin, cf := { o.cf with argv := a :: rest |>.toArray } }
    | _ =>
    if !a.startsWith "-" then return .inl { o with prog := .file a, cf := { o.cf with argv := (a :: rest).toArray } }
    if a.startsWith "--" then
      if a == "--" then
        match rest with
        | [] => return .inl { o with cf := { o.cf with argv := #[""] } }
        | f :: _ => return .inl { o with prog := .file f, cf := { o.cf with argv := rest.toArray } }
      return .inr (← failOpt exe s!"unknown option {a}")
    let rec go (o : Opts) (cs : List Char) (rest : List String) : IO (Opts ⊕ UInt32) := do
      match cs with
      | [] => parseOpts exe o rest
      | c :: cs =>
        let set (f : Config → Config) := go { o with cf := f o.cf } cs rest
        let value (k : String → List String → IO (Opts ⊕ UInt32)) : IO (Opts ⊕ UInt32) :=
          match cs, rest with
          | [], v :: rest => k v rest
          | [], [] => return .inr (← failOpt exe s!"Argument expected for the -{c} option")
          | cs, rest => k (String.ofList cs) rest
        match c with
        | 'c' => value fun v rest => return .inl { o with prog := .command (v ++ "\n"), cf := { o.cf with argv := ("-c" :: rest).toArray } }
        | 'm' => value fun v rest => return .inl { o with prog := .module v, cf := { o.cf with argv := ("-m" :: rest).toArray } }
        | 'b' => set fun c => { c with bytesWarning := c.bytesWarning + 1 }
        | 'B' => set ({ · with dontWrite := true })
        | 'd' => set fun c => { c with debug := c.debug + 1 }
        | 'E' => set ({ · with ignoreEnv := true })
        | 'i' => set ({ · with inspect := true, interactive := true })
        | 'I' => set ({ · with isolated := true, ignoreEnv := true, noUserSite := true, safePath := true })
        | 'O' => set fun c => { c with optimize := c.optimize + 1 }
        | 'P' => set ({ · with safePath := true })
        | 'q' => set ({ · with quiet := true })
        | 's' => set ({ · with noUserSite := true })
        | 'S' => set ({ · with noSite := true })
        | 'R' => set ({ · with forceRandom := true })
        | 't' => go o cs rest
        | 'u' => set ({ · with unbuffered := true })
        | 'v' => set fun c => { c with verbose := c.verbose + 1 }
        | 'x' => set ({ · with skipFirst := true })
        | 'h' | '?' => help [0]
        | 'V' => go { o with versions := o.versions + 1 } cs rest
        | 'W' => value fun v rest => parseOpts exe { o with cf := { o.cf with warnopts := o.cf.warnopts.push v } } rest
        | 'X' => value fun v rest =>
          let kv := match v.splitOn "=" with | [k] => (k, none) | k :: vs => (k, some ("=".intercalate vs)) | [] => ("", none)
          parseOpts exe { o with cf := { o.cf with xopts := o.cf.xopts.push kv } } rest
        | 'J' => return .inr (← failOpt exe "-J is reserved for Jython")
        | c => return .inr (← failOpt exe s!"Unknown option: -{c}")
    go o (a.toList.drop 1) rest

def orNone {α : Type} (x : M α) : BaseIO (Option α) := do match ← x.toBaseIO with | .ok a => return some a | .error _ => return none

/-- `setlocale(LC_CTYPE, name)`; without a name, the present one. -/
def setCtype (name : Option String) : BaseIO (Option String) := orNone do
  let p ← c "setlocale" #[.i (if System.Platform.isOSX then 2 else 0), match name with | some n => z n.toUTF8 | none => .i 0]
  if p == 0 then typeError "no such locale"
  return fsDecode (← cstrAt p.toNat.toUSize)

/-- An argument read as ASCII: other bytes become lone surrogates. -/
def asciiArg (s : String) : BaseIO String := do
  let some b ← orNone (fsEncode s) | return s
  return b.data.foldl (fun out x => out.push (if x < 128 then Char.ofNat x.toNat else chrN (0xDC00 + x.toNat))) ""

/-- Settings taken from the environment and from `-X`. -/
def settle (exe : String) (cf : Config) : IO (Except String Config) := do
  let env (n : String) : IO (Option String) := do
    if cf.ignoreEnv then return none
    return (← IO.getEnv n).filter (!·.isEmpty)
  let num (n : String) : IO Nat := do match ← env n with | some s => return s.toNat?.getD 1 | none => return 0
  let on (n : String) : IO Bool := return (← env n).isSome
  let x (n : String) : Option (Option String) := (cf.xopts.toList.reverse.find? (·.1 == n)).map (·.2)
  let mut cf := cf
  cf := { cf with optimize := max cf.optimize (← num "PYTHONOPTIMIZE"), debug := max cf.debug (← num "PYTHONDEBUG"), verbose := max cf.verbose (← num "PYTHONVERBOSE") }
  if ← on "PYTHONDONTWRITEBYTECODE" then cf := { cf with dontWrite := true }
  if ← on "PYTHONINSPECT" then cf := { cf with inspect := true }
  if ← on "PYTHONUNBUFFERED" then cf := { cf with unbuffered := true }
  if cf.home.isNone then cf := { cf with home := ← env "PYTHONHOME" }
  if ← on "PYTHONNOUSERSITE" then cf := { cf with noUserSite := true }
  if ← on "PYTHONSAFEPATH" then cf := { cf with safePath := true }
  if (← on "PYTHONWARNDEFAULTENCODING") || (x "warn_default_encoding").isSome then cf := { cf with warnEncoding := true }
  if !cf.given.contains "dev_mode" && ((← on "PYTHONDEVMODE") || (x "dev").isSome) then cf := { cf with devMode := true }
  let fromEnv ← env "PYTHONPYCACHEPREFIX"
  if cf.pycachePrefix.isNone then
    cf := { cf with pycachePrefix := match x "pycache_prefix" with
      | some v => v.filter (!·.isEmpty)
      | none => fromEnv }
  if cf.pythonPath.isNone then cf := { cf with pythonPath := ← env "PYTHONPATH" }
  match x "frozen_modules" with
  -- the library is read from directories: nothing of it is frozen, as in CPython where it was built
  | none => if !((← IO.getEnv "LEANPYTHON_LIB").getD "").isEmpty then cf := { cf with noFrozen := true }
  | some (some "on") | some (some "") | some none => pure ()
  | some (some "off") => cf := { cf with noFrozen := true }
  | some _ => return .error "PyConfig_Read: bad value for option -X frozen_modules (expected \"on\" or \"off\")\nPython runtime state: preinitialized"
  if !cf.forceRandom && !cf.given.contains "use_hash_seed" then if let some s ← env "PYTHONHASHSEED" then
    if s != "random" then
      let some n := s.toNat?.filter (· < 0x100000000) |
        return .error "config_init_hash_seed: PYTHONHASHSEED must be \"random\" or an integer in range [0; 4294967295]\nPython runtime state: preinitialized"
      cf := { cf with hashRandom := n != 0, hashSeed := some n }
  -- the hashes of names were computed when the library was loaded
  if let some n := cf.hashSeed then if !sameSeed n then
    return .error "config_init_hash_seed: hash_seed is not supported: set PYTHONHASHSEED before the library is loaded\nPython runtime state: preinitialized"
  -- the locale, and the UTF-8 mode (PEP 538 and 540)
  let name := (← setCtype (if cf.setLocale then some "" else none)).getD "C"
  let classic := name == "C" || name == "POSIX"
  let mode ← match x "utf8" with
    | some none | some (some "1") => pure (some true)
    | some (some "0") => pure (some false)
    | some _ => return .error "preconfig_init_utf8_mode: invalid -X utf8 option value\nPython runtime state: preinitializing"
    | none => match ← env "PYTHONUTF8" with
      | some "1" => pure (some true)
      | some "0" => pure (some false)
      | some _ => return .error "preconfig_init_utf8_mode: invalid PYTHONUTF8 environment variable value\nPython runtime state: preinitializing"
      | none => pure none
  let mode := cf.utf8.orElse fun _ => mode
  utf8Mode.set (mode.getD classic)
  let mut name := name
  let coerce ← if cf.mayCoerce then env "PYTHONCOERCECLOCALE" else pure none
  if coerce == some "warn" then cf := { cf with coerceWarn := true }
  if classic && cf.setLocale && cf.mayCoerce then
    let fixed := ((← IO.getEnv "LC_ALL").getD "") != ""
    if coerce != some "0" && !fixed then
      for target in ["C.UTF-8", "C.utf8", "UTF-8"] do
        let some n ← setCtype (some target) | continue
        name := n
        cf := { cf with coerced := 2 }
        discard <| c? "setenv" #[z "LC_CTYPE".toUTF8, z target.toUTF8, .i 1]
        if coerce == some "warn" then
          IO.eprintln s!"Python detected LC_CTYPE=C: LC_CTYPE coerced to {target} (set another locale or PYTHONCOERCECLOCALE=0 to disable this locale coercion behavior)."
        break
    else if coerce == some "warn" then
      IO.eprintln "Python runtime initialized with LC_CTYPE=C (a locale with default ASCII encoding), which may cause Unicode compatibility problems. Using C.UTF-8, C.utf8, or UTF-8 (if available) as alternative Unicode-compatible locales is recommended."
  if let some p ← c? "nl_langinfo" #[.i (if System.Platform.isOSX then 0 else 14)] then localeEnc.set (fsDecode (← cstrAt p.toNat.toUSize))
  if !(← utf8Mode.get) then
    if (← localeEnc.get) == "ANSI_X3.4-1968" then
      -- arguments are bytes in that locale
      let argv ← cf.argv.mapM fun s => (asciiArg s : IO String)
      let origArgv ← cf.origArgv.mapM fun s => (asciiArg s : IO String)
      cf := { cf with argv, origArgv, ioEnc := if cf.given.contains "stdio_encoding" then cf.ioEnc else "ascii" }
    -- macOS: arguments and names of files are UTF-8 in every locale
    if (← localeEnc.get) == "US-ASCII" && !cf.given.contains "stdio_encoding" then cf := { cf with ioEnc := "ascii" }
    if !cf.given.contains "stdio_errors" && !["C", "POSIX", "C.UTF-8", "C.utf8", "UTF-8"].contains name then cf := { cf with ioErrors := "strict" }
  let digits := match x "int_max_str_digits" with
    | some v => some (v.getD "", "-X int_max_str_digits")
    | none => none
  let digits ← match digits with
    | some d => pure (some d)
    | none => do pure ((← env "PYTHONINTMAXSTRDIGITS").map (·, "PYTHONINTMAXSTRDIGITS"))
  if !cf.given.contains "int_max_str_digits" then if let some (v, n) := digits then
    match v.toNat? with
    | some k => if k == 0 || (k ≥ 640 && k ≤ 0x7FFFFFFF) then cf := { cf with intMax := k } else return .error s!"config_init_int_max_str_digits: {n}: invalid limit; must be >= 640 or 0 for unlimited.\nPython runtime state: preinitialized"
    | none => return .error s!"config_init_int_max_str_digits: {n}: invalid limit; must be >= 640 or 0 for unlimited.\nPython runtime state: preinitialized"
  if let some e ← env "PYTHONIOENCODING" then
    let (enc, err) := match e.splitOn ":" with | [a] => (a, "") | a :: b => (a, ":".intercalate b) | [] => ("", "")
    cf := { cf with ioEnc := if enc.isEmpty || cf.given.contains "stdio_encoding" then cf.ioEnc else enc, ioErrors := if cf.given.contains "stdio_errors" then cf.ioErrors else if err.isEmpty then (if enc.isEmpty then cf.ioErrors else "strict") else err }
  let w := warnList cf.devMode cf.bytesWarning (envWarn ((← env "PYTHONWARNINGS").getD "")) cf.warnopts cf.sysWarn cf.ownWarn
  let known := [("default", 1), ("debug", 2), ("malloc", 3), ("malloc_debug", 4), ("pymalloc", 5), ("pymalloc_debug", 6)]
  if cf.allocator == 0 then if let some a ← env "PYTHONMALLOC" then
    let some n := known.lookup a | return .error "preconfig_init_allocator: PYTHONMALLOC: unknown allocator\nPython runtime state: preinitializing"
    cf := { cf with allocator := n }
  if cf.allocator == 0 && cf.devMode then cf := { cf with allocator := 2 }
  if let some d ← env "PYTHONPLATLIBDIR" then if cf.platlib == "lib" then cf := { cf with platlib := d }
  cf := { cf with
    faulthandler := cf.faulthandler || (!cf.given.contains "faulthandler" && ((x "faulthandler").isSome || (← on "PYTHONFAULTHANDLER") || cf.devMode))
    importTime := cf.importTime || (x "importtime").isSome || (← on "PYTHONPROFILEIMPORTTIME")
    noRanges := cf.noRanges || (x "no_debug_ranges").isSome || (← on "PYTHONNODEBUGRANGES")
    refCount := cf.refCount || (x "showrefcount").isSome
    mallocStats := cf.mallocStats || (← on "PYTHONMALLOCSTATS") }
  let frames ← match x "tracemalloc" with
    | some v => pure (some (v.getD "1", "-X tracemalloc=NFRAME"))
    | none => do pure ((← env "PYTHONTRACEMALLOC").map (·, "PYTHONTRACEMALLOC"))
  if !cf.given.contains "tracemalloc" then if let some (v, n) := frames then if !v.isEmpty then
    let some k := v.toNat? | return .error s!"config_init_tracemalloc: {n}: invalid number of frames\nPython runtime state: preinitialized"
    if k > 65535 then return .error s!"config_init_tracemalloc: {n}: invalid number of frames\nPython runtime state: preinitialized"
    cf := { cf with tracemalloc := k }
  let _ := exe
  return .ok { cf with warnopts := w }

/-- What `PyConfig` says of the program: a field and its value. -/
def progField (p : Program) : IO (Option (String × String)) := do
  match p with
  | .command c => return some ("run_command", c)
  | .module m => return some ("run_module", m)
  | .file f =>
    let rest := if f.startsWith "./" then (f.drop 2).toString else f
    if f.startsWith "/" then return some ("run_filename", f)
    return some ("run_filename", s!"{← IO.currentDir}/{rest}")
  | .stdin => return none

/-- The name of the program and its arguments, as the system gave them: bytes that are not UTF-8 are kept as lone surrogates. -/
def rawArgs (args : List String) : IO (Option String × List String) := do
  let b ← cmdline
  if b.size == 0 then return (none, args)
  let mut out := #[]
  let mut st := 0
  for i in [0:b.size] do
    if b[i]! == 0 then
      out := out.push (fsDecode (b.extract st i))
      st := i + 1
  if out.size ≤ args.length then return (none, args)
  return (out[out.size - args.length - 1]?, (out.extract (out.size - args.length) out.size).toList)

/-- The program `python`, called by this name, with these arguments. -/
def mainArgs (args : List String) (name : Option String := none) : IO UInt32 := do
  -- deeply nested programs recurse on it
  discard <| stackLimit 0 0x10200000
  let exe := (← IO.appPath).toString
  let name := (name.filter (!·.isEmpty)).getD exe
  match ← parseOpts name {} args with
  | .inr code => return code
  | .inl o =>
    if o.versions > 0 then
      IO.println (if o.versions > 1 then s!"Python {pyVersion} (main, Jan  1 2026, 00:00:00) [LeanPython, Lean {Lean.versionString}]" else s!"Python {pyVersion}")
      return 0
    match ← settle exe { (← withPth o.cf) with origArgv := (name :: args).toArray, programName := some name, run := ← progField o.prog } with
    | .error m => IO.eprint s!"Fatal Python error: {m}\n\nCurrent thread 0x0000000000000000 (most recent call first):\n  <no Python frame>\n"; return 1
    | .ok cf => runProgram o.prog cf

def main (args : List String) : IO UInt32 := do
  -- nobody but the runtime made threads yet
  countRuntime ((← osThreads ()).toNat - 1)
  let (name, args) ← rawArgs args
  mainArgs args name

end LeanPython.Cli
