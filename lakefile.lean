import Lake
open System Lake DSL

/-- How often each part of the program runs, for clang: `docs/next-speed.md`, "The profile". Made again by `tests/speed/profile/make.py`. -/
def profile : FilePath := __dir__ / "tools" / "profile" / "linux-x86_64.profdata"

/-- A hash of the profile, if the program is compiled with it: the file is there, the system is the one where it was made, and `LEANPYTHON_PROFILE`
is not empty. Read each time Lake runs, and not once when this file is compiled. clang stops, or crashes, on a file that is cut short: hence the look at how it begins. -/
unsafe def readProfile (_ : Unit) : Option UInt64 := unsafeBaseIO <| do
  if !(Platform.target.startsWith "x86_64" && !Platform.isOSX && !Platform.isWindows) || (← IO.getEnv "LEANPYTHON_PROFILE") == some "" then return none
  match ← (IO.FS.readBinFile profile).toBaseIO with
  | .ok b => return if b.extract 0 8 == ⟨#[0xff, 0x6c, 0x70, 0x72, 0x6f, 0x66, 0x69, 0x81]⟩ then some (hash b) else none
  | .error _ => return none
@[implemented_by readProfile] opaque profileHash (_ : Unit) : Option UInt64

package LeanPython where
  version := v!"0.1.0"
  testDriver := "LeanPythonTest"
  -- With `LAKE_ARTIFACT_CACHE`, clang would get `artifacts/HASH.c`: the profile knows a `static` function as `Gc.c;name`, and these would lose theirs without a word.
  -- The files are put (hard links) where they are without that cache. `make.py --check` looks at it.
  restoreAllArtifacts := true
  -- The path is no part of what Lake compares, so that two clones can share their results; the hash is: another profile, another program.
  -- (`…PROFILED` and not `…PROFILE`, its first name: objects compiled under the names of the cache, see above, are not taken from it any more.)
  weakLeancArgs := if (profileHash ()).isSome then #[s!"-fprofile-use={profile}", "-Wno-profile-instr-out-of-date", "-Wno-profile-instr-unprofiled"] else #[]
  moreLeancArgs := match profileHash () with
    | some h => #["-mllvm", "-static-func-full-module-prefix=false", "-mllvm", "-pgso=false", s!"-DLEANPYTHON_PROFILED={h}"]
    | none => #[]

@[default_target]
lean_lib LeanPython where
  precompileModules := true

/- Standard library modules written in Python, embedded at compile time. -/
input_dir pythonSources where
  path := "PythonLib"
  text := true
  filter := PathPat.path (StrPat.endsWith ".py")

/- Data files of the same library. -/
input_dir pythonData where
  path := "PythonLib/cpython"
  filter := .not (PathPat.path (StrPat.endsWith ".py"))

lean_lib PythonLib where
  needs := #[`@/pythonSources, `@/pythonData]
  precompileModules := true

lean_lib LeanPythonTest where
  globs := #[`LeanPythonTest.+]

/-- Apple's linker, of the command line tools: Lean's own does not know `-stack_size`. -/
def appleLinker : FilePath := "/Library/Developer/CommandLineTools/usr/bin/ld"
def hasAppleLinker : Bool := run_io appleLinker.pathExists

/-- The oldest macOS that runs what we build, as in `_dev` (`MACOSX_DEPLOYMENT_TARGET`); Lean writes 99.0. -/
def oldestMac : String := "11.0"

/-- Only the C API is seen from outside: a library that the program loads must not be hidden by the one of the same kind that Lean has put in the program (OpenSSL). -/
def onlyCApi : Array String := #[s!"-mmacosx-version-min={oldestMac}", "-Wl,-exported_symbol,_Py*", "-Wl,-exported_symbol,__Py*"]

/- The C API is for the extension modules that the program loads. On macOS the first stack has the size that is written in the program (256 MB):
no limit can make it longer later. -/
@[default_target]
lean_exe leanPython where
  root := `Main
  moreLinkArgs := if Platform.isOSX then onlyCApi ++ (if hasAppleLinker then #[s!"--ld-path={appleLinker}", "-Wl,-stack_size,0x10000000"] else #[])
    else #["-Wl,--export-dynamic-symbol=Py*", "-Wl,--export-dynamic-symbol=_Py*", "-Wl,--wrap=initialize_libuv", "-Wl,--defsym=__wrap_initialize_libuv=leanpython_no_event_loop"]

/- `lake build libpython`: the interpreter as a shared library, for programs that embed it.
Lean's static runtime can only go into programs: its shared one (`libleanshared`) is used here. -/
lean_exe libpython where
  root := `LibPython
  exeName := if Platform.isOSX then "libpython3.12.dylib" else "libpython3.12.so.1.0"
  moreLinkArgs := if Platform.isOSX then onlyCApi ++ #["-dynamiclib", "-lleanshared", "-Wl,-install_name,@rpath/libpython3.12.dylib", "-Wl,-rpath,@loader_path"]
    else #["-shared", "-lleanshared", "-Wl,-soname,libpython3.12.so.1.0", "-Wl,-Bsymbolic-functions",
      "-Wl,--version-script=tools/libpython.map", "-Wl,-rpath,$ORIGIN"]
