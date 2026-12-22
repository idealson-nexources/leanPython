/- Makes the library modules written in Python importable. -/
import LeanPython.VM.Native
import PythonLib
set_option autoImplicit false

namespace LeanPython.VM

initialize
  -- `LEANPYTHON_LIB` takes the library from directories (separated by `:`) instead, to work on it without rebuilding
  let mods ← match ← IO.getEnv "LEANPYTHON_LIB" with
    | some dirs => do pure (← (dirs.splitOn ":").toArray.mapM fun d => PythonLib.readDir d).flatten
    | none => pure PythonLib.sources
  -- the first source found for a module wins
  let pkgs := mods.foldl (fun (s : Std.HashSet String) (n, _) => match (n.splitOn ".").dropLast with
    | [] => s
    | l => s.insert (".".intercalate l)) {}
  libPackages.set pkgs
  embedded.modify fun m => mods.foldl (fun m (n, s) => m.insertIfNew n s) m

end LeanPython.VM
