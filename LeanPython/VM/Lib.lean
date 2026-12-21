/- Makes the library modules written in Python importable. -/
import LeanPython.VM.Native
import PythonLib
set_option autoImplicit false

namespace LeanPython.VM

initialize
  -- `LEANPYTHON_LIB` takes the library from a directory instead, to work on it without rebuilding
  let mods ← match ← IO.getEnv "LEANPYTHON_LIB" with
    | some dir => PythonLib.readDir dir
    | none => pure PythonLib.sources
  embedded.modify fun m => mods.foldl (fun m (n, s) => m.insert n s) m

end LeanPython.VM
