/- Every module written in Lean, and the library written in Python that is embedded in the executable. -/
import LeanPython.VM.Native
import LeanPython.VM.Numbers
import LeanPython.VM.Containers
import LeanPython.VM.Lib.Functools
import LeanPython.VM.Lib.Collections
import LeanPython.VM.Lib.Itertools
import LeanPython.VM.Lib.Struct
import LeanPython.VM.Lib.Sre
import LeanPython.VM.Lib.Marshal
import LeanPython.VM.Lib.Thread
import LeanPython.VM.Lib.Ast
import LeanPython.VM.Lib.Math
import LeanPython.VM.Lib.Json
import LeanPython.VM.Lib.Random
import LeanPython.VM.Lib.Hashes
import LeanPython.VM.Lib.Socket
import LeanPython.VM.Lib.Ssl
import LeanPython.VM.Lib.Sqlite
import LeanPython.VM.Lib.Datetime
import LeanPython.VM.Lib.Dbm
import LeanPython.VM.Lib.Decimal
import LeanPython.VM.Lib.Ctypes
import LeanPython.VM.Lib.Readline
import LeanPython.VM.Lib.Csv
import LeanPython.VM.Lib.Asyncio
import LeanPython.VM.Lib.Misc
import LeanPython.VM.Lib.Scproxy
import LeanPython.VM.Lib.Tracemalloc
import LeanPython.VM.Lib.Fault
import LeanPython.VM.Lib.Interps
import LeanPython.VM.Lib.Zlib
import LeanPython.VM.Lib.Tokenize
import LeanPython.VM.Lib.Mmap
import LeanPython.VM.Lib.Cjk
import LeanPython.VM.Lib.Expat
import LeanPython.VM.Lib.Bz2
import LeanPython.VM.Lib.Lzma
import LeanPython.VM.Lib.Audioop
import LeanPython.VM.Lib.Opcode
import LeanPython.VM.Lib.Curses
import LeanPython.VM.Lib.Tkinter
import LeanPython.VM.Lib.Zoneinfo
import LeanPython.VM.Lib.Pickle
import LeanPython.VM.Lib.Lsprof
import LeanPython.VM.Lib.Small
import LeanPython.VM.Lib.Etree
import LeanPython.VM.Bytecode.CodeType
import LeanPython.VM.Bytecode.TestApi
import LeanPython.VM.Lib.InitConfig
import LeanPython.VM.Capi.Module
import LeanPython.VM.Capi.Small
import LeanPython.VM.Capi.Import
import LeanPython.VM.Capi.Priv
import LeanPython.VM.Capi.Time
import LeanPython.VM.Capi.Mem
import LeanPython.VM.Capi.Tracemalloc
import LeanPython.VM.Capi.State
import LeanPython.VM.Capi.Capsule
import LeanPython.VM.Capi.Weak
import LeanPython.VM.Capi.Buffer
import LeanPython.VM.Capi.Datetime
import LeanPython.VM.Capi.Tables
import LeanPython.VM.Capi.Os
import LeanPython.VM.Capi.Run
import LeanPython.VM.Capi.Subinterp
import LeanPython.VM.Lib.Vars
import LeanPython.VM.Capi.Collect
import LeanPython.VM.Capi.Frame
import LeanPython.VM.Capi.Watch
import LeanPython.VM.Capi.Observe
import LeanPython.VM.Capi.Debug
import LeanPython.VM.Capi.Pegen
import LeanPython.VM.Capi.Internal
import LeanPython.VM.Capi.Frozen
import PythonLib
set_option autoImplicit false

namespace LeanPython.VM

initialize
  -- `LEANPYTHON_LIB` takes the library from directories (separated by `:`) instead, to work on it without rebuilding
  if ((← IO.getEnv "LEANPYTHON_LIB").getD "").isEmpty then
    let mods := PythonLib.sources ++ PythonLib.cpythonSources
    let pkgs := mods.foldl (fun (s : Std.HashSet String) (n, _) => match (n.splitOn ".").dropLast with
      | [] => s
      | l => s.insert (".".intercalate l)) {}
    libPackages.set pkgs
    let ours (top : String) : Bool := top.startsWith "_" && top != "_sqlite3"
    replacements.set <| PythonLib.sources.foldl (fun s (n, _) => let top := (n.splitOn ".").headD ""; if ours top then s else s.insert top) {}
    -- the first source found for a module wins
    embedded.modify fun m => mods.foldl (fun m (n, s) => m.insertIfNew n s) m
    Vfs.lister.set do
      let pkgs ← libPackages.get
      return (← embedded.get).toArray.map (fun (n, s) => ("python3.12/" ++ n.replace "." "/" ++ (if pkgs.contains n then "/__init__.py" else ".py"), .text s))
        ++ (PythonLib.data ++ PythonLib.devData).map fun (n, s) => ("python3.12/" ++ n, .raw s)
  else
    -- what `importlib` starts from is always needed
    for d in ((← IO.getEnv "LEANPYTHON_LIB").getD "").splitOn ":" do
      for (_, n, _) in frozen.filter (!frozenLib.contains ·.2.1) do
        for suffix in ["/__init__.py", ".py"] do
          let f := d ++ "/" ++ n.replace "." "/" ++ suffix
          if !n.isEmpty then if ← System.FilePath.pathExists f then
            let s ← IO.FS.readFile f
            embedded.modify (·.insertIfNew n s)

end LeanPython.VM
