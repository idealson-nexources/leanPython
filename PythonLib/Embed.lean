/- Elaborator that reads the Python sources of the standard library at compile time. -/
import Lean
set_option autoImplicit false

namespace PythonLib
open Lean Elab Term Meta

/-- Module name of a library file: `os/path.py` is `os.path`, `os/__init__.py` is `os`. -/
def moduleName (dir file : String) : String :=
  let rel := String.ofList ((file.toList.drop (dir.length + 1)).take (file.length - dir.length - 4))
  let n := rel.replace "/" "."
  if n.endsWith ".__init__" then String.ofList (n.toList.take (n.length - 9)) else n

/-- Every `.py` file below `dir`, as (module name, source). -/
def readDir (dir : String) : IO (Array (String × String)) := do
  let files := (← System.FilePath.walkDir dir).filter (·.extension == some "py")
  let names : Array String := (files.map fun f => f.toString).qsort fun a b => decide (a < b)
  names.mapM fun (f : String) => return (moduleName dir f, ← IO.FS.readFile f)

/-- `python_sources% "dir"`: the sources below `dir` (relative to this file) as an array. -/
elab "python_sources% " dir:str : term => do
  let here := (System.FilePath.mk (← getFileName)).parent.getD "."
  let mods ← readDir (here / dir.getString).toString
  let entries ← mods.mapM fun (n, s) => mkAppM ``Prod.mk #[mkStrLit n, mkStrLit s]
  mkArrayLit (← mkAppM ``Prod #[mkConst ``String, mkConst ``String]) entries.toList

/-- Every other file below `dir`, as (path, bytes as characters below 256). -/
def readData (dir : String) : IO (Array (String × String)) := do
  -- `.pickle`: grammars cached by runs of `lib2to3`
  let files := (← System.FilePath.walkDir dir).filter fun f => !["py", "pyc", "pickle"].any (f.extension == some ·)
  let mut out := #[]
  let names : Array String := (files.map fun f => f.toString).qsort fun a b => decide (a < b)
  for f in names do
    if ← System.FilePath.isDir f then continue
    let b ← IO.FS.readBinFile f
    out := out.push (String.ofList (f.toList.drop (dir.length + 1)), b.foldl (fun (s : String) x => s.push (Char.ofNat x.toNat)) "")
  return out

/-- `python_data% "dir"`: the files below `dir` that are not sources, as an array. -/
elab "python_data% " dir:str : term => do
  let here := (System.FilePath.mk (← getFileName)).parent.getD "."
  let entries ← (← readData (here / dir.getString).toString).mapM fun (n, s) => mkAppM ``Prod.mk #[mkStrLit n, mkStrLit s]
  mkArrayLit (← mkAppM ``Prod #[mkConst ``String, mkConst ``String]) entries.toList

end PythonLib
