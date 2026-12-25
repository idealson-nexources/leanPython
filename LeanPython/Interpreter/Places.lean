/- Where the interpreter finds itself: `Modules/getpath.py` (its part for POSIX), for a program in C that gives a home, stands beside `pyvenv.cfg`, or
beside `pybuilddir.txt`. In all other cases the places are those of the installation (`initSys`). -/
import LeanPython.VM.Lib

set_option autoImplicit false

namespace LeanPython.Interpreter

open LeanPython.VM LeanPython.VM.Ffi

/-- `VPATH`, as in `_dev/files/Makefile`: the sources, seen from the directory of a build (not there for macOS). -/
def vpath : String := plat "/usr/src/python3.12" ""

private def dirname (p : String) : String := "/".intercalate (p.splitOn "/").dropLast
private def basename (p : String) : String := (p.splitOn "/").getLast!
/-- `joinpath`: an absolute part forgets those before it; the result is normal (`_Py_normpath`). -/
def joined (parts : List String) : String :=
  let p := parts.foldl (fun out x => if x.startsWith "/" then x else if x.isEmpty then out else if out.isEmpty then x else out ++ "/" ++ x) ""
  let top := p.startsWith "/"
  let kept := (p.splitOn "/").foldl (init := (#[] : Array String)) fun out x =>
    if x.isEmpty || x == "." then out
    else if x == ".." then (if out.isEmpty || out.back! == ".." then (if top then out else out.push x) else out.pop)
    else out.push x
  let s := "/".intercalate kept.toList
  if top then (if p.startsWith "//" && !p.startsWith "///" then "//" else "/") ++ s else if s.isEmpty then "." else s
private def absolute (p : String) : BaseIO String := do
  if p.startsWith "/" then return p
  let p := if p.startsWith "./" then (p.drop 2).toString else p
  match ← IO.currentDir.toBaseIO with
  | .ok d => return if p.isEmpty || p == "." then d.toString else d.toString ++ "/" ++ p
  | .error _ => return p
/-- Links to the file are followed, not those in the names of its directories. -/
private def followed (p : String) : BaseIO String := do
  let mut p := p
  for _ in [0:40] do
    let next : M (Option String) := do
      let b ← roomM 4096
      let n ← ci "readlink" #[Ffi.z (← Ffi.fsEncode p), .b b, .i 4096]
      return if n <= 0 then none else some (fsDecode (b.extract 0 n.toNat))
    match ← next.toBaseIO with
    | .ok (some t) => p := if t.startsWith "/" then t else joined [dirname p, t]
    | _ => return p
  return p
/-- The lines of a small file of settings; none if it cannot be read. -/
private def linesOf (p : String) : BaseIO (Option (List String)) := do
  match ← (IO.FS.readBinFile p).toBaseIO with
  | .error _ => return none
  | .ok b =>
    if b.size == 0 then return some []
    let text := (String.fromUTF8? b).getD (fsDecode b)
    let ls := (text.splitOn "\n").map fun l => (l.dropEndWhile (· == '\r')).toString
    return some (if text.endsWith "\n" then ls.dropLast else ls)
private partial def searchUp (d : String) (test : String → BaseIO Bool) : BaseIO (Option String) := do
  if d.isEmpty then return none
  if ← test d then return some d
  searchUp (dirname d) test

/-- What `getpath.py` finds, and whether the program runs from the directory of a build; none when nothing asks for other places than those of the
installation. `env` are the entries of `PYTHONPATH`, `library` the directories that hold our library. -/
def findPlaces (cf : Config) (exe : String) (env library : Array String) : BaseIO (Option (Places × Bool)) := do
  if cf.bare || (!cf.embedded && cf.home.isSome) then return none
  let installed := dirname (dirname (← realExecutable.get))
  let sub := cf.platlib ++ "/python3.12"
  -- the library is in the binary: the installation has what the landmarks stand for
  let hasLibrary (d : String) : BaseIO Bool := do
    if d == installed then return true
    isFile (joined [d, sub, "os.py"]) <||> isFile (joined [d, sub, "os.pyc"])
  let isDir (d : String) : BaseIO Bool := (System.FilePath.mk d).isDir
  let mut exeDir := ""
  let mut realDir := ""
  if exe.isEmpty then
    exeDir := ← absolute "."
    realDir := exeDir
  let mut baseExe := cf.gave.baseExe
  let mut venv := false
  if cf.embedded && cf.home.isNone then
    let near := if exeDir.isEmpty then dirname exe else exeDir
    let found ← match ← linesOf (joined [dirname near, "pyvenv.cfg"]) with
      | some l => pure (some l)
      | none => linesOf (joined [near, "pyvenv.cfg"])
    let home := (found.getD []).findSome? fun l => match l.splitOn "=" with
      | k :: v@(_ :: _) => if k.trimAscii.toString.toLower == "home" then some ("=".intercalate v).trimAscii.toString else none
      | _ => none
    if let some home := home then
      venv := true
      exeDir := home
      realDir := home
      if baseExe.isEmpty then
        let real ← followed exe
        if real != exe then baseExe := real
        else
          baseExe := joined [home, basename exe]
          if !(← isFile baseExe) then
            for n in ["python3", "python3.12"] do
              if n != basename exe then if ← isFile (joined [home, n]) then
                baseExe := joined [home, n]
                break
  if baseExe.isEmpty then baseExe := exe
  let real ← followed baseExe
  if exeDir.isEmpty then
    exeDir := dirname real
    realDir := exeDir
  -- a build that is not installed
  let mut prefix_ := cf.gave.prefix_
  let mut execPrefix := cf.gave.execPrefix
  let mut stdlib := ""
  let mut platstdlib := ""
  let mut build := false
  if (!cf.homeSet && !realDir.isEmpty) || cf.isBuild > 0 then
    if let some ls ← linesOf (joined [realDir, "pybuilddir.txt"]) then
      build := true
      platstdlib := match ls with | l :: _ => joined [realDir, l] | [] => realDir
      let top := joined [realDir, vpath]
      let source ← searchUp top fun d => isFile (joined [d, "Lib/os.py"])
      stdlib := joined [source.getD top, "Lib"]
      if prefix_.isEmpty then prefix_ := source.getD ""
      if execPrefix.isEmpty then execPrefix := top
  if !build && !venv && cf.home.isNone then return none
  if let some h := cf.home then
    let parts := h.splitOn ":"
    prefix_ := parts.head!
    execPrefix := if parts.length > 1 then ":".intercalate (parts.drop 1) else prefix_
    stdlib := ""
  if prefix_.isEmpty then
    if let some d ← searchUp exeDir fun d => isFile (joined [d, cf.platlib, "python312.zip"]) then
      prefix_ := d
      stdlib := joined [d, sub]
      if !(← isDir stdlib) then stdlib := ""
  if prefix_.isEmpty then
    if let some d ← searchUp exeDir hasLibrary then
      prefix_ := d
      if stdlib.isEmpty then stdlib := joined [d, sub]
  if prefix_.isEmpty then prefix_ := installed
  if execPrefix.isEmpty then
    let dynload (d : String) : BaseIO Bool := do if d == installed then return true else isDir (joined [d, sub, "lib-dynload"])
    execPrefix := (← searchUp exeDir dynload).getD installed
  let mut paths := #[]
  for p in env do paths := paths.push (← absolute p)
  paths := paths.push (joined [if build then installed else prefix_, cf.platlib, "python312.zip"])
  if stdlib.isEmpty then stdlib := joined [prefix_, sub]
  if platstdlib.isEmpty then platstdlib := joined [execPrefix, sub, "lib-dynload"]
  paths := paths.push stdlib
  -- where CPython would find no library and stop, there is still the one of the binary
  if !(← paths.anyM fun d => pure (library.contains d) <||> isFile (d ++ "/os.py") <||> isFile (d ++ "/os.pyc")) then paths := paths ++ library
  paths := paths.push platstdlib
  if build then
    prefix_ := if cf.gave.prefix_.isEmpty then installed else cf.gave.prefix_
    execPrefix := if cf.gave.execPrefix.isEmpty then installed else cf.gave.execPrefix
  let or_ (a b : String) : String := if a.isEmpty then b else a
  return some ({
    paths := cf.paths.getD paths, stdlib, exe, baseExe, prefix_, execPrefix
    basePrefix := or_ cf.gave.basePrefix prefix_, baseExecPrefix := or_ cf.gave.baseExecPrefix execPrefix }, build)

end LeanPython.Interpreter
