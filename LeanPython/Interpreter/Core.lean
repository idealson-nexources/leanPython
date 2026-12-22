/- Entry points: run a program from source text or from a file. -/
import LeanPython.VM.Lib

set_option autoImplicit false

namespace LeanPython.Interpreter

open LeanPython.VM

/-- Forget everything a previous run left behind, keeping loaded library modules. -/
def reset (path : Array String) (argv : List String) : BaseIO Unit := do
  curPos.set 0
  tbDone.set false
  curExc.set .none
  depth.set 0
  recLimit.set 1000
  curFrame.set none
  reprStack.set #[]
  traceFn.set .none
  profFn.set .none
  importing.set []
  let lib ← embedded.get
  let nat ← natives.get
  modDict sysModules fun d => Dict.ofStrs (d.items.toList.filterMap fun (k, v) => match k with
    | .str s => if s == "builtins" || nat.contains s || lib.contains s then some (s, v) else none
    | _ => none)
  (searchPath.ref (Array Value)).set (path.map .str)
  modDict builtinsD (·.eraseStr "_")
  if let some (.module d) := (← rdDict sysModules).getStr? "sys" then
    if let some (.list r) := (← rdDict d).getStr? "argv" then (r.ref (Array Value)).set (argv.map Value.str).toArray

/-- Run `source` as `__main__`. -/
def runMain (source : String) (file : String) (argv : List String) : M Unit := do
  let d ← newModule "__main__" (if file.startsWith "<" then none else some file) false
  modDict d (·.setStr "__package__" .none)
  modDict sysModules (·.setStr "__main__" (.module d))
  modDict (← match ← importModule "sys" with | .module r => pure r | _ => mkU Dict.empty) (·.setStr "argv" (← mkList (argv.map Value.str).toArray))
  let r ← (do discard <| runModule (← parseCode source file) d : M Unit).toBaseIO
  -- the traceback of an uncaught exception is shown before exit handlers run
  match r with
  | .ok _ => atExit
  | .error e => throw e
where
  atExit : M Unit := do
    if let some m := (← rdDict sysModules).getStr? "atexit" then discard <| callMeth m "_run_exitfuncs" #[]

def dirOfFile (p : String) : String :=
  let d := ((System.FilePath.mk p).parent.map (·.toString)).getD "."
  if d.isEmpty then "." else d

/-- Interpret a Python source string, returning the lines it printed (each with its newline) or the error that
stopped it (`"TypeError: …"`). With `filePath`, its directory is searched for imports. -/
def interpret (source : String) (filePath : Option String := none) : IO (Except String (List String)) := do
  reset (filePath.map dirOfFile).toArray [filePath.getD ""]
  capture.set (some #[])
  let r ← (runMain source (filePath.getD "<string>") [filePath.getD ""]).toBaseIO
  let out := ((← capture.get).getD #[]).foldl (· ++ ·) ""
  capture.set none
  match r with
  | .ok _ => return .ok (lines out)
  | .error e =>
    match ← (formatExc.headline e).toBaseIO with
    | .ok m => return .error m
    | .error _ => return .error "unprintable exception"
where
  lines (s : String) : List String :=
    match (s.splitOn "\n").reverse with
    | last :: init => (init.map (· ++ "\n")).reverse ++ (if last.isEmpty then [] else [last])
    | [] => []

/-- Source and file name of the module that `-m name` runs. -/
def findModule (name : String) : IO (Option (String × String)) := do
  let lib ← embedded.get
  for n in [name ++ ".__main__", name] do
    if let some s := lib[n]? then return some (s, s!"<frozen {n}>")
    if let some (f, pkg) ← fileIn "" n false then
      if !pkg then return some (← IO.FS.readFile f, f)
  return none

/-- Run a program as `python file args…` does; returns the exit status. -/
def runProgram (source file : String) (path : String) (argv : List String) : IO UInt32 := do
  let extra := match ← IO.getEnv "PYTHONPATH" with
    | some p => (p.splitOn ":").filter (!·.isEmpty)
    | none => []
  reset (path :: extra).toArray argv
  let r ← (runMain source file argv).toBaseIO
  let out ← IO.getStdout
  match r with
  | .ok _ => out.flush; return 0
  | .error e =>
    out.flush
    if ← isExc e "SystemExit" then
      match (← excArgs e)[0]?.getD .none with
      | .none => return 0
      | .int n => return (n % 256).toNat.toUInt32
      | .bool b => return if b then 1 else 0
      | v =>
        match ← (strV v).toBaseIO with
        | .ok s => IO.eprintln s
        | .error _ => pure ()
        return 1
    match ← (formatExc e).toBaseIO with
    | .ok s => IO.eprint s
    | .error _ => IO.eprintln "unprintable exception"
    return 1

end LeanPython.Interpreter
