/- Entry points: start the interpreter and run a program from source text or from a file. -/
import LeanPython.VM.Lib
import LeanPython.Interpreter.Places
import Std.Sync.Mutex

set_option autoImplicit false

namespace LeanPython.Interpreter

open LeanPython.VM LeanPython.VM.Ffi

/-- What the command line asks for. -/
inductive Program where
  | command (src : String)
  | module (name : String)
  | file (path : String)
  | stdin

/-- Forget everything a previous run left behind. -/
def reset : BaseIO Unit := do
  curPos.set 0
  tbDone.set false
  curExc.set .none
  depth.set 0
  curFrame.set none
  reprStack.set #[]
  traceFn.set .none
  profFn.set .none
  importing.set []
  warmMod.set .none
  finalizing.set false
  modDict sysModules fun _ => Dict.ofStrs [("builtins", .module builtinsD)]
  modDict builtinsD (·.eraseStr "_")

/-- Make the main interpreter new after its end: nothing of its own is left, the classes are again as they were, and the built-in names
are those of the first start. -/
def renew : BaseIO Unit := do
  swapPatched
  for part in ← interpParts.get do part.renew
  let names ← builtinsNew.get
  modDict builtinsD fun _ => names

/-- Entries of `sys.path` for the library. -/
def libPath : BaseIO (Array String) := do
  match ← IO.getEnv "LEANPYTHON_LIB" with
  | none | some "" => return #[← libRoot.get]
  | some dirs => return ((dirs.splitOn ":").filter (!·.isEmpty)).toArray

/-- `sys.path` at the start. -/
initialize libraryPath : Cell (Array String) ← mkCell #[]
/-- What stands before it because of the way the program was started; a sub-interpreter has it too. -/
initialize programPath : Cell (Option String) ← mkCell none
/-- The names of `builtins` in the order in which CPython stores them: a list of them has it, and the name that is proposed after a `NameError` is
the first of the nearest ones. -/
def builtinNames : List String := (" ".intercalate [
  "__name__ __doc__ __package__ __loader__ __spec__ __build_class__ __import__ abs all any ascii bin breakpoint callable chr compile delattr dir divmod",
  "eval exec format getattr globals hasattr hash hex id input isinstance issubclass iter aiter len locals max min next anext oct ord pow print repr round",
  "setattr sorted sum vars None Ellipsis NotImplemented False True bool memoryview bytearray bytes classmethod complex dict enumerate filter float",
  "frozenset property int list map object range reversed set slice staticmethod str super tuple type zip __debug__ BaseException BaseExceptionGroup",
  "Exception GeneratorExit KeyboardInterrupt SystemExit ArithmeticError AssertionError AttributeError BufferError EOFError ImportError LookupError",
  "MemoryError NameError OSError ReferenceError RuntimeError StopAsyncIteration StopIteration SyntaxError SystemError TypeError ValueError Warning",
  "FloatingPointError OverflowError ZeroDivisionError BytesWarning DeprecationWarning EncodingWarning FutureWarning ImportWarning",
  "PendingDeprecationWarning ResourceWarning RuntimeWarning SyntaxWarning UnicodeWarning UserWarning BlockingIOError ChildProcessError ConnectionError",
  "FileExistsError FileNotFoundError InterruptedError IsADirectoryError NotADirectoryError PermissionError ProcessLookupError TimeoutError",
  "IndentationError IndexError KeyError ModuleNotFoundError NotImplementedError RecursionError UnboundLocalError UnicodeError BrokenPipeError",
  "ConnectionAbortedError ConnectionRefusedError ConnectionResetError TabError UnicodeDecodeError UnicodeEncodeError UnicodeTranslateError ExceptionGroup",
  "EnvironmentError IOError open"]).splitOn " "
def orderBuiltins : BaseIO Unit := modDict builtinsD fun d =>
  let d := d.setStr "__package__" (.lit "")
  let first := builtinNames.foldl (init := Dict.empty) fun o n => o.setStr n ((d.getStr? n).getD .none)
  d.items.foldl (init := first) fun o (k, v) => match k with | .str n => if (first.getStr? n).isSome then o else o.setStr n v | _ => o
/-- `sys` and the built-in names: enough to run code that imports nothing (`_init_main = 0`). -/
def startCore (path : Array String) : M Unit := do
  reset
  orderBuiltins
  builtinsNew.set (← rdDict builtinsD)
  libraryPath.set path
  givenTable.set none
  initSys path
  warnDefaultEnc.set (← config.get).warnEncoding
/-- `site` is being loaded: an exception that comes from there, `SystemExit` too, stops the start (`init_import_site`). -/
initialize inSite : Cell Bool ← mkCell false
def loadSite : M Unit := do
  inSite.set true
  discard <| importModule "site"
  inSite.set false
def siteFault : String := "Failed to import the site module"
/-- The rest: the standard streams and the built-in names that `site` adds. -/
def startMain : M Unit := do
  if (← config.get).devMode then devCheck.set (some checkNames)
  initStreams
  running.set true
  modDict builtinsD (·.setStr "__debug__" (.bool ((← config.get).optimize == 0)))
  let cf ← config.get
  if cf.tracemalloc > 0 then Tracemalloc.start cf.tracemalloc
  if !cf.noSite then loadSite
  if !cf.warnopts.isEmpty then discard <| importModule "warnings"
  if cf.faulthandler then
    try
      discard <| callMeth (← importModule "faulthandler") "enable" #[]
      -- the handlers of `faulthandler` are in place before `signal` looks for the first time, in CPython
      sigHandlers.modify fun a => Fault.fatal.foldl (fun a n => a.set! n .none) a
    catch _ => pure ()
/-- Prepare the interpreter for a program. -/
def start (path : Array String) : M Unit := do
  startCore path
  startMain

def newMain (file : Option String) : M U := do
  let d ← newModule "__main__" file false
  let notes ← mkDict Dict.empty
  modDict d fun d => ((d.setStr "__package__" .none).setStr "__annotations__" notes).setStr "__builtins__" (.module builtinsD)
  if file.isSome then modDict d (·.setStr "__cached__" .none)
  modDict sysModules (·.setStr "__main__" (.module d))
  return d

def dirOfFile (p : String) : String :=
  let d := ((System.FilePath.mk p).parent.map (·.toString)).getD ""
  if d.isEmpty && p.startsWith "/" then "/" else d

/-- Call `f` of a module if it is loaded; errors are reported and dropped. -/
def finishWith (m f : String) : M Unit := do
  if let some md := (← rdDict sysModules).getStr? m then
    if let some g ← tryAttr md f then
      try discard <| call g #[]
      catch e => (← unraisableHook.get) e "Exception ignored in: " g

def flushStd : M Bool := do
  let mut ok := true
  for n in ["stdout", "stderr"] do
    let f ← stdNow n
    if f matches .none then continue
    try
      if !(← truthy ((← tryAttr f "closed").getD (.bool false))) then discard <| callMeth f "flush" #[]
    catch e =>
      if n == "stdout" then (← unraisableHook.get) e "Exception ignored in: " f; ok := false
  return ok

/-- Does the guard own a Lean object, and not a reference to an object of C, which has its own finalizer? -/
@[extern c inline "({ extern lean_object* lp_owner_free(size_t); (uint8_t)(lean_to_external(#1)->m_class->m_finalize == (void(*)(void*))lp_owner_free); })"]
private opaque ownsLean (g : @& Guard) : Bool

/-- What the threads that go on (daemons) hold: they stop where they are, and nothing of it ends, as in CPython. Some modules lose their names all the same
(`shut`): `sys`, `builtins`, and those that a thread knows as objects; what only these names hold does end. A module of which a thread knows the
dictionary alone, by a function, keeps it. By key (`heapKey`); and what gives the memory of this back. -/
def heldByThreads : M ((USize → BaseIO Bool) × BaseIO Unit) := do
  let mut roots : Array Value := #[]
  for (_, s) in (← states.get).toList do
    let mut at_ := s.frame
    repeat
      let some f := at_ | break
      roots := (roots ++ (← f.locals.get)).push (← globalsOf f.globals f.builtins)
      if let some u := f.ns then roots := roots.push (.dict u)
      at_ := f.back
  if roots.isEmpty then return (fun _ => pure false, pure ())
  let shut : Cell (Std.HashSet USize) ← mkCell ([sysModules, sysD, builtinsD].foldl (fun s r => s.insert r.addr) {})
  let (seen, _) ← reach roots (fun v => do if let .module r := v.prim then shut.modify (·.insert r.addr)) (← shut.get) false
  seen.free
  let (held, all) ← reach roots (fun _ => pure ()) (← shut.get) false
  -- without the memory to know, nothing ends
  return (fun k => if all then held.has k else pure true, held.free)

/-- Run the finalizers of the objects that the modules still reach, while everything they may use is still there, except of those that threads hold. -/
def sweep (held : USize → BaseIO Bool := fun _ => pure false) : M Unit := do
  if !(← anyDel.get) then return
  let mods := (← rdDict sysModules).items.filter fun (k, _) => !(k matches .str "sys" | .str "builtins")
  let main := mods.filter fun (k, _) => k matches .str "__main__"
  let dying ← mkCell #[]
  let (seen, _) ← reach ((main ++ mods).map (·.2)) fun v => do
    if let .obj (.cls c) d (.owned g _) := v then if ownsLean g then if !(← rdCls c).builtin then if !(← held d.addr) then dying.modify (·.push (v, g))
  seen.free
  let own := (← rdDict sysD).items.filterMap fun (_, v) => match v with | .obj _ _ (.owned g _) => some g.addr | _ => none
  for (v, g) in ← dying.get do
    disarm g
    if let .obj c _ _ := v then
      if let some f := ← lookupMro c "__del__" then
        -- `sys` is gone, and with it the way to report errors, when its own names are cleared
        let quiet := own.contains g.addr
        try discard <| call (← bind f v c) #[] catch e => if !quiet then (← unraisableHook.get) e "Exception ignored in: " f

/-- End of a sub-interpreter: the objects held by its modules, while the rest is there. -/
initialize Capi.interpStop.set do
  discard <| flushStd
  sweep
  runPending
  -- finalizers of the cycles that nothing reaches any more, and of what suspended generators hold
  if (← anyDel.get) || !(← legacyClasses.get).isEmpty then discard <| collect 2 false
  (← gcEnd.get)
  for (_, m) in (← rdDict sysModules).items.reverse do
    if let .module d := m.prim then
      if d.addr != sysD.addr && d.addr != builtinsD.addr then
        for priv in [true, false] do
          for (k, _) in (← rdDict d).items do
            if let .str k := k then
              if k != "__builtins__" && (k.startsWith "_" && !k.startsWith "__") == priv then modDict d (·.setStr k .none)
        runPending
  discard <| flushStd

/-- End of the program: threads, exit functions, then the objects still held by its modules. -/
def finish : M Bool := do
  pending
  finishWith "threading" "_shutdown"
  runExitFns
  let ok ← flushStd
  finalizing.set true
  -- the other threads stop at their next turn; this one may not be the first one, when a program in C ends the interpreter
  mainThread.set (← ident)
  curExc.set .none
  -- nothing in Python answers the signals any more: those that it did do what the system says (`_PySignal_Fini`)
  let handlers ← sigHandlers.get
  for i in [1:handlers.size] do if ← isCallable handlers[i]! then sigInstall i 0
  sigHandlers.modify (·.map fun _ => .none)
  if let some (.module d) := (← rdDict sysModules).getStr? "__main__" then
    -- as `Py_FinalizeEx`: first the cycles that nothing reaches any more
    let heard ← if ← gcEnabled.get then (← gcHeard.get) else do gcTell.set fun _ _ _ _ => pure (); pure false
    if heard || (← anyDel.get) || !(← legacyClasses.get).isEmpty then
      -- nothing is to be anchored for collections that will not come (`Gc.anchor`)
      Gc.base.set (1 <<< 60)
      discard <| collect 2 false
    -- then what the modules hold
    Gc.noDesk
    let (held, forget) ← heldByThreads
    sweep held
    pending
    (← gcEnd.get)
    -- the names of the main module go away, private ones first
    if !(← held d.addr) then for priv in [true, false] do
      for (k, _) in (← rdDict d).items do
        if let .str k := k then
          if k != "__builtins__" && (k.startsWith "_" && !k.startsWith "__") == priv then modDict d (·.setStr k .none)
    forget
    pending
  (← signalHook.get)
  let ok2 ← flushStd
  return ok && ok2

/-- Show the exception that ended the program through `sys.excepthook`. -/
def report (e : Value) : M Unit := do
  try discard <| callMeth (← stdNow "stdout") "flush" #[] catch _ => pure ()
  modDict sysD fun d => ((d.setStr "last_type" (typeOf e)).setStr "last_value" e).setStr "last_exc" e
  modDict sysD (·.setStr "last_traceback" ((← tryAttr e "__traceback__").getD .none))
  match (← rdDict sysD).getStr? "excepthook" with
  | none =>
    toStderr "sys.excepthook is missing\n"
    showExc e (← stdNow "stderr")
  | some h =>
    let tb := (← tryAttr e "__traceback__").getD .none
    try audit "sys.excepthook" #[h, typeOf e, e, tb]
    catch e2 =>
      if ← isExc e2 "RuntimeError" then return
      (← unraisableHook.get) e2 "Exception ignored in audit hook" .none
    try discard <| call h #[typeOf e, e, tb]
    catch e2 =>
      if ← isExc e2 "SystemExit" then throw e2
      toStderr "Error in sys.excepthook:\n"
      showExc e2 (← stdNow "stderr")
      toStderr "\nOriginal exception was:\n"
      showExc e (← stdNow "stderr")

/-- Fill the sub-interpreter that was just made: `sys`, `builtins`, the streams, `site` and `__main__`. -/
initialize Capi.interpStart.set do
  let fill : M Unit := do
    warmMod.set .none
    let fresh ← builtinsNew.get
    modDict builtinsD fun _ => fresh
    modDict sysModules fun _ => Dict.ofStrs [("builtins", .module builtinsD)]
    initSys (← libraryPath.get)
    initStreams
    let cf ← config.get
    modDict builtinsD (·.setStr "__debug__" (.bool (cf.optimize == 0)))
    if !cf.noSite then discard <| importModule "site"
    if !cf.warnopts.isEmpty then discard <| importModule "warnings"
    if let some p := ← programPath.get then
      if let some (.list l) := (← rdDict sysD).getStr? "path" then (l.ref (Array Value)).modify fun a => #[mkText p] ++ a
    discard <| newMain none
  -- who asked for it only learns that it failed; an exit ends the program from here, as `PyErr_PrintEx` does in `new_interpreter`
  try fill catch e =>
    if ← isExc e "SystemExit" then Capi.printExc e false else try report e catch _ => pure ()
    throw e

/-- `SystemExit` ended the program. -/
initialize exited : Cell Bool ← mkCell false
/-- Run a program to its end and return its exit status. -/
def runToEnd (act : M Unit) : BaseIO UInt32 := do
  exited.set false
  let body : M (UInt32 × Bool) := do
    try act; return (0, false)
    catch e =>
      if ← isExc e "SystemExit" then exited.set true; return (← sysExitCode e, false)
      try report e
      catch e2 => if ← isExc e2 "SystemExit" then return (← sysExitCode e2, false)
      return (1, ← isExc e "KeyboardInterrupt")
  let all : M UInt32 := do
    let (code, intr) ← body
    let ok ← try finish catch e => (do if ← isExc e "SystemExit" then pure true else throw e)
    if intr then
      -- let the parent process see the signal
      discard <| Ffi.c "signal" #[.i 2, .i 0]
      discard <| Ffi.c "raise" #[.i 2]
      return 130
    return if ok then code else 120
  match ← all.toBaseIO with
  | .ok n => return n
  | .error _ => return 1

def runSource (src : String) (file : String) (modFile : Option String) : M Unit := do
  -- `__loader__` needs `importlib`, which is only worth loading for a program that names it
  if (src.splitOn "__loader__").length > 1 then warmUp
  let d ← newMain modFile
  let boot ← warmMod.get
  if boot matches .module _ then
    let loader ← match modFile with
      | some f => call (← getattr (← importModule "_frozen_importlib_external") "SourceFileLoader") #[.lit "__main__", mkText f]
      | none => getattr boot "BuiltinImporter"
    modDict d (·.setStr "__loader__" loader)
  if modFile.isSome || file == "<stdin>" then
    if src.contains '\x00' then
      let before := ((src.splitOn "\x00")[0]!).splitOn "\n"
      throw (← mkExc (excT "SyntaxError") #[.lit "source code cannot contain null bytes",
        .tuple #[mkText file, .int before.length, .int 0, mkText before.getLast!]])
  let code ← try parseCode src file .exec { file, optimize := ← optLevel.get } catch e => do
    -- a file is read line by line: nothing is before the backslash of a line that the end of the file continues
    if ← isExc e "SyntaxError" then if (← getattr e "msg") matches .str "unexpected EOF while parsing" then
      let line := if src.endsWith "\n" then ((src.dropEnd 1).toString.splitOn "\n").getLast! ++ "\n" else (src.splitOn "\n").getLast!
      setattr e "text" (mkText line)
      if line.trimAscii.toString == "\\" then setattr e "offset" (.int 0)
    throw e
  discard <| runModule code d

/-- `python -m name`, or `__main__` of the directory in front of `sys.path`. -/
def runMod (name : String) (setArgv : Bool) : M Unit := do
  discard <| newMain none
  discard <| callMeth (← importModule "runpy") "_run_module_as_main" #[mkText name, .bool setArgv]

/-- The thread that calls this is the main one, and has the turn: modules are not always initialized by the thread that runs the program, and one that
waits for a turn that nobody has waits for ever. -/
def hereIsMain : BaseIO Unit := do
  let me ← ident
  discard <| Ffi.gilOp 12
  curThread.set me
  holder.set me
  mainThread.set me
  discard <| Ffi.sigState 5 0

/-- One `interpret` at a time: there is one main interpreter. The turn is not given at the end: threads that a program left would go on. -/
private initialize calls : Std.Mutex Unit ← Std.Mutex.new ()

/-- Interpret a Python source string, returning the lines it printed (each with its newline) or the error that
stopped it (`"TypeError: …"`). With `filePath`, its directory is searched for imports.
For programs in Lean, from any thread; a second call waits for the end of the first. Cycles are not collected (`hosted`). -/
def interpret (source : String) (filePath : Option String := none) : IO (Except String (List String)) := calls.atomically do
  hosted.set true
  hereIsMain
  config.set { argv := #[filePath.getD ""] }
  capture.set (some #[])
  let act : M Unit := do
    start ((filePath.map dirOfFile).toArray ++ (← libPath))
    runSource source (filePath.getD "<string>") filePath
  let r ← act.toBaseIO
  let r ← match r with
    | .error e => pure (some e)
    | .ok _ => do match ← finish.toBaseIO with | .ok _ => pure none | .error e => pure (some e)
  discard <| flushStd.toBaseIO
  let out := ((← capture.get).getD #[]).foldl (· ++ ·) ""
  capture.set none
  match r with
  | none => return .ok (lines out)
  | some e =>
    match ← (formatExc.headline e).toBaseIO with
    | .ok m => return .error m
    | .error _ => return .error "unprintable exception"
where
  lines (s : String) : List String :=
    match (s.splitOn "\n").reverse with
    | last :: init => (init.map (· ++ "\n")).reverse ++ (if last.isEmpty then [] else [last])
    | [] => []

/-- Contents of a program file. -/
def readProgramFile (path : String) : M ByteArray := do
  if let some (some (.file s), _) ← Vfs.find path.toUTF8 then return s.bytes
  let fd ← Ffi.sys "open" #[Ffi.z (← Ffi.fsEncode path), .i (Ffi.plat 0x80000 0x1000000), .i 0]
  let mut out := ByteArray.empty
  repeat
    let some b ← fdReadAll (pure fd) 65536 | break
    out := out ++ b
    break
  discard <| Ffi.c "close" #[.i fd]
  return out

/-- Text of a program; it honours the encoding declaration. -/
def readProgram (b : ByteArray) (path : String) (skipFirst : Bool) : M String := do
  let s ← (← decodeHook.get) b path false
  if skipFirst then return "\n" ++ "\n".intercalate ((s.splitOn "\n").drop 1) else return s

/-- Run a compiled file. -/
def runCompiled (b : ByteArray) (file : String) : M Unit := do
  warmUp
  let ext ← importModule "_frozen_importlib_external"
  let .bytes magic := (← getattr ext "MAGIC_NUMBER").prim | return
  if b.extract 0 4 != magic then raise "RuntimeError" "Bad magic number in .pyc file"
  let d ← newMain (some file)
  modDict d (·.setStr "__loader__" (← call (← getattr ext "SourcelessFileLoader") #[.lit "__main__", mkText file]))
  let code ← callMeth (← importModule "marshal") "loads" #[.bytes (b.extract 16 b.size)]
  discard <| callMeth (.module builtinsD) "exec" #[code, .dict d]

/-- Directory in front of `sys.path`; `none` with `-P` or `-I`. -/
def path0 (p : Program) (cf : Config) : IO (Option String) := do
  if cf.safePath then return none
  match p with
  | .module _ => return some (← IO.currentDir).toString
  | .file f =>
    match ← (IO.FS.realPath f).toBaseIO with
    | .ok r => return some (dirOfFile r.toString)
    | .error _ => return some (dirOfFile f)
  | _ => return some ""

/-- The executable as it was called, maybe through a link: a virtual environment is found next to that one. -/
def launchPath (real : String) : IO String := do
  let some arg := (← rawArgs0) | return real
  let there (p : String) : IO (Option String) := do
    match ← (IO.FS.realPath p).toBaseIO with
    | .ok r => return if r.toString == real then some p else none
    | .error _ => return none
  if arg.contains '/' then
    let dir := (← IO.currentDir).toString
    return (← there (if arg.startsWith "/" then arg else dir ++ "/" ++ arg)).getD real
  for d in ((← IO.getEnv "PATH").getD "").splitOn ":" do
    if let some p ← there (d ++ "/" ++ arg) then return p
  return real
where
  rawArgs0 : IO (Option String) := do
    let b ← cmdline
    if b.size == 0 then return none
    return String.fromUTF8? (b.extract 0 ((b.data.findIdx? (· == 0)).getD b.size))

/-- Settings of a `._pth` file next to the executable: they replace the search path, the environment and `site`. -/
def withPth (cf : Config) : IO Config := do
  let real := (← IO.appPath).toString
  for exe in [← launchPath real, real] do
    let some text ← (do
      match ← (IO.FS.readBinFile (exe ++ "._pth")).toBaseIO with
      | .ok b => return some (String.fromUTF8? b |>.getD (fsDecode b))
      | .error _ => return none : BaseIO (Option String)) | continue
    let dir := ((System.FilePath.mk exe).parent.map (·.toString)).getD "/"
    let mut paths := #[]
    let mut site := false
    for l in text.splitOn "\n" do
      let l := ((l.splitOn "#").headD "").trimAscii.toString
      if l.isEmpty then continue
      if l == "import site" then site := true
      else if l.startsWith "import " then IO.eprintln "unsupported 'import' line in ._pth file"
      else
        let p := if l.startsWith "/" then l else dir ++ "/" ++ l
        let parts := (p.splitOn "/").foldl (fun (out : Array String) x =>
          if x.isEmpty || x == "." then out else if x == ".." then out.pop else out.push x) #[]
        paths := paths.push ("/" ++ "/".intercalate parts.toList)
    return { cf with isolated := true, ignoreEnv := true, noUserSite := true, safePath := true, noSite := !site, paths := some paths }
  return cf

/-- Settings, before anything runs; the entries of `sys.path`. -/
def prepare (cf : Config) : IO (Array String) := do
  hereIsMain
  config.set cf
  if cf.signals then sigSetup
  let exe := (← IO.appPath).toString
  let own ← match ← ownLibrary.get with
    | some l => if l == exe then installation exe else pure ("/".intercalate (l.splitOn "/").dropLast.dropLast ++ "/bin/python3.12")
    | none => pure exe
  realExecutable.set own
  hideReplacements
  executable.set (← match cf.exe with
    | some e => pure e
    | none => if cf.embedded then onPath (cf.programName.getD "python3") else launchPath exe)
  libRoot.set (own ++ "/lib/python3.12")
  if ((← IO.getEnv "LEANPYTHON_LIB").getD "").isEmpty then Vfs.root.set (own ++ "/lib")
  let env ← if cf.paths.isSome then pure #[] else do
    let env ← match cf.pythonPath with
      | some p => pure (some p)
      | none => if cf.ignoreEnv then pure none else IO.getEnv "PYTHONPATH"
    pure (((env.getD "").splitOn ":").toArray.filter (!·.isEmpty))
  let library ← libPath
  let found ← findPlaces cf (← executable.get) env library
  foundPlaces.set (found.map (·.1))
  if let some (p, build) := found then
    if build then config.modify ({ · with isBuild := 1 })
    return p.paths
  return cf.paths.getD (env ++ library)
where
  /-- For a program linked with `libpython3.12.a`: the interpreter of the installation that it stands in, looked for upwards as `getpath.py` does; else the
  program itself. `libleanshared.so` tells our installations from those of CPython. -/
  installation (exe : String) : IO String := do
    let mut d := (exe.splitOn "/").dropLast
    while !d.isEmpty do
      let at_ := "/".intercalate d
      if ← System.FilePath.pathExists (at_ ++ "/lib/libleanshared.so") then
        if ← System.FilePath.pathExists (at_ ++ "/bin/python3.12") then return at_ ++ "/bin/python3.12"
      d := d.dropLast
    return exe
  /-- Where the shell would find this program; empty if nowhere. -/
  onPath (n : String) : IO String := do
    let explicit := n.contains '/'
    let n := if n.startsWith "./" then (n.drop 2).toString else n
    if explicit then return (← if n.startsWith "/" then pure n else do pure s!"{← IO.currentDir}/{n}")
    -- macOS tells a program its path, and CPython then does not search (`real_executable` in `getpath.py`)
    if Ffi.isMac then
      let own : M String := do
        let b ← roomM 4096
        if (← ci "_NSGetExecutablePath" #[.b b, .b ⟨#[0, 16, 0, 0]⟩]) != 0 then return ""
        return fsDecode (b.extract 0 ((b.data.findIdx? (· == 0)).getD b.size))
      if let .ok p ← own.toBaseIO then if p.startsWith "/" then return p
    for d in ((← IO.getEnv "PATH").getD "").splitOn ":" do
      if ← System.FilePath.pathExists (d ++ "/" ++ n) then return d ++ "/" ++ n
    return ""

/-- What a program that embeds the interpreter asked for before its start. -/
initialize atStart : Cell (M Unit) ← mkCell (pure ())
/-- Run a program in the interpreter that is started. -/
def runBody (p : Program) (cf : Config) : M Unit := do
  let isDir ← match p with
    | .file f => io (System.FilePath.mk f).isDir
    | _ => pure false
  let isZip ← match p with
    | .file f => do if !((← (System.FilePath.mk f).metadata.toBaseIO) matches .ok { type := .file, .. }) then pure false else
      -- without moving: on macOS all that open `/dev/fd/N` share its position
      match ← (do let fd ← Ffi.sys "open" #[Ffi.z (← Ffi.fsEncode f), .i (Ffi.plat 0x80000 0x1000000), .i 0]
                  let b ← roomM 4
                  let n ← ci "pread" #[.i fd, .b b, .i 4, .i 0]
                  discard <| Ffi.c "close" #[.i fd]
                  return n == 4 && b == ⟨#[0x50, 0x4B, 3, 4]⟩ : M Bool).toBaseIO with
      | .ok zip => pure zip
      | .error _ => pure false
    | _ => pure false
  let p0 ← if isDir || isZip then
      match p with
      | .file f => do if f.startsWith "/" then pure (some f) else pure (some s!"{← io IO.currentDir}/{f}")
      | _ => pure none
    else io (path0 p cf)
  programPath.set p0
  if let some d := p0 then
    if let some (.list l) := (← rdDict sysD).getStr? "path" then (l.ref (Array Value)).modify fun a => #[mkText d] ++ a
  let body : M Unit := do
   match p with
   | .command src =>
    audit "cpython.run_command" #[mkText src]
    if src.any isSurr then toStderr "Unable to decode the command from the command line:\n"
    runSource (← decodeB (← encodeS src "utf-8" "strict") "utf-8" "strict") "<string>" none
   | .module n =>
    audit "cpython.run_module" #[mkText n]
    runMod n true
   | .file f =>
    audit "cpython.run_file" #[mkText f]
    if isDir || isZip then return ← runMod "__main__" false
    let cwd ← io IO.currentDir
    let f := if f.startsWith "/" then f else s!"{cwd}/{f}"
    let b ← try readProgramFile f catch e =>
      let code := (← tryAttr e "errno").getD .none
      toStderr s!"{cf.programName.getD (← io IO.appPath).toString}: can't open file '{f}': [Errno {← strV code}] {← strV ((← tryAttr e "strerror").getD .none)}\n"
      throw (← mkExc (excT "SystemExit") #[.int 2])
    if f.endsWith ".pyc" then return ← runCompiled b f
    runSource (← readProgram b f cf.skipFirst) f (some f)
   | .stdin =>
    if cf.interactive || (← io (do (← IO.getStdin).isTty)) then
      discard <| newMain none
      Compile.observing.modify (max 1)
      discard <| callMeth (← importModule "_repl") "main" #[.bool (!cf.quiet), .bool true]
    else
      audit "cpython.run_stdin" #[]
      let mut src := ByteArray.empty
      repeat
        let some b ← fdReadAll (pure 0) 65536 | break
        src := src ++ b
        break
      runSource (← (← decodeHook.get) src "<stdin>" false) "<stdin>" none
  if cf.inspect && !(p matches .stdin && cf.interactive) then
    -- a session follows, whatever ended the program
    try body catch e => report e
    Compile.observing.modify (max 1)
    discard <| callMeth (← importModule "_repl") "main" #[.bool false]
  else body

/-- Give the interpreter back: the status of the program, when it does not end here. -/
def closed (r : UInt32) : IO UInt32 := do
  (← IO.getStdout).flush
  (← Ffi.endHook.get)
  running.set false
  -- threads that are still running do not hold up the exit
  if (← ownLibrary.get).isNone then discard <| Ffi.c? "_exit" #[.i r.toNat]
  return r

/-- Run what the command line asks for. -/
def runProgram (p : Program) (cf : Config) : IO UInt32 := do
  let paths ← prepare cf
  closed (← runToEnd do
    try start paths catch e => do
      if !(← inSite.get) then throw e
      -- no program runs, and nothing of its end
      toStderr s!"Fatal Python error: init_import_site: {siteFault}\nPython runtime state: initialized\n"
      try showExc e (← stdNow "stderr") catch _ => pure ()
      discard <| flushStd
      discard <| io (closed 1)
      discard <| Ffi.c "exit" #[.i 1]
    (← atStart.get)
    runBody p cf)

end LeanPython.Interpreter
