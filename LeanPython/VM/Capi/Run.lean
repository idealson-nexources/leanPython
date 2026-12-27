/- C API: running programs, `sys`, the life of the interpreter (`pythonrun.h`, `sysmodule.h`, `pylifecycle.h`, `intrcheck.h`), and the
parts of `UnicodeError` objects. -/
import LeanPython.VM.Capi.State
import LeanPython.VM.Capi.Os
import LeanPython.VM.Lib.Sys
import LeanPython.VM.Lib.Sysmods
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8)

-- the same stubs as in `Args.lean`
@[extern c inline "({\n%:ifdef __APPLE__\n__asm__(\".pushsection __TEXT,__text,regular,pure_instructions\\n.ifndef _PySys_WriteStdout\\n.macro vastub2 name, reg, target\\n.globl _\\\\name\\n.p2align 2\\n_\\\\name:\\n mov x\\\\reg, sp\\n b _\\\\target\\n.endm\\n\
vastub2 PySys_WriteStdout, 1, PyLean_VaWriteStdout\\n\
vastub2 PySys_WriteStderr, 1, PyLean_VaWriteStderr\\n\
vastub2 PySys_FormatStdout, 1, PyLean_VaFormatStdout\\n\
vastub2 PySys_FormatStderr, 1, PyLean_VaFormatStderr\\n\
vastub2 PySys_Audit, 2, PyLean_VaAudit\\n\
vastub2 PyOS_snprintf, 3, PyOS_vsnprintf\\n\
vastub2 _Py_FatalErrorFormat, 2, PyLean_VaFatalErrorFormat\\n\
.purgem vastub2\\n.endif\\n.popsection\\n\");\n%:else\n__asm__(\".pushsection .text\\n.ifndef PySys_WriteStdout\\n\
.macro vastub2 name, off, reg, target\\n.globl \\\\name\\n.type \\\\name, @function\\n.balign 16\\n\\\\name:\\n.cfi_startproc\\n\
subq $216, %rsp\\n.cfi_adjust_cfa_offset 216\\n\
movq %rdi, 32(%rsp)\\nmovq %rsi, 40(%rsp)\\nmovq %rdx, 48(%rsp)\\nmovq %rcx, 56(%rsp)\\nmovq %r8, 64(%rsp)\\nmovq %r9, 72(%rsp)\\n\
testb %al, %al\\nje 1f\\n\
movaps %xmm0, 80(%rsp)\\nmovaps %xmm1, 96(%rsp)\\nmovaps %xmm2, 112(%rsp)\\nmovaps %xmm3, 128(%rsp)\\n\
movaps %xmm4, 144(%rsp)\\nmovaps %xmm5, 160(%rsp)\\nmovaps %xmm6, 176(%rsp)\\nmovaps %xmm7, 192(%rsp)\\n1:\\n\
movl $\\\\off, 8(%rsp)\\nmovl $48, 12(%rsp)\\nleaq 224(%rsp), %rax\\nmovq %rax, 16(%rsp)\\nleaq 32(%rsp), %rax\\nmovq %rax, 24(%rsp)\\n\
leaq 8(%rsp), %\\\\reg\\ncall \\\\target@PLT\\naddq $216, %rsp\\n.cfi_adjust_cfa_offset -216\\nret\\n.cfi_endproc\\n.size \\\\name, .-\\\\name\\n.endm\\n\
vastub2 PySys_WriteStdout, 8, rsi, PyLean_VaWriteStdout\\n\
vastub2 PySys_WriteStderr, 8, rsi, PyLean_VaWriteStderr\\n\
vastub2 PySys_FormatStdout, 8, rsi, PyLean_VaFormatStdout\\n\
vastub2 PySys_FormatStderr, 8, rsi, PyLean_VaFormatStderr\\n\
vastub2 PySys_Audit, 16, rdx, PyLean_VaAudit\\n\
vastub2 PyOS_snprintf, 24, rcx, PyOS_vsnprintf\\n\
vastub2 _Py_FatalErrorFormat, 16, rdx, PyLean_VaFatalErrorFormat\\n\
.purgem vastub2\\n.endif\\n.popsection\\n\");\n%:endif\nlean_box(0); })"]
private opaque variadicPrim2 (u : Unit) : BaseIO Unit
@[noinline] private def defineVariadic2 : BaseIO Unit := variadicPrim2 ()
initialize defineVariadic2

/-- Do `act` with the current exception put aside. -/
def aside (act : M Unit) : BaseIO Unit := do
  let run : BaseIO Unit := do
    let old ← getErr
    discard <| act.toBaseIO
    if let some e := old then setErr e
  discard <| api 0 do run; return 0

-- ============================================================
-- `sys`
-- ============================================================

/-- Mirror of the module `sys`, kept for ever. -/
initialize sysP : Cell USize ← mkCell 0
def sysMirror : BaseIO USize := do
  if (← sysP.get) == 0 then sysP.set (← toC (.module sysD))
  sysP.get
def nameTag (s : String) : UInt64 := s.hash ||| 1
@[export PySys_GetObject] def sysGetObject (name : USize) : BaseIO USize := api 0 do
  let n ← cstr name
  match (← rdDict sysD).getStr? n with
  | some v => lend (← sysMirror) (nameTag n) v
  | none => return 0
@[export PyLean_PySys_GetAttr] def sysGetAttr (_t name : USize) : BaseIO USize := api 0 do
  let some n := ((← fromC name).prim).text? | badCall
  match (← rdDict sysD).getStr? n with
  | some v => lend (← sysMirror) (nameTag n) v
  | none => return 0
@[export PySys_SetObject] def sysSetObject (name v : USize) : BaseIO USize := int0 do
  let some n := ((← utf8At name).prim).text? | badCall
  unlend (← sysMirror) (nameTag n)
  if v == 0 then modDict sysD (·.eraseStr n)
  else
    let x ← fromC v
    modDict sysD (·.setStr n x)
@[export PyLean_PySys_GetSizeOf] def sysGetSizeOf (p : USize) : BaseIO USize := api (0 - 1) do
  let .int n := (← callMeth (.module sysD) "getsizeof" #[← fromC p]).prim | badCall
  return Ffi.usz n
@[export PySys_GetXOptions] def sysGetXOptions : BaseIO USize := api 0 do
  let v ← match (← rdDict sysD).getStr? "_xoptions" with
    | some v => if v.prim matches .dict _ then pure v else fresh
    | none => fresh
  lend (← sysMirror) (nameTag "_xoptions") v
where
  /-- What takes the place of something that is not a dict. -/
  fresh : M Value := do
    let d ← mkDict Dict.empty
    unlend (← sysMirror) (nameTag "_xoptions")
    modDict sysD (·.setStr "_xoptions" d)
    return d
def sysAppend (list : String) (v : Value) : M Unit := do
  if let some l := (← rdDict sysD).getStr? list then discard <| callMeth l "append" #[v]
/-- What a program asks for before it starts the interpreter: warning options, `-X` options, audit hooks. -/
initialize earlyWarn : Cell (Array String) ← mkCell #[]
initialize earlyX : Cell (Array String) ← mkCell #[]
initialize earlyHooks : Cell (Array (USize × USize)) ← mkCell #[]
def sysResetWarn : BaseIO Unit := do
 if !(← started.get) then earlyWarn.set #[]; return
 discard <| api 0 do
  if let some l := (← rdDict sysD).getStr? "warnoptions" then discard <| callMeth l "clear" #[]
  return 0
@[export PyLean_on_PySys_AddWarnOptionUnicode] def sysAddWarnU (p : USize) : BaseIO Unit := discard <| api 0 do sysAppend "warnoptions" (← fromC p); return 0
def sysAddWarn (w : USize) : BaseIO Unit := do
  if !(← started.get) then earlyWarn.modify (·.push (← wideAt w)); return
  discard <| api 0 do sysAppend "warnoptions" (mkText (← wideAt w)); return 0
@[export PyLean_on_PySys_HasWarnOptions] def sysHasWarn : BaseIO UInt32 := do
  match (← rdDict sysD).getStr? "warnoptions" with
  | some (.list l) => return if (← rdList l).isEmpty then 0 else 1
  | _ => return 0
def sysAddX (w : USize) : BaseIO Unit := do
 if !(← started.get) then earlyX.modify (·.push (← wideAt w)); return
 discard <| api 0 do
  let s ← wideAt w
  let (k, v) := match s.splitOn "=" with
    | k :: r@(_ :: _) => (k, mkText ("=".intercalate r))
    | _ => (s, .bool true)
  if let some d := (← rdDict sysD).getStr? "_xoptions" then discard <| callMeth d "__setitem__" #[mkText k, v]
  return 0
@[export PySys_ResetWarnOptions] def sysResetWarnC : BaseIO Unit := do if ← unstarted then discard <| later 9 0 else sysResetWarn
@[export PySys_AddWarnOption] def sysAddWarnC (w : USize) : BaseIO Unit := do if ← unstarted then discard <| later 7 (← rawWcsdup w) else sysAddWarn w
@[export PySys_AddXOption] def sysAddXC (w : USize) : BaseIO Unit := do if ← unstarted then discard <| later 8 (← rawWcsdup w) else sysAddX w
@[export PySys_SetPath] def sysSetPath (w : USize) : BaseIO Unit := discard <| api 0 do
  let l ← mkList (((← wideAt w).splitOn ":").toArray.map mkText)
  modDict sysD (·.setStr "path" l)
  return 0
@[export PySys_SetArgvEx] def sysSetArgvEx (n : UInt32) (v : USize) (update : UInt32) : BaseIO Unit := discard <| api 0 do
  let mut a := #[]
  for i in [0:n.toNat] do a := a.push (mkText (← wideAt (← peek (v + i.toUSize * 8))))
  if a.isEmpty then a := #[.lit ""]
  let l ← mkList a
  modDict sysD (·.setStr "argv" l)
  if update != 0 then
    let some f := a[0]!.text? | return 0
    let dir := if f.contains '/' then "/".intercalate (f.splitOn "/").dropLast else ""
    if let some p := (← rdDict sysD).getStr? "path" then discard <| callMeth p "insert" #[.int 0, mkText dir]
  return 0
@[export PySys_SetArgv] def sysSetArgv (n : UInt32) (v : USize) : BaseIO Unit := sysSetArgvEx n v 1

private def writeSys (file : String) (fd : Int) (s : String) : M Unit := do
  try
    let f ← stdNow file
    if f matches .none then raise "RuntimeError" "lost"
    writeTo f s
  catch _ => discard <| Ffi.c? "write" #[.i fd, .b s.toUTF8, .i s.utf8ByteSize]
/-- Text of `printf`: 1000 bytes at most. -/
private def cFormat (fmt va : USize) : BaseIO String := do
  let b ← calloc 1001
  let n := Ffi.int32 (Ffi.toI (← osVsnprintf b 1001 fmt va).toUSize)
  let s ← cstr b
  cfree b
  return if n < 0 || n > 1000 then s ++ "... truncated" else s
@[export PyLean_VaWriteStdout] def vaWriteStdout (fmt va : USize) : BaseIO Unit := aside do writeSys "stdout" 1 (← cFormat fmt va)
@[export PyLean_VaWriteStderr] def vaWriteStderr (fmt va : USize) : BaseIO Unit := aside do writeSys "stderr" 2 (← cFormat fmt va)
@[export PyLean_VaFormatStdout] def vaFormatStdout (fmt va : USize) : BaseIO Unit := aside do writeSys "stdout" 1 (← withVa va (fromFormat fmt ·))
@[export PyLean_VaFormatStderr] def vaFormatStderr (fmt va : USize) : BaseIO Unit := aside do writeSys "stderr" 2 (← withVa va (fromFormat fmt ·))

/-- Hooks of `PySys_AddAuditHook` with their data; they come before those of Python. -/
initialize cHooks : Cell (Array (USize × USize)) ← mkCell #[]
initialize
  let python ← tellHook.get
  tellHook.set fun event args => do
    let hooks ← cHooks.get
    if !hooks.isEmpty then
      let name ← cdup event
      let t ← toC (.tuple args)
      let mut bad := none
      for (f, data) in hooks do
        if bad.isNone then
          try discard <| status (← callC f name t data) catch e => bad := some e
      cfree name
      decRef t
      if let some e := bad then throw e
    python event args
@[export PyLean_VaAudit] def vaAudit (event fmt va : USize) : BaseIO USize := do
  if !(← audited.get) then return 0
  int0 do
    let args ← if ← pure (fmt == 0) <||> (· == 0) <$> peek8 fmt then pure #[] else do
      let v ← result (← buildValue fmt va false)
      match v.prim with
      | .tuple a => pure a
      | _ => pure #[v]
    audit (← cstr event) args
def sysAddAuditHook (f data : USize) : BaseIO USize := do
 if !(← started.get) then earlyHooks.modify (·.push (f, data)); return 0
 int0 do
  try audit "sys.addaudithook" #[]
  catch e => if ← isExc e "RuntimeError" then return else throw e
  cHooks.modify (·.push (f, data))
  audited.set true

@[export PySys_AddAuditHook] def sysAddAuditHookC (f data : USize) : BaseIO USize := do
  if ← unstarted then
    discard <| later 10 f data
    return 0
  sysAddAuditHook f data

-- ============================================================
-- Exceptions shown
-- ============================================================


/-- Functions of `Py_AtExit` with an argument and the interpreter whose end they wait for, called last first. -/
initialize atExits : Cell (Array (USize × USize × Nat)) ← mkCell #[]
@[export PyLean_on_Py_AtExit] def pyAtExit (f : USize) : BaseIO UInt32 := do
  if (← atExits.get).size ≥ 32 then return 0xFFFFFFFF
  atExits.modify (·.push (f, 0, 0))
  return 0
@[export PyLean_Py_AtExit] def atExitWith (interp f data : USize) : BaseIO UInt32 := do
  let id := (← interpAt interp).id
  atExits.modify (·.push (f, data, id))
  return 0
@[export PyUnstable_AtExit] def unstableAtExit (interp f data : USize) : BaseIO UInt32 := atExitWith interp f data
/-- Last thing before the end of the process: what C code asked for, and its buffered files. -/
def cExit : BaseIO Unit := do
  dropKept true
  let fs ← atExits.get
  atExits.set #[]
  for (f, data, _) in fs.reverse do discard <| callRaw f data
  discard <| Ffi.c? "fflush" #[.i 0]
initialize startHooks.modify (·.push do Ffi.endHook.set cExit)
initialize interpEnd.modify (·.push fun id => do
  let fs ← atExits.modifyGet fun a => (a.filter (·.2.2 == id), a.filter (·.2.2 != id))
  for (f, data, _) in fs.reverse do discard <| callRaw f data)

/-- End the process with this status, as at the end of the program. -/
private def leave (n : UInt32) : M Unit := do
  if let some t := (← rdDict sysModules).getStr? "threading" then
    if let some g ← tryAttr t "_shutdown" then
      try discard <| call g #[] catch e => (← unraisableHook.get) e "Exception ignored in: " g
  runExitFns
  for f in ["stdout", "stderr"] do
    try discard <| callMeth (← stdNow f) "flush" #[] catch _ => pure ()
  syncOut
  cExit
  discard <| Ffi.c? "_exit" #[.i n.toNat]
@[export Py_Exit] def pyExit (n : UInt32) : BaseIO Unit := discard <| api 0 do leave n; return 0

/-- `PyErr_Print` with an exception in hand. -/
def printExc (e : Value) (setLast : Bool) : M Unit := do
  -- what C printed comes first
  discard <| Ffi.c? "fflush" #[.i 0]
  -- with `-i`, the program goes on after its end
  let inspect ← match (← rdDict sysD).getStr? "flags" with
    | some f => do truthy ((← tryAttr f "inspect").getD .none)
    | none => pure false
  let exits (e : Value) : M Unit := do if ← isExc e "SystemExit" then if !inspect then leave (← sysExitCode e)
  exits e
  let tb := (← tryAttr e "__traceback__").getD .none
  if setLast then
    modDict sysD fun d => (((d.setStr "last_exc" e).setStr "last_type" (typeOf e)).setStr "last_value" e).setStr "last_traceback" tb
  let hook := (← rdDict sysD).getStr? "excepthook"
  try audit "sys.excepthook" #[hook.getD .none, typeOf e, e, tb]
  catch e2 =>
    if ← isExc e2 "RuntimeError" then return
    (← unraisableHook.get) e2 "Exception ignored in audit hook" .none
  match hook with
  | none =>
    toStderr "sys.excepthook is missing\n"
    showExc e (← stdNow "stderr")
  | some h =>
    try discard <| call h #[typeOf e, e, tb]
    catch e2 =>
      exits e2
      toStderr "Error in sys.excepthook:\n"
      showExc e2 (← stdNow "stderr")
      toStderr "\nOriginal exception was:\n"
      showExc e (← stdNow "stderr")

@[export PyErr_PrintEx] def errPrintEx (setLast : UInt32) : BaseIO Unit := do
  discard <| api 0 do
    if let some e ← getErr then printExc e (setLast != 0)
    return 0
@[export PyErr_Print] def errPrint : BaseIO Unit := errPrintEx 1

-- ============================================================
-- Source text
-- ============================================================

/-- Compile bytes with the flags of a `PyCompilerFlags*`. `start`: `Py_single_input`, `Py_file_input`, `Py_eval_input`. -/
def compileC (src : ByteArray) (file : Value) (start : UInt32) (flags : USize) (opt : UInt32) : M Value := do
  let mode ← match start.toNat with
    | 256 => pure "single" | 257 => pure "exec" | 258 => pure "eval" | 345 => pure "func_type"
    | _ => badCall
  let fl ← if flags == 0 then pure 0 else peek32 flags
  let version ← if flags == 0 then pure 12 else peek32 (flags + 4)
  let text : Value ← if fl &&& 0x900 != 0 then mkText <$> decodeB src "utf-8" "strict" else pure (Value.bytes src)
  let mut kw : Array (String × Value) := #[]
  if fl &&& 0x400 != 0 then kw := kw.push ("_feature_version", .int version.toNat)
  callKw (← getattr (.module builtinsD) "compile") #[text, file, mkText mode, .int (fl &&& 0x1FE7600).toNat, .bool true, .int opt.toInt32.toInt] kw
/-- Run code in these namespaces, and note the `from __future__` it had. -/
def runC (code : Value) (g l flags : USize) : M Value := do
  if flags != 0 then
    let .int n := (← getattr code "co_flags").prim | badCall
    poke32 flags ((← peek32 flags) ||| (n.toNat.toUInt32 &&& 0x1FE0000))
  if g == 0 then raise "SystemError" "globals must be a real dict; try eval() with a mapping for locals"
  call (← getattr (.module builtinsD) "eval") #[code, ← fromC g, ← if l == 0 then fromC g else fromC l]

@[export Py_CompileStringObject] def compileStringObject (s file : USize) (start : UInt32) (flags : USize) (opt : UInt32) : BaseIO USize := obj do
  compileC (← getBytes s (← strlen s)) (← fromC file) start flags opt
@[export Py_CompileStringExFlags] def compileStringEx (s file : USize) (start : UInt32) (flags : USize) (opt : UInt32) : BaseIO USize := obj do
  compileC (← getBytes s (← strlen s)) (mkText (← cstr file)) start flags opt
@[export Py_CompileStringFlags] def compileStringFlags (s file : USize) (start : UInt32) (flags : USize) : BaseIO USize := compileStringEx s file start flags 0xFFFFFFFF
@[export Py_CompileString] def compileString (s file : USize) (start : UInt32) : BaseIO USize := compileStringEx s file start 0 0xFFFFFFFF
@[export PyRun_StringFlags] def runString (s : USize) (start : UInt32) (g l flags : USize) : BaseIO USize := obj do
  runC (← compileC (← getBytes s (← strlen s)) (.lit "<string>") start flags 0xFFFFFFFF) g l flags
@[export PyRun_String] def runString0 (s : USize) (start : UInt32) (g l : USize) : BaseIO USize := runString s start g l 0

/-- The rest of a `FILE*`. -/
partial def readFile (fp : USize) (close : Bool) : M ByteArray := do
  let b ← calloc 65536
  let rec go (acc : ByteArray) : M ByteArray := do
    let n ← Ffi.blocking "fread" #[.i b.toNat, .i 1, .i 65536, .i fp.toNat]
    if n ≤ 0 then return acc
    go (acc ++ (← getBytes b (Ffi.usz n)))
  let r ← go ByteArray.empty
  cfree b
  let bad := (← Ffi.c "ferror" #[.i fp.toNat]) != 0
  if close then discard <| Ffi.c "fclose" #[.i fp.toNat]
  if bad then Ffi.osErr
  return r
@[export PyRun_FileExFlags] def runFileEx (fp file : USize) (start : UInt32) (g l : USize) (close : UInt32) (flags : USize) : BaseIO USize := obj do
  let src ← readFile fp (close != 0)
  runC (← compileC src (mkText (← cstr file)) start flags 0xFFFFFFFF) g l flags
@[export PyRun_FileEx] def runFileE (fp file : USize) (start : UInt32) (g l : USize) (close : UInt32) : BaseIO USize := runFileEx fp file start g l close 0
@[export PyRun_FileFlags] def runFileF (fp file : USize) (start : UInt32) (g l flags : USize) : BaseIO USize := runFileEx fp file start g l 0 flags
@[export PyRun_File] def runFile (fp file : USize) (start : UInt32) (g l : USize) : BaseIO USize := runFileEx fp file start g l 0 0

/-- Run source in `__main__`; an exception is shown and gives -1. -/
def simple (src : M ByteArray) (file : String) (flags : USize) (setFile : Bool) : BaseIO USize := api (0 - 1) do
  let d ← match (← rdDict sysModules).getStr? "__main__" with
    | some (.module d) => pure d
    | _ => raise "RuntimeError" "lost __main__"
  try
    let own := setFile && ((← rdDict d).getStr? "__file__").isNone
    if own then modDict d fun x => (x.setStr "__file__" (mkText file)).setStr "__cached__" .none
    let g ← toC (.dict d)
    try discard <| runC (← compileC (← src) (mkText file) 257 flags 0xFFFFFFFF) g g flags
    finally
      decRef g
      if own then modDict d fun x => (x.eraseStr "__file__").eraseStr "__cached__"
    return 0
  catch e =>
    printExc e true
    return 0 - 1
@[export PyRun_SimpleStringFlags] def runSimpleString (s flags : USize) : BaseIO USize := simple (do getBytes s (← strlen s)) "<string>" flags false
@[export PyRun_SimpleString] def runSimpleString0 (s : USize) : BaseIO USize := runSimpleString s 0
@[export PyRun_SimpleFileExFlags] def runSimpleFileEx (fp file : USize) (close : UInt32) (flags : USize) : BaseIO USize := do
  let f ← cstr file
  if f.endsWith ".pyc" then
    return ← api (0 - 1) do printExc (← mkExc (excT "NotImplementedError") #[.lit "PyRun_SimpleFile() of a .pyc file"]) true; return 0 - 1
  simple (readFile fp (close != 0)) f flags true
@[export PyRun_SimpleFileEx] def runSimpleFileE (fp file : USize) (close : UInt32) : BaseIO USize := runSimpleFileEx fp file close 0
@[export PyRun_SimpleFile] def runSimpleFile (fp file : USize) : BaseIO USize := runSimpleFileEx fp file 0 0

@[export Py_FdIsInteractive] def fdIsInteractive (fp name : USize) : BaseIO UInt32 := do
  let fd := (← Ffi.c? "fileno" #[.i fp.toNat]).getD (-1)
  if (← Ffi.c? "isatty" #[.i (Ffi.int32 fd)]).getD 0 == 1 then return 1
  if !(← config.get).interactive then return 0
  if name == 0 then return 1
  let n ← cstr name
  return if n == "<stdin>" || n == "???" then 1 else 0
/-- A line of `input` with its end, empty at the end of the file, 0 with an exception; to be freed with `PyMem_RawFree`. -/
@[export PyOS_Readline] def osReadline (input output prompt : USize) : BaseIO USize := leaf 0 do
  if prompt != 0 then
    discard <| Ffi.c "fflush" #[.i output.toNat]
    writeErr (← cstr prompt)
  let cells ← calloc 16
  let n ← Ffi.blocking "getline" #[.i cells.toNat, .i (cells + 8).toNat, .i input.toNat]
  let line ← peek cells
  cfree cells
  if n ≤ 0 then
    cfree line
    discard <| Ffi.c "clearerr" #[.i input.toNat]
    (← Ffi.signalHook.get)
    return ← rawCalloc 1 1
  return line

/-- Read a statement from `fp`, with the prompts of `sys`, and run it in `__main__`: 0, 11 (`E_EOF`) at the end of the file, -1 after an exception that was shown. -/
def interactiveOne (fp : USize) (file : Value) (flags : USize) : BaseIO USize := api (0 - 1) do
  try
    let read ← fnV "read" fun a _ => do
      let prompt ← strV a[0]!
      writeErr prompt
      let line ← osReadline fp 0 0
      if line == 0 then if let some e ← getErr then throw e
      let b ← getBytes line (← strlen line)
      cfree line
      return .bytes b
    let std := (← Ffi.c "fileno" #[.i fp.toNat]) == 0
    let encoding ← try (do if std then getattr (← stdNow "stdin") "encoding" else pure (.lit "utf-8")) catch _ => pure (.lit "utf-8")
    let fl ← if flags == 0 then pure 0 else peek32 flags
    let code ← callMeth (← importModule "_repl") "one" #[read, file, encoding, .int (fl &&& 0x1FE7600).toNat]
    if code matches .none then return 11
    if let .exc _ := code.prim then throw code
    let some (.module d) := (← rdDict sysModules).getStr? "__main__" | raise "RuntimeError" "lost __main__"
    let g ← toC (.dict d)
    try discard <| runC code g g flags finally decRef g
    flushStd
    return 0
  catch e => printExc e true; flushStd; return 0 - 1
where
  flushStd : M Unit := do
    for f in ["stderr", "stdout"] do try discard <| callMeth (← stdNow f) "flush" #[] catch _ => pure ()
@[export PyRun_InteractiveOneObject] def interactiveOneObject (fp file flags : USize) : BaseIO USize := api (0 - 1) do interactiveOne fp (← fromC file) flags
@[export PyRun_InteractiveOneFlags] def interactiveOneFlags (fp file flags : USize) : BaseIO USize := do interactiveOne fp (mkText (← cstr file)) flags
@[export PyRun_InteractiveOne] def interactiveOne0 (fp file : USize) : BaseIO USize := interactiveOneFlags fp file 0

private partial def session (fp file : USize) (close : UInt32) (flags : USize) : BaseIO USize := do
  if (← Ffi.c? "fileno" #[.i fp.toNat]).getD 0 != 0 then
    discard <| api 0 do
      for (n, p) in [("ps1", ">>> "), ("ps2", "... ")] do if ((← rdDict sysD).getStr? n).isNone then modDict sysD (·.setStr n (mkText p))
      return 0
    let rec go : BaseIO Unit := do if (← interactiveOneFlags fp file flags) != 11 then go
    go
    if close != 0 then discard <| Ffi.c? "fclose" #[.i fp.toNat]
    return 0
  api (0 - 1) do
    try discard <| callMeth (← importModule "_repl") "main" #[.bool false] catch e => printExc e true; return 0 - 1
    if close != 0 then discard <| Ffi.c "fclose" #[.i fp.toNat]
    return 0
@[export PyRun_InteractiveLoopFlags] def interactiveLoopF (fp file flags : USize) : BaseIO USize := session fp file 0 flags
@[export PyRun_InteractiveLoop] def interactiveLoop (fp file : USize) : BaseIO USize := session fp file 0 0
@[export PyRun_AnyFileExFlags] def runAnyEx (fp file : USize) (close : UInt32) (flags : USize) : BaseIO USize := do
  if (← fdIsInteractive fp file) != 0 then session fp file close flags
  else runSimpleFileEx fp file close flags
@[export PyRun_AnyFileEx] def runAnyE (fp file : USize) (close : UInt32) : BaseIO USize := runAnyEx fp file close 0
@[export PyRun_AnyFileFlags] def runAnyF (fp file flags : USize) : BaseIO USize := runAnyEx fp file 0 flags
@[export PyRun_AnyFile] def runAny (fp file : USize) : BaseIO USize := runAnyEx fp file 0 0

-- ============================================================
-- Life of the interpreter; how it starts and ends is in `Interpreter/Embed.lean`
-- ============================================================

@[export PyLean_Py_IsFinalizing] def isFinalizing : BaseIO UInt32 := return if ← Ffi.finalizing.get then 1 else 0
@[export PyLean_Py_IsInterpreterFinalizing] def isInterpFinalizing (_i : USize) : BaseIO UInt32 := isFinalizing
@[export Py_NewInterpreter] def newInterpreter : BaseIO USize := do
  match ← createInterp 0x18C20 false with | .ok t => return t | .error _ => return 0
@[export PyLean_Py_FatalErrorFunc] def fatalErrorFunc (f msg : USize) : BaseIO Unit := do fatal (← cstr f) (← cstr msg)
@[export PyLean_on_Py_FatalError] def fatalError (msg : USize) : BaseIO Unit := do
  (← fatalReport.get) (← cstr msg)
@[export PyLean_VaFatalErrorFormat] def vaFatalErrorFormat (f fmt va : USize) : BaseIO Unit := do fatal (← cstr f) (← cFormat fmt va)
/-- Texts given to C for ever. -/
initialize texts : Cell (Std.HashMap String USize) ← mkCell {}
def forEver (key : String) (make : BaseIO USize) : BaseIO USize := do
  if let some p := (← texts.get)[key]? then return p
  let p ← make
  texts.modify (·.insert key p)
  return p
/-- `PyStatus` is written at the address given first: kind (0 fine, 1 error, 2 end of the program), function, message, status of the process. -/
private def putStatus (st kind func msg code : USize) : BaseIO USize := do
  poke st kind
  poke (st + 8) func
  poke (st + 16) msg
  poke (st + 24) code
  return st
private def text (s : String) : BaseIO USize := forEver s (cdup s)
@[export PyLean_st_Py_NewInterpreterFromConfig] def newInterpreterFrom (st t config : USize) : BaseIO USize := do
  poke t 0
  let bad (f msg : String) : BaseIO USize := do putStatus st 1 (← text f) (← text msg) 0
  -- use_main_obmalloc, allow_fork, allow_exec, allow_threads, allow_daemon_threads, check_multi_interp_extensions, gil
  let mut flags := 0
  for (bit, i) in [0x20, 0x8000, 0x10000, 0x400, 0x800, 0x100].zipIdx do
    if (← peek32 (config + 4 * i.toUSize)) != 0 then flags := flags ||| bit
  if flags &&& 0x120 == 0 then return ← bad "init_interp_settings" "per-interpreter obmalloc does not support single-phase init extension modules"
  let gil ← peek32 (config + 24)
  if gil > 2 then return ← bad "init_interp_create_gil" "invalid interpreter config 'gil' value"
  match ← createInterp flags (gil == 2) with
  | .ok p => poke t p; putStatus st 0 0 0 0
  | .error e => bad "Py_NewInterpreterFromConfig" e
@[export PyLean_st_PyStatus_Ok] def statusOk (st : USize) : BaseIO USize := putStatus st 0 0 0 0
@[export PyLean_st_PyStatus_Error] def statusError (st msg : USize) : BaseIO USize := putStatus st 1 0 msg 0
@[export PyLean_st_PyStatus_NoMemory] def statusNoMemory (st : USize) : BaseIO USize := do startLean; putStatus st 1 0 (← text "memory allocation failed") 0
@[export PyLean_st_PyStatus_Exit] def statusExit (st : USize) (code : UInt32) : BaseIO USize := putStatus st 2 0 0 code.toUSize
@[export PyStatus_Exception] def statusException (p _2 _3 _4 _5 _6 kind : USize) : BaseIO UInt32 := return if (← ofStruct p kind 0).toUInt32 != 0 then 1 else 0
@[export PyStatus_IsError] def statusIsError (p _2 _3 _4 _5 _6 kind : USize) : BaseIO UInt32 := return if (← ofStruct p kind 0).toUInt32 == 1 then 1 else 0
@[export PyStatus_IsExit] def statusIsExit (p _2 _3 _4 _5 _6 kind : USize) : BaseIO UInt32 := return if (← ofStruct p kind 0).toUInt32 == 2 then 1 else 0
@[export PyLean_PyErr_SetFromPyStatus] def errFromStatus (p _2 _3 _4 _5 _6 kind func msg _code : USize) : BaseIO USize := leaf 0 do
  let (kind, func, msg) := (← ofStruct p kind 0, ← ofStruct p func 1, ← ofStruct p msg 2)
  if kind.toUInt32 != 1 then raise "SystemError" "_PyErr_SetFromPyStatus() expects an error PyStatus"
  raise "RuntimeError" (← if func != 0 then do pure s!"{← cstr func}: {← cstr msg}" else cstr msg)

/-- `stderrprinter`: what stands for `sys.stderr` before there are files. -/
initialize printerT : Value ← do
  let t ← mkCls "builtins" "stderrprinter" (final := true)
  let fd (v : Value) : M Int := do (← payload Int v).get
  for n in ["close", "flush"] do regS t n "" fun _ _ => return .none
  regS t "fileno" "" fun v _ => return .int (← fd v)
  regS t "isatty" "" fun v _ => return .bool ((← Ffi.c "isatty" #[.i (← fd v)]) == 1)
  regS t "__repr__" "" fun v _ => return mkText s!"<stdprinter(fd={← fd v}) object at {← strV (← call (← getattr (.module builtinsD) "hex") #[← call (← getattr (.module builtinsD) "id") #[v]])}>"
  regS t "write" "text, /" fun v a => do
    let some s := a[0]!.prim.text? | typeError s!"write() argument 1 must be str, not {← typeName a[0]!}"
    call (← getattr (← importModule "posix") "write") #[.int (← fd v), ← callMeth (mkText s) "encode" #[.lit "utf-8", .lit "backslashreplace"]]
  for (n, v) in [("closed", Value.bool false), ("mode", .lit "w"), ("encoding", .none)] do regGet t n fun _ => return v
  return t
@[export PyFile_NewStdPrinter] def newStdPrinter (fd : UInt32) : BaseIO USize := do
  if fd != 1 && fd != 2 then return 0
  obj do mkInst printerT (fd.toNat : Int)

-- what only CPython's own tests look at
@[export PyLean_PyContext_NewHamtForTests] def newHamt : BaseIO USize := obj do call (← getattr (← importModule "_hamt") "hamt") #[]

/-- A text of `Lib/Sys.lean` written into the program when it is compiled: C may ask for it before Lean has started, and the seed of `PyConfig` is still to come then. -/
elab "written% " t:ident : term => do
  let text ← unsafe Lean.Elab.Term.evalTerm String (Lean.mkConst ``String) t
  return Lean.mkStrLit text
@[extern c inline "((size_t)lean_string_cstr(#1))"] private opaque literalPrim (s : @& String) : BaseIO USize
/-- Address of the bytes of a text that never goes: a literal. -/
@[noinline] private def literalAt (s : @& String) : BaseIO USize := literalPrim s
@[export Py_GetVersion] def getVersion : BaseIO USize := literalAt (written% versionText)
@[export Py_GetPlatform] def getPlatform : BaseIO USize := literalAt (written% platformText)
@[export Py_GetCopyright] def getCopyright : BaseIO USize := literalAt (written% copyrightText)
@[export Py_GetCompiler] def getCompiler : BaseIO USize := literalAt (written% compilerText)
@[export Py_GetBuildInfo] def getBuildInfo : BaseIO USize := literalAt (written% buildText)
@[export PyLean_Py_gitidentifier] def gitIdentifier : BaseIO USize := forEver "git" do cdup "main"
@[export PyLean_Py_gitversion] def gitVersion : BaseIO USize := forEver "gitv" do cdup ""
-- what the interpreter found at the start; nothing before
private def placeText (key : String) (f : Places → String) : BaseIO USize := do
  if !(← started.get) then return 0
  let s := f (← places.get)
  forEver s!"w-{key}-{s}" (wideDup s)
@[export PyLean_on_Py_GetProgramName] def getProgramName : BaseIO USize := do
  let n := (← config.get).programName
  if n.isNone then if !(← started.get) then return 0
  let n := n.getD "python3"
  forEver s!"w-name-{n}" (wideDup n)
@[export PyLean_on_Py_GetProgramFullPath] def getProgramFull : BaseIO USize := placeText "full" (·.exe)
@[export PyLean_on_Py_GetPrefix] def getPrefix : BaseIO USize := placeText "prefix" (·.prefix_)
@[export PyLean_on_Py_GetExecPrefix] def getExecPrefix : BaseIO USize := placeText "exec" (·.execPrefix)
@[export PyLean_on_Py_GetPythonHome] def getHome : BaseIO USize := do
  match (← config.get).home with
  | none | some "" => return 0
  | some h => forEver s!"w-home-{h}" (wideDup h)
@[export PyLean_on_Py_GetPath] def getPath : BaseIO USize := placeText "path" fun p => ":".intercalate p.paths.toList

-- ============================================================
-- Fork
-- ============================================================

private def forkCalls (fs : Array Value) : M Unit := do
  for f in fs do
    try discard <| call f #[] catch e => (← unraisableHook.get) e "Exception ignored in: " f
@[export PyOS_BeforeFork] def beforeFork : BaseIO Unit := do
  discard <| api 0 do forkCalls (← forkHooks.get).1.reverse; return 0
@[export PyOS_AfterFork_Parent] def afterForkParent : BaseIO Unit := discard <| api 0 do forkCalls (← forkHooks.get).2.1; return 0
@[export PyOS_AfterFork_Child] def afterForkInChild : BaseIO Unit := do
  (← afterForkChild.get)
  discard <| api 0 do forkCalls (← forkHooks.get).2.2; return 0
@[export PyOS_AfterFork] def afterFork : BaseIO Unit := afterForkInChild

-- ============================================================
-- Parts of `UnicodeEncodeError`, `UnicodeDecodeError`, `UnicodeTranslateError`
-- ============================================================

private def part (p : USize) (n : String) : M Value := do getattr (← fromC p) n
private def setPart (p : USize) (n : String) (v : Value) : BaseIO USize := int0 do setattr (← fromC p) n v
private def objPart (p : USize) (bytes : Bool) : M Value := do
  let v ← part p "object"
  match v.prim, bytes with
  | .bytes _, true | .str _, false | .wide _, false => return v
  | _, _ => typeError s!"object attribute must be {if bytes then "bytes" else "unicode"}"
/-- `start` and `end` kept inside the object, as the functions of C do. -/
private def edge (p out : USize) (bytes last : Bool) : BaseIO USize := int0 do
  let size := match (← objPart p bytes).prim with | .bytes b => b.size | .str s | .wide s => lenP s | _ => 0
  let .int n := (← part p (if last then "end" else "start")).prim | badCall
  let n := if last then (if n < 1 then 1 else n) else (if n < 0 then 0 else n)
  let n := if last then (if n > size then (size : Int) else n) else (if n ≥ size then (size : Int) - 1 else n)
  poke out (Ffi.usz n)
@[export PyUnicodeDecodeError_Create] def decodeErrorCreate (enc b n s e reason : USize) : BaseIO USize := obj do
  mkExc (excT "UnicodeDecodeError") #[← utf8At enc, .bytes (← getBytes b n), .int (Ffi.toI s), .int (Ffi.toI e), ← utf8At reason]
@[export PyUnicodeEncodeError_GetEncoding] def encodeErrorEnc (p : USize) : BaseIO USize := obj (part p "encoding")
@[export PyUnicodeDecodeError_GetEncoding] def decodeErrorEnc (p : USize) : BaseIO USize := obj (part p "encoding")
@[export PyUnicodeEncodeError_GetObject] def encodeErrorObj (p : USize) : BaseIO USize := obj (objPart p false)
@[export PyUnicodeDecodeError_GetObject] def decodeErrorObj (p : USize) : BaseIO USize := obj (objPart p true)
@[export PyUnicodeTranslateError_GetObject] def translateErrorObj (p : USize) : BaseIO USize := obj (objPart p false)
@[export PyUnicodeEncodeError_GetReason] def encodeErrorReason (p : USize) : BaseIO USize := obj (part p "reason")
@[export PyUnicodeDecodeError_GetReason] def decodeErrorReason (p : USize) : BaseIO USize := obj (part p "reason")
@[export PyUnicodeTranslateError_GetReason] def translateErrorReason (p : USize) : BaseIO USize := obj (part p "reason")
@[export PyUnicodeEncodeError_GetStart] def encodeErrorStart (p out : USize) : BaseIO USize := edge p out false false
@[export PyUnicodeDecodeError_GetStart] def decodeErrorStart (p out : USize) : BaseIO USize := edge p out true false
@[export PyUnicodeTranslateError_GetStart] def translateErrorStart (p out : USize) : BaseIO USize := edge p out false false
@[export PyUnicodeEncodeError_GetEnd] def encodeErrorEnd (p out : USize) : BaseIO USize := edge p out false true
@[export PyUnicodeDecodeError_GetEnd] def decodeErrorEnd (p out : USize) : BaseIO USize := edge p out true true
@[export PyUnicodeTranslateError_GetEnd] def translateErrorEnd (p out : USize) : BaseIO USize := edge p out false true
@[export PyUnicodeEncodeError_SetStart] def encodeErrorSetStart (p n : USize) : BaseIO USize := setPart p "start" (.int (Ffi.toI n))
@[export PyUnicodeDecodeError_SetStart] def decodeErrorSetStart (p n : USize) : BaseIO USize := setPart p "start" (.int (Ffi.toI n))
@[export PyUnicodeTranslateError_SetStart] def translateErrorSetStart (p n : USize) : BaseIO USize := setPart p "start" (.int (Ffi.toI n))
@[export PyUnicodeEncodeError_SetEnd] def encodeErrorSetEnd (p n : USize) : BaseIO USize := setPart p "end" (.int (Ffi.toI n))
@[export PyUnicodeDecodeError_SetEnd] def decodeErrorSetEnd (p n : USize) : BaseIO USize := setPart p "end" (.int (Ffi.toI n))
@[export PyUnicodeTranslateError_SetEnd] def translateErrorSetEnd (p n : USize) : BaseIO USize := setPart p "end" (.int (Ffi.toI n))
@[export PyUnicodeEncodeError_SetReason] def encodeErrorSetReason (p s : USize) : BaseIO USize := do setPart p "reason" (mkText (← cstr s))
@[export PyUnicodeDecodeError_SetReason] def decodeErrorSetReason (p s : USize) : BaseIO USize := do setPart p "reason" (mkText (← cstr s))
@[export PyUnicodeTranslateError_SetReason] def translateErrorSetReason (p s : USize) : BaseIO USize := do setPart p "reason" (mkText (← cstr s))

startsLean runStarts "Py_GetPath Py_GetPrefix Py_GetExecPrefix Py_GetProgramName Py_GetProgramFullPath Py_GetPythonHome Py_FatalError PySys_AddWarnOptionUnicode PySys_HasWarnOptions Py_AtExit"
returnsStatus runStatuses "Py_NewInterpreterFromConfig PyStatus_Ok PyStatus_Error PyStatus_NoMemory PyStatus_Exit"
underscored runNames "_Py_AtExit _PyErr_SetFromPyStatus _PyObject_GetCrossInterpreterData _PyCrossInterpreterData_NewObject _PyCrossInterpreterData_Release _PyContext_NewHamtForTests _Py_FatalErrorFunc _PySys_GetAttr _PySys_GetSizeOf _Py_IsFinalizing _Py_IsInterpreterFinalizing _Py_gitidentifier _Py_gitversion"

end LeanPython.VM.Capi
