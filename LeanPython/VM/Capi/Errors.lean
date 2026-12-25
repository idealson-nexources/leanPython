/- C API: exceptions (`Python/errors.c`). -/
import LeanPython.VM.Capi.Args
import LeanPython.VM.Lib.Sys
import LeanPython.VM.Lib.Time
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek poke8)

/-- An exception of class `cls` whose cause is another one (`_PyErr_FormatFromCause`). -/
def raiseFrom {α : Type} (cls msg : String) (e : Value) : M α := do
  let n ← mkExc (excT cls) #[.str msg]
  if let .exc x := n.prim then modExc x ({ · with cause := e, context := e, suppress := true })
  throw n
def badArgument {α : Type} : M α := typeError "bad argument type for built-in operation"

private def curAt : BaseIO USize := return (← tstate.get) + Off.ts.current_exception

@[export PyErr_SetObject] def errSetObject (c v : USize) : BaseIO Unit := do
  discard <| api 0 do
    discard <| getErr
    throw (← newExc (← fromC c) (← if v == 0 then pure .none else fromC v))
@[export PyErr_SetString] def errSetString (c s : USize) : BaseIO Unit := do
  discard <| api 0 do
    discard <| getErr
    throw (← newExc (← fromC c) (← utf8At s))
@[export PyErr_SetNone] def errSetNone (c : USize) : BaseIO Unit := errSetObject c 0
@[export PyErr_Occurred] def errOccurred : BaseIO USize := do
  let p ← peek (← curAt)
  if p == 0 then return 0 else tyOf p
@[export PyErr_Clear] def errClear : BaseIO Unit := do
  let at_ ← curAt
  let p ← peek at_
  poke at_ 0
  decRef? p
@[export PyErr_GetRaisedException] def errTake : BaseIO USize := do
  let at_ ← curAt
  let p ← peek at_
  poke at_ 0
  return p
@[export PyErr_SetRaisedException] def errPut (e : USize) : BaseIO Unit := do
  let at_ ← curAt
  let p ← peek at_
  poke at_ e
  decRef? p
@[export PyErr_Fetch] def errFetch (t v tb : USize) : BaseIO Unit := do
  let e ← errTake
  poke v e
  if e == 0 then
    poke t 0
    poke tb 0
  else
    let ty ← tyOf e
    incRef ty
    poke t ty
    let x ← peek (e + Off.exc.traceback)
    if x != 0 then incRef x
    poke tb x
@[export PyErr_Restore] def errRestore (t v tb : USize) : BaseIO Unit := do
  if t == 0 then errClear else
    discard <| api 0 do
      discard <| getErr
      let e ← newExc (← fromC t) (← if v == 0 then pure .none else fromC v)
      if tb != 0 && tb != noneC then if let .exc x := e.prim then
        let b ← fromC tb
        if !isCls (typeOf b) tracebackT then typeError "traceback must be a Traceback or None"
        modExc x ({ · with tb := b })
      throw e
    decRef t
  decRef? v
  decRef? tb
@[export PyErr_NormalizeException] def errNormalize (t v _tb : USize) : BaseIO Unit := do
  let c ← peek t
  if c == 0 then return
  let r ← peek v
  let q ← obj do newExc (← fromC c) (← if r == 0 then pure .none else fromC r)
  let q ← if q == 0 then errTake else pure q
  poke v q
  decRef? r
  let ty ← tyOf q
  incRef ty
  poke t ty
  decRef c
/-- `PyErr_GivenExceptionMatches` -/
partial def matchesExc (e c : Value) : BaseIO Bool := do
  match c with
  | .tuple a => a.anyM (matchesExc e ·)
  | _ =>
    let t ← if e matches .cls _ then pure e else typeOfM e
    if (c matches .cls _) && (← isSubclassRaw t baseExcT) then isSubclassRaw t c
    else return e.is c
@[export PyErr_GivenExceptionMatches] def errGivenMatches (e c : USize) : BaseIO USize := do
  if e == 0 || c == 0 then return 0
  leaf 0 do return ofBool (← matchesExc (← fromC e) (← fromC c))
@[export PyErr_ExceptionMatches] def errMatches (c : USize) : BaseIO USize := do errGivenMatches (← errOccurred) c
@[export PyErr_NoMemory] def errNoMemory : BaseIO USize := leaf 0 do throw (← mkExc (excT "MemoryError") #[])
@[export PyErr_BadArgument] def errBadArgument : BaseIO USize := leaf 0 badArgument
@[export PyErr_BadInternalCall] def errBadCall : BaseIO Unit := do discard <| leaf 0 badCall
@[export PyLean_PyErr_BadInternalCall] def errBadCallAt (file : USize) (line : UInt32) : BaseIO Unit := do
  discard <| leaf 0 do raise "SystemError" s!"{← cstr file}:{line}: bad argument to internal function"

/-- Call an exception class and make the result the current exception. -/
private def fromErrno (exc : USize) (files : Array Value) : BaseIO USize := do
  -- read before anything else can change it
  let n ← match ← Ffi.sym? (if Ffi.isMac then "__error" else "__errno_location") with | some f => (return (← Ffi.peek32 (← callRaw f)).toNat : BaseIO Nat) | none => pure 0
  leaf 0 do
    discard <| getErr
    if n == 4 then runSignals
    let msg ← if n == 0 then pure "Error" else strerror n
    let args := #[Value.int n, .str msg] ++ (match files with | #[a, b] => #[a, .int 0, b] | f => f)
    throw (← call (← fromC exc) args)
@[export PyErr_SetFromErrno] def errFromErrno (exc : USize) : BaseIO USize := fromErrno exc #[]
@[export PyErr_SetFromErrnoWithFilenameObject] def errFromErrnoFile (exc file : USize) : BaseIO USize := do
  if file == 0 then fromErrno exc #[] else
    let n ← errnoNow
    match ← (fromC file).toBaseIO with
    | .ok v => errnoSet n; fromErrno exc #[v]
    | .error e => setErr e; return 0
where
  errnoNow : BaseIO UInt32 := do match ← Ffi.sym? (if Ffi.isMac then "__error" else "__errno_location") with | some f => Ffi.peek32 (← callRaw f) | none => return 0
  errnoSet (n : UInt32) : BaseIO Unit := do if let some f := ← Ffi.sym? (if Ffi.isMac then "__error" else "__errno_location") then Ffi.poke32 (← callRaw f) n
@[export PyErr_SetFromErrnoWithFilename] def errFromErrnoName (exc file : USize) : BaseIO USize := do
  let n ← errFromErrnoFile.errnoNow
  let s ← cstr file
  errFromErrnoFile.errnoSet n
  fromErrno exc (if file == 0 then #[] else #[.str s])
@[export PyErr_SetFromErrnoWithFilenameObjects] def errFromErrnoFiles (exc a b : USize) : BaseIO USize := do
  if b == 0 then return ← errFromErrnoFile exc a
  let n ← errFromErrnoFile.errnoNow
  match ← (do return #[← fromC a, ← fromC b] : M (Array Value)).toBaseIO with
  | .ok fs => errFromErrnoFile.errnoSet n; fromErrno exc fs
  | .error e => setErr e; return 0
@[export PyErr_SetImportErrorSubclass] def errImportSub (exc msg name path : USize) : BaseIO USize := api 0 do
  let c ← fromC exc
  if !(← isSubclassRaw c (excT "ImportError")) then typeError "expected a subclass of ImportError"
  if msg == 0 then typeError "expected a message argument"
  let opt (p : USize) : M Value := if p == 0 then pure .none else fromC p
  throw (← callKw c #[← fromC msg] #[("name", ← opt name), ("path", ← opt path)])
@[export PyErr_SetImportError] def errImport (msg name path : USize) : BaseIO USize := do
  errImportSub (← peek (← symAddr "PyExc_ImportError")) msg name path

@[export PyErr_NewException] def errNewException (name base dict : USize) : BaseIO USize := obj do
  let full ← cstr name
  let parts := full.splitOn "."
  if parts.length < 2 then raise "SystemError" "PyErr_NewException: name must be module.class"
  let d ← if dict == 0 then mkDict .empty else fromC dict
  if let .dict r := d.prim then
    if ((← rdDict r).getStr? "__module__").isNone then modDict r (·.setStr "__module__" (.str (".".intercalate parts.dropLast)))
  let b ← if base == 0 then pure (excT "Exception") else fromC base
  call typeT #[.str parts.getLast!, if b.prim matches .tuple _ then b else .tuple #[b], d]
@[export PyErr_NewExceptionWithDoc] def errNewExceptionDoc (name doc base dict : USize) : BaseIO USize := do
  let d ← if dict == 0 then toC (← mkDict .empty) else do incRef dict; pure dict
  let r ← api 0 do
    if doc != 0 then if let .dict r := (← fromC d).prim then modDict r (·.setStr "__doc__" (← utf8At doc))
    return 1
  let r ← if r == 0 then pure 0 else errNewException name base d
  decRef d
  return r

def warnC (cat : USize) (msg : Value) (level : Int) (source : Value := .none) : M Unit := do
  let c ← if cat == 0 then pure (excT "RuntimeWarning") else fromC cat
  discard <| callKw (← getattr (← importModule "_warnings") "warn") #[msg, c, .int (max level 1)] (if source matches .none then #[] else #[("source", source)])
@[export PyErr_WarnEx] def errWarnEx (cat msg level : USize) : BaseIO USize := int0 do warnC cat (← utf8At msg) (Ffi.toI level)
@[export PyLean_VaWarnFormat] def errWarnFormat (cat level fmt va : USize) : BaseIO USize := int0 do
  warnC cat (.str (← withVa va (fromFormat fmt ·))) (Ffi.toI level)
@[export PyLean_VaResourceWarning] def errResourceWarning (source level fmt va : USize) : BaseIO USize := int0 do
  let s ← withVa va (fromFormat fmt ·)
  warnC (← peek (← symAddr "PyExc_ResourceWarning")) (.str s) (Ffi.toI level) (← if source == 0 then pure .none else fromC source)
@[export PyErr_WarnExplicitObject] def errWarnExplicitObject (cat msg file : USize) (line : UInt32) (module reg : USize) : BaseIO USize := int0 do
  let m ← if module == 0 then pure .none else fromC module
  let r ← if reg == 0 then pure .none else fromC reg
  discard <| call (← getattr (← importModule "_warnings") "warn_explicit")
    #[← fromC msg, ← if cat == 0 then pure (excT "RuntimeWarning") else fromC cat, ← fromC file, .int line.toInt32.toInt, m, r]
@[export PyErr_WarnExplicit] def errWarnExplicit (cat msg file : USize) (line : UInt32) (module reg : USize) : BaseIO USize := do
  let a ← obj (utf8At msg)
  if a == 0 then return 0 - 1
  let b ← toC (.str (← cstr file))
  let c ← if module == 0 then pure 0 else toC (.str (← cstr module))
  let r ← errWarnExplicitObject cat a b line c reg
  for p in [a, b, c] do decRef? p
  return r

@[export PyErr_WriteUnraisable] def errUnraisable (o : USize) : BaseIO Unit := do
  discard <| api 0 do
    if let some e ← getErr then
      (← unraisableHook.get) e "Exception ignored in: " (← if o == 0 then pure .none else fromC o)
    return 0
@[export PyErr_CheckSignals] def errCheckSignals : BaseIO USize := int0 runSignals
@[export PyErr_SetInterruptEx] def errInterruptEx (n : UInt32) : BaseIO USize := do
  if n == 0 || n > 64 then return 0 - 1
  discard <| Ffi.sigState 4 n.toUSize
  return 0
@[export PyErr_SetInterrupt] def errInterrupt : BaseIO Unit := do discard <| errInterruptEx 2
@[export PyErr_DisplayException] def errDisplayException (e : USize) : BaseIO Unit := do
  discard <| api 0 do
    showExc (← fromC e) (← stdNow "stderr")
    return 0
@[export PyErr_Display] def errDisplay (_c e tb : USize) : BaseIO Unit := do
  discard <| api 0 do
    let v ← fromC e
    if tb != 0 && tb != noneC then if let .exc x := v.prim then if (← rdExc x).tb matches .none then
      let t ← fromC tb
      modExc x ({ · with tb := t })
    showExc v (← stdNow "stderr")
    return 0
@[export PyErr_PrintEx] def errPrintEx (setVars : UInt32) : BaseIO Unit := do
  discard <| api 0 do
    let some e ← getErr | return 0
    if ← isExc e "SystemExit" then
      -- CPython leaves the process here
      flushStd
      let code := ((← tryAttr e "code").getD .none)
      match code.prim with
      | .none => discard <| Ffi.c "exit" #[.i 0]
      | .int n => discard <| Ffi.c "exit" #[.i n]
      | _ => toStderr ((← strV code) ++ "\n"); flushStd; discard <| Ffi.c "exit" #[.i 1]
    let tb ← match e.prim with | .exc x => pure (← rdExc x).tb | _ => pure .none
    if setVars != 0 then
      for (n, v) in [("last_exc", e), ("last_type", typeOf e), ("last_value", e), ("last_traceback", tb)] do modDict sysD (·.setStr n v)
    match (← rdDict sysD).getStr? "excepthook" with
    | some h =>
      try discard <| call h #[← typeOfM e, e, tb]
      catch e2 =>
        toStderr "Error in sys.excepthook:\n"
        showExc e2 (← stdNow "stderr")
        toStderr "\nOriginal exception was:\n"
        showExc e (← stdNow "stderr")
    | none =>
      toStderr "sys.excepthook is missing\n"
      showExc e (← stdNow "stderr")
    return 0
where
  flushStd : M Unit := do
    for n in ["stdout", "stderr"] do
      match ← stdNow n with
      | .none => pure ()
      | f => try discard <| callMeth f "flush" #[] catch _ => pure ()
@[export PyErr_Print] def errPrint : BaseIO Unit := errPrintEx 1

-- The exception being handled: the interpreter's `curExc` follows `exc_info` (see `handledIn`).
@[export PyErr_GetHandledException] def errHandled : BaseIO USize := do
  let p ← handledAt
  if p == 0 || p == noneC then return 0
  incRef p
  return p
@[export PyErr_SetHandledException] def errSetHandled (e : USize) : BaseIO Unit := do
  let at_ ← peek ((← tstate.get) + Off.ts.exc_info)
  let old ← peek at_
  if e != 0 && e != noneC then incRef e; poke at_ e else poke at_ 0
  decRef? old
@[export PyErr_GetExcInfo] def errGetExcInfo (t v tb : USize) : BaseIO Unit := do
  let e ← errHandled
  poke v e
  if e == 0 then
    poke t noneC
    poke tb noneC
  else
    let ty ← tyOf e
    incRef ty
    poke t ty
    let x ← peek (e + Off.exc.traceback)
    if x != 0 then incRef x
    poke tb (if x == 0 then noneC else x)
@[export PyErr_SetExcInfo] def errSetExcInfo (t v tb : USize) : BaseIO Unit := do
  errSetHandled v
  decRef? v
  -- as in 3.12: these two follow from the value
  decRef? t
  decRef? tb

@[export PyException_GetTraceback] def excGetTb (e : USize) : BaseIO USize := newOr0 e fun d => d.tb
where
  newOr0 (e : USize) (f : ExcData → Value) : BaseIO USize := api 0 do
    let .exc x := (← fromC e).prim | badCall
    match f (← rdExc x) with
    | .none | .unbound => return 0
    | v => toC v
def excSet (e : USize) (f : ExcData → ExcData) : M Unit := do
  let v ← fromC e
  let .exc x := v.prim | badCall
  modExc x f
  fillExc e x
@[export PyException_SetTraceback] def excSetTb (e tb : USize) : BaseIO USize := int0 do
  if tb == 0 then typeError "__traceback__ may not be deleted"
  let t ← fromC tb
  if !(t matches .none) then if (← tpName (← typeOfM t)) != "traceback" then typeError "__traceback__ must be a traceback or None"
  excSet e ({ · with tb := t })
@[export PyException_GetContext] def excGetContext (e : USize) : BaseIO USize := excGetTb.newOr0 e (·.context)
@[export PyException_GetCause] def excGetCause (e : USize) : BaseIO USize := excGetTb.newOr0 e (·.cause)
@[export PyException_SetContext] def excSetContext (e c : USize) : BaseIO Unit := do
  discard <| int0 do
    let v ← if c == 0 then pure .none else fromC c
    excSet e ({ · with context := v })
  decRef? c
@[export PyException_SetCause] def excSetCause (e c : USize) : BaseIO Unit := do
  discard <| int0 do
    let v ← if c == 0 then pure .none else fromC c
    excSet e ({ · with cause := v, suppress := true })
  decRef? c
@[export PyException_GetArgs] def excGetArgs (e : USize) : BaseIO USize := excGetTb.newOr0 e fun d => .tuple d.args
@[export PyException_SetArgs] def excSetArgs (e a : USize) : BaseIO Unit := do
  discard <| int0 do
    let .tuple t := (← fromC a).prim | badCall
    excSet e ({ · with args := t })
@[export PyExceptionClass_Name] def excClassName (c : USize) : BaseIO USize := peek (c + Off.ty.tp_name)

/-- One line of a source file, 0 if there is none. -/
def programText (file : Value) (line : Int) : M USize := do
  if line ≤ 0 then return 0
  match ← (callMeth (← importModule "linecache") "getline" #[file, .int line]).toBaseIO with
  | .ok (.str s) => if s.isEmpty then return 0 else toC (.str s)
  | _ => return 0
@[export PyErr_ProgramTextObject] def errProgramText (file : USize) (line : UInt32) : BaseIO USize := api 0 do
  if file == 0 then return 0 else programText (← fromC file) line.toInt32.toInt
@[export PyErr_ProgramText] def errProgramTextName (file : USize) (line : UInt32) : BaseIO USize := api 0 do
  if file == 0 then return 0 else programText (.str (← cstr file)) line.toInt32.toInt
def syntaxLocation (file : Option Value) (line col : Int) (endLine endCol : Int := -1) : BaseIO Unit := do
  let p ← errTake
  if p == 0 then return
  discard <| int0 do
    let e ← fromC p
    let put (n : String) (v : Value) : M Unit := try setattr e n v catch _ => pure ()
    let num (n : Int) : Value := if n ≥ 0 then .int n else .none
    put "lineno" (.int line)
    put "offset" (num col)
    put "end_lineno" (num endLine)
    put "end_offset" (num endCol)
    if let some f := file then
      put "filename" f
      let t ← programText f line
      if t != 0 then put "text" (← takeC t)
    if !(← typeOfM e).is (excT "SyntaxError") then
      if (← tryAttr e "msg").isNone then put "msg" (.str (← strV e))
      if (← tryAttr e "print_file_and_line").isNone then put "print_file_and_line" .none
  errPut p
@[export PyErr_SyntaxLocationObject] def errSyntaxObject (file : USize) (line col : UInt32) : BaseIO Unit := do
  syntaxLocation (← if file == 0 then pure none else pure (← (fromC file).toBaseIO).toOption) line.toInt32.toInt col.toInt32.toInt
@[export PyErr_RangedSyntaxLocationObject] def errSyntaxRange (file : USize) (line col eline ecol : UInt32) : BaseIO Unit := do
  syntaxLocation (← if file == 0 then pure none else pure (← (fromC file).toBaseIO).toOption) line.toInt32.toInt col.toInt32.toInt eline.toInt32.toInt ecol.toInt32.toInt
@[export PyErr_SyntaxLocationEx] def errSyntaxEx (file : USize) (line col : UInt32) : BaseIO Unit := do
  syntaxLocation (← if file == 0 then pure none else pure (some (.str (← cstr file)))) line.toInt32.toInt col.toInt32.toInt
@[export PyErr_SyntaxLocation] def errSyntax (file : USize) (line : UInt32) : BaseIO Unit := errSyntaxEx file line 0xFFFFFFFF

underscored errorsNames "_PyErr_BadInternalCall"

end LeanPython.VM.Capi
