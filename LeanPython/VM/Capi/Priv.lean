/- C API: private functions that extension modules use all the same, files of `marshal`, `PyODict_*`. -/
import LeanPython.VM.Capi.Import
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek)

-- Freeing deep structures: after 50 nested deallocators the others wait (`_PyTrash_*`, the macros `Py_TRASHCAN_BEGIN` and `END`).

/-- By C stack: nesting and what waits. -/
initialize trash : Cell (Std.HashMap USize (Nat × Array USize)) ← mkCell {}
@[export PyLean_PyTrash_begin] def trashBegin (ts o : USize) : BaseIO USize := do
  let ts ← stackIn ts
  let (n, late) := (← trash.get).getD ts (0, #[])
  if n ≥ 50 then
    trash.modify (·.insert ts (n, late.push o))
    return 1
  trash.modify (·.insert ts (n + 1, late))
  return 0
@[export PyLean_PyTrash_end] partial def trashEnd (st : USize) : BaseIO Unit := do
  let ts ← stackIn st
  let (n, late) := (← trash.get).getD ts (1, #[])
  if n > 1 then trash.modify (·.insert ts (n - 1, late)) else
    if late.isEmpty then trash.modify (·.erase ts) else
      -- still nested, so that these do not come back here
      trash.modify (·.insert ts (1, #[]))
      for o in late do discard <| callRaw (← peek ((← tyOf o) + Off.ty.tp_dealloc)) o
      trashEnd st
@[export PyLean_PyTrash_cond] def trashCond (o dealloc : USize) : BaseIO USize :=
  return if (← peek ((← tyOf o) + Off.ty.tp_dealloc)) == dealloc then 1 else 0

-- Errors

@[export PyLean_VaFormatFromCause] def errFromCause (c fmt va : USize) : BaseIO USize := api 0 do
  let old ← getErr
  let e ← newExc (← fromC c) (.str (← withVa va (fromFormat fmt ·)))
  if let some o := old then if let .exc x := e.prim then modExc x ({ · with cause := o, context := o, suppress := true })
  throw e
@[export PyLean_PyErr_WriteUnraisableMsg] def errUnraisableMsg (msg o : USize) : BaseIO Unit := do
  discard <| api 0 do
    if let some e ← getErr then
      (← unraisableHook.get) e (← if msg == 0 then pure "Exception ignored in: " else pure s!"Exception ignored {← cstr msg}") (← if o == 0 then pure .none else fromC o)
    return 0
@[export PyLean_PyErr_GetTopmostException] partial def errTopmost (ts : USize) : BaseIO USize := do go (← peek (ts + Off.ts.exc_info))
where
  go (item : USize) : BaseIO USize := do
    let p ← peek item
    let prev ← peek (item + 8)
    if (p == 0 || p == noneC) && prev != 0 then go prev else return item
@[export PyLean_PyErr_GetExcInfo] def errGetExcInfoT (_ts t v tb : USize) : BaseIO Unit := errGetExcInfo t v tb
@[export PyLean_PyErr_GetHandledException] def errHandledT (_ts : USize) : BaseIO USize := errHandled
@[export PyLean_PyErr_SetHandledException] def errSetHandledT (_ts e : USize) : BaseIO Unit := errSetHandled e
@[export PyLean_PyErr_CheckSignals] def errCheckSignalsP : BaseIO USize := errCheckSignals
@[export PyLean_PyErr_CheckSignalsTstate] def errCheckSignalsT (_ts : USize) : BaseIO USize := errCheckSignals
@[export PyLean_PyErr_SetKeyError] def errSetKeyError (k : USize) : BaseIO Unit := do
  discard <| api 0 do
    discard <| getErr
    throw (← mkExc (excT "KeyError") #[← fromC k])
/-- The exception given becomes the context of the current one, or the current one. -/
@[export PyLean_PyErr_ChainExceptions1] def errChain (e : USize) : BaseIO Unit := do
  if e == 0 then return
  let p ← errTake
  if p == 0 then errPut e else
    excSetContext p e
    errPut p
@[export PyLean_PyErr_ChainExceptions] def errChain3 (t v tb : USize) : BaseIO Unit := do
  if t == 0 then return
  let p ← errTake
  errRestore t v tb
  let e ← errTake
  if p != 0 then errPut p
  errChain e
@[export PyLean_PyErr_ProgramDecodedTextObject] def errDecodedText (file : USize) (line : UInt32) (_encoding : USize) : BaseIO USize := errProgramText file line
@[export PyLean_PyException_AddNote] def excAddNote (e note : USize) : BaseIO USize := int0 do
  discard <| callMeth (← fromC e) "add_note" #[← fromC note]

/-- `module.qualname()`, for messages. -/
@[export PyLean_PyObject_FunctionStr] def functionStr (o : USize) : BaseIO USize := obj do
  let f ← fromC o
  match ← tryAttr f "__qualname__" with
  | none => return .str (← strV f)
  | some q =>
    let m := (← tryAttr f "__module__").getD .none
    let own := match m with | .none => true | .str "builtins" => true | _ => false
    let pre ← if own then pure "" else pure ((← strV m) ++ ".")
    return .str s!"{pre}{← strV q}()"

-- Imports

@[export PyLean_PyImport_AcquireLock] def importLock (_ : USize) : BaseIO Unit := do
  discard <| int0 do discard <| callMeth (← importModule "_imp") "acquire_lock" #[]
@[export PyLean_PyImport_ReleaseLock] def importUnlock (_ : USize) : BaseIO USize := do
  if (← int0 do discard <| callMeth (← importModule "_imp") "release_lock" #[]) == 0 then return 1
  errClear
  return 0 - 1
@[export PyLean_PyImport_SetModule] def importSetModule (name m : USize) : BaseIO USize := int0 do
  let k ← fromC name
  let v ← fromC m
  setitem (.dict sysModules) k v
@[export PyLean_PyImport_SetModuleString] def importSetModuleName (name m : USize) : BaseIO USize := int0 do
  let v ← fromC m
  modDict sysModules (·.setStr (← cstr name) v)
@[export PyLean_PyModuleSpec_IsInitializing] def specInitializing (spec : USize) : BaseIO USize := do
  if spec == 0 then return 0
  let r ← api 0 do
    match ← tryAttr (← fromC spec) "_initializing" with
    | some v => return if ← truthy v then 1 else 0
    | none => return 0
  errClear
  return r

-- `marshal` with files of C

private def cFile (name : String) (a b c d : USize) : M USize := do
  let some f ← Ffi.sym? name | raise "RuntimeError" s!"{name} is not available"
  callRaw f a b c d
/-- The object at the place of the file, which is then after it. -/
@[export PyMarshal_ReadObjectFromFile] def marshalReadFile (f : USize) : BaseIO USize := obj do
  mloadTop fun n => do
    if n == 0 then return .empty
    let b ← calloc n.toUSize
    let k ← cFile "fread" b 1 n.toUSize f
    let r ← getBytes b k
    cfree b
    return r
@[export PyMarshal_ReadLastObjectFromFile] def marshalReadLast (f : USize) : BaseIO USize := marshalReadFile f
private def readFrom (f : USize) (n : Nat) : BaseIO USize := api (0 - 1) do
  let mut r : Nat := 0
  for i in [0:n] do
    let c := (← cFile "fgetc" f 0 0 0).toUInt32
    if c == 0xFFFFFFFF then raise "EOFError" "EOF read where not expected"
    r := r ||| (c.toNat <<< (8 * i))
  let half := 1 <<< (8 * n - 1)
  return Ffi.usz (if r ≥ half then (r : Int) - (2 * half : Nat) else r)
@[export PyMarshal_ReadLongFromFile] def marshalReadLong (f : USize) : BaseIO USize := readFrom f 4
@[export PyMarshal_ReadShortFromFile] def marshalReadShort (f : USize) : BaseIO USize := readFrom f 2
@[export PyMarshal_WriteLongToFile] def marshalWriteLong (x f : USize) (_version : UInt32) : BaseIO Unit := do
  discard <| leaf 0 do
    for i in [0:4] do discard <| cFile "fputc" ((x >>> (8 * i.toUSize)) &&& 255) f 0 0
    return 0
@[export PyMarshal_WriteObjectToFile] def marshalWriteFile (o f : USize) (version : UInt32) : BaseIO Unit := do
  let b ← marshalWrite o version
  if b != 0 then
    discard <| leaf 0 do cFile "fwrite" (b + Off.bytes.ob_sval) 1 (← peek (b + Off.var.ob_size)) f
    decRef b

-- `OrderedDict`

@[export PyODict_New] def odictNew : BaseIO USize := obj do call (← getattr (← importModule "collections") "OrderedDict") #[]
@[export PyODict_SetItem] def odictSet (o k v : USize) : BaseIO USize := int0 do setitem (← fromC o) (← fromC k) (← fromC v)
@[export PyODict_DelItem] def odictDel (o k : USize) : BaseIO USize := int0 do delitem (← fromC o) (← fromC k)

@[export PyLean_PyArg_UnpackKeywordsWithVararg] def argUnpackVararg (args0 n0 kwargs kwnames parser : USize) (minpos maxpos minkw vararg : UInt32) (buf : USize) : BaseIO USize := api 0 do
  if parser == 0 then badCall
  let args := if args0 == 0 && n0 == 0 then buf else args0
  let n := n0.toNat
  let (minpos, maxpos, minkw, vararg) := (minpos.toNat, maxpos.toNat, minkw.toNat, vararg.toNat)
  let limit := if minkw > 0 then maxpos + minkw else minpos
  let kw ← if kwargs != 0 then dictKw kwargs else stackKw args n0 kwnames
  let (keys, pos) ← parserKeys parser
  let name ← parserName parser
  let fn := match name with | some s => cut s 200 ++ "()" | none => "function"
  let minonly := Nat.min pos minpos
  if n < minonly then
    typeError s!"{fn} takes {if minonly < maxpos then "at least" else "exactly"} {minonly} positional argument{if minonly == 1 then "" else "s"} ({n} given)"
  let given ← readStack args n0
  let extra := n - maxpos
  let mut left := kw.count
  let mut out := Array.replicate (keys.size + 1) (0 : USize)
  for i in [0 : min n vararg] do out := out.set! i given[i]!
  for i in [max n pos - extra : keys.size] do
    let p ← if left > 0 then kw.get keys[i]! else pure 0
    out := out.set! (if i < vararg then i else i + 1) p
    if p != 0 then left := left - 1
    else if i < minpos || (maxpos ≤ i && i < limit) then typeError s!"{fn} missing required argument '{keys[i]!}' (pos {i + 1})"
  if left > 0 then unexpectedKw kw (keys.extract pos keys.size) (if name.isSome then fn else "this function")
  let t ← toC (.tuple (← (given.extract vararg n).mapM fromC))
  out := out.set! vararg t
  for h : i in [0 : out.size] do poke (buf + i.toUSize * 8) out[i]
  return buf

@[export PyLean_Py_convert_optional_to_ssize_t] def convertOptional (o out : USize) : BaseIO USize := api 0 do
  let v ← fromC o
  if v matches .none then return 1
  let some n ← index? v | typeError s!"argument should be integer or None, not {cut (← typeName v) 200}"
  poke out (Ffi.usz n)
  return 1
@[export PyLean_PyObject_IsFreed] def objectFreed (o : USize) : BaseIO USize := do
  -- freed blocks are not filled with a pattern, as in a build of CPython without debugging
  if o == 0 then return 1
  return if (← peek (o + 8)) == 0 then 1 else 0

underscored privNames "_Py_convert_optional_to_ssize_t _PyObject_IsFreed _PyTrash_begin _PyTrash_end _PyTrash_cond _PyErr_WriteUnraisableMsg _PyErr_GetTopmostException _PyErr_GetExcInfo _PyErr_GetHandledException _PyErr_SetHandledException _PyErr_CheckSignals _PyErr_CheckSignalsTstate _PyErr_SetKeyError _PyErr_ChainExceptions1 _PyErr_ChainExceptions _PyErr_ProgramDecodedTextObject _PyException_AddNote _PyObject_FunctionStr _PyImport_AcquireLock _PyImport_ReleaseLock _PyImport_SetModule _PyImport_SetModuleString _PyModuleSpec_IsInitializing _PyArg_UnpackKeywordsWithVararg"

end LeanPython.VM.Capi
