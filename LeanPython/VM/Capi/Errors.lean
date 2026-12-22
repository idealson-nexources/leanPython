/- C API: exceptions (`Python/errors.c`). -/
import LeanPython.VM.Capi.Args
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek poke8)

/-- An exception of class `cls` whose cause is another one (`_PyErr_FormatFromCause`). -/
def raiseFrom {α : Type} (cls msg : String) (e : Value) : M α := do
  let n ← mkExc (excT cls) #[.str msg]
  if let .exc x := n.prim then modExc x ({ · with cause := e, context := e, suppress := true })
  throw n
def badArgument {α : Type} : M α := typeError "bad argument type for built-in operation"
def badCall {α : Type} : M α := raise "SystemError" "bad argument to internal function"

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

underscored errorsNames "_PyErr_BadInternalCall"

end LeanPython.VM.Capi
