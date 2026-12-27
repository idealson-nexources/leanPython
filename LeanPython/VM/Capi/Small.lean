/- `codecs.h`, and small functions of `object.h`, `ceval.h`, `longobject.h`: references, printing, names given as `_Py_Identifier`. -/
import LeanPython.VM.Capi.Dict
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 toI)

-- ============================================================
-- References
-- ============================================================

@[export Py_IncRef] def pyIncRef (o : USize) : BaseIO Unit := do if o != 0 then incRef o
@[export Py_DecRef] def pyDecRef (o : USize) : BaseIO Unit := do if o != 0 then decRefC o
@[export PyLean_Py_IncRef] def pyIncRef' (o : USize) : BaseIO Unit := incRef o
@[export PyLean_Py_DecRef] def pyDecRef' (o : USize) : BaseIO Unit := decRefC o
@[export PyLean_Py_NewReference] def newReference (o : USize) : BaseIO Unit := poke o 1
@[export PyLean_Py_NewReferenceNoTotal] def newReferenceNoTotal (o : USize) : BaseIO Unit := poke o 1
@[export Py_NewRef] def pyNewRef (o : USize) : BaseIO USize := do incRef o; return o
@[export Py_XNewRef] def pyXNewRef (o : USize) : BaseIO USize := do if o != 0 then incRef o; return o else return 0
@[export Py_Is] def pyIs (a b : USize) : BaseIO USize := return ofBool (a == b)
@[export Py_IsNone] def pyIsNone (a : USize) : BaseIO USize := return ofBool (a == noneC)

/-- Objects whose `repr` is being made, and by which thread. -/
initialize inRepr : Cell (Array (Nat × USize)) ← mkCell #[]
@[export Py_ReprEnter] def reprEnter (o : USize) : BaseIO USize := do
  let me ← Ffi.holder.get
  if (← inRepr.get).contains (me, o) then return 1
  inRepr.modify (·.push (me, o))
  return 0
@[export Py_ReprLeave] def reprLeave (o : USize) : BaseIO Unit := do
  let me ← Ffi.holder.get
  inRepr.modify (·.erase (me, o))

-- ============================================================
-- Names given as `_Py_Identifier`, whose first field is the text
-- ============================================================

@[export PyLean_PyObject_GetAttrId] def getAttrId (o id : USize) : BaseIO USize := do getAttrS o (← peek id)
@[export PyLean_PyObject_SetAttrId] def setAttrId (o id v : USize) : BaseIO USize := do setAttrS o (← peek id) v
@[export PyLean_PyObject_LookupAttrId] def lookupAttrId (o id res : USize) : BaseIO USize := do
  let n ← fromId id
  if n == 0 then return 0 - 1
  lookupAttr o n res

-- ============================================================
-- Printing, slices, copies
-- ============================================================

/-- Write into a `FILE*`: the `repr`, or the `str` with the flag 1. -/
@[export PyObject_Print] def objectPrint (o file : USize) (flags : UInt32) : BaseIO USize := api (0 - 1) do
  let s ← if o == 0 then pure "<nil>" else do
    let v ← fromC o
    if flags &&& 1 != 0 then
      let some s := ((← strObj v).prim).text? | badCall
      pure s
    else reprV v
  let b ← encodeS s "utf-8" "backslashreplace"
  let m ← calloc (b.usize + 1)
  putBytes m b
  let n ← callRaw (← symAddr "fwrite") m 1 b.usize file
  cfree m
  if n != b.usize then raise "OSError" "write error"
  return 0
/-- Bound of a slice, cut to what a `Py_ssize_t` holds: 1, or 0 with an exception. -/
def sliceBound (v at_ : USize) : BaseIO USize := api 0 do
  let some n ← index? (← fromC v) | typeError "slice indices must be integers or None or have an __index__ method"
  poke at_ (Ffi.usz (max (-0x8000000000000000) (min 0x7FFFFFFFFFFFFFFF n)))
  return 1
@[export PyLean_PyEval_SliceIndex] def evalSliceIndex (v at_ : USize) : BaseIO USize := do if v == noneC then return 1 else sliceBound v at_
@[export PyLean_PyEval_SliceIndexNotNone] def evalSliceIndexNotNone (v at_ : USize) : BaseIO USize := sliceBound v at_
/-- `_PyLong_New`: an `int` whose digits (30 bits each) the caller fills. -/
@[export PyLean_PyLong_New] def longNew (n : USize) : BaseIO USize := leaf 0 do
  if n > 0x0FFFFFFFFFFFFFFF then raise "OverflowError" "too many digits in integer"
  let p ← newBlockC (← intTy) (Off.long.ob_digit + (max n 1) * 4)
  if p == 0 then return 0
  poke (p + Off.long.lv_tag) (if n == 0 then 1 else n * 8)
  return p
/-- `_PyLong_Copy`: a block of its own, with no value yet, which the caller may change before it shows it; a small int is the one that all share. -/
@[export PyLean_PyLong_Copy] def longCopy (o : USize) : BaseIO USize := do
  match ← (longOnly o).toBaseIO with
  | .error e => leaf 0 (throw e)
  | .ok n =>
    if oneInt n then return ← newInt n
    let p ← longNew (digitsOf n.natAbs).size.toUSize
    if p != 0 then fillInt p n
    return p
@[export PyLean_PyUnicode_ToFoldedFull] def uFoldedFull (c : UInt32) (res : USize) : BaseIO USize := do
  match ← (callMeth (mkText (strN c.toNat)) "casefold" #[]).toBaseIO with
  | .ok (.str s) | .ok (.wide s) => putPoints s res
  | _ => putPoints (strN c.toNat) res

-- ============================================================
-- Codecs
-- ============================================================

@[export PyCodec_Register] def codecRegister (f : USize) : BaseIO USize := int0 do discard <| codecCall "register" #[← fromC f]
@[export PyCodec_Unregister] def codecUnregister (f : USize) : BaseIO USize := int0 do discard <| codecCall "unregister" #[← fromC f]
def codecInfo (enc : USize) : M Value := do codecCall "lookup" #[mkText (← encodingOf enc)]
@[export PyLean_PyCodec_Lookup] def codecLookup (enc : USize) : BaseIO USize := obj do codecInfo enc
@[export PyCodec_KnownEncoding] def codecKnown (enc : USize) : BaseIO USize := test do discard <| codecInfo enc; return true
@[export PyCodec_Encoder] def codecEncoder (enc : USize) : BaseIO USize := obj do getitem (← codecInfo enc) (.int 0)
@[export PyCodec_Decoder] def codecDecoder (enc : USize) : BaseIO USize := obj do getitem (← codecInfo enc) (.int 1)
def errorsArg (e : USize) : BaseIO (Array Value) := if e == 0 then pure #[] else return #[mkText (← cstr e)]
def codecRun (f : String) (o enc errors : USize) : BaseIO USize := obj do
  codecCall f (#[← fromC o, mkText (← encodingOf enc)] ++ (← errorsArg errors))
@[export PyCodec_Encode] def codecEncode (o enc errors : USize) : BaseIO USize := codecRun "encode" o enc errors
@[export PyCodec_Decode] def codecDecode (o enc errors : USize) : BaseIO USize := codecRun "decode" o enc errors
def codecMake (f : Nm) (enc : USize) (rest : M (Array Value)) : BaseIO USize := obj do
  callMeth (← codecInfo enc) f (← rest)
@[export PyCodec_IncrementalEncoder] def codecIncEncoder (enc e : USize) : BaseIO USize := codecMake "incrementalencoder" enc (errorsArg e)
@[export PyCodec_IncrementalDecoder] def codecIncDecoder (enc e : USize) : BaseIO USize := codecMake "incrementaldecoder" enc (errorsArg e)
@[export PyCodec_StreamReader] def codecReader (enc stream e : USize) : BaseIO USize := codecMake "streamreader" enc do
  return #[← fromC stream] ++ (← errorsArg e)
@[export PyCodec_StreamWriter] def codecWriter (enc stream e : USize) : BaseIO USize := codecMake "streamwriter" enc do
  return #[← fromC stream] ++ (← errorsArg e)
@[export PyCodec_RegisterError] def codecRegisterError (n f : USize) : BaseIO USize := int0 do discard <| codecCall "register_error" #[mkText (← cstr n), ← fromC f]
@[export PyCodec_LookupError] def codecLookupError (n : USize) : BaseIO USize := obj do codecCall "lookup_error" #[mkText (← errorsOf n)]
def handler (n : String) (e : USize) : BaseIO USize := obj do call (← codecCall "lookup_error" #[mkText n]) #[← fromC e]
@[export PyCodec_StrictErrors] def codecStrict (e : USize) : BaseIO USize := handler "strict" e
@[export PyCodec_IgnoreErrors] def codecIgnore (e : USize) : BaseIO USize := handler "ignore" e
@[export PyCodec_ReplaceErrors] def codecReplace (e : USize) : BaseIO USize := handler "replace" e
@[export PyCodec_XMLCharRefReplaceErrors] def codecXml (e : USize) : BaseIO USize := handler "xmlcharrefreplace" e
@[export PyCodec_BackslashReplaceErrors] def codecBackslash (e : USize) : BaseIO USize := handler "backslashreplace" e
@[export PyCodec_NameReplaceErrors] def codecName (e : USize) : BaseIO USize := handler "namereplace" e

-- Names that begin with an underscore
underscored smallNames "_Py_IncRef _Py_DecRef _Py_NewReference _Py_NewReferenceNoTotal _PyObject_GetAttrId _PyObject_SetAttrId _PyObject_LookupAttrId _PyEval_SliceIndex _PyEval_SliceIndexNotNone _PyLong_Copy _PyLong_New _PyUnicode_ToFoldedFull _PyCodec_Lookup"

end LeanPython.VM.Capi
