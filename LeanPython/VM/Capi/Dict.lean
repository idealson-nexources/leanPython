/- `dictobject.h`. An item given to C is lent under the place of its entry in the dict. -/
import LeanPython.VM.Capi.Seq
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 toI)

def dictOf (o : USize) : M U := do
  if o == 0 then badCall
  let .dict r := (← fromC o).prim | badCall
  return r
/-- Hash of a key, kept in the block of a text. -/
def keyHash (p : USize) (v : Value) : M UInt64 := do
  match v with
  | .str _ =>
    let h ← peek (p + Off.ascii.hash)
    if h != 0 - 1 then return h.toUInt64
    let h ← hashV v
    poke (p + Off.ascii.hash) h.toUSize
    return h
  | _ => hashV v
def lookup (r : U) (k : USize) : M (Option (Nat × Value)) := do
  let v ← fromC k
  let d ← rdDict r
  match ← d.find (← keyHash k v) v eqv with
  | some i => return some (i, d.entries[i]!.v)
  | none => return none
def lendAt (o : USize) (i : Nat) (v : Value) : BaseIO USize := lend o (2 * i + 1).toUInt64 v
def found (o k : USize) : M USize := do
  match ← lookup (← dictOf o) k with
  | some (i, v) => lendAt o i v
  | none => return 0
/-- The name of a `_Py_Identifier`. -/
def idText (id : USize) : M Value := do utf8At (← peek id)

@[export PyDict_New] def dictNew : BaseIO USize := do toC (← mkDict Dict.empty)
@[export PyLean_PyDict_NewPresized] def dictPresized (_ : USize) : BaseIO USize := do toC (← mkDict Dict.empty)
@[export PyDict_GetItemWithError] def dictGetE (o k : USize) : BaseIO USize := api 0 do found o k
@[export PyLean_PyDict_GetItemWithError] def dictGetE' (o k : USize) : BaseIO USize := api 0 do found o k
@[export PyLean_PyDict_GetItem_KnownHash] def dictGetH (o k _h : USize) : BaseIO USize := api 0 do found o k
/-- Without its errors, and without touching the current exception. -/
@[inline] def quiet (act : M USize) : BaseIO USize := do
  match ← (do syncIn; act).toBaseIO with
  | .ok r => syncOut; return r
  | .error _ => syncOut; return 0
@[export PyDict_GetItem] def dictGet (o k : USize) : BaseIO USize := do
  if !(← hasFlag o fDict) then return 0
  quiet do found o k
def foundText (o : USize) (k : Value) : M USize := do
  let d ← rdDict (← dictOf o)
  match ← d.find (← hashV k) k eqv with
  | some i => lendAt o i d.entries[i]!.v
  | none => return 0
@[export PyDict_GetItemString] def dictGetS (o k : USize) : BaseIO USize := quiet do foundText o (← utf8At k)
@[export PyLean_PyDict_GetItemStringWithError] def dictGetSE (o k : USize) : BaseIO USize := api 0 do foundText o (← utf8At k)
@[export PyLean_PyDict_GetItemIdWithError] def dictGetId (o id : USize) : BaseIO USize := api 0 do foundText o (← idText id)
/-- 1 and a new reference, 0, or -1 with an exception. -/
@[export PyDict_GetItemRef] def dictGetRef (o k at_ : USize) : BaseIO USize := api (0 - 1) do
  poke at_ 0
  match ← lookup (← dictOf o) k with
  | some (_, v) => poke at_ (← toC v); return 1
  | none => return 0
/-- C code may give back its own reference to what it has just put in a dict and go on using the address, which the dict keeps alive in CPython
(the loops of NumPy's functions): so the block stays with that of the dict. Not for numbers and texts, which nobody looks at that way. -/
def keepItem (o k v : USize) : M Unit := do
  let f ← flagsOf (← tyOf v)
  if f &&& fMirror == 0 || f &&& (fInt ||| fStr ||| fBytes) != 0 || neg32 (← peek v) then return
  discard <| found o k
def dictSetC (o k v : USize) : BaseIO USize := int0 do
  if k == 0 || v == 0 then badCall
  let r ← dictOf o
  let key ← fromC k
  dictSetH r (← keyHash k key) key (← fromC v)
  keepItem o k v
@[export PyDict_SetItem] def dictSetItem (o k v : USize) : BaseIO USize := dictSetC o k v
@[export PyLean_PyDict_SetItem_KnownHash] def dictSetHashC (o k v _h : USize) : BaseIO USize := dictSetC o k v
@[export PyDict_SetItemString] def dictSetS (o k v : USize) : BaseIO USize := int0 do dictSetR (← dictOf o) (← utf8At k) (← fromC v)
@[export PyLean_PyDict_SetItemId] def dictSetId (o id v : USize) : BaseIO USize := int0 do dictSetR (← dictOf o) (← idText id) (← fromC v)
def dictDelV (o : USize) (k : Value) : M Unit := do
  if (← dictDel (← dictOf o) k).isNone then throw (← mkExc (excT "KeyError") #[k])
@[export PyDict_DelItem] def dictDelC (o k : USize) : BaseIO USize := int0 do dictDelV o (← fromC k)
@[export PyLean_PyDict_DelItem_KnownHash] def dictDelH (o k _h : USize) : BaseIO USize := int0 do dictDelV o (← fromC k)
@[export PyDict_DelItemString] def dictDelS (o k : USize) : BaseIO USize := int0 do dictDelV o (← utf8At k)
@[export PyLean_PyDict_DelItemId] def dictDelId (o id : USize) : BaseIO USize := int0 do dictDelV o (← idText id)
@[export PyLean_PyDict_DelItemIf] def dictDelIf (o k pred : USize) : BaseIO USize := int0 do
  match ← lookup (← dictOf o) k with
  | none => throw (← mkExc (excT "KeyError") #[← fromC k])
  | some (_, v) =>
    let p ← toC v
    let r ← callC pred p
    decRef p
    if (← status r) != 0 then dictDelV o (← fromC k)
@[export PyDict_SetDefault] def dictSetDefault (o k v : USize) : BaseIO USize := api 0 do
  let r ← dictOf o
  if let some (i, x) ← lookup r k then return ← lendAt o i x
  dictSetH r (← keyHash k (← fromC k)) (← fromC k) (← fromC v)
  found o k
/-- The dict itself, whatever its class redefines. -/
def dictIt (o : USize) : M Value := return .dict (← dictOf o)
@[export PyDict_Clear] def dictClear (o : USize) : BaseIO Unit := do
  if ← hasFlag o fDict then discard <| int0 do discard <| callMeth (← dictIt o) "clear" #[]
def dictNextC (o pos key val hash : USize) : BaseIO USize := do
  if !(← hasFlag o fDict) then return 0
  match ← (dictOf o).toBaseIO with
  | .error _ => return 0
  | .ok r =>
    let es := (← rdDict r).entries
    let mut i := (← peek pos).toNat
    while i < es.size do
      let e := es[i]!
      if !(e.k matches .unbound) then
        poke pos (i + 1).toUSize
        if key != 0 then poke key (← lend o (2 * i).toUInt64 e.k)
        if val != 0 then poke val (← lendAt o i e.v)
        if hash != 0 then poke hash e.h.toUSize
        return 1
      i := i + 1
    return 0
@[export PyDict_Next] def dictNext (o pos key val : USize) : BaseIO USize := dictNextC o pos key val 0
@[export PyLean_PyDict_Next] def dictNextH (o pos key val hash : USize) : BaseIO USize := dictNextC o pos key val hash
@[export PyDict_Keys] def dictKeys (o : USize) : BaseIO USize := obj do mkList (← rdDict (← dictOf o)).keys
@[export PyDict_Values] def dictValues (o : USize) : BaseIO USize := obj do mkList (← rdDict (← dictOf o)).values
@[export PyDict_Items] def dictItems (o : USize) : BaseIO USize := obj do
  mkList ((← rdDict (← dictOf o)).items.map fun (k, v) => .tuple #[k, v])
@[export PyDict_Size] def dictSizeC (o : USize) : BaseIO USize := size0 do return ((← rdDict (← dictOf o)).live : Nat)
@[export PyDict_Copy] def dictCopy (o : USize) : BaseIO USize := obj do mkDict (← rdDict (← dictOf o))
@[export PyDict_Contains] def dictHas (o k : USize) : BaseIO USize := bool0 do return (← lookup (← dictOf o) k).isSome
@[export PyLean_PyDict_Contains_KnownHash] def dictHasH (o k _h : USize) : BaseIO USize := bool0 do return (← lookup (← dictOf o) k).isSome
@[export PyDict_ContainsString] def dictHasS (o k : USize) : BaseIO USize := bool0 do return (← dictGet? (← rdDict (← dictOf o)) (← utf8At k)).isSome
@[export PyLean_PyDict_ContainsId] def dictHasId (o id : USize) : BaseIO USize := bool0 do return (← dictGet? (← rdDict (← dictOf o)) (← idText id)).isSome
/-- `how`: 0 keeps the old values, 1 replaces them, 2 raises `KeyError` for a key that both have. -/
def merge (o other : USize) (how : UInt32) : BaseIO USize := int0 do
  let r ← dictOf o
  let v ← fromC other
  if how == 1 then
    if (v.prim matches .dict _) || (← tryAttr v "keys").isSome then discard <| callMeth (.dict r) "update" #[v]
    else throw (← mkExc (excT "AttributeError") #[.str s!"'{← typeName v}' object has no attribute 'keys'"])
    return
  -- a subclass that iterates as `dict` does is read directly
  if v matches .obj .. then if let .dict d := v.prim then
    match ← lookupMro (← typeOfM v) "__iter__", ← lookupMro dictT "__iter__" with
    | some f, some g => if sameObj f g then
      for (k, x) in (← rdDict d).items do
        if (← dictGet? (← rdDict r) k).isSome then
          if how == 2 then throw (← mkExc (excT "KeyError") #[k])
        else dictSetR r k x
      return
    | _, _ => pure ()
  let ks ← match v with | .dict d => pure (← rdDict d).keys | _ => toArr (← callMeth v "keys" #[])
  for k in ks do
    if (← dictGet? (← rdDict r) k).isSome then
      if how == 2 then throw (← mkExc (excT "KeyError") #[k])
      continue
    dictSetR r k (← getitem v k)
@[export PyDict_Merge] def dictMerge (o other : USize) (over : UInt32) : BaseIO USize := merge o other (if over == 0 then 0 else 1)
@[export PyDict_Update] def dictUpdate (o other : USize) : BaseIO USize := merge o other 1
@[export PyLean_PyDict_MergeEx] def dictMergeEx (o other : USize) (over : UInt32) : BaseIO USize := merge o other over
@[export PyDict_MergeFromSeq2] def dictMergeSeq (o seq : USize) (over : UInt32) : BaseIO USize := int0 do
  let r ← dictOf o
  let mut i := 0
  for x in ← toArr (← fromC seq) do
    let p ← try toArr x catch e => if ← isExc e "TypeError" then typeError s!"cannot convert dictionary update sequence element #{i} to a sequence" else throw e
    if p.size != 2 then valueError s!"dictionary update sequence element #{i} has length {p.size}; 2 is required"
    if over != 0 || (← dictGet? (← rdDict r) p[0]!).isNone then dictSetR r p[0]! p[1]!
    i := i + 1
@[export PyLean_PyDict_Pop] def dictPopC (o k dflt : USize) : BaseIO USize := obj do
  let k ← fromC k
  callMeth (← dictIt o) "pop" (← if dflt == 0 then pure #[k] else (do return #[k, ← fromC dflt]))
@[export PyLean_PyDict_HasOnlyStringKeys] def dictOnlyStr (o : USize) : BaseIO USize := test do
  return (← rdDict (← dictOf o)).keys.all fun k => k.prim matches .str _
@[export PyLean_PyDict_SizeOf] def dictSizeOf (o : USize) : BaseIO USize := size0 do intIn (← callMeth (← dictIt o) "__sizeof__" #[])
@[export PyLean_PyDict_MaybeUntrack] def dictUntrack (_ : USize) : BaseIO Unit := pure ()
def noWatch : BaseIO USize := leaf (0 - 1) do raise "NotImplementedError" "watchers of dictionaries"
@[export PyDict_AddWatcher] def dictAddWatcher (_ : USize) : BaseIO USize := noWatch
@[export PyDict_ClearWatcher] def dictClearWatcher (_ : UInt32) : BaseIO USize := noWatch
@[export PyDict_Watch] def dictWatch (_ : UInt32) (_ : USize) : BaseIO USize := noWatch
@[export PyDict_Unwatch] def dictUnwatch (_ : UInt32) (_ : USize) : BaseIO USize := noWatch

-- Names that begin with an underscore
underscored dictNames "_PyDict_NewPresized _PyDict_GetItemWithError _PyDict_GetItem_KnownHash _PyDict_GetItemStringWithError _PyDict_GetItemIdWithError _PyDict_SetItem_KnownHash _PyDict_SetItemId _PyDict_DelItem_KnownHash _PyDict_DelItemId _PyDict_DelItemIf _PyDict_Next _PyDict_Contains_KnownHash _PyDict_ContainsId _PyDict_MergeEx _PyDict_Pop _PyDict_HasOnlyStringKeys _PyDict_SizeOf _PyDict_MaybeUntrack"

end LeanPython.VM.Capi
