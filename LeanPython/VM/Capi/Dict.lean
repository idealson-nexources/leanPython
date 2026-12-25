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
  match ← Dict.findIn r (← keyHash k v) v eqv with
  | some i => return some (i, (← rdDict r).entries[i]!.v)
  | none => return none
def lendAt (o : USize) (i : Nat) (v : Value) : BaseIO USize := lend o (2 * i + 1).toUInt64 v
/-- What the dict has under a key whose hash is known: a `__hash__` of Python runs once a call. -/
def foundBy (o : USize) (h : UInt64) (k : Value) : M USize := do
  let r ← dictOf o
  match ← Dict.findIn r h k eqv with
  | some i => lendAt o i (← rdDict r).entries[i]!.v
  | none => return 0

/- Tables of C code, as that of the adapters of psycopg2 by type and protocol, are asked for the same keys again and again, and seldom change. An answer
holds while the dict has the same `ma_version_tag`, which no other dict ever had, and no class has ended. Only keys that Python code cannot compare are kept (`plainKey`):
classes, ints of one digit, tuples of at most three of them; and only answers that last as long as the dict has them: objects of C, whose block the value in
the dict owns, types that stay, and that there is none. -/
/-- One table: what it holds for the dict #1 and the key #2, or 1; `set` puts #5 there. An int is told by its digit and sign, a class by its address. -/
@[extern c inline "({ extern char PyLong_Type[], PyType_Type[], PyTuple_Type[]; extern size_t PyLean_types_gone; static struct { size_t d_, tag_, k_[4], r_; } tab_[1024]; \
  size_t* o_ = (size_t*)#1; size_t* q_ = (size_t*)#2; size_t r_ = #5; uint8_t set_ = #4; size_t k_[4] = {0, 0, 0, 0}, n_ = 1, out_ = 1; size_t** its_ = &q_; int ok_ = 1; \
  if (q_[1] == (size_t)PyTuple_Type) { n_ = q_[2]; its_ = (size_t**)(q_ + 3); ok_ = n_ >= 1 && n_ <= 3; k_[3] = n_; } \
  for (size_t i_ = 0; ok_ && i_ < n_; i_++) { size_t* x_ = its_[i_]; if (!x_) ok_ = 0; else if (x_[1] == (size_t)PyType_Type) k_[i_] = (size_t)x_; \
    else if (x_[1] == (size_t)PyLong_Type && x_[2] < 16) k_[i_] = (size_t)((uint32_t*)x_)[6] << 32 | (x_[2] & 3) << 1 | 1; else ok_ = 0; } \
  if (ok_) { k_[3] |= PyLean_types_gone << 8; size_t tag_ = o_[#3 / 8], h_ = tag_ ^ k_[0] * 31 ^ k_[1] * 1009 ^ k_[2] * 65537 ^ k_[3]; h_ = (h_ * 0x9E3779B97F4A7C15ULL) >> 54; \
    if (set_) { tab_[h_].d_ = (size_t)o_; tab_[h_].tag_ = tag_; __builtin_memcpy(tab_[h_].k_, k_, sizeof k_); tab_[h_].r_ = r_; } \
    else if (tab_[h_].d_ == (size_t)o_ && tab_[h_].tag_ == tag_ && tag_ && !__builtin_memcmp(tab_[h_].k_, k_, sizeof k_)) out_ = tab_[h_].r_; } \
  out_; })"]
private opaque memoPrim (o k tag : USize) (set : UInt8) (r : USize) : BaseIO USize
@[noinline] private def memo (o k : USize) (set : UInt8) (r : USize) : BaseIO USize := memoPrim o k Off.dict.ma_version_tag set r
/-- What the dict is known to have under a key, 0 for nothing, `noWay` if it has to be asked. -/
@[inline] def known (o k : USize) : BaseIO USize := do
  if o == 0 || k == 0 then return noWay
  if (← flagsOf (← tyOf o)) &&& (fDict ||| fMirror) != fDict ||| fMirror then return noWay
  memo o k 0 0
/-- Is it a key whose comparison with others runs no code? -/
def plainKey : Value → Bool
  | .tuple a => a.all one
  | v => one v
where
  one : Value → Bool
  | .cls _ | .int _ => true
  | _ => false
/-- Does the block stay as long as the value is in the dict? -/
def lasts (q : USize) : BaseIO Bool := do
  let fl ← flagsOf (← tyOf q)
  if fl &&& fType != 0 then return (← flagsOf q) &&& fHeap == 0 || neg32 (← peek q)
  return fl &&& fMirror == 0
def found (o k : USize) : M USize := do
  let v ← fromC k
  let h ← keyHash k v
  if !plainKey v then return ← foundBy o h v
  -- a table that Lean has changed gets its new number when C goes on
  let tag ← peek (o + Off.dict.ma_version_tag)
  let d ← rdDict (← dictOf o)
  -- a key of the dict with the same hash that code of Python compares may give another answer each time
  let at_ ← match ← (d.find h v fun a b => if plainKey a && plainKey b then eqv a b else throw .unbound).toBaseIO with
    | .ok r => pure r
    | .error _ => return ← foundBy o h v
  match at_ with
  | some i =>
    let q ← lendAt o i d.entries[i]!.v
    if ← lasts q then if (← peek (o + Off.dict.ma_version_tag)) == tag then discard <| memo o k 1 q
    return q
  | none =>
    if (← flagsOf (← tyOf o)) &&& fMirror != 0 then discard <| memo o k 1 0
    return 0
/-- Did the dict lend anything? -/
def lends (o : USize) : BaseIO Bool := do
  if !(← keeps o) then return false
  let x ← peek (extraAt o)
  if x == 0 then return false
  return !(← ((← getU x).ref Extra).get).lent.isEmpty
/-- Release what was lent under `tag` if that is no longer in the dict. `moved`: the entries may have changed places since;
`late`: the release waits, see `lateRefs`. -/
def settleTag (o : USize) (d : Dict) (tag : UInt64) (moved := false) (late := false) : BaseIO Unit := do
  -- others are hashes of names
  if tag > 0xFFFFFFFFFF then return
  let e ← extraOf o
  let some q := (← e.get).lent[tag]? | return
  let now := match d.entries[(tag / 2).toNat]? with
    | some x => if tag &&& 1 == 1 then x.v else x.k
    | none => .unbound
  let w ← peek (wordAt q)
  let mirror := (← flagsOf (← tyOf q)) &&& fMirror != 0
  let is (now : Value) : BaseIO Bool := do
    if !mirror then (· == q) <$> nativeOf now
    else if w == 0 then pure !(now matches .unbound) else pure (sameObj (← getV w) now)
  let mut kept ← is now
  if !kept && moved && !(now matches .unbound && (tag / 2).toNat < d.entries.size) then
    kept ← d.entries.anyM fun x => is (if tag &&& 1 == 1 then x.v else x.k)
  if !kept then
    e.modify fun e => { e with lent := e.lent.erase tag }
    if late then lateRefs.modify (·.push q) else decRef q
def settleAt (o : USize) (r : U) (i : Nat) : BaseIO Unit := do
  let d ← rdDict r
  settleTag o d (2 * i).toUInt64
  settleTag o d (2 * i + 1).toUInt64
/-- Release all that the dict lent and does not have any more. -/
def settle (o : USize) (r : U) (late := false) : BaseIO Unit := do
  let d ← rdDict r
  for t in (← (← extraOf o).get).lent.toArray.map (·.1) do settleTag o d t (moved := true) late
/-- Dicts that lent much, which wait for the next collection. -/
initialize owing : Cell (Std.HashSet USize) ← mkCell {}
initialize settleHook.set fun o r => do
  if (← hasFlag o fDict) && (← lends o) then
    if (← (← extraOf o).get).lent.size ≤ 32 then settle o r (late := true)
    else owing.modify (·.insert o)
/-- Store a value, unless the key is there and may keep the one that it has (`replace`): where it stands. The key is compared once, as in CPython. -/
def putAt (r : U) (h : UInt64) (k v : Value) (replace := true) : M Nat := do
  match ← Dict.findIn r h k eqv with
  | some i =>
    if replace then modDict r (·.setAt i v)
    return i
  | none =>
    modDict r (·.push h k v)
    return (← rdDict r).entries.size - 1
def dictPut (o : USize) (r : U) (h : UInt64) (k v : Value) : M Nat := do
  let i ← putAt r h k v
  if ← lends o then settleAt o r i
  return i
/-- Take an entry out of the dict. -/
def dropAt (o : USize) (r : U) (i : Nat) : M Unit := do
  modDict r (·.eraseAt i)
  if ← lends o then settleAt o r i

/-- The name of a `_Py_Identifier`. -/
def idText (id : USize) : M Value := do utf8At (← peek id)

@[export PyDict_New] def dictNew : BaseIO USize := do toC (← mkDict Dict.empty)
@[export PyLean_PyDict_NewPresized] def dictPresized (_ : USize) : BaseIO USize := do toC (← mkDict Dict.empty)
@[export PyDict_GetItemWithError] def dictGetE (o k : USize) : BaseIO USize := do
  let q ← known o k
  if q != noWay then return q
  api 0 do found o k
@[export PyLean_PyDict_GetItemWithError] def dictGetE' (o k : USize) : BaseIO USize := dictGetE o k
@[export PyLean_PyDict_GetItem_KnownHash] def dictGetH (o k _h : USize) : BaseIO USize := api 0 do found o k
/-- Without its errors, and without touching the current exception. -/
@[inline] def quiet (act : M USize) : BaseIO USize := do
  match ← (do syncIn; act).toBaseIO with
  | .ok r => syncOut; return r
  | .error _ => syncOut; return 0
@[export PyDict_GetItem] def dictGet (o k : USize) : BaseIO USize := do
  if !(← hasFlag o fDict) then return 0
  let q ← known o k
  if q != noWay then return q
  quiet do found o k
def foundText (o : USize) (k : Value) : M USize := do
  foundBy o (← hashV k) k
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
def keepItem (o : USize) (i : Nat) (v : USize) (x : Value) : M Unit := do
  let f ← flagsOf (← tyOf v)
  if f &&& fMirror == 0 || f &&& (fInt ||| fStr ||| fBytes) != 0 || neg32 (← peek v) then return
  discard <| lendAt o i x
def dictSetC (o k v : USize) : BaseIO USize := int0 do
  if k == 0 || v == 0 then badCall
  let r ← dictOf o
  let key ← fromC k
  let h ← keyHash k key
  let x ← fromC v
  keepItem o (← dictPut o r h key x) v x
@[export PyDict_SetItem] def dictSetItem (o k v : USize) : BaseIO USize := dictSetC o k v
/-- The reference that a dict of CPython takes: ours has the value and not the block, which has one until the call of C code returns. orjson takes back its
own by itself, in the count, without looking if it was the last one. -/
private def oneMore (p : USize) : BaseIO Unit := do
  if (← peek p) == 1 then
    incRef p
    poolAdd p
@[export PyLean_PyDict_SetItem_KnownHash] def dictSetHashC (o k v _h : USize) : BaseIO USize := do
  let r ← dictSetC o k v
  if r == 0 then
    oneMore k
    oneMore v
  return r
private def putText (o : USize) (k v : Value) : M Unit := do discard <| dictPut o (← dictOf o) (← hashV k) k v
@[export PyDict_SetItemString] def dictSetS (o k v : USize) : BaseIO USize := int0 do putText o (← utf8At k) (← fromC v)
@[export PyLean_PyDict_SetItemId] def dictSetId (o id v : USize) : BaseIO USize := int0 do putText o (← idText id) (← fromC v)
def dictDelV (o : USize) (k : Value) : M Unit := do
  let r ← dictOf o
  let some i ← Dict.findIn r (← hashV k) k eqv | throw (← mkExc (excT "KeyError") #[k])
  dropAt o r i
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
  let key ← fromC k
  let h ← keyHash k key
  let v ← fromC v
  let i ← putAt r h key v (replace := false)
  lendAt o i (← rdDict r).entries[i]!.v
/-- The dict itself, whatever its class redefines. -/
def dictIt (o : USize) : M Value := return .dict (← dictOf o)
@[export PyDict_Clear] def dictClear (o : USize) : BaseIO Unit := do
  if ← hasFlag o fDict then discard <| int0 do
    discard <| callMeth (← dictIt o) "clear" #[]
    if ← lends o then settle o (← dictOf o)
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
@[export PyDict_Copy] def dictCopyC (o : USize) : BaseIO USize := obj do
  discard <| dictOf o
  dictCopy (← fromC o)
@[export PyDict_Contains] def dictHas (o k : USize) : BaseIO USize := bool0 do return (← lookup (← dictOf o) k).isSome
@[export PyLean_PyDict_Contains_KnownHash] def dictHasH (o k _h : USize) : BaseIO USize := bool0 do return (← lookup (← dictOf o) k).isSome
@[export PyDict_ContainsString] def dictHasS (o k : USize) : BaseIO USize := bool0 do return (← dictGetR (← dictOf o) (← utf8At k)).isSome
@[export PyLean_PyDict_ContainsId] def dictHasId (o id : USize) : BaseIO USize := bool0 do return (← dictGetR (← dictOf o) (← idText id)).isSome
/-- `how`: 0 keeps the old values, 1 replaces them, 2 raises `KeyError` for a key that both have. -/
def merge (o other : USize) (how : UInt32) : BaseIO USize := int0 do
  let r ← dictOf o
  let v ← fromC other
  if how == 1 then
    if ← (if v.prim matches .dict _ then pure true else return (← tryAttr v "keys").isSome) then discard <| callMeth (.dict r) "update" #[v]
    else throw (← mkExc (excT "AttributeError") #[.str s!"'{← typeName v}' object has no attribute 'keys'"])
    return
  -- a subclass that iterates as `dict` does is read directly
  if v matches .obj .. then if let .dict d := v.prim then
    match ← lookupMro (← typeOfM v) "__iter__", ← lookupMro dictT "__iter__" with
    | some f, some g => if sameObj f g then
      for (k, x) in (← rdDict d).items do
        if (← dictGetR r k).isSome then
          if how == 2 then throw (← mkExc (excT "KeyError") #[k])
        else dictSetR r k x
      return
    | _, _ => pure ()
  let ks ← match v with | .dict d => pure (← rdDict d).keys | _ => toArr (← callMeth v "keys" #[])
  for k in ks do
    if (← dictGetR r k).isSome then
      if how == 2 then throw (← mkExc (excT "KeyError") #[k])
      continue
    dictSetR r k (← getitem v k)
@[export PyDict_Merge] def dictMerge (o other : USize) (over : UInt32) : BaseIO USize := merge o other (if over == 0 then 0 else 1)
@[export PyDict_Update] def dictUpdate (o other : USize) : BaseIO USize := merge o other 1
@[export PyLean_PyDict_MergeEx] def dictMergeEx (o other : USize) (over : UInt32) : BaseIO USize := merge o other over
@[export PyDict_MergeFromSeq2] def dictMergeSeq (o seq : USize) (over : UInt32) : BaseIO USize := int0 do
  let r ← dictOf o
  let mut i := 0
  let it ← getIter (← fromC seq)
  repeat
    let some x ← next? it | break
    let p ← try toArr x catch e => if ← isExc e "TypeError" then typeError s!"cannot convert dictionary update sequence element #{i} to a sequence" else throw e
    if p.size != 2 then valueError s!"dictionary update sequence element #{i} has length {p.size}; 2 is required"
    discard <| putAt r (← hashV p[0]!) p[0]! p[1]! (replace := over != 0)
    i := i + 1
@[export PyLean_PyDict_Pop] def dictPopC (o k dflt : USize) : BaseIO USize := obj do
  let r ← dictOf o
  let k ← fromC k
  let missing : M Value := if dflt != 0 then fromC dflt else do throw (← mkExc (excT "KeyError") #[k])
  if (← rdDict r).live == 0 then return ← missing
  let some i ← Dict.findIn r (← hashV k) k eqv | missing
  let v := (← rdDict r).entries[i]!.v
  dropAt o r i
  return v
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
