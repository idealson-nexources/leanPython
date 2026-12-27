/- Exported functions about types, descriptors, functions of C and calls (`object.h`, `descrobject.h`, `methodobject.h`, `abstract.h`). -/
import LeanPython.VM.Capi.Type
import LeanPython.VM.Capi.Mem
import LeanPython.VM.Lib.Generic
import LeanPython.VM.Bytecode.Spec
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 sym? usz toI int32)
open Off

/-- The class of a `PyTypeObject*`, which is made ready first if it is not. -/
def clsC (t : USize) : M Value := do
  if !(← tyHas t fReady) then ready t
  clsOf t

-- ============================================================
-- Types
-- ============================================================

@[export PyType_Ready] def typeReady (t : USize) : BaseIO USize := int0 (ready t)

@[export PyType_IsSubtype] def typeIsSubtype (a b : USize) : BaseIO USize := do
  match ← (isSub a b).toBaseIO with
  | .ok r => return ofBool r
  | .error _ => return 0
@[export PyType_GetFlags] def typeGetFlags (t : USize) : BaseIO USize := return (← flagsOf t) &&& 0xFFFFFFFF
/-- The slots of the type of a class follow it, and may have been changed through `tp_dict`. -/
@[export PyType_Modified] def typeModified (t : USize) : BaseIO Unit := do
  clsGrew
  let act : M Unit := do
    if !(← tyHas t fReady) then return
    let .cls r ← clsOf t | return
    let d ← rdDict (← rdCls r).ns
    -- those that the class was made with are what an access does without them
    let new (n : String) : Bool := match d.getStr? n with | none | some (.bi ..) => false | _ => true
    modCls r fun cd => { cd with
      ownEq := cd.ownEq || new "__eq__"
      hasGetattribute := cd.hasGetattribute || new "__getattribute__", hasGetattr := cd.hasGetattr || (d.getStr? "__getattr__").isSome, hasSetattr := cd.hasSetattr || new "__setattr__" || new "__delattr__" }
    if isCls (.cls r) listT then listOpen.set true
  discard <| act.toBaseIO
  if let some f ← classTouched.get then if let .ok (.cls r) ← (clsOf t).toBaseIO then f r
@[export PyType_ClearCache] def typeClearCache (_ : USize) : BaseIO USize := return 0

/-- `_PyObject_GC_New`-like allocation of an instance of `t` with `n` items. -/
@[export PyType_GenericAlloc] def genericAlloc (t n : USize) : BaseIO USize := do
  let fl ← flagsOf t
  let item ← peek (t + ty.tp_itemsize)
  -- one more than the size, for the sentinel
  let size := ((← peek (t + ty.tp_basicsize)) + (if item == 0 then 0 else (n + 1) * item) + 7) &&& (0 - 8)
  let p ← if fl &&& fGc != 0 then zeroGcAlloc size else zeroAlloc size
  if p == 0 then return ← noMemory
  poke p 1
  poke (p + 8) t
  if fl &&& fHeap != 0 then incRef t
  if item != 0 then poke (p + var.ob_size) n
  if fl &&& fGc != 0 then gcTrack p
  return p
@[export PyType_GenericNew] def genericNew (t _ _ : USize) : BaseIO USize := do callRaw (← peek (t + ty.tp_alloc)) t 0

@[export PyType_GetName] def typeGetName (t : USize) : BaseIO USize := obj do getattr (← clsC t) "__name__"
@[export PyType_GetQualName] def typeGetQualName (t : USize) : BaseIO USize := obj do getattr (← clsC t) "__qualname__"
@[export PyType_GetDict] def typeGetDict (t : USize) : BaseIO USize := do
  let d ← peek (t + ty.tp_dict)
  if d != 0 then incRef d
  return d
@[export PyType_GetSlot] def typeGetSlot (t n : USize) : BaseIO USize := leaf 0 do
  let n := (int32 (toI n))
  if n ≤ 0 || n > slotIds.size then badCall
  let (_, o, g) := slotIds[n.toNat - 1]!
  slotGet t g o
@[export PyType_GetModule] def typeGetModule (t : USize) : BaseIO USize := leaf 0 do
  if !(← tyHas t fHeap) then typeError s!"PyType_GetModule: Type '{← tyName t}' is not a heap type"
  let m ← peek (t + ht.ht_module)
  if m == 0 then typeError s!"PyType_GetModule: Type '{← tyName t}' has no associated module"
  return m
@[export PyType_GetModuleState] def typeGetModuleState (t : USize) : BaseIO USize := do
  let m ← typeGetModule t
  if m == 0 then return 0
  callRaw (← symAddr "PyModule_GetState") m
@[export PyType_GetModuleByDef] def typeGetModuleByDef (t d : USize) : BaseIO USize := leaf 0 do
  let mro ← peek (t + ty.tp_mro)
  let getDef ← symAddr "PyModule_GetDef"
  for i in [0:(← peek (mro + var.ob_size)).toNat] do
    let s ← peek (mro + tuple.ob_item + i.toUSize * 8)
    if ← tyHas s fHeap then
      let m ← peek (s + ht.ht_module)
      if m != 0 then if (← callRaw getDef m) == d then return m
  typeError s!"PyType_GetModuleByDef: No superclass of '{← tyName t}' has the given module"
/-- To `ALIGNOF_MAX_ALIGN_T`, 16 on Linux and 8 on macOS. -/
def alignUp (n : USize) : USize := if Ffi.isMac then (n + 7) &&& (0 - 8) else (n + 15) &&& (0 - 16)
@[export PyObject_GetTypeData] def getTypeData (p c : USize) : BaseIO USize := do
  return p + alignUp (← peek ((← peek (c + ty.tp_base)) + ty.tp_basicsize))
@[export PyType_GetTypeDataSize] def getTypeDataSize (c : USize) : BaseIO USize := do
  let a ← peek (c + ty.tp_basicsize)
  let b := alignUp (← peek ((← peek (c + ty.tp_base)) + ty.tp_basicsize))
  return if a < b then 0 else a - b
@[export PyObject_GetItemData] def getItemData (p : USize) : BaseIO USize := leaf 0 do
  let t ← tyOf p
  if !(← tyHas t fItemsEnd) then typeError s!"type '{← tyName t}' does not have Py_TPFLAGS_ITEMS_AT_END"
  return p + (← peek (t + ty.tp_basicsize))

/-- The most derived of the metaclass `m` and those of the bases. -/
def winner (m : Value) (bases : Array Value) : M Value := do
  let mut m := m
  for b in bases do
    let mb ← typeOfM b
    if ← isSubclassRaw m mb then continue
    if ← isSubclassRaw mb m then m := mb
    else typeError "metaclass conflict: the metaclass of a derived class must be a (non-strict) subclass of the metaclasses of all its bases"
  return m
@[export PyLean_PyType_CalculateMetaclass] def calcMeta (m bases : USize) : BaseIO USize := api 0 do
  let .tuple bs := (← fromC bases).prim | badCall
  typeC (← winner (← clsC m) bs)

/-- The end of a type of `fromSpec` that could not be made ready, with all that it holds: nobody has seen it. -/
def dropType (t : USize) : BaseIO Unit := do
  typeGone
  readied.modify (·.filter (·.1 != t))
  let mut out := #[← tyOf t]
  for o in [ty.tp_dict, ty.tp_mro, ty.tp_bases, ty.tp_base, ht.ht_name, ht.ht_qualname, ht.ht_module] do
    let q ← peek (t + o)
    poke (t + o) 0
    if q != 0 then
      out := out.push q
      -- it is in its own `mro`, which ends after its block
      if o == ty.tp_mro then for i in [0:(← peek (q + var.ob_size)).toNat] do
        let at_ := q + Off.tuple.ob_item + 8 * i.toUSize
        if (← peek at_) == t then poke at_ 0
  cfree (← peek (t + ty.tp_doc))
  cfree (← peek (t + ty.tp_name))
  let w ← peek (t + ty.tp_cache)
  if w != 0 then if let .cls r ← getV w then
    if (← mirrorGet r.raw) == t then discard <| table 0 2 r.raw 0
    for (_, v) in (← rdDict (← rdCls r).ns).items do if let .bi _ _ u := v then wrapped.modify (·.erase u.addr)
    modCls r ({ · with mro := #[], bases := #[] })
  blockFree t
  if w != 0 then dropWord w
  for q in out do decRef q

/-- `_PyType_FromMetaclass_impl` -/
partial def fromSpec (mc module spec basesIn : USize) (allowNew : Bool) : M USize := do
  let nameP ← peek spec
  let name ← cstr nameP
  let basic := int32 (← peek32 (spec + 8)).toNat
  let item := (← peek32 (spec + 12)).toUSize
  let flags := (← peek32 (spec + 16)).toUSize
  let slotsP ← peek (spec + 24)
  let mut slots : Array (Nat × USize) := #[]
  let mut q := slotsP
  while (← peek32 q) != 0 do
    slots := slots.push ((← peek32 q).toNat, ← peek (q + 8))
    q := q + 16
  let idOf (n : String) : Nat := ((slotIds.findIdx? (·.1 == n)).map (· + 1)).getD 0
  let (iBase, iBases, iDoc, iMembers) := (idOf "tp_base", idOf "tp_bases", idOf "tp_doc", idOf "tp_members")
  let mut members := #[]
  let mut seen := false
  let mut dictOff : USize := 0
  let mut weakOff : USize := 0
  let mut vecOff : USize := 0
  let mut docP : USize := 0
  for (id, f) in slots do
    if id ≥ slotIds.size + 1 then raise "RuntimeError" "invalid slot offset"
    if id == iMembers then
      if seen then systemError "Multiple Py_tp_members slots are not supported."
      seen := true
      members ← entries f 40
      for d in members do
        let n ← cstr (← peek d)
        let o ← peek (d + 16)
        if (← peek32 (d + 24)) &&& 8 != 0 then
          if basic > 0 then systemError "With Py_RELATIVE_OFFSET, basicsize must be negative."
          if toI o < 0 || toI o ≥ -basic then systemError "Member offset out of range (0..-basicsize)"
        if ["__weaklistoffset__", "__dictoffset__", "__vectorcalloffset__"].contains n then
          if (← peek32 (d + 8)).toNat != 19 || (← peek32 (d + 24)) &&& 1 == 0 then systemError s!"type {name} has a wrong {n}"  -- read anyway: `d` is a whole definition
          if n == "__weaklistoffset__" then weakOff := o
          else if n == "__dictoffset__" then dictOff := o
          else vecOff := o
    else if id == iDoc then
      if docP != 0 then systemError "Multiple Py_tp_doc slots are not supported."
      docP := f
  if flags &&& fGc != 0 then if !slots.any (·.1 == idOf "tp_traverse") then
    systemError s!"type {name} has the Py_TPFLAGS_HAVE_GC flag but has no traverse function"
  -- the bases
  let bases ← if basesIn != 0 then match ← fromC basesIn with
      | .tuple a => pure a
      | v => pure #[v]
    else match slots.find? (·.1 == iBases), slots.find? (·.1 == iBase) with
      | some (_, p), _ => match ← fromC p with
        | .tuple a => pure a
        | _ => systemError "Py_tp_bases is not a tuple"
      | _, some (_, p) => pure #[← clsC p]
      | _, _ => pure #[objectT]
  if flags &&& fImmutable != 0 then
    for b in bases do
      let p ← typeC b
      if p != 0 then if !(← tyHas p fImmutable) then
        issue "DeprecationWarning" s!"Creating immutable type {name} from mutable base {← tyName p} is deprecated, and slated to be disallowed in Python 3.14." 0
  -- the metaclass: the most derived one
  let mut m ← winner (← if mc == 0 then pure typeT else clsC mc) bases
  let mt ← typeC m
  if !(← isSubclassRaw m typeT) then typeError s!"Metaclass '{← reprV m}' is not a subclass of 'type'."
  let new ← peek (mt + ty.tp_new)
  if new != 0 && new != (← peek ((← typeC typeT) + ty.tp_new)) then  -- read anyway: the type of types
    if allowNew then issue "DeprecationWarning" s!"Type {name} uses PyType_Spec with a metaclass that has custom tp_new. This is deprecated and will no longer be allowed in Python 3.14."
    else typeError "Metaclasses with custom tp_new are not supported."
  -- the base that gives the layout
  let mut b : USize := 0
  let mut win : USize := 0
  for x in bases do
    let .cls _ := x | typeError "bases must be types"
    let p ← typeC x
    if !(← tyHas p fBase) then typeError s!"type '{← tyName p}' is not an acceptable base type"
    let s ← solid p
    if win == 0 then win := s; b := p
    else if ← isSub win s then pure ()
    else if ← isSub s win then win := s; b := p
    else typeError "multiple bases have instance lay-out conflict"
  let bBasic ← peek (b + ty.tp_basicsize)
  let mut size := usz basic
  let mut dataOff := size
  if basic == 0 then size := bBasic
  else if basic < 0 then
    dataOff := alignUp bBasic
    size := dataOff + alignUp (usz (-basic))
    if (← peek (b + ty.tp_itemsize)) != 0 && ((← flagsOf b) ||| flags) &&& fItemsEnd == 0 then
      systemError "Cannot extend variable-size class without Py_TPFLAGS_ITEMS_AT_END."
  -- the type, with its members behind it
  let mtSize := max htSize (← peek (mt + ty.tp_basicsize))
  let t ← blockAlloc (mtSize + members.usize * 40 + 40)
  if t == 0 then outOfMemory
  poke t 1
  poke (t + 8) mt
  incRef mt
  poke (t + var.ob_size) members.usize
  poke (t + ty.tp_flags) (flags ||| fHeap)
  if module != 0 then incRef module; poke (t + ht.ht_module) module
  slotRoom t true
  incRef b
  poke (t + ty.tp_base) b
  poke (t + ty.tp_bases) (← toC (.tuple bases))
  if docP != 0 then poke (t + ty.tp_doc) (← cdup (← cstr docP))
  let short := ((name.splitOn ".").getLast?).getD name
  poke (t + ht.ht_name) (← toC (mkText short))
  poke (t + ht.ht_qualname) (← toC (mkText short))
  let tn ← cdup name
  poke (t + ty.tp_name) tn
  poke (t + ht.ht_qualname + 24) tn
  poke (t + ty.tp_basicsize) size
  poke (t + ty.tp_itemsize) item
  for (id, f) in slots do
    if [iBase, iBases, iDoc].contains id then continue
    if id == iMembers then
      let at_ := t + mtSize
      memcpy at_ f (members.usize * 40)
      for i in [0:members.size] do
        let d := at_ + i.toUSize * 40
        let fl ← peek32 (d + 24)
        if fl &&& 8 != 0 then
          poke32 (d + 24) (fl &&& ~~~8)
          poke (d + 16) ((← peek (d + 16)) + dataOff)
      poke (t + ty.tp_members) at_
    else
      let (_, o, g) := slotIds[id - 1]!
      poke (← slotAt t g o) f
  if (← peek (t + ty.tp_dealloc)) == 0 then poke (t + ty.tp_dealloc) (← symAddr "PyLean_subtype_dealloc")
  poke (t + ty.tp_vectorcall_offset) vecOff
  poke (t + ty.tp_weaklistoffset) weakOff
  poke (t + ty.tp_dictoffset) dictOff
  try
    ready t
    let after ← peek (t + ty.tp_basicsize)
    for (n, o) in [("vectorcall offset", vecOff), ("dictionary offset", dictOff), ("weaklist offset", weakOff)] do
      if toI o > 0 && o + 8 > after then typeError s!"{n} {o} is out of bounds for type '{name}' (tp_basicsize = {after})"
    let .cls r ← clsOf t | badCall
    let ns := (← rdCls r).ns
    if docP != 0 then modDict ns (·.setStr "__doc__" (mkText (docBody name (← cstr docP))))
    if weakOff != 0 then modDict ns (·.eraseStr "__weaklistoffset__")
    if dictOff != 0 then modDict ns (·.eraseStr "__dictoffset__")
    if ((← rdDict ns).getStr? "__module__").isNone then
      if name.contains '.' then modDict ns (·.setStr "__module__" (mkText (".".intercalate (name.splitOn ".").dropLast)))
      else issue "DeprecationWarning" s!"builtin type {name} has no __module__ attribute"
  catch e =>
    -- one that Python code has seen stays
    if (← mroOf m).isNone then dropType t
    throw e
  return t
where
  /-- The `mro` that a metaclass has in Python. -/
  mroOf (m : Value) : M (Option Value) := do
    if isCls m typeT then return none
    match ← lookupMro m "mro" with
    | some (.bi ..) => return none
    | f => return f
  solid (t : USize) : M USize := do
    let b ← peek (t + ty.tp_base)
    let s ← if b == 0 then typeC objectT else solid b
    let same (o : USize) : BaseIO Bool := return (← peek (t + o)) == (← peek (s + o))
    return if (← same ty.tp_basicsize) && (← same ty.tp_itemsize) then s else t  -- read anyway: whole types

@[export PyType_FromMetaclass] def typeFromMetaclass (mc module spec bases : USize) : BaseIO USize := api 0 (fromSpec mc module spec bases false)
@[export PyType_FromModuleAndSpec] def typeFromModuleAndSpec (module spec bases : USize) : BaseIO USize := api 0 (fromSpec 0 module spec bases true)
@[export PyType_FromSpecWithBases] def typeFromSpecWithBases (spec bases : USize) : BaseIO USize := api 0 (fromSpec 0 0 spec bases true)
@[export PyType_FromSpec] def typeFromSpec (spec : USize) : BaseIO USize := api 0 (fromSpec 0 0 spec 0 true)

/-- `_PyType_Lookup`: borrowed, without an exception. -/
@[export PyLean_PyType_Lookup] def typeLookup (t name : USize) : BaseIO USize := do
  let act : M USize := do
    let c ← clsC t
    let some n := ((← fromC name).prim).text? | return 0
    match ← lookupMro c n with
    | some v => do
      -- the block of a type has no place for it, that of its dictionary has
      let d ← peek (t + ty.tp_dict)
      lend (if d == 0 then t else d) (hash n) v
    | none => return 0
  match ← act.toBaseIO with
  | .ok p => return p
  | .error _ => return 0
@[export PyLean_PyType_Name] def typeNameC (t : USize) : BaseIO USize := do
  let p ← peek (t + ty.tp_name)
  let s ← cstr p
  match s.splitOn "." with
  | [_] => return p
  | l => return p + (s.utf8ByteSize - (l.getLast?.getD "").utf8ByteSize).toUSize

/-- `object_new`, called by C code for the types derived from it. -/
@[export PyLean_object_new] def objectNew (t args kw : USize) : BaseIO USize := do
  if !(← isNative t) then return ← obj do
    let kwargs ← if kw == 0 then pure #[] else do
      let .dict r := (← fromC kw).prim | badCall
      (← rdDict r).items.mapM fun (k, v) => return (← argName k, v)
    let .tuple a ← (if args == 0 then pure (Value.tuple #[]) else return (← fromC args).prim : M Value) | badCall
    callKw (← getattr objectT "__new__") (#[← fromC t] ++ a) kwargs
  let quick ← do
    if (← flagsOf t) &&& 0x100000 != 0 || kw != 0 then pure false
    else if args == 0 then pure true else pure ((← peek (args + Off.var.ob_size)) == 0)
  if quick then return ← callRaw (← peek (t + ty.tp_alloc)) t 0
  let r ← api 0 do
    let me ← symAddr "PyLean_object_new"
    let size (p o : USize) : BaseIO USize := if p == 0 then pure 0 else peek (p + o)
    let extra := (← size args Off.var.ob_size) != 0 || (← size kw Off.dict.ma_used) != 0  -- read anyway: `size` looks
    if extra then
      if (← peek (t + ty.tp_new)) != me then typeError "object.__new__() takes exactly one argument (the type to instantiate)"
      if (← peek (t + ty.tp_init)) == (← peek ((← typeC objectT) + ty.tp_init)) then typeError s!"{← tyName t}() takes no arguments"
    if (← flagsOf t) &&& 0x100000 != 0 then
      -- it raises, with the names of the methods
      discard <| call (← getattr objectT "__new__") #[← fromC t]
      typeError s!"Can't instantiate abstract class {← tyName t}"
    return 1
  if r == 0 then return 0
  callRaw (← peek (t + ty.tp_alloc)) t 0

/-- What an instance has in the slots that the class of `t` adds, those that C code can write: `clear_slots`, or `traverse_slots` if `visit` is a function. -/
def eachSlot (t p visit arg : USize) : BaseIO USize := do
  let mut d := t + (← peek ((← tyOf t) + ty.tp_basicsize))
  for _ in [0:(← peek (t + var.ob_size)).toNat] do
    if (← peek32 (d + 8)) == 16 && (← peek32 (d + 24)) &&& 1 == 0 then  -- read anyway: `d` is a whole definition
      let q := p + (← peek (d + 16))
      let x ← peek q
      if x != 0 then
        if visit != 0 then
          let r ← callRaw visit x arg
          if int32 (toI r) != 0 then return r
        else
          poke q 0
          decRef x
    d := d + 40
  return 0
/-- The same for `b` and its bases as long as they are written in Python, whose instances are no blocks but this one: its metaclass is a type of C. -/
def slotsAbove (b p visit arg : USize) : BaseIO USize := do
  let mut b := b
  while (← if b == 0 then pure false else tyHas b fMirror) do
    let r ← eachSlot b p visit arg
    if int32 (toI r) != 0 then return r
    b ← peek (b + ty.tp_base)
  return 0
/-- `tp_dealloc` of the classes with a native base. -/
@[export PyLean_subtype_dealloc] def subtypeDealloc (p : USize) : BaseIO Unit := do
  let me ← symAddr "PyLean_subtype_dealloc"
  let t ← tyOf p
  let get (o : USize) : BaseIO USize := peek (t + o)
  let gc ← tyHas t fGc
  if gc then discard <| callRaw (← symAddr "PyObject_GC_UnTrack") p
  if (← get ty.tp_finalize) != 0 then
    if int32 (toI (← callRaw (← symAddr "PyObject_CallFinalizerFromDealloc") p)) < 0 then return
  let mut b := t
  while (← if b == 0 then pure false else pure ((← peek (b + ty.tp_dealloc)) == me)) do b ← peek (b + ty.tp_base)
  let weak ← get ty.tp_weaklistoffset
  let bw ← peek (b + ty.tp_weaklistoffset)
  if weak != 0 && bw == 0 then discard <| callRaw (← symAddr "PyObject_ClearWeakRefs") p
  let del ← get ty.tp_del
  if del != 0 then
    discard <| callRaw del p
    if (← peek p) != 0 then return
  let mut k := t
  while k != b do
    discard <| eachSlot k p 0 0
    k ← peek (k + ty.tp_base)
  discard <| slotsAbove b p 0 0
  let off ← get ty.tp_dictoffset
  let bd ← peek (b + ty.tp_dictoffset)
  if off != 0 && bd == 0 && !(← tyHas t fManagedDict) then
    let q := p + (← dictAt p t off)
    let d ← peek q
    poke q 0
    decRef? d
  let t ← tyOf p
  let drop := (← tyHas t fHeap) && !(← tyHas b fHeap)
  if ← tyHas b fGc then discard <| callRaw (← symAddr "PyObject_GC_Track") p
  let f ← peek (b + ty.tp_dealloc)
  discard <| callRaw (← if f == 0 then peek (t + ty.tp_free) else pure f) p
  if drop then decRef t
/-- `tp_traverse` of the same: the type, the dictionary, then what the base visits. -/
@[export PyLean_subtype_traverse] def subtypeTraverse (p visit arg : USize) : BaseIO USize := do
  let me ← symAddr "PyLean_subtype_traverse"
  let t ← tyOf p
  let mut b := t
  while (← if b == 0 then pure false else pure ((← peek (b + ty.tp_traverse)) == me)) do
    let r ← eachSlot b p visit arg
    if int32 (toI r) != 0 then return r
    b ← peek (b + ty.tp_base)
  let r ← slotsAbove b p visit arg
  if int32 (toI r) != 0 then return r
  let off ← peek (t + ty.tp_dictoffset)
  if off != 0 && !(← tyHas t fManagedDict) then if (← peek (b + ty.tp_dictoffset)) == 0 then
    let d ← peek (p + (← dictAt p t off))
    if d != 0 then
      let r ← callRaw visit d arg
      if int32 (toI r) != 0 then return r
  let f ← if b == 0 then pure 0 else peek (b + ty.tp_traverse)
  -- the base does it if it is a heap type and traverses
  if ← tyHas t fHeap then if ← (if f == 0 then pure true else return !(← tyHas b fHeap)) then
    let r ← callRaw visit t arg
    if int32 (toI r) != 0 then return r
  if f == 0 then return 0 else callRaw f p visit arg
/-- `tp_clear` of the same; the collector sees to the dictionary. -/
@[export PyLean_subtype_clear] def subtypeClear (p : USize) : BaseIO USize := do
  let me ← symAddr "PyLean_subtype_clear"
  let mut b ← tyOf p
  while (← if b == 0 then pure false else pure ((← peek (b + ty.tp_clear)) == me)) do
    discard <| eachSlot b p 0 0
    b ← peek (b + ty.tp_base)
  discard <| slotsAbove b p 0 0
  let f ← if b == 0 then pure 0 else peek (b + ty.tp_clear)
  if f == 0 then return 0 else callRaw f p

-- ============================================================
-- Generic access to attributes
-- ============================================================

/-- The method of `object`, whatever the class says. -/
def objectMethod (name : String) (args : Array Value) : M Value := do
  let some f ← lookupMro objectT name | badCall
  callKw f args #[]
@[export PyObject_GenericGetAttr] def genericGetAttr (p name : USize) : BaseIO USize := do
  let r ← directGet p name true
  if r != noWay then return r
  obj do objectMethod "__getattribute__" #[← fromC p, ← fromC name]
@[export PyObject_GenericSetAttr] def genericSetAttr (p name v : USize) : BaseIO USize := int0 do
  let (o, n) := (← fromC p, ← fromC name)
  -- `object.__setattr__` refuses a class, not this function, which the `tp_setattro` of a metaclass may call
  if o matches .cls _ then
    let some f ← lookupMro typeT (if v == 0 then "__delattr__" else "__setattr__") | badCall
    let args ← if v == 0 then pure #[o, n] else pure #[o, n, ← fromC v]
    discard <| callKw f args #[]
    return
  if v == 0 then discard <| objectMethod "__delattr__" #[o, n] else discard <| objectMethod "__setattr__" #[o, n, ← fromC v]
def tupleOf (p : USize) : M (Array Value) := do
  if p == 0 then return #[]
  match (← fromC p).prim with
  | .tuple a => return a
  | v => typeError s!"argument list must be a tuple, not {← typeName v}"
def kwOf (p : USize) : M Kw := do
  if p == 0 then return #[]
  let .dict r := (← fromC p).prim | badCall
  (← rdDict r).items.mapM fun (k, v) => return (← argName k, v)
/-- `_PyObject_GenericGetAttrWithDict`: with a dictionary of its own; without error for a name that is not found if `quiet`. -/
@[export PyLean_PyObject_GenericGetAttrWithDict] def genericGetAttrWithDict (p name dict quiet : USize) : BaseIO USize := api 0 do
  let (o, n) := (← fromC p, ← fromC name)
  -- the error of a descriptor as well as that of a name which is not found
  try
    if dict == 0 then toC (← objectMethod "__getattribute__" #[o, n]) else inDict o n
  catch e => if quiet.toUInt32 != 0 && (← isExc e "AttributeError") then return 0 else throw e
where
 inDict (o n : Value) : M USize := do
  let some s := n.prim.text? | typeError s!"attribute name must be string, not '{← typeName n}'"
  let c ← typeOfM o
  let f? ← lookupMro c s
  if let some f := f? then if ← isDataDescr f then
    -- a descriptor that can only be written does not hide the attribute
    if (f matches .desc ..) || isCls (← typeOfM f) propT || (← special f "__get__").isSome then return ← toC (← bind f o c)
  let .dict d := (← fromC dict).prim | badCall
  if let some v ← dictGet? (← rdDict d) n then return ← toC v
  if let some f := f? then return ← toC (← bind f o c)
  noAttr o s
@[export PyLean_PyObject_GenericSetAttrWithDict] def genericSetAttrWithDict (p name v dict : USize) : BaseIO USize := do
  if dict == 0 then return ← genericSetAttr p name v
  int0 do
    let (o, n) := (← fromC p, ← fromC name)
    let some s := n.prim.text? | typeError s!"attribute name must be string, not '{← typeName n}'"
    if let some f ← lookupMro (← typeOfM o) s then if ← isDataDescr f then
      if v == 0 then discard <| objectMethod "__delattr__" #[o, n] else discard <| objectMethod "__setattr__" #[o, n, ← fromC v]
      return
    let d ← fromC dict
    if v == 0 then
      let .dict r := d.prim | badCall
      if (← dictGet? (← rdDict r) n).isNone then notThere o s
      delitem d n
    else setitem d n (← fromC v)
/-- The dictionary of such an object belongs to the interpreter, which looks into it by itself: there is no C reference to visit. -/
@[export PyLean_PyObject_VisitManagedDict] def visitManagedDict (_p _visit _arg : USize) : BaseIO USize := return 0
@[export PyLean_PyObject_ClearManagedDict] def clearManagedDict (p : USize) : BaseIO Unit := do
  let w ← peek (extraAt p)
  if w != 0 then modDict (← getU w) fun _ => Dict.empty
  else if !(← isNative (← tyOf p)) then
    discard <| leaf 0 do
      setattr (← fromC p) "__dict__" (.dict (← mkU Dict.empty))
      return 0
@[export PyLean_PyObject_NextNotImplemented] def nextNotImplemented (p : USize) : BaseIO USize := obj do
  typeError s!"'{← typeName (← fromC p)}' object is not iterable"
@[export PyLean_PyNamespace_New] def namespaceNew (kw : USize) : BaseIO USize := obj do
  callKw simpleNsT #[] (← match kw with | 0 => pure #[] | _ => kwOf kw)
/-- The slots of an instance whose value Lean has, in its block, at the places that the types tell. They are written when C code asks for the dictionary of
the instance: that is how code that wants all its attributes begins (msgspec). Not at each crossing: every object behind them would get a block. -/
def slotsOut (p : USize) (c : Value) (d : U) : M Unit := do
  let .cls r := c | return
  if (← rdCls r).nslots == 0 then return
  let slots := (← rdDict d).slots
  let e ← extraOf p
  let mut t ← tyOf p
  while t != 0 do
    if let .cls k ← clsOf t then
      let k ← rdCls k
      let defs := t + (← peek ((← tyOf t) + ty.tp_basicsize))
      for i in [0:k.members.size] do
        let at_ ← peek (defs + 40 * i.toUSize + 16)
        let q ← match slots[k.nslots - k.members.size + i]? with
          | none | some .unbound => pure 0
          | some x => toC x
        let tag := at_.toUInt64 ||| 0x8000000000000000
        let old := (← e.get).lent[tag]?
        poke (p + at_) q
        e.modify fun e => { e with lent := if q == 0 then e.lent.erase tag else e.lent.insert tag q }
        decRef? (old.getD 0)
    t ← peek (t + ty.tp_base)
/-- The dictionary of an object, as `__dict__` gives it for those whose attributes are in one. -/
@[export PyObject_GenericGetDict] def genericGetDict (p _ : USize) : BaseIO USize := obj do
  match ← fromC p with
  | .obj c d pay =>
    let .cls r := c | badCall
    -- in the block of a dict, what is lent goes with its items
    if !(pay matches .dict _) then if !(← isNative (← tyOf p)) then slotsOut p c d
    if !(← rdCls r).hasDict then raise "AttributeError" "This object has no __dict__"
    return .dict ((← rdDict d).fwd.getD d)
  | v => getattr v "__dict__"
@[export PyObject_GenericSetDict] def genericSetDict (p v _ : USize) : BaseIO USize := int0 do
  if v == 0 then typeError "cannot delete __dict__"
  let x ← fromC v
  let o ← fromC p
  let .dict _ := x.prim | typeError s!"__dict__ must be set to a dictionary, not a '{← typeName x}'"
  let t ← tyOf p
  let off ← peek (t + ty.tp_dictoffset)
  if (← isNative t) && off != 0 && !(← tyHas t fManagedDict) then
    let q := p + (← dictAt p t off)
    let old ← peek q
    incRef v
    poke q v
    decRef? old
    -- the values of Lean that stand for the object see the new one too
    if let .obj _ d _ := o then if let .dict new := x.prim then
      modDict d ({ · with fwd := if new.addr == d.addr then none else some new })
  else if o matches .obj .. then setInstDict o x
  else setattr o "__dict__" x
initialize dictCell : Cell USize ← mkCell 0
/-- Address where the dictionary of an object stands, or NULL if it cannot have one. When it is Lean that keeps the attributes, a cell with
a borrowed reference, good until the next call; empty for the collector and for an object that is being freed, whose attributes go without C. -/
@[export PyLean_PyObject_GetDictPtr] def getDictPtr (p : USize) : BaseIO USize := do
  let t ← tyOf p
  if ← tyHas t fType then return if (← peek (p + ty.tp_dict)) == 0 then 0 else p + ty.tp_dict
  let off ← peek (t + ty.tp_dictoffset)
  if (← isNative t) && !(← tyHas t fManagedDict) then
    if off == 0 then return 0
    return p + (← dictAt p t off)
  if (← dictCell.get) == 0 then dictCell.set (← calloc 8)
  let cell ← dictCell.get
  poke cell 0
  if (← mine inCollector).isSome || (← peek p) == 0 then return cell
  let d? ← (do
    match ← fromC p with
    | .obj (.cls r) d _ =>
      if !(← rdCls r).hasDict then return none
      return some (.dict ((← rdDict d).fwd.getD d))
    | v => if let d@(.dict _) ← getattr v "__dict__" then return some d else return none : M (Option Value)).toBaseIO
  let .ok (some d) := d? | return 0
  poke cell (← borrow d)
  return cell

-- ============================================================
-- Descriptors
-- ============================================================

@[export PyDescr_NewMethod] def descrNewMethod (t d : USize) : BaseIO USize := obj do
  let m ← readMeth d
  methodOf (← clsC t) t { m with flags := m.flags &&& 0xFFFFCF }
@[export PyDescr_NewClassMethod] def descrNewClassMethod (t d : USize) : BaseIO USize := obj do
  let m ← readMeth d
  methodOf (← clsC t) t { m with flags := (m.flags &&& 0xFFFFDF) ||| 0x10 }
@[export PyDescr_NewMember] def descrNewMember (t d : USize) : BaseIO USize := obj do memberOf (← clsC t) d
@[export PyDescr_NewGetSet] def descrNewGetSet (t d : USize) : BaseIO USize := obj do getsetOf (← clsC t) d
/-- `struct wrapperbase`: name, place of the slot, its function, what calls it, documentation, flags (1: takes keywords). The wrapper is called with what C gave here,
and `callKw` has checked the first argument. -/
@[export PyDescr_NewWrapper] def descrNewWrapper (t base wrapped : USize) : BaseIO USize := obj do
  let c ← clsC t
  let name ← cstr (← peek base)
  let doc ← peek (base + 32)
  let (text, sig) ← if doc == 0 then pure (.none, .none) else pure (splitDoc name (← cstr doc))
  let fn : Fn := fun a kw => do
    let f ← peek (base + 24)
    let keywords := (← peek32 (base + 40)) &&& 1 != 0
    if !keywords && !kw.isEmpty then typeError s!"wrapper {name}() takes no keyword arguments"
    let k ← if kw.isEmpty then pure 0 else toC (← mkDict (← dictOfKw kw))
    let r ← withC a[0]! fun s => withTuple a 1 fun args => if keywords then callC f s args wrapped k else callC f s args wrapped
    decRef? k
    result r (pure s!"<slot wrapper '{name}'>")
  return .bi name 2 (← mkU ({ fn, owner := c, doc := text, sig } : NFn))
@[export PyDescr_IsData] def descrIsData (p : USize) : BaseIO USize := do
  return ofBool ((← peek ((← tyOf p) + ty.tp_descr_set)) != 0)
@[export PyMember_GetOne] def memberGetOne (p d : USize) : BaseIO USize := obj do
  if (← peek32 (d + 24)) &&& 8 != 0 then systemError "PyMember_GetOne used with Py_RELATIVE_OFFSET"
  memberGet (p + (← peek (d + 16))) (← peek32 (d + 8)).toNat (← cstr (← peek d)) (fromC p)
@[export PyMember_SetOne] def memberSetOne (p d v : USize) : BaseIO USize := int0 do
  if (← peek32 (d + 24)) &&& 8 != 0 then systemError "PyMember_SetOne used with Py_RELATIVE_OFFSET"
  memberSet (p + (← peek (d + 16))) (← peek32 (d + 8)).toNat (← peek32 (d + 24)).toNat (← cstr (← peek d)) (← if v == 0 then pure .unbound else fromC v)
@[export PyDictProxy_New] def dictProxyNew (p : USize) : BaseIO USize := obj do
  call mproxyT #[← fromC p]

/-- The views of mappings whose `id()` was asked for. Those that the program dropped are forgotten from time to time. -/
initialize proxies : Cell (Std.HashSet USize) ← mkCell {}
initialize proxiesMax : Cell Nat ← mkCell 256
/-- `id()` of a `mappingproxy` is the address of a block with the fields of CPython's (`descrobject.c`: count, type, mapping). `ctypes` programs that
change built-in classes read `mapping` there: for `cls.__dict__`, the dict of the class. -/
def proxyAddr (v : Value) : BaseIO Nat := do
  if !(← started.get) then if let .error _ ← start.toBaseIO then return ← idOf v
  match v with
  | .mproxy (.dict d) => handOut d
  | .mproxy (.mproxy _) => return ← idOf v
  | _ => pure ()
  let p ← toC v
  if (← proxies.get).contains p then
    decRef p
    return p.toNat
  if (← proxies.get).size ≥ (← proxiesMax.get) then
    let mut keep : Std.HashSet USize := {}
    for q in (← proxies.modifyGet fun a => (a, {})).toArray do
      -- the count of the block and the one of its value, at the start of an object of Lean (-1: seen by several threads)
      let own ← if (← peek32 q) == 1 then do let n ← peek32 (← peek (wordAt q)); pure (n == 1 || n == 0xFFFFFFFF) else pure false
      if own then decRef q else keep := keep.insert q
    proxies.set keep
    proxiesMax.set (max 256 (2 * keep.size))
  proxies.modify (·.insert p)
  return p.toNat
initialize proxyId.set proxyAddr
@[export PyWrapper_New] def wrapperNew (d self : USize) : BaseIO USize := obj do
  let s ← fromC self
  bind (← fromC d) s (← typeOfM s)
@[export PyClassMethod_New] def classMethodNew (f : USize) : BaseIO USize := obj do call classmT #[← fromC f]
@[export PyStaticMethod_New] def staticMethodNew (f : USize) : BaseIO USize := obj do call staticT #[← fromC f]
@[export Py_GenericAlias] def genericAlias (o a : USize) : BaseIO USize := obj do
  call aliasT #[← fromC o, ← fromC a]
@[export PyMethod_New] def methodNew (f self : USize) : BaseIO USize := obj do
  if self == 0 then badCall
  return LeanPython.VM.methodOf (← fromC self) (← fromC f)

-- ============================================================
-- Functions of C
-- ============================================================

/-- `PyCMethod_New` -/
def newCFunc (d self module cls : USize) : M Value := do
  let m ← readMeth d
  checkConv m
  if m.conv == 0x282 then
    if cls == 0 then systemError "attempting to create PyCMethod with a METH_METHOD flag but no class"
  else if cls != 0 then systemError "attempting to create PyCFunction with class but no METH_METHOD flag"
  let modName ← if module == 0 then pure Value.none else match ← fromC module with
    | .module r => pure (((← rdDict r).getStr? "__name__").getD .none)
    | v => pure v
  let modStr := match modName with | .str s | .wide s => s | _ => ""
  let me ← if self == 0 then pure Value.unbound else fromC self
  let what : BaseIO String := do
    let q ← match me with
      | .unbound | .none | .module _ => pure m.name
      | me => match typeOf me with
        | .cls r => pure s!"{(← rdCls r).qualname}.{m.name}"
        | _ => pure m.name
    return if modStr.isEmpty || modStr == "builtins" then q else s!"{modStr}.{q}"
  let fn : Fn := fun a kw => do
    let g ← m.now
    if self == 0 then callDef g m.flags what 0 cls a kw else withC me fun s => callDef g m.flags what s cls a kw
  if cls != 0 then incRef cls
  return .bi m.name 0 (← mkU ({ fn, owner := modName, doc := m.text, sig := m.sig, self := me, cdef := d } : NFn))
@[export PyCMethod_New] def cMethodNew (d self module cls : USize) : BaseIO USize := obj (newCFunc d self module cls)
@[export PyCFunction_NewEx] def cFunctionNewEx (d self module : USize) : BaseIO USize := obj (newCFunc d self module 0)
@[export PyCFunction_New] def cFunctionNew (d self : USize) : BaseIO USize := obj (newCFunc d self 0 0)

initialize readBound.set fun p => do
  let (d, o) := (← peek (p + cfunc.m_ml), ← peek (p + cfunc.m_self))
  let self ← fromC o
  let name ← cstr (← peek d)
  if let some f@(.bi _ 1 u) ← lookupMro (← typeOfM self) name then if (← rdFn u).cdef == d then return .meth self f
  -- the class has changed since
  newCFunc d o 0 0

/-- `ml_flags` of a function of Lean: those that it has in CPython, for C code that calls `ml_meth` itself or puts another function there.
One that is not in the table takes `METH_FASTCALL | METH_KEYWORDS`. -/
def flagsFor (name : String) (kind : Nat) (f : U) : BaseIO USize := do
  let conv : USize := match (← Bytecode.Spec.wayOf.anyWay name f none).toUpper with
    | 'N' => 4 | 'O' => 8 | 'F' => 0x80 | 'V' => 1 | 'W' => 3 | 'M' => 0x282 | _ => 0x82
  let owner := (← rdFn f).owner
  return conv ||| (if kind == 3 then (0x10 : USize) else if kind == 0 && (owner matches .cls _) then 0x20 else 0)

/-- The C function that stands for a function of Lean, which takes its arguments as `flags` says. -/
def fastStub (fn : Fn) (method : Bool) (flags : USize) : M USize := do
  let conv := flags &&& 0x28F
  mkStub fun self x y z w => api 0 do
    let mut a := #[]
    if method then a := a.push (← fromC self)
    let mut kw : Kw := #[]
    if conv == 8 then a := a.push (← fromC x)
    else if conv == 1 || conv == 3 then
      if x != 0 then a := a ++ (← tupleOf x)
      if conv == 3 then kw ← kwOf y
    else if conv != 4 then
      let (args, n, names) := if conv == 0x282 then (y, z, w) else (x, y, if conv == 0x82 then z else 0)
      let n := (n &&& 0x7FFFFFFFFFFFFFFF).toNat
      for i in [0:n] do a := a.push (← fromC (← peek (args + i.toUSize * 8)))
      kw ← kwAfter args n names
    toC (← fn a kw)
where
  kwAfter (args : USize) (n : Nat) (names : USize) : M Kw := do
    if names == 0 then return #[]
    let .tuple ks := (← fromC names).prim | badCall
    let mut kw := #[]
    for h : i in [0:ks.size] do
      kw := kw.push (← argName ks[i], ← fromC (← peek (args + (n + i).toUSize * 8)))
    return kw
/-- Definitions made for functions of Lean, by the address of their cell, which the stub keeps. -/
initialize madeDefs : Cell (Std.HashMap USize USize) ← mkCell {}
/-- `PyMethodDef` of a native function: that of C, or one made for it, which stays. -/
def defFor (name : String) (kind : Nat) (f : U) : M USize := do
  let d := (← rdFn f).cdef
  if d != 0 then return d
  if let some d := (← madeDefs.get)[f.addr]? then return d
  let d ← calloc mlSize
  poke (d + ml.ml_name) (← cdup name)
  let flags ← flagsFor name kind f
  let own ← rdFn f
  let stub ← fastStub own.fn (kind != 0) flags
  poke (d + ml.ml_meth) stub
  poke32 (d + ml.ml_flags) flags.toUInt32
  if let some s := own.doc.text? then poke (d + ml.ml_doc) (← cdup s)
  -- from now on C code can put another function there, which is then the one to call (`time-machine` does)
  let other (g : USize) (a : Array Value) (kw : Kw) : M Value := do
    let full : BaseIO String := do match own.owner with
      | .cls r => return s!"{(← rdCls r).qualname}.{name}"
      | .str m | .wide m => return if m == "builtins" then name else s!"{m}.{name}"
      | _ => return name
    if kind == 0 then
      if own.self matches .unbound then callDef g flags.toNat full 0 0 a kw else withC own.self fun s => callDef g flags.toNat full s 0 a kw
    else if h : 0 < a.size then withC a[0] fun s => callDef g flags.toNat full s 0 a kw 1
    else own.fn a kw
  let now : BaseIO USize := peek (d + ml.ml_meth)
  (f.ref NFn).modify ({ · with
    fn := fun a kw => do let g ← now; if g == stub then own.fn a kw else other g a kw,
    one := own.one.map fun f x => do let g ← now; if g == stub then f x else other g #[x] #[],
    two := own.two.map fun f x y => do let g ← now; if g == stub then f x y else other g #[x, y] #[] })
  madeDefs.modify (·.insert f.addr d)
  return d

def cfuncOf (p : USize) : M (String × Nat × U) := do
  match ← fromC p with
  | .bi n k f => return (n, k, f)
  | .meth _ (.bi n k f) _ => return (n, k, f)
  | _ => badCall
@[export PyCFunction_GetFunction] def cFunctionGetFunction (p : USize) : BaseIO USize := leaf 0 do
  let (n, k, f) ← cfuncOf p
  peek ((← defFor n k f) + ml.ml_meth)
@[export PyCFunction_GetFlags] def cFunctionGetFlags (p : USize) : BaseIO USize := leaf (0 - 1) do
  let (n, k, f) ← cfuncOf p
  return (← peek32 ((← defFor n k f) + ml.ml_flags)).toUSize
@[export PyCFunction_GetSelf] def cFunctionGetSelf (p : USize) : BaseIO USize := leaf 0 do
  let (_, _, f) ← cfuncOf p
  match ← fromC p with
  | .meth s _ _ => lend p 1 s
  | _ => match (← rdFn f).self with
    | .unbound => return 0
    | s => lend p 1 s

/-- Fields of the blocks of functions and method descriptors, which macros and Cython read. -/
def fillFunction (v : Value) (p : USize) : M Unit := do
  let fn (n : String) (k : Nat) (f : U) (self : Value) : M Unit := do
    poke (p + 16) (← defFor n k f)
    if !(self matches .unbound) then poke (p + 24) (← toC self)
    if let some m := ((← rdFn f).owner).text? then poke (p + 32) (← toC (mkText m))
  match v with
  | .bi n 0 f => fn n 0 f (← rdFn f).self
  | .meth s (.bi n k f) _ => if k != 2 && k < 8 then fn n k f s
  | .bi n k f =>
    if let .cls _ := (← rdFn f).owner then poke (p + 16) (← typeC (← rdFn f).owner)
    poke (p + 24) (← toC (mkText n))
    if k == 1 || k == 3 then poke (p + 40) (← defFor n k f)
    else if k == 2 then
      -- `struct wrapperbase`, which Cython copies to give another text to the method; `wrapper` is not for others to call
      let b ← match (← madeDefs.get)[f.addr]? with
        | some b => pure b
        | none => do
          let b ← calloc 56
          discard <| ownU f
          poke b (← cdup n)
          if let some (_, g) := (← wrapped.get)[f.addr]? then poke (b + 16) g
          let sig := match (← rdFn f).sig with | .str t | .wide t => n ++ t ++ "\n--\n\n" | _ => ""
          if let some s := ((← rdFn f).doc).text? then poke (b + 32) (← cdup (sig ++ s))
          madeDefs.modify (·.insert f.addr b)
          pure b
      poke (p + 40) b
  | .desc _ u =>
    let d ← (u.ref DescData).get
    if d.owner matches .cls _ then poke (p + 16) (← typeC d.owner)
    poke (p + 24) (← toC (mkText d.name))
    poke (p + 40) d.cdef
  | _ => pure ()
def freeFunction (v : Value) (p : USize) : BaseIO Unit := do
  match v with
  | .bi _ 0 _ => decRef? (← peek (p + 24)); decRef? (← peek (p + 32))
  -- a `method-wrapper` (2) has 32 bytes, and nothing was put in it
  | .meth _ (.bi _ k _) _ => if k != 2 && k < 8 then decRef? (← peek (p + 24)); decRef? (← peek (p + 32))
  | .bi n 2 f =>
    decRef? (← peek (p + 24))
    -- C code has put another definition, for its text
    let b ← peek (p + 40)
    if b != 0 && (← madeDefs.get)[f.addr]? != some b then
      let d ← peek (b + 32)
      if d != 0 then
        let (doc, sig) := splitDoc n (← cstr d)
        (f.ref NFn).modify ({ · with doc, sig })
  | .bi .. | .desc .. => decRef? (← peek (p + 24))
  | _ => pure ()
initialize
  moreFill.also 1 fun v _ p => do
    ignoring "Exception ignored in the block of: " v (fillFunction v p)
  moreFree.also 1 freeFunction

-- ============================================================
-- Calls
-- ============================================================

def argArr (a : USize) (n : Nat) : M (Array Value) := do
  let mut out := Array.mkEmpty n
  for i in [0:n] do out := out.push (← fromC (← peek (a + i.toUSize * 8)))
  return out

@[export PyCFunction_Call] def cFunctionCall (f args kw : USize) : BaseIO USize := obj do callNamed (← fromC f) (← tupleOf args) (← kwOf kw)
@[export PyEval_CallObjectWithKeywords] def callObjectWithKeywords (f args kw : USize) : BaseIO USize := cFunctionCall f args kw

underscored typeNames "_PyType_CalculateMetaclass _PyType_Lookup _PyType_Name _PyObject_GetDictPtr _PyObject_GenericGetAttrWithDict _PyObject_GenericSetAttrWithDict _PyObject_VisitManagedDict _PyObject_ClearManagedDict _PyObject_NextNotImplemented _PyNamespace_New"

end LeanPython.VM.Capi
