/- Types: `PyType_Ready`, `PyType_FromSpec`, inheritance and update of slots (`Objects/typeobject.c`). -/
import LeanPython.VM.Capi.Descr
import LeanPython.VM.Capi.Direct
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 sym? usz toI int32)
open Off

-- bits of `tp_flags`
def fManagedWeak : USize := (1 : USize) <<< 3
def fManagedDict : USize := (1 : USize) <<< 4
def fCollection : USize := (3 : USize) <<< 5
def fNoNew : USize := (1 : USize) <<< 7
def fImmutable : USize := (1 : USize) <<< 8
def fBase : USize := (1 : USize) <<< 10
def fVectorcall : USize := (1 : USize) <<< 11
def fReady : USize := (1 : USize) <<< 12
def fReadying : USize := (1 : USize) <<< 13
def fGc : USize := (1 : USize) <<< 14
def fMethDescr : USize := (1 : USize) <<< 17
def fMatchSelf : USize := (1 : USize) <<< 22
def fItemsEnd : USize := (1 : USize) <<< 23
/-- `tp_weaklistoffset` of the types whose list of weak references is managed by the interpreter. -/
def managedWeak : USize := 0 - 32

def tyHas (t f : USize) : BaseIO Bool := return (← flagsOf t) &&& f != 0
def addFlags (t f : USize) : BaseIO Unit := do poke (t + ty.tp_flags) ((← flagsOf t) ||| f)
def tyName (t : USize) : BaseIO String := do cstr (← peek (t + ty.tp_name))
def bump (o : String) (n : USize) : USize := (slotOff o).2 + n

/-- Tables of the slots that `inherit_slots` copies one by one, but for those that go together. -/
def plainSlots : Array (USize × USize) :=
  (slotIds.filter fun (n, _, g) => g != 0 && n != "am_send").map (fun (_, o, g) => (g, o))

/-- `PyType_IsSubtype` -/
def isSub (a b : USize) : M Bool := do
  if a == b then return true
  if (← tyHas a fReady) && (← tyHas b fReady) then return ← isSubclassRaw (← clsOf a) (← clsOf b)
  let mut x ← peek (a + ty.tp_base)
  while x != 0 do
    if x == b then return true
    x ← peek (x + ty.tp_base)
  return false

/-- `inherit_special` -/
def inheritSpecial (t b : USize) : M Unit := do
  let fb ← flagsOf b
  let copy (o : USize) : BaseIO Unit := do if (← peek (t + o)) == 0 then poke (t + o) (← peek (b + o))
  if !(← tyHas t fGc) && fb &&& fGc != 0 && (← peek (t + ty.tp_traverse)) == 0 && (← peek (t + ty.tp_clear)) == 0 then
    addFlags t fGc
    copy ty.tp_traverse
    copy ty.tp_clear
  addFlags t (fb &&& (fManagedDict ||| fManagedWeak))
  for o in [ty.tp_basicsize, ty.tp_itemsize, ty.tp_weaklistoffset, ty.tp_dictoffset] do copy o
  -- kind of the built-in base, `Py_TPFLAGS_ITEMS_AT_END` and `_Py_TPFLAGS_MATCH_SELF`
  addFlags t (fb &&& (fInt ||| fList ||| fTuple ||| fBytes ||| fStr ||| fDict ||| fExc ||| fType ||| fItemsEnd ||| fMatchSelf))

/-- `inherit_slots` -/
def inheritSlots (t b : USize) : M Unit := do
  let bb ← peek (b + ty.tp_base)
  let copy (group off : USize) : BaseIO Unit := do
    let q ← slotAt t group off
    if q == 0 then return
    if (← peek q) != 0 then return
    let v ← slotGet b group off
    if v == 0 then return
    -- only what the base defines itself: the rest comes from its own bases, in order
    if bb != 0 then if (← slotAt bb group off) != 0 then if (← slotGet bb group off) == v then return
    poke q v
  for (g, o) in plainSlots do copy g o
  let direct (o : USize) : BaseIO Unit := copy 0 o
  let get (x o : USize) : BaseIO USize := peek (x + o)
  let pair (a c : USize) : BaseIO Unit := do
    if (← get t a) == 0 && (← get t c) == 0 then
      poke (t + a) (← get b a)
      poke (t + c) (← get b c)
  direct ty.tp_dealloc
  pair ty.tp_getattr ty.tp_getattro
  pair ty.tp_setattr ty.tp_setattro
  direct ty.tp_repr
  direct ty.tp_vectorcall_offset
  if (← get t ty.tp_call) == 0 && (← tyHas b fVectorcall) then addFlags t fVectorcall
  direct ty.tp_call
  direct ty.tp_str
  if (← get t ty.tp_richcompare) == 0 && (← get t ty.tp_hash) == 0 then
    let .cls r ← clsOf t | return
    let d ← rdDict (← rdCls r).ns
    if (d.getStr? "__eq__").isNone && (d.getStr? "__hash__").isNone then
      poke (t + ty.tp_richcompare) (← get b ty.tp_richcompare)
      poke (t + ty.tp_hash) (← get b ty.tp_hash)
  direct ty.tp_iter
  direct ty.tp_iternext
  direct ty.tp_descr_get
  let dg ← get b ty.tp_descr_get
  if dg != 0 && (← get t ty.tp_descr_get) == dg && (← tyHas t fImmutable) && (← tyHas b fMethDescr) then addFlags t fMethDescr
  for o in [ty.tp_descr_set, ty.tp_dictoffset, ty.tp_init, ty.tp_alloc, ty.tp_is_gc, ty.tp_finalize] do direct o
  if (← tyHas t fGc) == (← tyHas b fGc) then direct ty.tp_free
  else if (← tyHas t fGc) && (← get t ty.tp_free) == 0 && (← get b ty.tp_free) == (← symAddr "PyObject_Free") then
    poke (t + ty.tp_free) (← symAddr "PyObject_GC_Del")

/-- Structures of slots that a type of C does not have are those of its base. -/
def inheritStructs (t b : USize) : BaseIO Unit := do
  for o in [ty.tp_as_async, ty.tp_as_number, ty.tp_as_sequence, ty.tp_as_mapping, ty.tp_as_buffer] do
    if (← peek (t + o)) == 0 then poke (t + o) (← peek (b + o))

/-- Do the instances live in C memory, as those of the classes that have C code in their bases? -/
def isNative (t : USize) : BaseIO Bool := return !(← tyHas t (fMirror ||| fType))

/-- How the instances of a native type are kept: with the value of a built-in base, with a dictionary of their own. -/
def nativeFlags (t b : USize) (hasDict : Bool) : M Unit := do
  let fb ← flagsOf b
  let mut f := fb &&& (fPayload ||| fAttrs)
  let ob ← typeC objectT
  if fb &&& fMirror != 0 && b != ob then f := f ||| fPayload
  -- the value may come from another base than the first: `numpy.float64`
  if let .cls r ← clsOf t then
    for m in (← rdCls r).mro do
      if f &&& fPayload == 0 && (!isCls m (.cls r)) then
        let m ← typeC m
        if m != ob then if ← tyHas m fMirror then f := f ||| fPayload
  -- weak references know an object by its attributes: here too when the list of them is not in the object (Py_TPFLAGS_MANAGED_WEAKREF);
  -- those of an object that holds its dictionary are there, where its C code looks (greenlet)
  let inBlock := (← peek (t + ty.tp_dictoffset)) != 0
  if (hasDict || (← tyHas t fManagedWeak)) && !inBlock || (← tyHas t fManagedDict) then f := f ||| fAttrs
  addFlags t f

/-- Signature at the head of a documentation (`_PyType_DocWithoutSignature`). -/
def docBody (name doc : String) : String :=
  let short := ((name.splitOn ".").getLast?).getD name
  if doc.startsWith (short ++ "(") then
    match doc.splitOn ")\n--\n\n" with
    | _ :: x :: xs => ")\n--\n\n".intercalate (x :: xs)
    | _ => doc
  else doc

/-- `tp_new_wrapper` -/
def newWrapper (c : Value) (t : USize) : M Value := do
  let fn : Fn := fun a kw => do
    let name ← tyName t
    let some s := a[0]? | typeError s!"{name}.__new__(): not enough arguments"
    let .cls _ := s | typeError s!"{name}.__new__(X): X is not a type object ({← typeName s})"
    if !(← isSubclassRaw s c) then typeError s!"{name}.__new__({← tpName s}): {← tpName s} is not a subtype of {name}"
    let sub ← typeC s
    let gen := (← genericStubs.get).getD "tp_new" 0
    let f ← peek (t + ty.tp_new)
    let mut b := sub
    while ← andAlso (b != 0) (return (← peek (b + ty.tp_new)) == gen) do b ← peek (b + ty.tp_base)
    let mut f := f
    if b != 0 then
      let own ← peek (b + ty.tp_new)
      if own != f then
        -- the type got another function after it was ready (numpy's `DType`s): it has no `__new__`, but its call uses it
        let mixed ← match s with | .cls r => pure (← rdCls r).mixed | _ => pure false
        let named ← match ← if mixed then newOf s else lookupMro s "__new__" with
          | some (.bi "__new__" 0 u) => pure ((← wrapped.get)[u.addr]? == some ("tp_new", f))
          | _ => pure false
        if !named || own == 0 then typeError s!"{name}.__new__({← tpName s}) is not safe, use {← tyName b}.__new__()"
        f := own
    result (← callV f #[s, .tuple (a.extract 1 a.size), ← packKw kw]) (return s!"{name}.__new__()")
  let u ← mkU ({ fn, owner := c, doc := .lit "Create and return a new object.  See help(type) for accurate signature.", sig := .lit "($type, *args, **kwargs)" } : NFn)
  wrapped.modify (·.insert u.addr ("tp_new", ← peek (t + ty.tp_new)))
  return .bi "__new__" 0 u

/-- Access to attributes by `tp_getattr` and `tp_setattr`, which take a `char*`: CPython has no method for them, here the interpreter finds them this way. -/
def oldAccess (c : Value) (t : USize) (ns : U) : M Unit := do
  let name (v : Value) : M USize := do match v.prim with | .str s | .wide s => cdup s | _ => typeError s!"attribute name must be string, not '{← typeName v}'"
  let put (n : String) (fn : Fn) : M Unit := do modDict ns (·.setStr n (.bi n 2 (← mkU ({ fn, owner := c } : NFn))))
  let g ← peek (t + ty.tp_getattr)
  if g != 0 && (← peek (t + ty.tp_getattro)) == 0 then
    put "__getattribute__" fun a _ => do
      let n ← name (a[1]?.getD .none)
      try withC a[0]! fun p => do result (← callC g p n) (return "tp_getattr") finally cfree n
  let s ← peek (t + ty.tp_setattr)
  if s != 0 && (← peek (t + ty.tp_setattro)) == 0 then
    let set (o n v : Value) : M Value := do
      let n ← name n
      let x ← if v matches .unbound then pure 0 else toC v
      try withC o fun p => do discard <| status (← callC s p n x) finally cfree n; decRef? x
      return .none
    put "__setattr__" fun a _ => set a[0]! (a[1]?.getD .none) (a[2]?.getD .none)
    put "__delattr__" fun a _ => set a[0]! (a[1]?.getD .none) .unbound

/-- `PyType_Ready` -/
partial def ready (t : USize) : M Unit := do
  let fl ← flagsOf t
  if fl &&& fReady != 0 then return
  if fl &&& fReadying != 0 then systemError s!"type '{← tyName t}' is being made ready"
  let get (o : USize) : BaseIO USize := peek (t + o)
  let put (o v : USize) : BaseIO Unit := poke (t + o) v
  let heap := fl &&& fHeap != 0
  put ty.tp_flags ((if heap then fl else fl ||| fImmutable) ||| fReadying)
  let act : M Unit := do
    if (← get ty.tp_name) == 0 then systemError "Type does not define the tp_name field."
    let name ← tyName t
    let objT ← typeC objectT
    if (← get ty.tp_base) == 0 then
      put ty.tp_base objT
      if heap then incRef objT
    let b ← get ty.tp_base
    ready b
    if (← tyOf t) == 0 then poke (t + 8) (← tyOf b)
    if (← get ty.tp_bases) == 0 then put ty.tp_bases (← toC (.tuple #[← clsOf b]))
    let .tuple bases ← fromC (← get ty.tp_bases) | typeError "tp_bases is not a tuple"
    -- the class
    -- attributes may have been set before (mypyc sets `__orig_bases__`)
    let ns ← if (← get ty.tp_dict) == 0 then
        match ← if (← get ty.tp_cache) == 0 then pure Value.none else clsOf t with
        | .cls r => pure (← rdCls r).ns
        | _ => mkU Dict.empty
      else match (← fromC (← get ty.tp_dict)).prim with
      | .dict r => pure r
      | _ => systemError s!"type '{name}': tp_dict is not a dict"
    modDict ns ({ · with fwd := some Dict.ofClass })
    let parts := name.splitOn "."
    let short := (parts.getLast?).getD name
    let module := if parts.length > 1 then ".".intercalate parts.dropLast else "builtins"
    let mut cd : ClassData := {
      name := short, module, bases, mro := #[], ns, mixed := bases.size > 1
      mcls := ← (do let m ← clsOf (← tyOf t); return if isCls m typeT then .unbound else m)
      builtin := (← flagsOf t) &&& fImmutable != 0, native := true, noNew := fl &&& fNoNew != 0
      final := fl &&& fBase == 0, abstract := fl &&& (0x100000 : USize) != 0
      -- every instance is made by `tp_alloc`: see `newObj`
      hasDel := true, hasDict := false, hasWeak := false }
    if let .cls r := bases[0]?.getD .none then
      let bd ← rdCls r
      cd := { cd with tpNew := bd.tpNew, ends := bd.ends }
    let mut mros := []
    for b in bases do
      let .cls br := b | typeError "bases must be types"
      let bd ← rdCls br
      if bd.mro.isEmpty then typeError s!"Cannot extend an incomplete type '{bd.name}'"
      mros := mros ++ [bd.mro.toList]
      cd := { cd with mixed := cd.mixed || bd.mixed, ownEq := cd.ownEq || bd.ownEq, hasGetattribute := cd.hasGetattribute || bd.hasGetattribute, hasGetattr := cd.hasGetattr || bd.hasGetattr, hasSetattr := cd.hasSetattr || bd.hasSetattr
                      hasDict := cd.hasDict || bd.hasDict, hasWeak := cd.hasWeak || bd.hasWeak, nslots := max cd.nslots bd.nslots
                      seqMap := if cd.seqMap == 0 then bd.seqMap else cd.seqMap }
    let r ← match ← get ty.tp_cache with
      | 0 => mkU cd
      | w => match ← getV w with
        | .cls r => (r.ref ClassData).set cd; pure r
        | _ => mkU cd
    clsGrew
    let c := Value.cls r
    if (← get ty.tp_cache) == 0 then
      mirrorSet r.raw t
      put ty.tp_cache (← ownV c)
    if (← get ty.tp_dict) == 0 then put ty.tp_dict (← toC (.dict ns))
    let std ← c3 (mros ++ [bases.toList])
    let mro ← match ← customMro c (← typeOfM c) with
      | some l => pure l
      | none => pure (#[c] ++ std.toArray)
    modCls r ({ · with mro })
    clsGrew
    let old ← get ty.tp_mro
    put ty.tp_mro (← toC (.tuple mro))
    decRef? old
    if !heap then
      for m in mro.extract 1 mro.size do
        let p ← typeC m
        if ← tyHas p fHeap then typeError s!"type '{name}' is not dynamically allocated but its base type '{← tyName p}' is dynamically allocated"
    -- `tp_new`
    if (← get ty.tp_new) == 0 && b == objT && !heap then addFlags t fNoNew
    if (← flagsOf t) &&& fNoNew != 0 then put ty.tp_new 0
    else if (← get ty.tp_new) != 0 then
      modCls r ({ · with tpNew := .unbound })
      if ((← rdDict ns).getStr? "__new__").isNone then modDict ns (·.setStr "__new__" (← newWrapper c t))
    else put ty.tp_new (← peek (b + ty.tp_new))
    -- the dictionary
    addOperators c t
    oldAccess c t ns
    for d in ← entries (← get ty.tp_methods) mlSize do
      let m ← readMeth d
      if m.flags &&& 0x40 != 0 || ((← rdDict ns).getStr? m.name).isNone then modDict ns (·.setStr m.name (← methodOf c t m))
    for (o, size, make) in [(ty.tp_members, (40 : USize), memberOf), (ty.tp_getset, (40 : USize), getsetOf)] do
      for d in ← entries (← get o) size do
        let n ← cstr (← peek d)
        if ((← rdDict ns).getStr? n).isNone then modDict ns (·.setStr n (← make c d))
    if ((← rdDict ns).getStr? "__doc__").isNone then
      let doc ← get ty.tp_doc
      modDict ns (·.setStr "__doc__" (← if doc == 0 then pure Value.none else pure (mkText (docBody name (← cstr doc)))))
    -- slots of the bases
    inheritSpecial t b
    for m in mro.extract 1 mro.size do
      let p ← typeC m
      inheritSlots t p
      if !(← tyHas t fCollection) then addFlags t ((← flagsOf p) &&& fCollection)
    inheritStructs t b
    let free ← get ty.tp_free
    if (← tyHas t fGc) && (← tyHas t fBase) && (free == 0 || free == (← symAddr "PyObject_Free")) then
      typeError s!"type '{name}' participates in gc and is a base type but has inappropriate tp_free slot"
    -- before the object
    if ← tyHas t fManagedDict then
      let o ← get ty.tp_dictoffset
      if o != 0 && o != 0 - 1 then typeError s!"type {name} has the Py_TPFLAGS_MANAGED_DICT flag but tp_dictoffset is set"
      if !heap then systemError s!"type {name} has the Py_TPFLAGS_MANAGED_DICT flag but not Py_TPFLAGS_HEAPTYPE flag"
      put ty.tp_dictoffset (0 - 1)
    if ← tyHas t fManagedWeak then
      let o ← get ty.tp_weaklistoffset
      if o != 0 && o != managedWeak then typeError s!"type {name} has the Py_TPFLAGS_MANAGED_WEAKREF flag but tp_weaklistoffset is set"
      put ty.tp_weaklistoffset managedWeak
    if (← get ty.tp_hash) == 0 && ((← rdDict ns).getStr? "__hash__").isNone then
      modDict ns (·.setStr "__hash__" .none)
      put ty.tp_hash (← symAddr "PyObject_HashNotImplemented")
    if (← tyHas t fGc) && (← get ty.tp_traverse) == 0 then systemError s!"type {name} has the Py_TPFLAGS_HAVE_GC flag but has no traverse function"  -- read anyway: a whole type
    -- what the interpreter must know of the class
    let d ← rdDict ns
    let layout ← if (← get ty.tp_basicsize) != (← peek (b + ty.tp_basicsize)) || (← get ty.tp_itemsize) != (← peek (b + ty.tp_itemsize)) then pure c  -- read anyway: whole types
      else match ← clsOf b with | .cls br => pure (← rdCls br).layout | _ => pure c
    let dictOff ← get ty.tp_dictoffset
    let weakOff ← get ty.tp_weaklistoffset
    let coll := (← flagsOf t) &&& fCollection
    let methDescr ← tyHas t fMethDescr
    modCls r fun cd => { cd with
      layout, methDescr
      hasDict := cd.hasDict || dictOff != 0, hasWeak := cd.hasWeak || weakOff != 0
      ownEq := cd.ownEq || (d.getStr? "__eq__").isSome
      hasGetattribute := cd.hasGetattribute || (d.getStr? "__getattribute__").isSome
      hasGetattr := cd.hasGetattr || (d.getStr? "__getattr__").isSome
      hasSetattr := cd.hasSetattr || (d.getStr? "__setattr__").isSome || (d.getStr? "__delattr__").isSome
      seqMap := if coll == 32 then 1 else if coll == 64 then 2 else cd.seqMap }
    if !(← tyHas t fType) then nativeFlags t b (← rdCls r).hasDict
    if (dictOff == 0 || weakOff == 0) then readied.modify (·.push (t, r))
    let key ← guardKey c
    for b in bases do
      if let .cls br := b then modCls br fun bd => { bd with subs := bd.subs.push (r.raw, key) }
    weakTab.modify fun m => if m.contains key then m else m.insert key #[]
  match ← act.toBaseIO with
  | .ok () => put ty.tp_flags (((← flagsOf t) &&& ~~~fReadying) ||| fReady)
  | .error e =>
    put ty.tp_flags ((← flagsOf t) &&& ~~~fReadying)
    throw e

-- ============================================================
-- Slots of the classes of Lean
-- ============================================================

/-- Lines of `slotdefs` for each slot of the classes written in Python, in order. -/
def slotGroups : Thunk (Array (Array SlotDef)) := Thunk.mk fun _ => Id.run do
  let mut out : Array (Array SlotDef) := #[]
  for d in slotDefs do
    if !d.gen then continue
    match out.findIdx? (fun g => g[0]!.slot == d.slot) with
    | some i => out := out.modify i (·.push d)
    | none => out := out.push #[d]
  return out

/-- `update_one_slot`: what a class written in Python has in a slot. -/
def updateSlot (c : Value) (t : USize) (g : Array SlotDef) : M Unit := do
  let d0 := g[0]!
  let q ← slotAt t d0.group d0.off
  if q == 0 then return
  let some gen := (← genericStubs.get)[d0.slot]? | return
  if d0.slot == "tp_new" then if let some (.bi "__new__" 0 _) ← lookupMro c "__new__" then
    if (← peek q) == 0 then poke q (← peek ((← peek (t + ty.tp_base)) + ty.tp_new))
    return
  let mut specific : USize := 0
  let mut generic := false
  let mut found := false
  -- `__add__` and `__mul__` of the built-in sequences are `sq_concat` and `sq_repeat`: the slot of numbers stays empty (`resolve_slotdups`)
  let twin (f : U) : M Bool := do
    if !["nb_add", "nb_multiply", "nb_inplace_add", "nb_inplace_multiply"].contains d0.slot then return false
    let o@(.cls r) := (← rdFn f).owner | return false
    let d ← rdCls r
    if !d.builtin || d.native then return false
    return (← slotGet (← typeC o) d0.group d0.off) == 0
  for d in g do
    match ← lookupMro c d.name with
    | none => if d0.slot == "tp_iternext" then specific ← symAddr "_PyObject_NextNotImplemented"
    | some .none => if d.name == "__hash__" then specific ← symAddr "PyObject_HashNotImplemented"; found := true else generic := true
    | some (.bi n k f) =>
      if ← twin f then continue
      found := true
      -- the function of the slot itself, when the method is its wrapper
      let own ← if k != 2 && n != "__new__" then pure 0 else match (← wrapped.get)[f.addr]? with
        | some (s, a) => pure (if s == d0.slot then a else 0)
        | none => do
          let o := (← rdFn f).owner
          if o matches .cls _ then
            let p ← typeC o
            if ← isSubclassRaw c o then slotGet p d0.group d0.off else pure 0
          else pure 0
      if own == 0 || (specific != 0 && specific != own) then generic := true else specific := own
    | some _ => found := true; generic := true
  if generic then
    poke q gen
    -- a method in Python is not reached by `vectorcall`
    if d0.slot == "tp_call" then poke (t + ty.tp_flags) ((← flagsOf t) &&& ~~~fVectorcall)
  else if specific != 0 then poke q specific
  else if !found then poke q 0

/-- Room for the structures of slots in a block of `PyHeapTypeObject`; for a static symbol, memory of its own. -/
def slotRoom (t : USize) (heapBlock : Bool) : BaseIO Unit := do
  let base ← if heapBlock then pure t else do
    let p ← calloc htSize
    pure p
  for (o, h) in [(ty.tp_as_async, ht.as_async), (ty.tp_as_number, ht.as_number), (ty.tp_as_sequence, ht.as_sequence),
      (ty.tp_as_mapping, ht.as_mapping), (ty.tp_as_buffer, ht.as_buffer)] do poke (t + o) (base + h)

/-- Types of the classes of CPython that are complete, and those that inherit from a type which was not yet: `tuple` is needed to make `object`. -/
initialize filled : Cell (Std.HashSet USize) ← mkCell {}
initialize waiting : Cell (Array (USize × USize)) ← mkCell #[]

/-- `type_new_set_attrs`: `tp_new` comes from the base, except from `object`; none if the type says so (`Py_TPFLAGS_DISALLOW_INSTANTIATION`). C code calls the one of `Exception`. -/
private def inheritNew (t : USize) : M Unit := do
  if (← peek (t + ty.tp_new)) != 0 || (← tyHas t 0x80) then return
  let b ← peek (t + ty.tp_base)
  if b == 0 then return
  -- `type_ready_set_new`: from `object` too for a heap type
  if b != (← typeC objectT) || (← tyHas t fHeap) then poke (t + ty.tp_new) (← peek (b + ty.tp_new))

/-- Completes the type made for a class of Lean. -/
def fill (c : Value) (t : USize) : M Unit := do
  let .cls r := c | return
  let d ← rdCls r
  let b ← peek (t + ty.tp_base)
  let native ← if d.inC then pure true else if b == 0 then pure false else isNative b
  if d.builtin then
    let full := d.module ++ "." ++ (if d.qual.isEmpty then d.name else d.qual)
    let ns ← rdDict d.ns
    let names := match (typeInfos.get)[full]? with
      | some i => ((Uni.split1 i.slots ' ').filter (· != "")).toArray
      -- not a class of CPython: what its methods say
      | none => ((slotDefs.filter fun (s : SlotDef) => s.gen && (ns.getStr? s.name).isSome).map fun (s : SlotDef) => s.slot)
    -- structures that are absent in CPython stay so, for the macros that test them
    let own := names.filter fun n => (slotOff n).1 != 0
    -- those of a heap type stand in it, and none is absent; C code reads its other fields without a test
    let heap ← tyHas t fHeap
    let room ← if heap then pure t else calloc htSize
    if heap then
      poke (t + ht.ht_name) (← toC (mkText d.name))
      poke (t + ht.ht_qualname) (← toC (mkText (if d.qual.isEmpty then d.name else d.qual)))
      if (ns.getStr? "__slots__").isSome then poke (t + ht.ht_slots) (← toC (.tuple (d.members.map mkText)))
      if let some i := (typeInfos.get)[full]? then
        -- `PyType_FromSpec` keeps the name that it was given
        if i.tpName.contains '.' then poke (t + ht._ht_tpname) (← peek (t + ty.tp_name))
        let own : M Unit := do if let some m := (← rdDict sysModules).getStr? i.owner then poke (t + ht.ht_module) (← toC m)
        if !i.owner.isEmpty then
          own
          -- a type that a table shows (`_socket.CAPI`) may be made before its module
          if (← peek (t + ht.ht_module)) == 0 then
            let next := (← nativeExec.get)[i.owner]?
            nativeExec.modify (·.insert i.owner do if (← peek (t + ht.ht_module)) == 0 then own
                                                   if let some f := next then f)
    for (g, h) in [(ty.tp_as_async, ht.as_async), (ty.tp_as_number, ht.as_number), (ty.tp_as_sequence, ht.as_sequence),
        (ty.tp_as_mapping, ht.as_mapping), (ty.tp_as_buffer, ht.as_buffer)] do
      if heap || own.any fun n => (slotOff n).1 == g then poke (t + g) (room + h)
    for n in names do
      let (g, o) := match slotOff n with | (0, 0) => (0, 0) | x => x
      if g == 0 && o == 0 then continue
      let q ← slotAt t g o
      if ← pure (q == 0) <||> (· != 0) <$> peek q then continue
      if n == "bf_getbuffer" then poke q (← symAddr "PyLean_getbuffer"); continue
      if n == "bf_releasebuffer" then poke q (← symAddr "PyLean_releasebuffer"); continue
      -- a type outside of the collector may have them too, and a type written in C with this base call them
      if n == "tp_traverse" || n == "tp_clear" then poke q (← symAddr (if n == "tp_clear" then "PyLean_noClear" else "PyLean_noTraverse")); continue
      if n == "tp_hash" then if ((ns.getStr? "__hash__").map (· matches .none)).getD false then
        poke q (← symAddr "PyObject_HashNotImplemented")
        continue
      if n == "tp_getattro" && isCls c objectT then poke q (← symAddr "PyObject_GenericGetAttr"); continue
      if n == "tp_setattro" && isCls c objectT then poke q (← symAddr "PyObject_GenericSetAttr"); continue
      if n == "tp_alloc" && isCls c objectT then poke q (← symAddr "PyType_GenericAlloc"); continue
      if let some f := slotFn n (findIn c) (some c) then
        let g ← mkStub f
        if n == "tp_call" && isCls c typeT then
          typeCallStub.set g
          poke q (← symAddr "PyLean_type_call")
        else poke q g
    if ns.getStr? "__hash__" matches some .none then if (← peek (t + ty.tp_hash)) == 0 then poke (t + ty.tp_hash) (← symAddr "PyObject_HashNotImplemented")
    if b != 0 then
      for m in d.mro.extract 1 d.mro.size do
        let m ← typeC m
        if (← filled.get).contains m then inheritSlots t m else waiting.modify (·.push (t, m))
      inheritStructs t b
      -- the table names them where they are not those of the base
      for o in [ty.tp_traverse, ty.tp_clear] do if (← peek (t + o)) == 0 then poke (t + o) (← peek (b + o))
      inheritNew t
    filled.modify (·.insert t)
    for (u, m) in ← waiting.get do if m == t then
      inheritSlots u t
      inheritNew u
    waiting.modify (·.filter (·.2 != t))
  else
    slotRoom t true
    let nm ← toC (mkText d.name)
    poke (t + ht.ht_name) nm
    poke (t + ht.ht_qualname) (← toC (mkText (if d.qual.isEmpty then d.name else d.qual)))
    if ((← rdDict d.ns).getStr? "__slots__").isSome then poke (t + ht.ht_slots) (← toC (.tuple (d.members.map mkText)))
    if native then
      -- the instances are blocks of the C base, with their dictionary where the base has its own, or in the prefix
      poke (t + ty.tp_flags) ((← flagsOf t) &&& ~~~(fMirror ||| fPayload ||| fAttrs ||| fManagedDict))
      poke (t + ty.tp_dealloc) (← symAddr "PyLean_subtype_dealloc")
      modCls r ({ · with hasDel := true })
    if b != 0 then
      let fl ← flagsOf t
      inheritSpecial t b
      if !native then poke (t + ty.tp_flags) fl
      for m in d.mro.extract 1 d.mro.size do inheritSlots t (← typeC m)
    if native then
      -- it may come from a base that is not the first one
      if (← peek (t + ty.tp_dictoffset)) == 0 - 1 then addFlags t fManagedDict
      nativeFlags t b (d.hasDict || d.hasWeak && (← peek (t + ty.tp_weaklistoffset)) == 0)
      -- as in CPython, for the code that looks at it: the dictionary is not in the block
      if d.hasDict && (← peek (t + ty.tp_dictoffset)) == 0 then
        poke (t + ty.tp_dictoffset) (0 - 1)
        addFlags t fManagedDict
      if d.hasWeak && (← peek (t + ty.tp_weaklistoffset)) == 0 then
        poke (t + ty.tp_weaklistoffset) managedWeak
        addFlags t fManagedWeak
      poke (t + ty.tp_traverse) (← symAddr "PyLean_subtype_traverse")
      poke (t + ty.tp_clear) (← symAddr "PyLean_subtype_clear")
      addFlags t fGc
      poke (t + ty.tp_free) (← symAddr "PyObject_GC_Del")
      poke (t + ty.tp_alloc) (← symAddr "PyType_GenericAlloc")
    for g in slotGroups.get do updateSlot c t g

/-- `update_slot`: an attribute of a class changed, whose type and those of its subclasses must follow; or its bases. -/
partial def changed (c : Value) (name : String) : M Unit := do
  let .cls r := c | return
  if name == "__abstractmethods__" then
    -- `Py_TPFLAGS_IS_ABSTRACT`
    let t ← mirrorGet r.raw
    if t != 0 then
      let fl ← flagsOf t
      poke (t + ty.tp_flags) (if (← rdCls r).abstract then fl ||| 0x100000 else fl &&& ~~~0x100000)
    return
  let d ← rdCls r
  let t ← mirrorGet r.raw
  if name == "__bases__" then
    -- `type_set_bases`: what C reads of the bases, for the subclasses too, then every slot (`update_all_slots`)
    if t != 0 && !d.builtin then
      for (o, v) in [(ty.tp_bases, Value.tuple d.bases), (ty.tp_base, ← baseOf c), (ty.tp_mro, .tuple d.mro)] do
        let old ← peek (t + o)
        poke (t + o) (← toC v)
        decRef? old
      for g in slotGroups.get do updateSlot c t g
    for s in ← subclassesOf r do changed s name
    return
  let gs := slotGroups.get.filter fun g => g.any (·.name == name)
  if gs.isEmpty then return
  if t != 0 && !d.builtin then for g in gs do updateSlot c t g
  for s in ← subclassesOf r do
    if let .cls sr := s then if ((← rdDict (← rdCls sr).ns).getStr? name).isNone then changed s name

/-- Slots of the classes written in Python. -/
def initSlots : M Unit := do
  if (← genericStubs.get).size > 0 then return
  for g in slotGroups.get do
    let n := g[0]!.slot
    if let some f := slotFn n findDyn none then
      let p ← mkStub f
      genericStubs.modify (·.insert n p)
  let stub (n : String) : BaseIO USize := return (← genericStubs.get).getD n 0
  hasStub.set (← stub "sq_contains")
  iterStubs.set (← stub "tp_iter", ← stub "tp_iternext", ← symAddr "_PyObject_NextNotImplemented")

/-- The fields of a built-in base, which C code reads and writes, in an instance of a class with C code. -/
def fillNative (p item : USize) (v : Value) : M Unit := do
  match v with
  | .float x => pokeF (p + Off.float.ob_fval) x
  | .complex a b => pokeF (p + Off.complex.cval) a; pokeF (p + Off.complex.cval + 8) b
  | .int n => if item != 0 then fillInt p n
  | .bytes b => if item != 0 then
    poke (p + Off.bytes.ob_shash) (0 - 1)
    putBytes (p + Off.bytes.ob_sval) b
  | .tuple a => if item != 0 then
    let mut q := p + Off.tuple.ob_item
    for x in a do poke q (← toC x); q := q + 8
  | .str s | .wide s =>
    -- the characters stand in a block of their own, as in `unicode_subtype_new`
    let (kind, n, ascii) := strShape s
    let d ← callRaw (← symAddr "PyObject_Calloc") 1 ((n + 1).toUSize * kind)
    if d == 0 then outOfMemory
    poke (p + Off.ascii.length) n.toUSize
    poke (p + Off.ascii.hash) (0 - 1)
    poke32 (p + Off.ascii.state) (strState kind ascii &&& ~~~32)
    poke (p + Off.uni.data) d
    if ascii then
      putBytes d s.toUTF8
      poke (p + Off.compact.utf8) d
      poke (p + Off.compact.utf8_length) n.toUSize
    else
      putWide d s kind
  | _ => pure ()

/-- An instance of a class with C code in its bases is made by `tp_alloc`; its payload stands before the block. -/
def newNative (c prim : Value) : M (Option Value) := do
  let .cls r := c | return none
  -- known without making the types of classes that have nothing in C
  if !(← inC c r) then return none
  let t ← typeC c
  if !(← isNative t) then return none
  let n := match prim with
    | .int n => max 1 (digitsOf n.natAbs).size
    | .bytes b => b.size
    | .tuple a => a.size
    | _ => 0
  let p ← callC (← peek (t + ty.tp_alloc)) t n.toUSize
  if p == 0 then
    match ← getErr with
    | some e => throw e
    | none => systemError "tp_alloc returned NULL"
  if !(prim matches .unbound) then
    poke (wordAt p) (← ownV prim)
    fillNative p (← peek (t + ty.tp_itemsize)) prim
  let v ← takeC p
  match prim with
  | .list r => listOut (← addNode p r 0) (← rdList r)
  | .dict r => discard <| addNode p r 1 Off.dict.ma_used; poke (p + Off.dict.ma_used) (← rdDict r).live.toUSize
  | .bytearray r => discard <| addNode p r 2
  | .set r => discard <| addNode p r 1 Off.set.used; poke (p + Off.set.used) (← rdSet r).used.toUSize
  | .fset r => poke (p + Off.set.used) (← rdSet r).used.toUSize
  | .weak r =>
    (r.ref WeakData).modify ({ · with selfNative := p })
    fillMore v prim p
  | .opq _ => fillMore v prim p
  | _ => pure ()
  return some v
where
  /-- Has the class, or one of its bases, a type made by C? -/
  inC (c : Value) (r : U) : BaseIO Bool := do
    if (← rdCls r).inC then return true
    let t ← mirrorGet r.raw
    if t != 0 then return ← isNative t
    if (← rdCls r).builtin then return false
    for b in (← rdCls r).mro do
      if !((← b.is c)) then if let .cls br := b then
        let t ← mirrorGet br.raw
        if t != 0 then if ← isNative t then return true
    return false

/-- An error where none can be raised. -/
def ignoring (what : String) (c : Value) (act : M Unit) : BaseIO Unit := do
  if let .error e ← act.toBaseIO then (← unraisableHook.get) e what c

initialize fillType.set fun c t => ignoring "Exception ignored in the type of: " c do
  if (← genericStubs.get).isEmpty then
    initSlots
    classChanged.set (some fun c n => ignoring "Exception ignored in the type of: " c (changed c n))
  fill c t
initialize classSet.set fun v c => do
  let p ← match v with
    | .obj .. => match ← nativeOf v with | 0 => mirrorGet (← keyOf v) | p => pure p
    | .cls r => mirrorGet r.raw
    | _ => return
  -- a sleeping block gets its type when it wakes
  if p == 0 then return
  let old ← tyOf p
  if (← flagsOf old) &&& fMirror != 0 then if ← asleep p then return
  let new ← typeC c
  if new == old || (← flagsOf old) &&& fMirror != (← flagsOf new) &&& fMirror then return
  incRef new
  poke (p + 8) new
  typeBack old
initialize nativeNew.set newNative
initialize nativeSlot.set fun c j v x => do
  let (t, p) := (← typeC c, ← nativeOf v)
  if p == 0 then return none
  let at_ := p + (← peek (t + (← peek ((← tyOf t) + ty.tp_basicsize)) + 40 * j.toUSize + 16))
  let old ← peek at_
  let some x := x | return ← if old == 0 then pure (some .unbound) else some <$> fromC old
  poke at_ (← toC x)
  if old != 0 then between (decRef old)
  return some .none
initialize nativeSet.set fun v name x => do
  let p ← nativeOf v
  if p == 0 then return false
  let f ← peek ((← tyOf p) + ty.tp_setattro)
  if f == 0 || f == (← genericStubs.get).getD "tp_setattro" 0 || f == (← symAddr "PyObject_GenericSetAttr") then return false
  discard <| statusRes (← callV f #[v, mkText name, x])
  return true
initialize nativeItem.set fun v i => do
  let p ← nativeOf v
  if p == 0 then return none
  let s ← peek ((← tyOf p) + ty.tp_as_sequence)
  if s == 0 then return none
  let f ← peek (s + (slotOff "sq_item").2)
  if f == 0 then return none
  return some (← withC v fun p => do result (← callC f p i.toUSize) (return "sq_item"))
initialize nativeIter.set fun v => do
  let p ← nativeOf v
  if p == 0 then return none
  let f ← peek ((← tyOf p) + ty.tp_iter)
  let (stub, _, never) ← iterStubs.get
  if f == 0 || f == stub then return none
  withC v fun p => do
    let r ← callC f p
    -- `PyIter_Check`
    if r != 0 then
      let n ← peek ((← tyOf r) + ty.tp_iternext)
      if n == 0 || n == never then
        let r ← result r
        typeError s!"iter() returned non-iterator of type '{← typeName r}'"
    let r ← result r (return "__iter__")
    return some r
initialize nativeTruth.set fun v => withC v fun p => do
  let r ← inC (directTrue p)
  if r == noWay then return none
  return some ((← intRes (if r == 2 then 1 else r)) != 0)
initialize nativeHas.set fun v x => do
  let p ← nativeOf v
  if p == 0 then return none
  let s ← peek ((← tyOf p) + ty.tp_as_sequence)
  if s == 0 then return none
  let f ← peek (s + (slotOff "sq_contains").2)
  if f == 0 || f == (← hasStub.get) then return none
  withC v fun p => withC x fun q => do return some ((← intRes (← callC f p q)) != 0)
initialize nativeNext.set fun v keep => do
  let p ← nativeOf v
  if p == 0 then return none
  let f ← peek ((← tyOf p) + ty.tp_iternext)
  let (_, stub, never) ← iterStubs.get
  if f == 0 || f == stub then return none
  if f == never then typeError s!"'{← typeName v}' object is not an iterator"
  withC v fun p => do
    let r ← callC f p
    if r != 0 then return some (← result r (return "__next__"))
    -- the end: nothing is set, or a `StopIteration`, whose value nobody asks for unless `keep`
    let at_ := (← tstate.get) + Off.ts.current_exception
    let e ← peek at_
    if e == 0 then return some .unbound
    if keep then check
    if (← tyOf e) == (← typeC (excT "StopIteration")) then
      poke at_ 0
      decRef e
      return some .unbound
    let some e ← getErr | return some .unbound
    if ← isExc e "StopIteration" then return some .unbound else throw e
initialize nativeAttr.set fun name c => do
  let .cls r := c | return none
  -- the table of CPython's classes, or the type to make for a class with C code in its bases
  if ← asking.get then return none
  let d ← rdCls r
  if d.builtin then
    if let some i := (typeInfos.get)[d.module ++ "." ++ (if d.qual.isEmpty then d.name else d.qual)]? then
      match name with
      | "__flags__" => return some (.int i.flags)
      | "__basicsize__" => return some (.int i.basic)
      | "__itemsize__" => return some (.int i.item)
      | "__dictoffset__" => return some (.int i.dict)
      | "__weakrefoffset__" => return some (.int i.weak)
      | _ => return none
  let mut t ← mirrorGet r.raw
  if t == 0 then
    if d.builtin || !name.startsWith "__" || !(← newNative.inC c r) then return none
    t ← typeC c
  -- a type that is being made says nothing yet
  if (← flagsOf t) == 0 then return none
  let num (o : USize) : M (Option Value) := return some (.int (toI (← peek (t + o))))
  if !(← isNative t) then
    -- the instances of a metaclass are types, with more fields if it is written in C
    if d.native && name == "__flags__" then return some (.int ((← flagsOf t) &&& 0xFFFFFFFF).toNat)
    if d.native && name == "__basicsize__" then return ← num ty.tp_basicsize
    if d.native && name == "__itemsize__" then return ← num ty.tp_itemsize
    if !(d.native && name == "__text_signature__") then return none
  match name with
  | "__flags__" => return some (.int ((← flagsOf t) &&& 0xFFFFFFFF).toNat)
  | "__basicsize__" => num ty.tp_basicsize
  | "__itemsize__" => num ty.tp_itemsize
  | "__dictoffset__" => num ty.tp_dictoffset
  | "__weakrefoffset__" => num ty.tp_weaklistoffset
  | "no tp_new" => return if (← flagsOf t) &&& fNoNew != 0 || (← peek (t + ty.tp_new)) == 0 then some .none else none
  | "own tp_dealloc" =>
    let f ← peek (t + ty.tp_dealloc)
    let b ← peek (t + ty.tp_base)
    if f == (← symAddr "PyLean_subtype_dealloc") then return none
    let above ← if b == 0 then pure 0 else peek (b + ty.tp_dealloc)
    return if f == above then none else some .none
  | "sq_item" =>
    let s ← peek (t + ty.tp_as_sequence)
    if s == 0 then return none
    return if (← peek (s + (slotOff "sq_item").2)) == 0 then none else some .none
  | _ =>
    let doc ← peek (t + ty.tp_doc)
    if doc == 0 then return some .none
    return some (splitDoc (((← tyName t).splitOn ".").getLast!) (← cstr doc)).2

end LeanPython.VM.Capi
