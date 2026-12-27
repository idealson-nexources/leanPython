/- C API: functions of C code, modules and their loading (`Objects/moduleobject.c`, `Python/modsupport.c`, `Python/import.c`, `Python/importdl.c`).

`md_def` and `md_state` stand in the block of the module, which is kept for ever once they are set. -/
import LeanPython.VM.Capi.Mem
import LeanPython.VM.Lib.Marshal
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32)

-- ============================================================
-- Functions written in C
-- ============================================================

/-- Calling conventions (`METH_...`). -/
def mVarargs : Nat := 1
def mKeywords : Nat := 2
def mNoargs : Nat := 4
def mO : Nat := 8
def mClass : Nat := 0x10
def mStatic : Nat := 0x20
def mCoexist : Nat := 0x40
def mFastcall : Nat := 0x80
def mMethod : Nat := 0x200

/-- Write the references to values at an address, for C. -/
partial def refsTo (q : USize) (vs : Array Value) (i : Nat) : BaseIO Unit := do
  if h : i < vs.size then
    poke q (← toC vs[i])
    refsTo (q + 8) vs (i + 1)
/-- Release `n` references that stand one after the other. -/
partial def dropRefs (q n : USize) : BaseIO Unit := do
  if n != 0 then
    decRef (← peek q)
    dropRefs (q + 8) (n - 1)
/-- Room for a few words that live as long as a call. -/
@[extern c inline "({ extern void* malloc(size_t); extern size_t lp_calloc(size_t); size_t p_ = (size_t)malloc(#1); p_ ? p_ : lp_calloc(#1); })"] private opaque wordsPrim (n : USize) : BaseIO USize
/-- Call C code with a tuple of the values after the first `skip`. The caller of a function has its arguments too: C code that may change an object that
nobody else has (`PySet_Add` of a frozenset, `PyTuple_SetItem`) counts those references, which stand after the items, where the tuple ends for C. The value
of the tuple is read if someone asks for it. -/
@[inline] def withTuple (vs : Array Value) (skip : Nat) (act : USize → M USize) : M USize := .of do
  let t ← tupleOut vs skip
  let r ← (act t).run
  if vs.size > skip then
    let n := (vs.size - skip).toUSize
    dropRefs (t + Off.tuple.ob_item + n * 8) n
  decRef t
  return r
where
  tupleOut (vs : Array Value) (skip : Nat) : BaseIO USize := do
    if vs.size ≤ skip then return ← toC (.tuple #[])
    let n := (vs.size - skip).toUSize
    let t ← quickNew (← tupleTy) (Off.tuple.ob_item + n * 16)
    poke (t + Off.var.ob_size) n
    refsTo (t + Off.tuple.ob_item) vs skip
    copyRefs (t + Off.tuple.ob_item + n * 8) (t + Off.tuple.ob_item) n
    return t

/-- Call a C function of a `PyMethodDef`: `self` is a borrowed reference (or 0), `cls` the defining class for `METH_METHOD`, `full` its name in messages.
The first `skip` of the arguments are not for the function. -/
def callDef (f : USize) (flags : Nat) (full : BaseIO String) (self cls : USize) (args : Array Value) (kw : Kw) (skip : Nat := 0) : M Value := .of do
  let given := args.size - skip
  let conv := flags.toUSize &&& 0x28F
  let short : BaseIO String := return s!"<built-in function {((← full).splitOn ".").getLast!}>"
  if kw.isEmpty then
    if conv == 4 && given == 0 then
      let r ← (callC f self 0).run
      if h : r.isErr then return r.fail h else return ← (result (r.get h) short).run
    if h : conv == 8 ∧ args.size = skip + 1 then
      let p ← toC (args[skip]'(by omega))
      let r ← (callC f self p).run
      decRef p
      if h : r.isErr then return r.fail h else return ← (result (r.get h) short).run
    if conv == 0x80 || conv == 0x82 then
      let n := given.toUSize
      -- one more word before the arguments, which the callee may use (`PY_VECTORCALL_ARGUMENTS_OFFSET`)
      let a ← wordsPrim ((n + 1) * 8)
      poke a 0
      refsTo (a + 8) args skip
      let r ← (callC f self (a + 8) n 0).run
      dropRefs (a + 8) n
      cfree a
      if h : r.isErr then return r.fail h else return ← (result (r.get h) short).run
    if conv == 1 || conv == 3 then
      let r ← (withTuple args skip fun t => callC f self t 0).run
      if h : r.isErr then return r.fail h else return ← (result (r.get h) short).run
  (other conv short given).run
where
  other (conv : USize) (short : BaseIO String) (given : Nat) : M Value := do
    let bare : BaseIO String := return ((← full).splitOn ".").getLast!
    let conv := conv.toNat
    if conv &&& mKeywords == 0 && !kw.isEmpty then typeError s!"{← if conv == mVarargs then bare else full}() takes no keyword arguments"
    if conv == mNoargs then typeError s!"{← full}() takes no arguments ({given} given)"
    if conv == mO then typeError s!"{← full}() takes exactly one argument ({given} given)"
    if conv == mVarargs ||| mKeywords then
      let k ← toC (← mkDict (← dictOfKw kw))
      let r ← withTuple args skip fun t => callC f self t k
      decRef k
      result r short
    else if conv &&& mFastcall != 0 && conv &&& mVarargs == 0 then
      let n := given.toUSize
      let a ← wordsPrim ((n + kw.usize + 1) * 8)
      poke a 0
      refsTo (a + 8) args skip
      refsTo (a + 8 + n * 8) (kw.map (·.2)) 0
      let names ← namesC kw
      let r ← if conv &&& mMethod != 0 then callC f self cls (a + 8) n names
        else callC f self (a + 8) n names
      dropRefs (a + 8) (n + kw.usize)
      decRef? names
      cfree a
      result r short
    else raise "SystemError" s!"{← full}() method: bad call flags"

/-- A `PyMethodDef`: name, function, flags, documentation (0 if none). -/
structure MethodDef where
  /-- Its address. -/
  addr : USize
  name : String
  fn : USize
  flags : Nat
  doc : USize
def readDef (p : USize) : BaseIO MethodDef := do
  return { addr := p, name := ← cstr (← peek p), fn := ← peek (p + 8), flags := (← peek32 (p + 16)).toNat, doc := ← peek (p + 24) }
/-- The function that the definition holds at the time of a call: C code may put another one there. -/
@[inline] def MethodDef.now (d : MethodDef) : BaseIO USize := peek (d.addr + 8)
/-- Function of a module, or bound to some object. -/
def cfunction (d : MethodDef) (self : Value) (module : Option String) : M Value := do
  let (doc, sig) ← if d.doc == 0 then pure (Value.none, Value.none) else pure (splitDoc d.name (← cstr d.doc))
  let full : BaseIO String := return match module with | some m => m ++ "." ++ d.name | none => d.name
  let fn : Fn := fun a kw => do
    let s ← if self matches .unbound then pure 0 else toC self
    let r ← (callDef (← d.now) d.flags full s 0 a kw).toBaseIO
    decRef? s
    match r with
    | .ok v => return v
    | .error e => throw e
  return .bi d.name 0 (← mkU ({ fn, owner := match module with | some m => mkText m | none => .none, doc, sig, self, cdef := d.addr } : NFn))

/-- Every `PyMethodDef` of a table. -/
partial def eachDef (p : USize) (f : MethodDef → M Unit) : M Unit := do
  if p != 0 then if (← peek p) != 0 then
    f (← readDef p)
    eachDef (p + mlSize) f

-- ============================================================
-- Modules
-- ============================================================

def modDefAt : USize := 24
def modStateAt : USize := 32
/-- Name with its package of the module that is being loaded, for `PyModule_Create`. -/
initialize pkgContext : Cell (ByThread String) ← mkCell #[]
/-- Number of definitions seen (`m_index`), modules known to `PyState_FindModule`. -/
initialize defCount : Cell USize ← mkCell 0
initialize stateMods : Cell (Std.HashMap USize USize) ← mkCell {}
initialize perInterp stateMods {}
/-- Modules made in one step, by name and file: address of the definition. -/
initialize single : Cell (Std.HashMap (String × String) USize) ← mkCell {}

/-- The namespace of a module, from its reference. -/
def modOf? (p : USize) : M (Option U) := do
  if p == 0 then return none
  match (← fromC p).prim with | .module d => return some d | _ => return none
def modOf (p : USize) : M U := do match ← modOf? p with | some d => return d | none => badArgument
def modName (d : U) : M String := do
  match ((← rdDict d).getStr? "__name__").map Value.prim with
  | some (.str s) | some (.wide s) => return s
  | _ => raise "SystemError" "nameless module"

@[export PyModuleDef_Init] def moduleDefInit (d : USize) : BaseIO USize := do
  if (← peek (d + Off.mdef.m_index)) == 0 then
    let n := (← defCount.get) + 1
    defCount.set n
    poke d 1
    poke (d + 8) (← symAddr "PyModuleDef_Type")
    poke (d + Off.mdef.m_index) n
  return d

/-- Fresh module, without the `__file__` it will have. -/
def freshModule (name : Value) : M Value := do
  mkModule (← mkU (Dict.ofStrs [("__name__", name), ("__doc__", .none), ("__package__", .none), ("__loader__", .none), ("__spec__", .none)]))
@[export PyModule_NewObject] def moduleNewObject (name : USize) : BaseIO USize := obj do freshModule (← fromC name)
@[export PyModule_New] def moduleNew (name : USize) : BaseIO USize := obj do freshModule (← utf8At name)

/-- Keep the definition and the state in the block of a module. -/
def bindDef (p d state : USize) : BaseIO Unit := do
  if (← peek (p + modDefAt)) == 0 then incRef p
  poke (p + modDefAt) d
  poke (p + modStateAt) state

def moduleFunction (m : Value) (name : String) (x : MethodDef) : M Unit := do
  if x.flags &&& (mClass ||| mStatic) != 0 then valueError "module functions cannot set METH_CLASS or METH_STATIC"
  setattr m x.name (← cfunction x m (some name))
def setDoc (m : Value) (doc : USize) : M Unit := do setattr m "__doc__" (← utf8At doc)

@[export PyModule_AddFunctions] def moduleAddFunctions (p defs : USize) : BaseIO USize := int0 do
  let name ← modName (← modOf p)
  eachDef defs (moduleFunction (← fromC p) name)
@[export PyModule_SetDocString] def moduleSetDoc (p doc : USize) : BaseIO USize := int0 do setDoc (← fromC p) doc

def checkApi (name : String) (version : UInt32) : M Unit := do
  if version != 1013 && version != 3 then
    let n := cut name 100
    discard <| call (← getattr (← importModule "warnings") "warn")
      #[mkText s!"Python C API version mismatch for module {n}: This Python has API version 1013, module {n} has version {version}.", excT "RuntimeWarning"]

@[export PyModule_Create2] def moduleCreate (d : USize) (version : UInt32) : BaseIO USize := api 0 do
  discard <| moduleDefInit d
  let mut name ← cstr (← peek (d + Off.mdef.m_name))
  checkApi name version
  if (← peek (d + Off.mdef.m_slots)) != 0 then raise "SystemError" s!"module {name}: PyModule_Create is incompatible with m_slots"
  let ctx := (← mine pkgContext).getD ""
  if ctx.endsWith ("." ++ name) then
    setMine pkgContext none
    name := ctx
  let m ← freshModule (mkText name)
  let size := Ffi.toI (← peek (d + Off.mdef.m_size))
  eachDef (← peek (d + Off.mdef.m_methods)) (moduleFunction m name)
  let doc ← peek (d + Off.mdef.m_doc)
  if doc != 0 then setDoc m doc
  let p ← toC m
  bindDef p d (← if size > 0 then calloc size.toNat.toUSize else pure 0)
  return p

/-- Slots of a definition: identifier, value. -/
partial def slots (d : USize) : BaseIO (Array (Int × USize)) := do go (← peek (d + Off.mdef.m_slots)) #[]
where
  go (p : USize) (a : Array (Int × USize)) : BaseIO (Array (Int × USize)) := do
    if p == 0 then return a
    let id := (← peek32 p).toInt32.toInt
    if id == 0 then return a
    go (p + 16) (a.push (id, ← peek (p + 8)))

/-- Is an extension that several interpreters cannot use refused here (`_PyImport_CheckSubinterpIncompatibleExtensionAllowed`)? -/
def checkShared (name : String) : M Unit := do
  let i ← curInterp.get
  if i.id != 0 && (i.override > 0 || (i.override == 0 && i.flags &&& 0x100 != 0)) then
    raise "ImportError" s!"module {name} does not support loading in subinterpreters"
/-- `PyModule_FromDefAndSpec2`; new reference. -/
def fromDef (d : USize) (spec : Value) (version : UInt32) : M USize := do
  discard <| moduleDefInit d
  let nameV ← getattr spec "name"
  let some name := nameV.prim.text? | badArgument
  checkApi name version
  let size := Ffi.toI (← peek (d + Off.mdef.m_size))
  if size < 0 then raise "SystemError" s!"module {name}: m_size may not be negative for multi-phase initialization"
  let mut create := none
  let mut exec := false
  let mut multi := false
  for (id, v) in ← slots d do
    if id == 1 then
      if create.isSome then raise "SystemError" s!"module {name} has multiple create slots"
      create := some v
    else if id == 2 then exec := true
    else if id == 3 then
      if multi then raise "SystemError" s!"module {name} has more than one 'multiple interpreters' slots"
      multi := true
      if v == 0 || (v == 1 && (← curInterp.get).ownGil) then checkShared name
    else raise "SystemError" s!"module {name} uses unknown slot ID {id}"
  if !multi && (← curInterp.get).ownGil then checkShared name
  let p ← match create with
    | none => toC (← freshModule nameV)
    | some f => do
      let s ← toC spec
      let p ← callC f s d
      decRef s
      if let some e ← getErr then
        if p == 0 then throw e
        raiseFrom "SystemError" s!"creation of module {name} raised unreported exception" e
      if p == 0 then raise "SystemError" s!"creation of module {name} failed without setting an exception"
      pure p
  let m ← fromC p
  if m.prim matches .module _ then bindDef p d 0
  else
    let more ← #[Off.mdef.m_traverse, Off.mdef.m_clear, Off.mdef.m_free].anyM fun o => (return (← peek (d + o)) != 0 : BaseIO Bool)
    if size > 0 || more then raise "SystemError" s!"module {name} is not a module object, but requests module state"
    if exec then raise "SystemError" s!"module {name} specifies execution slots, but did not create a ModuleType instance"
  eachDef (← peek (d + Off.mdef.m_methods)) (moduleFunction m name)
  let doc ← peek (d + Off.mdef.m_doc)
  if doc != 0 then setDoc m doc
  return p
@[export PyModule_FromDefAndSpec2] def moduleFromDef (d spec : USize) (version : UInt32) : BaseIO USize := api 0 do fromDef d (← fromC spec) version

/-- `PyModule_ExecDef` -/
def execDef (p d : USize) : M Unit := do
  let name ← modName (← modOf p)
  let size := Ffi.toI (← peek (d + Off.mdef.m_size))
  if size ≥ 0 && (← peek (p + modStateAt)) == 0 then  -- read anyway: `p` is a module
    -- its address also tells that the module was initialized
    poke (p + modStateAt) (← calloc (max size.toNat 1).toUSize)
  for (id, v) in ← slots d do
    if id == 2 then
      let r ← callC v p
      let e ← getErr
      if r.toUInt32 != 0 then
        match e with
        | some e => throw e
        | none => raise "SystemError" s!"execution of module {name} failed without setting an exception"
      if let some e := e then raiseFrom "SystemError" s!"execution of module {name} raised unreported exception" e
    else if id != 1 && id != 3 then raise "SystemError" s!"module {name} initialized with unknown slot {id}"
@[export PyModule_ExecDef] def moduleExecDef (p d : USize) : BaseIO USize := int0 (execDef p d)

@[export PyModule_GetDict] def moduleGetDict (p : USize) : BaseIO USize := api 0 do
  match ← modOf? p with
  | some d => lend p 0 (.dict d)
  | none => badCall
@[export PyModule_GetNameObject] def moduleGetNameObject (p : USize) : BaseIO USize := obj do return mkText (← modName (← modOf p))
/-- Lend the UTF-8 form of a text that `p` keeps. -/
def lendUtf8 (p : USize) (tag : UInt64) (s : String) : M USize := do return (← asUtf8 (← lend p tag (mkText s))).1
@[export PyModule_GetName] def moduleGetName (p : USize) : BaseIO USize := api 0 do lendUtf8 p 1 (← modName (← modOf p))
def modFile (p : USize) : M String := do
  match ((← rdDict (← modOf p)).getStr? "__file__").map Value.prim with
  | some (.str s) | some (.wide s) => return s
  | _ => raise "SystemError" "module filename missing"
@[export PyModule_GetFilenameObject] def moduleGetFileObject (p : USize) : BaseIO USize := obj do return mkText (← modFile p)
@[export PyModule_GetFilename] def moduleGetFile (p : USize) : BaseIO USize := api 0 do lendUtf8 p 2 (← modFile p)
/-- Is it a module? without making its value when its type says so. -/
def isModule (p : USize) : BaseIO Bool := do
  if p == 0 then return false
  if (← tyOf p) == (← symAddr "PyModule_Type") then return true
  match ← (fromC p).toBaseIO with
  | .ok v => return (v.prim matches .module _)
  | .error _ => return false
@[export PyModule_GetDef] def moduleGetDef (p : USize) : BaseIO USize := leaf 0 do if ← isModule p then peek (p + modDefAt) else badArgument
@[export PyModule_GetState] def moduleGetState (p : USize) : BaseIO USize := leaf 0 do if ← isModule p then peek (p + modStateAt) else badArgument

def addObject (what : String) (p name v : USize) : M Unit := do
  let some d ← modOf? p | typeError s!"{what}() first argument must be a module"
  if v == 0 then
    if let some e ← getErr then throw e
    raise "SystemError" s!"{what}() must be called with an exception raised if value is NULL"
  let x ← fromC v
  let some n := (← utf8At name).text? | badCall
  putStr d n x
@[export PyModule_AddObjectRef] def moduleAddObjectRef (p name v : USize) : BaseIO USize := int0 (addObject "PyModule_AddObjectRef" p name v)
@[export PyModule_AddObject] def moduleAddObject (p name v : USize) : BaseIO USize := do
  let r ← moduleAddObjectRef p name v
  -- the module owns it: C code goes on using the block, which stays
  if r == 0 then if (← flagsOf (← tyOf v)) &&& fMirror == 0 then decRef v
  return r
@[export PyLean_PyModule_Add] def moduleAdd (p name v : USize) : BaseIO USize := do
  let r ← moduleAddObjectRef p name v
  decRef? v
  return r
@[export PyModule_AddIntConstant] def moduleAddInt (p name n : USize) : BaseIO USize := do moduleAdd p name (← toC (.int (Ffi.toI n)))
@[export PyModule_AddStringConstant] def moduleAddString (p name s : USize) : BaseIO USize := int0 do
  let v ← toC (← utf8At s)
  try addObject "PyModule_AddObjectRef" p name v finally decRef v
@[export PyModule_AddType] def moduleAddType (p ty : USize) : BaseIO USize := int0 do
  let some ready ← Ffi.sym? "PyType_Ready" | raise "NotImplementedError" "PyType_Ready is not available"
  discard <| status (← callC ready ty)
  let name ← cdup (((← cstr (← peek (ty + Off.ty.tp_name))).splitOn ".").getLast!)
  try addObject "PyModule_AddObjectRef" p name ty finally cfree name

@[export PyState_FindModule] def stateFind (d : USize) : BaseIO USize := do
  if (← peek (d + Off.mdef.m_slots)) != 0 then return 0
  return (← stateMods.get)[← peek (d + Off.mdef.m_index)]?.getD 0
def stateSet (p d : USize) : BaseIO Unit := do
  let i ← peek (d + Off.mdef.m_index)
  let old := (← stateMods.get)[i]?.getD 0
  incRef p
  stateMods.modify (·.insert i p)
  decRef? old
@[export PyState_AddModule] def stateAdd (p d : USize) : BaseIO USize := int0 do
  if d == 0 then raise "SystemError" "module definition is NULL"
  if (← peek (d + Off.mdef.m_slots)) != 0 then raise "SystemError" "PyState_AddModule called on module with slots"
  stateSet p d
@[export PyState_RemoveModule] def stateRemove (d : USize) : BaseIO USize := int0 do
  if (← peek (d + Off.mdef.m_slots)) != 0 then raise "SystemError" "PyState_RemoveModule called on module with slots"
  let i ← peek (d + Off.mdef.m_index)
  let some p := (← stateMods.get)[i]? | raise "SystemError" "module index out of bounds"
  stateMods.modify (·.erase i)
  decRef p

-- ============================================================
-- Loading
-- ============================================================

def importError {α : Type} (msg name path : String) : M α := do
  throw (← mkExcF (excT "ImportError") #[mkText msg] (Dict.ofStrs [("msg", mkText msg), ("name", mkText name), ("path", mkText path)]))

/-- What the end of the loading of a module made in one step does (`_PyImport_FixupExtensionObject`). -/
def fixup (p d : USize) (name file : String) : M Unit := do
  let m ← fromC p
  modDict sysModules (·.setStr name m)
  stateSet p d
  if Ffi.toI (← peek (d + Off.mdef.m_size)) == -1 then
    if let .module u := m.prim then
      let old ← peek (d + Off.mdef.m_copy)
      poke (d + Off.mdef.m_copy) (← toC (← mkDict (← rdDict u)))
      decRef? old
  single.modify (·.insert (name, file) d)

/-- Address of the entry point of a library, or 0. -/
def entry (name file hook : String) : M USize := do
  let path := if file.contains '/' then file else "./" ++ file
  -- found before, since looking for a function forgets the last error
  for f in ["dlerror", "dlsym"] do discard <| Ffi.sym? f
  let h ← Ffi.c "dlopen" #[.b ((path.toUTF8.push 0)), .i (← dlFlags.get)]
  if h == 0 then
    let e ← Ffi.c "dlerror"
    let msg ← if e == 0 then pure "unknown dlopen() error" else cstr (Ffi.usz e)
    importError msg name file
  let f := Ffi.usz (← Ffi.c "dlsym" #[.i h, .b ((hook.toUTF8.push 0))])
  if f != 0 then findStatics f
  return f

/-- Make a module with its entry point (`_PyImport_LoadDynamicModuleWithSpec`); new reference. -/
def loadDynamic (spec : Value) (name file : String) (known : Option USize) : M USize := do
  let last : String := (name.splitOn ".").getLast!
  let ascii := last.toList.all fun c => c.toNat < 128
  let enc ← if ascii then pure last else match ← callMeth (mkText last) "encode" #[.lit "punycode"] with
    | .bytes b => pure (Ffi.fsDecode b)
    | _ => badCall
  let hook := (if ascii then "PyInit" else "PyInitU") ++ "_" ++ enc.replace "-" "_"
  let f ← match known with
    | some f => pure f
    | none => do
      audit "import" #[mkText name, mkText file, .none, .none, .none]
      entry name file hook
  if f == 0 then importError s!"dynamic module does not define module export function ({hook})" name file
  let saved ← mine pkgContext
  setMine pkgContext (some name)
  let p ← callC f
  setMine pkgContext saved
  let err ← getErr
  if p == 0 then
    match err with
    | some e => throw e
    | none => raise "SystemError" s!"initialization of {enc} failed without raising an exception"
  if let some e := err then raiseFrom "SystemError" s!"initialization of {enc} raised unreported exception" e
  let ty ← tyOf p
  if ty == 0 then raise "SystemError" s!"init function of {enc} returned uninitialized object"
  if ty == (← symAddr "PyModuleDef_Type") then return ← fromDef p spec 1013
  let d ← if ← isModule p then peek (p + modDefAt) else pure 0
  if d == 0 then raise "SystemError" s!"initialization of {enc} did not return an extension module"
  poke (d + Off.mdef.m_init) f
  if known.isNone || file != name then checkShared name
  if let .module u := (← fromC p).prim then modDict u (·.setStr "__file__" (mkText file))
  fixup p d name file
  return p

initialize createDynamic.set fun spec name file => do
  start
  let some d := (← single.get)[(name, file)]? | do
    let m ← takeC (← loadDynamic spec name file none)
    settleTypes
    return m
  checkShared name
  if Ffi.toI (← peek (d + Off.mdef.m_size)) != -1 then
    return ← takeC (← loadDynamic spec name file (some (← peek (d + Off.mdef.m_init))))
  -- the module cannot be made twice: a new one gets what the first had, unless that went with an interpreter
  if (← peek (d + Off.mdef.m_copy)) == 0 then return ← takeC (← loadDynamic spec name file none)
  let m ← match (← rdDict sysModules).getStr? name with
    | some m => pure m
    | none => freshModule (mkText name)
  let copy ← peek (d + Off.mdef.m_copy)
  if copy != 0 then if let (.dict c, .module u) := ((← fromC copy).prim, m.prim) then
    for (k, v) in (← rdDict c).items do dictSetR u k v
  modDict sysModules (·.setStr name m)
  -- it has no definition of its own (`PyModule_GetDef`), as in CPython
  let p ← toC m
  stateSet p d
  decRef p
  return m
initialize execDynamic.set fun m => do
  if !(← started.get) || !(m.prim matches .module _) then return 0
  let p ← toC m
  try
    let d ← peek (p + modDefAt)
    -- a state tells that it was done already
    if d != 0 then if (← peek (p + modStateAt)) == 0 && (← peek (d + Off.mdef.m_slots)) != 0 then execDef p d  -- read anyway: both are there
  finally
    decRef p
    settleTypes
  return 0

/-- That of `PyState_AddModule` that multi-phase initialization may not use. -/
@[export PyLean_PyState_AddModule] def stateAddFor (_t p d : USize) : BaseIO USize := int0 do
  if d == 0 then raise "SystemError" "module definition is NULL"
  if (← peek (d + Off.mdef.m_slots)) != 0 then raise "SystemError" "PyState_AddModule called on module with slots"
  stateSet p d

underscored moduleNames "_PyModule_Add _PyState_AddModule"

end LeanPython.VM.Capi
