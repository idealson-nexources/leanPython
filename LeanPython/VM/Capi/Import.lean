/- C API: imports (`Python/import.c`) and `marshal` (`Python/marshal.c`). -/
import LeanPython.VM.Capi.Module
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek)

initialize modulesP : Cell USize ← mkCell 0
/-- Borrowed reference to a module of `sys.modules`, kept by the mirror of the dict. -/
def lendModule (name : String) (v : Value) : M USize := do
  let d ← modulesDict
  lend d (hashStr name) v
where
  modulesDict : M USize := do
    let old ← modulesP.get
    if old != 0 then return old
    let p ← toC (.dict sysModules)
    modulesP.set p
    return p

@[export PyImport_GetModuleDict] def importModuleDict : BaseIO USize := api 0 lendModule.modulesDict
def addModule (name : Value) : M Value := do
  if let some m ← dictGet? (← rdDict sysModules) name then if (isCls (← typeOfM m) moduleT) || (m.prim matches .module _) then return m
  let m ← freshModule name
  dictSetR sysModules name m
  return m
@[export PyImport_AddModuleObject] def importAddObject (name : USize) : BaseIO USize := api 0 do
  let n ← fromC name
  lendModule (← match n.prim with | .str s | .wide s => pure s | _ => reprV n) (← addModule n)
@[export PyImport_AddModule] def importAdd (name : USize) : BaseIO USize := api 0 do
  let some n := (← utf8At name).text? | badCall
  lendModule n (← addModule (mkText n))
@[export PyImport_GetModule] def importGet (name : USize) : BaseIO USize := api 0 do
  match ← dictGet? (← rdDict sysModules) (← fromC name) with
  | some .none | none => return 0
  | some m => toC m

/-- `PyImport_Import`: through `__import__`, then the module itself. -/
def importC (name : Value) : M Value := do
  let some f := (← rdDict builtinsD).getStr? "__import__" | raise "ImportError" "__import__ not found"
  let g ← mkDict .empty
  discard <| call f #[name, g, g, ← mkList #[], .int 0]
  match ← dictGet? (← rdDict sysModules) name with
  | some m => return m
  | none => keyError name
@[export PyImport_Import] def importImport (name : USize) : BaseIO USize := obj do importC (← fromC name)
@[export PyImport_ImportModule] def importName (name : USize) : BaseIO USize := obj do importC (← utf8At name)
@[export PyImport_ImportModuleNoBlock] def importNoBlock (name : USize) : BaseIO USize := importName name
@[export PyImport_ImportModuleLevelObject] def importLevel (name globals locals fromlist : USize) (level : UInt32) : BaseIO USize := obj do
  if name == 0 then valueError "Empty module name"
  let some f := (← rdDict builtinsD).getStr? "__import__" | raise "ImportError" "__import__ not found"
  let opt (p : USize) : M Value := if p == 0 then pure .none else fromC p
  call f #[← fromC name, ← opt globals, ← opt locals, ← opt fromlist, .int level.toInt32.toInt]
@[export PyImport_ImportModuleLevel] def importLevelName (name globals locals fromlist : USize) (level : UInt32) : BaseIO USize := do
  let n ← obj (utf8At name)
  if n == 0 then return 0
  let r ← importLevel n globals locals fromlist level
  decRef n
  return r
@[export PyImport_ReloadModule] def importReload (m : USize) : BaseIO USize := obj do
  callMeth (← importModule "importlib") "reload" #[← fromC m]
@[export PyLean_PyImport_GetModuleAttr] def importAttr (m a : USize) : BaseIO USize := obj do
  let some a := ((← fromC a).prim).text? | badArgument
  getattr (← importC (← fromC m)) a
@[export PyLean_PyImport_GetModuleAttrString] def importAttrName (m a : USize) : BaseIO USize := obj do
  getattr (← importC (← utf8At m)) (← cstr a)

/-- `PyImport_ExecCodeModuleObject` -/
def execCode (name : String) (co path cpath : Value) : M Value := do
  let .module d := (← addModule (mkText name)).prim | raise "TypeError" s!"{strRepr name} is not a module"
  if ((← rdDict d).getStr? "__builtins__").isNone then modDict d (·.setStr "__builtins__" (.dict builtinsD))
  let path ← if path matches .none then getattr co "co_filename" else pure path
  discard <| callMeth (← importModule "_frozen_importlib_external") "_fix_up_module" #[.dict d, mkText name, path, cpath]
  try discard <| call (← getattr (.module builtinsD) "exec") #[co, .dict d]
  catch e =>
    modDict sysModules (·.eraseStr name)
    throw e
  match (← rdDict sysModules).getStr? name with
  | some m => return m
  | none => raise "ImportError" s!"Loaded module {strRepr name} not found in sys.modules"
/-- A name given in UTF-8, or `UnicodeDecodeError`. -/
private def nameAt (p : USize) : M String := do
  let some s := (← utf8At p).text? | badCall
  return s
private def optName (p : USize) : BaseIO Value := if p == 0 then pure .none else return mkText (← cstr p)
@[export PyImport_ExecCodeModule] def importExec (name co : USize) : BaseIO USize := obj do execCode (← nameAt name) (← fromC co) .none .none
@[export PyImport_ExecCodeModuleEx] def importExecEx (name co path : USize) : BaseIO USize := obj do
  execCode (← nameAt name) (← fromC co) (← optName path) .none
@[export PyImport_ExecCodeModuleWithPathnames] def importExecPaths (name co path cpath : USize) : BaseIO USize := obj do
  let c ← optName cpath
  let mut p ← optName path
  if (p matches .none) && !(c matches .none) then
    p ← try callMeth (← importModule "_frozen_importlib_external") "_get_sourcefile" #[c] catch _ => pure .none
  execCode (← nameAt name) (← fromC co) p c
@[export PyImport_ExecCodeModuleObject] def importExecObject (name co path cpath : USize) : BaseIO USize := obj do
  let some n := ((← fromC name).prim).text? | badArgument
  let opt (p : USize) : M Value := if p == 0 then pure .none else fromC p
  execCode n (← fromC co) (← opt path) (← opt cpath)
@[export PyImport_GetImporter] def importImporter (path : USize) : BaseIO USize := obj do
  callMeth (← importModule "pkgutil") "get_importer" #[← fromC path]
@[export PyImport_GetMagicNumber] def importMagic : BaseIO USize := return 0x0A0D0DCB
initialize magicTag : USize ← cdup "leanpython-312-3"
@[export PyImport_GetMagicTag] def importMagicTag : BaseIO USize := return magicTag
/-- Module of the table that `PyImport_FrozenModules` points to: its code, and is it a package? -/
def frozenOf (name : String) : BaseIO (Option (ByteArray × Bool)) := do
  -- { const char *name; const unsigned char *code; int size; int is_package; PyObject *(*get_code)(void) }
  let mut p ← peek (← symAddr "PyImport_FrozenModules")
  if p == 0 then return none
  repeat
    let q ← peek p
    if q == 0 then return none
    let code ← peek (p + 8)
    if code != 0 then if (← cstr q) == name then
      return some (← Ffi.memRead code (← Ffi.peek32 (p + 16)).toNat, (← Ffi.peek32 (p + 20)) != 0)
    p := p + 32
  return none
@[export PyImport_ImportFrozenModuleObject] def importFrozen (name : USize) : BaseIO USize := api (0 - 1) do
  if name == 0 then return 0
  let n ← fromC name
  let some s := n.prim.text? | return 0
  if let some (code, isPkg) ← frozenOf s then
    let c ← callMeth (← importModule "marshal") "loads" #[.bytes code]
    if !(← isInstance c (← getattr (← importModule "types") "CodeType")) then typeError s!"frozen object {← reprV n} is not a code object"
    let m ← addModule n
    if isPkg then setattr m "__path__" (← mkList #[])
    discard <| call (← getattr (.module builtinsD) "exec") #[c, ← getattr m "__dict__"]
    setattr m "__origname__" (mkText s)
    return 1
  let r ← callMeth (← importModule "_imp") "init_frozen" #[n]
  return if r matches .none then 0 else 1
@[export PyImport_ImportFrozenModule] def importFrozenName (name : USize) : BaseIO USize := do
  let n ← obj (utf8At name)
  if n == 0 then return 0 - 1
  let r ← importFrozen n
  decRef n
  return r

/-- Add a module written in C to those built in: its entry point runs at its import. -/
def addInit (name : String) (f : USize) : BaseIO Unit := do
  nativeCond.modify (·.erase name)
  natives.modify fun m => m.insert name do
    start
    let spec ← callMeth (← importModule "_frozen_importlib") "ModuleSpec" #[mkText name, .none]
    let p ← loadDynamic spec name name (some f)
    let d ← peek (p + modDefAt)
    if d != 0 then if (← peek (d + Off.mdef.m_slots)) != 0 then execDef p d
    let .module u := (← takeC p).prim | return .empty
    rdDict u
def importInittab (name f : USize) : BaseIO USize := do
  addInit (← cstr name) f
  return 0
@[export PyImport_AppendInittab] def importInittabC (name f : USize) : BaseIO USize := do
  if ← unstarted then
    discard <| later 11 name f
    return 0
  importInittab name f
@[export PyImport_ExtendInittab] partial def importExtend (tab : USize) : BaseIO USize := do
  let n ← peek tab
  if n == 0 then return 0
  discard <| importInittabC n (← peek (tab + 8))
  importExtend (tab + 16)

@[export PyMarshal_ReadObjectFromString] def marshalRead (p n : USize) : BaseIO USize := obj do mloadBytes (← getBytes p n)
@[export PyMarshal_WriteObjectToString] def marshalWrite (o : USize) (version : UInt32) : BaseIO USize := obj do
  return .bytes (← mdump { version := version.toNat } (← fromC o)).out

underscored importNames "_PyImport_GetModuleAttr _PyImport_GetModuleAttrString"

end LeanPython.VM.Capi
