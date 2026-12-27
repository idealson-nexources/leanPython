/- C API: capsules (`Objects/capsule.c`). A capsule is an object of C, whatever made it. -/
import LeanPython.VM.Capi.Mem
import LeanPython.VM.Lib.Ctypes
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek)

def capPointer : USize := 16
def capName : USize := 24
def capContext : USize := 32
def capDestructor : USize := 40

@[export PyLean_capsule_free] def capsuleFree (p : USize) : BaseIO Unit := do
  let d ← peek (p + capDestructor)
  if d != 0 then discard <| callRaw d p
  objFree p

def newCapsule (pointer name destructor : USize) : M USize := do
  if pointer == 0 then valueError "PyCapsule_New called with null pointer"
  let p ← objNew (← symAddr "PyCapsule_Type")
  poke (p + capPointer) pointer
  poke (p + capName) name
  poke (p + capDestructor) destructor
  return p
/-- Give a table of functions to the modules of these names, those that are there and those that will be made. -/
def offer (modules : List String) (attr full : String) (table : USize) : M Unit := do
  let v ← takeC (← newCapsule table (← cdup full) 0)
  for m in modules do
    capsules.modify fun l => (m, attr, v) :: l.filter fun (k, a, _) => k != m || a != attr
    if let some (.module d) := (← rdDict sysModules).getStr? m then modDict d (·.setStr attr v)
@[export PyCapsule_New] def capsuleNew (pointer name destructor : USize) : BaseIO USize := leaf 0 (newCapsule pointer name destructor)

def isCapsule (p : USize) : BaseIO Bool := do
  if p == 0 then return false
  if (← tyOf p) != (← symAddr "PyCapsule_Type") then return false
  return (← peek (p + capPointer)) != 0
/-- The two names are equal texts, or both absent. -/
def sameName (a b : USize) : BaseIO Bool := do
  if a == 0 || b == 0 then return a == b
  return (← cstr a) == (← cstr b)
def legal (p : USize) (what : String) : M Unit := do
  if !(← isCapsule p) then valueError s!"{what} called with invalid PyCapsule object"

@[export PyCapsule_IsValid] def capsuleIsValid (p name : USize) : BaseIO UInt32 := do
  if !(← isCapsule p) then return 0
  return if ← sameName (← peek (p + capName)) name then 1 else 0
@[export PyCapsule_GetPointer] def capsulePointer (p name : USize) : BaseIO USize := leaf 0 do
  legal p "PyCapsule_GetPointer"
  if !(← sameName (← peek (p + capName)) name) then valueError "PyCapsule_GetPointer called with incorrect name"
  peek (p + capPointer)
@[export PyCapsule_GetName] def capsuleGetName (p : USize) : BaseIO USize := leaf 0 do legal p "PyCapsule_GetName"; peek (p + capName)
@[export PyCapsule_GetDestructor] def capsuleGetDestructor (p : USize) : BaseIO USize := leaf 0 do legal p "PyCapsule_GetDestructor"; peek (p + capDestructor)
@[export PyCapsule_GetContext] def capsuleGetContext (p : USize) : BaseIO USize := leaf 0 do legal p "PyCapsule_GetContext"; peek (p + capContext)
@[export PyCapsule_SetPointer] def capsuleSetPointer (p x : USize) : BaseIO USize := leaf (0 - 1) do
  if x == 0 then valueError "PyCapsule_SetPointer called with null pointer"
  legal p "PyCapsule_SetPointer"
  poke (p + capPointer) x
  return 0
@[export PyCapsule_SetName] def capsuleSetName (p x : USize) : BaseIO USize := leaf (0 - 1) do legal p "PyCapsule_SetName"; poke (p + capName) x; return 0
@[export PyCapsule_SetDestructor] def capsuleSetDestructor (p x : USize) : BaseIO USize := leaf (0 - 1) do
  legal p "PyCapsule_SetDestructor"; poke (p + capDestructor) x; return 0
@[export PyCapsule_SetContext] def capsuleSetContext (p x : USize) : BaseIO USize := leaf (0 - 1) do legal p "PyCapsule_SetContext"; poke (p + capContext) x; return 0

@[export PyCapsule_Import] def capsuleImport (name : USize) (_noBlock : UInt32) : BaseIO USize := api 0 do
  let full ← cstr name
  let first :: rest := full.splitOn "." | return 0
  let mut o ← importModule first
  for part in rest do o ← getattr o part
  let p ← toC o
  let good ← if ← isCapsule p then sameName (← peek (p + capName)) name else pure false
  let pointer ← if good then peek (p + capPointer) else pure 0
  -- the module keeps it
  decRef p
  if !good then raise "AttributeError" s!"PyCapsule_Import \"{full}\" is not valid"
  return pointer

/-- What `ctypes.pythonapi` needs. -/
initialize CtypesMod.cLink.set (some {
  start, ref := toC, val := fromC, inc := incRef, dec := decRef
  only := fun p => do
    if (← Ffi.peek32 p) != 1 then return false
    if ← isGuest p then return false
    let w ← peek (wordAt p)
    if w == 0 then return true else alone w
  enter := syncIn, leave := syncOut, err := getErr
  around := fun act => do
    syncOut
    let n := (← pool.get).size
    let level ← poolLevel.get
    poolLevel.set (n + 1)
    act
    let done ← syncIn.toBaseIO
    poolLevel.set level
    if (← pool.get).size > n then poolDrop n
    if let .error e := done then throw e })
initialize startHooks.modify (·.push do CtypesMod.linked.set true)

/-- Capsules are not mirrors: their class is given back to C. -/
initialize startHooks.modify (·.push do
  let ty ← symAddr "PyCapsule_Type"
  poke (ty + Off.ty.tp_flags) ((← flagsOf ty) &&& ~~~fMirror)
  poke (ty + Off.ty.tp_basicsize) 48
  poke (ty + Off.ty.tp_dealloc) (← symAddr "PyLean_capsule_free")
  poke (ty + Off.ty.tp_free) (← symAddr "PyObject_Free")
  regS capsuleT "__repr__" "" fun v _ => do
    let p ← nativeOf v
    if p == 0 then return ← capsuleRepr v
    if (← peek (p + capPointer)) == 0 then return ← capsuleRepr v
    let n ← peek (p + capName)
    let n ← if n == 0 then pure "NULL" else return mkText s!"<capsule object \"{← cstr n}\" at 0x{hexPad p.toNat 1}>"
    return mkText s!"<capsule object {n} at 0x{hexPad p.toNat 1}>")

end LeanPython.VM.Capi
