/- Methods, members and computed attributes defined in C (`Objects/descrobject.c`, `Objects/methodobject.c`, `Python/structmember.c`). -/
import LeanPython.VM.Capi.Slots
import LeanPython.VM.Capi.Module
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 sym? usz toI int32)
open Off

-- ============================================================
-- Calling conventions of `PyMethodDef`
-- ============================================================

/-- Documentation at an address, or `None`. -/
def docAt (p : USize) : BaseIO Value := do if p == 0 then return .none else return mkText (← cstr p)
initialize cdefDoc.set fun name at_ => do
  let p ← peek at_
  if p == 0 then return (.none, .none)
  let s ← cstr p
  return if name.isEmpty then (mkText s, .none) else splitDoc name s
/-- A definition with its address. -/
structure MethDef extends MethodDef where
  text : Value
  sig : Value
def readMeth (p : USize) : BaseIO MethDef := do
  let d ← readDef p
  let (text, sig) ← if d.doc == 0 then pure (.none, .none) else pure (splitDoc d.name (← cstr d.doc))
  return { d with text, sig }

/-- What the flags say of the arguments: `METH_VARARGS` 1, `METH_KEYWORDS` 2, `METH_NOARGS` 4, `METH_O` 8, `METH_FASTCALL` 0x80, `METH_METHOD` 0x200. -/
def MethDef.conv (m : MethDef) : Nat := m.flags &&& 0x28F
def checkConv (m : MethDef) : M Unit := do
  if ![1, 3, 0x80, 0x82, 4, 8, 0x282].contains m.conv then systemError s!"{m.name}() method: bad call flags"

-- ============================================================
-- Descriptors
-- ============================================================

def descrCheck (name : String) (c self : Value) : M Unit := do
  if !(← isSubclassRaw (← typeOfM self) c) then
    typeError s!"descriptor '{name}' for '{← tpName c}' objects doesn't apply to a '{← typeName self}' object"
/-- Use the block of a value during an action. -/
@[inline] def withC {α : Type} (v : Value) (f : USize → M α) : M α := .of do
  let p ← toC v
  let r ← (f p).run
  decRef p
  return r

/-- References that Lean has on the first argument, an object of C, besides that of one variable: C knows of none of them. -/
@[noinline] def sharedRefs (a : @& Array Value) : BaseIO USize := do
  match a[0]! with
  | v@(.obj _ d (.owned ..)) =>
    let n := (← elemRefs #[d] 0).toUInt32.toInt32.toInt
    if n ≤ 0 then return 0
    let p ← nativeOf v
    if p == 0 then return 0
    -- one is the guard's, and the block may have the attributes
    let ty ← tyOf p
    let own : Int ← if (← flagsOf ty) &&& fAttrs != 0 then pure 1 else do
      let off ← peek (ty + Off.ty.tp_dictoffset)
      if off == 0 then pure 0 else if (← peek (p + (← dictAt p ty off))) != 0 then pure 1 else pure 0
    let bound : Int := if (← boundSelf.get) == d.raw then 1 else 0
    boundSelf.set 0
    let k := (← valueRefs a 0).toNat + n - 5 - own - bound
    return if k > 0 then k.toNat.toUSize else 0
  | _ => return 0
/-- The object of a method, during a call: C sees as many references as in CPython, for those that ask whether someone else has the object. -/
def withSelf {α : Type} (self : Value) (more : USize) (f : USize → M α) : M α := withC self fun s => .of do
  if more == 0 then return ← (f s).run
  let c ← peek32 s
  if c ≥ 0x3FFFFFFF then return ← (f s).run
  poke32 s (c + more.toUInt32)
  let r ← (f s).run
  poke32 s ((← peek32 s) - more.toUInt32)
  return r

/-- `PyDescr_NewMethod`, `PyDescr_NewClassMethod`, and static methods. -/
def methodOf (c : Value) (t : USize) (m : MethDef) : M Value := do
  checkConv m
  let what : BaseIO String := return s!"{← match c with | .cls r => (·.qualname) <$> rdCls r | _ => pure ""}.{m.name}"
  let only : Bool := m.conv == 1
  let callDef (fn : USize) (flags : Nat) (what : BaseIO String) (self cls : USize) (args : Array Value) (kw : Kw) (skip : Nat := 0) : M Value := do
    if only then if !kw.isEmpty then typeError s!"{m.name}() takes no keyword arguments"
    callDef fn flags what self cls args kw skip
  if m.flags &&& 0x10 != 0 then
    if m.flags &&& 0x20 != 0 then valueError "method cannot be both class and static"
    let u ← mkU ({ fn := fun a kw => do withC a[0]! fun s => do callDef (← m.now) m.flags what s t a kw 1, owner := c, doc := m.text, sig := m.sig, cdef := m.addr } : NFn)
    return .bi m.name 3 u
  else if m.flags &&& 0x20 != 0 then
    let u ← mkU ({ fn := fun a kw => do callDef (← m.now) m.flags what 0 0 a kw, owner := c, doc := m.text, sig := m.sig, cdef := m.addr } : NFn)
    mkObj staticT (.staticm (← mkU (Value.bi m.name 0 u)))
  else
    let fn : Fn := fun a kw => .of do
      if h : 0 < a.size then
        let more ← sharedRefs a
        let self := a[0]
        let ok := match self with | .obj d _ _ => isCls d c | _ => false
        if !ok then
          let r ← (descrCheck m.name c self).run
          if h : r.isErr then return r.fail h
        (withSelf self more fun s => do callDef (← m.now) m.flags what s t a kw 1).run
      else (typeError s!"unbound method {← what}() needs an argument" : M Value).run
    let u ← mkU ({ fn, owner := c, doc := m.text, sig := m.sig, cdef := m.addr } : NFn)
    return .bi m.name 1 u

@[extern c inline "((double)((float*)#1)[0])"] opaque peekF32 (p : USize) : BaseIO Float
@[extern c inline "(((float*)#1)[0]=(float)#2, lean_box(0))"] opaque pokeF32 (p : USize) (v : Float) : BaseIO Unit

/-- `PyMember_GetOne`: value of a field at `p` (`obj` is what it belongs to). -/
def memberGet (p : USize) (type : Nat) (name : String) (obj : M Value) : M Value := do
  let sgn (n : Nat) (bits : Nat) : Value := .int (if n ≥ 2 ^ (bits - 1) then (n : Int) - 2 ^ bits else n)
  match type with
  | 14 => return .bool ((← peek8 p) != 0)
  | 8 => return sgn (← peek8 p).toNat 8
  | 9 => return .int (← peek8 p).toNat
  | 0 => return sgn (← peek16 p).toNat 16
  | 10 => return .int (← peek16 p).toNat
  | 1 => return sgn (← peek32 p).toNat 32
  | 11 => return .int (← peek32 p).toNat
  | 2 | 17 | 19 => return .int (toI (← peek p))
  | 12 | 18 => return .int (← peek p).toNat
  | 3 => return .float (← peekF32 p)
  | 4 => return .float (← peekF p)
  | 5 =>
    let q ← peek p
    if q == 0 then return .none
    return mkText (← utf8 (← getBytes q (← strlen q)))
  | 13 => return mkText (← utf8 (← getBytes p (← strlen p)))
  | 7 => return mkText (← utf8 (← getBytes p 1))
  | 6 =>
    let q ← peek p
    if q == 0 then return .none else fromC q
  | 16 =>
    let q ← peek p
    if q == 0 then noAttr (← obj) name else fromC q
  | 20 => return .none
  | _ => systemError "bad memberdescr type"
where
  utf8 (b : ByteArray) : M String := do
    match String.fromUTF8? b with
    | some s => return ofRaw s
    | none => match ← callMeth (.bytes b) "decode" #[.lit "utf-8"] with | .str s | .wide s => return s | _ => return ""

/-- `PyMember_SetOne`; `unbound` deletes. -/
def memberSet (p : USize) (type flags : Nat) (name : String) (v : Value) : M Unit := do
  if flags &&& 1 != 0 then raise "AttributeError" "readonly attribute"
  if v matches .unbound then
    if type == 16 then
      if (← peek p) == 0 then raise "AttributeError" name
    else if type != 6 then typeError "can't delete numeric/char attribute"
  let warn (m : String) : M Unit := issue "RuntimeWarning" m
  let long (v : Value) : M Int := do
    let n ← index v
    if n < -0x8000000000000000 || n > 0x7fffffffffffffff then raise "OverflowError" "Python int too large to convert to C long"
    return n
  let small (bits : Nat) (signed : Bool) (what : String) (put : Nat → BaseIO Unit) : M Unit := do
    let n ← long v
    put (n % (2 ^ bits : Nat)).toNat
    let (lo, hi) : Int × Int := if signed then (-(2 ^ (bits - 1) : Nat), (2 ^ (bits - 1) : Nat) - 1) else (0, (2 ^ bits : Nat) - 1)
    if n < lo || n > hi then warn s!"Truncation of value to {what}"
  let unsigned (put : Nat → BaseIO Unit) : M Int := do
    let n ← index v
    if n < 0 then
      let n ← long (.int n)
      put (n % (2 ^ 64 : Nat)).toNat
      warn "Writing negative value into unsigned field"
      return 0
    if n ≥ 2 ^ 64 then raise "OverflowError" "Python int too large to convert to C unsigned long"
    put n.toNat
    return n
  let real : M Float := do
    match ← call floatT #[v] with
    | .float x => if v.prim matches .str _ | .wide _ | .bytes _ | .bytearray _ then typeError s!"must be real number, not {← typeName v}" else return x
    | _ => typeError s!"must be real number, not {← typeName v}"
  match type with
  | 14 =>
    let .bool b := v | typeError "attribute value type must be bool"
    poke8 p (if b then 1 else 0)
  | 8 => small 8 true "char" fun n => poke8 p n.toUInt8
  | 9 => small 8 false "unsigned char" fun n => poke8 p n.toUInt8
  | 0 => small 16 true "short" fun n => poke16 p n.toUInt16
  | 10 => small 16 false "unsigned short" fun n => poke16 p n.toUInt16
  | 1 => small 32 true "int" fun n => poke32 p n.toUInt32
  | 11 =>
    let n ← unsigned fun n => poke32 p n.toUInt32
    if n ≥ 2 ^ 32 then warn "Truncation of value to unsigned int"
  | 2 | 17 => poke p (usz (← long v))
  | 19 =>
    let n ← match v.prim with | .int n => pure n | .bool b => pure (if b then 1 else 0) | _ => typeError "an integer is required"
    if n < -0x8000000000000000 || n > 0x7fffffffffffffff then raise "OverflowError" "Python int too large to convert to C ssize_t"
    poke p (usz n)
  | 12 | 18 => discard <| unsigned fun n => poke p n.toUSize
  | 3 => pokeF32 p (← real)
  | 4 => pokeF p (← real)
  | 6 | 16 =>
    let old ← peek p
    poke p (← if v matches .unbound then pure 0 else toC v)
    decRef? old
  | 7 =>
    let some s := v.prim.text? | typeError "bad argument type for built-in operation"
    if s.utf8ByteSize != 1 then typeError "bad argument type for built-in operation"
    poke8 p (s.toUTF8[0]!)
  | 5 | 13 => typeError "readonly attribute"
  | _ => systemError s!"bad memberdescr type for {name}"

/-- `PyDescr_NewMember`, from a `PyMemberDef`: name, type, offset, flags, doc. -/
def memberOf (c : Value) (d : USize) : M Value := do
  let name ← cstr (← peek d)
  let type := (← peek32 (d + 8)).toNat
  let off ← peek (d + 16)
  let flags := (← peek32 (d + 24)).toNat
  let doc ← peek (d + 32)
  if flags &&& 8 != 0 then systemError "PyDescr_NewMember used with Py_RELATIVE_OFFSET"
  let get (v : Value) : M Value := do
    descrCheck name c v
    if type == 6 || type == 16 then if ← withC v fun p => return off != 0 && off == (← peek ((← tyOf p) + Off.ty.tp_weaklistoffset)) then  -- read anyway: a whole type
      -- the list of weak references is not in the block: its head is the first one
      match (← call (← getattr (← importModule "_weakref") "getweakrefs") #[v]).prim with
      | .list r => if let some w := (← rdList r)[0]? then return w
      | _ => pure ()
      if type == 6 then return .none else raise "AttributeError" s!"'{← typeName v}' object has no attribute '{name}'"
    withC v fun p => memberGet (p + off) type name (pure v)
  let set (v x : Value) : M Unit := do
    descrCheck name c v
    withC v fun p => memberSet (p + off) type flags name x
  let u ← mkU ({ name, owner := c, get, set := some set, doc := ← docAt doc, cdef := d } : DescData)
  return .desc true u

/-- C code may have given another dict to the object: the values of Lean that stand for it see that one. -/
def newDict (v : Value) : M Unit := do
  let .obj _ d _ := v | return
  let p ← nativeOf v
  if p == 0 then return
  let t ← tyOf p
  let off ← peek (t + Off.ty.tp_dictoffset)
  if off == 0 || (← flagsOf t) &&& fAttrs != 0 then return
  let q ← peek (p + (← dictAt p t off))
  if q == 0 then return
  if let .dict new := (← fromC q).prim then modDict d ({ · with fwd := if new.addr == d.addr then none else some new })

/-- `PyDescr_NewGetSet`, from a `PyGetSetDef`: name, get, set, doc, closure. -/
def getsetOf (c : Value) (d : USize) : M Value := do
  let name ← cstr (← peek d)
  let doc ← peek (d + 24)
  -- read at each use: a program may fill them later
  let get (v : Value) : M Value := do
    descrCheck name c v
    let f ← peek (d + 8)
    if f == 0 then raise "AttributeError" s!"attribute '{name}' of '{← tpName c}' objects is not readable"
    withC v fun p => do
      let r ← callC f p (← peek (d + 32))
      if r != 0 then return ← result r
      if let some e ← getErr then throw e
      let e ← mkExc (excT "SystemError") #[mkText s!"the getter of {name} returned NULL without setting an exception"]
      nothingGot.set e
      throw e
  let set (v x : Value) : M Unit := do
    descrCheck name c v
    let f ← peek (d + 16)
    if f == 0 then raise "AttributeError" s!"attribute '{name}' of '{← tpName c}' objects is not writable"
    let q ← if x matches .unbound then pure 0 else toC x
    let r ← (withC v fun p => do status (← callC f p q (← peek (d + 32)))).toBaseIO
    decRef? q
    if let .error e := r then throw e
    if name == "__dict__" then newDict v
  let u ← mkU ({ name, owner := c, get, set := some set, doc := ← docAt doc, cdef := d } : DescData)
  return .desc false u

/-- Entries of a table of definitions of `size` bytes, that ends with a null name. -/
def entries (p size : USize) : BaseIO (Array USize) := do
  let mut a := #[]
  let mut q := p
  if p == 0 then return a
  while (← peek q) != 0 do
    a := a.push q
    q := q + size
  return a

end LeanPython.VM.Capi
