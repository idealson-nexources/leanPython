/- `_ctypes`: a port of CPython's `Modules/_ctypes` on top of the system's libffi, found at run time. -/
import LeanPython.VM.Lib.Posix
import LeanPython.VM.Lib.Sys
import LeanPython.VM.Lib.Thread
import LeanPython.VM.Lib.Generic
import LeanPython.VM.Memview
set_option autoImplicit false

namespace LeanPython.VM.CtypesMod
open Ffi

initialize loaded : Cell (Option Bool) ← mkCell none
def load : BaseIO Bool := do
  if let some b := ← loaded.get then return b
  let ok ← openLib ["libffi.so.8", "libffi.so.7", "libffi.so.6"] ["/usr/lib/libffi.dylib"]
  loaded.set (some ok)
  return ok

-- ============================================================
-- Memory
-- ============================================================

@[extern c inline "(((size_t*)#1)[0]=#2, lean_box(0))"] private opaque poke64 (p v : USize) : BaseIO Unit
@[extern c inline "((uint16_t*)#1)[0]"] private opaque peek16 (p : USize) : BaseIO UInt16
@[extern c inline "(((uint16_t*)#1)[0]=#2, lean_box(0))"] private opaque poke16 (p : USize) (v : UInt16) : BaseIO Unit
@[extern c inline "((double*)#1)[0]"] private opaque peekD (p : USize) : BaseIO Float
@[extern c inline "(((double*)#1)[0]=#2, lean_box(0))"] private opaque pokeD (p : USize) (v : Float) : BaseIO Unit
@[extern c inline "((double)((float*)#1)[0])"] private opaque peekF (p : USize) : BaseIO Float
@[extern c inline "(((float*)#1)[0]=(float)#2, lean_box(0))"] private opaque pokeF (p : USize) (v : Float) : BaseIO Unit
@[extern c inline "((double)((long double*)#1)[0])"] private opaque peekG (p : USize) : BaseIO Float
@[extern c inline "(((long double*)#1)[0]=(long double)#2, lean_box(0))"] private opaque pokeG (p : USize) (v : Float) : BaseIO Unit
@[extern c inline "((size_t)lean_sarray_capacity(#1))"] private opaque capacity (b : @& ByteArray) : BaseIO USize
@[extern c inline "lean_box(0)"] private opaque keepB (b : @& Array ByteArray) : BaseIO Unit
@[extern c inline "lean_box(0)"] private opaque keepV (b : @& Array Value) : BaseIO Unit
@[extern c inline "lean_box(0)"] private opaque touch1 (b : @& ByteArray) : BaseIO Unit

/-- A place in memory: in the bytes held by a cell (which may move), or at a fixed address. -/
structure Loc where
  src : Option U := none
  off : USize := 0
  deriving Inhabited
def Loc.add (l : Loc) (n : Int) : Loc := { l with off := l.off + usz n }
/-- Address, valid as long as the bytes are not replaced. -/
def Loc.at (l : Loc) : BaseIO USize := do
  if ← pinned.get then (← pinSync.get)
  match l.src with
  | none => return l.off
  | some u =>
    -- writing must not be seen by other holders of the same bytes; those that C code has too are held twice for that
    let r := u.ref ByteArray
    if !(← pins.get).contains u.raw then r.modify fun b => if b.size == 0 then b else b.set! 0 (b.get! 0)
    return (← dataPtr (← r.get)) + l.off

/-- Zeroed memory, aligned on 16 bytes: its owner and address. -/
def alloc (n : Nat) : M (ByteArray × USize) := do
  let b ← roomM (n + 32)
  return (b, ((← dataPtr b) + 15) &&& (0 - 16))

/-- Bytes without room for the final zero, and the copies of them that C was given: a copy lives as long as they do, since C may keep the address. -/
structure Copies where
  srcs : Array Value := #[]
  dsts : Array ByteArray := #[]
  idx : Std.HashMap USize Nat := {}
  size : Nat := 0
  limit : Nat := 1000000
instance : Inhabited Copies := ⟨{}⟩
initialize copies : Cell Copies ← mkCell {}
/-- Forget the copies of the bytes that nothing else holds. -/
def sweepCopies : BaseIO Unit := do
  let c ← copies.get
  let mut n : Copies := {}
  for i in [0:c.srcs.size] do
    if (← contentRefs c.srcs i.toUSize) == 1 then continue
    if let .bytes b := c.srcs[i]! then
      let e := c.dsts[i]!
      n := { n with srcs := n.srcs.push (.bytes b), dsts := n.dsts.push e, idx := n.idx.insert (← dataPtr b) n.srcs.size, size := n.size + b.size + 200 }
  copies.set { n with limit := max 1000000 (2 * n.size) }

/-- The copy that starts at `p`, for a pointer that outlives the bytes. -/
def copyAt (p : USize) : BaseIO ByteArray := do
  let ds := (← copies.get).dsts
  for i in [0:ds.size] do
    let e := ds[ds.size - 1 - i]!
    if (← dataPtr e) == p then return e
  return .empty

/-- Memory of `b` followed by a zero, with the bytes that own it. The address does not change as long as `b` lives. -/
def cbytes (b : ByteArray) : BaseIO (ByteArray × USize) := do
  if (← capacity b) > b.size.toUSize then
    let p ← dataPtr b
    poke8 (p + b.size.toUSize) 0
    return (b, p)
  let k ← dataPtr b
  if let some i := (← copies.get).idx[k]? then
    let e := (← copies.get).dsts[i]!
    return (e, ← dataPtr e)
  let e := ByteArray.emptyWithCapacity (b.size + 16) ++ b
  let p ← dataPtr e
  if (← capacity e) > e.size.toUSize then poke8 (p + e.size.toUSize) 0
  copies.modify fun c => { c with srcs := c.srcs.push (.bytes b), dsts := c.dsts.push e, idx := c.idx.insert k c.srcs.size, size := c.size + b.size + 200 }
  if (← copies.get).size > (← copies.get).limit then sweepCopies
  return (e, p)

def wide (s : String) : ByteArray := foldP s (fun b (c : Nat) => b ++ leBytes c 4) ByteArray.empty
/-- `n` wide characters at `p`; as many as there are before the null one if `n` is negative. -/
def wideAt (p : USize) (n : Int) (step : Int := 1) : M String := do
  let mut out := ""
  let mut q := p
  let mut i : Int := 0
  while n < 0 || i < n do
    let x ← peek32 q
    if n < 0 && x == 0 then break
    if x > 0x10FFFF then valueError s!"character U+{hexOf x.toNat} is not in range [U+0000; U+10ffff]"
    out := pushN out x.toNat
    q := q + usz (4 * step)
    i := i + 1
  return out
where hexOf (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

-- ============================================================
-- Storage information of the types
-- ============================================================

/-- Access to a value of a basic type: its code, and whether the bytes are swapped. -/
structure Acc where
  code : Char
  sw : Bool := false
  deriving BEq, Inhabited

inductive Kind where
  | simple | array | pointer | func | struct
  deriving BEq, Inhabited

/-- What CPython calls `StgDict`. -/
structure Stg where
  kind : Kind
  size : Nat := 0
  align : Nat := 0
  length : Nat := 0
  shape : Array Nat := #[]
  format : String := "B"
  /-- Address of the `ffi_type`, with its memory when it is ours. -/
  ffi : USize := 0
  mem : ByteArray := .empty
  /-- For structures, the `ffi_type`s of the fields, and the memory they need. -/
  elems : Array USize := #[]
  held : Array ByteArray := #[]
  proto : Value := .unbound
  get : Option Acc := none
  set : Option Acc := none
  argtypes : Value := .unbound
  converters : Option (Array Value) := none
  restype : Value := .unbound
  checker : Value := .unbound
  flags : Nat := 0
instance : Nonempty Stg := ⟨{ kind := .simple }⟩

def isPointer : Nat := 0x100
def hasPointer : Nat := 0x200
def hasUnion : Nat := 0x400
def hasBitfield : Nat := 0x800
def isFinal : Nat := 0x1000
def cdeclF : Nat := 1
def pythonapiF : Nat := 4
def useErrnoF : Nat := 8
def has (a b : Nat) : Bool := a &&& b != 0

def stg? (t : Value) : BaseIO (Option (Cell Stg)) := do
  match t with | .cls r => return (← rdCls r).ext.map (·.ref Stg) | _ => return none
def stgOf? (v : Value) : BaseIO (Option (Cell Stg)) := do stg? (typeOf v)
def setStg (t : Value) (s : Stg) : BaseIO Unit := do
  if let .cls r := t then let u ← mkU s; modCls r ({ · with ext := some u })
def abstractC {α : Type} : M α := typeError "abstract class"
def stg (t : Value) : M (Cell Stg) := do match ← stg? t with | some s => return s | none => abstractC
def finalize (s : Cell Stg) : BaseIO Unit := s.modify fun s => { s with flags := s.flags ||| isFinal }

def ffiName (c : Char) : String := match c with
  | 'b' | 'c' => "sint8" | 'B' | '?' => "uint8" | 'd' => "double" | 'g' => plat "longdouble" "double" | 'f' => "float"
  | 'h' | 'v' => "sint16" | 'H' => "uint16" | 'i' | 'u' => "sint32" | 'I' => "uint32"
  | 'l' | 'q' => "sint64" | 'L' | 'Q' => "uint64" | _ => "pointer"
def ffiType (n : String) : M USize := do
  match ← sym? ("ffi_type_" ++ n) with | some p => return p | none => raise "NotImplementedError" s!"ffi_type_{n} is not available on this platform"
def codeSize (c : Char) : Nat := match c with
  | 'b' | 'c' | 'B' | '?' => 1 | 'h' | 'v' | 'H' => 2 | 'f' | 'i' | 'u' | 'I' => 4 | 'g' => plat 16 8 | _ => 8
def ptrType : M USize := ffiType "pointer"
/-- Kind of an `ffi_type`: 13 for structures. -/
def ffiKind (p : USize) : BaseIO Nat := return (← peek16 (p + 10)).toNat

-- ============================================================
-- Classes
-- ============================================================

def meta' (name : String) : BaseIO Value := do mkCls "_ctypes" name typeT
initialize structMeta : Value ← meta' "PyCStructType"
initialize unionMeta : Value ← meta' "UnionType"
initialize pointerMeta : Value ← meta' "PyCPointerType"
initialize arrayMeta : Value ← meta' "PyCArrayType"
initialize simpleMeta : Value ← meta' "PyCSimpleType"
initialize funcMeta : Value ← meta' "PyCFuncPtrType"

initialize cdataT : Value ← mkCls "_ctypes" "_CData"
def dataCls (name : String) (m : Value) : BaseIO Value := do
  let t ← mkCls "_ctypes" name cdataT
  if let .cls r := t then modCls r ({ · with mcls := m })
  return t
initialize structT : Value ← dataCls "Structure" structMeta
initialize unionT : Value ← dataCls "Union" unionMeta
initialize pointerT : Value ← dataCls "_Pointer" pointerMeta
initialize arrayT : Value ← dataCls "Array" arrayMeta
initialize simpleT : Value ← dataCls "_SimpleCData" simpleMeta
initialize funcT : Value ← dataCls "CFuncPtr" funcMeta
initialize fieldT : Value ← mkCls "_ctypes" "CField" (final := true)
initialize cargT : Value ← mkCls "_ctypes" "CArgObject" (final := true)
/-- A reference of the C API, given back when its holder dies. -/
initialize heldT : Value ← do
  let t ← mkCls "_ctypes" "HeldReference" (final := true)
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t
initialize thunkT : Value ← do
  let t ← mkCls "_ctypes" "CThunkObject" (final := true)
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t
initialize argErr : Value ← mkExcClass "ArgumentError" "ctypes" (excT "Exception")

def ofMeta (t m : Value) : BaseIO Bool := do
  if t matches .cls _ then isSubclassRaw (← typeOfM t) m else return false
def isA (v c : Value) : BaseIO Bool := do isSubclassRaw (typeOf v) c
/-- The base class that gives a class its layout. -/
def tpBase (t : Value) : BaseIO Value := do
  let .cls r := t | return .none
  let bs := (← rdCls r).bases
  for b in bs do if ← isSubclassRaw b cdataT then return b
  return bs[0]?.getD .none
/-- Subclasses of `c_int` and such, whose values are not converted. -/
def simpleInstance (t : Value) : BaseIO Bool := do
  if ← ofMeta t simpleMeta then return !isCls (← tpBase t) simpleT else return false

/-- State of a prototype instance. -/
structure FnState where
  callable : Value := .unbound
  restype : Value := .unbound
  checker : Value := .unbound
  errcheck : Value := .unbound
  argtypes : Value := .unbound
  converters : Option (Array Value) := none
  paramflags : Value := .unbound
  thunk : Value := .unbound
instance : Nonempty FnState := ⟨{}⟩

/-- State of the instances: what CPython calls `CDataObject`. -/
structure CData where
  loc : Loc := {}
  mem : ByteArray := .empty
  size : Nat := 0
  length : Nat := 0
  base : Value := .unbound
  index : Int := 0
  objects : Value := .unbound
  needsFree : Bool := false
  fn : FnState := {}
  /-- Copy of a bytes object that a pointer made by `cast` points to. -/
  keep : ByteArray := .empty
instance : Nonempty CData := ⟨{}⟩

def cdata? (v : Value) : BaseIO (Option (Cell CData)) := do
  let .obj c _ _ := v | return none
  let .opq u := v.prim | return none
  if ← isSubclassRaw c cdataT then return some (u.ref CData) else return none
def cdata (v : Value) (err : M (Cell CData) := typeError "expected CData instance") : M (Cell CData) := do
  match ← cdata? v with | some c => return c | none => err
def adr (v : Value) : M USize := do (← (← cdata v).get).loc.at

structure CField where
  offset : Nat
  /-- Size in bytes; for a bit field, its position with the number of bits above. -/
  size : Nat
  index : Nat
  proto : Value
  get : Option Acc := none
  set : Option Acc := none
  anonymous : Bool := false
instance : Nonempty CField := ⟨⟨0, 0, 0, .none, none, none, false⟩⟩

/-- An argument ready to be passed. -/
structure CArg where
  tag : Char
  ffi : USize
  /-- 16 bytes. -/
  val : ByteArray
  obj : Value := .unbound
  /-- Copy of a structure passed by value. -/
  copy : ByteArray := .empty
  /-- Holder of the reference that C sees. -/
  own : Value := .unbound
instance : Nonempty CArg := ⟨⟨'\x00', 0, .empty, .unbound, .empty, .unbound⟩⟩

-- ============================================================
-- Python objects seen as pointers
-- ============================================================

/-- Objects whose address was given to C. Those that nobody else holds are forgotten from time to time. -/
initialize objs : Cell (Std.HashMap Nat Value) ← mkCell {}
initialize objsMax : Cell Nat ← mkCell 256
/-- New references returned by our own C functions. -/
initialize handed : Cell (Std.HashMap Nat Value) ← mkCell {}

/-- The C API, for `ctypes.pythonapi`: once it has started, Python objects are given to C as its functions know them. -/
structure CLink where
  start : M Unit
  /-- New reference to the C form of an object. -/
  ref : Value → BaseIO USize
  /-- Object of a borrowed reference. -/
  val : USize → M Value
  inc : USize → BaseIO Unit
  dec : USize → BaseIO Unit
  /-- Does nothing else hold the object of this reference? -/
  only : USize → BaseIO Bool
  /-- To be called when C calls or returns, and before the opposite: each side sees what the other changed. -/
  enter : M Unit
  leave : BaseIO Unit
  /-- A call to C, with both. -/
  around : BaseIO Unit → M Unit
  /-- Exception that C left, taken away. -/
  err : BaseIO (Option Value)
initialize cLink : Cell (Option CLink) ← mkCell none
initialize linked : Cell Bool ← mkCell false
def link? : BaseIO (Option CLink) := do if ← linked.get then cLink.get else return none
/-- References that the table below stands for. -/
initialize cobjs : Cell (Std.HashSet USize) ← mkCell {}
initialize cobjsMax : Cell Nat ← mkCell 256
/-- Does `p` point to an object of the C API? The word where they have their count starts with a tag and a size in the objects of Lean. -/
def isCObj (p : USize) : BaseIO Bool := do
  if p &&& 7 != 0 || !(← linked.get) then return false
  return (← peek p) >>> 32 == 0

def cellOf (v : Value) : Option U := match v with
  | .obj _ d _ => some d
  | .list r | .dict r | .set r | .fset r | .module r | .func r | .cls r | .bytearray r | .gen _ r => some r
  | _ => none
def objPtr (v : Value) : BaseIO USize := do
  if let some l := ← link? then
    let p ← l.ref v
    if (← cobjs.get).contains p then
      l.dec p
      return p
    if (← cobjs.get).size ≥ (← cobjsMax.get) then
      let all := (← cobjs.modifyGet fun t => (t, {})).toArray
      let mut keep : Std.HashSet USize := {}
      for q in all do if ← l.only q then l.dec q else keep := keep.insert q
      cobjs.set keep
      cobjsMax.set (max 256 (2 * keep.size))
    cobjs.modify (·.insert p)
    return p
  let id ← pyId v
  if !(← objs.get).contains id then
    if (← objs.get).size ≥ (← objsMax.get) then
      let all := (← objs.modifyGet fun t => (t, {})).toArray
      let mut keep : Std.HashMap Nat Value := {}
      for (k, x) in all do
        let n ← match cellOf x with | some u => pure (← elemRefs #[u] 0).toNat | none => pure 99
        -- who holds the object may hold this very value (`py_object`), and then the cell in it is counted once
        if n > 3 || (← valueRefs #[x] 0) > 2 then keep := keep.insert k x
      objs.set keep
      objsMax.set (max 256 (2 * keep.size))
    objs.modify (·.insert id v)
  return id.toUSize
def give (v : Value) : BaseIO USize := do
  let id ← pyId v
  handed.modify (·.insert id v)
  return id.toUSize
def objAt (p : USize) (own : Bool := false) : M Value := do
  if p == 0 then valueError "PyObject is NULL"
  let id := p.toNat
  if own then
    if let some v := (← handed.get)[id]? then
      handed.modify (·.erase id)
      return v
  if let some v := (← objs.get)[id]? then return v
  -- the `id()` of a text or a number is not an address: is there any memory?
  if (← ci "msync" #[.p (p &&& ~~~(plat 4095 16383)), .i 1, .i 1]) == 0 then if ← isCObj p then if let some l := ← link? then
    let v ← l.val p
    if own then l.dec p
    return v
  for v in [Value.none, .bool true, .bool false, .ellipsis, .notImpl] do if (← pyId v) == id then return v
  if let some r := ← (← classAt.get) p then return .cls r
  -- the address may come from `id()`
  for v in ← toArr (← callMeth (← importModule "gc") "get_objects" #[]) do if (← idOf v) == id then return v
  raise "ValueError" s!"no known Python object at address 0x{hex id}"

@[extern c inline "(((size_t*)#1)[0] = #2, lean_box(0))"] private opaque noteSize (p v : USize) : BaseIO Unit
/-- Called for each area of the heap of Lean, whose blocks have one size: does a block of this one begin at the address in `arg[0]`? Its size goes to `arg[1]`. -/
@[export lp_text_area] private def textArea (_heap area _block size arg : USize) : BaseIO Bool := do
  let p ← peek arg
  let start ← peek area
  if size == 0 || p < start || p - start ≥ (← peek (area + 16)) then return true
  if (p - start) % size == 0 then noteSize (arg + 8) size
  return false
/- A block that is free begins with 0 or with the address of another one, and so has no tag (`Gc.block`); one that was used again for something else has another. In
the header of a text (249) and of bytes (248, of 1 byte each) the sizes must agree with the block, and a text must end with a zero. Memory of C is not in this heap. -/
@[extern c inline "({ extern uint8_t lp_text_area(size_t, size_t, size_t, size_t, size_t); size_t a_[2] = {#1, 0}; lean_object* r_ = 0; \
  if (#1 && !(#1 & 7)) { mi_heap_visit_blocks(mi_heap_main(), false, (mi_block_visit_fun*)lp_text_area, a_); \
    if (!a_[1]) mi_theap_visit_blocks(mi_theap_get_default(), false, (mi_block_visit_fun*)lp_text_area, a_); } \
  if (a_[1] >= 32) { size_t* o_ = (size_t*)#1; size_t tag_ = o_[0] >> 56, n_ = o_[1], cap_ = o_[2]; \
    if (tag_ == 249 && n_ && n_ <= cap_ && cap_ <= a_[1] - 32 && !((char*)o_)[32 + n_ - 1] && o_[3] < n_) { r_ = lean_alloc_ctor(0, 1, 0); lean_ctor_set(r_, 0, (lean_object*)o_); } \
    else if (tag_ == 248 && (o_[0] >> 48 & 255) == 1 && n_ <= cap_ && cap_ <= a_[1] - 24) { r_ = lean_alloc_ctor(1, 1, 0); lean_ctor_set(r_, 0, (lean_object*)o_); } } \
  if (r_) { lean_inc((lean_object*)#1); lean_object* s_ = lean_alloc_ctor(1, 1, 0); lean_ctor_set(s_, 0, r_); r_ = s_; } else r_ = lean_box(0); r_; })"]
private opaque textAtPrim (p : USize) : BaseIO (Option (String ⊕ ByteArray))
/-- The text or the bytes whose `id()` is this address, if they are alive. As in CPython an address that is not up to date may be that of another object by now;
unlike there it is never followed when nothing of the kind stands there. -/
@[noinline] def textAt (p : USize) : BaseIO (Option Value) := do
  -- there is one of each of these, whose `id()` is a number of its own and no address (`idOf`)
  if p ≥ 0x300000000000 && p < 0x700000000000 then
    for i in [0:262] do
      if (← idOf (.int ((i : Int) - 5))) == p.toNat then return some (.int ((i : Int) - 5))
      if i < 256 then
        for v in [mkText (String.singleton (Char.ofNat i)), .bytes ⟨#[i.toUInt8]⟩] do if (← idOf v) == p.toNat then return some v
    for v in [Value.lit "", .bytes .empty] do if (← idOf v) == p.toNat then return some v
  match ← textAtPrim p with
  | some (.inl s) => return some (mkText s)
  | some (.inr b) => return some (.bytes b)
  | none => return none

-- ============================================================
-- Reading and writing values
-- ============================================================


def readN (p : USize) (n : Nat) (sw : Bool) : BaseIO Nat := do
  if sw then return readNat (← memRead p n) 0 n true
  match n with
  | 1 => return (← peek8 p).toNat
  | 2 => return (← peek16 p).toNat
  | 4 => return (← peek32 p).toNat
  | _ => return (← peek p).toNat
def writeN (p : USize) (n : Nat) (v : Nat) (sw : Bool) : BaseIO Unit := do
  if sw then memWrite p (writeNat v n true) else
  match n with
  | 1 => poke8 p v.toUInt8
  | 2 => poke16 p v.toUInt16
  | 4 => poke32 p v.toUInt32
  | _ => poke64 p v.toUSize

def signed (v bits : Nat) : Int := if v ≥ 1 <<< (bits - 1) then (v : Int) - (1 <<< bits : Nat) else v
def intCode (c : Char) : Bool := "bBhHiIlLqQ".contains c

def getV (a : Acc) (p : USize) (size : Nat := 0) (own : Bool := false) : M Value := do
  let n := codeSize a.code
  if intCode a.code then
    let v ← readN p n a.sw
    let bits := size >>> 16
    let (v, bits) := if bits == 0 then (v, 8 * n) else ((v >>> (size &&& 0xFFFF)) &&& ((1 <<< bits) - 1), bits)
    return .int (if a.code.isLower then signed v bits else v)
  match a.code with
  | '?' => return .bool ((← peek8 p) != 0)
  | 'v' => return .bool ((← peek16 p) != 0)
  | 'c' => return .bytes (ByteArray.empty.push (← peek8 p))
  | 'd' => if a.sw then return .float (ofRawBits (← readN p 8 true).toUInt64) else return .float (← peekD p)
  | 'f' => if a.sw then return .float (ofRawBits32 (← readN p 4 true).toUInt32).toFloat else return .float (← peekF p)
  | 'g' => return .float (← peekG p)
  | 'u' => return mkText (← wideAt p 1)
  | 'P' => let q ← peek p; return if q == 0 then .none else .int q.toNat
  | 'z' => let q ← peek p; if q == 0 then return .none else return .bytes (← cstrAt q)
  | 'Z' => let q ← peek p; if q == 0 then return .none else return mkText (← wideAt q (-1))
  | 'O' => objAt (← peek p) own
  | 's' => return .bytes (upToNul (← memRead p size))
  | 'U' =>
    let mut n : Int := 0
    while n < size / 4 && (← peek32 (p + usz (4 * n))) != 0 do n := n + 1
    return mkText (← wideAt p n)
  | c => raise "SystemError" s!"unknown type code '{c}'"

/-- Store `v`; the result has to be kept as long as the memory is in use. -/
def setV (a : Acc) (p : USize) (v : Value) (size : Nat := 0) : M Value := do
  let n := codeSize a.code
  if intCode a.code then
    let x := ((← index v) % ((2 ^ (8 * n) : Nat) : Int)).toNat
    let bits := size >>> 16
    if bits == 0 then writeN p n x a.sw else
      let low := size &&& 0xFFFF
      let mask := (1 <<< bits) - 1
      let old ← readN p n a.sw
      let cleared := old - (((old >>> low) &&& mask) <<< low)
      writeN p n ((cleared ||| ((x &&& mask) <<< low)) % 2 ^ (8 * n)) a.sw
    return .none
  match a.code with
  | '?' => poke8 p (if ← truthy v then 1 else 0); return .none
  | 'v' => poke16 p (if ← truthy v then 0xFFFF else 0); return .none
  | 'c' =>
    let bad {α : Type} : M α := typeError "one character bytes, bytearray or integer expected"
    match v.prim with
    | .bytes b => if b.size == 1 then poke8 p b[0]! else bad
    | .bytearray r => do
      let b ← (r.ref ByteArray).get
      if b.size == 1 then poke8 p b[0]! else bad
    | .int n => if n < 0 || n ≥ 256 then bad else poke8 p n.toNat.toUInt8
    | .bool b => poke8 p (if b then 1 else 0)
    | _ => bad
    return .none
  | 'd' => let x ← toFloat v; (if a.sw then writeN p 8 (rawBits x).toNat true else pokeD p x); return .none
  | 'f' =>
    let x ← toFloat v
    if a.sw then
      let y := x.toFloat32
      if y.isInf && !x.isInf then raise "OverflowError" "float too large to pack with f format"
      writeN p 4 (rawBits32 y).toNat true
    else pokeF p x
    return .none
  | 'g' => pokeG p (← toFloat v); return .none
  | 'u' =>
    let some s := v.prim.text? | typeError s!"unicode string expected instead of {← typeName v} instance"
    match (points s).toList with
    | [ch] => poke32 p ch.toUInt32; return .none
    | _ => typeError "one character unicode string expected"
  | 'P' =>
    match v.prim with
    | .none => poke64 p 0
    | .int n => poke64 p (usz n)
    | .bool b => poke64 p (if b then 1 else 0)
    | _ => typeError "cannot be converted to pointer"
    return .none
  | 'z' =>
    match v.prim with
    | .none => poke64 p 0; return v
    | .bytes b => do
      let (o, q) ← cbytes b
      poke64 p q
      return .bytes o
    | .int n => poke64 p (usz n); return .none
    | .bool b => poke64 p (if b then 1 else 0); return .none
    | _ => typeError s!"bytes or integer address expected instead of {← typeName v} instance"
  | 'Z' =>
    match v.prim with
    | .none => poke64 p 0; return v
    | .int n => poke64 p (usz n); return .none
    | .bool b => poke64 p (if b then 1 else 0); return .none
    | .str s | .wide s => do
      let b ← fresh (wide s ++ leBytes 0 4)
      poke64 p (← dataPtr b)
      capsule "_ctypes/cfield.c pymem" b
    | _ => typeError s!"unicode string or integer address expected instead of {← typeName v} instance"
  | 'O' => poke64 p (← objPtr v); return v
  | 's' =>
    let .bytes b := v.prim | typeError s!"expected bytes, {← typeName v} found"
    let b := upToNul b
    if b.size > size then valueError s!"bytes too long ({b.size}, maximum length {size})"
    memWrite p (if b.size < size then b.push 0 else b)
    return .none
  | 'U' =>
    let some s := v.prim.text? | typeError s!"unicode string expected instead of {← typeName v} instance"
    let room := size / 4
    if lenP s > room then valueError s!"string too long ({lenP s}, maximum length {room})"
    memWrite p (if lenP s < room then wide s ++ leBytes 0 4 else wide s)
    return v
  | c => raise "SystemError" s!"unknown type code '{c}'"

-- ============================================================
-- Keeping objects alive
-- ============================================================

partial def container (v : Value) : M (Cell CData) := do
  let c ← cdata v
  let d ← c.get
  if !(d.base matches .unbound) then return ← container d.base
  if d.objects matches .unbound then
    let o ← if d.length != 0 then pure (Value.dict (← mkU Dict.empty)) else pure .none
    c.modify ({ · with objects := o })
  return c
def kept (v : Value) : M Value := do return (← (← container v).get).objects
partial def uniqueKey (v : Value) (index : Int) : M String := do
  let h (n : Int) : String := hex (n % 0x100000000).toNat
  let rec go (v : Value) (s : String) : M String := do
    let d ← (← cdata v).get
    if d.base matches .unbound then return s
    if s.length > 239 then valueError "ctypes object structure too deep"
    go d.base (s ++ ":" ++ h d.index)
  go v (h index)
def keepRef (v : Value) (index : Int) (keep : Value) : M Unit := do
  if keep matches .none then return
  let c ← container v
  match (← c.get).objects with
  | .dict r => dictSetR r (mkText (← uniqueKey v index)) keep
  | _ => c.modify ({ · with objects := keep })

-- ============================================================
-- Instances
-- ============================================================

/-- New instance with its own memory. -/
def newData (t : Value) : M Value := do
  let s ← stg t
  finalize s
  let s ← s.get
  let (mem, p) ← alloc s.size
  mkInst t ({ loc := { off := p }, mem, size := s.size, length := s.length, needsFree := true } : CData)
def atLoc (t : Value) (l : Loc) : M Value := do
  let s ← stg t
  finalize s
  let s ← s.get
  mkInst t ({ loc := l, size := s.size, length := s.length } : CData)
def atAddress (t : Value) (p : USize) : M Value := do
  audit "ctypes.cdata" #[.int (toI p)]
  atLoc t { off := p }
/-- Instance looking at the memory of `base`, or with a copy. -/
def fromBase (t base : Value) (index : Int) (l : Loc) : M Value := do
  if base matches .unbound then
    let v ← newData t
    let c ← cdata v
    memWrite (← (← c.get).loc.at) (← memRead (← l.at) (← c.get).size)
    c.modify ({ · with index })
    return v
  let s ← stg t
  finalize s
  let s ← s.get
  mkInst t ({ loc := l, size := s.size, length := s.length, base, index } : CData)

def getItem (t : Value) (get : Option Acc) (src : Value) (index : Int) (size : Nat) (l : Loc) : M Value := do
  if let some a := get then return ← getV a (← l.at) size
  if let some s ← stg? t then if let some a := (← s.get).get then if !(← simpleInstance t) then return ← getV a (← l.at) size
  fromBase t src index l

/-- "Type: message", in front of which `pre` goes. -/
def extendError {α : Type} (cls : Value) (pre : String) (e : Value) : M α := do
  let s ← try strV e catch _ => pure "???"
  throw (← call cls #[mkText s!"{pre}{← typeName e}: {s}"])

partial def store (t : Value) (set : Option Acc) (v : Value) (size : Nat) (p : USize) : M Value := do
  if let some a := set then return ← setV a p v size
  match ← cdata? v with
  | none =>
    if let some s ← stg? t then if let some a := (← s.get).set then return ← setV a p v size
    match v.prim with
    | .tuple a =>
      let o ← try call t a catch e => extendError (excT "RuntimeError") s!"({← clsName t}) " e
      store t set o size p
    | _ =>
      if v matches .none then if ← ofMeta t pointerMeta then
        poke64 p 0
        return .none
      typeError s!"expected {← clsName t} instance, got {← typeName v}"
  | some src =>
    let bad {α : Type} : M α := do typeError s!"incompatible types, {← typeName v} instance instead of {← clsName t} instance"
    if ← isInstance v t then
      memWrite p (← memRead (← (← src.get).loc.at) size)
      return ← kept v
    if (← ofMeta t pointerMeta) && (← isA v arrayT) then
      let some p1 ← stgOf? v | bad
      let p1 ← p1.get
      let p2 ← (← stg t).get
      if !(← p1.proto.is p2.proto) then bad
      poke64 p (← (← src.get).loc.at)
      return .tuple #[← kept v, v]
    bad

def setItem (dst t : Value) (set : Option Acc) (v : Value) (index : Int) (size : Nat) (l : Loc) : M Unit := do
  discard <| cdata dst (typeError "not a ctype instance")
  let keep ← store t set v size (← l.at)
  keepRef dst index keep

-- ============================================================
-- Arguments
-- ============================================================

def carg (tag : Char) (ffi : USize) (val : ByteArray) (obj : Value) (copy : ByteArray := .empty) (own : Value := .unbound) : BaseIO Value := do
  mkInst0 cargT ({ tag, ffi, val, obj, copy, own } : CArg)
def ptrArg (tag : Char) (p : USize) (obj : Value) : M Value := do
  let b ← room 16
  poke64 (← dataPtr b) p
  carg tag (← ptrType) b obj
def cargOf? (v : Value) : BaseIO (Option CArg) := do
  match v with
  | .obj c _ (.opq u) => if isCls c cargT then return some (← (u.ref CArg).get) else return none
  | _ => return none

/-- How an instance is passed. -/
def paramOf (v : Value) (s : Stg) : M CArg := do
  let d ← (← cdata v).get
  let p ← d.loc.at
  let b ← room 16
  let q ← dataPtr b
  match s.kind with
  | .struct =>
    if d.size > 8 then
      let (m, r) ← alloc d.size
      memWrite r (← memRead p d.size)
      poke64 q r
      return { tag := 'V', ffi := s.ffi, val := b, obj := v, copy := m }
    poke64 q p
    return { tag := 'V', ffi := s.ffi, val := b, obj := v }
  | .simple =>
    let some t := s.proto.text? | typeError "no type code"
    let ch := t.toList.headD '\x00'
    memWrite q (← memRead p (min 16 d.size))
    return { tag := ch, ffi := ← ffiType (ffiName ch), val := b, obj := v }
  | .array => poke64 q p; return { tag := 'P', ffi := ← ptrType, val := b, obj := v }
  | _ => poke64 q (← peek p); return { tag := 'P', ffi := ← ptrType, val := b, obj := v }

partial def convParam (v : Value) (index : Nat) : M CArg := do
  if let some s ← stgOf? v then return ← paramOf v (← s.get)
  if let some a ← cargOf? v then return a
  let b ← room 16
  let q ← dataPtr b
  match v.prim with
  | .int n =>
    if n ≥ 2 ^ 64 || n < -(2 ^ 63 : Nat) then raise "OverflowError" "int too long to convert"
    poke32 q (n % 0x100000000).toNat.toUInt32
    return { tag := 'i', ffi := ← ffiType "sint32", val := b }
  | .bool x =>
    poke32 q (if x then 1 else 0)
    return { tag := 'i', ffi := ← ffiType "sint32", val := b }
  | .bytes x =>
    let (o, p) ← cbytes x
    poke64 q p
    return { tag := 'z', ffi := ← ptrType, val := b, obj := .bytes o }
  | .str s | .wide s =>
    let w ← fresh (wide s ++ leBytes 0 4)
    poke64 q (← dataPtr w)
    return { tag := 'Z', ffi := ← ptrType, val := b, copy := w }
  | _ =>
    if v matches .none then return { tag := 'P', ffi := ← ptrType, val := b }
    if let some a ← tryAttr v "_as_parameter_" then
      return ← recurse " while processing _as_parameter_" (convParam a index)
    typeError s!"Don't know how to convert parameter {index}"

-- ============================================================
-- Calls
-- ============================================================

/-- `ffi_call`, with `errno` set before if asked to; its value afterwards. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define __errno_location __error\n%:endif\n extern int* __errno_location(void); int* e_ = __errno_location(); int s_ = *e_; *e_ = #5 ? (int)#6 : 0; ((void(*)(size_t,size_t,size_t,size_t))#1)(#2,#3,#4,#7); uint32_t r_ = (uint32_t)*e_; *e_ = s_; r_; })"]
private opaque ffiCall (fn cif target res : USize) (use e : UInt32) (args : USize) : BaseIO UInt32
@[extern c inline "({\n%:ifdef __APPLE__\n%:define __errno_location __error\n%:endif\n extern int* __errno_location(void); (uint32_t)*__errno_location(); })"] private opaque getErrno (u : Unit) : BaseIO UInt32
@[extern c inline "({\n%:ifdef __APPLE__\n%:define __errno_location __error\n%:endif\n extern int* __errno_location(void); *__errno_location() = (int)#1; lean_box(0); })"] private opaque putErrno (v : UInt32) : BaseIO Unit

def swapErrno (v : UInt32) : BaseIO UInt32 := ownErrno.modifyGet fun old => (old, v)

/-- Exceptions raised by our own C functions. -/
initialize pending : Cell (Option Value) ← mkCell none

def defaultAbi : Nat := if (System.Platform.target.splitOn "x86_64").length > 1 then 2 else 1

def ptrArray (a : Array USize) : BaseIO ByteArray := do
  let b ← room (8 * a.size + 8)
  let p ← dataPtr b
  for h : i in [0:a.size] do poke64 (p + 8 * i.toUSize) a[i]
  return b

def callPointer (flags : Nat) (target : USize) (args : Array CArg) (rtype : USize) (res : USize) (fixed : Nat) : M Unit := do
  if ← pinned.get then (← pinSync.get)
  let link ← if has flags pythonapiF then link? else pure none
  let mut vals := #[]
  for a in args do
    -- made before the C API started
    if link.isSome && a.tag == 'O' then
      let q ← dataPtr a.val
      if let some v := (← objs.get)[(← peek q).toNat]? then poke64 q (← objPtr v)
    let p ← dataPtr a.val
    vals := vals.push (← if (← ffiKind a.ffi) == 13 then peek p else pure p)
  let types ← ptrArray (args.map (·.ffi))
  let values ← ptrArray vals
  let cif ← room 64
  let r ← if fixed != 0 && args.size > fixed then
      ci "ffi_prep_cif_var" #[.b cif, .i defaultAbi, .i fixed, .i args.size, .p rtype, .b types]
    else ci "ffi_prep_cif" #[.b cif, .i defaultAbi, .i args.size, .p rtype, .b types]
  if r != 0 then raise "RuntimeError" (if fixed != 0 && args.size > fixed then "ffi_prep_cif_var failed" else "ffi_prep_cif failed")
  let some fn ← sym? "ffi_call" | raise "NotImplementedError" "ffi_call() is not available on this platform"
  let cp ← dataPtr cif
  let vp ← dataPtr values
  let use : UInt32 := if has flags useErrnoF then 1 else 0
  let e ← if use == 1 then ownErrno.get else pure 0
  let e' ← if has flags pythonapiF then
      match link with
      | none => (ffiCall fn cp target res use e vp : BaseIO UInt32)
      | some l => do
        let r ← mkCell (0 : UInt32)
        l.around do r.set (← ffiCall fn cp target res use e vp)
        r.get
    else do
      let was ← getErrno ()
      discard <| callOut fn cp target res vp (e := if use == 1 then e else 0)
      putErrno was
      pure (← errno).toUInt32
  if use == 1 then discard <| swapErrno e'
  keepB (args.map (·.val) ++ args.map (·.copy) |>.push types |>.push values |>.push cif)
  keepV (args.map (·.obj))
  keepV (args.map (·.own))
  if has flags pythonapiF then
    if let some x := ← pending.get then
      pending.set none
      throw x
    if let some l := link then if let some x := ← l.err then throw x

def resultOf (restype : Value) (p : USize) (checker : Value) : M Value := do
  if restype matches .unbound then return .int (← peek32 p).toInt32.toInt
  if restype matches .none then return .none
  let some s ← stg? restype | return ← call restype #[.int (← peek32 p).toInt32.toInt]
  let s ← s.get
  let simple ← simpleInstance restype
  let v ← match s.get with
    | some a => if simple then fromBase restype .unbound 0 { off := p } else getV a p s.size (own := true)
    | none => fromBase restype .unbound 0 { off := p }
  if checker matches .unbound then return v
  call checker #[v]

def ffiOf (t : Value) : M USize := do
  match ← stg? t with | some s => return (← s.get).ffi | none => ffiType "sint32"

def callProc (target : USize) (args : Array Value) (flags : Nat) (convs : Option (Array Value)) (restype checker : Value) : M Value := do
  if args.size > 1024 then throw (← call argErr #[mkText s!"too many arguments ({args.size}), maximum is 1024"])
  let convs := convs.getD #[]
  let mut as := #[]
  for h : i in [0:args.size] do
    let v := args[i]
    let a ← try
        match convs[i]? with
        | some f => do convParam (← call f #[v]) (i + 1)
        | none => convParam v (i + 1)
      catch e => extendError argErr s!"argument {i + 1}: " e
    as := as.push a
  let rtype ← if restype matches .none then ffiType "void" else ffiOf restype
  let (mem, res) ← alloc (max (← peek rtype).toNat 16)
  callPointer flags target as rtype res convs.size
  let v ← resultOf restype res checker
  touch1 mem
  return v

-- ============================================================
-- Functions called by C
-- ============================================================

structure Thunk where
  key : USize
  /-- Memory of the closure, and address of its code. -/
  closure : USize := 0
  code : USize := 0
  cif : ByteArray := .empty
  types : ByteArray := .empty
  flags : Nat
  converters : Array Value
  callable : Value
  restype : Value
  set : Option Acc
instance : Nonempty Thunk := ⟨⟨0, 0, 0, .empty, .empty, 0, #[], .none, .none, none⟩⟩

/-- Addresses of the states of the closures; each one is there until its owner dies. -/
initialize thunks : Cell (Std.TreeMap USize USize) ← mkCell {}
initialize nextThunk : Cell USize ← mkCell 1

initialize leaked : Cell (Array Value) ← mkCell #[]
def unraisable (e : Value) (msg : String) (f : Value) : BaseIO Unit := do (← unraisableHook.get) e s!"Exception ignored {msg}" f

def runCallback (t : Thunk) (res args : USize) (en : UInt32) : BaseIO UInt32 := do
  let build : M (Array Value) := do
    let mut a := #[]
    for h : i in [0:t.converters.size] do
      let k := t.converters[i]
      let p ← peek (args + 8 * i.toUSize)
      let some s ← stg? k | typeError s!"cannot build parameter of type {← reprV k}"
      let s ← s.get
      match s.get with
      | some g => if !(← simpleInstance k) then a := a.push (← getV g p s.size); continue
      | none => pure ()
      let v ← call k #[]
      let some d ← cdata? v | typeError s!"{← reprV k} returned unexpected result of type {← typeName v}"
      memWrite (← (← d.get).loc.at) (← memRead p s.size)
      a := a.push v
    return a
  let args ← match ← build.toBaseIO with
    | .ok a => pure a
    | .error e => unraisable e "while creating argument for ctypes callback function" t.callable; return en
  let use := has t.flags useErrnoF
  let mut en := en
  if use then en ← swapErrno en
  let r ← (call t.callable args : M Value).toBaseIO
  if let .error e := r then unraisable e "on calling ctypes callback function" t.callable
  if use then en ← swapErrno en
  if let .ok v := r then if let some a := t.set then
    match ← (setV a res v 0 : M Value).toBaseIO with
    | .error e => unraisable e "on converting result of ctypes callback function" t.callable
    | .ok keep =>
      if a.code == 'O' then if let some l := ← link? then l.inc (← peek res)
      if a.code != 'O' && !(keep matches .none) then
        -- the caller has no way to tell when it is done with the memory
        leaked.modify (·.push keep)
        match ← (issue "RuntimeWarning" "memory leak in callback function." : M Unit).toBaseIO with
        | .ok _ => pure ()
        | .error e => unraisable e "on converting result of ctypes callback function" t.callable
  return en

@[export lp_ct_closure] def closureCb (_cif res args key : USize) : BaseIO UInt32 := do
  let en ← getErrno ()
  let en ← withTurn fun _ => do match (← thunks.get).get? key with
    | none => pure en
    | some a => do
      let link ← link?
      if let some l := link then discard <| l.enter.toBaseIO
      let en ← runCallback (← ((← revive a).ref Thunk).get) res args en
      if let some l := link then l.leave
      pure en
  putErrno en
  return 0

@[extern c inline "({ extern uint32_t lp_ct_closure(size_t,size_t,size_t,size_t); (size_t)lp_ct_closure; })"]
private opaque closureAddr (u : Unit) : BaseIO USize

def newThunk (f : Value) (argtypes : Array Value) (restype : Value) (flags : Nat) : M Value := do
  let key ← nextThunk.modifyGet fun k => (k, k + 1)
  let out ← room 8
  let w ← c "ffi_closure_alloc" #[.i 128, .b out]
  if w == 0 then outOfMemory
  let mut t : Thunk := { key, closure := usz w, code := (u64 out 0).toUSize, flags, converters := argtypes, callable := f, restype, set := none }
  let mut rt : USize := 0
  if restype matches .none then rt ← ffiType "void"
  else
    let set ← match ← stg? restype with | some s => pure (← s.get).set | none => pure none
    if set.isNone then
      discard <| c "ffi_closure_free" #[.p t.closure]
      typeError "invalid result type for callback function"
    t := { t with set }
    rt ← ffiOf restype
  let types ← ptrArray (← argtypes.mapM ffiOf)
  let cif ← room 64
  t := { t with types, cif }
  let r ← ci "ffi_prep_cif" #[.b cif, .i defaultAbi, .i argtypes.size, .p rt, .b types]
  if r != 0 then raise "RuntimeError" s!"ffi_prep_cif failed with {r}"
  let r ← ci "ffi_prep_closure_loc" #[.p t.closure, .b cif, .p (← closureAddr ()), .p key, .p t.code]
  if r != 0 then raise "RuntimeError" s!"ffi_prep_closure failed with {r}"
  let u ← mkU t
  thunks.modify (·.insert key u.raw)
  lentCalls.modify (· + 1)
  newObj thunkT (.opq u)

-- ============================================================
-- Creation of the types
-- ============================================================

def className (v : Value) : BaseIO String := do if v matches .cls _ then clsName v else typeName v
def typeNew (a : Array Value) (kw : Kw) : M Value := do callKw (← getattr typeT "__new__") a kw
def ownAttr (t : Value) (n : String) : BaseIO (Option Value) := do
  let .cls r := t | return none
  return (← rdDict (← rdCls r).ns).getStr? n
/-- An `ffi_type` of ours. -/
def ownFfi (size align : Nat) (elems : USize) : BaseIO (ByteArray × USize) := do
  let b ← room 24
  let p ← dataPtr b
  poke64 p size.toUSize
  poke16 (p + 8) align.toUInt16
  poke16 (p + 10) 13
  poke64 (p + 16) elems
  return (b, p)
def shapeText (s : Array Nat) : String := if s.isEmpty then "" else "(" ++ ",".intercalate (s.toList.map toString) ++ ")"

def isArrayType (t : Value) : BaseIO Bool := ofMeta t arrayMeta
def codeOfProto (s : Stg) : Option Char := match s.proto with | .str p | .wide p => p.toList.head? | _ => none

/-- Descriptor of the next field; `st` is the open bit field (size, position), then size, offset and alignment so far. -/
def newField (desc : Value) (index bits : Nat) (st : Nat × Nat) (size offset : Nat) (pack : Nat) (big : Bool) : M (CField × (Nat × Nat) × Nat × Nat × Nat) := do
  let some d ← stg? desc | typeError "has no _stginfo_"
  let d ← d.get
  let mut (fs, ofs) := st
  let mut size := size
  let mut offset := offset
  let kind : Nat := if bits != 0 && fs != 0 && d.size * 8 ≤ fs && ofs + bits ≤ fs then 2
    else if bits != 0 && fs != 0 && d.size * 8 ≥ fs && ofs + bits ≤ d.size * 8 then 3
    else if bits != 0 then 1 else 0
  if kind == 1 then ofs := 0; fs := d.size * 8
  if kind == 0 then ofs := 0; fs := 0
  let mut f : CField := { offset := 0, size := 0, index, proto := desc }
  if ← isArrayType desc then
    let some e ← stg? d.proto | typeError "has no _stginfo_"
    match (← e.get).get with
    | some ⟨'c', _⟩ => f := { f with get := some { code := 's' }, set := some { code := 's' } }
    | some ⟨'u', _⟩ => f := { f with get := some { code := 'U' }, set := some { code := 'U' } }
    | _ => pure ()
  let place (fs ofs : Nat) : Nat := (bits <<< 16) + (if big then fs - ofs - bits else ofs)
  let align := if pack != 0 then min pack d.align else d.align
  if kind ≤ 1 then
    if kind == 1 then
      f := { f with size := place fs ofs }
      ofs := bits
    if align != 0 && offset % align != 0 then
      let delta := align - offset % align
      size := size + delta
      offset := offset + delta
    if bits == 0 then f := { f with size := d.size }
    size := size + d.size
    f := { f with offset }
    offset := offset + d.size
  else
    if kind == 3 then
      offset := offset + (d.size - fs / 8)
      size := size + (d.size - fs / 8)
      fs := d.size * 8
    f := { f with size := place fs ofs, offset := offset - d.size }
    ofs := ofs + bits
  return (f, (fs, ofs), size, offset, if kind ≤ 1 then align else 0)

def fieldOf? (v : Value) : Option (Cell CField) := match v with
  | .obj c _ (.opq u) => if isCls c fieldT then some (u.ref CField) else none
  | _ => none

partial def makeFields (t : Value) (d : CField) (index offset : Nat) : M Unit := do
  let fields ← seq (← getattr d.proto "_fields_") "_fields_ must be a sequence"
  for pair in fields do
    let p ← match pair.prim with | .tuple p => pure p | _ => typeError s!"argument must be a sequence, not {← typeName pair}"
    if p.size < 2 || p.size > 3 then typeError s!"function takes at least 2 arguments ({p.size} given)"
    let some name := p[0]!.prim.text? | typeError s!"attribute name must be string, not '{← typeName p[0]!}'"
    let some fc := fieldOf? (← getattr d.proto name) | typeError "unexpected type"
    let f ← fc.get
    if f.anonymous then makeFields t f (index + f.index) (offset + f.offset)
    else setattr t name (← mkInst fieldT { f with offset := f.offset + offset, index := f.index + index })
where
  seq (v : Value) (msg : String) : M (Array Value) := do
    if (← special v "__iter__").isNone && (← special v "__getitem__").isNone then typeError msg
    toArr v

def makeAnonymous (t : Value) : M Unit := do
  let some names ← tryAttr t "_anonymous_" | return
  if (← special names "__iter__").isNone && (← special names "__getitem__").isNone then typeError "_anonymous_ must be a sequence"
  for n in ← toArr names do
    let some name := n.prim.text? | typeError s!"attribute name must be string, not '{← typeName n}'"
    let some fc := fieldOf? (← getattr t name) | raise "AttributeError" s!"'{name}' is specified in _anonymous_ but not in _fields_"
    fc.modify ({ · with anonymous := true })
    let f ← fc.get
    makeFields t f f.index f.offset

/-- Compute the layout of a structure or union from `_fields_`. -/
def updateStg (t fields : Value) (isStruct : Bool) : M Unit := do
  let big := (← tryAttr t "_swappedbytes_").isSome
  let pack ← match ← tryAttr t "_pack_" with
    | none => pure 0
    | some v => do
      let bad {α : Type} : M α := valueError "_pack_ must be a non-negative integer"
      let n ← try cInt v catch e => if (← isExc e "TypeError") || (← isExc e "OverflowError") then bad else throw e
      if n < 0 then bad
      pure n.toNat
  let len ← try pyLen fields catch e => if ← isExc e "TypeError" then typeError "'_fields_' must be a sequence of pairs" else throw e
  let some sc ← stg? t | typeError "ctypes state is not initialized"
  let s0 ← sc.get
  if has s0.flags isFinal then raise "AttributeError" "_fields_ is final"
  let base ← match ← stg? (← tpBase t) with | some b => pure (some (← b.get)) | none => pure none
  let mut flags := s0.flags
  if let some b := base then flags := flags ||| (b.flags &&& (hasUnion ||| hasBitfield))
  if !isStruct then flags := flags ||| hasUnion
  let mut size := (base.map (·.size)).getD 0
  let mut offset := size
  let mut align := (base.map (·.align)).getD 0
  let mut total := if align == 0 then 1 else align
  let mut unionSize := 0
  let mut elems := (base.map (·.elems)).getD #[]
  let mut held := (base.map (·.held)).getD #[]
  let baseLen := (base.map (·.length)).getD 0
  let mut format := if isStruct then "T{" else "B"
  sc.modify ({ · with format, flags })
  let mut open' := (0, 0)
  let mut arrays := false
  let mut plain := elems
  let mut descs := #[]
  for i in [0:len] do
    let bad {α : Type} : M α := typeError "'_fields_' must be a sequence of (name, C type) pairs"
    let pair ← try getitem fields (.int i) catch _ => bad
    let .tuple p := pair.prim | bad
    if p.size < 2 || p.size > 3 then bad
    let some name := p[0]!.prim.text? | bad
    let desc := p[1]!
    let bits : Int ← if p.size == 3 then (try cInt p[2]! catch _ => bad) else pure 0
    if ← isArrayType desc then arrays := true
    let some dc ← stg? desc | typeError s!"second item in _fields_ tuple (index {i}) must be a C type"
    let d ← dc.get
    descs := descs.push desc
    plain := plain.push d.ffi
    if has d.flags (isPointer ||| hasPointer) then flags := flags ||| hasPointer
    flags := flags ||| (d.flags &&& (hasUnion ||| hasBitfield))
    finalize dc
    if p.size == 3 then
      flags := flags ||| hasBitfield
      let k ← ffiKind d.ffi
      if !(k ≥ 5 && k ≤ 12) || d.get == some { code := 'c' } || d.get == some { code := 'u' } then
        typeError s!"bit fields not allowed for type {← className desc}"
      if bits ≤ 0 || bits > d.size * 8 then valueError "number of bits invalid for bit field"
    let last := size
    if !isStruct then size := 0; offset := 0; align := 0
    let (f, o, sz, ofs, al) ← newField desc i bits.toNat open' size offset pack big
    open' := o
    size := sz
    offset := ofs
    if al != 0 then align := al
    if isStruct then
      if f.offset > last then format := format ++ padding (f.offset - last)
      format := format ++ shapeText d.shape ++ d.format ++ ":" ++ name ++ ":"
    else unionSize := max size unionSize
    total := max align total
    setattr t name (← mkInst fieldT f)
  if !isStruct then size := unionSize
  let aligned := (size + total - 1) / total * total
  if isStruct then
    if aligned > size then format := format ++ padding (aligned - size)
    format := format ++ "}"
  -- small arrays in structures passed in registers are seen as structures; ARM64 has four registers for floats
  elems := plain
  if arrays && size ≤ plat 16 32 then
    elems := (base.map (·.elems)).getD #[]
    for desc in descs do
      let d ← (← stg desc).get
      if ← isArrayType desc then
        let e ← (← stg d.proto).get
        let es ← ptrArray (Array.replicate d.length e.ffi)
        let (m, p) ← ownFfi (d.length * (← peek e.ffi).toNat) (← peek16 (e.ffi + 8)).toNat (← dataPtr es)
        held := (held.push es).push m
        elems := elems.push p
      else elems := elems.push d.ffi
  let table ← ptrArray elems
  held := held.push table
  let s ← sc.get
  let p := s.ffi
  poke64 p aligned.toUSize
  poke16 (p + 8) total.toUInt16
  poke16 (p + 10) 13
  poke64 (p + 16) (← dataPtr table)
  if has s.flags isFinal then raise "AttributeError" "Structure or union cannot contain itself"
  sc.set { s with size := aligned, align := total, length := baseLen + len, elems, held, format, flags := flags ||| isFinal }
  makeAnonymous t
where
  padding (n : Nat) : String := if n == 1 then "x" else s!"{n}x"

def structNew (isStruct : Bool) (a : Array Value) (kw : Kw) : M Value := do
  let t ← typeNew a kw
  if (← ownAttr t "_abstract_").isSome then return t
  let (mem, ffi) ← ownFfi 0 0 0
  setStg t { kind := .struct, ffi, mem, flags := if isStruct then 0 else hasUnion }
  match ← ownAttr t "_fields_" with
  | some f => setattr t "_fields_" f
  | none =>
    if let some b ← stg? (← tpBase t) then
      let s ← b.get
      let (mem, ffi) ← ownFfi s.size s.align (← match s.held.back? with | some h => dataPtr h | none => pure 0)
      setStg t { s with mem, ffi, flags := s.flags &&& (0xFFFF ^^^ isFinal) }
      finalize b
  return t

def setProto (s : Stg) (t : Value) : M Stg := do
  if !(t matches .cls _) then typeError "_type_ must be a type"
  if (← stg? t).isNone then typeError "_type_ must have storage info"
  return { s with proto := t }

def pointerNew (a : Array Value) (kw : Kw) : M Value := do
  let mut s : Stg := { kind := .pointer, size := 8, align := 8, length := 1, ffi := ← ptrType, flags := isPointer }
  let .dict ns := (a[3]?.getD Value.none).prim | typeNew a kw
  if let some p := (← rdDict ns).getStr? "_type_" then
    s ← setProto s p
    let i ← (← stg p).get
    s := { s with format := "&" ++ shapeText i.shape ++ i.format }
  let t ← typeNew a kw
  setStg t s
  return t

def arrayNew (a : Array Value) (kw : Kw) : M Value := do
  let t ← typeNew a kw
  let some l ← tryAttr t "_length_" | raise "AttributeError" "class must define a '_length_' attribute"
  let n : Int ← match l.prim with
    | .int n => pure n
    | .bool b => pure (if b then 1 else 0)
    | _ => typeError "The '_length_' attribute must be an integer"
  if n < 0 then valueError "The '_length_' attribute must not be negative"
  if n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "The '_length_' attribute is too large"
  let some e ← tryAttr t "_type_" | raise "AttributeError" "class must define a '_type_' attribute"
  let some i ← stg? e | typeError "_type_ must have storage info"
  let i ← i.get
  let n := n.toNat
  if n * i.size > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "array too large"
  setStg t { kind := .array, size := i.size * n, align := i.align, length := n, shape := #[n] ++ i.shape, format := i.format, ffi := ← ptrType
             proto := e, flags := if has i.flags (isPointer ||| hasPointer) then hasPointer else 0 }
  let noDel (x : Value) : M Unit := do if x matches .unbound then typeError "can't delete attribute"
  if i.get == some { code := 'c' } then
    regGet t "raw" (fun v => do let d ← (← cdata v).get; return .bytes (← memRead (← d.loc.at) d.size)) (some fun v x => do
      if x matches .unbound then raise "AttributeError" "cannot delete attribute"
      let some b ← bytesOf? x | typeError s!"a bytes-like object is required, not '{← typeName x}'"
      let d ← (← cdata v).get
      if b.size > d.size then valueError "byte string too long"
      memWrite (← d.loc.at) b)
    regGet t "value" (fun v => do let d ← (← cdata v).get; return .bytes (upToNul (← memRead (← d.loc.at) d.size))) (some fun v x => do
      noDel x
      let .bytes b := x.prim | typeError s!"bytes expected instead of {← typeName x} instance"
      let d ← (← cdata v).get
      if b.size > d.size then valueError "byte string too long"
      memWrite (← d.loc.at) (if b.size < d.size then b.push 0 else b))
  if i.get == some { code := 'u' } then
    regGet t "value" (fun v => do let d ← (← cdata v).get; getV { code := 'U' } (← d.loc.at) d.size) (some fun v x => do
      noDel x
      let some s := x.prim.text? | typeError s!"unicode string expected instead of {← typeName x} instance"
      let d ← (← cdata v).get
      if lenP s > d.size / 4 then valueError "string too long"
      memWrite (← d.loc.at) (if lenP s < d.size / 4 then wide s ++ leBytes 0 4 else wide s))
  return t

def simpleChars : String := "cbBhHiIlLdfuzZqQPXOv?g"
def formatOf (ch : Char) (big : Bool) : String :=
  (if big then ">" else "<") ++ (match ch with | 'l' => "q" | 'L' => "Q" | c => c.toString)
def simpleNew (a : Array Value) (kw : Kw) : M Value := do
  let t ← typeNew a kw
  let some p ← tryAttr t "_type_" | raise "AttributeError" "class must define a '_type_' attribute"
  let some proto := p.prim.text? | typeError "class must define a '_type_' string attribute"
  let [ch] := proto.toList | valueError "class must define a '_type_' attribute which must be a string of length 1"
  if !simpleChars.contains ch then
    raise "AttributeError" s!"class must define a '_type_' attribute which must be\na single character string containing one of '{simpleChars}'."
  if ch == 'X' then valueError s!"_type_ '{proto}' not supported"
  let ffi ← ffiType (ffiName ch)
  let acc : Acc := { code := ch }
  let s : Stg := { kind := .simple, size := (← peek ffi).toNat, align := (← peek16 (ffi + 8)).toNat, ffi, get := some acc, set := some acc
                   format := formatOf ch false, proto := mkText proto
                   flags := if isCls (← tpBase t) simpleT && "zZPsXO".contains ch then isPointer else 0 }
  setStg t s
  if isCls (a[0]?.getD Value.none) simpleMeta && "dfhHiIlLqQ".contains ch then
    let some name := a[1]!.prim.text? | return t
    let .dict ns := a[3]!.prim | return t
    let sw ← typeNew (#[a[0]!, mkText (name ++ "_be"), a[2]!, .dict (← mkU { (← rdDict ns) with guard := none, fwd := none })] ++ a.extract 4 a.size) kw
    setStg sw { s with get := some { acc with sw := true }, set := some { acc with sw := true }, format := formatOf ch true, flags := 0 }
    setattr t "__ctype_be__" sw
    setattr t "__ctype_le__" t
    setattr sw "__ctype_le__" t
    setattr sw "__ctype_be__" sw
  return t

def convertersOf (v : Value) : M (Array Value) := do
  let ts ← try toArr v catch _ => typeError "_argtypes_ must be a sequence of types"
  if ts.size > 1024 then throw (← call argErr #[mkText s!"_argtypes_ has too many arguments ({ts.size}), maximum is 1024"])
  let mut out := #[]
  for h : i in [0:ts.size] do
    let some f ← tryAttr ts[i] "from_param" | typeError s!"item {i + 1} in _argtypes_ has no from_param method"
    out := out.push f
  return out
def checkRestype (v : Value) (what : String) : M Value := do
  if !(v matches .none) && (← stg? v).isNone && !(← isCallable v) then typeError s!"{what} must be a type, a callable, or None"
  return (← tryAttr v "_check_retval_").getD .unbound

def funcNew (a : Array Value) (kw : Kw) : M Value := do
  let t ← typeNew a kw
  let mut s : Stg := { kind := .func, size := 8, align := 8, length := 1, format := "X{}", ffi := ← ptrType }
  let fl ← match ((← ownAttr t "_flags_").getD .none).prim with
    | .int n => pure n
    | _ => typeError "class must define _flags_ which must be an integer"
  s := { s with flags := (fl % 0x100000000).toNat ||| isPointer }
  if let some x ← ownAttr t "_argtypes_" then
    s := { s with converters := some (← convertersOf x), argtypes := x }
  if let some x ← ownAttr t "_restype_" then
    s := { s with checker := ← checkRestype x "_restype_", restype := x }
  setStg t s
  return t

/-- Array types already made, with a weak reference to them. -/
initialize arrayCache : Cell (Std.HashMap (Nat × Nat) Value) ← mkCell {}
def refTo (w : Value) : BaseIO (Option Value) := do
  match w with | .obj _ _ (.weak r) => weakGet (← (r.ref WeakData).get) | _ => return none
def arrayOf (t : Value) (n : Int) : M Value := do
  if n < 0 then valueError s!"Array length must be >= 0, not {n}"
  let key := ((← idOf t), n.toNat)
  if let some w := (← arrayCache.get)[key]? then
    if let some r ← refTo w then
      if let some s ← stg? r then if (← (← s.get).proto.is t) then return r
  if !(t matches .cls _) then typeError "Expected a type object"
  if (← arrayCache.get).size % 256 == 255 then
    let mut m := {}
    for (k, w) in (← arrayCache.get).toArray do if (← refTo w).isSome then m := m.insert k w
    arrayCache.set m
  let r ← call arrayMeta #[mkText s!"{← clsName t}_Array_{n}", .tuple #[arrayT], .dict (← mkU (Dict.ofStrs [("_length_", .int n), ("_type_", t)]))]
  arrayCache.modify (·.insert key (.none))
  let w ← mkWeak weakT r .none
  arrayCache.modify (·.insert key w)
  return r

-- ============================================================
-- Methods of the types
-- ============================================================

def fromAddress (t v : Value) : M Value := do
  match v.prim with
  | .int n => atAddress t (usz n)
  | .bool b => atAddress t (if b then 1 else 0)
  | _ => typeError "integer expected"
def fromBuffer (t : Value) (a : Array Value) : M Value := do
  let s ← (← stg t).get
  let off ← if a[1]! matches .unbound then pure 0 else ssize a[1]!
  let mv ← call mviewT #[a[0]!]
  let .mview r := mv | typeError "expected a memoryview"
  let m ← (r.ref MView).get
  if m.ro then typeError "underlying buffer is not writable"
  if !m.cContig && m.nbytes != 0 then typeError "underlying buffer is not C contiguous"
  if off < 0 then valueError "offset cannot be negative"
  if (s.size : Int) > (m.nbytes : Int) - off then valueError s!"Buffer size too small ({m.nbytes} instead of at least {s.size + off} bytes)"
  let loc : Loc ← match m.store with
    | .cell u => do
      askPlace u
      pure { src := some u, off := usz (m.off + off) }
    | .mem r => match r.addr with
      | some p => pure { off := (← p) + usz (m.off + off) }
      | none => raise "NotImplementedError" "from_buffer() is not supported for this object"
    | .const _ => typeError "underlying buffer is not writable"
  audit "ctypes.cdata/buffer" #[.int (toI (← loc.at)), .int m.nbytes, .int off]
  audit "ctypes.cdata" #[.int (toI (← loc.at))]
  let v ← atLoc t loc
  keepRef v (-1) mv
  return v
def fromBufferCopy (t : Value) (a : Array Value) : M Value := do
  let s ← (← stg t).get
  -- the buffer is in use while the offset is converted, and read after
  let m ← needBuf a[0]!
  let off ← if a[1]! matches .unbound then pure 0 else ssize a[1]!
  let b ← m.bytes
  if off < 0 then valueError "offset cannot be negative"
  if (s.size : Int) > (b.size : Int) - off then valueError s!"Buffer size too small ({b.size} instead of at least {s.size + off} bytes)"
  audit "ctypes.cdata/buffer" #[.int (toI (← dataPtr b)), .int b.size, .int off]
  let v ← newData t
  memWrite (← adr v) (b.extract off.toNat (off.toNat + s.size))
  Gc.hold m
  return v

def handle (dll : Value) : M USize := do
  match (← getattr dll "_handle").prim with
  | .int n => return usz n
  | .bool b => return if b then 1 else 0
  | _ => typeError "the _handle attribute of the second argument must be an integer"
/-- Address of a symbol, or the message of the loader. -/
def lookup (h : USize) (name : ByteArray) : M (USize × String) := do
  discard <| c "dlerror"
  let p ← c "dlsym" #[.p h, z name]
  if p != 0 then
    if !(← linked.get) then if name.data.extract 0 2 == #[80, 121] || name.data.extract 0 3 == #[95, 80, 121] then
      -- a symbol of this program, not of a library that has its own
      if let some q ← sym? (String.fromUTF8! name) then if q == usz p then if let some l := ← cLink.get then l.start
    return (usz p, "")
  let e ← c "dlerror"
  if e == 0 then return (0, "")
  return (0, fsDecode (← cstrAt (usz e)))
def inDll (t : Value) (a : Array Value) : M Value := do
  let some name := a[1]!.prim.text? | typeError s!"in_dll() argument 2 must be str, not {← typeName a[1]!}"
  if name.contains '\x00' then valueError "embedded null character"
  audit "ctypes.dlsym" #[a[0]!, a[1]!]
  let (p, msg) ← lookup (← handle a[0]!) name.toUTF8
  if p == 0 then valueError (if msg.isEmpty then s!"symbol '{name}' not found" else msg)
  atAddress t p

partial def fromParam (t v : Value) : M Value := do
  if ← isInstance v t then return v
  if let some a ← cargOf? v then
    if let some s ← stg? t then if !(a.obj matches .unbound) then
      let s ← s.get
      if s.proto matches .cls _ then if ← isInstance a.obj s.proto then return v
    typeError s!"expected {← clsName t} instance instead of pointer to {← if a.obj matches .unbound then pure "???" else typeName a.obj}"
  if let some x ← tryAttr v "_as_parameter_" then return ← recurse " while processing _as_parameter_" (fromParam t x)
  typeError s!"expected {← clsName t} instance instead of {← typeName v}"

def byref (v : Value) (offset : Int := 0) : M Value := do ptrArg 'P' ((← adr v) + usz offset) v

def pointerFromParam (t v : Value) : M Value := do
  if v matches .none then return v
  let s ← (← stg t).get
  if ← isInstance v s.proto then return ← byref v
  if (← isA v pointerT) || (← isA v arrayT) then
    if let some i ← stgOf? v then if ← isSubclass (← i.get).proto s.proto then return v
  fromParam t v

/-- Pointer or array of characters, or a reference to a character. -/
def pointsTo (v : Value) (ch : Char) : M Bool := do
  let isCh (t : Value) : BaseIO Bool := do match ← stg? t with | some s => return (← s.get).set == some { code := ch } | none => return false
  if (← isA v arrayT) || (← isA v pointerT) then
    if let some s ← stgOf? v then return ← isCh (← s.get).proto
  if let some a ← cargOf? v then return ← isCh (typeOf a.obj)
  return false
def valueArg (ch : Char) (v : Value) : M Value := do
  let b ← room 16
  if ch == 'O' then if let some l := ← link? then
    let p ← l.ref v
    poke64 (← dataPtr b) p
    return ← carg ch (← ffiType (ffiName ch)) b v (own := ← newObj heldT (.opq (← mkU p)))
  let obj ← setV { code := ch } (← dataPtr b) v
  carg ch (← ffiType (ffiName ch)) b obj

partial def simpleFromParam (t v : Value) : M Value := do
  -- `c_char_p`, `c_wchar_p` and `c_void_p` accept more
  let mut k := t
  while !(k matches .none) && !isCls (← tpBase k) simpleT do k ← tpBase k
  let ch ← match ← stg? k with | some s => (do return codeOfProto (← s.get)) | none => pure none
  match ch with
  | some 'z' => text 'z' (v.prim matches .bytes _) t v
  | some 'Z' => text 'Z' (v.prim matches .str _ | .wide _) t v
  | some 'P' => voidP t v
  | _ => plain t v
where
  viaParam (f : Value → M Value) (v : Value) (other : M Value) : M Value := do
    match ← tryAttr v "_as_parameter_" with
    | some x => recurse " while processing _as_parameter_" (f x)
    | none => other
  text (ch : Char) (direct : Bool) (t v : Value) : M Value := do
    if v matches .none then return v
    if direct then return ← valueArg ch v
    if ← isInstance v t then return v
    if ← pointsTo v (if ch == 'z' then 'c' else 'u') then return v
    viaParam (simpleFromParam t) v (typeError "wrong type")
  voidP (t v : Value) : M Value := do
    match v.prim with
    | .none => if v matches .none then return v
    | .int _ | .bool _ => return ← valueArg 'P' v
    | .bytes _ => return ← valueArg 'z' v
    | .str _ | .wide _ => return ← valueArg 'Z' v
    | _ => pure ()
    if ← isInstance v t then return v
    if (← isA v arrayT) || (← isA v pointerT) then return v
    if let some a ← cargOf? v then if a.tag == 'P' then return v
    if ← isA v funcT then return ← ptrArg 'P' (← peek (← adr v)) v
    if let some s ← stgOf? v then
      if let some ch := codeOfProto (← s.get) then if ch == 'z' || ch == 'Z' then return ← ptrArg 'Z' (← peek (← adr v)) v
    viaParam (simpleFromParam t) v (typeError "wrong type")
  plain (t v : Value) : M Value := do
    if ← isInstance v t then return v
    let some s ← stg? t | abstractC
    let some ch := codeOfProto (← s.get) | abstractC
    try valueArg ch v
    catch e => viaParam (simpleFromParam t) v (throw e)

-- ============================================================
-- Functions of the Python API reached through their address
-- ============================================================

def castTo (p : USize) (src t : Value) : M Value := do
  let ok ← if (← ofMeta t pointerMeta) || (← ofMeta t funcMeta) then pure true else
    match ← stg? t with
    | some s => (do return match codeOfProto (← s.get) with | some ch => "sPzUZXO".contains ch | none => false)
    | none => pure false
  if !ok then typeError s!"cast() argument 2 must be a pointer type, not {← className t}"
  let r ← call t #[]
  let some rc ← cdata? r | typeError "cast() argument 2 must be a pointer type"
  if let some c ← cdata? src then
    discard <| container src
    if (← c.get).objects matches .none then
      let d ← mkU Dict.empty
      c.modify ({ · with objects := .dict d })
    let o := (← c.get).objects
    rc.modify ({ · with objects := o })
    if let .dict d := o then dictSetR d (.int (← idOf src)) src
  else if src.prim matches .bytes _ then
    let b ← copyAt p
    if b.size != 0 then rc.modify ({ · with keep := b })
  poke64 (← (← rc.get).loc.at) p
  return r

/-- Run `x` for C code that waits for a new reference, or a null pointer after an error. -/
def forC (x : M Value) : BaseIO USize := withTurn fun _ => do
  match ← x.toBaseIO with
  | .ok v => give v
  | .error e => do pending.set (some e); return 0
@[export lp_ct_cast] def castCb (p src t : USize) : BaseIO USize := forC do castTo p (← objAt src) (← objAt t)
@[export lp_ct_string_at] def stringAtCb (p : USize) (n : UInt32) : BaseIO USize := forC do
  let n := n.toInt32.toInt
  audit "ctypes.string_at" #[.int (toI p), .int n]
  if n == -1 then return .bytes (← cstrAt p)
  if n < 0 then raise "SystemError" "Negative size passed to PyBytes_FromStringAndSize"
  return .bytes (← memRead p n.toNat)
@[export lp_ct_wstring_at] def wstringAtCb (p : USize) (n : UInt32) : BaseIO USize := forC do
  let n := n.toInt32.toInt
  audit "ctypes.wstring_at" #[.int (toI p), .int n]
  if n < -1 then raise "SystemError" "Objects/unicodeobject.c: bad argument to internal function"
  return mkText (← wideAt p n)
@[extern c inline "({ extern size_t lp_ct_cast(size_t,size_t,size_t); (size_t)lp_ct_cast; })"] private opaque castAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern size_t lp_ct_string_at(size_t,uint32_t); (size_t)lp_ct_string_at; })"] private opaque stringAtAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern size_t lp_ct_wstring_at(size_t,uint32_t); (size_t)lp_ct_wstring_at; })"] private opaque wstringAtAddr (u : Unit) : BaseIO USize

-- ============================================================
-- Methods of the instances
-- ============================================================

partial def initPos (v t : Value) (args : Array Value) (kw : Kw) (index : Nat) : M Nat := do
  let mut index := index
  let base ← tpBase t
  if (← stg? base).isSome then index ← initPos v base args kw index
  let some fields ← ownAttr t "_fields_" | return index
  let s ← (← stg t).get
  for i in [index:min s.length args.size] do
    let pair ← getitem fields (.int (i - index : Nat))
    let name ← getitem pair (.int 0)
    let some n := name.prim.text? | typeError s!"attribute name must be string, not '{← typeName name}'"
    if kw.any (·.1 == n) then typeError s!"duplicate values for field {← reprV name}"
    setattr v n args[i]!
  return s.length

/-- Elements of an array or a pointer, for a slice. -/
def slice (elem : Value) (at' : Int → M USize) (item : Int → M Value) (start step : Int) (n : Nat) : M Value := do
  let g ← match ← stg? elem with | some s => (do return (← s.get).get) | none => pure none
  if g == some { code := 'c' } then
    if n == 0 then return .bytes .empty
    if step == 1 then return .bytes (← memRead (← at' start) n)
    let mut b := ByteArray.emptyWithCapacity n
    for i in [0:n] do b := b.push (← peek8 (← at' (start + i * step)))
    return .bytes b
  if g == some { code := 'u' } then
    if n == 0 then return .lit ""
    return mkText (← wideAt (← at' start) n step)
  let mut out := Array.mkEmpty n
  for i in [0:n] do out := out.push (← item (start + i * step))
  return .list (← mkU out)

def arrayItem (v : Value) (i : Int) : M Value := do
  let d ← (← cdata v).get
  let s ← (← stg (typeOf v)).get
  if i < 0 || i ≥ d.length then indexError "invalid index"
  let size := s.size / s.length
  getItem s.proto s.get v i size (d.loc.add (i * size))
def arraySet (v : Value) (i : Int) (x : Value) : M Unit := do
  let d ← (← cdata v).get
  let s ← (← stg (typeOf v)).get
  if i < 0 || i ≥ s.length then indexError "invalid index"
  let size := s.size / s.length
  setItem v s.proto s.set x i size (d.loc.add (i * size))

def isSlice : Value → Option (Value × Value × Value)
  | .slice a b c => some (a, b, c)
  | _ => none
def itemIndex (k : Value) : M (Option Int) := do
  match ← index? k with
  | none => return none
  | some i =>
    if i > 0x7FFFFFFFFFFFFFFF || i < -0x8000000000000000 then indexError s!"cannot fit '{← typeName k}' into an index-sized integer"
    return some i
def arrayGetitem (v k : Value) : M Value := do
  let n := (← (← cdata v).get).length
  if let some i ← itemIndex k then return ← arrayItem v (if i < 0 then i + n else i)
  let some (a, b, c) := isSlice k | typeError "indices must be integers"
  let (start, step, len) ← sliceSpan a b c n
  let s ← (← stg (typeOf v)).get
  let isz ← (do return (← (← stg s.proto).get).size : M Nat)
  let base ← adr v
  slice s.proto (fun i => return base + usz (i * isz)) (arrayItem v) start step len
def arraySetitem (v k x : Value) : M Unit := do
  let n := (← (← cdata v).get).length
  if let some i ← itemIndex k then return ← arraySet v (if i < 0 then i + n else i) x
  let some (a, b, c) := isSlice k | typeError "indices must be integer"
  let (start, step, len) ← sliceSpan a b c n
  if (← pyLen x) != len then valueError "Can only assign sequence of same size"
  for i in [0:len] do arraySet v (start + i * step) (← getitem x (.int i))

/-- Address held by a pointer. -/
def target (v : Value) : M USize := do
  let p ← peek (← adr v)
  if p == 0 then valueError "NULL pointer access"
  return p
def pointerItem (v : Value) (i : Int) : M Value := do
  let p ← target v
  let s ← (← stg (typeOf v)).get
  let e ← (← stg s.proto).get
  getItem s.proto s.get v i e.size { off := p + usz (i * e.size) }
def pointerGetitem (v k : Value) : M Value := do
  if let some i ← itemIndex k then return ← pointerItem v i
  let some (a, b, c) := isSlice k | typeError "Pointer indices must be integers"
  let step ← if c matches .none then pure 1 else ssize c
  if step == 0 then valueError "slice step cannot be zero"
  if (a matches .none) && step < 0 then valueError "slice start is required for step < 0"
  let start ← if a matches .none then pure 0 else ssize a
  if b matches .none then valueError "slice stop is required"
  let stop ← ssize b
  let n := if (step > 0 && start > stop) || (step < 0 && start < stop) then 0
    else if step > 0 then (stop - start - 1).tdiv step + 1 else (stop - start + 1).tdiv step + 1
  let s ← (← stg (typeOf v)).get
  let e ← (← stg s.proto).get
  slice s.proto (fun i => return (← peek (← adr v)) + usz (i * e.size)) (pointerItem v) start step n.toNat
def pointerSetitem (v k x : Value) : M Unit := do
  let some i ← itemIndex k | typeError s!"'{← typeName v}' object does not support item assignment"
  let p ← target v
  let s ← (← stg (typeOf v)).get
  let e ← (← stg s.proto).get
  setItem v s.proto s.set x i e.size { off := p + usz (i * e.size) }
def setContents (v x : Value) : M Unit := do
  let s ← (← stg (typeOf v)).get
  if (← cdata? x).isNone then if !(← isInstance x s.proto) then
    typeError s!"expected {← clsName s.proto} instead of {← typeName x}"
  poke64 (← adr v) (← adr x)
  keepRef v 1 x
  keepRef v 0 (← kept x)

def newFrom (a : Array Value) : M Value := do
  let some t := a[0]? | typeError "object.__new__(): not enough arguments"
  if !(t matches .cls _) || !(← isSubclassRaw t cdataT) then typeError "_ctypes: __new__() argument 1 must be a ctypes type"
  newData t

-- ============================================================
-- Prototypes
-- ============================================================

def checkFlags (t flags : Value) : M Unit := do
  let s ← (← stg t).get
  if flags matches .unbound || s.argtypes matches .unbound then return
  let .tuple fs := flags.prim | typeError "paramflags must be a tuple or None"
  let types ← toArr s.argtypes
  if fs.size != types.size then valueError "paramflags must have the same length as argtypes"
  for h : i in [0:fs.size] do
    let bad {α : Type} : M α := typeError "paramflags must be a sequence of (int [,string [,value]]) tuples"
    let .tuple f := fs[i].prim | bad
    if f.size < 1 || f.size > 3 then bad
    let fl ← try cInt f[0]! catch _ => bad
    if h : 1 < f.size then if !(f[1] matches .none) && !(f[1].prim matches .str _ | .wide _) then bad
    match (fl % 8).toNat with
    | 0 | 1 | 5 | 3 => pure ()
    | 2 =>
      let k := types[i]!
      if (← ofMeta k pointerMeta) || (← ofMeta k arrayMeta) then continue
      if let some s ← stg? k then if let some ch := codeOfProto (← s.get) then if "PzZ".contains ch then continue
      typeError s!"'out' parameter {i + 1} must be a pointer type, not {← className k}"
    | _ => typeError s!"paramflag value {fl} not supported"

def fromDll (t : Value) (a : Array Value) : M Value := do
  if a.size > 2 then typeError s!"function takes at most 2 arguments ({a.size} given)"
  let flags := match a[1]? with | some .none | none => Value.unbound | some x => x
  let spec ← toArr a[0]!
  if spec.size != 2 then typeError "illegal func_spec argument"
  let name ← match spec[0]!.prim with
    | .bytes b => pure b
    | .str s | .wide s => encodeS s "utf-8" "strict"
    | _ => typeError "function name must be string, bytes object or integer"
  discard <| noNul name "embedded null character"
  let dll := spec[1]!
  audit "ctypes.dlsym" #[dll, mkText (fsDecode name)]
  let (p, msg) ← lookup (← handle dll) name
  if p == 0 then raise "AttributeError" (if msg.isEmpty then s!"function '{fsDecode name}' not found" else msg)
  checkFlags t flags
  let v ← newData t
  let d ← cdata v
  d.modify fun d => { d with fn := { d.fn with paramflags := flags } }
  poke64 (← adr v) p
  keepRef v 0 dll
  return v
def funcPtrNew (a : Array Value) : M Value := do
  let some t := a[0]? | typeError "CFuncPtr.__new__(): not enough arguments"
  let a := a.extract 1 a.size
  if a.isEmpty then return ← newData t
  if a[0]!.prim matches .tuple _ then return ← fromDll t a
  if a.size != 1 then typeError s!"function takes exactly 1 argument ({a.size} given)"
  let f := a[0]!
  match f.prim with
  | .int _ | .bool _ => do
    let v ← newData t
    poke64 (← adr v) (usz (← index f))
    return v
  | _ => pure ()
  if !(← isCallable f) then typeError "argument must be callable or integer function address"
  let s ← (← stg t).get
  if s.argtypes matches .unbound then typeError "cannot construct instance of this class: no argtypes"
  let th ← newThunk f (← toArr s.argtypes) (if s.restype matches .unbound then .none else s.restype) s.flags
  let v ← newData t
  let d ← cdata v
  d.modify fun d => { d with fn := { d.fn with callable := f, thunk := th } }
  poke64 (← adr v) (← (← payload Thunk th).get).code
  keepRef v 0 th
  return v

/-- Arguments of the call, with the positions of those to return (and whether they are also given). -/
def buildArgs (argtypes flags : Value) (args : Array Value) (kw : Kw) : M (Array Value × Array (Nat × Bool)) := do
  if argtypes matches .unbound then return (args, #[])
  let .tuple fs := flags.prim | return (args, #[])
  let types ← toArr argtypes
  if types.isEmpty then return (args, #[])
  let mut out := #[]
  let mut rets := #[]
  let mut used := 0
  for h : i in [0:types.size] do
    let .tuple f := (fs[i]?.getD .none).prim | valueError "paramflags must have the same length as argtypes"
    let flag := ((← index f[0]!) % 0x100000000).toNat
    let dflt := f[2]?
    let name := (f[1]?).getD .unbound
    match flag % 8 with
    | 5 => out := out.push (dflt.getD (.int 0))
    | 0 | 1 | 3 =>
      if flag % 8 == 3 then rets := rets.push (i, true)
      if let some x := args[used]? then
        out := out.push x
        used := used + 1
        continue
      if let some n := name.prim.text? then if let some (_, x) := kw.find? (·.1 == n) then
        out := out.push x
        used := used + 1
        continue
      match dflt with
      | some d => out := out.push d
      | none => if name matches .unbound then typeError "not enough arguments" else typeError s!"required argument '{← strV name}' missing"
    | 2 =>
      rets := rets.push (i, false)
      if let some d := dflt then out := out.push d; continue
      let t := types[i]
      let some s ← stg? t | raise "RuntimeError" "NULL stgdict unexpected"
      let s ← s.get
      if s.proto matches .str _ | .wide _ then typeError s!"{← clsName t} 'out' parameter must be passed as default value"
      out := out.push (← call (if ← isArrayType t then t else s.proto) #[])
    | _ => valueError s!"paramflag {flag} not yet implemented"
  if args.size + kw.size != used then typeError s!"call takes exactly {used} arguments ({args.size + kw.size} given)"
  return (out, rets)

def funcCall (v : Value) (args : Array Value) (kw : Kw) : M Value := do
  let d ← (← cdata v).get
  let s ← (← stg (typeOf v)).get
  let f := d.fn
  let restype := dUnb f.restype s.restype
  let convs := f.converters <|> s.converters
  let checker := dUnb f.checker s.checker
  let argtypes := dUnb f.argtypes s.argtypes
  let p ← peek (← d.loc.at)
  let (as, rets) ← buildArgs argtypes f.paramflags args kw
  if let some c := convs then
    let n := c.size
    if has s.flags cdeclF then
      if n > as.size then typeError s!"this function takes at least {n} argument{if n == 1 then "" else "s"} ({as.size} given)"
    else if n != as.size then typeError s!"this function takes {n} argument{if n == 1 then "" else "s"} ({as.size} given)"
  let r ← callProc p as s.flags convs restype checker
  if !(f.errcheck matches .unbound) then
    let ca := Value.tuple as
    let x ← call f.errcheck #[r, v, ca]
    let same ← match x with | .tuple b => (do return b.size == as.size && (← idOf x) == (← idOf ca)) | _ => pure false
    if !same then return x
  if rets.isEmpty then return r
  let out ← (rets.filter (·.1 < 32)).mapM fun (i, both) => do
    if both then return as[i]! else callMeth as[i]! "__ctypes_from_outparam__" #[]
  return if out.size == 1 then out[0]! else .tuple out

-- ============================================================
-- Functions of the module
-- ============================================================

initialize pointerCache : U ← mkU Dict.empty
def pointerType (t : Value) : M Value := do
  if let some r := ← dictGet? (← rdDict pointerCache) t then return r
  match t with
  | .str n | .wide n =>
    let r ← call pointerMeta #[mkText s!"LP_{n}", .tuple #[pointerT], .dict (← mkU Dict.empty)]
    dictSetR pointerCache (.int (← pyId r)) r
    return r
  | .cls _ =>
    let r ← call pointerMeta #[mkText s!"LP_{← clsName t}", .tuple #[pointerT], .dict (← mkU (Dict.ofStrs [("_type_", t)]))]
    dictSetR pointerCache t r
    return r
  | _ => typeError "must be a ctypes type"

def voidArg (v : Value) : M USize := do
  match v.prim with
  | .int n => return usz n
  | .bool b => return if b then 1 else 0
  | _ => typeError "an integer is required"
def loaderError (fallback : String) : M Value := do
  let e ← c "dlerror"
  if e != 0 then raise "OSError" (fsDecode (← cstrAt (usz e)))
  raise "OSError" fallback

def argRepr (v : Value) : M Value := do
  let a ← (← payload CArg v).get
  let p ← dataPtr a.val
  let int (n : Nat) (sg : Bool := true) : M String := do let x ← readN p n false; return toString (if sg then signed x (8 * n) else (x : Int))
  let lit (n : Nat) : Bool := n ≥ 32 && n < 127 && n != 92 && n != 39
  let hx (n : Nat) : String := (if n < 16 then "0" else "") ++ hex n
  let r ← match a.tag with
    | 'b' | 'B' => int 1
    | 'h' | 'H' => int 2
    | 'i' | 'I' => int 4
    | 'l' | 'L' | 'q' | 'Q' => int 8
    | 'd' => reprV (.float (← peekD p))
    | 'f' => reprV (.float (← peekF p))
    | 'c' => do
      let x := (← peek8 p).toNat
      pure (if lit x then s!"'{Char.ofNat x}'" else s!"'\\x{hx x}'")
    | 'z' | 'Z' | 'P' => do pure s!"0x{hex (← peek p).toNat}"
    | ch => do
      touch1 a.val
      return mkText s!"<cparam {if lit ch.toNat then s!"'{ch}'" else "0x" ++ hx ch.toNat} at {← addrText v}>"
  touch1 a.val
  return mkText s!"<cparam '{a.tag}' ({r})>"

def functions : BaseIO (Array (String × Value)) := do
  let f (n sig : String) (g : Array Value → M Value) := fnS "_ctypes" n sig g
  let callF (flags : Nat) (a : Array Value) : M Value := do
    let p ← voidArg a[0]!
    let .tuple as := a[1]!.prim | typeError s!"argument 2 must be tuple, not {← typeName a[1]!}"
    audit "ctypes.call_function" #[.int (toI p), a[1]!]
    callProc p as flags none .unbound .unbound
  return #[
    ← f "get_errno" "" fun _ => do
      audit "ctypes.get_errno" #[]
      return .int (← ownErrno.get).toInt32.toInt,
    ← f "set_errno" "value, /" fun a => do
      let n ← cInt a[0]!
      audit "ctypes.set_errno" #[a[0]!]
      return .int (← swapErrno (n % 0x100000000).toNat.toUInt32).toInt32.toInt,
    ← f "POINTER" "cls, /" fun a => pointerType a[0]!,
    ← f "pointer" "obj, /" fun a => do call (← pointerType (← typeOfM a[0]!)) #[a[0]!],
    ← f "buffer_info" "obj, /" fun a => do
      let s ← match ← stg? a[0]! with | some s => pure (some s) | none => stgOf? a[0]!
      let some s := s | typeError "not a ctypes type or object"
      let s ← s.get
      return .tuple #[mkText s.format, .int s.shape.size, .tuple (s.shape.map fun (n : Nat) => Value.int n)],
    ← f "resize" "obj, size, /" fun a => do
      let some s ← stgOf? a[0]! | typeError "expected ctypes instance"
      let n ← ssize a[1]!
      let s ← s.get
      if n < s.size then valueError s!"minimum size is {s.size}"
      let r ← cdata a[0]!
      let d ← r.get
      if !d.needsFree then valueError "Memory cannot be resized because this object doesn't own it"
      let n := n.toNat
      if n > 16 && n != d.size then
        let (mem, p) ← alloc n
        memWrite p (← memRead (← d.loc.at) (min n (max d.size 16)))
        r.set { d with mem, loc := { off := p }, size := n }
      else r.set { d with size := n }
      return .none,
    ← f "dlopen" "name, flag=, /" fun a => do
      let mode ← if a[1]! matches .unbound then pure 0 else cInt a[1]!
      let name ← if a[0]! matches .none then pure none else do
        let v ← fspathV a[0]!
        let b ← match v.prim with | .str s | .wide s => fsEncode s | .bytes b => pure b | _ => typeError "expected str, bytes or os.PathLike object"
        discard <| noNul b "embedded null byte"
        pure (some b)
      audit "ctypes.dlopen" #[a[0]!]
      discard <| c "dlerror"
      let h ← c "dlopen" #[match name with | some b => z b | none => .null, .i ((mode.toNat ||| 2 : Nat) : Int)]
      if h == 0 then return ← loaderError "dlopen() error"
      return .int (usz h).toNat,
    ← f "dlclose" "handle, /" fun a => do
      discard <| c "dlerror"
      if (← ci "dlclose" #[.p (← voidArg a[0]!)]) != 0 then return ← loaderError "dlclose() error"
      return .none,
    ← f "dlsym" "handle, name, /" fun a => do
      let h ← voidArg a[0]!
      let some n := a[1]!.prim.text? | typeError s!"dlsym() argument 2 must be str, not {← typeName a[1]!}"
      audit "ctypes.dlsym/handle" a
      let (p, msg) ← lookup h (← encodeS n "utf-8" "strict")
      if p == 0 then raise "OSError" (if msg.isEmpty then s!"symbol '{n}' not found" else msg)
      return .int p.toNat,
    ← f "alignment" "obj, /" fun a => do
      let s ← match ← stg? a[0]! with | some s => pure (some s) | none => stgOf? a[0]!
      let some s := s | typeError "no alignment info"
      return .int (← s.get).align,
    ← f "sizeof" "obj, /" fun a => do
      if let some s ← stg? a[0]! then return .int (← s.get).size
      if let some d ← cdata? a[0]! then return .int (← d.get).size
      typeError "this type has no size",
    ← f "byref" "obj, offset=, /" fun a => do
      let off ← if a[1]! matches .unbound then pure 0 else ssize a[1]!
      if (← cdata? a[0]!).isNone then typeError s!"byref() argument must be a ctypes instance, not '{← typeName a[0]!}'"
      byref a[0]! off,
    ← f "addressof" "obj, /" fun a => do
      let some d ← cdata? a[0]! | typeError "invalid type"
      audit "ctypes.addressof" #[a[0]!]
      return .int (← (← d.get).loc.at).toNat,
    ← f "call_function" "func, args, /" (callF 0),
    ← f "call_cdeclfunction" "func, args, /" (callF cdeclF),
    ← f "PyObj_FromPtr" "ptr, /" fun a => do
      let p ← voidArg a[0]!
      let v ← match ← textAt p with | some v => pure v | none => objAt p
      audit "ctypes.PyObj_FromPtr" #[v]
      return v,
    ← f "Py_INCREF" "obj, /" fun a => do
      refs.modify (·.push a[0]!)
      return a[0]!,
    ← f "Py_DECREF" "obj, /" fun a => do
      if let some i ← a[0]!.placeIn (← refs.get) then refs.modify fun r => r.extract 0 i ++ r.extract (i + 1) r.size
      return a[0]!]
where
  refs : Cell (Array Value) := leaked

initialize unpickle : Value ← do
  return (← fnS "_ctypes" "_unpickle" "typ, state, /" fun a => do
    let .tuple st := a[1]!.prim | typeError s!"_unpickle() argument 2 must be tuple, not {← typeName a[1]!}"
    let o ← callMeth a[0]! "__new__" #[a[0]!]
    discard <| callMeth o "__setstate__" st
    return o).2

def initTypes : BaseIO Unit := do
  setFlags cdataT (weak := true)
  -- types of types
  let news := #[(structMeta, structNew true), (unionMeta, structNew false), (pointerMeta, pointerNew), (arrayMeta, arrayNew), (simpleMeta, simpleNew), (funcMeta, funcNew)]
  for (m, mk) in news do
    regStatic m "__new__" mk
    regS m "from_param" "value, /" fun t a => fromParam t a[0]!
    regS m "from_address" "address, /" fun t a => fromAddress t a[0]!
    regS m "from_buffer" "buffer, offset=, /" fromBuffer
    regS m "from_buffer_copy" "buffer, offset=, /" fromBufferCopy
    regS m "in_dll" "dll, name, /" inDll
    let mul (t n : Value) : M Value := do
      let some n ← index? n | typeError s!"can't multiply sequence by non-int of type '{← typeName n}'"
      if n > 0x7FFFFFFFFFFFFFFF || n < -0x8000000000000000 then raise "OverflowError" "cannot fit 'int' into an index-sized integer"
      arrayOf t n
    reg m "__mul__" fun a _ => mul a[0]! a[1]!
    reg m "__rmul__" fun a _ => mul a[0]! a[1]!
  for (m, st) in #[(structMeta, true), (unionMeta, false)] do
    if let .cls r := m then modCls r ({ · with hasSetattr := true })
    reg m "__setattr__" fun a _ => do
      let some n := a[1]!.prim.text? | typeError s!"attribute name must be string, not '{← typeName a[1]!}'"
      let .cls r := a[0]! | typeError "expected a type"
      clsSetattr r n a[2]!
      if n == "_fields_" then updateStg a[0]! a[2]! st
      return .none
  regS pointerMeta "from_param" "value, /" fun t a => pointerFromParam t a[0]!
  regS pointerMeta "set_type" "type, /" fun t a => do
    let s ← stg t
    s.set (← setProto (← s.get) a[0]!)
    setattr t "_type_" a[0]!
    return .none
  regS simpleMeta "from_param" "value, /" fun t a => simpleFromParam t a[0]!
  -- instances
  let opt (v : Value) : Value := if v matches .unbound then .none else v
  regGet cdataT "_b_base_" (fun v => do return opt (← (← cdata v).get).base) none true
  regGet cdataT "_b_needsfree_" (fun v => do return .int (if (← (← cdata v).get).needsFree then 1 else 0)) none true
  regGet cdataT "_objects" (fun v => do return opt (← (← cdata v).get).objects) none true
  reg cdataT "__hash__" fun _ _ => typeError "unhashable type"
  regS cdataT "__ctypes_from_outparam__" "" fun v _ => return v
  regS cdataT "__reduce__" "" fun v _ => do
    let s ← (← stg (typeOf v)).get
    if has s.flags (isPointer ||| hasPointer) then valueError "ctypes objects containing pointers cannot be pickled"
    let d ← (← cdata v).get
    return .tuple #[unpickle, .tuple #[typeOf v, .tuple #[← getattr v "__dict__", .bytes (← memRead (← d.loc.at) d.size)]]]
  regS cdataT "__setstate__" "dict, data, /" fun v a => do
    if !(a[0]!.prim matches .dict _) then typeError s!"argument 1 must be dict, not {← typeName a[0]!}"
    let some b ← bytesOf? a[1]! | typeError s!"argument 2 must be read-only bytes-like object, not {← typeName a[1]!}"
    let d ← (← cdata v).get
    memWrite (← d.loc.at) (b.extract 0 (min b.size d.size))
    let own ← getattr v "__dict__"
    if !(own.prim matches .dict _) then typeError s!"{← typeName v}.__dict__ must be a dictionary, not {← typeName own}"
    discard <| callMeth own "update" #[a[0]!]
    return .none
  regBuffer cdataT false (fun v => do
    let s ← (← stg (typeOf v)).get
    let r ← cdata v
    let d ← r.get
    let mut e := s
    while e.kind == .array do e ← (← stg e.proto).get
    let raw : RawMem := {
      size := d.size
      read := fun i n => do memRead ((← (← r.get).loc.at) + i.toUSize) n
      write := fun i b => do memWrite ((← (← r.get).loc.at) + i.toUSize) b
      addr := some do (← r.get).loc.at }
    return { owner := v, store := .mem raw, format := s.format, item := e.size, shape := s.shape, strides := stridesOf s.shape e.size, ro := false })
  -- structures and unions
  for t in [structT, unionT] do
    regStatic t "__new__" fun a _ => newFrom a
    reg t "__init__" fun a kw => do
      let v := a[0]!
      let args := a.extract 1 a.size
      if args.size > 0 then if (← initPos v (typeOf v) args kw 0) < args.size then typeError "too many initializers"
      namedOnce kw s!"{← typeName v}()"
      for (k, x) in kw do setattr v k x
      return .none
  -- arrays
  regStatic arrayT "__new__" fun a _ => newFrom a
  reg arrayT "__init__" fun a _ => do
    for h : i in [1:a.size] do
      have : i < a.size := h.2.1
      arraySet a[0]! (i - 1 : Nat) a[i]
    return .none
  reg arrayT "__len__" fun a _ => do return .int (← (← cdata a[0]!).get).length
  reg arrayT "__getitem__" fun a _ => arrayGetitem a[0]! a[1]!
  reg arrayT "__setitem__" fun a _ => do arraySetitem a[0]! a[1]! a[2]!; return .none
  reg arrayT "__delitem__" fun _ _ => typeError "Array does not support item deletion"
  regClass arrayT "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  -- basic types
  let value (v : Value) : M Value := do
    let s ← (← stg (typeOf v)).get
    let d ← (← cdata v).get
    getV (s.get.getD default) (← d.loc.at) d.size
  let setValue (v x : Value) : M Unit := do
    if x matches .unbound then typeError "can't delete attribute"
    let s ← (← stg (typeOf v)).get
    let k ← setV (s.set.getD default) (← adr v) x s.size
    keepRef v 0 k
  regStatic simpleT "__new__" fun a _ => newFrom a
  regS simpleT "__init__" "value=, /" fun v a => do
    if !(a[0]! matches .unbound) then setValue v a[0]!
    return .none
  regGet simpleT "value" value (some setValue)
  regS simpleT "__ctypes_from_outparam__" "" fun v _ => do if ← simpleInstance (typeOf v) then return v else value v
  reg simpleT "__bool__" fun a _ => do
    let d ← (← cdata a[0]!).get
    return .bool ((← memRead (← d.loc.at) (min 16 d.size)).data.any (· != 0))
  reg simpleT "__repr__" fun a _ => do
    let v := a[0]!
    if !isCls (← tpBase (typeOf v)) simpleT then return mkText s!"<{← typeName v} object at {← addrText v}>"
    return mkText s!"{← typeName v}({← reprV (← value v)})"
  -- pointers
  regStatic pointerT "__new__" fun a _ => do
    let ok ← match ← stg? (a[0]?.getD Value.none) with | some s => (do return !((← s.get).proto matches .unbound)) | none => pure false
    if !ok then typeError "Cannot create instance: has no _type_"
    newFrom a
  regS pointerT "__init__" "value=, /" fun v a => do
    if !(a[0]! matches .unbound) then setContents v a[0]!
    return .none
  regGet pointerT "contents" (fun v => do
    let p ← target v
    fromBase (← (← stg (typeOf v)).get).proto v 0 { off := p }) (some fun v x => do
      if x matches .unbound then typeError "Pointer does not support item deletion"
      setContents v x)
  reg pointerT "__getitem__" fun a _ => pointerGetitem a[0]! a[1]!
  reg pointerT "__setitem__" fun a _ => do pointerSetitem a[0]! a[1]! a[2]!; return .none
  reg pointerT "__delitem__" fun _ _ => typeError "Pointer does not support item deletion"
  reg pointerT "__bool__" fun a _ => do return .bool ((← peek (← adr a[0]!)) != 0)
  -- prototypes
  regStatic funcT "__new__" fun a _ => funcPtrNew a
  reg funcT "__init__" fun _ _ => return .none
  reg funcT "__call__" fun a kw => funcCall a[0]! (a.extract 1 a.size) kw
  reg funcT "__bool__" fun a _ => do return .bool ((← peek (← adr a[0]!)) != 0)
  reg funcT "__repr__" fun a _ => do return mkText s!"<{← typeName a[0]!} object at {← addrText a[0]!}>"
  let fn (v : Value) : M FnState := do return (← (← cdata v).get).fn
  let modFn (v : Value) (g : FnState → FnState) : M Unit := do (← cdata v).modify fun d => { d with fn := g d.fn }
  regGet funcT "errcheck" (fun v => do return opt (← fn v).errcheck) (some fun v x => do
    if !(x matches .unbound) then if !(← isCallable x) then typeError "the errcheck attribute must be callable"
    modFn v ({ · with errcheck := x }))
  regGet funcT "restype" (fun v => do return opt (dUnb (← fn v).restype (← (← stg (typeOf v)).get).restype)) (some fun v x => do
    if x matches .unbound then modFn v ({ · with restype := .unbound, checker := .unbound }) else
      let checker ← checkRestype x "restype"
      modFn v ({ · with restype := x, checker }))
  regGet funcT "argtypes" (fun v => do return opt (dUnb (← fn v).argtypes (← (← stg (typeOf v)).get).argtypes)) (some fun v x => do
    if x matches .unbound || x matches .none then modFn v ({ · with argtypes := .unbound, converters := none }) else
      let c ← convertersOf x
      modFn v ({ · with argtypes := x, converters := some c }))
  -- fields
  for (t, n) in #[(fieldT, "_ctypes.CField"), (cargT, "_ctypes.CArgObject"), (thunkT, "_ctypes.CThunkObject"), (capsuleT, "PyCapsule")] do
    regNoNew [t]
  let field (v : Value) : M CField := do (← payload CField v).get
  reg fieldT "__get__" fun a _ => do
    if a[1]! matches .none then return a[0]!
    let f ← field a[0]!
    let d ← (← cdata a[1]! (typeError "not a ctype instance")).get
    getItem f.proto f.get a[1]! f.index f.size (d.loc.add f.offset)
  reg fieldT "__set__" fun a _ => do
    let f ← field a[0]!
    let d ← (← cdata a[1]! (typeError "not a ctype instance")).get
    setItem a[1]! f.proto f.set a[2]! f.index f.size (d.loc.add f.offset)
    return .none
  reg fieldT "__delete__" fun a _ => do
    discard <| cdata a[1]! (typeError "not a ctype instance")
    typeError "can't delete attribute"
  regGet fieldT "offset" fun v => do return .int (← field v).offset
  regGet fieldT "size" fun v => do return .int (← field v).size
  reg fieldT "__repr__" fun a _ => do
    let f ← field a[0]!
    let n ← clsName f.proto
    let bits := f.size >>> 16
    return mkText (if bits != 0 then s!"<Field type={n}, ofs={f.offset}:{f.size &&& 0xFFFF}, bits={bits}>" else s!"<Field type={n}, ofs={f.offset}, size={f.size}>")
  -- arguments
  regGet cargT "_obj" (fun v => do return opt (← (← payload CArg v).get).obj) none true
  reg cargT "__repr__" fun a _ => argRepr a[0]!
  regEnd heldT fun v => do
    if let some l := ← link? then l.dec (← (← payload USize v).get)
    return .none
  regEnd thunkT fun v => do
    let t ← (← payload Thunk v).get
    if (← thunks.get).contains t.key then
      thunks.modify (·.erase t.key)
      lentCalls.modify (· - 1)
      discard <| c "ffi_closure_free" #[.p t.closure]
    return .none

initialize do
  nativeCond.modify (·.insert "_ctypes" load)
  initTypes
  defMod "_ctypes" do
    discard <| load
    let sym (n : String) : BaseIO Value := do return .int ((← sym? n).getD 0).toNat
    -- libraries of the system that are in the cache of the loader and not on the disk
    let cached ← fnS "_ctypes" "_dyld_shared_cache_contains_path" "path, /" fun a => do
      let p := z (← fsEncode (← strArg a[0]! "_dyld_shared_cache_contains_path() argument 1"))
      return .bool ((← c "_dyld_shared_cache_contains_path" #[p]) % 256 != 0)
    return (← functions).toList ++ (if isMac then [cached] else []) ++ [("_unpickle", unpickle), ("Union", unionT), ("Structure", structT), ("_Pointer", pointerT), ("Array", arrayT),
      ("_SimpleCData", simpleT), ("CFuncPtr", funcT), ("_pointer_type_cache", .dict pointerCache),
      ("FUNCFLAG_CDECL", .int cdeclF), ("FUNCFLAG_USE_ERRNO", .int useErrnoF), ("FUNCFLAG_USE_LASTERROR", .int 16), ("FUNCFLAG_PYTHONAPI", .int pythonapiF),
      ("__version__", .lit "1.1.0"), ("_memmove_addr", ← sym "memmove"), ("_memset_addr", ← sym "memset"),
      ("_string_at_addr", .int (← stringAtAddr ()).toNat), ("_cast_addr", .int (← castAddr ()).toNat), ("_wstring_at_addr", .int (← wstringAtAddr ()).toNat),
      ("RTLD_LOCAL", .int (plat 0 4)), ("RTLD_GLOBAL", .int (plat 0x100 8)), ("CTYPES_MAX_ARGCOUNT", .int 1024), ("ArgumentError", argErr), ("SIZEOF_TIME_T", .int 8),
      ("__doc__", .lit "Create and manipulate C compatible data types in Python.")]

end LeanPython.VM.CtypesMod
