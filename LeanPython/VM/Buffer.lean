/- Memory views and the buffers they look at. -/
import LeanPython.VM.Obj
import LeanPython.VM.NumFmt
set_option autoImplicit false

namespace LeanPython.VM

/-- Memory outside of Lean: its size, and functions reading and writing at an offset. -/
structure RawMem where
  size : Nat
  read : Nat → Nat → BaseIO ByteArray
  write : Nat → ByteArray → BaseIO Unit
  /-- Address of the memory, if it stays in place. -/
  addr : Option (BaseIO USize) := none

/-- Bytes of an exporter: a mutable cell holding a `ByteArray`, fixed bytes, or memory of the system. -/
inductive Store where
  | cell (r : U)
  | const (b : ByteArray)
  | mem (m : RawMem)
instance : Inhabited Store := ⟨.const .empty⟩

/-- State of a memory view. -/
structure MView where
  obj : Value
  store : Store
  /-- Kept as long as the view is: tells the exporter that it is in use. -/
  token : Option U := none
  off : Int := 0
  format : String := "B"
  item : Nat := 1
  shape : Array Nat
  strides : Array Int
  ro : Bool := true
  released : Bool := false
  /-- Handed to `__release_buffer__`: no other view can be made of it. -/
  restricted : Bool := false
  guard : Option Guard := none
  /-- Once computed, it outlives the buffer. -/
  hash : Option UInt64 := none
instance : Nonempty MView := ⟨⟨.none, .const .empty, none, 0, "B", 1, #[], #[], true, false, false, none, none⟩⟩

/-- A buffer obtained from a class written in Python, to be given back with `__release_buffer__`. -/
structure Lease where
  obj : Value
  view : MView
  /-- From `__buffer__`, not from the built-in base class. -/
  wrapped : Bool
  /-- What `__buffer__` returned, handed back as it is. -/
  given : Option U := none
instance : Nonempty Lease := ⟨⟨.none, Classical.choice inferInstance, true, none⟩⟩
initialize leaseT : Value ← mkType "_buffer_wrapper" (some objectT)

def MView.nbytes (m : MView) : Nat :=
  let n := m.shape.foldl (· * ·) m.item
  -- a ctypes object may have been given more memory than its type takes
  match m.store with | .mem r => if m.shape.isEmpty && m.off == 0 then max r.size n else n | _ => n
def stridesOf (shape : Array Nat) (item : Nat) : Array Int :=
  (shape.foldr (fun n (acc, k) => ((k : Int) :: acc, k * n)) (([] : List Int), item)).1.toArray
def MView.cContig (m : MView) : Bool :=
  m.shape.contains 0 || ((Array.range m.shape.size).all fun i => m.shape[i]! ≤ 1 || m.strides[i]! == (stridesOf m.shape m.item)[i]!)
def MView.fContig (m : MView) : Bool :=
  m.shape.contains 0 || ((Array.range m.shape.size).all fun i => m.shape[i]! ≤ 1 || m.strides[i]! == (stridesOf m.shape.reverse m.item).reverse[i]!)

@[inline] def Store.get (s : Store) : BaseIO ByteArray := match s with | .cell r => (r.ref ByteArray).get | .const b => pure b | .mem m => m.read 0 m.size
/-- Bytes holding the `n` ones at `off`, with their position. -/
@[inline] def Store.part (s : Store) (off n : Nat) : BaseIO (ByteArray × Nat) := match s with
  | .cell r => return (← (r.ref ByteArray).get, off)
  | .const b => return (b, off)
  | .mem m => return (← m.read off n, 0)

/-- Byte offsets of the items, last dimension fastest. -/
partial def MView.offsets (m : MView) : Array Nat := go 0 m.off #[]
where go (d : Nat) (o : Int) (acc : Array Nat) : Array Nat :=
  if d ≥ m.shape.size then acc.push o.toNat else
  (Array.range m.shape[d]!).foldl (fun acc (i : Nat) => go (d + 1) (o + m.strides[d]! * (i : Int)) acc) acc

def MView.bytes (m : MView) : BaseIO ByteArray := do
  if let .mem r := m.store then if m.cContig then return ← r.read m.off.toNat m.nbytes
  let b ← m.store.get
  if m.cContig then
    let n := m.nbytes
    return if m.off == 0 && n == b.size then b else b.extract m.off.toNat (m.off.toNat + n)
  let out := m.offsets.foldl (fun (o : ByteArray) k => b.copySlice k o o.size m.item) (ByteArray.emptyWithCapacity m.nbytes)
  return out

/-- Replace all the bytes seen through a view, in C order. -/
def MView.setBytes (m : MView) (src : ByteArray) : BaseIO Unit := do
  if let .mem r := m.store then
    if m.cContig then r.write m.off.toNat (src.extract 0 m.nbytes)
    else for (o, i) in m.offsets.toList.zipIdx do r.write o (src.extract (i * m.item) ((i + 1) * m.item))
  let .cell r := m.store | return
  if m.cContig then (r.ref ByteArray).modify fun d => src.copySlice 0 d m.off.toNat (min src.size m.nbytes)
  else
    let os := m.offsets
    (r.ref ByteArray).modify fun d => Id.run do
      let mut d := d
      for h : i in [0:os.size] do d := src.copySlice (i * m.item) d os[i] m.item
      return d

/-- Tokens of the exporters that may be in use, by address. -/
initialize exportTab : Cell (Std.HashMap USize (Array U)) ← mkCell {}
/-- Record a new view on the storage `r`. -/
def exportOf (r : U) : BaseIO U := do
  match (← exportTab.get)[r.addr]? with
  | some ts => if let some t := ts[0]? then return t
  | none => pure ()
  let t ← mkU (0 : Nat)
  exportTab.modify (·.insert r.addr #[t])
  return t
/-- Is some view looking at the storage? -/
def exported (r : U) : BaseIO Bool := do
  if (← exportTab.get).isEmpty then return false
  match (← exportTab.get)[r.addr]? with
  | none => return false
  | some ts =>
    if elemRefs ts 0 > 1 then return true
    exportTab.modify (·.erase r.addr)
    return false
/-- To call before the size of a `bytearray` changes. -/
def noExports (r : U) : M Unit := do
  if ← exported r then raise "BufferError" "Existing exports of data: object cannot be re-sized"

def viewOn (obj : Value) (r : U) (ro : Bool := false) (format : String := "B") (item : Nat := 1) : BaseIO MView := do
  let n := (← (r.ref ByteArray).get).size / item
  return { obj, store := .cell r, token := some (← exportOf r), format, item, shape := #[n], strides := #[(item : Int)], ro }
def viewConst (obj : Value) (b : ByteArray) : MView := { obj, store := .const b, shape := #[b.size], strides := #[1] }

/-- Buffers of classes implemented in Lean, by address of the class. -/
initialize bufHooks : Cell (Array (Value × (Value → M MView))) ← mkCell #[]
def released {α : Type} : M α := raise "ValueError" "operation forbidden on released memoryview object"

/-- Buffers of the objects of C, given the flags. -/
initialize nativeBuf : Cell (Option (Value → Nat → M (Option MView))) ← mkCell none

/-- The buffer of an object, if it has one. -/
partial def bufOf? (v : Value) (flags : Nat := 284) : M (Option MView) := do
  match v with
  | .bytes b => return some (viewConst v b)
  | .bytearray r => return some (← viewOn v r)
  | .mview r =>
    let m ← (r.ref MView).get
    if m.released then released
    if m.restricted && flags != 0 then valueError "cannot create new view on restricted memoryview"
    if flags &&& 0x18 == 0 && !m.cContig then raise "BufferError" "memoryview: underlying buffer is not C-contiguous"
    return some m
  | .obj (.cls c) _ p =>
    let user := !(← rdCls c).builtin
    let give ← if user then userMethod v "__release_buffer__" else pure none
    if user then if let some f ← userMethod v "__buffer__" then return ← viaPy f give.isSome
    if give.isSome then
      if let some m ← bufOf? v.prim then return some (← lease { obj := v, view := { m with obj := v }, wrapped := false })
    if p matches .owned .. then if let some f ← nativeBuf.get then if let some m ← f v flags then return some m
    match v.prim with
    | .bytes b => return some (viewConst v b)
    | .bytearray r => return some (← viewOn v r)
    | .mview r => return some (← (r.ref MView).get)
    | .opq _ =>
      let _ := p
      for (k, h) in ← bufHooks.get do if ← isSubclassRaw (.cls c) k then return some (← h v)
      return none
    | _ => return none
  | _ => return none
where
  userMethod (v : Value) (n : String) : M (Option Value) := do
    match ← lookupMro (typeOf v) n with
    | some f@(.func _) => return some f
    | _ => return none
  /-- The view keeps an object whose finalizer gives the buffer back. -/
  lease (l : Lease) : BaseIO MView := do
    let o ← mkObj leaseT (.opq (← mkU l))
    let g ← mkOwner (← mkU o)
    let w := Value.obj leaseT (← mkU Dict.empty) .unbound
    return { l.view with obj := if l.wrapped then w else l.obj, token := some (← mkU g) }
  viaPy (f : Value) (give : Bool) : M (Option MView) := do
    match ← call f #[v, .int flags] with
    | .mview r =>
      let m ← (r.ref MView).get
      if m.released then released
      -- a view of the object itself comes from the built-in base class
      if give then return some (← lease { obj := v, view := m, wrapped := true, given := if m.obj.is v then none else some r })
      return some { m with obj := .obj leaseT (← mkU Dict.empty) .unbound }
    | x => typeError s!"__buffer__ returned non-memoryview object" |> fun (r : M (Option MView)) => (let _ := x; r)

/-- Contents of a bytes-like object. -/
def bytesOf? (v : Value) : M (Option ByteArray) := do
  match v with
  | .bytes b => return some b
  | .bytearray r => return some (← (r.ref ByteArray).get)
  | .int _ | .str _ | .none | .tuple _ | .list _ | .dict _ | .float _ | .bool _ => return none
  | _ => match ← bufOf? v 0 with
    | some m => return some (← m.bytes)
    | none => return none
/-- The same for a buffer of any layout. -/
def bytesAny? (v : Value) : M (Option ByteArray) := do
  match v with
  | .mview _ | .obj .. | .opq _ => match ← bufOf? v with
    | some m => return some (← m.bytes)
    | none => return none
  | _ => bytesOf? v
/-- The same where a buffer that is not contiguous is no buffer. -/
def bytesPlain? (v : Value) : M (Option ByteArray) := do
  try bytesOf? v catch e => if ← isExc e "BufferError" then return none else throw e

-- ============================================================
-- Items
-- ============================================================

partial def readNat (b : ByteArray) (o n : Nat) (big : Bool := false) : Nat := Id.run do
  if n > 64 then
    -- halves keep long conversions fast
    let k := n / 2
    let lo := readNat b (if big then o + (n - k) else o) k big
    let hi := readNat b (if big then o else o + k) (n - k) big
    return hi <<< (8 * k) ||| lo
  if n ≤ 8 then
    let mut r : UInt64 := 0
    for i in [0:n] do r := (r <<< 8) ||| (b[if big then o + i else o + n - 1 - i]?.getD 0).toUInt64
    return r.toNat
  -- eight bytes at a time, the high ones first
  let mut r := readNat b (if big then o else o + n - n % 8) (n % 8) big
  for i in [0:n / 8] do r := r <<< 64 ||| readNat b (if big then o + n % 8 + 8 * i else o + n - n % 8 - 8 * (i + 1)) 8 big
  return r
def readInt (b : ByteArray) (o n : Nat) (big : Bool := false) : Int :=
  let r := readNat b o n big
  if r ≥ 1 <<< (8 * n - 1) then (r : Int) - (1 <<< (8 * n) : Nat) else r
partial def writeNat (v n : Nat) (big : Bool := false) : ByteArray := Id.run do
  if n ≤ 8 then
    let x := v.toUInt64
    let mut out := ByteArray.emptyWithCapacity n
    let mut k : UInt64 := if big then (8 * (n - 1)).toUInt64 else 0
    for _ in [0:n] do
      out := out.push (x >>> k).toUInt8
      k := if big then k - 8 else k + 8
    return out
  if n > 64 then
    let k := n / 2
    let lo := writeNat (v &&& ((1 <<< (8 * k)) - 1)) k big
    let hi := writeNat (v >>> (8 * k)) (n - k) big
    return if big then hi ++ lo else lo ++ hi
  let mut out := ByteArray.emptyWithCapacity n
  let top := writeNat (v >>> (8 * (n - n % 8))) (n % 8) big
  if big then out := out ++ top
  for i in [0:n / 8] do out := out ++ writeNat (v >>> (64 * (if big then n / 8 - 1 - i else i))) 8 big
  return if big then out else out ++ top

def ldexp (f : Float) (n : Int) : Float := if n > 2000 then f.scaleB 2000 else if n < -2200 then f.scaleB (-2200) else f.scaleB n
def halfToFloat (b : Nat) : Float :=
  let e := (b >>> 10) % 32
  let m := b % 1024
  let v := if e == 31 then (if m == 0 then 1.0 / 0.0 else 0.0 / 0.0)
    else if e == 0 then ldexp m.toFloat (-24) else ldexp (1024 + m).toFloat ((e : Int) - 25)
  if b ≥ 0x8000 then -v else v

/-- Size of a native format character and whether it is a signed integer. -/
def nativeSize (c : Char) : Option (Nat × Bool) :=
  match c with
  | 'c' | 'B' | '?' => some (1, false) | 'b' => some (1, true) | 'h' => some (2, true) | 'H' | 'e' => some (2, false)
  | 'i' => some (4, true) | 'I' | 'f' => some (4, false) | 'l' | 'q' | 'n' => some (8, true) | 'L' | 'Q' | 'N' | 'P' | 'd' => some (8, false)
  | _ => none

/-- Item of format `c` and size `n` at an offset. -/
def unpackItem (c : Char) (b : ByteArray) (o n : Nat) (big : Bool := false) : Option Value :=
  match c with
  | 'c' => some (.bytes (b.extract o (o + 1)))
  | '?' => some (.bool (readNat b o n != 0))
  | 'b' | 'h' | 'i' | 'l' | 'q' | 'n' => some (.int (readInt b o n big))
  | 'B' | 'H' | 'I' | 'L' | 'Q' | 'N' | 'P' => some (.int (readNat b o n big))
  | 'e' => some (.float (halfToFloat (readNat b o 2 big)))
  | 'f' => some (.float (Float32.ofBits (readNat b o 4 big).toUInt32).toFloat)
  | 'd' => some (.float (Float.ofBits (readNat b o 8 big).toUInt64))
  | _ => none

/-- Format character of a view, without the mark for native order. -/
def viewChar (f : String) : Char := match f.toList with | [c] => c | ['@', c] => c | _ => 'x'

/-- Item access and assignment through a view, defined after the operators. -/
initialize viewGet : Cell (U → Value → M Value) ← mkCell fun _ _ => raise "RuntimeError" "memoryview"
initialize viewSet : Cell (U → Value → Value → M Unit) ← mkCell fun _ _ _ => raise "RuntimeError" "memoryview"
/-- Nested lists (or one item) of what a view holds. -/
partial def viewList (m : MView) : M Value := do
  let c := viewChar m.format
  if (nativeSize c).isNone then raise "NotImplementedError" s!"memoryview: unsupported format {m.format}"
  let b ← m.store.get
  let rec go (d : Nat) (o : Int) : BaseIO Value := do
    if d ≥ m.shape.size then return (unpackItem c b o.toNat m.item).getD .none
    mkList (← (Array.range m.shape[d]!).mapM fun (i : Nat) => go (d + 1) (o + m.strides[d]! * (i : Int)))
  go 0 m.off
def viewItems (m : MView) : M (Array Value) := do
  let c := viewChar m.format
  if (nativeSize c).isNone then raise "NotImplementedError" s!"memoryview: unsupported format {m.format}"
  let b ← m.store.get
  return m.offsets.map fun o => (unpackItem c b o m.item).getD .none

end LeanPython.VM
