/- Memory views and the buffers they look at. -/
import LeanPython.VM.Obj
import LeanPython.VM.NumFmt
set_option autoImplicit false

namespace LeanPython.VM

/-- Memory outside of Lean: its size, and functions reading and writing at an offset. -/
structure RawMem where
  size : Nat
  /-- Offsets are taken modulo 2^64: with `addr`, they reach any address. -/
  read : Nat → Nat → BaseIO ByteArray
  write : Nat → ByteArray → BaseIO Unit
  /-- Address of the memory, if it stays in place. -/
  addr : Option (BaseIO USize) := none

/-- Bytes of an exporter: a mutable cell holding a `ByteArray`, fixed bytes, or memory of the system. -/
inductive Store where
  | cell (r : U)
  /-- The bytes of this value: all views made from one refer to it once together, as the buffer that they share in CPython. -/
  | const (v : Value)
  | mem (m : RawMem)
instance : Inhabited Store := ⟨.const (.bytes .empty)⟩

/-- State of a memory view. -/
structure MView where
  /-- The object shown; `unbound`: `store` has it, the value itself or the bytearray of this cell (`MView.obj`). -/
  owner : Value := .unbound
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
  /-- `suboffsets`: a number that is not negative says that the items of the dimension are pointers to follow, and what to add to them. -/
  subs : Array Int := #[]
  /-- How many buffers C code got from the view. -/
  exports : Nat := 0
instance : Nonempty MView := ⟨{ store := default, shape := #[], strides := #[] }⟩
def MView.obj (m : MView) : Value := match m.owner, m.store with
  | .unbound, .const v => v
  | .unbound, .cell r => .bytearray r
  | .unbound, _ => .none
  | v, _ => v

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
  if !m.subs.isEmpty then false else
  -- one dimension: the step counts even when there is nothing (`init_flags`)
  if m.shape.size == 1 then m.shape[0]! == 1 || m.strides[0]! == m.item else
  m.shape.contains 0 || ((Array.range m.shape.size).all fun i => m.shape[i]! ≤ 1 || m.strides[i]! == (stridesOf m.shape m.item)[i]!)
def MView.fContig (m : MView) : Bool :=
  if !m.subs.isEmpty then false else
  if m.shape.size == 1 then m.cContig else
  m.shape.contains 0 || ((Array.range m.shape.size).all fun i => m.shape[i]! ≤ 1 || m.strides[i]! == (stridesOf m.shape.reverse m.item).reverse[i]!)

-- The bytes of a cell (`bytearray`, `array`, `BytesIO`) move when Lean changes them while something else holds them. Where their address is
-- known outside, they must stay in place, and what is written there must not change another value.

/-- Bytes lent to C code: one more reference is held, so that Lean copies them rather than change them. -/
structure Pin where
  cell : U
  bytes : ByteArray
  count : Nat
/-- By address of the cell. -/
initialize pins : Cell (Std.HashMap USize Pin) ← mkCell {}
initialize pinned : Cell Bool ← mkCell false
/-- To call before what C knows is read or given to it: what Lean changed is put back in the place that C knows, and the cell has that again. -/
initialize pinSync : Cell (BaseIO Unit) ← mkCell (pure ())
/-- Cells whose address a program asked for, by address, with the number of the question. -/
structure Asked where
  tab : Std.HashMap USize Nat := {}
  no : Nat := 0
  most : Nat := 256
  deriving Inhabited
initialize asked : Cell Asked ← mkCell {}
/-- Is there anything in `pins` or `asked`? -/
initialize placed : Cell Bool ← mkCell false
@[noinline] def ownBytes (r : U) : BaseIO ByteArray := do
  let b ← (r.ref ByteArray).get
  return if (← pins.get).contains r.raw || (← asked.get).tab.contains r.addr then b.extract 0 b.size else b
/-- The bytes of a cell, for a value or for code that runs the program meanwhile: a copy, when their address is known outside. To look at
them, the cell is enough. -/
@[inline] def cellBytes (r : U) : BaseIO ByteArray := do if ← placed.get then ownBytes r else (r.ref ByteArray).get
/-- Put other bytes in a cell: in the place of the old ones when there are as many. -/
def putAll (c : Cell ByteArray) (b : ByteArray) : BaseIO Unit := c.modify fun d => if d.size == b.size then b.copySlice 0 d 0 b.size else b

@[inline] def bytesIn (v : @& Value) : ByteArray := match v with
  | .bytes b => b
  | v => match v.prim with | .bytes b => b | _ => .empty
/-- To look at: `MView.bytes` gives bytes that can be kept. -/
@[inline] def Store.get (s : Store) : BaseIO ByteArray := match s with | .cell r => (r.ref ByteArray).get | .const v => pure (bytesIn v) | .mem m => m.read 0 m.size
/-- Bytes holding the `n` ones at `off`, with their position. -/
@[inline] def Store.part (s : Store) (off n : Nat) : BaseIO (ByteArray × Nat) := match s with
  | .cell r => return (← (r.ref ByteArray).get, off)
  | .const v => return (bytesIn v, off)
  | .mem m => return (← m.read off n, 0)

/-- Byte offsets of the items, last dimension fastest. -/
partial def MView.offsets (m : MView) : Array Nat := go 0 m.off #[]
where go (d : Nat) (o : Int) (acc : Array Nat) : Array Nat :=
  if d ≥ m.shape.size then acc.push o.toNat else
  (Array.range m.shape[d]!).foldl (fun acc (i : Nat) => go (d + 1) (o + m.strides[d]! * (i : Int)) acc) acc

/-- Offset of the item `i` of dimension `d`, given that of the dimension. -/
def MView.step (m : MView) (d : Nat) (o i : Int) : BaseIO Int := do
  let o := o + m.strides[d]! * i
  let some s := m.subs[d]? | return o
  if s < 0 then return o
  let .mem r := m.store | return o
  let some a := r.addr | return o
  let b ← r.read (o % (2 ^ 64 : Nat)).toNat 8
  return (natAt b 0 8 false : Int) + s - (← a).toNat
/-- Byte offsets of the items, last dimension fastest, through the pointers. -/
partial def MView.places (m : MView) : BaseIO (Array Nat) := do
  if m.subs.isEmpty then return m.offsets
  go 0 m.off #[]
where go (d : Nat) (o : Int) (acc : Array Nat) : BaseIO (Array Nat) := do
  if d ≥ m.shape.size then return acc.push (o % (2 ^ 64 : Nat)).toNat
  let mut acc := acc
  for i in [0:m.shape[d]!] do acc ← go (d + 1) (← m.step d o i) acc
  return acc

def MView.bytes (m : MView) : BaseIO ByteArray := do
  if !m.subs.isEmpty then if let .mem r := m.store then
    let mut out := ByteArray.emptyWithCapacity m.nbytes
    for o in ← m.places do out := out ++ (← r.read o m.item)
    return out
  if let .mem r := m.store then if m.cContig then return ← r.read m.off.toNat m.nbytes
  let b ← m.store.get
  if m.cContig then
    let n := m.nbytes
    if m.off == 0 && n == b.size then return ← if let .cell r := m.store then cellBytes r else pure b
    return b.extract m.off.toNat (m.off.toNat + n)
  let mut out := ByteArray.emptyWithCapacity m.nbytes
  if h : m.shape.size = 1 then
    for i in [0:m.shape[0]] do out := b.copySlice (m.off + m.strides[0]! * (i : Int)).toNat out out.size m.item
    return out
  return m.offsets.foldl (fun (o : ByteArray) k => b.copySlice k o o.size m.item) out

/-- A view without pointers: itself, or a copy. -/
def MView.compact (m : MView) : BaseIO MView := do
  if m.subs.isEmpty then return m
  return { m with owner := m.obj, store := .const (.bytes (← m.bytes)), off := 0, strides := stridesOf m.shape m.item, subs := #[] }

/-- Replace all the bytes seen through a view, in C order. -/
def MView.setBytes (m : MView) (src : ByteArray) : BaseIO Unit := do
  if let .mem r := m.store then
    if m.cContig then r.write m.off.toNat (src.extract 0 m.nbytes)
    else for (o, i) in (← m.places).toList.zipIdx do r.write o (src.extract (i * m.item) ((i + 1) * m.item))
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
/-- The number of tokens at which those that only the table holds are taken out: nothing says when a storage ends. -/
initialize exportMax : Cell Nat ← mkCell 64
/-- Record a new view on the storage `r`. -/
def exportOf (r : U) : BaseIO U := do
  match (← exportTab.get)[r.addr]? with
  | some ts => if let some t := ts[0]? then return t
  | none => pure ()
  let t ← mkU (0 : Nat)
  if (← exportTab.get).size ≥ (← exportMax.get) then
    let mut kept := {}
    for (k, ts) in (← exportTab.modifyGet fun t => (t, {})) do if (← elemRefs ts 0) > 1 then kept := kept.insert k ts
    exportTab.set kept
    exportMax.set (max 64 (2 * (← exportTab.get).size))
  exportTab.modify (·.insert r.addr #[t])
  return t
def exportedAt (a : USize) : BaseIO Bool := do
  if (← exportTab.get).isEmpty then return false
  match (← exportTab.get)[a]? with
  | none => return false
  | some ts =>
    if (← elemRefs ts 0) > 1 then return true
    exportTab.modify (·.erase a)
    return false
/-- Is some view looking at the storage? -/
def exported (r : U) : BaseIO Bool := exportedAt r.addr
/-- To call before the size of a `bytearray` changes. -/
def noExports (r : U) (msg := "Existing exports of data: object cannot be re-sized") : M Unit := do
  if ← exported r then raise "BufferError" msg

/-- The program gets the address of the bytes of a cell, which is good as long as there are as many: nothing says when it is not used any more.
The last 128 are known, and those that a view looks at. -/
def askPlace (r : U) : BaseIO Unit := do
  -- the bytes must not be those of another value
  if !(← pins.get).contains r.raw then (r.ref ByteArray).modify fun b => if b.size == 0 then b else b.set! 0 (b.get! 0)
  if (← asked.get).tab.size ≥ (← asked.get).most then
    let old ← asked.modifyGet fun a => (a, { a with tab := {} })
    let mut t : Std.HashMap USize Nat := {}
    for (k, n) in old.tab.toArray do if ← (if n + 128 > old.no then pure true else exportedAt k) then t := t.insert k n
    asked.set { old with tab := t, most := max 256 (2 * t.size) }
  asked.modify fun a => { a with tab := a.tab.insert r.addr a.no, no := a.no + 1 }
  placed.set true

def viewOn (obj : Value) (r : U) (ro : Bool := false) (format : String := "B") (item : Nat := 1) : BaseIO MView := do
  let n := (← (r.ref ByteArray).get).size / item
  return { owner := if obj matches .bytearray _ then .unbound else obj, store := .cell r, token := some (← exportOf r), format, item, shape := #[n], strides := #[(item : Int)], ro }
/-- `b`: the bytes of `v`. -/
def viewConst (v : Value) (b : ByteArray) : MView := { store := .const v, shape := #[b.size], strides := #[1] }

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
      if let some m ← bufOf? v.prim then return some (← lease { obj := v, view := { m with owner := v }, wrapped := false })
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
    return { l.view with owner := if l.wrapped then w else l.obj, token := some (← mkU g) }
  viaPy (f : Value) (give : Bool) : M (Option MView) := do
    match ← call f #[v, .int flags] with
    | .mview r =>
      let m ← (r.ref MView).get
      if m.released then released
      -- a view of the object itself comes from the built-in base class
      if give then return some (← lease { obj := v, view := m, wrapped := true, given := if (← m.obj.is v) then none else some r })
      return some { m with owner := .obj leaseT (← mkU Dict.empty) .unbound }
    | x => typeError s!"__buffer__ returned non-memoryview object" |> fun (r : M (Option MView)) => (let _ := x; r)

/-- Contents of a bytes-like object. -/
def bytesOf? (v : Value) : M (Option ByteArray) := do
  match v with
  | .bytes b => return some b
  | .bytearray r => return some (← cellBytes r)
  | .int _ | .str _ | .wide _ | .none | .tuple _ | .list _ | .dict _ | .float _ | .bool _ => return none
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
/-- The same where a buffer that is refused is no buffer. -/
def bytesPlain? (v : Value) : M (Option ByteArray) := do
  try bytesOf? v catch e => if ← isExc e "Exception" then return none else throw e
/-- `bufOf?` where a buffer that is refused is no buffer. -/
def bufPlain? (v : Value) : M (Option MView) := do
  try bufOf? v 0 catch e => if ← isExc e "Exception" then return none else throw e

/-- The result `r` of an operation on `v`. Only an object that is exactly of class `bytes` or `tuple` is given back when nothing changes:
for one of a subclass, or a buffer, what it holds is copied into a new object. -/
def anew (v r : Value) : BaseIO Value := do
  if let .tuple a := r then
    if let .obj .. := v then if let .tuple b := v.prim then if (← sameArr a b).1 then return .tuple (Array.mkEmpty a.size ++ a)
    return r
  if let .bytearray c := r then
    if ← placed.get then if let .bytearray d := v.prim then
      if (← sameBytes (← (d.ref ByteArray).get) (← (c.ref ByteArray).get)).1 then (c.ref ByteArray).set (← ownBytes d)
    return r
  let .bytes b := r | return r
  if b.size ≤ 1 || v matches .bytes _ then return r
  let held ← match v.prim with
    | .bytes a => pure a
    | .bytearray c => (c.ref ByteArray).get
    | .mview m => match (← (m.ref MView).get).store with | .mem _ => return r | s => s.get
    | _ => return r
  return if (← sameBytes held b).1 then .bytes (b.extract 0 b.size) else r
/-- Both together, in a place of that size when it is a large one: `x ++ y` would copy `x`, then double it. -/
def catBytes (x y : ByteArray) : ByteArray := if x.size + y.size > 0x40000 then ByteArray.emptyWithCapacity (x.size + y.size) ++ x ++ y else x ++ y
/-- `a + b`, where `a` holds `x` and `b` holds `y`: one of them if the other is empty, as CPython does. -/
def addBytes (a b : Value) (x y : ByteArray) : Value :=
  if y.size == 0 && a matches .bytes _ then a else if x.size == 0 && b matches .bytes _ then b
  else .bytes (catBytes x y)

-- ============================================================
-- Items
-- ============================================================

def readNat (b : ByteArray) (o n : Nat) (big : Bool := false) : Nat :=
  if o + n ≤ b.size then natAt b o (o + n) big else
  let b := b.extract o (o + n)
  natAt (b ++ repByte (n - b.size) 0) 0 n big
def readInt (b : ByteArray) (o n : Nat) (big : Bool := false) : Int :=
  let r := readNat b o n big
  if n == 0 || (b[if big then o else o + n - 1]?.getD 0) < 128 then r else
  if n == 8 then r.toUInt64.toInt64.toInt else (r : Int) - (1 <<< (8 * n) : Nat)
/-- Is `x` a value of an integer of `n` bytes? -/
def fitsInt (x : Int) (n : Nat) (signed : Bool) : Bool :=
  match x with
  | .ofNat 0 => true
  | .ofNat m => m.log2 < 8 * n - (if signed then 1 else 0)
  | .negSucc m => signed && (m == 0 || m.log2 < 8 * n - 1)
def writeNat (v n : Nat) (big : Bool := false) : ByteArray := putNat v n big (ByteArray.emptyWithCapacity n)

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
  | 'f' => some (.float (ofRawBits32 (readNat b o 4 big).toUInt32).toFloat)
  | 'd' => some (.float (ofRawBits (readNat b o 8 big).toUInt64))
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
  sizeOk (m.nbytes + m.nbytes / max 1 m.item * 48)
  let m ← m.compact
  let b ← m.store.get
  let rec go (d : Nat) (o : Int) : BaseIO Value := do
    if d ≥ m.shape.size then return (unpackItem c b o.toNat m.item).getD .none
    mkList (← (Array.range m.shape[d]!).mapM fun (i : Nat) => go (d + 1) (o + m.strides[d]! * (i : Int)))
  go 0 m.off
def viewItems (m : MView) : M (Array Value) := do
  let c := viewChar m.format
  if (nativeSize c).isNone then raise "NotImplementedError" s!"memoryview: unsupported format {m.format}"
  sizeOk (m.nbytes + m.nbytes / max 1 m.item * 48)
  let m ← m.compact
  let b ← m.store.get
  return m.offsets.map fun o => (unpackItem c b o m.item).getD .none

end LeanPython.VM
