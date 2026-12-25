/- C API: the buffer protocol in both directions, `memoryview` (`pybuffer.h`, `memoryobject.h`).

Memory lent to C must stay in place while the values of Lean move at each change of what is shared. The bytes of a cell
(`bytearray`, `array`...) are lent where they are and one more reference to them is kept, so that Lean copies them rather than
change them; `pinSync` then brings the changes back to the place that C knows before it runs. The tables are in `VM/Buffer.lean`: other values
get copies of these bytes (`cellBytes`). -/
import LeanPython.VM.Capi.Mem
import LeanPython.VM.Memview
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32)
open Off

-- ============================================================
-- Bytes of cells, kept in place
-- ============================================================

@[extern c inline "((size_t)lean_sarray_cptr(#1))"] private opaque dataPrim (b : @& ByteArray) : BaseIO USize
@[noinline] def dataAt (b : @& ByteArray) : BaseIO USize := dataPrim b

/-- Tell the node of a bytearray that has a mirror who looks after the place of its bytes. -/
private def mark (r : U) (w : USize) : BaseIO Unit := do
  let p ← mirrorGet (← keyOf (.bytearray r))
  if p != 0 then
    let n ← nodeOf p
    if n != 0 then if (← peek (n + 64)) == 2 then poke (n + 48) w
/-- Address of the bytes of a cell, which stay there until as many `unpinCell`. Their number must not change meanwhile (`exportOf`). -/
def pinCell (r : U) : BaseIO USize := do
  match (← pins.get)[r.raw]? with
  | some p =>
    pins.modify (·.insert r.raw { p with count := p.count + 1 })
    dataAt p.bytes
  | none =>
    -- a copy of our own: the bytes may be shared with a value that must not change
    (r.ref ByteArray).modify roomy
    let b ← (r.ref ByteArray).get
    pins.modify (·.insert r.raw { cell := r, bytes := b, count := 1 })
    pinned.set true
    placed.set true
    mark r 1
    dataAt b
def unpinCell (r : U) : BaseIO Unit := do
  let some p := (← pins.get)[r.raw]? | return
  if p.count > 1 then pins.modify (·.insert r.raw { p with count := p.count - 1 })
  else
    pins.modify (·.erase r.raw)
    mark r 0
    if (← pins.get).isEmpty then
      pinned.set false
      placed.set (!(← asked.get).tab.isEmpty)
initialize pinSync.set do
  for (_, p) in ← pins.get do
    let b ← (p.cell.ref ByteArray).get
    let (old, new) := (← dataAt p.bytes, ← dataAt b)
    if old != new && b.size == p.bytes.size then
      memcpy old new b.usize
      (p.cell.ref ByteArray).set p.bytes
    mark p.cell 1

-- ============================================================
-- Buffers of Lean, given to C
-- ============================================================

/-- What a view given to C holds, until `PyBuffer_Release`. -/
structure Loan where
  view : MView
  pin : Option U := none
  /-- The `memoryview` that the buffer comes from. -/
  via : Option U := none
instance : Nonempty Loan := ⟨{ view := Classical.choice inferInstance }⟩

-- The block that `internal` points to: the owner, the word of the `Loan`, then the format, the shape and the strides.

def bufferError {α : Type} (m : String) : M α := raise "BufferError" m

/-- The blocks in use. -/
initialize viewBlocks : Cell (Std.HashSet USize) ← mkCell {}
/-- The block of a view, if it is `fillView` that filled it: others leave anything in `internal` (NumPy's scalars). -/
def loanOf (v : USize) : BaseIO USize := do
  let l ← peek (v + buf.internal)
  return if l != 0 && (← viewBlocks.get).contains l then l else 0
/-- What an owner has lent. -/
structure Lender where
  /-- The blocks in use. -/
  blocks : Std.HashSet USize := {}
  /-- How many buffers were given back without their block. -/
  lost : Nat := 0
  pin : Option U := none
  via : Option U := none
  deriving Nonempty
/-- The owners, once a buffer was given back through another `Py_buffer` than the one that `fillView` filled, with `obj` and `buf` alone (msgspec): nothing
says which block it had, and others may still read their shape in theirs. So the owner is told at once, and the blocks go when as many buffers were given back. -/
initialize lenders : Cell (Option (Std.HashMap USize Lender)) ← mkCell none
private def lends (t : Std.HashMap USize Lender) (l : USize) : BaseIO (Std.HashMap USize Lender) := do
  let owner ← peek l
  let u ← ((← getU (← peek (l + 8))).ref Loan).get
  return t.alter owner fun o => let o := o.getD {}; some { o with blocks := o.blocks.insert l, pin := u.pin, via := u.via }
private def freeBlock (l : USize) : BaseIO Loan := do
  viewBlocks.modify (·.erase l)
  let u ← takeU (← peek (l + 8))
  cfree l
  (u.ref Loan).get
/-- An owner that got back all that it lent has no blocks any more. -/
private def settle (owner : USize) : BaseIO Unit := do
  let some t ← lenders.get | return
  let some o := t[owner]? | return
  if o.blocks.size == o.lost then
    for l in o.blocks do discard <| freeBlock l
    lenders.modify (·.map (·.erase owner))
/-- One buffer less for its owner. -/
private def giveBack (pin via : Option U) : BaseIO Unit := do
  if let some r := pin then unpinCell r
  if let some r := via then (r.ref MView).modify fun m => { m with exports := m.exports - 1 }
/-- What stands in `internal` if `PyBuffer_FillInfo` made a buffer for an object of ours: there is no block. -/
def noBlock : USize := 1
/-- A buffer of `owner` is given back without its block. -/
def lostLoan (owner : USize) : BaseIO Unit := do
  if (← lenders.get).isNone then
    let mut t := {}
    for l in ← viewBlocks.get do t ← lends t l
    lenders.set (some t)
  let some o := (← lenders.get).bind (·[owner]?) | return
  giveBack o.pin o.via
  lenders.modify (·.map (·.modify owner fun o => { o with lost := o.lost + 1 }))
  settle owner

/-- Fill a `Py_buffer` from a view; `owner` is a reference that it takes. -/
def fillView (v : USize) (m : MView) (owner : USize) (flags : UInt32) (bytesAt : USize := 0) (via : Option U := none) : M Unit := do
  let f := flags.toNat
  let bad (msg : String) : M Unit := do
    decRef owner
    poke (v + buf.obj) 0
    bufferError msg
  let view ← if m.obj matches .mview _ then pure true else if (← flagsOf (← tyOf owner)) &&& fMirror != 0 then pure ((← fromC owner) matches .mview _) else pure false
  let pre := if view then "memoryview: " else ""
  if f &&& 1 != 0 && m.ro then bad (if view then "memoryview: underlying buffer is not writable" else "Object is not writable.")
  if f &&& 0x38 == 0x38 && !m.cContig then bad s!"{pre}underlying buffer is not C-contiguous"
  if f &&& 0x58 == 0x58 && !m.fContig then bad s!"{pre}underlying buffer is not Fortran contiguous"
  if f &&& 0x98 == 0x98 && !(m.cContig || m.fContig) then bad s!"{pre}underlying buffer is not contiguous"
  if f &&& 0x18 != 0x18 && !m.cContig then bad s!"{pre}underlying buffer is not C-contiguous"
  if f &&& 8 != 8 && f &&& 4 != 0 then bad s!"{pre}cannot cast to unsigned bytes if the format flag is present"
  if f &&& 0x118 != 0x118 && !m.subs.isEmpty then bad s!"{pre}underlying buffer requires suboffsets"
  let n := m.shape.size
  let fmt := m.format.toUTF8
  let l ← calloc (16 + (fmt.size + 8).toUSize + n.toUSize * 24)
  let mut pin := none
  let base ← if bytesAt != 0 then pure bytesAt else match m.store with
    | .const v => dataAt (bytesIn v)
    | .cell r => pin := some r; pinCell r
    | .mem r => match r.addr with
      | some a => a
      | none => do
        cfree l
        bad "the memory of this object has no address"
        pure 0
  let sh := l + 16
  let st := sh + n.toUSize * 8
  let sb := st + n.toUSize * 8
  let fm := sb + n.toUSize * 8
  viewBlocks.modify (·.insert l)
  poke l owner
  poke (l + 8) (← ownU (← mkU ({ view := m, pin, via } : Loan)))
  if let some r := via then (r.ref MView).modify fun m => { m with exports := m.exports + 1 }
  if let some t ← lenders.modifyGet fun t => (t, none) then lenders.set (some (← lends t l))
  for i in [0:n] do
    poke (sh + i.toUSize * 8) m.shape[i]!.toUSize
    poke (st + i.toUSize * 8) (Ffi.usz m.strides[i]!)
    if let some s := m.subs[i]? then poke (sb + i.toUSize * 8) (Ffi.usz s)
  putBytes fm fmt
  poke (v + buf.buf) (base + m.off.toNat.toUSize)
  poke (v + buf.obj) owner
  poke (v + buf.len) m.nbytes.toUSize
  poke (v + buf.itemsize) m.item.toUSize
  poke32 (v + buf.readonly) (if m.ro then 1 else 0)
  poke32 (v + buf.ndim) (if f &&& 8 == 8 then n.toUInt32 else 1)
  poke (v + buf.format) (if f &&& 4 != 0 then fm else 0)
  poke (v + buf.shape) (if f &&& 8 == 8 && n != 0 then sh else 0)
  poke (v + buf.strides) (if f &&& 0x18 == 0x18 && n != 0 then st else 0)
  poke (v + buf.suboffsets) (if m.subs.isEmpty then 0 else sb)
  poke (v + buf.internal) l
/-- Give back what `fillView` took, `obj` apart. -/
def dropLoan (v : USize) : BaseIO Unit := do
  let l ← loanOf v
  if l != 0 then
    let owner ← peek l
    poke (v + buf.internal) 0
    let u ← freeBlock l
    giveBack u.pin u.via
    if (← lenders.get).isSome then
      lenders.modify (·.map (·.modify owner fun o => { o with blocks := o.blocks.erase l }))
      settle owner

/-- `bf_getbuffer` of the values of Lean. -/
def giveBuffer (p v : USize) (flags : UInt32) : M Unit := do
  if v == 0 then bufferError "PyObject_GetBuffer: view==NULL argument is obsolete"
  poke (v + buf.obj) 0
  let x ← fromC p
  let some m ← bufOf? x flags.toNat | typeError s!"a bytes-like object is required, not '{← typeName x}'"
  -- the bytes of a `bytes` stand in its block already, with a zero after them
  if x matches .bytes _ then
    incRef p
    fillView v m p flags (p + Off.bytes.ob_sval)
  else
    -- the buffer belongs to whom the view says, which is what is given back
    let owner ← if x matches .mview _ then toC x else match m.obj with
      | .obj c .. => if c.is leaseT then toC m.obj else toC x
      | _ => toC x
    -- a view cannot be released as long as its buffers are in use
    fillView v m owner flags (via := if let .mview r := x then some r else none)
@[export PyLean_getbuffer] def leanGetBuffer (p v : USize) (flags : UInt32) : BaseIO USize := int0 (giveBuffer p v flags)
@[export PyLean_releasebuffer] def leanReleaseBuffer (_p v : USize) : BaseIO Unit := dropLoan v

-- ============================================================
-- `pybuffer.h`
-- ============================================================

@[extern c inline "({ extern size_t PyLean_getbuffer(size_t, size_t, uint32_t); (size_t)(void*)PyLean_getbuffer; })"] private opaque leanProcP (u : Unit) : USize
@[extern c inline "({ extern lean_object* PyLean_releasebuffer(size_t, size_t); (size_t)(void*)PyLean_releasebuffer; })"] private opaque leanReleaseP (u : Unit) : USize
@[noinline] private def leanProc : USize := leanProcP ()
@[noinline] private def leanRelease : USize := leanReleaseP ()
/-- `bf_getbuffer` (0) or `bf_releasebuffer` (8) that C code gave to the type of an object. -/
def bufSlot (p o : USize) : BaseIO USize := do
  let t ← peek ((← tyOf p) + ty.tp_as_buffer)
  if t == 0 then return 0
  let f ← peek (t + o)
  return if f == leanProc then 0 else if f == leanRelease then 0 else f
@[export PyObject_CheckBuffer] def checkBuffer (p : USize) : BaseIO UInt32 := do
  if (← bufSlot p 0) != 0 then return 1
  match ← (do
    let v ← fromC p
    match v.prim with
    | .bytes _ | .bytearray _ | .mview _ => return true
    | .opq _ =>
      let t ← typeOfM v
      if ← (← bufHooks.get).anyM fun (k, _) => isSubclassRaw t k then return true
      return (← lookupMro t "__buffer__").isSome
    | .int _ | .str _ | .float _ | .none | .tuple _ | .list _ | .dict _ => return false
    | _ => return (← lookupMro (← typeOfM v) "__buffer__").isSome : M Bool).toBaseIO with
  | .ok true => return 1
  | _ => return 0
def getBuffer (p v : USize) (flags : UInt32) : M Unit := do
  let f ← bufSlot p 0
  if f == 0 then giveBuffer p v flags
  else if (← callC f p v flags.toUSize).toUInt32 != 0 then
    match ← getErr with
    | some e => throw e
    | none => raise "SystemError" "bf_getbuffer failed without setting an exception"
@[export PyObject_GetBuffer] def objectGetBuffer (p v : USize) (flags : UInt32) : BaseIO USize := int0 (getBuffer p v flags)
@[export PyBuffer_Release] def bufferRelease (v : USize) : BaseIO Unit := do
  let p ← peek (v + buf.obj)
  if p != 0 then
    let f ← bufSlot p 8
    -- a function of C may have copied a view of an object of ours, whose block stays until that one is released
    let l ← loanOf v
    if ← (if l != 0 then (· == p) <$> peek l else pure false) then dropLoan v
    else if f != 0 then discard <| callRaw f p v
    else if (← peek (v + buf.internal)) != noBlock then if (← flagsOf (← tyOf p)) &&& fMirror != 0 then lostLoan p
    poke (v + buf.obj) 0
    decRef p

initialize fmtB : Cell USize ← mkCell 0
private def byteFormat : BaseIO USize := do
  if (← fmtB.get) == 0 then fmtB.set (← cdup "B")
  fmtB.get
@[export PyBuffer_FillInfo] def bufferFillInfo (v obj p len : USize) (ro flags : UInt32) : BaseIO USize := leaf (0 - 1) do
  if v == 0 then bufferError "PyBuffer_FillInfo: view==NULL argument is obsolete"
  if flags &&& 1 != 0 && ro != 0 then bufferError "Object is not writable."
  if obj != 0 then incRef obj
  poke (v + buf.obj) obj
  poke (v + buf.buf) p
  poke (v + buf.len) len
  poke32 (v + buf.readonly) (if ro != 0 then 1 else 0)
  poke (v + buf.itemsize) 1
  poke (v + buf.format) (← if flags &&& 4 != 0 then byteFormat else pure 0)
  poke32 (v + buf.ndim) 1
  poke (v + buf.shape) (if flags &&& 8 != 0 then v + buf.len else 0)
  poke (v + buf.strides) (if flags &&& 0x18 == 0x18 then v + buf.itemsize else 0)
  poke (v + buf.suboffsets) 0
  let ours ← if obj == 0 then pure false else pure ((← flagsOf (← tyOf obj)) &&& fMirror != 0)
  poke (v + buf.internal) (if ours then noBlock else 0)
  return 0

/-- Shape of a buffer: dimensions, steps, second pointers, all known or worked out. -/
structure Geo where
  at_ : USize
  item : Nat
  dims : Array Nat
  steps : Array Int
  subs : Array Int
  len : Nat
  fmt : String
  ro : Bool
instance : Inhabited Geo := ⟨⟨0, 1, #[], #[], #[], 0, "B", true⟩⟩
def geoOf (v : USize) : BaseIO Geo := do
  let nd := (← peek32 (v + buf.ndim)).toNat
  let item := (← peek (v + buf.itemsize)).toNat
  let len := (← peek (v + buf.len)).toNat
  let arr (o : USize) : BaseIO (Option (Array Int)) := do
    let a ← peek (v + o)
    if a == 0 then return none
    some <$> (Array.range nd).mapM fun i => return Ffi.toI (← peek (a + i.toUSize * 8))
  let dims := match ← arr buf.shape with
    | some a => a.map (·.toNat)
    -- without `PyBUF_ND`, numpy says 0 dimensions whatever the length is
    | none => if nd == 0 && len == item then #[] else #[if item == 0 then 0 else len / item]
  let steps := (← arr buf.strides).getD (stridesOf dims item)
  let f ← peek (v + buf.format)
  let fmt ← if f == 0 then pure "B" else cstr f
  return { at_ := ← peek (v + buf.buf), item, dims, steps, subs := (← arr buf.suboffsets).getD #[], len, fmt, ro := (← peek32 (v + buf.readonly)) != 0 }
/-- Addresses of the items: the last index goes fastest, or the first with `fortran`. -/
partial def Geo.items (g : Geo) (fortran : Bool := false) : BaseIO (Array USize) := do
  if !g.subs.any (· ≥ 0) then
    if !fortran then return (← go 0 g.at_ #[])
  let n := g.dims.size
  let total := g.dims.foldl (· * ·) 1
  let mut out := Array.mkEmpty total
  let mut idx := Array.replicate n 0
  for _ in [0:total] do
    out := out.push (← place g idx)
    let mut k := if fortran then 0 else n
    for _ in [0:n] do
      let i := if fortran then k else k - 1
      if idx[i]! + 1 < g.dims[i]! then idx := idx.set! i (idx[i]! + 1); break
      idx := idx.set! i 0
      k := if fortran then k + 1 else k - 1
  return out
where
  go (d : Nat) (p : USize) (acc : Array USize) : BaseIO (Array USize) := do
    if d ≥ g.dims.size then return acc.push p
    let mut acc := acc
    let mut q := p
    for _ in [0:g.dims[d]!] do
      acc ← go (d + 1) q acc
      q := q + Ffi.usz g.steps[d]!
    return acc
  place (g : Geo) (idx : Array Nat) : BaseIO USize := do
    let mut p := g.at_
    for i in [0:idx.size] do
      p := p + Ffi.usz (g.steps[i]! * idx[i]!)
      if let some s := g.subs[i]? then if s ≥ 0 then p := (← peek p) + Ffi.usz s
    return p
def Geo.contig (g : Geo) (fortran : Bool) : Bool :=
  if !g.subs.isEmpty then false else
  if g.len == 0 || g.dims.contains 0 then true else
  let want := if fortran then (stridesOf g.dims.reverse g.item).reverse else stridesOf g.dims g.item
  (Array.range g.dims.size).all fun i => g.dims[i]! ≤ 1 || g.steps[i]! == want[i]!
private def isF (c : UInt8) : Bool := c == 'F'.toNat.toUInt8
@[export PyBuffer_IsContiguous] def bufferIsContiguous (v : USize) (order : UInt8) : BaseIO UInt32 := do
  let g ← geoOf v
  let r := if order == 'C'.toNat.toUInt8 then g.contig false else if isF order then g.contig true
    else if order == 'A'.toNat.toUInt8 then g.contig false || g.contig true else false
  return if r then 1 else 0
@[export PyBuffer_GetPointer] def bufferGetPointer (v idx : USize) : BaseIO USize := do
  let mut p ← peek (v + buf.buf)
  let st ← peek (v + buf.strides)
  let sub ← peek (v + buf.suboffsets)
  for i in [0:(← peek32 (v + buf.ndim)).toNat] do
    let o := i.toUSize * 8
    p := p + (← peek (st + o)) * (← peek (idx + o))
    if sub != 0 then
      let s ← peek (sub + o)
      if s.toNat < 2 ^ 63 then p := (← peek p) + s
  return p
@[export PyBuffer_FillContiguousStrides] def bufferFillStrides (nd : UInt32) (shape strides : USize) (item : UInt32) (order : UInt8) : BaseIO Unit := do
  let mut sd := Ffi.usz item.toInt32.toInt
  let n := nd.toNat
  for i in [0:n] do
    let k := (if isF order then i else n - 1 - i).toUSize
    poke (strides + k * 8) sd
    sd := sd * (← peek (shape + k * 8))
@[export PyBuffer_ToContiguous] def bufferToContiguous (dst v len : USize) (order : UInt8) : BaseIO USize := leaf (0 - 1) do
  let g ← geoOf v
  if len.toNat != g.len then valueError "PyBuffer_ToContiguous: len != view->len"
  let f := isF order || (order == 'A'.toNat.toUInt8 && !g.contig false && g.contig true)
  if g.contig f then memcpy dst g.at_ len
  else
    let mut d := dst
    for p in ← g.items f do
      memcpy d p g.item.toUSize
      d := d + g.item.toUSize
  return 0
@[export PyBuffer_FromContiguous] def bufferFromContiguous (v src len : USize) (order : UInt8) : BaseIO USize := do
  let g ← geoOf v
  let len := min len.toNat g.len
  let f := isF order
  if g.contig f then memcpy g.at_ src len.toUSize
  else
    let mut s := src
    for p in (← g.items f).extract 0 (len / g.item) do
      memcpy p s g.item.toUSize
      s := s + g.item.toUSize
  return 0
@[export PyObject_CopyData] def objectCopyData (dst src : USize) : BaseIO USize := int0 do
  if (← checkBuffer dst) == 0 || (← checkBuffer src) == 0 then typeError "both destination and source must be bytes-like objects"
  let (a, b) := (← calloc bufSize, ← calloc bufSize)
  try
    getBuffer dst a 0x11D
    try
      getBuffer src b 0x11C
      try
        let (x, y) := (← geoOf a, ← geoOf b)
        if x.len < y.len then bufferError "destination is too small to receive data from source"
        if x.contig false && y.contig false || x.contig true && y.contig true then memcpy x.at_ y.at_ y.len.toUSize
        else for (p, q) in (← x.items).zip (← y.items) do memcpy p q x.item.toUSize
      finally bufferRelease b
    finally bufferRelease a
  finally
    cfree a
    cfree b
@[export PyBuffer_SizeFromFormat] def bufferSizeFromFormat (f : USize) : BaseIO USize := api (0 - 1) do
  let .int n ← call (← getattr (← importModule "struct") "calcsize") #[.str (← cstr f)] | return 0 - 1
  return Ffi.usz n

-- ============================================================
-- Buffers of C, seen from Lean
-- ============================================================

/-- Memory at a fixed address. -/
def rawMem (p : USize) (n : Nat) : RawMem :=
  { size := n, read := fun o k => getBytes (p + o.toUSize) k.toUSize, write := fun o b => putBytes (p + o.toUSize) b, addr := some (pure p) }

initialize viewT : Value ← mkType "managedbuffer" (some objectT)
/-- View on a `Py_buffer`, which is released, then freed, when nobody looks any more. -/
def viewOfC (v : USize) (obj : Value) : M MView := do
  let g ← geoOf v
  -- the part of memory that the items are in
  let ends := (Array.range g.dims.size).map fun i => g.steps[i]! * (Int.ofNat g.dims[i]! - 1)
  let empty := g.dims.contains 0
  let low : Int := if empty then 0 else ends.foldl (fun a x => if x < 0 then a + x else a) 0
  let high : Int := if empty then 0 else ends.foldl (fun a x => if x > 0 then a + x else a) (g.item : Int)
  -- without dimensions, it is the length that says how many bytes there are (Cython's `ndim = 0` in lxml)
  let high := if g.dims.isEmpty then max high g.len else high
  let o ← mkObj viewT (.opq (← mkU v))
  let own ← mkOwner (← mkU o)
  if g.dims.size > 64 then valueError "memoryview: number of dimensions must not exceed 64"
  if !g.subs.isEmpty then
    return { owner := obj, store := .mem (rawMem g.at_ 0), token := some (← mkU own)
             format := g.fmt, item := g.item, shape := g.dims, strides := g.steps, subs := g.subs, ro := g.ro }
  return { owner := obj, store := .mem (rawMem (g.at_ + Ffi.usz low) (high - low).toNat), token := some (← mkU own), off := -low
           format := g.fmt, item := g.item, shape := g.dims, strides := g.steps, ro := g.ro }
initialize
  regS viewT "__del__" "" fun v _ => do
    let c ← payload USize v
    let p ← c.get
    c.set 0
    if p != 0 then
      bufferRelease p
      cfree p
    return .none
  if let .cls r := viewT then modCls r ({ · with hasDel := true })
  nativeBuf.set <| some fun v flags => do
    let p ← nativeOf v
    if ← pure (p == 0) <||> (· == 0) <$> bufSlot p 0 then return none
    let w ← calloc bufSize
    try getBuffer p w flags.toUInt32
    catch e => cfree w; throw e
    let o ← peek (w + buf.obj)
    let own ← if o == 0 then pure .none else fromC o
    return some (← viewOfC w own)

initialize wrapBuffer.set fun v f flags => do
  let p ← toC v
  let w ← calloc bufSize
  let r ← (callC f p w flags).toBaseIO
  decRef p
  if (match r with | .ok r => r.toUInt32 != 0 | .error _ => true) then
    cfree w
    match ← getErr with
    | some e => throw e
    | none => raise "SystemError" "bf_getbuffer failed without setting an exception"
  let o ← peek (w + buf.obj)
  let own ← if o == 0 then pure .none else fromC o
  viewNew (← viewOfC w own)

/-- `PyMemoryViewObject.view`, `PyPickleBufferObject.view` -/
def viewAt : USize := 56
/-- Blocks of views that C code asked for, each with the address of its bytes, until C returns: it may make them show something else
(`PyMemoryView_GET_BUFFER`). -/
initialize viewsNew : Cell (Array (USize × USize)) ← mkCell #[]
/-- The block of the `bytes` that the next view is made of, or 0: C code may still fill it. -/
initialize viewFrom : Cell USize ← mkCell 0
def viewC (m : MView) (own : USize := 0) : M USize := do
  viewFrom.set own
  toC (← viewNew m)
initialize viewsHook.set do
  for (p, was) in ← viewsNew.modifyGet fun a => (a, #[]) do
    let v := p + viewAt
    let .mview r := (← getV (← peek (wordAt p))).prim | continue
    let m ← (r.ref MView).get
    if m.released then continue
    -- bytes that C code fills once it has a view of them
    let o ← peek (v + buf.obj)
    if m.obj matches .bytes _ then if ← refilled o (← peek (wordAt o)) then
      if let .ok x@(.bytes _) ← (fromC o).toBaseIO then (r.ref MView).modify ({ · with owner := .unbound, store := .const x })
    let m ← (r.ref MView).get
    let g ← geoOf v
    if g.at_ == was && g.dims == m.shape && g.steps == m.strides && g.item == m.item && g.ro == m.ro then continue
    let off := m.off + Ffi.toI (g.at_ - was)
    let size ← match m.store with
      | .const v => pure (bytesIn v).size
      | .cell r => pure (← (r.ref ByteArray).get).size
      | .mem r => pure r.size
    -- other memory than that of the object
    let far := off < 0 || off + g.len > size
    (r.ref MView).set { m with
      store := if far then .mem (rawMem g.at_ g.len) else m.store, off := if far then 0 else off
      format := g.fmt, item := g.item, shape := g.dims, strides := g.steps, subs := g.subs, ro := g.ro }

@[export PyMemoryView_FromObject] def memoryviewFromObject (p : USize) : BaseIO USize := api 0 do
  let x ← fromC p
  match ← bufOf? x with
  | some m => viewC m (if x matches .bytes _ then p else 0)
  | none => typeError s!"memoryview: a bytes-like object is required, not '{← typeName x}'"
@[export PyMemoryView_FromMemory] def memoryviewFromMemory (mem size : USize) (flags : UInt32) : BaseIO USize := api 0 do
  viewC { store := .mem (rawMem mem size.toNat), shape := #[size.toNat], strides := #[1], ro := flags &&& 0x200 == 0 }
@[export PyMemoryView_FromBuffer] def memoryviewFromBuffer (v : USize) : BaseIO USize := api 0 do
  if (← peek (v + buf.buf)) == 0 then valueError "PyMemoryView_FromBuffer(): info->buf must not be NULL"
  let w ← calloc bufSize
  memcpy w v bufSize
  poke (w + buf.obj) 0
  viewC { ← viewOfC w .none with owner := .none }
@[export PyMemoryView_GetContiguous] def memoryviewContiguous (p : USize) (kind : UInt32) (order : UInt8) : BaseIO USize := api 0 do
  let x ← fromC p
  let some m ← bufOf? x | typeError s!"memoryview: a bytes-like object is required, not '{← typeName x}'"
  if kind == 0x200 && m.ro then bufferError "underlying buffer is not writable"
  let f := isF order
  if (if f then m.fContig else if order == 'A'.toNat.toUInt8 then m.cContig || m.fContig else m.cContig) then return ← viewC m
  if kind == 0x200 then bufferError "writable contiguous buffer requested for a non-contiguous object."
  if !f then
    let b ← m.bytes
    viewC { viewConst (.bytes b) b with format := m.format, item := m.item, shape := m.shape, strides := stridesOf m.shape m.item }
  else
    let m ← m.compact
    let t : MView := { m with shape := m.shape.reverse, strides := m.strides.reverse }
    let b ← t.bytes
    viewC { viewConst (.bytes b) b with format := m.format, item := m.item, shape := m.shape, strides := (stridesOf m.shape.reverse m.item).reverse }

-- ============================================================
-- Blocks of `memoryview`, `PickleBuffer`
-- ============================================================

@[export PyPickleBuffer_FromObject] def picklebufferNew (p : USize) : BaseIO USize := obj do
  call (← getattr (← importModule "pickle") "PickleBuffer") #[← fromC p]
/-- The view of a `PickleBuffer`, lent with the mirror. -/
@[export PyPickleBuffer_GetBuffer] def picklebufferGet (p : USize) : BaseIO USize := api 0 do
  let v ← fromC p
  if !(← isSubclassRaw (← typeOfM v) (← getattr (← importModule "pickle") "PickleBuffer")) then
    typeError s!"expected PickleBuffer, {← typeName v} found"
  if (← mirrorAt (p + 5)) == 0 then
    let w ← calloc bufSize
    try giveBuffer p w 0x11C catch e => cfree w; throw e
    -- it does not hold its own object
    decRef (← peek (w + buf.obj))
    discard <| table 0 1 (p + 5) w
  mirrorAt (p + 5)
@[export PyPickleBuffer_Release] def picklebufferRelease (p : USize) : BaseIO USize := int0 do discard <| callMeth (← fromC p) "release" #[]

-- the buffers of Python 2: their address stays in use after the release
def oldBuffer (p out len : USize) (flags : UInt32) : M Unit := do
  if p == 0 || out == 0 || len == 0 then raise "SystemError" "null argument to internal routine"
  let v ← calloc 80
  try getBuffer p v flags catch e => cfree v; throw e
  poke out (← peek (v + buf.buf))
  poke len (← peek (v + buf.len))
  let l ← loanOf v
  if l != 0 then if let some r := (← ((← getU (← peek (l + 8))).ref Loan).get).pin then askPlace r
  bufferRelease v
  cfree v
@[export PyObject_AsCharBuffer] def asCharBuffer (p out len : USize) : BaseIO USize := int0 (oldBuffer p out len 0)
@[export PyObject_AsReadBuffer] def asReadBuffer (p out len : USize) : BaseIO USize := int0 (oldBuffer p out len 0)
@[export PyObject_AsWriteBuffer] def asWriteBuffer (p out len : USize) : BaseIO USize := int0 do
  try oldBuffer p out len 1 catch e =>
    if p == 0 || out == 0 || len == 0 then throw e
    typeError "expected a writable bytes-like object"
@[export PyObject_CheckReadBuffer] def checkReadBuffer (p : USize) : BaseIO USize := do
  let v ← calloc 80
  let r ← (getBuffer p v 0).toBaseIO
  if r matches .ok _ then bufferRelease v
  cfree v
  return if r matches .ok _ then 1 else 0

initialize
  let old ← moreFill.get
  moreFill.set fun v pay p => do
    match pay with
    | .mview r =>
      let m ← (r.ref MView).get
      poke (p + 32) (0 - 1)
      if m.released then poke32 (p + 40) 1; return
      let own ← viewFrom.modifyGet fun own => (own, 0)
      let owner ← if own != 0 then do incRef own; pure own else if m.obj matches .none then pure 0 else toC m.obj
      let held ← if owner == 0 then do incRef noneC; pure noneC else pure owner
      match ← (fillView (p + viewAt) m held 0x11C (if own != 0 then own + Off.bytes.ob_sval else 0)).toBaseIO with
      | .ok _ =>
        if owner == 0 then poke (p + viewAt + buf.obj) 0
        viewsNew.modify (·.push (p, ← peek (p + viewAt + buf.buf)))
        lookSoon.modify (·.push 0)
      | .error _ => poke32 (p + 40) 1
      poke32 (p + 40) ((if m.cContig then 2 else 0) ||| (if m.fContig then 4 else 0) ||| (if m.shape.isEmpty then 8 else 0))
    | _ => old v pay p
  let old ← moreFree.get
  moreFree.set fun v p => do
    if v.prim matches .mview _ then
      if (← viewsNew.get).size > 0 then viewsNew.modify (·.filter (·.1 != p))
      dropLoan (p + viewAt)
      decRef? (← peek (p + viewAt + buf.obj))
    else
      let w ← mirrorAt (p + 5)
      if w != 0 && (v matches .obj ..) then
        discard <| table 0 2 (p + 5) 0
        dropLoan w
        cfree w
      old v p

end LeanPython.VM.Capi
