/- `memoryview`: items, methods; packing of numbers into bytes. -/
import LeanPython.VM.Text
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM

/-- Bits of a float at 2, 4 or 8 bytes. -/
def packFloat (f : Float) (n : Nat) (native : Bool := false) : M Nat := do
  if n == 8 then return (rawBits f).toNat
  if n == 4 then
    let r := f.toFloat32
    if r.isInf && !f.isInf && !native then raise "OverflowError" "float too large to pack with f format"
    return (rawBits32 r).toNat
  let s := if isNegF f then 0x8000 else 0
  if f.isNaN then return s + 0x7E00
  if f.isInf then return s + 0x7C00
  let (_, m, e) := floatParts f
  let q (sh : Int) : Nat := if e + sh ≥ 0 then m <<< (e + sh).toNat else divRound m (1 <<< (-(e + sh)).toNat)
  if m == 0 then return s
  let ex : Int := e + m.log2
  if ex < -14 then return s + q 24
  let r := q (10 - ex)
  let v := ((ex + 15) * 1024 : Int) + r - 1024
  if v ≥ 0x7C00 then raise "OverflowError" "float too large to pack with e format"
  return s + v.toNat

def twos (v : Int) (n : Nat) : Nat :=
  if n < 8 then (v.toInt64.toUInt64 &&& ((1 <<< (8 * n.toUInt64)) - 1)).toNat else (v % (1 <<< (8 * n) : Nat)).toNat

/-- Bytes of a value stored in a view; the errors are those of `memoryview`. -/
def viewPack (fmt : String) (v : Value) : M ByteArray := do
  let c := viewChar fmt
  let some (n, signed) := nativeSize c | raise "NotImplementedError" s!"memoryview: unsupported format {fmt}"
  let badType {α : Type} : M α := typeError s!"memoryview: invalid type for format '{fmt}'"
  let badVal {α : Type} : M α := valueError s!"memoryview: invalid value for format '{fmt}'"
  match c with
  | '?' => return ⟨#[if ← truthy v then 1 else 0]⟩
  | 'c' => match v.prim with
    | .bytes b => if b.size != 1 then badVal else return b
    | _ => badType
  | 'e' | 'f' | 'd' =>
    let failed {α : Type} (e : Value) : M α := do if ← isExc e "TypeError" then badType else if ← isExc e "OverflowError" then badVal else throw e
    let x ← try toFloat v catch e => failed e
    return writeNat (← try packFloat x n (c == 'f') catch e => failed e) n
  | _ =>
    let some x ← index? v | badType
    let lim : Int := (1 <<< (8 * n) : Nat)
    if (if signed then x < -(lim / 2) || x ≥ lim / 2 else x < (if c == 'P' then -(lim / 2) else 0) || x ≥ lim) then badVal
    return writeNat (twos x n) n

def viewNew (m : MView) : BaseIO Value := return .mview (← mkU { m with guard := none, hash := none, exports := 0 })
def rdView (r : U) : M MView := do
  let m ← (r.ref MView).get
  if m.released then released
  return m

/-- Offset of the item with the given indices. -/
def viewOffset (m : MView) (is : Array Value) : M Nat := do
  let mut o := m.off
  for h : d in [0:is.size] do
    let some i ← index? is[d] | typeError "memoryview: invalid slice key"
    if tooWide i then indexError s!"cannot fit '{← typeName is[d]}' into an index-sized integer"
    let n := m.shape[d]!
    let k := if i < 0 then i + n else i
    if k < 0 || k ≥ n then indexError s!"index out of bounds on dimension {d + 1}"
    o ← m.step d o k
  return if m.subs.isEmpty then o.toNat else (o % (2 ^ 64 : Nat)).toNat

/-- The part of a view selected by a slice of its first dimension. -/
def viewSlice (m : MView) (x y z : Value) : M MView := do
  let (st, step, n) ← sliceSpan x y z m.shape[0]!
  return { m with off := m.off + st * m.strides[0]!, shape := m.shape.set! 0 n, strides := m.strides.set! 0 (m.strides[0]! * step) }

def multiKey (i : Value) (n : Nat) (wantSlice : Bool) : Bool :=
  match i with
  | .tuple t => t.size == n && t.all fun v => (v matches .slice ..) == wantSlice
  | _ => false

def viewGetitem (r : U) (i : Value) : M Value := do
  let m ← rdView r
  let nd := m.shape.size
  let item (o : Nat) : M Value := do
    let c := viewChar m.format
    if (nativeSize c).isNone then raise "NotImplementedError" s!"memoryview: unsupported format {m.format}"
    -- converting the index may have released the view
    discard <| rdView r
    let (b, o) ← m.store.part o m.item
    return (unpackItem c b o m.item).getD .none
  if nd == 0 then
    match i with
    | .tuple #[] => return ← item m.off.toNat
    | .ellipsis => return .mview r
    | _ => typeError "invalid indexing of 0-dim memory"
  match i with
  | .slice x y z =>
    if m.restricted then valueError "cannot create new view on restricted memoryview"
    -- of the first dimension
    viewNew (← viewSlice m x y z)
  | .tuple t =>
    if t.all fun v => !(v matches .slice ..) then
      for v in t do if !(← isIndex v) then typeError "memoryview: invalid slice key"
      if t.size < nd then raise "NotImplementedError" "sub-views are not implemented"
      if t.size > nd then typeError s!"cannot index {nd}-dimension view with {t.size}-element tuple"
      item (← viewOffset m t)
    else if t.all (· matches .slice ..) then raise "NotImplementedError" "multi-dimensional slicing is not implemented"
    else typeError "memoryview: invalid slice key"
  | _ =>
    if !(← isIndex i) then typeError "memoryview: invalid slice key"
    if nd > 1 then
      discard <| index? i
      raise "NotImplementedError" "multi-dimensional sub-views are not implemented"
    item (← viewOffset m #[i])

def viewSetitem (r : U) (i v : Value) : M Unit := do
  let m ← rdView r
  let nd := m.shape.size
  if (nativeSize (viewChar m.format)).isNone then raise "NotImplementedError" s!"memoryview: unsupported format {m.format}"
  if m.ro then typeError "cannot modify read-only memory"
  if m.store matches .const _ then typeError "cannot modify read-only memory"
  let put (o : Nat) : M Unit := do
    let b ← viewPack m.format v
    discard <| rdView r
    if let .mem r := m.store then return ← r.write o b
    let .cell c := m.store | return
    if (← (c.ref ByteArray).get).size < o + b.size then released
    (c.ref ByteArray).modify fun d => b.copySlice 0 d o b.size
  if nd == 0 then
    match i with
    | .tuple #[] | .ellipsis => return ← put m.off.toNat
    | _ => typeError "invalid indexing of 0-dim memory"
  match i with
  | .slice x y z =>
    if nd != 1 then raise "NotImplementedError" "memoryview slice assignments are currently restricted to ndim = 1"
    let d ← viewSlice m x y z
    let some s ← bufOf? v | typeError s!"a bytes-like object is required, not '{← typeName v}'"
    if viewChar s.format != viewChar d.format || s.shape != d.shape || (nativeSize (viewChar s.format)).isNone then
      valueError "memoryview assignment: lvalue and rvalue have different structures"
    discard <| rdView r
    d.setBytes (← s.bytes)
  | .tuple t =>
    if t.all fun v => !(v matches .slice ..) then
      if t.size < nd then raise "NotImplementedError" "sub-views are not implemented"
      if t.size > nd then typeError s!"cannot index {nd}-dimension view with {t.size}-element tuple"
      put (← viewOffset m t)
    else if t.all (· matches .slice ..) then raise "NotImplementedError" "memoryview slice assignments are currently restricted to ndim = 1"
    else typeError "memoryview: invalid slice key"
  | _ =>
    if !(← isIndex i) then typeError "memoryview: invalid slice key"
    if nd > 1 then raise "NotImplementedError" "sub-views are not implemented"
    put (← viewOffset m #[i])

def viewEq (a b : Value) : M (Option Bool) := do
  let get (v : Value) : M (Option MView) := do match v with
    | .mview r => return some (← (r.ref MView).get)
    | v => try bufOf? v catch _ => return none
  let some x ← get a | return none
  let some y ← get b | return none
  if x.released || y.released then return some ((← a.is b))
  some <$> same x y
where
 same (x y : MView) : M Bool := do
  if !alike x.shape y.shape then return false
  let (cx, cy) := (viewChar x.format, viewChar y.format)
  let intLike (c : Char) : Bool := (nativeSize c).isSome && !['e', 'f', 'd'].contains c
  if cx == cy && intLike cx then return (← x.bytes) == (← y.bytes)
  let (some u, some v) := (← itemsOf x, ← itemsOf y) | return false
  if u.size != v.size then return false
  for p in u, q in v do if !(← eqv' p q) then return false
  return true
 /-- The same dimensions, up to one that is 0. -/
 alike (a b : Array Nat) : Bool := a.size == b.size && Id.run do
  for p in a, q in b do
    if p != q then return false
    if p == 0 then return true
  return true
 /-- The items, by the module `struct` if the format is not one of `memoryview`; nothing if it does not know it either. -/
 itemsOf (m : MView) : M (Option (Array Value)) := do
  if (nativeSize (viewChar m.format)).isSome then return some (← viewItems m)
  let st ← importModule "struct"
  try
    let s ← call (← getattr st "Struct") #[mkText m.format]
    let .int n ← getattr s "size" | return none
    let b ← m.bytes
    if n == 0 || b.isEmpty then return some #[]
    if n != m.item then return none
    some <$> toArr (← callMeth s "iter_unpack" #[.bytes b])
  catch e => if ← isSubclassRaw (typeOf e) (← getattr st "error") then return none else throw e
 eqv' (p q : Value) : M Bool := do match p, q with
  | .float x, .float y => return x == y
  | .tuple a, .tuple b =>
    if a.size != b.size then return false
    for x in a, y in b do if !(← match x, y with | .float x, .float y => pure (x == y) | _, _ => eqv x y) then return false
    return true
  | _, _ => eqv p q

/-- Contiguous buffer of an object, or the usual error. -/
def needBuf (v : Value) (what : String := "a bytes-like object is required") : M MView := do
  match ← bufOf? v 0 with
  | some m => return m
  | none => typeError s!"{what}, not '{← typeName v}'"

/-- Contents of a bytes-like object, for `x`. The object is in use meanwhile, as between `PyObject_GetBuffer` and `PyBuffer_Release`: its size does
not change, whatever other threads or the code that `x` runs want to do. -/
def withBytes {α : Type} (v : Value) (x : ByteArray → M α) : M α := do
  if let .bytes b := v then return ← x b
  let m ← needBuf v
  let r ← x (← m.bytes)
  Gc.hold m
  return r

/-- Writable, contiguous buffer. -/
def needWritable (v : Value) (msg : String := "read-write bytes-like object expected") : M MView := do
  match ← bufOf? v with
  | some m => if m.ro || !m.cContig then typeError msg else return m
  | none => typeError msg

/-- Store bytes at the start of a buffer. -/
def MView.write (m : MView) (b : ByteArray) (at_ : Nat := 0) : BaseIO Unit := do
  if let .mem r := m.store then return ← r.write (m.off.toNat + at_) b
  let .cell r := m.store | return
  (r.ref ByteArray).modify fun d => b.copySlice 0 d (m.off.toNat + at_) b.size

def MView.shut (m : MView) : MView := { m with released := true, token := none, owner := .none, store := default }

/-- `__buffer__` and `__release_buffer__` (PEP 688) of a class whose buffer `give` returns. -/
def regBufferMethods (t : Value) (give : Value → M MView) (release : Bool) : BaseIO Unit := do
  regS t "__buffer__" "flags, /" fun v a => do
    let fl ← ssize a[0]!
    if fl > 0x7FFFFFFF || fl < -0x80000000 then raise "OverflowError" "buffer flags out of range"
    let m ← give v
    if fl.toNat &&& 1 != 0 && m.ro then raise "BufferError" (if v matches .mview _ then "memoryview: underlying buffer is not writable" else "Object is not writable.")
    viewNew m
  if release then regS t "__release_buffer__" "buffer, /" fun v a => do
    let .mview r := a[0]! | typeError "expected a memoryview object"
    let m ← (r.ref MView).get
    if m.released then valueError "memoryview's buffer has already been released"
    if !(← m.obj.is v) then valueError "memoryview's buffer is not this object"
    (r.ref MView).modify MView.shut
    return .none
/-- A class implemented in Lean that has a buffer. -/
def regBuffer (t : Value) (release : Bool) (give : Value → M MView) : BaseIO Unit := do
  bufHooks.modify (·.push (t, give))
  regBufferMethods t give release

def initMemview : BaseIO Unit := do
  viewGet.set viewGetitem
  viewSet.set viewSetitem
  viewEqHook.set viewEq
  viewKeyHook.set fun v fresh => do
    let .mview r := v | return 0
    match (← (r.ref MView).get).guard with
    | some g => g.key
    | none => let g ← fresh; (r.ref MView).modify ({ · with guard := some g }); g.key
  -- the last view of a buffer lent by a Python class is gone
  regEnd leaseT fun v => do
    let l ← payload Lease v
    let l ← l.get
    let some f ← special l.obj "__release_buffer__" | return .none
    match l.given with
    | some r => discard <| call f #[l.obj, .mview r]
    | none =>
      let r ← mkU { l.view with restricted := true, guard := none }
      discard <| call f #[l.obj, .mview r]
      (r.ref MView).modify MView.shut
    return .none
  if let .cls r := leaseT then modCls r ({ · with hasDel := true })
  let self (v : Value) : M MView := do match v.prim with | .mview r => rdView r | _ => typeError "expected a memoryview"
  let ref (v : Value) : M U := do match v.prim with | .mview r => return r | _ => typeError "expected a memoryview"
  let open_ (v : Value) : M MView := do
    let m ← self v
    if m.restricted then valueError "cannot create new view on restricted memoryview"
    return { m with guard := none }
  regStatic mviewT "__new__" fun a kw => do
    let b ← bindSig "memoryview" "memoryview" (parseSig "object") (a.extract 1 a.size) kw
    match ← bufOf? b[0]! with
    | some m => viewNew m
    | none => typeError s!"memoryview: a bytes-like object is required, not '{← typeName b[0]!}'"
  let fortran (m : MView) : M Value := do
    let m ← m.compact
    let t : MView := { m with shape := m.shape.reverse, strides := m.strides.reverse }
    return .bytes (← t.bytes)
  let ints (a : Array Nat) : Value := .tuple (a.map fun (n : Nat) => .int (n : Int))
  regS mviewT "__sizeof__" "" fun v _ => do
    let .mview r := v | return .int 0
    return .int (144 + 24 * (← (r.ref MView).get).shape.size : Nat)
  regS mviewT "tobytes" "order=" fun v a => do
    let m ← self v
    -- the place of each item is noted, but where they stand one after the other
    sizeOk (if m.subs.isEmpty && (m.cContig || m.shape.size == 1) then m.nbytes else m.nbytes + m.nbytes / max 1 m.item * 48)
    match a[0]! with
    | .unbound | .none | .str "C" => anew v (.bytes (← m.bytes))
    | .str "A" => if !m.cContig && m.fContig then fortran m else anew v (.bytes (← m.bytes))
    | .str "F" => fortran m
    | .str _ | .wide _ => valueError "order must be 'C', 'F' or 'A'"
    | o => typeError s!"tobytes() argument 'order' must be str or None, not {← typeName o}"
  regS mviewT "tolist" "" fun v _ => do viewList (← self v)
  regS mviewT "release" "" fun v _ => do
    let r ← ref v
    let n := (← (r.ref MView).get).exports
    if n > 0 then raise "BufferError" s!"memoryview has {n} exported buffer{if n == 1 then "" else "s"}"
    (r.ref MView).modify MView.shut
    return .none
  regS mviewT "toreadonly" "" fun v _ => do viewNew { ← open_ v with ro := true }
  regSClass mviewT "_from_flags" "object, flags" fun _ a => do
    let fl ← cInt a[1]!
    let some m ← bufOf? a[0]! fl.toNat | typeError s!"memoryview: a bytes-like object is required, not '{← typeName a[0]!}'"
    if fl.toNat &&& 1 != 0 && m.ro then raise "BufferError" (if a[0]! matches .mview _ then "memoryview: underlying buffer is not writable" else "Object is not writable.")
    viewNew m
  regS mviewT "__enter__" "" fun v _ => do discard <| self v; return v
  reg mviewT "__exit__" fun a _ => callMeth a[0]! "release" #[]
  regS mviewT "cast" "format, shape=" fun v a => do
    let m ← open_ v
    let f ← match a[0]!.prim with | .str f | .wide f => pure f | _ => typeError s!"cast() argument 'format' must be str, not {← typeName a[0]!}"
    if !m.cContig then typeError "memoryview: casts are restricted to C-contiguous views"
    let zero := m.shape.contains 0
    if zero && !(a[1]! matches .unbound | .none) || zero && m.shape.size != 1 then typeError "memoryview: cannot cast view with zeros in shape or strides"
    let dims ← match a[1]! with
      | .unbound | .none => pure none
      | s => match s.prim with
        | .list _ | .tuple _ =>
          let xs ← toArr s
          if xs.size > 64 then valueError "memoryview: number of dimensions must not exceed 64"
          if m.shape.size != 1 && xs.size != 1 then typeError "memoryview: cast must be 1D -> ND or ND -> 1D"
          some <$> xs.mapM fun x => do
            let .int n := x.prim | typeError "memoryview.cast(): elements of shape must be integers"
            if n > 0x7FFFFFFFFFFFFFFF || n < -0x8000000000000000 then raise "OverflowError" "Python int too large to convert to C ssize_t"
            if n ≤ 0 then valueError "memoryview.cast(): elements of shape must be integers > 0"
            return n.toNat
        | _ => typeError "shape must be a list or a tuple"
    let some (n, _) := (if f.length ≤ 2 then nativeSize (viewChar f) else none) | valueError "memoryview: destination format must be a native single character format prefixed with an optional '@'"
    let bytesLike (c : Char) := c == 'B' || c == 'b' || c == 'c'
    if !bytesLike (viewChar f) && !bytesLike (viewChar m.format) then typeError "memoryview: cannot cast between two non-byte formats"
    if m.nbytes % n != 0 then typeError "memoryview: length is not a multiple of itemsize"
    let shape := dims.getD #[m.nbytes / n]
    if shape.foldl (· * ·) n > 0x7FFFFFFFFFFFFFFF then valueError "memoryview.cast(): product(shape) > SSIZE_MAX"
    if shape.foldl (· * ·) n != m.nbytes then typeError "memoryview: product(shape) * itemsize != buffer size"
    viewNew { m with format := f, item := n, shape, strides := stridesOf shape n }
  let g (n : String) (f : MView → Value) : BaseIO Unit := regGet mviewT n fun v => return f (← self v)
  g "nbytes" fun m => .int m.nbytes
  g "itemsize" fun m => .int m.item
  g "format" fun m => mkText m.format
  g "ndim" fun m => .int m.shape.size
  g "shape" fun m => ints m.shape
  g "strides" fun m => .tuple (m.strides.map .int)
  g "suboffsets" fun m => .tuple (m.subs.map .int)
  g "readonly" fun m => .bool m.ro
  g "c_contiguous" fun m => .bool m.cContig
  g "f_contiguous" fun m => .bool m.fContig
  g "contiguous" fun m => .bool (m.cContig || m.fContig)
  g "obj" fun m => m.obj
  regS mviewT "__len__" "" fun v _ => do
    let m ← self v
    match m.shape[0]? with | some (n : Nat) => return .int (n : Int) | none => typeError "0-dim memory has no length"
  regS mviewT "__delitem__" "key, /" fun _ _ => typeError "cannot delete memory"
  -- PEP 688
  for t in [bytesT, bytearrayT, mviewT] do regBufferMethods t (fun v => do
      let some m ← bufOf? v.prim | typeError "a bytes-like object is required"
      return if v matches .mview _ || (← m.obj.is v) then m else { m with owner := v }) (!isCls t bytesT)

initialize initMemview

end LeanPython.VM
