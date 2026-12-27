/- `bytesobject.h`, `bytearrayobject.h`, `tupleobject.h`, `listobject.h`, `setobject.h`, `iterobject.h`.
Lists are changed in their block, as CPython does: what C wrote there is taken over at the next entry (`syncIn`). -/
import LeanPython.VM.Capi.Str
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 toI)

def hasFlag (o fl : USize) : BaseIO Bool := do if o == 0 then return false else return (← flagsOf (← tyOf o)) &&& fl != 0
def need (b : Bool) : M Unit := do if !b then badCall
/-- Forget the value read from a block that C is changing: it is read again at the next use. -/
def unread (p : USize) : BaseIO Unit := do
  if ← isGuest p then return  -- its fields are compared each time
  let w ← peek (wordAt p)
  if w == 0 then return
  let key ← peek (keyAt p)
  if key != 0 then if (← mirrorGet key) == p then discard <| table 0 2 key 0
  poke (keyAt p) 0
  poke (wordAt p) 0
  dropWord w

-- ============================================================
-- bytes
-- ============================================================

@[export PyBytes_FromStringAndSize] def bytesFromSize (s n : USize) : BaseIO USize := do
  if toI n < 0 then return ← leaf 0 do raise "SystemError" "Negative size passed to PyBytes_FromStringAndSize"
  if n == 0 then return ← toC (.bytes .empty)
  if n == 1 && s != 0 then return ← toC (.bytes (← getBytes s 1))
  let p ← freshBytes n
  if p == 0 then return 0
  if s != 0 then memcpy (p + Off.bytes.ob_sval) s n
  return p
@[export PyBytes_FromString] def bytesFromString (s : USize) : BaseIO USize := do bytesFromSize s (← strlen s)
@[export PyBytes_FromObject] def bytesFromObject (o : USize) : BaseIO USize := obj do
  if o == 0 then badCall
  let v ← fromC o
  if v matches .bytes _ then return v
  if v.prim matches .str _ | .wide _ then typeError s!"cannot convert '{← typeName v}' object to bytes"
  if let some b ← bytesOf? v then return ← anew v (.bytes b)
  if (← has v "__iter__") || (← has v "__getitem__") then call bytesT #[v] else typeError s!"cannot convert '{← typeName v}' object to bytes"
@[export PyBytes_Size] def bytesSizeC (o : USize) : BaseIO USize := do
  if ← hasFlag o fBytes then return ← peek (o + Off.var.ob_size)
  leaf (0 - 1) do typeError s!"expected bytes, {← nameOf o} found"
@[export PyBytes_AsString] def bytesAsString (o : USize) : BaseIO USize := do
  if ← hasFlag o fBytes then return o + Off.bytes.ob_sval
  leaf 0 do typeError s!"expected bytes, {← nameOf o} found"
@[export PyBytes_AsStringAndSize] def bytesAsBoth (o s n : USize) : BaseIO USize := leaf (0 - 1) do
  if s == 0 then badCall
  if !(← hasFlag o fBytes) then typeError s!"expected bytes, {← nameOf o} found"
  let size ← peek (o + Off.var.ob_size)
  poke s (o + Off.bytes.ob_sval)
  if n != 0 then poke n size
  else if (← strlen (o + Off.bytes.ob_sval)) != size then valueError "embedded null byte"
  return 0
@[export PyBytes_Repr] def bytesReprC (o : USize) (smart : UInt32) : BaseIO USize := obj do
  match (← fromC o).prim with
  | .bytes b =>
    let r ← reprV (.bytes b)
    if smart != 0 || !r.startsWith "b\"" then return mkText r
    -- always between single quotes
    return mkText ("b'" ++ ((r.drop 2).dropEnd 1).toString.replace "'" "\\'" ++ "'")
  | _ => badCall
def bytesAppend (at_ x : USize) : BaseIO Unit := do
  let l ← peek at_
  if l == 0 then return
  if x == 0 then
    poke at_ 0
    decRef l
    return
  let r ← obj do
    let (a, b) := (← fromC l, ← fromC x)
    let some p ← bytesPlain? a | typeError s!"can't concat {← nameOf x} to {← nameOf l}"
    let some q ← bytesPlain? b | typeError s!"can't concat {← nameOf x} to {← nameOf l}"
    return addBytes a b p q
  poke at_ r
  decRef l
@[export PyBytes_Concat] def bytesConcat (at_ x : USize) : BaseIO Unit := bytesAppend at_ x
@[export PyBytes_ConcatAndDel] def bytesConcatDel (at_ x : USize) : BaseIO Unit := do bytesAppend at_ x; decRef? x
@[export PyLean_PyBytes_Resize] def bytesResize (at_ n : USize) : BaseIO USize := leaf (0 - 1) do
  let o ← peek at_
  if !(← hasFlag o fBytes) || toI n < 0 then
    poke at_ 0
    decRef? o
    badCall
  let size ← peek (o + Off.var.ob_size)
  if size == n then return 0
  let p ← freshBytes n
  if p == 0 then
    poke at_ 0
    decRef o
    return 0 - 1
  memcpy (p + Off.bytes.ob_sval) (o + Off.bytes.ob_sval) (min n size)
  poke at_ p
  decRef o
  return 0
@[export PyLean_PyBytes_FormatEx] def bytesFormatEx (f n args : USize) (arr : UInt32) : BaseIO USize := obj do
  let r ← binop .mod (.bytes (← getBytes f n)) (← fromC args)
  if arr != 0 then call bytearrayT #[r] else return r
@[export PyLean_PyBytes_FromHex] def bytesFromHex (s : USize) (arr : UInt32) : BaseIO USize := obj do
  callMeth (if arr != 0 then bytearrayT else bytesT) "fromhex" #[← fromC s]
@[export PyLean_PyBytes_Join] def bytesJoin (sep x : USize) : BaseIO USize := obj do callMeth (← fromC sep) "join" #[← fromC x]
@[export PyBytes_DecodeEscape] def bytesDecodeEscape (s n errors _unicode _recode : USize) : BaseIO USize := obj do
  if n > 0x400000000000 then raise "OverflowError" "byte string is too large"
  let .tuple a ← codecCall "escape_decode" #[.bytes (← getBytes s n), mkText (← errorsOf errors)] | badCall
  return a[0]!
/-- `PyBytes_FromFormatV`: the conversions of `PyUnicode_FromFormat` that it knows, `%s` with raw bytes. -/
partial def bytesFormat (f : ByteArray) (va : USize) : M ByteArray := do
  let mut out := ByteArray.empty
  let mut i := 0
  let ch (i : Nat) : Char := Char.ofNat (f[i]?.getD 0).toNat
  while i < f.size do
    if ch i != '%' then
      out := out.push f[i]!
      i := i + 1
      continue
    let start := i
    i := i + 1
    while (ch i).isDigit do i := i + 1
    let mut prec : Option Nat := none
    if ch i == '.' then
      i := i + 1
      let mut p := 0
      while (ch i).isDigit do
        p := p * 10 + ((ch i).toNat - 48)
        i := i + 1
      prec := some p
    let long := ch i == 'l' || ch i == 'z'
    if long && (ch (i + 1) == 'd' || ch (i + 1) == 'u') then i := i + 1
    let num (n : Int) := (toString n).toUTF8
    match ch i with
    | 'c' =>
      let c ← vaInt va
      if c < 0 || c > 255 then overflow "PyBytes_FromFormatV(): %c format expects an integer in range [0; 255]"
      out := out.push c.toNat.toUInt8
    | 'd' | 'i' => out := out ++ num (← if long && ch i == 'd' then (return toI (← vaNext va)) else vaInt va)
    | 'u' =>
      let n ← vaNext va
      out := out ++ num (if long then n.toNat else n.toUInt32.toNat)
    | 'x' => out := out ++ (String.ofList (Nat.toDigits 16 (← vaNext va).toUInt32.toNat)).toUTF8
    | 'p' => out := out ++ ("0x" ++ String.ofList (Nat.toDigits 16 (← vaNext va).toNat)).toUTF8
    | 's' =>
      let p ← vaNext va
      let mut n : USize := 0
      while ← andAlso (n.toNat < prec.getD (1 <<< 62)) (return (← peek8 (p + n)) != 0) do n := n + 1
      out := out ++ (← getBytes p n)
    | '%' => out := out.push 37
    | _ => return out ++ f.extract start f.size
    i := i + 1
  return out
@[export PyBytes_FromFormatV] def bytesFormatV (f va : USize) : BaseIO USize := obj do
  withVa va fun va => return .bytes (← bytesFormat (← getBytes f (← strlen f)) va)

-- `_PyBytesWriter`: buffer, allocated, min_size, use_bytearray, overallocate, use_small_buffer, small_buffer[512].
-- Its bytes stand in a block of `bytes`, never in the small buffer, until they are given.
@[export PyLean_PyBytesWriter_Init] def bwInit (w : USize) : BaseIO Unit := do
  for i in [0:5] do poke (w + 8 * i.toUSize) 0
@[export PyLean_PyBytesWriter_Resize] def bwResize (w s n : USize) : BaseIO USize := do
  let old ← peek w
  let have_ ← peek (w + 8)
  let over := (← peek32 (w + 28)) != 0
  let n := if over then n + n / 4 else n
  let p ← freshBytes n
  if p == 0 then
    poke w 0
    decRef? old
    return 0
  let used := if old == 0 then 0 else s - (old + Off.bytes.ob_sval)
  if old != 0 then
    memcpy (p + Off.bytes.ob_sval) (old + Off.bytes.ob_sval) (min have_ n)
    decRef old
  poke w p
  poke (w + 8) n
  return p + Off.bytes.ob_sval + used
@[export PyLean_PyBytesWriter_Prepare] def bwPrepare (w s n : USize) : BaseIO USize := do
  if n == 0 then return s
  let least := (← peek (w + 16)) + n
  poke (w + 16) least
  if least > (← peek (w + 8)) then bwResize w s least else return s
@[export PyLean_PyBytesWriter_Alloc] def bwAlloc (w n : USize) : BaseIO USize := do
  let p ← bwResize w 0 (max n 512)
  poke (w + 16) n
  return p
@[export PyLean_PyBytesWriter_WriteBytes] def bwWrite (w s b n : USize) : BaseIO USize := do
  let s ← bwPrepare w s n
  memcpy s b n
  return s + n
@[export PyLean_PyBytesWriter_Dealloc] def bwDealloc (w : USize) : BaseIO Unit := do
  let p ← peek w
  poke w 0
  decRef? p
@[export PyLean_PyBytesWriter_Finish] def bwFinish (w s : USize) : BaseIO USize := do
  let p ← peek w
  let n := if p == 0 then 0 else s - (p + Off.bytes.ob_sval)
  let r ← if (← peek32 (w + 24)) != 0 then obj do call bytearrayT #[.bytes (← getBytes (p + Off.bytes.ob_sval) n)]
    else bytesFromSize (p + Off.bytes.ob_sval) n
  bwDealloc w
  return r

-- ============================================================
-- bytearray
-- ============================================================

def arrayOf (o : USize) : M U := do
  let .bytearray r := (← fromC o).prim | badCall
  return r
@[export PyByteArray_FromObject] def baFromObject (o : USize) : BaseIO USize := obj do call bytearrayT #[← fromC o]
@[export PyByteArray_FromStringAndSize] def baFromSize (s n : USize) : BaseIO USize := obj do
  if toI n < 0 then raise "SystemError" "Negative size passed to PyByteArray_FromStringAndSize"
  roomFor n
  call bytearrayT #[.bytes (← if s == 0 then Ffi.room n.toNat else getBytes s n)]
@[export PyByteArray_Concat] def baConcat (a b : USize) : BaseIO USize := obj do
  let x ← fromC a; let y ← fromC b
  match ← bytesPlain? x, ← bytesPlain? y with
  | some p, some q => call bytearrayT #[.bytes (p ++ q)]
  | _, _ => typeError s!"can't concat {← typeName x} to {← typeName y}"
@[export PyByteArray_Size] def baSize (o : USize) : BaseIO USize := api (0 - 1) do return (← ((← arrayOf o).ref ByteArray).get).usize
/-- The block says where the bytes are, since `syncOut` puts it there. -/
@[export PyByteArray_AsString] def baAsString (o : USize) : BaseIO USize := do
  if (← api 0 do discard <| arrayOf o; return 1) == 0 then return 0
  peek (o + Off.bytearray.ob_start)
@[export PyByteArray_Resize] def baResize (o n : USize) : BaseIO USize := int0 do
  let r ← arrayOf o
  if toI n < 0 then raise "SystemError" "Can only resize to positive sizes"
  if hugeSize n then outOfMemory
  let c := r.ref ByteArray
  if (← c.get).usize == n then return
  noExports r
  roomFor n
  c.modify fun b => if n < b.usize then b.extract 0 n.toNat else b ++ repByte (n.toNat - b.size) 0

-- ============================================================
-- tuple
-- ============================================================

@[export PyTuple_New] def tupleNew (n : USize) : BaseIO USize := do
  if toI n < 0 then return ← leaf 0 badCall
  if n == 0 then return ← toC (.tuple #[])
  if n > 0x80000000000 then return ← leaf 0 outOfMemory
  let p ← newBlockC (← tupleTy) (Off.tuple.ob_item + n * 8)
  if p == 0 then return 0
  poke (p + Off.var.ob_size) n
  return p
@[export PyTuple_Size] def tupleSizeC (o : USize) : BaseIO USize := do
  if ← hasFlag o fTuple then return ← peek (o + Off.var.ob_size)
  leaf (0 - 1) badCall
@[export PyTuple_GetItem] def tupleGet (o i : USize) : BaseIO USize := do
  if ← hasFlag o fTuple then if i < (← peek (o + Off.var.ob_size)) then return ← peek (o + Off.tuple.ob_item + i * 8)
  leaf 0 do
    need (← hasFlag o fTuple)
    indexError "tuple index out of range"
/-- Takes the reference `v`, even when it fails. -/
@[export PyTuple_SetItem] def tupleSet (o i v : USize) : BaseIO USize := do
  if (← hasFlag o fTuple) && (← peek o) == 1 then if i < (← peek (o + Off.var.ob_size)) then
    unread o
    let q := o + Off.tuple.ob_item + i * 8
    let old ← peek q
    poke q v
    decRef? old
    return 0
  decRef? v
  leaf (0 - 1) do
    need ((← hasFlag o fTuple) && (← peek o) == 1)
    indexError "tuple assignment index out of range"
@[export PyTuple_GetSlice] def tupleSlice (o i j : USize) : BaseIO USize := do
  if !(← hasFlag o fTuple) then return ← leaf 0 badCall
  let size ← peek (o + Off.var.ob_size)
  let i := if toI i < 0 then 0 else i
  let j := if toI j < 0 then 0 else min j size
  if i == 0 && j == size && (← tyOf o) == (← tupleTy) then  -- read anyway: an object
    incRef o
    return o
  let p ← tupleNew (if i < j then j - i else 0)
  if p == 0 then return 0
  if i < j then for k in [0:(j - i).toNat] do
    let x ← peek (o + Off.tuple.ob_item + (i + k.toUSize) * 8)
    if x != 0 then incRef x
    poke (p + Off.tuple.ob_item + k.toUSize * 8) x
  return p
@[export PyLean_PyTuple_Resize] def tupleResize (at_ n : USize) : BaseIO USize := do
  let o ← peek at_
  let ok ← if ← hasFlag o fTuple then pure ((← peek (o + Off.var.ob_size)) == 0 || (← peek o) == 1) else pure false
  if !ok || toI n < 0 then
    poke at_ 0
    decRef? o
    return ← leaf (0 - 1) badCall
  let size ← peek (o + Off.var.ob_size)
  if size == n then return 0
  let p ← tupleNew n
  if p == 0 then
    poke at_ 0
    decRef o
    return 0 - 1
  for k in [0:(min n size).toNat] do
    let x ← peek (o + Off.tuple.ob_item + k.toUSize * 8)
    if x != 0 then incRef x
    poke (p + Off.tuple.ob_item + k.toUSize * 8) x
  poke at_ p
  decRef o
  return 0
@[export PyLean_PyTuple_MaybeUntrack] def tupleUntrack (_ : USize) : BaseIO Unit := pure ()

-- ============================================================
-- list
-- ============================================================

@[export PyList_New] def listNew (n : USize) : BaseIO USize := do
  if toI n < 0 then return ← leaf 0 badCall
  if n > 0x80000000000 then return ← leaf 0 outOfMemory
  let its ← if n == 0 then pure 0 else callocC (n * 8)
  if n != 0 && its == 0 then return 0
  let p ← quickNew (← listTy) listSize
  poke (p + Off.var.ob_size) n
  poke (p + Off.list.ob_item) its
  poke (p + Off.list.allocated) n
  return p
/-- Room for one more item at least; the size is not changed. If there is none: no, with `MemoryError`. -/
def listRoom (o n : USize) : BaseIO Bool := do
  let cap ← peek (o + Off.list.allocated)
  if n ≤ cap then return true
  let cap := (n + (n >>> 3) + 6) &&& (0 - 4)
  let its ← callocC (cap * 8)
  if its == 0 then return false
  let old ← peek (o + Off.list.ob_item)
  if old != 0 then
    memcpy its old ((← peek (o + Off.var.ob_size)) * 8)
    cfree old
  poke (o + Off.list.ob_item) its
  poke (o + Off.list.allocated) cap
  return true
@[export PyList_Size] def listSizeC (o : USize) : BaseIO USize := do
  if ← hasFlag o fList then return ← peek (o + Off.var.ob_size)
  leaf (0 - 1) badCall
@[export PyList_GetItem] def listGet (o i : USize) : BaseIO USize := do
  if ← hasFlag o fList then if i < (← peek (o + Off.var.ob_size)) then return ← peek ((← peek (o + Off.list.ob_item)) + i * 8)
  leaf 0 do
    need (← hasFlag o fList)
    indexError "list index out of range"
/-- Takes the reference `v`, even when it fails. -/
@[export PyList_SetItem] def listSet (o i v : USize) : BaseIO USize := do
  if ← hasFlag o fList then if i < (← peek (o + Off.var.ob_size)) then
    let q := (← peek (o + Off.list.ob_item)) + i * 8
    let old ← peek q
    poke q v
    if old != 0 then
      let n ← nodeOf o
      if n != 0 then lookSoon.modify (·.push (← peek (n + 56)))
      decRef old
    return 0
  decRef? v
  leaf (0 - 1) do
    need (← hasFlag o fList)
    indexError "list assignment index out of range"
@[export PyList_Append] def listAppend (o v : USize) : BaseIO USize := do
  if !(← hasFlag o fList) || v == 0 then return ← leaf (0 - 1) badCall
  let n ← peek (o + Off.var.ob_size)
  if !(← listRoom o (n + 1)) then return 0 - 1
  incRef v
  poke ((← peek (o + Off.list.ob_item)) + n * 8) v
  poke (o + Off.var.ob_size) (n + 1)
  return 0
@[export PyLean_PyList_AppendTakeRefListResize] def listAppendTake (o v : USize) : BaseIO USize := do
  let r ← listAppend o v
  decRef v
  return r
@[export PyList_Insert] def listInsert (o i v : USize) : BaseIO USize := do
  if !(← hasFlag o fList) || v == 0 then return ← leaf (0 - 1) badCall
  let n ← peek (o + Off.var.ob_size)
  let i := if toI i < 0 then (if toI (i + n) < 0 then 0 else i + n) else min i n
  if !(← listRoom o (n + 1)) then return 0 - 1
  let its ← peek (o + Off.list.ob_item)
  for k in [0:(n - i).toNat] do poke (its + (n - k.toUSize) * 8) (← peek (its + (n - k.toUSize - 1) * 8))
  incRef v
  poke (its + i * 8) v
  poke (o + Off.var.ob_size) (n + 1)
  return 0
@[export PyList_GetSlice] def listSlice (o i j : USize) : BaseIO USize := do
  if !(← hasFlag o fList) then return ← leaf 0 badCall
  let size ← peek (o + Off.var.ob_size)
  let i := if toI i < 0 then 0 else i
  let j := if toI j < 0 then 0 else min j size
  let n := if i < j then j - i else 0
  let p ← listNew n
  if p == 0 then return 0
  let src ← peek (o + Off.list.ob_item)
  let dst ← peek (p + Off.list.ob_item)
  for k in [0:n.toNat] do
    let x ← peek (src + (i + k.toUSize) * 8)
    if x != 0 then incRef x
    poke (dst + k.toUSize * 8) x
  return p
@[export PyList_AsTuple] def listAsTuple (o : USize) : BaseIO USize := do
  if !(← hasFlag o fList) then return ← leaf 0 badCall
  let n ← peek (o + Off.var.ob_size)
  let p ← tupleNew n
  if p == 0 then return 0
  let src ← peek (o + Off.list.ob_item)
  for k in [0:n.toNat] do
    let x ← peek (src + k.toUSize * 8)
    if x != 0 then incRef x
    poke (p + Off.tuple.ob_item + k.toUSize * 8) x
  return p
@[export PyList_Reverse] def listReverse (o : USize) : BaseIO USize := do
  if !(← hasFlag o fList) then return ← leaf (0 - 1) badCall
  let n ← peek (o + Off.var.ob_size)
  let its ← peek (o + Off.list.ob_item)
  for k in [0:(n / 2).toNat] do
    let a := its + k.toUSize * 8
    let b := its + (n - 1 - k.toUSize) * 8
    let x ← peek a
    poke a (← peek b)
    poke b x
  return 0
/-- The list itself, whatever its class redefines. -/
def listIt (o : USize) : M Value := do
  let v := (← fromC o).prim
  if v matches .list _ then return v else badCall
@[export PyList_SetSlice] def listSetSlice (o i j v : USize) : BaseIO USize := do
 -- the end of a list that C fills may be cut before it has all its items
 if v == 0 && (← hasFlag o fList) then  -- read anyway: an object
  let n ← peek (o + Off.var.ob_size)
  let clip (k : USize) : USize := if toI k < 0 then 0 else min k n
  let i := clip i
  let j := max i (clip j)
  let its ← peek (o + Off.list.ob_item)
  let gone ← (Array.range (j - i).toNat).mapM fun k => peek (its + (i + k.toUSize) * 8)
  for k in [0:(n - j).toNat] do poke (its + (i + k.toUSize) * 8) (← peek (its + (j + k.toUSize) * 8))
  poke (o + Off.var.ob_size) (n - (j - i))
  if !gone.isEmpty then
    let node ← nodeOf o
    if node != 0 then lookSoon.modify (·.push (← peek (node + 56)))
  for x in gone do decRef? x
  return 0
 int0 do
  let l ← listIt o
  let i := if toI i < 0 then 0 else i
  let j := if toI j < 0 then 0 else j
  if v == 0 then delitem l (span i j) else setitem l (span i j) (← fromC v)
@[export PyList_Sort] def listSort (o : USize) : BaseIO USize := int0 do discard <| callMeth (← listIt o) "sort" #[]
@[export PyLean_PyList_Extend] def listExtend (o v : USize) : BaseIO USize := obj do callMeth (← listIt o) "extend" #[← fromC v]

-- ============================================================
-- set, frozenset
-- ============================================================

@[export PySet_New] def setNewC (o : USize) : BaseIO USize := obj do if o == 0 then call setT #[] else call setT #[← fromC o]
@[export PyFrozenSet_New] def frozenNew (o : USize) : BaseIO USize := obj do
  if o == 0 then return .fset (← mkU PSet.empty) else call fsetT #[← fromC o]
def setIn (o : USize) (frozen : Bool := true) : M U := do
  match (← fromC o).prim with
  | .set r => return r
  | .fset r => if frozen then return r else badCall
  | _ => badCall
@[export PySet_Size] def setSizeC (o : USize) : BaseIO USize := size0 do return ((← rdSet (← setIn o)).used : Nat)
/-- A frozenset can be filled as long as nobody else holds it. -/
@[export PySet_Add] def setAddC (o k : USize) : BaseIO USize := int0 do
  let r ← setIn o ((← peek o) == 1)
  let k ← fromC k
  let h ← hashV k
  setPut (r.ref PSet) h k
  poke (o + Off.set.used) (← rdSet r).used.toUSize
@[export PySet_Contains] def setHasC (o k : USize) : BaseIO USize := bool0 do
  let k ← fromC k
  return (← PSet.locateIn ((← setIn o).ref PSet) (← hashV k) k eqv).1
@[export PySet_Discard] def setDiscardC (o k : USize) : BaseIO USize := bool0 do
  let r ← setIn o false
  let k ← fromC k
  let (found, i) ← PSet.locateIn (r.ref PSet) (← hashV k) k eqv
  if found then (r.ref PSet).modify (·.eraseAt i)
  return found
def setSelf (o : USize) : M Value := return .set (← setIn o false)
@[export PySet_Pop] def setPopC (o : USize) : BaseIO USize := obj do callMeth (← setSelf o) "pop" #[]
@[export PySet_Clear] def setClearC (o : USize) : BaseIO USize := int0 do discard <| callMeth (← setSelf o) "clear" #[]
@[export PyLean_PySet_Update] def setUpdateC (o x : USize) : BaseIO USize := int0 do discard <| callMeth (← setSelf o) "update" #[← fromC x]
@[export PyLean_PySet_NextEntry] def setNext (o pos key hash : USize) : BaseIO USize := do
  match ← (setIn o).toBaseIO with
  | .error e => setErr e; return 0
  | .ok r =>
    let t := (← rdSet r).tab
    let mut i := (← peek pos).toNat
    while i < t.size do
      if let some e := t[i]? then if !(e.k matches .unbound | .dummy) then
        poke pos (i + 1).toUSize
        poke key (← lend o i.toUInt64 e.k)
        poke hash e.h.toUSize
        return 1
      i := i + 1
    poke pos i.toUSize
    return 0

-- ============================================================
-- Iterators
-- ============================================================

@[export PySeqIter_New] def seqIterNew (o : USize) : BaseIO USize := obj do
  let v ← fromC o
  needSeq v "is not a sequence"
  -- not by `__iter__`, which may be what calls this
  mkIter "iterator" (.getitem v 0)
@[export PyCallIter_New] def callIterNew (f sentinel : USize) : BaseIO USize := obj do bltn "iter" #[← fromC f, ← fromC sentinel]

-- Names that begin with an underscore
@[extern c inline "({ \n%:ifdef __APPLE__\nextern size_t lp_memmem(size_t, size_t, size_t, size_t);\n%:define LP_MEMMEM(a, b, c, d) ((void*)lp_memmem((size_t)(a), b, (size_t)(c), d))\n%:else\nextern void* memmem(const void*, size_t, const void*, size_t);\n%:define LP_MEMMEM memmem\n%:endif\n size_t r_ = (size_t)LP_MEMMEM((void*)#1, #2, (void*)#3, #4); r_ ? r_ - #1 : (size_t)-1; })"]
private opaque memmem (s n p k : USize) : BaseIO USize
@[export PyLean_PyBytes_Find] def bytesFind (s n p k offset : USize) : BaseIO USize := do
  let i ← memmem s n p k
  return if i == 0 - 1 then i else i + offset

underscored seqNames "_PyBytes_Find _PyBytes_Resize _PyBytes_FormatEx _PyBytes_FromHex _PyBytes_Join _PyBytesWriter_Init _PyBytesWriter_Resize _PyBytesWriter_Prepare _PyBytesWriter_Alloc _PyBytesWriter_WriteBytes _PyBytesWriter_Dealloc _PyBytesWriter_Finish _PyTuple_Resize _PyTuple_MaybeUntrack _PyList_AppendTakeRefListResize _PyList_Extend _PySet_Update _PySet_NextEntry"

end LeanPython.VM.Capi
