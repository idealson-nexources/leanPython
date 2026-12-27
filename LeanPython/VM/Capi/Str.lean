/- `unicodeobject.h`: texts made and read by C, their codecs, and the writer. -/
import LeanPython.VM.Capi.Num
import LeanPython.VM.Text
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 toI)

/-- Text of an object that must be one. -/
def textOnly (o : USize) (msg : String := "bad argument type for built-in operation") : M String := do
  if o == 0 then badCall
  match (← fromC o).prim with | .str s | .wide s => return s | _ => typeError msg
def isText (o : USize) : BaseIO Bool := return (← flagsOf (← tyOf o)) &&& fStr != 0
/-- Refuses what is not a text as `PyErr_BadArgument` does. -/
def textArg (o : USize) : M Unit := do
  if o == 0 then badCall
  if !(← isText o) then typeError "bad argument type for built-in operation"
def mustBeStr (o : USize) (what : String := "must be str, not ") : M String := do
  match (← fromC o).prim with | .str s | .wide s => return s | _ => typeError s!"{what}{← nameOf o}"
/-- Name of the error handler, `strict` by default. -/
def errorsOf (e : USize) : BaseIO String := if e == 0 then pure "strict" else cstr e
/-- An encoding where the characters of ASCII are their own bytes. -/
def likeAscii (enc : String) : Bool := enc == "utf-8" || enc == "utf8" || enc == "latin-1" || enc == "ascii"
def encodingOf (e : USize) : BaseIO String := if e == 0 then pure "utf-8" else cstr e

-- ============================================================
-- Blocks of characters
-- ============================================================

/-- Text of `n` characters that C will write: its value is read at its first use. -/
def freshStr (n : USize) (maxchar : UInt32) : BaseIO USize := leaf 0 do
  if n == 0 then return ← toC (.str "")
  if maxchar > 0x10FFFF then raise "SystemError" "invalid maximum character passed to PyUnicode_New"
  if toI n < 0 then raise "SystemError" "Negative size passed to PyUnicode_New"
  if hugeSize n then outOfMemory
  let ascii := maxchar < 128
  let kind : USize := if maxchar < 256 then 1 else if maxchar < 0x10000 then 2 else 4
  let p ← newBlockC (← strTy) (strBlockSize kind n.toNat ascii)
  if p == 0 then return 0
  poke (p + Off.ascii.length) n
  poke (p + Off.ascii.hash) (0 - 1)
  poke32 (p + Off.ascii.state) (strState kind ascii)
  return p
@[export PyUnicode_New] def unicodeNew (n : USize) (maxchar : UInt32) : BaseIO USize := freshStr n maxchar
@[inline] def rdCh (data kind i : USize) : BaseIO UInt32 :=
  if kind == 1 then return (← peek8 (data + i)).toUInt32 else if kind == 2 then return (← peek16 (data + 2 * i)).toUInt32 else peek32 (data + 4 * i)
@[inline] def wrCh (data kind i : USize) (c : UInt32) : BaseIO Unit :=
  if kind == 1 then poke8 (data + i) c.toUInt8 else if kind == 2 then poke16 (data + 2 * i) c.toUInt16 else poke32 (data + 4 * i) c
/-- Largest character that a kind of text can hold (`PyUnicode_MAX_CHAR_VALUE`). -/
def maxOf (o : USize) : BaseIO UInt32 := do
  let st ← peek32 (o + Off.ascii.state)
  if st &&& 0x40 != 0 then return 127
  return match (st >>> 2) &&& 7 with | 1 => 255 | 2 => 0xFFFF | _ => 0x10FFFF
@[export PyUnicode_GetLength] def unicodeLength (o : USize) : BaseIO USize := do
  if ← isText o then return ← peek (o + Off.ascii.length)
  leaf (0 - 1) do typeError "bad argument type for built-in operation"
@[export PyUnicode_ReadChar] def unicodeRead (o i : USize) : BaseIO UInt32 := do
  if ← isText o then
    let (d, k, n) ← strData o
    if i < n then return ← rdCh d k i
  discard <| leaf 0 do if ← isText o then indexError "string index out of range" else typeError "bad argument type for built-in operation"
  return 0xFFFFFFFF
/-- Writes are for texts that nobody has read yet. -/
def writable (o : USize) : M Unit := do
  if ← isGuest o then return
  if (← peek (wordAt o)) != 0 || (← peek o) != 1 then raise "SystemError" "Cannot modify a string currently used"
@[export PyUnicode_WriteChar] def unicodeWrite (o i : USize) (c : UInt32) : BaseIO USize := leaf (0 - 1) do
  if !(← isText o) then typeError "bad argument type for built-in operation"
  let (d, k, n) ← strData o
  if i ≥ n then indexError "string index out of range"
  writable o
  if c > (← maxOf o) then valueError "character out of range"
  wrCh d k i c
  return 0
def fillChars (o start n : USize) (c : UInt32) : BaseIO Unit := do
  let (d, k, _) ← strData o
  for i in [0:n.toNat] do wrCh d k (start + i.toUSize) c
@[export PyUnicode_Fill] def unicodeFill (o start n : USize) (c : UInt32) : BaseIO USize := leaf (0 - 1) do
  if !(← isText o) then badCall
  writable o
  if c > (← maxOf o) then valueError "fill character is bigger than the string maximum character"
  if toI start < 0 then indexError "string index out of range"
  let len ← peek (o + Off.ascii.length)
  let n := if toI n < 0 || start ≥ len then 0 else min n (len - start)
  fillChars o start n c
  return n
@[export PyLean_PyUnicode_FastFill] def fastFill (o start n : USize) (c : UInt32) : BaseIO Unit := fillChars o start n c
def copyChars (to at_ from_ i n : USize) : BaseIO Unit := do
  let (d, k, _) ← strData to
  let (d', k', _) ← strData from_
  if k == k' then memcpy (d + at_ * k) (d' + i * k) (n * k)
  else for j in [0:n.toNat] do wrCh d k (at_ + j.toUSize) (← rdCh d' k' (i + j.toUSize))
def widest (o i j : USize) : BaseIO UInt32 := do
  let (d, k, _) ← strData o
  let mut m : UInt32 := 0
  for t in [i.toNat:j.toNat] do m := max m (← rdCh d k t.toUSize)
  return m
@[export PyLean_PyUnicode_FastCopyCharacters] def fastCopy (to at_ from_ i n : USize) : BaseIO Unit := copyChars to at_ from_ i n
def kindName (o : USize) : BaseIO String := do
  return match ← maxOf o with | 127 => "ascii" | 255 => "latin1" | 0xFFFF => "UCS2" | _ => "UCS4"
@[export PyUnicode_CopyCharacters] def unicodeCopy (to at_ from_ i n : USize) : BaseIO USize := leaf (0 - 1) do
  if !((← isText to) && (← isText from_)) then badCall  -- read anyway: objects
  let lt ← peek (to + Off.ascii.length); let lf ← peek (from_ + Off.ascii.length)
  if i > lf || at_ > lt then indexError "string index out of range"
  if toI n < 0 then raise "SystemError" "how_many cannot be negative"
  let n := min n (lf - i)
  if at_ + n > lt then raise "SystemError" s!"Cannot write {n} characters at {at_} in a string of {lt} characters"
  if n == 0 then return 0
  writable to
  if (← widest from_ i (i + n)) > (← maxOf to) then
    raise "SystemError" s!"Cannot copy {← kindName from_} characters into a string of {← kindName to} characters"
  copyChars to at_ from_ i n
  return n
@[export PyLean_PyUnicode_FindMaxChar] def findMax (o i j : USize) : BaseIO UInt32 := do
  if i == j then return 127
  let m ← widest o i j
  return if m < 128 then 127 else if m < 256 then 255 else if m < 0x10000 then 0xFFFF else 0x10FFFF
@[export PyLean_PyUnicode_Copy] def unicodeCopy1 (o : USize) : BaseIO USize := do
  let (_, _, n) ← strData o
  let p ← freshStr n (← maxOf o)
  if p != 0 && n != 0 then copyChars p 0 o 0 n
  return p
/-- New text of `n` characters with the beginning of an old one. -/
@[export PyUnicode_Resize] def unicodeResize (at_ n : USize) : BaseIO USize := leaf (0 - 1) do
  if at_ == 0 then badCall
  let o ← peek at_
  if ← pure (o == 0 || toI n < 0) <||> (! ·) <$> isText o then badCall
  let len ← peek (o + Off.ascii.length)
  if n == len then return 0
  let p ← freshStr n (← maxOf o)
  if p == 0 then return 0 - 1
  if n != 0 then copyChars p 0 o 0 (min n len)
  poke at_ p
  decRef o
  return 0
@[export PyUnicode_AsUCS4] def asUcs4 (o buf size : USize) (nul : UInt32) : BaseIO USize := leaf 0 do
  if !(← isText o) || buf == 0 || toI size < 0 then badCall
  let (d, k, n) ← strData o
  if size < n + (if nul != 0 then 1 else 0) then raise "SystemError" "string is longer than the buffer"
  for i in [0:n.toNat] do poke32 (buf + 4 * i.toUSize) (← rdCh d k i.toUSize)
  if nul != 0 then poke32 (buf + 4 * n) 0
  return buf
@[export PyUnicode_AsUCS4Copy] def asUcs4Copy (o : USize) : BaseIO USize := do
  let n ← unicodeLength o
  if toI n < 0 then return 0
  let p ← callocC (4 * (n + 1))
  if p == 0 then return 0
  asUcs4 o p (n + 1) 1
/-- Text of `n` units at an address; `kind` bytes each. -/
def fromUnits (p n kind : USize) : BaseIO String := do
  let mut s := ""
  for i in [0:n.toNat] do s := pushN s (← rdCh p kind i.toUSize).toNat
  return s
@[export PyUnicode_FromKindAndData] def fromKind (kind : UInt32) (p n : USize) : BaseIO USize := obj do
  if toI n < 0 then valueError "size must be positive"
  if !(kind == 1 || kind == 2 || kind == 4) then raise "SystemError" "invalid kind"
  return mkText (← fromUnits p n kind.toUSize)
@[export PyUnicode_FromWideChar] def fromWide (p n : USize) : BaseIO USize := obj do
  if p == 0 && n != 0 || toI n < -1 then badCall
  if toI n ≥ 0 && hugeSize n then outOfMemory
  let mut k := n
  if toI n < 0 then
    k := 0
    while (← peek32 (p + 4 * k)) != 0 do k := k + 1
  for i in [0:k.toNat] do
    let c ← peek32 (p + 4 * i.toUSize)
    if c > 0x10FFFF then valueError s!"character U+{hexPad c.toNat 1} is not in range [U+0000; U+10ffff]"
  return mkText (← fromUnits p k 4)
@[export PyUnicode_AsWideChar] def asWide (o buf size : USize) : BaseIO USize := leaf (0 - 1) do
  textArg o
  let (d, k, n) ← strData o
  if buf == 0 then return n + 1
  let m := if size > n then n + 1 else size
  for i in [0:m.toNat] do poke32 (buf + 4 * i.toUSize) (← if i.toUSize < n then rdCh d k i.toUSize else pure 0)
  return if size > n then n else size
/-- Memory given to the caller, who frees it with `PyMem_Free`. -/
@[export PyUnicode_AsWideCharString] def asWideString (o size : USize) : BaseIO USize := leaf 0 do
  textArg o
  let (d, k, n) ← strData o
  if size == 0 then
    for i in [0:n.toNat] do if (← rdCh d k i.toUSize) == 0 then valueError "embedded null character"
  let p ← callocC (4 * (n + 1))
  if p == 0 then return 0
  for i in [0:n.toNat] do poke32 (p + 4 * i.toUSize) (← rdCh d k i.toUSize)
  if size != 0 then poke size n
  return p

-- ============================================================
-- UTF-8 and the other codecs
-- ============================================================

def decodeC (p n : USize) (enc : String) (errors : USize) : BaseIO USize := do
  -- the long way asks first whether there is room for a big one
  if p != 0 && toI n > 0 && n ≤ 0x1000000 && likeAscii enc then
    let r ← asciiBlock p n
    if r != 0 then return r
  obj do
    if toI n > 0 then roomFor n
    return mkText (← decodeB (← getBytes p n) enc (← errorsOf errors))
@[export PyUnicode_FromStringAndSize] def fromStringSize (p n : USize) : BaseIO USize := do
  if p != 0 && toI n > 0 && !hugeSize n then
    let r ← asciiBlock p n
    if r != 0 then return r
  obj do
    if toI n < 0 then raise "SystemError" "Negative size passed to PyUnicode_FromStringAndSize"
    if p == 0 then
      if n == 0 then return .str ""
      raise "SystemError" "NULL string with positive size with NULL passed to PyUnicode_FromStringAndSize"
    if hugeSize n then outOfMemory
    utf8At p (toI n)
@[export PyUnicode_FromString] def fromStringC (p : USize) : BaseIO USize := do fromStringSize p (← strlen p)
@[export PyLean_PyUnicode_FromASCII] def fromAscii (p n : USize) : BaseIO USize := obj do utf8At p (toI n)
def intern (s : String) : BaseIO USize := do
  if let some p := (← interned.get)[s]? then
    incRef p
    return p
  let p ← toC (mkText s)
  incRef p
  let st ← peek32 (p + Off.ascii.state)
  poke32 (p + Off.ascii.state) ((st &&& 0xFFFFFFFC) ||| 1)
  -- Cython reads it there
  if let .ok h ← (hashV (mkText s)).toBaseIO then poke (p + Off.ascii.hash) h.toUSize
  interned.modify (·.insert s p)
  return p
@[export PyUnicode_InternFromString] def internFrom (p : USize) : BaseIO USize := leaf 0 do
  let some s := (← utf8At p).text? | return 0
  intern s
@[export PyUnicode_InternInPlace] def internInPlace (at_ : USize) : BaseIO Unit := do
  let o ← peek at_
  if o == 0 then return
  if (← tyOf o) != (← strTy) then return
  match ← (textOnly o).toBaseIO with
  | .ok s =>
    let p ← intern s
    poke at_ p
    decRef o
  | .error _ => return
@[export PyLean_PyUnicode_FromId] def fromId (id : USize) : BaseIO USize := do
  let p ← internFrom (← peek id)
  -- it lives as long as the program
  if p != 0 then poke p immortal
  return p
@[export PyUnicode_AsUTF8AndSize] def asUtf8Size (o size : USize) : BaseIO USize := leaf 0 do
  let (p, n) ← asUtf8 o
  if size != 0 then poke size n
  return p
@[export PyUnicode_AsUTF8] def asUtf8C (o : USize) : BaseIO USize := asUtf8Size o 0
initialize utf8Name : USize ← cdup "utf-8"
@[export PyUnicode_GetDefaultEncoding] def defaultEncoding : BaseIO USize := return utf8Name

def encodeC (o : USize) (enc : String) (errors : USize) : BaseIO USize := do
  if likeAscii enc then
    let r ← asciiBytes o
    if r != noWay then return r
  obj do return .bytes (← encodeS (← textOnly o) enc (← errorsOf errors))
@[export PyUnicode_AsEncodedString] def asEncoded (o enc errors : USize) : BaseIO USize := do
  if !(← isText o) then return ← leaf 0 do typeError "bad argument type for built-in operation"
  encodeC o (← encodingOf enc) errors
@[export PyUnicode_AsUTF8String] def asUtf8String (o : USize) : BaseIO USize := encodeC o "utf-8" 0
@[export PyLean_PyUnicode_AsUTF8String] def asUtf8StringE (o e : USize) : BaseIO USize := encodeC o "utf-8" e
@[export PyUnicode_AsLatin1String] def asLatin1String (o : USize) : BaseIO USize := encodeC o "latin-1" 0
@[export PyLean_PyUnicode_AsLatin1String] def asLatin1StringE (o e : USize) : BaseIO USize := encodeC o "latin-1" e
@[export PyUnicode_AsASCIIString] def asAsciiString (o : USize) : BaseIO USize := encodeC o "ascii" 0
@[export PyLean_PyUnicode_AsASCIIString] def asAsciiStringE (o e : USize) : BaseIO USize := encodeC o "ascii" e
@[export PyUnicode_AsUTF16String] def asUtf16String (o : USize) : BaseIO USize := encodeC o "utf-16" 0
@[export PyUnicode_AsUTF32String] def asUtf32String (o : USize) : BaseIO USize := encodeC o "utf-32" 0
@[export PyUnicode_AsUnicodeEscapeString] def asEscape (o : USize) : BaseIO USize := encodeC o "unicode-escape" 0
@[export PyUnicode_AsRawUnicodeEscapeString] def asRawEscape (o : USize) : BaseIO USize := encodeC o "raw-unicode-escape" 0
def ordered (n : String) (order : UInt32) : String := if order == 0 then n else if order.toInt32 < 0 then n ++ "-le" else n ++ "-be"
@[export PyLean_PyUnicode_EncodeUTF16] def encUtf16C (o e : USize) (order : UInt32) : BaseIO USize := encodeC o (ordered "utf-16" order) e
@[export PyLean_PyUnicode_EncodeUTF32] def encUtf32C (o e : USize) (order : UInt32) : BaseIO USize := encodeC o (ordered "utf-32" order) e
@[export PyLean_PyUnicode_EncodeUTF7] def encUtf7C (o : USize) (_b64 _ws : UInt32) (e : USize) : BaseIO USize := encodeC o "utf-7" e
@[export PyUnicode_Decode] def unicodeDecode (p n enc errors : USize) : BaseIO USize := do decodeC p n (← encodingOf enc) errors
@[export PyUnicode_DecodeUTF8] def decUtf8C (p n e : USize) : BaseIO USize := decodeC p n "utf-8" e
@[export PyUnicode_DecodeLatin1] def decLatin1C (p n e : USize) : BaseIO USize := decodeC p n "latin-1" e
@[export PyUnicode_DecodeASCII] def decAsciiC (p n e : USize) : BaseIO USize := decodeC p n "ascii" e
@[export PyUnicode_DecodeUTF7] def decUtf7C (p n e : USize) : BaseIO USize := decodeC p n "utf-7" e
@[export PyUnicode_DecodeUnicodeEscape] def decEscapeC (p n e : USize) : BaseIO USize := decodeC p n "unicode-escape" e
@[export PyUnicode_DecodeRawUnicodeEscape] def decRawEscapeC (p n e : USize) : BaseIO USize := decodeC p n "raw-unicode-escape" e
/-- A decoder of `_codecs` that tells how many bytes it used. -/
def statefulC (dec : String) (p n e used : USize) : BaseIO USize := obj do
  let r ← callMeth (← importModule "_codecs") (.of dec) #[.bytes (← getBytes p n), mkText (← errorsOf e), .bool (used == 0)]
  let .tuple #[s, .int k] := r | raise "SystemError" "bad result of a decoder"
  if used != 0 then poke used (Ffi.usz k)
  return s
@[export PyUnicode_DecodeUTF8Stateful] def decUtf8S (p n e used : USize) : BaseIO USize := statefulC "utf_8_decode" p n e used
@[export PyUnicode_DecodeUTF7Stateful] def decUtf7S (p n e used : USize) : BaseIO USize := statefulC "utf_7_decode" p n e used
def orderArg (order : USize) : BaseIO (Array Value) := do
  if order == 0 then return #[.int 0]
  return #[.int (← peek32 order).toInt32.toInt]
def wideC (dec : String) (p n e order used : USize) : BaseIO USize := do
  -- errors, byte order, final
  let o ← orderArg order
  obj do
    let r ← callMeth (← importModule "_codecs") (.of dec) (#[.bytes (← getBytes p n), mkText (← errorsOf e)] ++ o ++ #[.bool (used == 0)])
    let .tuple #[s, .int k, .int b] := r | raise "SystemError" "bad result of a decoder"
    if used != 0 then poke used (Ffi.usz k)
    if order != 0 then poke32 order (Ffi.usz b).toUInt32
    return s
@[export PyUnicode_DecodeUTF16Stateful] def decUtf16S (p n e order used : USize) : BaseIO USize := wideC "utf_16_ex_decode" p n e order used
@[export PyUnicode_DecodeUTF32Stateful] def decUtf32S (p n e order used : USize) : BaseIO USize := wideC "utf_32_ex_decode" p n e order used
@[export PyUnicode_DecodeUTF16] def decUtf16C (p n e order : USize) : BaseIO USize := wideC "utf_16_ex_decode" p n e order 0
@[export PyUnicode_DecodeUTF32] def decUtf32C (p n e order : USize) : BaseIO USize := wideC "utf_32_ex_decode" p n e order 0
def codecCall (f : String) (a : Array Value) : M Value := do callMeth (← importModule "_codecs") (.of f) a
def codecMap (p : USize) : M Value := if p == 0 then pure .none else fromC p
@[export PyUnicode_DecodeCharmap] def decCharmap (p n map e : USize) : BaseIO USize := obj do
  let .tuple a ← codecCall "charmap_decode" #[.bytes (← getBytes p n), mkText (← errorsOf e), ← codecMap map] | badCall
  return a[0]!
def encCharmap (o map e : USize) : BaseIO USize := obj do
  let .tuple a ← codecCall "charmap_encode" #[mkText (← textOnly o), mkText (← errorsOf e), ← codecMap map] | badCall
  return a[0]!
@[export PyLean_PyUnicode_EncodeCharmap] def encCharmapE (o map e : USize) : BaseIO USize := encCharmap o map e
@[export PyUnicode_AsCharmapString] def asCharmap (o map : USize) : BaseIO USize := if o == 0 || map == 0 then leaf 0 (typeError "bad argument type for built-in operation") else encCharmap o map 0
@[export PyUnicode_BuildEncodingMap] def buildMap (o : USize) : BaseIO USize := obj do codecCall "charmap_build" #[← fromC o]
/-- The older functions, which give any object that a codec makes, or refuse what is not a text. -/
def anyCodec (f name advice : String) (o enc e : USize) (text : Bool := false) : BaseIO USize := obj do
  if ← pure (o == 0) <||> (! ·) <$> isText o then typeError "bad argument type for built-in operation"
  issue "DeprecationWarning" s!"{name}() is deprecated; use {advice}"
  let n ← encodingOf enc
  let r ← codecCall f #[mkText (← textOnly o), mkText n, mkText (← errorsOf e)]
  if text && !(r.prim matches .str _ | .wide _) then
    -- for a decoder, CPython names the type of its argument
    let got ← if f == "decode" then pure "str" else typeName r
    typeError s!"'{cut n 400}' {f}r returned '{cut got 400}' instead of 'str'; use codecs.{f}() to {f} to arbitrary types"
  return r
@[export PyUnicode_AsDecodedObject] def asDecodedObject (o enc e : USize) : BaseIO USize :=
  anyCodec "decode" "PyUnicode_AsDecodedObject" "PyCodec_Decode() to decode from str" o enc e
@[export PyUnicode_AsDecodedUnicode] def asDecodedUnicode (o enc e : USize) : BaseIO USize :=
  anyCodec "decode" "PyUnicode_AsDecodedUnicode" "PyCodec_Decode() to decode from str to str" o enc e true
@[export PyUnicode_AsEncodedObject] def asEncodedObject (o enc e : USize) : BaseIO USize :=
  anyCodec "encode" "PyUnicode_AsEncodedObject" "PyUnicode_AsEncodedString() to encode from str to bytes or PyCodec_Encode() for generic encoding" o enc e
@[export PyUnicode_AsEncodedUnicode] def asEncodedUnicode (o enc e : USize) : BaseIO USize :=
  anyCodec "encode" "PyUnicode_AsEncodedUnicode" "PyCodec_Encode() to encode from str to str" o enc e true
@[export PyUnicode_FromEncodedObject] def fromEncoded (o enc e : USize) : BaseIO USize := obj do
  if o == 0 then badCall
  let v ← fromC o
  if v.prim matches .str _ | .wide _ then typeError "decoding str is not supported"
  let (enc, e) := (← encodingOf enc, ← errorsOf e)
  let some m ← bufPlain? v | typeError s!"decoding to str: need a bytes-like object, {← typeName v} found"
  -- in use while an error handler runs
  let s ← decodeB (← m.bytes) enc e
  Gc.hold m
  return mkText s
@[export PyUnicode_FromObject] def fromObject (o : USize) : BaseIO USize := obj do
  match ← fromC o with
  | .str s | .wide s => return mkText s
  | v => match v.prim with
  -- a new text for an instance of a subclass
  | .str s | .wide s => return mkText (← newText s)
  | _ => typeError s!"Can't convert '{← nameOf o}' object to str implicitly"

/-- Names of files: UTF-8, other bytes as surrogates. -/
@[export PyUnicode_DecodeFSDefaultAndSize] def decFsSize (p n : USize) : BaseIO USize := obj do return mkText (Ffi.fsDecode (← getBytes p n))
@[export PyUnicode_DecodeFSDefault] def decFs (p : USize) : BaseIO USize := obj do return mkText (← cstr p)
@[export PyUnicode_EncodeFSDefault] def encFs (o : USize) : BaseIO USize := obj do return .bytes (← encodeS (← textOnly o) "utf-8" "surrogateescape")
@[export PyUnicode_DecodeLocaleAndSize] def decLocaleSize (p n e : USize) : BaseIO USize := decodeC p n "utf-8" e
@[export PyUnicode_DecodeLocale] def decLocale (p e : USize) : BaseIO USize := do decodeC p (← strlen p) "utf-8" e
@[export PyUnicode_EncodeLocale] def encLocale (o e : USize) : BaseIO USize := encodeC o "utf-8" e
def fspath (o : USize) : M Value := do callMeth (← importModule "os") "fspath" #[← fromC o]
/-- Converters of `PyArg_Parse` that own the object they made: called again with NULL to release it. -/
def fsConverter (o at_ : USize) (decode : Bool) : BaseIO USize := do
  if o == 0 then
    let old ← peek at_
    poke at_ 0
    decRef? old
    return 1
  api 0 do
    let v ← fspath o
    let r ← match v.prim with
      | .bytes b => pure (if decode then mkText (Ffi.fsDecode b) else v)
      | .str s | .wide s => if decode then pure v else pure (Value.bytes (← encodeS s "utf-8" "surrogateescape"))
      | _ => typeError s!"path should be string, bytes, or os.PathLike, not {← typeName v}"
    let zero := match r.prim with | .bytes b => b.data.contains 0 | .str s | .wide s => s.contains '\x00' | _ => false
    if zero then valueError (if decode then "embedded null character" else "embedded null byte")
    poke at_ (← toC r)
    return 0x20000
@[export PyUnicode_FSConverter] def fsConverterC (o at_ : USize) : BaseIO USize := fsConverter o at_ false
@[export PyUnicode_FSDecoder] def fsDecoderC (o at_ : USize) : BaseIO USize := fsConverter o at_ true
def wideConverter (o at_ : USize) (none? : Bool) : BaseIO USize := do
  if o == 0 then
    cfree (← peek at_)
    poke at_ 0
    return 1
  if none? && o == noneC then
    poke at_ 0
    return 1
  let ok ← leaf 0 do
    if !(← isText o) then typeError s!"argument must be str{if none? then " or None" else ""}, not {← nameOf o}"
    return 1
  if ok == 0 then return 0
  let p ← asWideString o 0
  poke at_ p
  return if p == 0 then 0 else 0x20000
@[export PyLean_PyUnicode_WideCharString_Converter] def wideConv (o at_ : USize) : BaseIO USize := wideConverter o at_ false
@[export PyLean_PyUnicode_WideCharString_Opt_Converter] def wideConvOpt (o at_ : USize) : BaseIO USize := wideConverter o at_ true

-- ============================================================
-- Operations: the methods of `str`
-- ============================================================

@[export PyUnicode_FromOrdinal] def fromOrdinal (n : UInt32) : BaseIO USize := obj do
  if n > 0x10FFFF then valueError "chr() arg not in range(0x110000)"
  return mkText (strN n.toNat)
@[export PyUnicode_Concat] def unicodeConcat (a b : USize) : BaseIO USize := obj do
  let s ← mustBeStr a "must be str, not "
  let some t := ((← fromC b).prim).text? | typeError s!"can only concatenate str (not \"{← nameOf b}\") to str"
  return mkText (s ++ t)
def appendC (at_ right : USize) : BaseIO Unit := do
  let l ← peek at_
  if l == 0 then return
  if right == 0 then
    poke at_ 0
    decRef l
    return
  poke at_ (← obj do
    match (← fromC l).prim.text?, (← fromC right).prim.text? with
    | some s, some t => return mkText (s ++ t)
    | _, _ => badCall)
  decRef l
@[export PyUnicode_Append] def unicodeAppend (at_ right : USize) : BaseIO Unit := appendC at_ right
@[export PyUnicode_AppendAndDel] def unicodeAppendDel (at_ right : USize) : BaseIO Unit := do appendC at_ right; decRef? right
@[export PyUnicode_Substring] def unicodeSubstring (o i j : USize) : BaseIO USize := obj do
  let s ← textOnly o
  if toI i < 0 || toI j < 0 then indexError "string index out of range"
  return mkText (← subStr s i.toNat (max i.toNat (min j.toNat (lenP s))))
def meth (o : USize) (n : Nm) (a : Array Value) : BaseIO USize := obj do callMeth (mkText (← mustBeStr o)) n a
def sepOf (o : USize) : M Value := do if o == 0 then return .none else return mkText (← mustBeStr o)
@[export PyUnicode_Join] def unicodeJoin (sep seq : USize) : BaseIO USize := obj do
  callMeth (mkText (← if sep == 0 then pure " " else mustBeStr sep "separator: expected str instance, ")) "join" #[← fromC seq]
@[export PyLean_PyUnicode_JoinArray] def unicodeJoinArray (sep items n : USize) : BaseIO USize := obj do
  callMeth (mkText (← if sep == 0 then pure " " else mustBeStr sep "separator: expected str instance, ")) "join" #[.tuple (← argsAt items n)]
@[export PyUnicode_Split] def unicodeSplit (o sep n : USize) : BaseIO USize := obj do callMeth (mkText (← mustBeStr o)) "split" #[← sepOf sep, sz n]
@[export PyUnicode_RSplit] def unicodeRSplit (o sep n : USize) : BaseIO USize := obj do callMeth (mkText (← mustBeStr o)) "rsplit" #[← sepOf sep, sz n]
@[export PyUnicode_Splitlines] def unicodeSplitlines (o : USize) (keep : UInt32) : BaseIO USize := meth o "splitlines" #[.bool (keep != 0)]
@[export PyUnicode_Partition] def unicodePartition (o sep : USize) : BaseIO USize := obj do callMeth (mkText (← mustBeStr o)) "partition" #[← fromC sep]
@[export PyUnicode_RPartition] def unicodeRPartition (o sep : USize) : BaseIO USize := obj do callMeth (mkText (← mustBeStr o)) "rpartition" #[← fromC sep]
@[export PyUnicode_Replace] def unicodeReplace (o a b n : USize) : BaseIO USize := obj do
  callMeth (mkText (← mustBeStr o)) "replace" #[mkText (← mustBeStr a), mkText (← mustBeStr b), sz n]
@[export PyUnicode_Translate] def unicodeTranslate (o map e : USize) : BaseIO USize := obj do
  let s ← mustBeStr o
  if map == 0 then typeError "bad argument type for built-in operation"
  let map ← fromC map
  let e ← errorsOf e
  if e == "ignore" then return ← callMeth (mkText s) "translate" #[map]
  -- a character without a meaning is one that the map sends to None
  let cs := points s
  let gone (c : Nat) : M Bool := do
    try return (← getitem map (.int c)) matches .none
    catch x => if ← isExc x "LookupError" then return false else throw x
  let st ← mkCell ({} : ErrState)
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    if ← gone cs[i]! then
      let mut j := i + 1
      while (← if h : j < cs.size then gone cs[j] else pure false) do j := j + 1
      let (rep, p, _) ← handleErr st e .trans "" cs (mkText s) .empty i j "character maps to <undefined>"
      if let some t := rep.text? then out := out ++ t
      i := p
    else
      let some t := (← callMeth (mkText (strN cs[i]!)) "translate" #[map]).text? | badCall
      out := out ++ t
      i := i + 1
  return mkText out
@[export PyUnicode_Format] def unicodeFormat (o args : USize) : BaseIO USize := obj do binop .mod (mkText (← mustBeStr o)) (← fromC args)
@[export PyUnicode_Contains] def unicodeContains (o x : USize) : BaseIO USize := bool0 do
  let some p := ((← fromC x).prim).text? | typeError s!"'in <string>' requires string as left operand, not {← nameOf x}"
  contains (mkText (← mustBeStr o)) (mkText p)
def intIn (v : Value) : M Int := match v with | .int n => pure n | _ => badCall
@[export PyUnicode_Count] def unicodeCount (o x i j : USize) : BaseIO USize := size0 do intIn (← callMeth (mkText (← mustBeStr o)) "count" #[mkText (← mustBeStr x), sz i, sz j])
@[export PyUnicode_Find] def unicodeFind (o x i j : USize) (dir : UInt32) : BaseIO USize := api (0 - 2) do
  return Ffi.usz (← intIn (← callMeth (mkText (← mustBeStr o)) (if dir.toInt32 > 0 then "find" else "rfind") #[mkText (← mustBeStr x), sz i, sz j]))
@[export PyUnicode_FindChar] def unicodeFindChar (o : USize) (c : UInt32) (i j : USize) (dir : UInt32) : BaseIO USize := api (0 - 2) do
  if c > 0x10FFFF then return 0 - 1
  return Ffi.usz (← intIn (← callMeth (mkText (← mustBeStr o)) (if dir.toInt32 > 0 then "find" else "rfind") #[mkText (strN c.toNat), sz i, sz j]))
@[export PyUnicode_Tailmatch] def unicodeTail (o x i j : USize) (dir : UInt32) : BaseIO USize := bool0 do
  truthy (← callMeth (mkText (← mustBeStr o)) (if dir.toInt32 > 0 then "endswith" else "startswith") #[mkText (← mustBeStr x), sz i, sz j])
/-- Order of two texts by their characters. -/
def cmpText (a b : String) : BaseIO USize := do
  if a == b then return 0
  return if ltP a b then 0 - 1 else 1
@[export PyUnicode_Compare] def unicodeCompare (a b : USize) : BaseIO USize := leaf (0 - 1) do
  match (← fromC a).prim.text?, (← fromC b).prim.text? with
  | some s, some t => cmpText s t
  | _, _ => typeError s!"Can't compare {← nameOf a} and {← nameOf b}"
@[export PyUnicode_CompareWithASCIIString] def compareAscii (a p : USize) : BaseIO USize := do
  match ← (textOnly a).toBaseIO with
  | .ok s => cmpText s (latin1 (← getBytes p (← strlen p)))
  | .error _ => return 0 - 1
@[export PyUnicode_RichCompare] def unicodeRich (a b : USize) (op : UInt32) : BaseIO USize := obj do
  match (← fromC a).prim.text?, (← fromC b).prim.text? with
  | some s, some t => richcmp (← cmpOf op) (mkText s) (mkText t)
  | _, _ => return .notImpl
def sameText (a b : USize) : BaseIO USize := do
  if a == b then return 1
  let (d, k, n) ← strData a
  let (d', k', n') ← strData b
  if n != n' || k != k' then return 0
  return ofBool (← memEq d d' (n * k))
@[export PyLean_PyUnicode_EQ] def unicodeEq (a b : USize) : BaseIO USize := sameText a b
@[export PyLean_PyUnicode_Equal] def unicodeEqual (a b : USize) : BaseIO USize := sameText a b
@[export PyLean_PyUnicode_EqualToASCIIString] def equalAscii (a p : USize) : BaseIO USize := do
  let (d, _, n) ← strData a
  if (← peek32 (a + Off.ascii.state)) &&& 0x40 == 0 || (← strlen p) != n then return 0  -- read anyway: a text that has an end
  return ofBool (← memEq d p n)
@[export PyLean_PyUnicode_EqualToASCIIId] def equalId (a id : USize) : BaseIO USize := do equalAscii a (← peek id)
@[export PyUnicode_IsIdentifier] def unicodeIsIdent (o : USize) : BaseIO USize := leaf 0 do return ofBool (isIdentS (← textOnly o))
@[export PyLean_PyUnicode_XStrip] def unicodeXStrip (o : USize) (kind : UInt32) (sep : USize) : BaseIO USize := obj do
  callMeth (mkText (← mustBeStr o)) (if kind == 0 then "lstrip" else if kind == 1 then "rstrip" else "strip") #[mkText (← mustBeStr sep)]
@[export PyLean_PyUnicode_TransformDecimalAndSpaceToASCII] def decimalAscii (o : USize) : BaseIO USize := obj do
  if ← pure (o == 0) <||> (! ·) <$> isText o then badCall
  let s ← textOnly o
  if isAsciiS s then return mkText s
  -- the first character that is neither a space nor a digit ends the text with a question mark
  let mut r := ""
  for c in s.toList do
    let d := asciiDigit c
    if c.toNat < 128 then r := r.push c
    else if isSpace c then r := r.push ' '
    else if d.toNat < 128 then r := r.push d
    else r := r.push '?'; break
  return mkText r
@[export PyLean_PyUnicode_CheckConsistency] def checkConsistency (_o : USize) (_c : UInt32) : BaseIO USize := return 1

-- ============================================================
-- Properties of characters
-- ============================================================

def is (f : String → Bool) (c : UInt32) : BaseIO USize := return ofBool (f (strN c.toNat))
def ask (n : Nm) (c : UInt32) : BaseIO USize := do
  match ← (callMeth (mkText (strN c.toNat)) n #[]).toBaseIO with
  | .ok (.bool true) => return 1
  | _ => return 0
def chr1 (c : UInt32) : Char := chrN c.toNat
@[export PyLean_PyUnicode_IsAlpha] def uIsAlpha (c : UInt32) : BaseIO USize := return ofBool (isAlphaC (chr1 c))
@[export PyLean_PyUnicode_IsLowercase] def uIsLower (c : UInt32) : BaseIO USize := return ofBool (isLowerC (chr1 c))
@[export PyLean_PyUnicode_IsUppercase] def uIsUpper (c : UInt32) : BaseIO USize := return ofBool (isUpperC (chr1 c))
@[export PyLean_PyUnicode_IsTitlecase] def uIsTitle (c : UInt32) : BaseIO USize := return ofBool (isTitleC (chr1 c))
@[export PyLean_PyUnicode_IsWhitespace] def uIsSpace (c : UInt32) : BaseIO USize := return ofBool (isSpace (chr1 c))
@[export PyLean_PyUnicode_IsLinebreak] def uIsBreak (c : UInt32) : BaseIO USize := return ofBool (isLineEnd (chr1 c))
@[export PyLean_PyUnicode_IsPrintable] def uIsPrintable (c : UInt32) : BaseIO USize := ask "isprintable" c
@[export PyLean_PyUnicode_IsDecimalDigit] def uIsDecimal (c : UInt32) : BaseIO USize := ask "isdecimal" c
@[export PyLean_PyUnicode_IsDigit] def uIsDigit (c : UInt32) : BaseIO USize := ask "isdigit" c
@[export PyLean_PyUnicode_IsNumeric] def uIsNumeric (c : UInt32) : BaseIO USize := ask "isnumeric" c
@[export PyLean_PyUnicode_IsCased] def uIsCased (c : UInt32) : BaseIO USize := return ofBool (isCasedC (chr1 c))
@[export PyLean_PyUnicode_IsXidStart] def uXidStart (c : UInt32) : BaseIO USize := return ofBool (c != 0x5F && isIdentS (String.singleton (chr1 c)))
@[export PyLean_PyUnicode_IsXidContinue] def uXidContinue (c : UInt32) : BaseIO USize := return ofBool (isIdentS ("a".push (chr1 c)))
/-- One character stands for the text of its case: the first, as in `unicodectype.c`. -/
def oneChar (c : UInt32) (f : Char → String) : UInt32 := if VM.reserved c.toNat then c else ((points (f (chr1 c)))[0]?.map (·.toUInt32)).getD c
@[export PyLean_PyUnicode_ToLowercase] def uLower (c : UInt32) : BaseIO UInt32 := return oneChar c fun c => lowerS (String.singleton c)
@[export PyLean_PyUnicode_ToUppercase] def uUpper (c : UInt32) : BaseIO UInt32 := return oneChar c upperC
@[export PyLean_PyUnicode_ToTitlecase] def uTitle (c : UInt32) : BaseIO UInt32 := return oneChar c titleC
/-- The characters of `s` go to `res`; how many they are. -/
def putPoints (s : String) (res : USize) : BaseIO USize := do
  let l := points s
  for h : i in [0:l.size] do poke32 (res + 4 * i.toUSize) l[i].toUInt32
  return l.size.toUSize
def full (c : UInt32) (f : Char → String) (res : USize) : BaseIO USize := putPoints (if VM.reserved c.toNat then strN c.toNat else f (chr1 c)) res
@[export PyLean_PyUnicode_ToLowerFull] def uLowerFull (c : UInt32) (res : USize) : BaseIO USize := full c (fun c => lowerS (String.singleton c)) res
@[export PyLean_PyUnicode_ToUpperFull] def uUpperFull (c : UInt32) (res : USize) : BaseIO USize := full c upperC res
@[export PyLean_PyUnicode_ToTitleFull] def uTitleFull (c : UInt32) (res : USize) : BaseIO USize := full c titleC res
def digitOf (c : UInt32) (n : Nm) : BaseIO USize := do
  match ← (do callMeth (← importModule "unicodedata") n #[mkText (strN c.toNat), .int (-1)]).toBaseIO with
  | .ok (.int d) => return Ffi.usz d
  | _ => return 0 - 1
@[export PyLean_PyUnicode_ToDecimalDigit] def uDecimal (c : UInt32) : BaseIO USize := do
  if c < 128 then return if 48 ≤ c && c ≤ 57 then (c - 48).toUSize else 0 - 1
  digitOf c "decimal"
@[export PyLean_PyUnicode_ToDigit] def uDigit (c : UInt32) : BaseIO USize := do
  if c < 128 then return if 48 ≤ c && c ≤ 57 then (c - 48).toUSize else 0 - 1
  digitOf c "digit"
@[export PyLean_PyUnicode_ToNumeric] def uNumeric (c : UInt32) : BaseIO Float := do
  match ← (do callMeth (← importModule "unicodedata") "numeric" #[mkText (strN c.toNat), .float (-1)]).toBaseIO with
  | .ok (.float d) => return d
  | _ => return -1

-- ============================================================
-- _PyUnicodeWriter: buffer, data, kind, maxchar, size, pos, min_length, min_char, overallocate and readonly
-- ============================================================

namespace Wr
abbrev data : USize := 8
abbrev kind : USize := 16
abbrev maxchar : USize := 20
abbrev size : USize := 24
abbrev pos : USize := 32
abbrev least : USize := 40
abbrev minChar : USize := 48
abbrev over : USize := 52
abbrev readonly : USize := 53
end Wr
@[export PyLean_PyUnicodeWriter_Init] def writerInit (w : USize) : BaseIO Unit := do
  for i in [0:7] do poke (w + 8 * i.toUSize) 0
  -- so that the first write always prepares the buffer
  poke32 (w + Wr.minChar) 127
def writerBuffer (w b : USize) : BaseIO Unit := do
  poke w b
  let (d, k, n) ← strData b
  poke (w + Wr.data) d
  poke32 (w + Wr.kind) k.toUInt32
  poke32 (w + Wr.maxchar) (← maxOf b)
  poke (w + Wr.size) n
@[export PyLean_PyUnicodeWriter_PrepareInternal] def writerPrepare (w n : USize) (maxchar : UInt32) : BaseIO USize := do
  let pos ← peek (w + Wr.pos)
  let need := pos + n
  let old ← peek w
  let have_ ← peek (w + Wr.size)
  let maxchar := max maxchar (← peek32 (w + Wr.minChar))
  let top ← if old == 0 then pure maxchar else pure (max maxchar (← peek32 (w + Wr.maxchar)))
  let shared := (← peek8 (w + Wr.readonly)) != 0
  if old != 0 && !shared && need ≤ have_ && maxchar ≤ (← peek32 (w + Wr.maxchar)) then return 0  -- read anyway: `w` is a writer
  let room := max need (← peek (w + Wr.least))
  let room := if (← peek8 (w + Wr.over)) != 0 then room + room / 4 else room
  let b ← freshStr (max 1 (max room (if shared then 0 else have_))) top
  if b == 0 then return 0 - 1
  if old != 0 then
    copyChars b 0 old 0 pos
    decRef old
  poke8 (w + Wr.readonly) 0
  writerBuffer w b
  return 0
@[export PyLean_PyUnicodeWriter_PrepareKindInternal] def writerPrepareKind (w : USize) (kind : UInt32) : BaseIO USize :=
  writerPrepare w 0 (if kind == 1 then 255 else if kind == 2 then 0xFFFF else 0x10FFFF)
@[export PyLean_PyUnicodeWriter_WriteChar] def writerChar (w : USize) (c : UInt32) : BaseIO USize := do
  if (← writerPrepare w 1 c) != 0 then return 0 - 1
  let pos ← peek (w + Wr.pos)
  wrCh (← peek (w + Wr.data)) (← peek32 (w + Wr.kind)).toUSize pos c
  poke (w + Wr.pos) (pos + 1)
  return 0
@[export PyLean_PyUnicodeWriter_WriteSubstring] def writerSub (w s i j : USize) : BaseIO USize := do
  if i == j then return 0
  if (← writerPrepare w (j - i) (← widest s i j)) != 0 then return 0 - 1
  let pos ← peek (w + Wr.pos)
  copyChars (← peek w) pos s i (j - i)
  poke (w + Wr.pos) (pos + (j - i))
  return 0
@[export PyLean_PyUnicodeWriter_WriteStr] def writerStr (w s : USize) : BaseIO USize := do writerSub w s 0 (← peek (s + Off.ascii.length))
def writerBytes (w p n : USize) : BaseIO USize := do
  let mut m : UInt32 := 127
  for i in [0:n.toNat] do m := max m (← peek8 (p + i.toUSize)).toUInt32
  if (← writerPrepare w n m) != 0 then return 0 - 1
  let pos ← peek (w + Wr.pos)
  let d ← peek (w + Wr.data)
  let k := (← peek32 (w + Wr.kind)).toUSize
  for i in [0:n.toNat] do wrCh d k (pos + i.toUSize) (← peek8 (p + i.toUSize)).toUInt32
  poke (w + Wr.pos) (pos + n)
  return 0
@[export PyLean_PyUnicodeWriter_WriteASCIIString] def writerAscii (w p n : USize) : BaseIO USize := do
  let n ← if n == 0 - 1 then strlen p else pure n
  writerBytes w p n
@[export PyLean_PyUnicodeWriter_WriteLatin1String] def writerLatin1 (w p n : USize) : BaseIO USize := writerBytes w p n
@[export PyLean_PyUnicodeWriter_Finish] def writerFinish (w : USize) : BaseIO USize := do
  let b ← peek w
  let pos ← peek (w + Wr.pos)
  poke w 0
  if b == 0 then return ← toC (.str "")
  if pos == (← peek (b + Off.ascii.length)) && (← peek (wordAt b)) == 0 then return b
  if pos == 0 then
    decRef b
    return ← toC (.str "")
  let (d, k, _) ← strData b
  let r ← toC (mkText (← fromUnits d pos k))
  decRef b
  return r
@[export PyLean_PyUnicodeWriter_Dealloc] def writerDealloc (w : USize) : BaseIO Unit := do
  let b ← peek w
  poke w 0
  decRef? b

-- Names that begin with an underscore
@[export PyUnicode_InternImmortal] def internImmortal (at_ : USize) : BaseIO Unit := internInPlace at_
@[export PyUnicode_GetSize] def unicodeGetSize (_ : USize) : BaseIO USize := leaf (0 - 1) do raise "RuntimeError" "PyUnicode_GetSize has been removed."

underscored strNames "_PyUnicode_FastFill _PyUnicode_FastCopyCharacters _PyUnicode_FindMaxChar _PyUnicode_Copy _PyUnicode_FromASCII _PyUnicode_FromId _PyUnicode_AsUTF8String _PyUnicode_AsLatin1String _PyUnicode_AsASCIIString _PyUnicode_EncodeUTF16 _PyUnicode_EncodeUTF32 _PyUnicode_EncodeUTF7 _PyUnicode_EncodeCharmap _PyUnicode_WideCharString_Converter _PyUnicode_WideCharString_Opt_Converter _PyUnicode_JoinArray _PyUnicode_EQ _PyUnicode_Equal _PyUnicode_EqualToASCIIString _PyUnicode_EqualToASCIIId _PyUnicode_XStrip _PyUnicode_TransformDecimalAndSpaceToASCII _PyUnicode_CheckConsistency _PyUnicode_IsAlpha _PyUnicode_IsLowercase _PyUnicode_IsUppercase _PyUnicode_IsTitlecase _PyUnicode_IsWhitespace _PyUnicode_IsLinebreak _PyUnicode_IsPrintable _PyUnicode_IsDecimalDigit _PyUnicode_IsDigit _PyUnicode_IsNumeric _PyUnicode_IsCased _PyUnicode_IsXidStart _PyUnicode_IsXidContinue _PyUnicode_ToLowercase _PyUnicode_ToUppercase _PyUnicode_ToTitlecase _PyUnicode_ToLowerFull _PyUnicode_ToUpperFull _PyUnicode_ToTitleFull _PyUnicode_ToDecimalDigit _PyUnicode_ToDigit _PyUnicode_ToNumeric _PyUnicodeWriter_Init _PyUnicodeWriter_PrepareInternal _PyUnicodeWriter_PrepareKindInternal _PyUnicodeWriter_WriteChar _PyUnicodeWriter_WriteSubstring _PyUnicodeWriter_WriteStr _PyUnicodeWriter_WriteASCIIString _PyUnicodeWriter_WriteLatin1String _PyUnicodeWriter_Finish _PyUnicodeWriter_Dealloc"

end LeanPython.VM.Capi
