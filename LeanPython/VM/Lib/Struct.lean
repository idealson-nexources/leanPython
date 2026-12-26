/- `_struct` and `array`. -/
import LeanPython.VM.Memview
import LeanPython.VM.Ffi
import LeanPython.VM.Lib.Posix
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp)

-- ============================================================
-- struct
-- ============================================================

initialize structErrT : Value ← mkExcClass "error" "struct" (excT "Exception")
def structErr {α : Type} (m : String) : M α := do throw (← call structErrT #[.str m])

/-- One group of a format: character, size of an item, offset and repetition. -/
structure SItem where
  c : Char
  size : Nat
  off : Nat
  n : Nat
structure SFmt where
  fmt : String := ""
  big : Bool := false
  native : Bool := true
  items : Array SItem := #[]
  size : Nat := 0
  len : Nat := 0
instance : Inhabited SFmt := ⟨{}⟩

def parseFmt (s : String) : M SFmt := do
  if s.any (fun (c : Char) => c.toNat == 0) then structErr "embedded null character"
  let cs := (String.chars! s)
  let (start, big, native) := match cs[0]? with
    | some '@' => (1, false, true) | some '=' => (1, false, false) | some '<' => (1, false, false)
    | some '>' | some '!' => (1, true, false) | _ => (0, false, true)
  let std (c : Char) : Option Nat := match c with
    | 'x' | 'c' | 'b' | 'B' | '?' | 's' | 'p' => some 1 | 'h' | 'H' | 'e' => some 2 | 'i' | 'I' | 'l' | 'L' | 'f' => some 4 | 'q' | 'Q' | 'd' => some 8 | _ => none
  let nat (c : Char) : Option Nat := match c with
    | 'x' | 's' | 'p' => some 1 | c => (nativeSize c).map (·.1)
  let mut i := start
  let mut items := #[]
  let mut size := 0
  let mut len := 0
  while Nat.blt i cs.size do
    let c := cs[i]!
    i := i + 1
    if c.isWhitespace then continue
    let mut n := 1
    let mut c := c
    if c.isDigit then
      n := c.toNat - 48
      while Nat.blt i cs.size && cs[i]!.isDigit do
        n := n * 10 + (cs[i]!.toNat - 48)
        i := i + 1
      if n > 0x7FFFFFFFFFFFFFFF then structErr "total struct size too long"
      if i ≥ cs.size then structErr "repeat count given without format specifier"
      c := cs[i]!
      i := i + 1
    let some k := (if native then nat c else std c) | structErr "bad char in struct format"
    if native && k > 1 then size := (size + k - 1) / k * k
    if n * k + size > 0x7FFFFFFFFFFFFFFF then structErr "total struct size too long"
    match c with
    | 's' | 'p' => items := items.push { c, size := n, off := size, n := 1 }; len := len + 1
    | 'x' => pure ()
    | _ => if n > 0 then items := items.push { c, size := k, off := size, n }; len := len + n
    size := size + n * k
  return { fmt := s, big, native, items, size, len }

/-- Compiled formats, most of them used again and again. -/
initialize fmtCache : Cell (Std.HashMap String SFmt) ← mkCell {}
def getFmt (v : Value) (what : String := "Struct() argument 1 must be a str or bytes object") : M SFmt := do
  if let .str s := v then if let some f := (← fmtCache.get)[s]? then return f
  let s ← match v.prim with
    | .str s =>
      if s.any (fun (c : Char) => c.toNat > 127) then discard <| encodeS s "ascii" "strict"
      pure s
    | .bytes b => pure (latin1' b)
    | _ => typeError s!"{what}, not {← typeName v}"
  if let some f := (← fmtCache.get)[s]? then return f
  let f ← parseFmt s
  if (← fmtCache.get).size > 100 then fmtCache.set {}
  fmtCache.modify (·.insert s f)
  return f

/-- Is it the code of an integer, and of one with a sign? -/
@[inline] def intCode (c : Char) : Option Bool := match c with
  | 'b' | 'h' | 'i' | 'l' | 'q' | 'n' => some true
  | 'B' | 'H' | 'I' | 'L' | 'Q' | 'N' | 'P' => some false
  | _ => none

/-- `n` items of `size` bytes from `o` on. -/
partial def sItems (c : Char) (size : Nat) (big : Bool) (b : @& ByteArray) (o n : Nat) (out : Array Value) : Array Value :=
  if n == 0 then out else
  let v := if o + size > b.size || size > 8 then (unpackItem c b o size big).getD .none else
    match intCode c with
    | some signed =>
      let w := wordAt b o.toUSize size.toUSize big
      let s : UInt64 := 64 - 8 * size.toUInt64
      .int (if signed then ((w <<< s).toInt64 >>> s.toInt64).toInt else Int.ofNat w.toNat)
    | none => if c == 'd' then .float (ofRawBits (wordAt b o.toUSize 8 big)) else (unpackItem c b o size big).getD .none
  sItems c size big b (o + size) (n - 1) (out.push v)

def sUnpack (f : SFmt) (b : ByteArray) (o : Nat) : Array Value := Id.run do
  let mut out := Array.mkEmpty f.len
  for it in f.items do
    match it.c with
    | 's' => out := out.push (.bytes (b.extract (o + it.off) (o + it.off + it.size)))
    | 'p' =>
      let n := if it.size == 0 then 0 else min (b.get! (o + it.off)).toNat (it.size - 1)
      out := out.push (.bytes (b.extract (o + it.off + 1) (o + it.off + 1 + n)))
    | c => out := sItems c it.size f.big b (o + it.off) it.n out
  return out

def sPackOne (f : SFmt) (it : SItem) (v : Value) : M ByteArray := do
  let raw (v : Value) : M ByteArray := do match v.prim with
    | .bytes b => return b
    | .bytearray r => (r.ref ByteArray).get
    | _ => structErr s!"argument for '{it.c}' must be a bytes object"
  match it.c with
  | 's' => let b ← raw v; return if b.size ≥ it.size then b.extract 0 it.size else Ffi.zeroPad b it.size
  | 'p' =>
    let b ← raw v
    if it.size == 0 then return .empty
    let b := b.extract 0 (min b.size (it.size - 1))
    return Ffi.zeroPad (⟨#[(min b.size 255).toUInt8]⟩ ++ b) it.size
  | 'c' => match v.prim with
    | .bytes b => if b.size == 1 then return b else structErr "char format requires a bytes object of length 1"
    | _ => structErr "char format requires a bytes object of length 1"
  | '?' => return ⟨#[if ← truthy v then 1 else 0]⟩
  | 'e' | 'f' | 'd' =>
    let x ← try toFloat v catch _ => structErr "required argument is not a float"
    return writeNat (← packFloat x it.size (f.native && it.c == 'f')) it.size f.big
  | c =>
    let x ← match v.prim with
      | .int n => pure n
      | _ => match ← index? v with | some n => pure n | none => structErr "required argument is not an integer"
    if fitsInt x it.size (c.isLower && c != 'P') then return writeNat (twos x it.size) it.size f.big
    let lim : Int := (1 <<< (8 * it.size) : Nat)
    if c == 'P' then
      if x ≥ lim || x < -(lim / 2) then structErr "int too large to convert"
    else
      let signed := c.isLower
      let (lo, hi) := if signed then (-(lim / 2), lim / 2 - 1) else (0, lim - 1)
      if x < lo || x > hi then structErr s!"'{c}' format requires {lo} <= number <= {hi}"
    return writeNat (twos x it.size) it.size f.big

/-- `n` items written, the values of which are in `args` from `k` on. -/
partial def sPackMany (f : SFmt) (it : @& SItem) (args : @& Array Value) (k n : Nat) (out : ByteArray) : M ByteArray := do
  if n == 0 then return out
  let v := args[k]!
  let out ← match v with
    | .int x => match intCode it.c with
      | some signed =>
        if it.size ≤ 8 && fitsInt x it.size (signed) then pure (putWord out (if x < 0 then x.toInt64.toUInt64 else x.toNat.toUInt64) it.size.toUSize f.big)
        else pure (out ++ (← sPackOne f it v))
      | none => pure (out ++ (← sPackOne f it v))
    | .float x => if it.c == 'd' then pure (putWord out (rawBits x) 8 f.big) else pure (out ++ (← sPackOne f it v))
    | _ => pure (out ++ (← sPackOne f it v))
  sPackMany f it args (k + 1) (n - 1) out

/-- The bytes of `args`, less the first `skip`. -/
def sPack (f : SFmt) (args : Array Value) (what : String) (skip : Nat := 0) : M ByteArray := do
  if args.size - skip != f.len then structErr s!"{what} expected {f.len} items for packing (got {args.size - skip})"
  let mut out := ByteArray.emptyWithCapacity f.size
  let mut k := skip
  for it in f.items do
    if out.size < it.off then out := Ffi.zeroPad out it.off
    out ← sPackMany f it args k it.n out
    k := k + it.n
  while out.size < f.size do out := out.push 0
  return out

initialize structT : Value ← mkCls "_struct" "Struct" (weak := true)
initialize unpackIterT : Value ← mkCls "_struct" "unpack_iterator" (final := true)

def sUnpackAll (f : SFmt) (v : Value) : M Value := do
  if let .bytes b := v then if b.size == f.size then return .tuple (sUnpack f b 0)
  let m ← needBuf v
  if m.nbytes != f.size then structErr s!"unpack requires a buffer of {f.size} bytes"
  return .tuple (sUnpack f (← m.bytes) 0)
def sUnpackFrom (f : SFmt) (v : Value) (off : Int) : M Value := do
  let b ← match v with | .bytes b => pure b | _ => (← needBuf v).bytes
  let mut o := off
  if o < 0 then
    if o + f.size > 0 then structErr s!"not enough data to unpack {f.size} bytes at offset {o}"
    if o + b.size < 0 then structErr s!"offset {o} out of range for {b.size}-byte buffer"
    o := o + b.size
  if (b.size : Int) - o < f.size then
    structErr s!"unpack_from requires a buffer of at least {o + f.size} bytes for unpacking {f.size} bytes at offset {o} (actual buffer size is {b.size})"
  return .tuple (sUnpack f b o.toNat)
def sPackInto (f : SFmt) (args : Array Value) : M Value := do
  if args.size < 2 then structErr (if args.isEmpty then "pack_into expected buffer argument" else "pack_into expected offset argument")
  if args.size - 2 != f.len then structErr s!"pack_into expected {f.len} items for packing (got {args.size - 2})"
  let m ← needWritable args[0]! s!"argument must be read-write bytes-like object, not {← typeName args[0]!}"
  let n := m.nbytes
  let mut o ← ssize args[1]!
  if o < 0 then
    if o + f.size > 0 then structErr s!"no space to pack {f.size} bytes at offset {o}"
    if o + n < 0 then structErr s!"offset {o} out of range for {n}-byte buffer"
    o := o + n
  if (n : Int) - o < f.size then
    structErr s!"pack_into requires a buffer of at least {o + f.size} bytes for packing {f.size} bytes at offset {o} (actual buffer size is {n})"
  let b ← sPack f args "pack_into" 2
  m.write b o.toNat
  return .none
structure SIter where
  f : SFmt
  buf : MView
  pos : Nat := 0
instance : Nonempty SIter := ⟨⟨{}, Classical.choice inferInstance, 0⟩⟩
def sIter (f : SFmt) (v : Value) : M Value := do
  if f.size == 0 then structErr "cannot iteratively unpack with a struct of length 0"
  let m ← needBuf v
  if m.nbytes % f.size != 0 then structErr s!"iterative unpacking requires a buffer of a multiple of {f.size} bytes"
  mkInst unpackIterT ({ f, buf := m } : SIter)

def initStruct : BaseIO Unit := do
  let self (v : Value) : M SFmt := do
    let f ← (← payload SFmt v).get
    if f.fmt == "\x00" then raise "RuntimeError" "Struct object is not initialized"
    return f
  regStatic structT "__new__" fun a _ => mkInst a[0]! ({ fmt := "\x00" } : SFmt)
  regS structT "__init__" "format" fun v a => do (← payload SFmt v).set (← getFmt a[0]!); return .none
  regGet structT "format" fun v => return .str (← self v).fmt
  regGet structT "size" fun v => return .int (← self v).size
  let noKw (n : String) (kw : Kw) : M Unit := do if !kw.isEmpty then typeError s!"{n}() takes no keyword arguments"
  reg structT "pack" fun a kw => do noKw "Struct.pack" kw; return .bytes (← sPack (← self a[0]!) a "pack" 1)
  reg structT "pack_into" fun a kw => do noKw "Struct.pack_into" kw; sPackInto (← self a[0]!) (a.extract 1 a.size)
  regS structT "unpack" "buffer, /" fun v a => do sUnpackAll (← self v) a[0]!
  regS structT "unpack_from" "buffer, offset=" fun v a => do sUnpackFrom (← self v) a[0]! (← optInt a[1]! 0)
  regS structT "iter_unpack" "buffer, /" fun v a => do sIter (← self v) a[0]!
  regS structT "__sizeof__" "" fun v _ => do
    let f ← self v
    let codes := f.items.filter fun i => i.c != 'x' && (i.n > 0 || i.c == 's' || i.c == 'p')
    return .int (56 + 32 * (codes.size + 1) : Nat)
  regStatic unpackIterT "__new__" fun _ _ => typeError "cannot create '_struct.unpack_iterator' instances"
  regS unpackIterT "__iter__" "" fun v _ => return v
  regS unpackIterT "__next__" "" fun v _ => do
    let c ← payload SIter v
    let s ← c.get
    if s.pos + s.f.size > s.buf.nbytes then stopIter .none
    c.modify ({ · with pos := s.pos + s.f.size })
    return .tuple (sUnpack s.f (← s.buf.store.get) (s.buf.off.toNat + s.pos))
  regS unpackIterT "__length_hint__" "" fun v _ => do let s ← (← payload SIter v).get; return .int ((s.buf.nbytes - s.pos) / s.f.size : Nat)
  defMod "_struct" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_struct" n sig g
    return [("Struct", structT), ("error", structErrT), ← f "_clearcache" "" fun _ => do fmtCache.set {}; return .none,
      ← f "calcsize" "format, /" fun a => return .int (← getFmt a[0]!).size,
      ("pack", ← fnV "pack" fun a kw => do
        noKw "_struct.pack" kw
        if a.isEmpty then typeError "missing format argument"
        return .bytes (← sPack (← getFmt a[0]!) a "pack" 1)),
      ("pack_into", ← fnV "pack_into" fun a kw => do
        noKw "_struct.pack_into" kw
        if a.isEmpty then typeError "missing format argument"
        sPackInto (← getFmt a[0]!) (a.extract 1 a.size)),
      ← f "unpack" "format, buffer, /" fun a => do sUnpackAll (← getFmt a[0]!) a[1]!,
      ← f "unpack_from" "format, /, buffer, offset=" fun a => do sUnpackFrom (← getFmt a[0]!) a[1]! (← optInt a[2]! 0),
      ← f "iter_unpack" "format, buffer, /" fun a => do sIter (← getFmt a[0]!) a[1]!]

-- ============================================================
-- array
-- ============================================================

structure Arr where
  tc : Char := 'B'
  /-- `ByteArray` with the items in native order. -/
  data : U
instance : Nonempty Arr := ⟨⟨'B', Classical.choice inferInstance⟩⟩
initialize arrayT : Value ← mkCls "array" "array" (weak := true)

def arrSize (c : Char) : Nat := if c == 'u' then 4 else ((nativeSize c).map (·.1)).getD 1
def arr (v : Value) : M Arr := do
  if !(← isInstance v arrayT) then typeError s!"expected an array, not '{← typeName v}'"
  (← payload Arr v).get
/-- To look at: a value gets those of `cellBytes`. -/
def Arr.bytes (a : Arr) : BaseIO ByteArray := (a.data.ref ByteArray).get
def Arr.len (a : Arr) : BaseIO Nat := return (← a.bytes).size / arrSize a.tc
def arrItem (c : Char) (b : ByteArray) (i : Nat) : Value :=
  if c == 'u' then .str (String.singleton (chrN (readNat b (4 * i) 4))) else let n := arrSize c; (unpackItem c b (i * n) n).getD .none
def Arr.items (a : Arr) : BaseIO (Array Value) := do let b ← a.bytes; return (Array.range (b.size / arrSize a.tc)).map (arrItem a.tc b)
def arrPack (c : Char) (v : Value) : M ByteArray := do
  let n := arrSize c
  match c with
  | 'u' => match v.prim with
    | .str s => if s.length == 1 then return writeNat (ordC s.front) 4 else typeError "array item must be unicode character"
    | _ => typeError "array item must be unicode character"
  | 'f' | 'd' =>
    let x ← match v.prim with
      | .str _ => typeError "must be real number, not str"
      | _ => toFloat v
    return writeNat (← packFloat x n true) n
  | _ =>
    let x ← match v.prim with
      | .int n => pure n
      | .bool b => pure (if b then 1 else 0)
      | _ => match ← index? v with | some n => pure n | none => typeError s!"'{← typeName v}' object cannot be interpreted as an integer"
    if fitsInt x n c.isLower then return writeNat (twos x n) n
    let lim : Int := (1 <<< (8 * n) : Nat)
    let over {α : Type} (m : String) : M α := raise "OverflowError" m
    let kind := match c with | 'b' => "signed char" | 'B' => "unsigned byte integer" | 'h' => "signed short integer" | 'H' => "unsigned short" | 'i' => "signed integer" | _ => ""
    if c == 'Q' && x < 0 then over "can't convert negative int to unsigned"
    if c == 'q' || c == 'Q' then over "int too big to convert"
    if c == 'I' && x ≥ 2 ^ 64 then over "Python int too large to convert to C unsigned long"
    if "bBhHi".contains c then
      if x ≥ 2 ^ 63 || x < -(2 ^ 63) then over "Python int too large to convert to C long"
    if c == 'H' then
      if x ≥ 2 ^ 31 then over "signed integer is greater than maximum"
      if x < -(2 ^ 31) then over "signed integer is less than minimum"
    if c.isLower then
      if x ≥ lim / 2 then over (match c with | 'b' => (if x ≥ 32768 then "signed short integer is greater than maximum" else "signed char is greater than maximum") | 'l' | 'q' => "Python int too large to convert to C long" | _ => s!"{kind} is greater than maximum")
      if x < -(lim / 2) then over (match c with | 'b' => (if x < -32768 then "signed short integer is less than minimum" else "signed char is less than minimum") | 'l' | 'q' => "Python int too large to convert to C long" | _ => s!"{kind} is less than minimum")
    else
      if x < 0 then over (match c with | 'B' => "unsigned byte integer is less than minimum" | 'H' => "unsigned short is less than minimum" | _ => "can't convert negative value to unsigned int")
      if x ≥ lim then over (match c with | 'B' => "unsigned byte integer is greater than maximum" | 'H' => "unsigned short is greater than maximum" | 'I' => "unsigned int is greater than maximum" | _ => "Python int too large to convert to C unsigned long")
    return writeNat (twos x n) n
def mkArr (cls : Value) (tc : Char) (b : ByteArray) : M Value := do mkInst cls ({ tc, data := ← mkU b } : Arr)
/-- An array whose buffer is in use keeps its size. -/
def Arr.fixed (a : Arr) : M Unit := noExports a.data "cannot resize an array that is exporting buffers"
def Arr.grow (a : Arr) (b : ByteArray) : M Unit := do
  if b.size == 0 then return
  a.fixed
  (a.data.ref ByteArray).modify (· ++ b)

def arrFrombytes (a : Arr) (v : Value) : M Unit := do
  let m ← needBuf v
  if m.item != 1 then typeError "a bytes-like object is required"
  let b ← m.bytes
  if b.size % arrSize a.tc != 0 then valueError "bytes length not a multiple of item size"
  a.grow b
/-- The bytes of an item that is about to be put into an array of its own accord (`ins1`): converted twice, the first time only to see that this works. -/
def Arr.pack (a : Arr) (v : Value) : M ByteArray := do
  if v matches .obj .. then discard <| arrPack a.tc v
  arrPack a.tc v
/-- `made`: the array is a new one, whose items of a list are converted once. -/
def arrExtend (a : Arr) (v : Value) (made := false) : M Unit := do
  if ← isInstance v arrayT then
    let o ← arr v
    if o.tc != a.tc then typeError "can only extend with array of same kind"
    a.grow (← o.bytes)
  else
    let xs ← if v matches .list _ | .tuple _ | .range .. then toArr v else pure #[.unbound]
    -- nothing here runs code of the program
    if if made then !xs.any (· matches .unbound) else xs.all (· matches .int _ | .float _) then
      let mut out := ByteArray.empty
      for x in xs do
        match ← (arrPack a.tc x).toBaseIO with
        | .ok b => bytesRoom out b.size; out := out ++ b
        | .error e => a.grow out; throw e
      sizeOk (2 * ((← a.bytes).size + out.size))
      return ← a.grow out
    let it ← getIter v
    repeat
      let some x ← next? it | break
      a.grow (← a.pack x)

/-- Code of the machine format used by pickles. -/
def machFmt (c : Char) : Int := match c with
  | 'B' => 0 | 'b' => 1 | 'H' => 2 | 'h' => 4 | 'I' => 6 | 'i' => 8 | 'L' | 'Q' => 10 | 'l' | 'q' => 12 | 'f' => 14 | 'd' => 16 | _ => 20

def initArray : BaseIO Unit := do
  if let .cls r := arrayT then modCls r ({ · with seqMap := 1 })
  regBuffer arrayT true (fun v => do
    let a ← arr v
    return ← viewOn v a.data false (if a.tc == 'u' then "w" else String.singleton a.tc) (arrSize a.tc))
  regStatic arrayT "__new__" fun a kw => do
    if isCls a[0]! arrayT && !kw.isEmpty then typeError "array.array() takes no keyword arguments"
    let n := a.size - 1
    if n == 0 then typeError "array() takes at least 1 argument (0 given)"
    if n > 2 then typeError s!"array() takes at most 2 arguments ({n} given)"
    let c ← match a[1]!.prim with
      | .str s => if s.length == 1 then pure s.front else typeError "array() argument 1 must be a unicode character, not str"
      | _ => typeError s!"array() argument 1 must be a unicode character, not {← typeName a[1]!}"
    let ini := a[2]?.getD .none
    audit "array.__new__" #[.str c.toString, ini]
    if c != 'u' then
      if let .str _ := ini.prim then typeError s!"cannot use a str to initialize an array with typecode '{c}'"
      if ← isInstance ini arrayT then if (← arr ini).tc == 'u' then typeError s!"cannot use a unicode array to initialize an array with typecode '{c}'"
    if !("bBuhHiIlLqQfd".any (fun (x : Char) => x == c)) then valueError "bad typecode (must be b, B, u, h, H, i, I, l, L, q, Q, f or d)"
    let r ← mkArr a[0]! c .empty
    let o ← arr r
    if a.size > 2 then
      match ini.prim with
      | .bytes _ | .bytearray _ => arrFrombytes o ini
      | .str s => o.grow (s.foldl (fun b ch => b ++ writeNat (ordC ch) 4) .empty)
      | _ =>
        if ← isInstance ini arrayT then for x in ← (← arr ini).items do o.grow (← arrPack c x)
        else if ini matches .list _ | .tuple _ then arrExtend o ini (made := true)
        else if ini.prim matches .list _ | .tuple _ then
          -- the length is the one in memory, the items are asked one by one
          let n := (← toArr ini.prim).size
          for i in [0:n] do o.grow (← o.pack (← getitem ini (.int i)))
        else arrExtend o (← getIter ini)
    return r
  reg arrayT "__init__" fun _ _ => return .none
  regGet arrayT "typecode" fun v => return .str (String.singleton (← arr v).tc)
  regGet arrayT "itemsize" fun v => return .int (arrSize (← arr v).tc)
  regS arrayT "__len__" "" fun v _ => do return .int (← (← arr v).len)
  let cut (a : Arr) (i j : Nat) : BaseIO Unit := do
    let n := arrSize a.tc
    (a.data.ref ByteArray).modify fun b => bytesSplice b (i * n) (j * n) .empty
  regS arrayT "__getitem__" "key, /" fun v a => do
    let x ← arr v
    let n := arrSize x.tc
    -- the size is asked after `__index__`, which may change it; so in all that follows
    match a[0]! with
    | .slice p q r =>
      let (p, q, r) ← sliceNums p q r
      let b ← x.bytes
      let (st, step, k) ← sliceSpan p q r (b.size / n)
      mkArr arrayT x.tc ((Array.range k).foldl (fun (o : ByteArray) (i : Nat) => b.copySlice ((st + step * (i : Int)).toNat * n) o o.size n (exact := false)) .empty)
    | k =>
      let some i ← index? k | typeError "array indices must be integers"
      let b ← x.bytes
      let j := if i < 0 then i + (b.size / n : Nat) else i
      if j < 0 || j ≥ (b.size / n : Nat) then indexError "array index out of range"
      return arrItem x.tc b j.toNat
  let del (x : Arr) (sp : Int × Int × Nat) (len : Nat) : BaseIO Unit := do
    let n := arrSize x.tc
    let (st, step, k) := sp
    if step == 1 then return ← cut x st.toNat (st.toNat + k)
    let b ← x.bytes
    let gone (i : Nat) : Bool := let d := (i : Int) - st; k > 0 && d % step == 0 && 0 ≤ d / step && d / step < k
    (x.data.ref ByteArray).set ((Array.range len).foldl (fun (o : ByteArray) (i : Nat) => if gone i then o else b.copySlice (i * n) o o.size n (exact := false)) .empty)
  regS arrayT "__setitem__" "key, value, /" fun v a => do
    let x ← arr v
    let n := arrSize x.tc
    match a[0]! with
    | .slice p q r =>
      let (p, q, r) ← sliceNums p q r
      if !(← isInstance a[1]! arrayT) then typeError s!"can only assign array (not \"{← typeName a[1]!}\") to array slice"
      let o ← arr a[1]!
      if o.tc != x.tc then raise "TypeError" "bad argument type for built-in operation"
      let chunks (b : ByteArray) : Array ByteArray := (Array.range (b.size / n)).map fun (i : Nat) => b.extract (i * n) ((i + 1) * n)
      let len ← x.len
      let sp ← sliceSpan p q r len
      let src := chunks (← o.bytes)
      let (_, step, k) := sp
      if src.isEmpty || src.size != k then x.fixed
      if src.isEmpty then
        del x sp len
        return .none
      if step != 1 && src.size != k then valueError s!"attempt to assign array of size {src.size} to extended slice of size {k}"
      let new ← spliceArr (chunks (← x.bytes)) sp src
      putAll (x.data.ref ByteArray) (new.foldl (· ++ ·) .empty)
      return .none
    | k =>
      let some i ← index? k | typeError "array indices must be integers"
      let len ← x.len
      let j := if i < 0 then i + len else i
      if j < 0 || j ≥ len then indexError "array assignment index out of range"
      let b ← arrPack x.tc a[1]!
      if !(a[1]! matches .int _ | .float _) then if j ≥ (← x.len) then indexError "array assignment index out of range"
      (x.data.ref ByteArray).modify fun d => b.copySlice 0 d (j.toNat * n) n
      return .none
  regS arrayT "__delitem__" "key, /" fun v a => do
    let x ← arr v
    match a[0]! with
    | .slice p q r =>
      let (p, q, r) ← sliceNums p q r
      let len ← x.len
      let sp ← sliceSpan p q r len
      x.fixed
      del x sp len
    | k =>
      let some i ← index? k | typeError "array indices must be integers"
      let len ← x.len
      let j := if i < 0 then i + len else i
      if j < 0 || j ≥ len then indexError "array assignment index out of range"
      x.fixed
      cut x j.toNat (j.toNat + 1)
    return .none
  regS arrayT "append" "v, /" fun v a => do let x ← arr v; x.grow (← x.pack a[0]!); return .none
  regS arrayT "extend" "bb, /" fun v a => do arrExtend (← arr v) a[0]!; return .none
  regS arrayT "insert" "i, v, /" fun v a => do
    let x ← arr v
    let n := arrSize x.tc
    let i ← ssize a[0]!
    let b ← x.pack a[1]!
    x.fixed
    let len ← x.len
    let j := (min (max (if i < 0 then i + len else i) 0) len).toNat
    (x.data.ref ByteArray).modify fun d => bytesSplice d (j * n) (j * n) b
    return .none
  regS arrayT "pop" "i=, /" fun v a => do
    let x ← arr v
    let i ← match a[0]! with | .unbound => pure (-1) | v => ssize v
    let len ← x.len
    if len == 0 then indexError "pop from empty array"
    let j := if i < 0 then i + len else i
    if j < 0 || j ≥ len then indexError "pop index out of range"
    let n := arrSize x.tc
    let one := (← x.bytes).extract (j.toNat * n) ((j.toNat + 1) * n)
    let r := arrItem x.tc one 0
    x.fixed
    cut x j.toNat (j.toNat + 1)
    return r
  regS arrayT "remove" "v, /" fun v a => do
    let x ← arr v
    let mut i := 0
    while Nat.blt i (← x.len) do
      if ← eqv (arrItem x.tc (← x.bytes) i) a[0]! then
        x.fixed
        cut x i (i + 1)
        return .none
      i := i + 1
    valueError "array.remove(x): x not in array"
  regS arrayT "index" "v, start=, stop=, /" fun v a => do
    let x ← arr v
    let start ← optInt a[1]! 0
    let stop ← optInt a[2]! 0x7FFFFFFFFFFFFFFF
    let len ← x.len
    let cl (n : Int) : Int := if n < 0 then max 0 (n + len) else n
    let stop := cl stop
    let mut i := (cl start).toNat
    while i < stop && Nat.blt i (← x.len) do
      if ← eqv (arrItem x.tc (← x.bytes) i) a[0]! then return .int i
      i := i + 1
    valueError "array.index(x): x not in array"
  regS arrayT "count" "v, /" fun v a => do
    let x ← arr v
    let mut n := 0
    let mut i := 0
    while Nat.blt i (← x.len) do
      if ← eqv (arrItem x.tc (← x.bytes) i) a[0]! then n := n + 1
      i := i + 1
    return .int (n : Nat)
  regS arrayT "__contains__" "key, /" fun v a => do
    let x ← arr v
    let mut i := 0
    while Nat.blt i (← x.len) do
      if ← eqv (arrItem x.tc (← x.bytes) i) a[0]! then return .bool true
      i := i + 1
    return .bool false
  let flip (b : ByteArray) (n : Nat) : ByteArray := (Array.range b.size).foldl (fun (o : ByteArray) (i : Nat) => o.push (b.get! (i / n * n + (n - 1 - i % n)))) .empty
  regS arrayT "reverse" "" fun v _ => do
    let x ← arr v
    let n := arrSize x.tc
    let b ← x.bytes
    putAll (x.data.ref ByteArray) (flip ⟨b.data.reverse⟩ n)
    return .none
  regS arrayT "byteswap" "" fun v _ => do let x ← arr v; putAll (x.data.ref ByteArray) (flip (← x.bytes) (arrSize x.tc)); return .none
  regS arrayT "buffer_info" "" fun v _ => do
    let x ← arr v
    askPlace x.data
    return .tuple #[.int (← Ffi.dataPtr (← x.bytes)).toNat, .int (← x.len)]
  regS arrayT "tolist" "" fun v _ => do mkList (← (← arr v).items)
  regS arrayT "fromlist" "list, /" fun v a => do
    let .list l := a[0]!.prim | typeError "arg must be list"
    let x ← arr v
    let old ← x.bytes
    let n := (← rdList l).size
    if n > 0 then x.fixed
    try
      for i in [0:n] do
        x.grow (← arrPack x.tc (← rdList l)[i]!)
        if (← rdList l).size != n then raise "RuntimeError" "list changed size during iteration"
    catch e => (x.data.ref ByteArray).set old; throw e
    return .none
  regS arrayT "tobytes" "" fun v _ => do let b ← (← arr v).bytes; return .bytes (b.extract 0 b.size)
  regS arrayT "frombytes" "buffer, /" fun v a => do arrFrombytes (← arr v) a[0]!; return .none
  regS arrayT "tofile" "f, /" fun v a => do
    let b ← (← arr v).bytes
    let mut i := 0
    while i < b.size do
      discard <| callMeth a[0]! "write" #[.bytes (b.extract i (i + 65536))]
      i := i + 65536
    return .none
  regS arrayT "fromfile" "f, n, /" fun v a => do
    let x ← arr v
    let n ← ssize a[1]!
    if n < 0 then valueError "negative count"
    let r ← callMeth a[0]! "read" #[.int (n * arrSize x.tc)]
    let .bytes b := r.prim | typeError "read() didn't return bytes"
    arrFrombytes x r
    if (b.size : Int) != n * arrSize x.tc then raise "EOFError" "read() didn't return enough bytes"
    return .none
  regS arrayT "tounicode" "" fun v _ => do
    let x ← arr v
    if x.tc != 'u' then valueError "tounicode() may only be called on unicode type arrays"
    let b ← x.bytes
    return .str (String.ofList (← (List.range (b.size / 4)).mapM fun i => do
      let n := readNat b (4 * i) 4
      if n > 0x10FFFF then valueError s!"character U+{natBase n 16} is not in range [U+0000; U+10ffff]"
      return chrN n))
  regS arrayT "fromunicode" "ustr, /" fun v a => do
    let x ← arr v
    let .str s := a[0]!.prim | typeError s!"fromunicode() argument must be str, not {← typeName a[0]!}"
    if x.tc != 'u' then valueError "fromunicode() may only be called on unicode type arrays"
    x.grow (s.foldl (fun b ch => b ++ writeNat (ordC ch) 4) .empty)
    return .none
  let copy (v : Value) : M Value := do let x ← arr v; mkArr arrayT x.tc (← cellBytes x.data)
  regS arrayT "__copy__" "" fun v _ => copy v
  regS arrayT "__deepcopy__" "memo, /" fun v _ => copy v
  regS arrayT "__add__" "other, /" fun v a => do
    if !(← isInstance a[0]! arrayT) then typeError s!"can only append array (not \"{← typeName a[0]!}\") to array"
    let x ← arr v; let y ← arr a[0]!
    if x.tc != y.tc then typeError "bad argument type for built-in operation"
    mkArr arrayT x.tc ((← x.bytes) ++ (← y.bytes))
  regS arrayT "__iadd__" "other, /" fun v a => do
    if !(← isInstance a[0]! arrayT) then typeError s!"can only extend array with array (not \"{← typeName a[0]!}\")"
    arrExtend (← arr v) a[0]!; return v
  let rep (b : ByteArray) (n : Int) : M ByteArray := do
    if n * b.size > 0x7FFFFFFFFFFF then outOfMemory
    return (Array.range n.toNat).foldl (fun (o : ByteArray) _ => o ++ b) .empty
  for n in ["__mul__", "__rmul__"] do
    regS arrayT n "value, /" fun v a => do
      let k ← index a[0]!
      let x ← arr v
      mkArr arrayT x.tc (← rep (← x.bytes) k)
  regS arrayT "__imul__" "value, /" fun v a => do
    let k ← index a[0]!
    let x ← arr v
    let b ← rep (← x.bytes) k
    if b.size != (← x.bytes).size then
      x.fixed
      (x.data.ref ByteArray).set b
    return v
  regStatic (iterT "_element_iterator") "__new__" fun _ _ => typeError "cannot create '_elementtree._element_iterator' instances"
  regStatic (iterT "arrayiterator") "__new__" fun _ _ => typeError "cannot create 'array.arrayiterator' instances"
  regS arrayT "__iter__" "" fun v _ => mkIter "arrayiterator" (.getitem v 0)
  for (n, op) in cmpOps do
    regS arrayT n "other, /" fun v a => do
      if !(← isInstance a[0]! arrayT) then return .notImpl
      richcmp op (.tuple (← (← arr v).items)) (.tuple (← (← arr a[0]!).items))
  regV arrayT "__hash__" .none
  regS arrayT "__repr__" "" fun v _ => do
    let x ← arr v
    let n ← shortName v
    if (← x.len) == 0 then return .str s!"{n}('{x.tc}')"
    let body ← if x.tc == 'u' then callMeth v "tounicode" #[] else mkList (← x.items)
    return .str s!"{n}('{x.tc}', {← reprV body})"
  regS arrayT "__reduce_ex__" "value, /" fun v a => do
    let x ← arr v
    let d := (← tryAttr v "__dict__").getD .none
    let tc := Value.str (String.singleton x.tc)
    if (← index a[0]!) < 3 then
      return .tuple #[typeOf v, .tuple #[tc, ← mkList (← x.items)], d]
    let some m ← tryAttr (← importModule "array") "_array_reconstructor" | return .none
    return .tuple #[m, .tuple #[typeOf v, tc, .int (machFmt x.tc), .bytes (← cellBytes x.data)], d]
  regClass arrayT "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  regS arrayT "__sizeof__" "" fun v _ => do return .int ((← sizesOf (typeOf v)).1 + (← (← arr v).bytes).size : Nat)
  nativeExec.modify (·.insert "array" (discard <| do callMeth (← getattr (← importModule "collections.abc") "MutableSequence") "register" #[arrayT]))
  defMod "array" do
    return [("array", arrayT), ("ArrayType", arrayT), ("typecodes", .str "bBuhHiIlLqQfd"),
      ← fnS "array" "_array_reconstructor" "arraytype, typecode, mformat_code, items, /" fun a => do
        if !(a[0]! matches .cls _) then typeError s!"first argument must be a type object, not {← typeName a[0]!}"
        if !(← isSubclassRaw a[0]! arrayT) then typeError s!"{← clsName a[0]!} is not a subtype of array.array"
        let c ← match a[1]!.prim with | .str s => if s.length == 1 then pure s.front else typeError "_array_reconstructor() argument 2 must be a unicode character, not str" | _ => typeError s!"_array_reconstructor() argument 2 must be a unicode character, not {← typeName a[1]!}"
        if !("bBuhHiIlLqQfd".any (fun (x : Char) => x == c)) then valueError "second argument must be a valid type code"
        let k ← index a[2]!
        if k < 0 || k > 21 then valueError "third argument must be a valid machine format code."
        let .bytes b := a[3]!.prim | typeError s!"fourth argument should be bytes, not {← typeName a[3]!}"
        if k == machFmt c then
          if b.size % arrSize c != 0 then valueError "bytes length not a multiple of item size"
          let r ← call a[0]! #[a[1]!]
          (← arr r).grow b
          return r
        let k := k.toNat
        let big := k % 2 == 1
        let (n, sg) := if k < 2 then (1, k == 1) else if k < 6 then (2, k ≥ 4) else if k < 10 then (4, k ≥ 8) else if k < 14 then (8, k ≥ 12) else if k < 16 then (4, false) else if k < 18 then (8, false) else if k < 20 then (2, false) else (4, false)
        let big := if k < 2 then false else big
        if b.size % n != 0 then valueError "bytes length not a multiple of item size"
        let xs ← if k ≥ 18 then do
            let (s, _, _) ← if k < 20 then decUtf16 b "strict" (if big then 1 else -1) true else decUtf32 b "strict" (if big then 1 else -1) true
            pure ((String.chars! s).map fun ch => Value.str (String.singleton ch))
          else pure <| (Array.range (b.size / n)).map fun (i : Nat) =>
            if k ≥ 14 then (unpackItem (if n == 4 then 'f' else 'd') b (i * n) n big).getD .none
            else if sg then .int (readInt b (i * n) n big) else .int (readNat b (i * n) n big)
        call a[0]! #[a[1]!, ← mkList xs]]

initialize initStruct
initialize initArray

end LeanPython.VM
