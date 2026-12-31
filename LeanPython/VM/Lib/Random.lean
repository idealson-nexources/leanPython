/- `_random` (Mersenne Twister) and `binascii`. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Mod
import LeanPython.VM.Ffi
import LeanPython.VM.Lib.Posix
set_option autoImplicit false

namespace LeanPython.VM.RandomMod

structure Twister where
  s : Array UInt32
  i : Nat
  deriving Inhabited

def init1 (s : UInt32) : Array UInt32 := Id.run do
  let mut a := #[s]
  let mut x := s
  for i in [1:624] do
    x := (1812433253 : UInt32) * (x ^^^ (x >>> 30)) + i.toUInt32
    a := a.push x
  return a

def initBy (key : Array UInt32) : Twister := Id.run do
  let mut m := init1 19650218
  let mut i := 1
  let mut j := 0
  for _ in [0:max 624 key.size] do
    let p := m[i - 1]!
    m := m.set! i ((m[i]! ^^^ ((p ^^^ (p >>> 30)) * 1664525)) + key[j]! + j.toUInt32)
    i := i + 1
    j := j + 1
    if i ≥ 624 then m := m.set! 0 m[623]!; i := 1
    if j ≥ key.size then j := 0
  for _ in [0:623] do
    let p := m[i - 1]!
    m := m.set! i ((m[i]! ^^^ ((p ^^^ (p >>> 30)) * 1566083941)) - i.toUInt32)
    i := i + 1
    if i ≥ 624 then m := m.set! 0 m[623]!; i := 1
  return ⟨m.set! 0 0x80000000, 624⟩

def refill (m : Array UInt32) : Array UInt32 := Id.run do
  let mut m := m
  for k in [0:624] do
    let y := (m[k]! &&& 0x80000000) ||| (m[(k + 1) % 624]! &&& 0x7FFFFFFF)
    m := m.set! k (m[(k + 397) % 624]! ^^^ (y >>> 1) ^^^ (if y &&& 1 == 1 then 0x9908B0DF else 0))
  return m

def next (t : Cell Twister) : BaseIO UInt32 := do
  if (← t.get).i ≥ 624 then t.modify fun t => ⟨refill t.s, 0⟩
  let ⟨s, i⟩ ← t.get
  let y := s[i]!
  t.modify fun t => ⟨t.s, i + 1⟩
  let y := y ^^^ (y >>> 11)
  let y := y ^^^ ((y <<< 7) &&& 0x9D2C5680)
  let y := y ^^^ ((y <<< 15) &&& 0xEFC60000)
  return y ^^^ (y >>> 18)

def words (n : Nat) : Array UInt32 := Id.run do
  let mut n := n
  let mut a := #[n.toUInt32]
  n := n >>> 32
  while n > 0 do
    a := a.push n.toUInt32
    n := n >>> 32
  return a

def seed (arg : Value) : M Twister := do
  match arg with
  | .unbound | .none =>
    let b ← io (IO.getRandomBytes 2496)
    return initBy ((Array.range 624).map fun i => (Ffi.u32 b (4 * i)).toUInt32)
  | _ => match arg.prim with
    | .int n => return initBy (words n.natAbs)
    | .bool b => return initBy (words (if b then 1 else 0))
    | _ => return initBy (words (← hashV arg).toNat)

initialize randomT : Value ← mkCls "_random" "Random"

initialize do
  let st (v : Value) : M (Cell Twister) := payload Twister v
  regStatic randomT "__new__" fun a _ => do
    -- the arguments are those of `__init__`
    mkInst a[0]! ({ s := Array.replicate 624 0, i := 0 } : Twister)
  reg randomT "__init__" fun a kw => do
    if !kw.isEmpty then if !(← otherInit (typeOf a[0]!) randomT) then typeError "Random() takes no keyword arguments"
    if a.size > 2 then typeError "Random() requires 0 or 1 argument"
    (← st a[0]!).set (← seed (a[1]?.getD .none))
    return .none
  regS randomT "random" "" fun v _ => do
    let t ← st v
    let a ← next t
    let b ← next t
    return .float (((a >>> 5).toUInt64.toFloat * 67108864.0 + (b >>> 6).toUInt64.toFloat) * (1.0 / 9007199254740992.0))
  regS randomT "seed" "n=None, /" fun v a => do
    let t ← seed a[0]!
    (← st v).set t
    return .none
  regS randomT "getstate" "" fun v _ => do
    let t ← (← st v).get
    return .tuple ((t.s.map fun x => .int x.toNat).push (.int t.i))
  regS randomT "setstate" "state, /" fun v a => do
    let .tuple xs := a[0]!.prim | typeError "state vector must be a tuple"
    if xs.size != 625 then valueError "state vector is the wrong size"
    let ns ← xs.mapM fun x => do
      let .int n := x.prim | typeError "an integer is required"
      return n
    for n in ns.extract 0 624 do
      if n < 0 then raise "OverflowError" "can't convert negative value to unsigned int"
      if n ≥ 2 ^ 64 then raise "OverflowError" "Python int too large to convert to C unsigned long"
    let i := ns[624]!
    if i.natAbs ≥ 2 ^ 63 then raise "OverflowError" "Python int too large to convert to C long"
    if i < 0 || i > 624 then valueError "invalid state"
    (← st v).set ⟨(ns.extract 0 624).map fun n => n.toNat.toUInt32, i.toNat⟩
    return .none
  regS randomT "getrandbits" "k, /" fun v a => do
    let k ← index a[0]!
    if k > 0x7FFFFFFF || k < -0x80000000 then raise "OverflowError" "Python int too large to convert to C int"
    if k < 0 then valueError "number of bits must be non-negative"
    if k == 0 then return .int 0
    let t ← st v
    let k := k.toNat
    if k ≤ 32 then return .int ((← next t).toNat >>> (32 - k))
    let mut r : Nat := 0
    let n := (k - 1) / 32 + 1
    -- built from bytes, to stay linear
    let mut b := ByteArray.emptyWithCapacity (4 * n)
    for i in [0:n] do
      let x ← next t
      let left := k - 32 * i
      let x := if left < 32 then x >>> (32 - left).toUInt32 else x
      for s in [0, 8, 16, 24] do b := b.push (x >>> s.toUInt32).toUInt8
    r := readNat b 0 b.size
    return .int r
  defMod "_random" do return [("Random", randomT)]

-- ============================================================
-- binascii
-- ============================================================

initialize errorT : Value ← mkExcClass "Error" "binascii" (excT "ValueError")
initialize incompleteT : Value ← mkExcClass "Incomplete" "binascii" (excT "Exception")
def err {α : Type} (m : String) : M α := do throw (← call errorT #[mkText m])

def ascii (v : Value) : M ByteArray := do
  match v.prim with
  | .str s | .wide s =>
    if s.any fun (c : Char) => c.toNat > 127 then valueError "string argument should contain only ASCII characters"
    return s.toUTF8
  | _ => match ← bytesPlain? v with
    | some b => return b
    | none => typeError s!"argument should be bytes, buffer or ASCII string, not '{← typeName v}'"

def alphabet : ByteArray := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
def back64 : ByteArray := Id.run do
  let mut t := ByteArray.mk (Array.replicate 256 255)
  for i in [0:64] do t := t.set! (alphabet[i]!).toNat i.toUInt8
  return t

def toB64 (b : ByteArray) (nl : Bool) : ByteArray := Id.run do
  let mut o := ByteArray.emptyWithCapacity (b.size / 3 * 4 + 5)
  let n := b.size / 3
  for i in [0:n] do
    let x := ((b[3 * i]!).toUInt32 <<< 16) ||| ((b[3 * i + 1]!).toUInt32 <<< 8) ||| (b[3 * i + 2]!).toUInt32
    o := (((o.push alphabet[(x >>> 18).toNat]!).push alphabet[((x >>> 12) &&& 63).toNat]!).push alphabet[((x >>> 6) &&& 63).toNat]!).push alphabet[(x &&& 63).toNat]!
  if b.size % 3 == 1 then
    let x := (b[3 * n]!).toNat
    o := (((o.push alphabet[x >>> 2]!).push alphabet[(x &&& 3) <<< 4]!).push 61).push 61
  if b.size % 3 == 2 then
    let x := (b[3 * n]!).toNat * 256 + (b[3 * n + 1]!).toNat
    o := (((o.push alphabet[x >>> 10]!).push alphabet[(x >>> 4) &&& 63]!).push alphabet[(x &&& 15) <<< 2]!).push 61
  return if nl then o.push 10 else o

def ofB64 (b : ByteArray) (strict : Bool) : M ByteArray := do
  if strict && b.size > 0 && b[0]! == 61 then err "Leading padding not allowed"
  sizeOk b.size
  let mut o := ByteArray.emptyWithCapacity (b.size / 4 * 3 + 3)
  let mut quad := 0
  let mut left : UInt8 := 0
  let mut pads := 0
  let mut padding := false
  for i in [0:b.size] do
    let c := b[i]!
    if c == 61 then
      padding := true
      if strict && quad == 0 then err "Excess padding not allowed"
      if quad ≥ 2 then
        pads := pads + 1
        if quad + pads ≥ 4 then
          if strict && i + 1 < b.size then err "Excess data after padding"
          return o
      continue
    let v := back64[c.toNat]!
    if v ≥ 64 then
      if strict then err "Only base64 data is allowed"
      continue
    if strict && padding then err "Discontinuous padding not allowed"
    pads := 0
    if quad == 0 then quad := 1; left := v
    else if quad == 1 then quad := 2; o := o.push ((left <<< 2) ||| (v >>> 4)); left := v &&& 15
    else if quad == 2 then quad := 3; o := o.push ((left <<< 4) ||| (v >>> 2)); left := v &&& 3
    else quad := 0; o := o.push ((left <<< 6) ||| v); left := 0
  if quad == 1 then err s!"Invalid base64-encoded string: number of data characters ({o.size / 3 * 4 + 1}) cannot be 1 more than a multiple of 4"
  if quad != 0 then err "Incorrect padding"
  return o

def ofUU (b : ByteArray) : M ByteArray := do
  if b.isEmpty then return ByteArray.empty
  let n := ((b[0]! - 32) &&& 63).toNat
  let mut o := ByteArray.emptyWithCapacity n
  let mut i := 1
  let mut left : Nat := 0
  let mut bits := 0
  while o.size < n do
    let mut c := if i < b.size then b[i]! else 0
    if c == 10 || c == 13 || i ≥ b.size then c := 0
    else
      if c < 32 || c > 96 then err "Illegal char"
      c := (c - 32) &&& 63
    left := (left <<< 6) ||| c.toNat
    bits := bits + 6
    if bits ≥ 8 then
      bits := bits - 8
      o := o.push (left >>> bits).toUInt8
      left := left &&& ((1 <<< bits) - 1)
    i := i + 1
  for j in [i:b.size] do
    let c := b[j]!
    if c != 32 && c != 96 && c != 10 && c != 13 then err "Trailing garbage"
  return o

def toUU (b : ByteArray) (tick : Bool) : M ByteArray := do
  if b.size > 45 then err "At most 45 bytes at once"
  let ch (x : Nat) : UInt8 := if tick && x == 0 then 96 else (x + 32).toUInt8
  let mut o := ByteArray.empty.push (ch b.size)
  let mut left : Nat := 0
  let mut bits := 0
  let mut i := 0
  while i < b.size || bits != 0 do
    left := (left <<< 8) ||| (if i < b.size then (b[i]!).toNat else 0)
    bits := bits + 8
    while bits ≥ 6 do
      o := o.push (ch ((left >>> (bits - 6)) &&& 63))
      bits := bits - 6
      left := left &&& ((1 <<< bits) - 1)
    i := i + 1
  return o.push 10

def hexB (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48) else if 65 ≤ b && b ≤ 70 then some (b - 55) else if 97 ≤ b && b ≤ 102 then some (b - 87) else none

def ofQP (b : ByteArray) (header : Bool) : ByteArray := Id.run do
  let mut o := ByteArray.empty
  let mut i := 0
  while i < b.size do
    let c := b[i]!
    if c == 61 then
      i := i + 1
      if i ≥ b.size then break
      let d := b[i]!
      if d == 10 || d == 13 then
        if d != 10 then while i < b.size && b[i]! != 10 do i := i + 1
        if i < b.size then i := i + 1
      else if d == 61 then o := o.push 61; i := i + 1
      else match hexB d, (if i + 1 < b.size then hexB b[i + 1]! else none) with
        | some x, some y => o := o.push (x * 16 + y); i := i + 2
        | _, _ => o := o.push 61
    else if header && c == 95 then o := o.push 32; i := i + 1
    else o := o.push c; i := i + 1
  return o

def toQP (b : ByteArray) (quotetabs istext header : Bool) : ByteArray := Id.run do
  let nl := (List.range b.size).find? fun i => b[i]! == 10
  let crlf := match nl with | some i => i > 0 && b[i - 1]! == 13 | none => false
  let digit (x : UInt8) : UInt8 := if x < 10 then x + 48 else x + 55
  let mut o := ByteArray.empty
  let mut line := 0
  let mut i := 0
  while i < b.size do
    let c := b[i]!
    let more := i + 1 < b.size
    let d := if more then b[i + 1]! else 0
    if c > 126 || c == 61 || (header && c == 95) || (c == 46 && line == 0 && (!more || d == 10 || d == 13 || d == 0))
        || (!istext && (c == 13 || c == 10)) || ((c == 9 || c == 32) && !more)
        || (c < 33 && c != 13 && c != 10 && (quotetabs || (c != 9 && c != 32))) then
      if line + 3 ≥ 76 then
        o := o.push 61
        if crlf then o := o.push 13
        o := o.push 10
        line := 0
      o := ((o.push 61).push (digit (c >>> 4))).push (digit (c &&& 15))
      i := i + 1
      line := line + 3
    else if istext && (c == 10 || (more && c == 13 && d == 10)) then
      line := 0
      if o.size > 0 && (o[o.size - 1]! == 32 || o[o.size - 1]! == 9) then
        let e := o[o.size - 1]!
        o := ((o.set! (o.size - 1) 61).push (digit (e >>> 4))).push (digit (e &&& 15))
      if crlf then o := o.push 13
      o := o.push 10
      i := if c == 13 then i + 2 else i + 1
    else
      if more && d != 10 && line + 1 ≥ 76 then
        o := o.push 61
        if crlf then o := o.push 13
        o := o.push 10
        line := 0
      line := line + 1
      if header && c == 32 then o := o.push 95 else o := o.push c
      i := i + 1
  return o

def crcTab : Array UInt32 := (Array.range 256).map fun n =>
  (List.range 8).foldl (fun (c : UInt32) _ => if c &&& 1 == 1 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1) n.toUInt32
def crc32 (b : ByteArray) (v : UInt32) : UInt32 :=
  b.foldl (fun (c : UInt32) x => crcTab[((c ^^^ x.toUInt32) &&& 255).toNat]! ^^^ (c >>> 8)) (v ^^^ 0xFFFFFFFF) ^^^ 0xFFFFFFFF
def hqxTab : Array UInt32 := (Array.range 256).map fun n =>
  (List.range 8).foldl (fun (c : UInt32) _ => (if c &&& 0x8000 != 0 then (c <<< 1) ^^^ 0x1021 else c <<< 1) &&& 0xFFFF) ((n * 256).toUInt32)

def flag (v : Value) (d : Bool) : M Bool := if v matches .unbound then return d else truthy v
def mask32 (v : Value) (d : Nat := 0) : M UInt32 := do
  if v matches .unbound then return d.toUInt32
  return (← index v).toInt64.toUInt64.toUInt32

initialize do
  let hexlify (n : String) := fnS "binascii" n "data, sep=, bytes_per_sep=1" fun a => do
    let b ← bytesArg a[0]!
    sizeOk b.size (if a[1]! matches .unbound then 6 else 18)
    if a[1]! matches .unbound then return .bytes (hexStr b).toUTF8
    let r ← call (← getattr (.bytes b) "hex") (if a[2]! matches .unbound then #[a[1]!] else #[a[1]!, a[2]!])
    return .bytes (← strV r).toUTF8
  let unhexlify (n : String) := fnS "binascii" n "hexstr, /" fun a => do
    let b ← ascii a[0]!
    if b.size % 2 != 0 then err "Odd-length string"
    let mut o := ByteArray.emptyWithCapacity (b.size / 2)
    for i in [0:b.size / 2] do
      match hexB b[2 * i]!, hexB b[2 * i + 1]! with
      | some x, some y => o := o.push (x * 16 + y)
      | _, _ => err "Non-hexadecimal digit found"
    return .bytes o
  defMod "binascii" do return [("Error", errorT), ("Incomplete", incompleteT),
    ← hexlify "hexlify", ← hexlify "b2a_hex", ← unhexlify "unhexlify", ← unhexlify "a2b_hex",
    ← fnS "binascii" "a2b_base64" "data, /, *, strict_mode=False" fun a => do let b ← ascii a[0]!; return .bytes (← ofB64 b (← flag a[1]! false)),
    ← fnS "binascii" "b2a_base64" "data, /, *, newline=True" fun a => do let b ← bytesArg a[0]!; sizeOk b.size 2; return .bytes (toB64 b (← flag a[1]! true)),
    ← fnS "binascii" "a2b_uu" "data, /" fun a => do return .bytes (← ofUU (← ascii a[0]!)),
    ← fnS "binascii" "b2a_uu" "data, /, *, backtick=False" fun a => do let b ← bytesArg a[0]!; return .bytes (← toUU b (← flag a[1]! false)),
    ← fnS "binascii" "a2b_qp" "data, header=False" fun a => do let b ← ascii a[0]!; return .bytes (ofQP b (← flag a[1]! false)),
    ← fnS "binascii" "b2a_qp" "data, quotetabs=False, istext=True, header=False" fun a => do
      let b ← bytesArg a[0]!
      let q ← flag a[1]! false
      let t ← flag a[2]! true
      return .bytes (toQP b q t (← flag a[3]! false)),
    ← fnS "binascii" "crc32" "data, crc=0, /" fun a => do let b ← bytesArg a[0]!; return .int (crc32 b (← mask32 a[1]!)).toNat,
    ← fnS "binascii" "crc_hqx" "data, crc, /" fun a => do
      let b ← bytesArg a[0]!
      let c ← mask32 a[1]!
      return .int (b.foldl (fun (c : UInt32) x => ((c * (256 : UInt32)) &&& (0xFF00 : UInt32)) ^^^ hqxTab[((c >>> 8) ^^^ x.toUInt32).toNat]!) (c &&& (0xFFFF : UInt32))).toNat]

end LeanPython.VM.RandomMod
