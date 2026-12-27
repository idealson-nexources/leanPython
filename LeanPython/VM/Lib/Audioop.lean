/- `audioop`: samples of 1 to 4 bytes, little-endian. -/
import LeanPython.VM.Mod
import LeanPython.VM.Memview
set_option autoImplicit false

namespace LeanPython.VM.Audio

initialize errorT : Value ← mkExcClass "error" "audioop" (excT "Exception")
def err {α : Type} (m : String) : M α := do throw (← call errorT #[mkText m])

def checkSize (w : Int) : M Nat := do if w < 1 || w > 4 then err "Size should be 1, 2, 3 or 4" else return w.toNat
def check (n : Nat) (w : Int) : M Nat := do
  let k ← checkSize w
  if n % k != 0 then err "not a whole number of frames"
  return k

/-- Sample at a byte offset. -/
@[inline] def get (b : ByteArray) (w i : Nat) : Int :=
  let u (k : Nat) : UInt32 := b[i + k]!.toUInt32
  let v : UInt32 := match w with
    | 1 => u 0 <<< 24
    | 2 => (u 0 <<< 16) ||| (u 1 <<< 24)
    | 3 => (u 0 <<< 8) ||| (u 1 <<< 16) ||| (u 2 <<< 24)
    | _ => u 0 ||| (u 1 <<< 8) ||| (u 2 <<< 16) ||| (u 3 <<< 24)
  v.toInt32.toInt >>> (32 - 8 * w)
@[inline] def put (b : ByteArray) (w : Nat) (v : Int) : ByteArray :=
  let n := (v % 4294967296).toNat
  let b := b.push n.toUInt8
  if w == 1 then b else
    let b := b.push (n >>> 8).toUInt8
    if w == 2 then b else
      let b := b.push (n >>> 16).toUInt8
      if w == 3 then b else b.push (n >>> 24).toUInt8
/-- The sample scaled to 32 bits, and back. -/
@[inline] def get32 (b : ByteArray) (w i : Nat) : Int := get b w i <<< (32 - 8 * w)
@[inline] def put32 (b : ByteArray) (w : Nat) (v : Int) : ByteArray := put b w (v >>> (32 - 8 * w))

@[specialize] partial def fold {β : Type} (b : ByteArray) (w : Nat) (f : β → Int → β) (acc : β) (i : Nat := 0) : β :=
  if i ≥ b.size then acc else fold b w f (f acc (get b w i)) (i + w)
@[specialize] def build (b : ByteArray) (w size : Nat) (f : ByteArray → Int → ByteArray) : ByteArray := fold b w f (.emptyWithCapacity size)

def top (w : Nat) : Int := (1 <<< (8 * w - 1) : Nat) - 1
def clamp (w : Nat) (v : Int) : Int := max (-top w - 1) (min (top w) v)
/-- A real number, rounded down, as a sample. -/
def bound (w : Nat) (v : Float) : Int :=
  let hi := Float.ofInt (top w)
  let lo := Float.ofInt (-top w - 1)
  (if v > hi then hi else if v < lo + 1.0 then lo else v).floor.toInt64.toInt

def segment (v : Int) (first : Nat) : Nat := ((List.range 8).find? fun i => v ≤ ((first <<< i) + (1 <<< i) - 1 : Nat)).getD 8
def toUlaw (v : Int) : UInt8 :=
  let mask : Nat := if v < 0 then 0x7F else 0xFF
  let v := min v.natAbs 32635 + 33
  let s := segment v 0x3F
  if s ≥ 8 then (0x7F ^^^ mask).toUInt8 else (((s <<< 4) ||| ((v >>> (s + 1)) &&& 0xF)) ^^^ mask).toUInt8
def toAlaw (v : Int) : UInt8 :=
  let mask : Nat := if v ≥ 0 then 0xD5 else 0x55
  let v := if v ≥ 0 then v.toNat else (-v - 1).toNat
  let s := segment v 0x1F
  if s ≥ 8 then (0x7F ^^^ mask).toUInt8 else (((s <<< 4) ||| ((v >>> (if s < 2 then 1 else s)) &&& 0xF)) ^^^ mask).toUInt8
def ofUlaw (b : UInt8) : Int :=
  let u := 255 - b.toNat
  let t : Int := (((u &&& 0xF) <<< 3) + 0x84) <<< ((u &&& 0x70) >>> 4)
  if u ≥ 128 then 0x84 - t else t - 0x84
def ofAlaw (b : UInt8) : Int :=
  let a := b.toNat ^^^ 0x55
  let s := (a &&& 0x70) >>> 4
  let t : Int := if s == 0 then ((a &&& 0xF) <<< 4) + 8 else (((a &&& 0xF) <<< 4) + 0x108) <<< (s - 1)
  if a ≥ 128 then t else -t

def indexTable : Array Int := #[-1, -1, -1, -1, 2, 4, 6, 8]
def steps : Array Int := #[7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 25, 28, 31, 34, 37, 41, 45, 50, 55, 60, 66, 73, 80, 88, 97, 107, 118, 130, 143, 157, 173,
  190, 209, 230, 253, 279, 307, 337, 371, 408, 449, 494, 544, 598, 658, 724, 796, 876, 963, 1060, 1166, 1282, 1411, 1552, 1707, 1878, 2066, 2272, 2499, 2749,
  3024, 3327, 3660, 4026, 4428, 4871, 5358, 5894, 6484, 7132, 7845, 8630, 9493, 10442, 11487, 12635, 13899, 15289, 16818, 18500, 20350, 22385, 24623, 27086,
  29794, 32767]
/-- One step of the predictor, from the four bits of a code. -/
def predict (val : Int) (idx delta : Nat) : Int × Nat :=
  let step := steps[idx]!
  let d := step >>> 3 + (if delta &&& 4 != 0 then step else 0) + (if delta &&& 2 != 0 then step >>> 1 else 0) + (if delta &&& 1 != 0 then step >>> 2 else 0)
  (clamp 2 (if delta &&& 8 != 0 then val - d else val + d), (max 0 (min 88 (idx + indexTable[delta &&& 7]!))).toNat)
def encode (val : Int) (idx : Nat) (x : Int) : Nat :=
  let step := steps[idx]!
  let d := (x - val).natAbs
  let (a, d) := if d ≥ step then (4, d - step) else (0, (d : Int))
  let s := step >>> 1
  let (b, d) := if d ≥ s then (2, d - s) else (0, d)
  (if x < val then 8 else 0) + a + b + (if d ≥ s >>> 1 then 1 else 0)
def adState (v : Value) (fn : String) : M (Int × Nat) := do
  match v with
  | .none => return (0, 0)
  | .tuple #[a, b] =>
    let a ← cInt a
    let b ← cInt b
    if a ≥ 0x8000 || a < -0x8000 || b < 0 || b > 88 then valueError "bad state"
    return (a, b.toNat)
  | .tuple _ => typeError s!"{fn}(): illegal state argument"
  | _ => typeError "state must be a tuple or None"

partial def sum2 (a b : ByteArray) (i j n : Nat) (s : Float) : Float :=
  if n == 0 then s else sum2 a b (i + 2) (j + 2) (n - 1) (s + Float.ofInt (get a 2 i) * Float.ofInt (get b 2 j))

/-- Differences between successive extreme values: their sum, how many, the largest. -/
def peaks (b : ByteArray) (w : Nat) : Float × Nat × Int := Id.run do
  let mut prev := get b w 0
  let mut down : Option Bool := none
  let mut ext : Option Int := none
  let mut sum := 0.0
  let mut n := 0
  let mut top : Int := 0
  for k in [1 : b.size / w] do
    let v := get b w (k * w)
    if v != prev then
      let d := decide (v < prev)
      if down == some (!d) then
        if let some e := ext then
          let x : Int := (prev - e).natAbs
          sum := sum + Float.ofInt x
          n := n + 1
          top := max top x
        ext := some prev
      prev := v
      down := some d
  return (sum, n, top)

def trunc32 (f : Float) : Int := f.toInt32.toInt
def ratecv (b : ByteArray) (w nc : Nat) (inr outr : Int) (wa wb : Int) (d : Int) (prev cur : Array Int) : ByteArray × Int × Array Int × Array Int := Id.run do
  let mut out := ByteArray.empty
  let mut d := d
  let mut prev := prev
  let mut cur := cur
  let fa := Float.ofInt wa
  let fb := Float.ofInt wb
  let fo := Float.ofInt outr
  let bpf := w * nc
  let mut i := 0
  repeat
    let mut ended := false
    while d < 0 do
      if i ≥ b.size then
        ended := true
        break
      for c in [0:nc] do
        prev := prev.set! c cur[c]!
        cur := cur.set! c (trunc32 ((fa * Float.ofInt (get32 b w (i + c * w)) + fb * Float.ofInt prev[c]!) / (fa + fb)))
      i := i + bpf
      d := d + outr
    if ended then break
    while d ≥ 0 do
      for c in [0:nc] do
        out := put32 out w (trunc32 ((Float.ofInt prev[c]! * Float.ofInt d + Float.ofInt cur[c]! * Float.ofInt (outr - d)) / fo))
      d := d - inr
  return (out, d, prev, cur)

initialize do
  let two (a : Array Value) : M (ByteArray × Nat) := do
    let b ← bytesArg a[0]!
    let w ← cInt a[1]!
    return (b, ← check b.size w)
  let f (name sig : String) (g : Array Value → M Value) := fnS "audioop" name sig g
  let int (v : Int) : M Value := return .int v
  let even (b : ByteArray) : M Unit := do if b.size % 2 != 0 then err "Strings should be even-sized"
  let mean (b : ByteArray) (w : Nat) (s : Float) : Float := s / (b.size / w).toFloat
  defMod "audioop" do
   issue "DeprecationWarning" "'audioop' is deprecated and slated for removal in Python 3.13"
   return [("error", errorT),
    ← f "getsample" "fragment, width, index, /" fun a => do
      let b ← bytesArg a[0]!
      let w ← cInt a[1]!
      let i ← ssize a[2]!
      let w ← check b.size w
      if i < 0 || i ≥ b.size / w then err "Index out of range"
      int (get b w (i.toNat * w)),
    ← f "max" "fragment, width, /" fun a => do let (b, w) ← two a; int (fold b w (fun m v => max m v.natAbs) 0 : Nat),
    ← f "minmax" "fragment, width, /" fun a => do
      let (b, w) ← two a
      let (lo, hi) := fold b w (fun (lo, hi) v => (min lo v, max hi v)) (0x7FFFFFFF, -0x80000000)
      return .tuple #[.int lo, .int hi],
    ← f "avg" "fragment, width, /" fun a => do
      let (b, w) ← two a
      int (if b.isEmpty then 0 else (mean b w (fold b w (fun s v => s + Float.ofInt v) 0.0)).floor.toInt64.toInt),
    ← f "rms" "fragment, width, /" fun a => do
      let (b, w) ← two a
      int (if b.isEmpty then 0 else (mean b w (fold b w (fun s v => let x := Float.ofInt v; s + x * x) 0.0)).sqrt.toUInt64.toNat),
    ← f "findfit" "fragment, reference, /" fun a => do
      let x ← bytesArg a[0]!
      let r ← bytesArg a[1]!
      even x; even r
      if x.size < r.size then err "First sample should be longer"
      let n := r.size / 2
      let rr := sum2 r r 0 0 n 0
      let mut xx := sum2 x x 0 0 n 0
      let score (xx xr : Float) : Float := (rr * xx - xr * xr) / xx
      let mut best := score xx (sum2 x r 0 0 n 0)
      let mut at' := 0
      for j in [1 : (x.size - r.size) / 2 + 1] do
        let out := Float.ofInt (get x 2 (2 * j - 2))
        let new := Float.ofInt (get x 2 (2 * (j + n) - 2))
        xx := xx + new * new - out * out
        let s := score xx (sum2 x r (2 * j) 0 n 0)
        if s < best then
          best := s
          at' := j
      return .tuple #[.int at', .float (sum2 x r (2 * at') 0 n 0 / rr)],
    ← f "findfactor" "fragment, reference, /" fun a => do
      let x ← bytesArg a[0]!
      let r ← bytesArg a[1]!
      even x; even r
      if x.size != r.size then err "Samples should be same size"
      return .float (sum2 x r 0 0 (r.size / 2) 0 / sum2 r r 0 0 (r.size / 2) 0),
    ← f "findmax" "fragment, length, /" fun a => do
      let x ← bytesArg a[0]!
      let n ← ssize a[1]!
      even x
      if n < 0 || x.size / 2 < n then err "Input sample should be longer"
      let n := n.toNat
      let mut s := sum2 x x 0 0 n 0
      let mut best := s
      let mut at' := 0
      for j in [1 : x.size / 2 - n + 1] do
        let out := Float.ofInt (get x 2 (2 * j - 2))
        let new := Float.ofInt (get x 2 (2 * (j + n) - 2))
        s := s + new * new - out * out
        if s > best then
          best := s
          at' := j
      int at',
    ← f "avgpp" "fragment, width, /" fun a => do
      let (b, w) ← two a
      if b.size ≤ w then return .int 0
      let (s, n, _) := peaks b w
      int (if n == 0 then 0 else (s / n.toFloat).toUInt32.toNat),
    ← f "maxpp" "fragment, width, /" fun a => do
      let (b, w) ← two a
      if b.size ≤ w then return .int 0
      int (peaks b w).2.2,
    ← f "cross" "fragment, width, /" fun a => do
      let (b, w) ← two a
      int (fold b w (fun (n, last) v => let s := some (decide (v < 0)); (if s == last then n else n + 1, s)) (((-1 : Int), none) : Int × Option Bool)).1,
    ← f "mul" "fragment, width, factor, /" fun a => do
      let k ← toFloat a[2]!
      let (b, w) ← two a
      return .bytes (build b w b.size fun o v => put o w (bound w (Float.ofInt v * k))),
    ← f "tomono" "fragment, width, lfactor, rfactor, /" fun a => do
      let l ← toFloat a[2]!
      let r ← toFloat a[3]!
      let (b, w) ← two a
      if b.size / w % 2 != 0 then err "not a whole number of frames"
      let mut o := ByteArray.emptyWithCapacity (b.size / 2)
      for i in [0 : b.size / w / 2] do o := put o w (bound w (Float.ofInt (get b w (2 * i * w)) * l + Float.ofInt (get b w ((2 * i + 1) * w)) * r))
      return .bytes o,
    ← f "tostereo" "fragment, width, lfactor, rfactor, /" fun a => do
      let l ← toFloat a[2]!
      let r ← toFloat a[3]!
      let (b, w) ← two a
      return .bytes (build b w (2 * b.size) fun o v => put (put o w (bound w (Float.ofInt v * l))) w (bound w (Float.ofInt v * r))),
    ← f "add" "fragment1, fragment2, width, /" fun a => do
      let x ← bytesArg a[0]!
      let y ← bytesArg a[1]!
      let w ← check x.size (← cInt a[2]!)
      if x.size != y.size then err "Lengths should be the same"
      let mut o := ByteArray.emptyWithCapacity x.size
      for i in [0 : x.size / w] do o := put o w (clamp w (get x w (i * w) + get y w (i * w)))
      return .bytes o,
    ← f "bias" "fragment, width, bias, /" fun a => do
      let k ← cInt a[2]!
      let (b, w) ← two a
      return .bytes (build b w b.size fun o v => put o w (v + k)),
    ← f "reverse" "fragment, width, /" fun a => do
      let (b, w) ← two a
      let mut o := ByteArray.emptyWithCapacity b.size
      for i in [1 : b.size / w + 1] do o := put o w (get b w (b.size - i * w))
      return .bytes o,
    ← f "byteswap" "fragment, width, /" fun a => do
      let (b, w) ← two a
      let mut o := ByteArray.emptyWithCapacity b.size
      for i in [0 : b.size] do o := o.push b[i / w * w + (w - 1 - i % w)]!
      return .bytes o,
    ← f "lin2lin" "fragment, width, newwidth, /" fun a => do
      let n ← cInt a[2]!
      let (b, w) ← two a
      let n ← checkSize n
      return .bytes (build b w (b.size / w * n) fun o v => put32 o n (v <<< (32 - 8 * w))),
    ← f "ratecv" "fragment, width, nchannels, inrate, outrate, state, weightA=1, weightB=0, /" fun a => do
      let b ← bytesArg a[0]!
      let w ← cInt a[1]!
      let nc ← cInt a[2]!
      let inr ← cInt a[3]!
      let outr ← cInt a[4]!
      let wa ← if a[6]! matches .unbound then pure 1 else cInt a[6]!
      let wb ← if a[7]! matches .unbound then pure 0 else cInt a[7]!
      let w ← checkSize w
      if nc < 1 then err "# of channels should be >= 1"
      if w * nc > 0x7FFFFFFF then raise "OverflowError" "width * nchannels too big for a C int"
      if wa < 1 || wb < 0 then err "weightA should be >= 1, weightB should be >= 0"
      let nc := nc.toNat
      if b.size % (w * nc) != 0 then err "not a whole number of frames"
      if inr ≤ 0 || outr ≤ 0 then err "sampling rate not > 0"
      let g : Int := Int.gcd inr outr
      let (inr, outr) := (inr / g, outr / g)
      let g : Int := Int.gcd wa wb
      let (wa, wb) := (wa / g, wb / g)
      let bad {α : Type} : M α := typeError "ratecv(): illegal state argument"
      let (d, prev, cur) ← match a[5]! with
        | .none =>
          sizeOk (nc * 8)
          pure (-outr, Array.replicate nc (0 : Int), Array.replicate nc (0 : Int))
        | .tuple #[d, .tuple s] => do
          let d ← cInt d
          if s.size != nc then err "illegal state argument"
          let mut p := #[]
          let mut c := #[]
          for x in s do
            match x with
            | .tuple #[u, v] =>
              p := p.push (← cInt u)
              c := c.push (← cInt v)
            | _ => bad
          pure (d, p, c)
        | .tuple _ => bad
        | _ => typeError "state must be a tuple or None"
      let frames := b.size / (w * nc)
      if frames > 0 then
        let q := 1 + (frames - 1) / inr.toNat
        if outr.toNat * q * w * nc > 0x7FFFFFFFFFFFFFFF then raise "MemoryError" "not enough memory for output buffer"
      let (o, d, p, c) := ratecv b w nc inr outr wa wb d prev cur
      return .tuple #[.bytes o, .tuple #[.int d, .tuple ((p.zip c).map fun (u, v) => .tuple #[.int u, .int v])]],
    ← f "lin2ulaw" "fragment, width, /" fun a => do let (b, w) ← two a; return .bytes (build b w (b.size / w) fun o v => o.push (toUlaw ((v <<< (32 - 8 * w)) >>> 18))),
    ← f "lin2alaw" "fragment, width, /" fun a => do let (b, w) ← two a; return .bytes (build b w (b.size / w) fun o v => o.push (toAlaw ((v <<< (32 - 8 * w)) >>> 19))),
    ← f "ulaw2lin" "fragment, width, /" fun a => do
      let b ← bytesArg a[0]!
      let w ← checkSize (← cInt a[1]!)
      return .bytes (b.foldl (fun o x => put32 o w (ofUlaw x <<< 16)) .empty),
    ← f "alaw2lin" "fragment, width, /" fun a => do
      let b ← bytesArg a[0]!
      let w ← checkSize (← cInt a[1]!)
      return .bytes (b.foldl (fun o x => put32 o w (ofAlaw x <<< 16)) .empty),
    ← f "lin2adpcm" "fragment, width, state, /" fun a => do
      let (b, w) ← two a
      let (val, idx) ← adState a[2]! "lin2adpcm"
      let (o, val, idx, _) := fold b w (fun (o, val, idx, hi) v =>
        let d := encode val idx ((v <<< (32 - 8 * w)) >>> 16)
        let (val, idx) := predict val idx d
        match hi with
        | none => (o, val, idx, some d)
        | some h => (o.push (h * 16 + d).toUInt8, val, idx, none)) (ByteArray.empty, val, idx, (none : Option Nat))
      return .tuple #[.bytes o, .tuple #[.int val, .int idx]],
    ← f "adpcm2lin" "fragment, width, state, /" fun a => do
      let b ← bytesArg a[0]!
      let w ← checkSize (← cInt a[1]!)
      let (val, idx) ← adState a[2]! "adpcm2lin"
      let one := fun (s : ByteArray × Int × Nat) (d : Nat) =>
        let (val, idx) := predict s.2.1 s.2.2 d
        (put32 s.1 w (val <<< 16), val, idx)
      let (o, val, idx) := b.foldl (fun s x => one (one s (x.toNat / 16)) (x.toNat % 16)) (ByteArray.empty, val, idx)
      return .tuple #[.bytes o, .tuple #[.int val, .int idx]]]

end LeanPython.VM.Audio
