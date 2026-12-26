/- `zlib`. -/
import LeanPython.VM.Mod
import LeanPython.VM.Memview
import LeanPython.VM.Zlib
set_option autoImplicit false

namespace LeanPython.VM.ZlibMod
open Zlib

initialize errorT : Value ← mkExcClass "error" "zlib" (excT "Exception")
def zerr {α : Type} (code : Int) (what msg : String) : M α := do
  throw (← call errorT #[.str (s!"Error {code} {what}" ++ (if msg.isEmpty then "" else ": " ++ msg))])

def defaultMsg (code : Int) : String := if code == -2 then "inconsistent stream state" else if code == -5 then "incomplete or truncated stream" else if code == -3 then "invalid input data" else ""

/-- Container and window size of a `wbits` argument. -/
def wbitsOf (w : Int) (dec : Bool) : Option (Wrap × Nat) :=
  if dec && w == 0 then some (.zlib, 0)
  else if 8 ≤ w && w ≤ 15 then some (.zlib, w.toNat)
  else if -15 ≤ w && w ≤ -8 then some (.raw, w.natAbs)
  else if 24 ≤ w && w ≤ 31 then some (.gzip, w.toNat - 16)
  else if dec && w == 16 then some (.gzip, 0)
  else if dec && (w == 32 || (40 ≤ w && w ≤ 47)) then some (.auto, w.toNat - 32)
  else none

structure CS where
  d : Def
  deriving Inhabited

structure DS where
  s : Inf
  zdict : Option ByteArray := none
  unused : ByteArray := ByteArray.empty
  tail : ByteArray := ByteArray.empty
  eof : Bool := false
  needsInput : Bool := true
  /-- Flushed after the end: nothing can be done with it any more. -/
  ended : Bool := false
  deriving Inhabited

def mkDef (level wbits : Int) (method mem strategy : Int) (zdict : Option ByteArray) : M (Option Def) := do
  let some (wrap, wb) := wbitsOf wbits false | return none
  if level < -1 || level > 9 || method != 8 || mem < 1 || mem > 9 || strategy < 0 || strategy > 4 || (wb == 8 && wrap != .zlib) then return none
  let d : Def := { wrap, wbits := max wb 9, level := if level == -1 then 6 else level.toNat, strategy := strategy.toNat, check := if wrap == .gzip then 0 else 1 }
  match zdict with
  | some z =>
    if z.isEmpty then return some d
    return some { d with buf := z.extract (z.size - min z.size 32768) z.size, done := min z.size 32768, dict := if wrap == .zlib then some (adler32 z 1) else none }
  | none => return some d

def setDict (s : Inf) (z : ByteArray) : M Inf := do
  if s.phase matches .dict then
    if adler32 z 1 != s.dictId then zerr (-3) "while setting zdict" defaultMsg3
  return { s with out := s.out ++ z, taken := s.taken + z.size, phase := if s.phase matches .dict then .block else s.phase }
where defaultMsg3 := "invalid input data"

/-- Give input to a decoder; `max` bytes of output at most. The boolean tells that the stream ended. -/
partial def feed (c : Cell DS) (data : ByteArray) (max : Option Nat) (what : String) (hadTail := false) : M ByteArray := do
  let d ← c.modifyGet fun d => (d, default)
  let s := d.s
  -- used input is dropped
  let k := s.pos / 8
  let s := { s with buf := (if k == 0 then s.buf else s.buf.extract k s.buf.size) ++ data, pos := s.pos % 8 }
  -- one more byte is asked for, so that the end of a stream is seen as soon as its last byte is out
  let go (s : Inf) : Inf × Stop := Zlib.run s ((max.getD (2 ^ 60)) + 1) (ahead := max.isSome)
  let mut (s, st) := go s
  if s.phase matches .dict then
    match d.zdict with
    | none =>
      c.set { d with s }
      zerr 2 what "need dictionary"
    | some z =>
      s ← (do try setDict s z catch e => c.set { d with s }; throw e)
      (s, st) := go s
  if let .bad m := st then
    c.set { d with s }
    zerr (-3) what m
  let e := match max with | some m => min (s.taken + m) s.out.size | none => s.out.size
  let out := s.out.extract s.taken e
  s := { s with taken := e }
  let mut d := { d with s, tail := ByteArray.empty }
  let used := (s.pos + 7) / 8
  if s.phase matches .done then
    if e == s.out.size then
      d := { d with eof := true }
    let rest := s.buf.extract used s.buf.size
    -- as CPython: what follows the end stays there too, if something was there
    d := { d with unused := d.unused ++ rest, tail := if hadTail then rest else .empty, s := { s with buf := ByteArray.empty, pos := 0 } }
  else if e < s.out.size || out.size == max.getD (2 ^ 60) then
    d := { d with tail := s.buf.extract used s.buf.size, needsInput := false }
  else d := { d with needsInput := true }
  c.set d
  return out

def wantPositive (v : Value) : M (Option Nat) := do
  let n ← match v with | .unbound | .none => pure 0 | v => ssize v
  if n < 0 then valueError "max_length must be non-negative"
  return if n == 0 then none else some n.toNat

initialize do
  let cT ← mkCls "zlib" "Compress" (final := true)
  let dT ← mkCls "zlib" "Decompress" (final := true)
  let zT ← mkCls "zlib" "_ZlibDecompressor" (final := true)
  for (t, n) in [(cT, "Compress"), (dT, "Decompress")] do
    regStatic t "__new__" fun _ _ => typeError s!"cannot create 'zlib.{n}' instances"
  let cs (v : Value) : M (Cell CS) := payload CS v
  let ds (v : Value) : M (Cell DS) := payload DS v
  let take (c : Cell CS) (f : Def → Def) : BaseIO Value := do
    let s ← c.modifyGet fun s => (s, default)
    let (b, d) := (f s.d).take
    c.set { d }
    return .bytes b
  regS cT "compress" "data, /" fun v a => do
    let b ← bytesArg a[0]!
    let c ← cs v
    if (← c.get).d.finished then zerr (-2) "while compressing data" (defaultMsg (-2))
    take c (·.add b)
  regS cT "flush" "mode=4, /" fun v a => do
    let m ← optInt a[0]! 4
    let c ← cs v
    if m == 0 then return .bytes ByteArray.empty
    if m < 0 || m > 5 || (← c.get).d.finished then zerr (-2) "while flushing" (defaultMsg (-2))
    take c (·.flush m.toNat)
  let copyC (v : Value) : M Value := do
    let s ← (← cs v).get
    if s.d.finished then valueError "Inconsistent stream state"
    mkInst cT s
  regS cT "copy" "" fun v _ => copyC v
  regS cT "__copy__" "" fun v _ => copyC v
  regS cT "__deepcopy__" "memo, /" fun v _ => copyC v
  regS dT "decompress" "data, /, max_length=0" fun v a => do
    let b ← bytesArg a[0]!
    let m ← wantPositive a[1]!
    let c ← ds v
    let d ← c.get
    if d.eof then
      let tail := if d.tail.isEmpty && !d.ended then d.tail else b
      if d.ended then
        c.set { d with tail }
        zerr (-2) "while decompressing data" (defaultMsg (-2))
      c.modify fun d => { d with unused := d.unused ++ b, tail }
      return .bytes ByteArray.empty
    let hadTail := !d.tail.isEmpty
    -- input left over is given again by the caller
    c.modify fun d => { d with s := { d.s with buf := if d.tail.isEmpty then d.s.buf else d.s.buf.extract 0 (d.s.buf.size - d.tail.size) }, tail := ByteArray.empty }
    return .bytes (← feed c b m "while decompressing data" hadTail)
  regS dT "flush" "length=16384, /" fun v a => do
    if (← ssize (dUnb a[0]! (.int 16384))) ≤ 0 then valueError "length must be greater than zero"
    let c ← ds v
    let d ← c.get
    if d.eof then
      if !d.ended then c.modify fun d => { d with unused := d.unused ++ d.tail, ended := true }
      return .bytes ByteArray.empty
    let out ← feed c ByteArray.empty none "while decompressing data" (!d.tail.isEmpty)
    c.modify fun d => { d with ended := d.ended || d.eof }
    return .bytes out
  let copyD (v : Value) : M Value := do
    let s ← (← ds v).get
    if s.ended then valueError "Inconsistent stream state"
    mkInst dT s
  regS dT "copy" "" fun v _ => copyD v
  regS dT "__copy__" "" fun v _ => copyD v
  regS dT "__deepcopy__" "memo, /" fun v _ => copyD v
  regGet dT "unused_data" fun v => return .bytes (← (← ds v).get).unused
  regGet dT "unconsumed_tail" fun v => return .bytes (← (← ds v).get).tail
  regGet dT "eof" fun v => return .bool (← (← ds v).get).eof
  let mkDec (w : Value) (z : Value) : M DS := do
    let some (wrap, wb) := wbitsOf (← optInt w 15) true | valueError "Invalid initialization option"
    let zd ← if z matches .unbound then pure none else do
      match ← bufOf? z with
      | some m => pure (some (← m.bytes))
      | none => typeError "zdict argument must support the buffer protocol"
    let s : Inf := { wrap, wbits := wb, check := if wrap == .gzip then 0 else 1 }
    let zd := if let some z := zd then (if z.isEmpty then none else some z) else none
    return { zdict := zd, s := ← match zd, wrap with | some z, .raw => setDict s z | _, _ => pure s }
  regNew zT "wbits=15, zdict=b''" fun c a => do mkInst c (← mkDec a[0]! a[1]!)
  regS zT "decompress" "data, max_length=-1" fun v a => do
    let b ← bytesArg a[0]!
    let m ← optInt a[1]! (-1)
    let c ← ds v
    if (← c.get).eof then raise "EOFError" "End of stream already reached"
    return .bytes (← feed c b (if m < 0 then none else some m.toNat) "while decompressing data")
  regGet zT "unused_data" fun v => return .bytes (← (← ds v).get).unused
  regGet zT "eof" fun v => return .bool (← (← ds v).get).eof
  regGet zT "needs_input" fun v => do let d ← (← ds v).get; return .bool (d.needsInput && !d.eof)
  let u32 (v : Value) (d : Nat) : M UInt32 := do
    if v matches .unbound then return d.toUInt32
    let n ← index v
    return (n % 4294967296).toNat.toUInt32
  defMod "zlib" do return [("error", errorT), ("_ZlibDecompressor", zT), ("ZLIB_VERSION", .str "1.3.1"), ("ZLIB_RUNTIME_VERSION", .str "1.3.1"), ("__version__", .str "1.0"),
    ← fnS "zlib" "adler32" "data, value=1, /" fun a => do return .int (adler32 (← bytesArg a[0]!) (← u32 a[1]! 1)).toNat,
    ← fnS "zlib" "crc32" "data, value=0, /" fun a => do return .int (crc32 (← bytesArg a[0]!) (← u32 a[1]! 0)).toNat,
    ← fnS "zlib" "compress" "data, /, level=-1, wbits=15" fun a => do
      let b ← bytesArg a[0]!
      let lv ← cInt (dUnb a[1]! (.int (-1)))
      if lv < -1 || lv > 9 then throw (← call errorT #[.str "Bad compression level"])
      let some d ← mkDef lv (← cInt (dUnb a[2]! (.int 15))) 8 8 0 none | zerr (-2) "while compressing data" (defaultMsg (-2))
      return .bytes (((d.add b).flush 4).take).1,
    ← fnS "zlib" "decompress" "data, /, wbits=15, bufsize=16384" fun a => do
      let b ← bytesArg a[0]!
      if (← ssize (dUnb a[2]! (.int 1))) ≤ 0 then valueError "bufsize must be greater than zero"
      let some (wrap, wb) := wbitsOf (← cInt (dUnb a[1]! (.int 15))) true | zerr (-2) "while preparing to decompress data" (defaultMsg (-2))
      let c ← mkCell ({ s := { wrap, wbits := wb, check := if wrap == .gzip then 0 else 1 } } : DS)
      let out ← feed c b none "while decompressing data"
      if !(← c.get).eof then zerr (-5) "while decompressing data" (defaultMsg (-5))
      return .bytes out,
    ← fnS "zlib" "compressobj" "level=-1, method=8, wbits=15, memLevel=8, strategy=0, zdict=None" fun a => do
      let g (i : Nat) (d : Int) : M Int := cInt (dUnb a[i]! (.int d))
      let zd ← if a[5]! matches .unbound | .none then pure none else some <$> bytesArg a[5]!
      let some d ← mkDef (← g 0 (-1)) (← g 2 15) (← g 1 8) (← g 3 8) (← g 4 0) zd | valueError "Invalid initialization option"
      mkInst cT ({ d } : CS),
    ← fnS "zlib" "decompressobj" "wbits=15, zdict=b''" fun a => do mkInst dT (← mkDec a[0]! a[1]!)]
    ++ [("DEFLATED", 8), ("DEF_BUF_SIZE", 16384), ("DEF_MEM_LEVEL", 8), ("MAX_WBITS", 15), ("Z_BEST_COMPRESSION", 9), ("Z_BEST_SPEED", 1), ("Z_BLOCK", 5),
      ("Z_DEFAULT_COMPRESSION", -1), ("Z_DEFAULT_STRATEGY", 0), ("Z_FILTERED", 1), ("Z_FINISH", 4), ("Z_FIXED", 4), ("Z_FULL_FLUSH", 3), ("Z_HUFFMAN_ONLY", 2),
      ("Z_NO_COMPRESSION", 0), ("Z_NO_FLUSH", 0), ("Z_PARTIAL_FLUSH", 1), ("Z_RLE", 3), ("Z_SYNC_FLUSH", 2), ("Z_TREES", 6)].map (fun ((n, v) : String × Int) => (n, Value.int v))

end LeanPython.VM.ZlibMod
