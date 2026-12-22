/- `_bz2`. -/
import LeanPython.VM.Mod
import LeanPython.VM.Memview
import LeanPython.VM.Bz2
set_option autoImplicit false

namespace LeanPython.VM.Bz2Mod
open Bz2

structure Comp where
  e : Enc
  flushed : Bool := false
  deriving Inhabited
structure Deco where
  d : Dec := {}
  unused : ByteArray := .empty
  eof : Bool := false
  needsInput : Bool := true
  broken : Bool := false
  deriving Inhabited

initialize do
  let cT ← mkCls "_bz2" "BZ2Compressor" (final := true)
  let dT ← mkCls "_bz2" "BZ2Decompressor" (final := true)
  let buf (v : Value) : M ByteArray := do (← needBuf v).bytes
  let take (c : Cell Comp) (flushed : Bool) (f : Enc → Enc) : BaseIO Value := do
    let e := f (← c.modifyGet fun s => (s, default)).e
    c.set { e := { e with w := { e.w with out := .empty } }, flushed }
    return .bytes e.w.out
  regNew cT "compresslevel=9, /" fun c a => do
    let l ← if a[0]! matches .unbound then pure 9 else cInt a[0]!
    if l < 1 || l > 9 then valueError "compresslevel must be between 1 and 9"
    mkInst c ({ e := { level := l.toNat } } : Comp)
  regS cT "compress" "data, /" fun v a => do
    let b ← buf a[0]!
    let c ← payload Comp v
    if (← c.get).flushed then valueError "Compressor has been flushed"
    take c false (·.add b)
  regS cT "flush" "" fun v _ => do
    let c ← payload Comp v
    if (← c.get).flushed then valueError "Repeated call to flush()"
    take c true (·.finish)
  regNew dT "" fun c _ => mkInst c ({} : Deco)
  regS dT "decompress" "data, max_length=-1" fun v a => do
    let b ← buf a[0]!
    let max ← if a[1]! matches .unbound then pure (-1) else ssize a[1]!
    let c ← payload Deco v
    if (← c.get).eof then raise "EOFError" "End of stream already reached"
    if (← c.get).broken then valueError "Decompressor is unusable after a previous error"
    let s ← c.modifyGet fun s => (s, default)
    let d := s.d
    let k := d.pos / 8
    let d := { d with buf := if d.buf.isEmpty then b else (if k == 0 then d.buf else d.buf.extract k d.buf.size) ++ b, pos := d.pos - k * 8 }
    let want := if max < 0 then 2 ^ 62 else max.toNat
    let (d, st) := d.step want
    if st == .bad then
      c.set { broken := true, needsInput := false }
      raise "OSError" "Invalid data stream"
    let have_ := d.out.size - d.outPos
    let n := min have_ want
    let out := if n == d.out.size then d.out else d.out.extract d.outPos (d.outPos + n)
    let used := (d.pos + 7) / 8
    if st == .finished && n == have_ then
      c.set { eof := true, needsInput := false, unused := d.buf.extract used d.buf.size }
    else
      -- when the output stops at the limit, input may remain
      let needsInput := have_ < want || used ≥ d.buf.size
      c.set { s with d := if n == have_ then { d with out := .empty, outPos := 0 } else { d with outPos := d.outPos + n }, needsInput }
    return .bytes out
  regGet dT "unused_data" (fun v => return .bytes (← (← payload Deco v).get).unused) (member := true)
  regGet dT "eof" (fun v => return .bool (← (← payload Deco v).get).eof) (member := true)
  regGet dT "needs_input" (fun v => return .bool (← (← payload Deco v).get).needsInput) (member := true)
  defMod "_bz2" do return [("BZ2Compressor", cT), ("BZ2Decompressor", dT)]

end LeanPython.VM.Bz2Mod
