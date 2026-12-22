/- Native parts of the standard library; `Lib/*.py` builds the public modules on top. -/
import LeanPython.VM.Memview
import LeanPython.VM.NdArray
import LeanPython.VM.Zlib
import LeanPython.VM.Builtins
import LeanPython.VM.Hash
import LeanPython.VM.Regex
import Std.Time
set_option autoImplicit false

namespace LeanPython.VM

-- ============================================================
-- Operating system
-- ============================================================

def toolsMod : BaseIO Dict := do
  return Dict.ofStrs [
    ← nat "format_exception" 1 1 fun a => return .str (← formatExc a[0]!),
    ← nat "inflate" 2 2 fun a => do
      match Zlib.inflate (← bytesArg a[0]!) (← index a[1]!).toNat with
      | .ok (o, n) => return .tuple #[.bytes o, .int n]
      | .error .short => return .none
      | .error (.bad m) => return .str m,
    ← nat "deflate" 2 2 fun a => return .bytes (Zlib.deflate (← bytesArg a[0]!) (← index a[1]!).toNat),
    ← nat "adler32" 2 2 fun a => return .int (Zlib.adler32 (← bytesArg a[0]!) (← index a[1]!).toNat.toUInt32).toNat,
    ← nat "blake2" 4 4 fun a => return .bytes (Hash.blake2 (← truthy a[0]!) (← bytesArg a[1]!) (← bytesArg a[2]!) (← truthy a[3]!)),
    ← nat "romix" 3 3 fun a => return .bytes (Hash.roMix (← bytesArg a[0]!) (← index a[1]!).toNat (← index a[2]!).toNat),
    ← nat "np_scalar_op" 4 4 NdArray.scalarOp,
    ← nat "np_getitem" 1 1 NdArray.getitemM,
    ← nat "np_setitem" 1 1 NdArray.setitemM,
    ← nat "np_vector" 4 4 NdArray.vector,
    ← nat "np_take" 2 2 NdArray.take,
    ← nat "np_put" 3 3 NdArray.put,
    ← nat "np_matmul" 6 6 NdArray.matmul,
    ← nat "embedded_names" 0 0 fun _ => do
      return .tuple ((((← embedded.get).toList.map (·.1)) ++ (← natives.get).toList.map (·.1)).toArray.map .str),
    ← nat "digest" 3 3 fun a => do
      match Hash.digest (← strArg a[0]! "name") (← index a[1]!).toNat (← bytesArg a[2]!) with
      | some b => return .bytes b
      | none => valueError s!"unsupported hash type {← strV a[0]!}",
    ← nat "isidentifier" 1 1 fun a => return .bool (isIdentS (← strArg a[0]! "name"))]

initialize natives.modify fun m =>
  [("_tools", toolsMod)].foldl (fun m (k, v) => m.insert k v) m

end LeanPython.VM
