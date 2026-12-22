/- `_md5`, `_sha1`, `_sha2`, `_sha3`, `_blake2` and `_hashlib`. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Mod
import LeanPython.VM.Memview
import LeanPython.VM.Hash
set_option autoImplicit false

namespace LeanPython.VM.HashMod

/-- Digest size and block size. -/
def algs : List (String × Nat × Nat) :=
  [("md5", 16, 64), ("sha1", 20, 64), ("sha224", 28, 64), ("sha256", 32, 64), ("sha384", 48, 128), ("sha512", 64, 128),
   ("sha3_224", 28, 144), ("sha3_256", 32, 136), ("sha3_384", 48, 104), ("sha3_512", 64, 72), ("shake_128", 0, 168), ("shake_256", 0, 136)]

/-- A hash object: the text so far, hashed when a digest is asked for. -/
structure St where
  alg : String
  data : ByteArray := ByteArray.empty
  /-- BLAKE2: parameter block and last node flag. -/
  param : ByteArray := ByteArray.empty
  last : Bool := false
  deriving Inhabited

def St.digest (s : St) (n : Nat := 0) : ByteArray :=
  match s.alg with
  | "blake2b" => Hash.blake2 true s.param s.data s.last
  | "blake2s" => Hash.blake2 false s.param s.data s.last
  | a => (Hash.digest a n s.data).getD ByteArray.empty

def input (v : Value) : M ByteArray := do
  if v.prim matches .str _ then typeError "Strings must be encoded before hashing"
  let some m ← bufOf? v 0 | typeError "object supporting the buffer API required"
  if m.shape.size > 1 then raise "BufferError" "Buffer must be single dimension"
  m.bytes

def shakeLen (v : Value) : M Nat := do
  let n ← index v
  if n < 0 then valueError "value must be positive"
  if n ≥ 2 ^ 29 then valueError "length is too large"
  return n.toNat

/-- Methods shared by every hash class. -/
def common (t : Value) (name : St → String) : BaseIO Unit := do
  let st (v : Value) : M (Cell St) := payload St v
  let shake (s : St) : Bool := s.alg.startsWith "shake"
  regS t "update" "obj, /" fun v a => do
    let b ← input a[0]!
    (← st v).modify fun s => { s with data := s.data ++ b }
    return .none
  regS t "copy" "" fun v _ => do mkInst (typeOf v) (← (← st v).get)
  let sig (v : Value) : M St := do (← st v).get
  reg t "digest" fun a kw => do
    let s ← sig a[0]!
    if shake s then return .bytes (s.digest (← shakeLen (← bindSig "digest" "digest" (parseSig "length") (a.extract 1 a.size) kw)[0]!))
    if a.size > 1 || !kw.isEmpty then typeError s!"{← clsName t}.digest() takes no arguments ({a.size - 1} given)"
    return .bytes s.digest
  reg t "hexdigest" fun a kw => do
    let s ← sig a[0]!
    if shake s then return .str (hexStr (s.digest (← shakeLen (← bindSig "hexdigest" "hexdigest" (parseSig "length") (a.extract 1 a.size) kw)[0]!)))
    if a.size > 1 || !kw.isEmpty then typeError s!"{← clsName t}.hexdigest() takes no arguments ({a.size - 1} given)"
    return .str (hexStr s.digest)
  let size (s : St) : Nat × Nat := match algs.lookup s.alg with
    | some p => p
    | none => ((s.param.data[0]?.getD 0).toNat, if s.alg == "blake2b" then 128 else 64)
  regGet t "name" fun v => return .str (name (← sig v))
  regGet t "digest_size" fun v => return .int (size (← sig v)).1
  regGet t "block_size" fun v => return .int (size (← sig v)).2

def hidden (t : Value) (what : String) : BaseIO Unit := do
  regStatic t "__new__" fun _ _ => typeError s!"cannot create '{what}' instances"

initialize do
  for (m, l) in [("_md5", [("md5", "md5", "MD5Type")]), ("_sha1", [("sha1", "sha1", "SHA1Type")]),
                 ("_sha2", [("sha224", "SHA224Type", "SHA224Type"), ("sha256", "SHA256Type", "SHA256Type"), ("sha384", "SHA384Type", "SHA384Type"), ("sha512", "SHA512Type", "SHA512Type")])] do
    let mut out := #[]
    for (alg, cn, export_) in l do
      let t ← mkCls m cn (final := true)
      common t St.alg
      hidden t s!"{m}.{cn}"
      out := out.push (export_, t)
      out := out.push (← fnS m alg "string=b'', *, usedforsecurity=True" fun a => do
        mkInst t ({ alg, data := ← if a[0]! matches .unbound then pure ByteArray.empty else input a[0]! } : St))
    defMod m (return out.toList)
  let mut out := #[]
  for (alg, _, block) in algs.drop 6 do
    let t ← mkCls "_sha3" alg
    common t St.alg
    regNew t "data=b'', /, *, usedforsecurity=True" fun c a => do
      mkInst c ({ alg, data := ← if a[0]! matches .unbound then pure ByteArray.empty else input a[0]! } : St)
    regGet t "_rate_bits" fun _ => return .int (block * 8)
    regGet t "_capacity_bits" fun _ => return .int (1600 - block * 8)
    regGet t "_suffix" fun _ => return .bytes ⟨#[if alg.startsWith "shake" then 0x1F else 6]⟩
    out := out.push (alg, t)
  defMod "_sha3" (return out.toList ++ [("implementation", .str "generic 64-bit optimized implementation in Lean")])

/-- An integer argument stored in `bytes` bytes. -/
def le (n bytes : Nat) : ByteArray := writeNat n bytes

initialize do
  let mut out := #[]
  for (alg, w) in [("blake2b", 64), ("blake2s", 32)] do
    let t ← mkCls "_blake2" alg
    common t St.alg
    regNew t (s!"data=b'', /, *, digest_size={w}, key=b'', salt=b'', person=b'', fanout=1, depth=1, leaf_size=0, node_offset=0, node_depth=0, inner_size=0, "
        ++ "last_node=False, usedforsecurity=True") fun c a => do
      let opt (i : Nat) (d : Int) : M Int := if a[i]! matches .unbound then return d else index a[i]!
      let buf (i : Nat) : M ByteArray := if a[i]! matches .unbound then return ByteArray.empty else bytesArg a[i]!
      let size ← opt 1 w
      if size < 1 || size > w then valueError s!"digest_size must be between 1 and {w} bytes"
      let key ← buf 2
      let salt ← buf 3
      if salt.size > w / 4 then valueError s!"maximum salt length is {w / 4} bytes"
      let person ← buf 4
      if person.size > w / 4 then valueError s!"maximum person length is {w / 4} bytes"
      let fanout ← opt 5 1
      if fanout < 0 || fanout > 255 then valueError "fanout must be between 0 and 255"
      let dep ← opt 6 1
      if dep < 1 || dep > 255 then valueError "depth must be between 1 and 255"
      let leaf ← opt 7 0
      if leaf < 0 then raise "OverflowError" "can't convert negative value to unsigned int"
      if leaf > 0xFFFFFFFF then raise "OverflowError" "leaf_size is too large"
      let off ← opt 8 0
      if off < 0 then raise "OverflowError" "can't convert negative value to unsigned int"
      if off ≥ (if w == 64 then 2 ^ 64 else 2 ^ 48) then raise "OverflowError" (if w == 64 then "int too big to convert" else "node_offset is too large")
      let nd ← opt 9 0
      if nd < 0 || nd > 255 then valueError "node_depth must be between 0 and 255"
      let inner ← opt 10 0
      if inner < 0 || inner > w then valueError s!"inner_size must be between 0 and is {w}"
      if key.size > w then valueError s!"maximum key length is {w} bytes"
      let pad (b : ByteArray) (n : Nat) : ByteArray := b ++ ⟨Array.replicate (n - b.size) 0⟩
      let param := ⟨#[size.toNat.toUInt8, key.size.toUInt8, fanout.toNat.toUInt8, dep.toNat.toUInt8]⟩ ++ le leaf.toNat 4 ++ le off.toNat (if w == 64 then 8 else 6)
        ++ ⟨#[nd.toNat.toUInt8, inner.toNat.toUInt8]⟩ ++ (if w == 64 then ⟨Array.replicate 14 0⟩ else ByteArray.empty) ++ pad salt (w / 4) ++ pad person (w / 4)
      let data ← if a[0]! matches .unbound then pure ByteArray.empty else input a[0]!
      mkInst c ({ alg, param, last := ← (if a[11]! matches .unbound then pure false else truthy a[11]!)
                  data := (if key.isEmpty then ByteArray.empty else pad key (2 * w)) ++ data } : St)
    regV t "SALT_SIZE" (.int (w / 4))
    regV t "PERSON_SIZE" (.int (w / 4))
    regV t "MAX_KEY_SIZE" (.int w)
    regV t "MAX_DIGEST_SIZE" (.int w)
    out := out.push (alg, t)
  defMod "_blake2" (return out.toList)

-- ============================================================
-- _hashlib
-- ============================================================

initialize hashT : Value ← mkCls "_hashlib" "HASH"
initialize xofT : Value ← mkCls "_hashlib" "HASHXOF" hashT
initialize hmacT : Value ← mkCls "_hashlib" "HMAC"
initialize unsupT : Value ← mkExcClass "UnsupportedDigestmodError" "_hashlib" (excT "ValueError")

/-- Name used by OpenSSL → name used here. -/
def algOf (n : String) : Option String :=
  let n := n.toLower
  let m := n.replace "-" "_"
  let ns := algs.map (·.1) ++ ["blake2b", "blake2s"]
  if ns.contains n then some n else if ns.contains m then some m else
  match n with
  | "sha2-224" => some "sha224" | "sha2-256" => some "sha256" | "sha2-384" => some "sha384" | "sha2-512" => some "sha512"
  | "blake2b512" | "blake2b-512" => some "blake2b" | "blake2s256" | "blake2s-256" => some "blake2s"
  | "sha-1" => some "sha1" | "sha-224" => some "sha224" | "sha-256" => some "sha256" | "sha-384" => some "sha384" | "sha-512" => some "sha512"
  | _ => none

def fresh (alg : String) (data : ByteArray) : St :=
  let p (n : Nat) (len : Nat) : ByteArray := ⟨#[n.toUInt8, 0, 1, 1] ++ Array.replicate (len - 4) 0⟩
  { alg, data, param := if alg == "blake2b" then p 64 64 else if alg == "blake2s" then p 32 32 else ByteArray.empty }

structure Mac where
  alg : String
  key : ByteArray
  data : ByteArray
  deriving Inhabited

def blockOf (alg : String) : Nat := match algs.lookup alg with | some (_, b) => b | none => if alg == "blake2b" then 128 else 64
/-- Key of an HMAC, cut and padded to the block size. -/
def macKey (alg : String) (key : ByteArray) : ByteArray :=
  let k := if key.size > blockOf alg then (fresh alg key).digest else key
  k ++ ⟨Array.replicate (blockOf alg - k.size) 0⟩
def hmacK (alg : String) (k data : ByteArray) : ByteArray :=
  let x (c : UInt8) : ByteArray := ⟨k.data.map (· ^^^ c)⟩
  (fresh alg (x 0x5C ++ (fresh alg (x 0x36 ++ data)).digest)).digest
def Mac.digest (m : Mac) : ByteArray := hmacK m.alg (macKey m.alg m.key) m.data

def pbkdf2 (alg : String) (pw salt : ByteArray) (rounds len : Nat) : ByteArray := Id.run do
  let k := macKey alg pw
  let mut out := ByteArray.empty
  let mut i := 1
  while out.size < len do
    let mut u := hmacK alg k (salt ++ writeNat i 4 true)
    let mut t := u
    for _ in [1:rounds] do
      u := hmacK alg k u
      t := ⟨t.data.zipWith (· ^^^ ·) u.data⟩
    out := out ++ t
    i := i + 1
  return out.extract 0 len

/-- `digestmod` argument: a name, or a constructor of this module. -/
def modName (v : Value) : M String := do
  let n ← match v.prim with
    | .str s => pure s
    | _ => match v with
      | .bi n _ _ => if n.startsWith "openssl_" then pure (n.drop 8).toString else throw (← call unsupT #[.str s!"Unsupported digestmod {← reprV v}"])
      | _ => throw (← call unsupT #[.str s!"Unsupported digestmod {← reprV v}"])
  match algOf n with
  | some a => return a
  | none => throw (← call unsupT #[.str s!"Unsupported digestmod {n}"])

def sslName (a : String) : String := if a == "blake2b" then "blake2b" else a

initialize do
  common hashT fun s => sslName s.alg
  hidden hashT "_hashlib.HASH"
  hidden xofT "_hashlib.HASHXOF"
  hidden hmacT "_hashlib.HMAC"
  reg hashT "__repr__" fun a _ => do
    let s ← (← payload St a[0]!).get
    return .str s!"<{s.alg} {← qualName (typeOf a[0]!)} object @ {addrText a[0]!}>"
  let mk (alg : String) (v : Value) : M Value := do
    mkInst (if alg.startsWith "shake" then xofT else hashT) (fresh alg (← if v matches .unbound then pure ByteArray.empty else input v))
  let mc (v : Value) : M (Cell Mac) := payload Mac v
  regS hmacT "update" "msg" fun v a => do
    let b ← input a[0]!
    (← mc v).modify fun m => { m with data := m.data ++ b }
    return .none
  regS hmacT "digest" "" fun v _ => return .bytes (← (← mc v).get).digest
  regS hmacT "hexdigest" "" fun v _ => return .str (hexStr (← (← mc v).get).digest)
  regS hmacT "copy" "" fun v _ => do mkInst hmacT (← (← mc v).get)
  regGet hmacT "digest_size" fun v => return .int (← (← mc v).get).digest.size
  regGet hmacT "block_size" fun v => return .int (blockOf (← (← mc v).get).alg)
  regGet hmacT "name" fun v => return .str ("hmac-" ++ (← (← mc v).get).alg)
  reg hmacT "__repr__" fun a _ => return .str s!"<{(← (← mc a[0]!).get).alg} HMAC object @ {addrText a[0]!}>"
  let names := algs.map (·.1) ++ ["blake2b", "blake2s"]
  let ctors ← names.mapM fun alg => fnS "_hashlib" ("openssl_" ++ alg) "string=b'', *, usedforsecurity=True" fun a => mk alg a[0]!
  let set ← mkCell (none : Option Value)
  let uint (v : Value) (what : String) : M Nat := do
    if v matches .unbound | .none then typeError what
    let n ← index v
    if n < 0 then raise "OverflowError" "can't convert negative value to unsigned int"
    return n.toNat
  let _ := set
  defMod "_hashlib" do return ctors ++ [("HASH", hashT), ("HASHXOF", xofT), ("HMAC", hmacT), ("UnsupportedDigestmodError", unsupT), ("_GIL_MINSIZE", .int 2048),
    ("openssl_md_meth_names", ← (do
      match ← (call fsetT #[.tuple (names.toArray.map .str)]).toBaseIO with | .ok v => return v | .error _ => return .tuple #[])),
    ← fnS "_hashlib" "new" "name, string=b'', *, usedforsecurity=True" fun a => do
      let .str n := a[0]!.prim | typeError "name must be a string"
      let some alg := algOf n | valueError s!"unsupported hash type {n}"
      mk alg a[1]!,
    ← fnS "_hashlib" "get_fips_mode" "" fun _ => return .int 0,
    ← fnS "_hashlib" "hmac_new" "key, msg=b'', digestmod=None" fun a => do
      let key ← bytesArg a[0]!
      if a[2]! matches .unbound | .none then typeError "Missing required parameter 'digestmod'."
      let alg ← modName a[2]!
      mkInst hmacT ({ alg, key, data := ← if a[1]! matches .unbound | .none then pure ByteArray.empty else input a[1]! } : Mac),
    ← fnS "_hashlib" "hmac_digest" "key, msg, digest" fun a => do
      let alg ← modName a[2]!
      let key ← bytesArg a[0]!
      return .bytes (hmacK alg (macKey alg key) (← bytesArg a[1]!)),
    ← fnS "_hashlib" "pbkdf2_hmac" "hash_name, password, salt, iterations, dklen=None" fun a => do
      let .str n := a[0]!.prim | typeError s!"pbkdf2_hmac() argument 'hash_name' must be str, not {← typeName a[0]!}"
      let some alg := algOf n | valueError s!"unsupported hash type {n}"
      let pw ← bytesArg a[1]!
      let salt ← bytesArg a[2]!
      let it ← index a[3]!
      if it < 1 then valueError "iteration value must be greater than 0."
      if it > 0x7FFFFFFF then raise "OverflowError" "iteration value is too great."
      let len ← if a[4]! matches .unbound | .none then pure ((fresh alg ByteArray.empty).digest.size : Int) else index a[4]!
      if len < 1 then valueError "key length must be greater than 0."
      if len > 0x7FFFFFFF then raise "OverflowError" "key length is too great."
      return .bytes (pbkdf2 alg pw salt it.toNat len.toNat),
    ← fnS "_hashlib" "scrypt" "password, *, salt=None, n=None, r=None, p=None, maxmem=0, dklen=64" fun a => do
      let pw ← bytesArg a[0]!
      if a[1]! matches .unbound | .none then typeError "salt is required"
      let salt ← bytesArg a[1]!
      let n ← uint a[2]! "n is required and must be an unsigned int"
      if n < 2 || n &&& (n - 1) != 0 then valueError "n must be a power of 2."
      let r ← uint a[3]! "r is required and must be an unsigned int"
      let p ← uint a[4]! "p is required and must be an unsigned int"
      let mm ← if a[5]! matches .unbound then pure 0 else index a[5]!
      if mm < 0 || mm > 0x7FFFFFFF then valueError "maxmem must be positive and smaller than 2147483647"
      let dk ← if a[6]! matches .unbound then pure 64 else index a[6]!
      if dk < 1 || dk > 0x7FFFFFFF then valueError "dklen must be greater than 0 and smaller than 2147483647"
      let limit := if mm == 0 then 0x2000000 else mm.toNat
      if r == 0 || p == 0 || r * p ≥ 2 ^ 30 || 128 * r * p + 32 * r * (n + 2) * 4 > limit then valueError "Invalid parameter combination for n, r, p, maxmem."
      let b := pbkdf2 "sha256" pw salt 1 (128 * r * p)
      let mixed := (List.range p).foldl (fun o i => o ++ Hash.roMix (b.extract (128 * r * i) (128 * r * (i + 1))) n r) ByteArray.empty
      return .bytes (pbkdf2 "sha256" pw mixed 1 dk.toNat),
    ← fnS "_hashlib" "compare_digest" "a, b, /" fun a => do
      call (← getattr (← importModule "_operator") "_compare_digest") a]

end LeanPython.VM.HashMod
