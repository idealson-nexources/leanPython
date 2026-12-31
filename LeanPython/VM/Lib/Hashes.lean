/- `_md5`, `_sha1`, `_sha2`, `_sha3`, `_blake2` and `_hashlib`. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Mod
import LeanPython.VM.Memview
import LeanPython.VM.Hash
import LeanPython.VM.Ffi
set_option autoImplicit false

namespace LeanPython.VM.HashMod

/-- Digest size and block size. -/
def algs : List (String × Nat × Nat) :=
  [("md5", 16, 64), ("sha1", 20, 64), ("sha224", 28, 64), ("sha256", 32, 64), ("sha384", 48, 128), ("sha512", 64, 128),
   ("sha3_224", 28, 144), ("sha3_256", 32, 136), ("sha3_384", 48, 104), ("sha3_512", 64, 72), ("shake_128", 0, 168), ("shake_256", 0, 136)]

/-- A hash object: its algorithm and the hash under way. -/
structure St where
  alg : String
  ctx : Hash.Ctx
  deriving Inhabited

def St.digest (s : St) (n : Nat := 0) : ByteArray := s.ctx.digest n
def fresh (alg : String) (data : ByteArray := ByteArray.empty) : St := { alg, ctx := ((Hash.init? alg).getD default).update data }

def input (v : Value) : M ByteArray := do
  if v.prim matches .str _ | .wide _ then typeError "Strings must be encoded before hashing"
  let some m ← bufOf? v 0 | typeError "object supporting the buffer API required"
  m.bytes

def shakeLen (v : Value) : M Nat := do
  let n ← index v
  if n < 0 then valueError "value must be positive"
  if n ≥ 2 ^ 29 then valueError "length is too large"
  sizeOk n.toNat 6
  return n.toNat

/-- `digest` and `hexdigest`: `length` belongs to the classes of shake. -/
def digests (t : Value) : BaseIO Unit := do
  let sig (v : Value) : M St := do (← payload St v).get
  let shake (s : St) : Bool := s.alg.startsWith "shake"
  reg t "digest" fun a kw => do
    let s ← sig a[0]!
    if shake s then return .bytes (s.digest (← shakeLen (← bindSig "digest" "digest" (parseSig "length") (a.extract 1 a.size) kw)[0]!))
    if a.size > 1 || !kw.isEmpty then typeError s!"{← clsName t}.digest() takes no arguments ({a.size - 1} given)"
    return .bytes s.digest
  reg t "hexdigest" fun a kw => do
    let s ← sig a[0]!
    if shake s then return mkText (hexStr (s.digest (← shakeLen (← bindSig "hexdigest" "hexdigest" (parseSig "length") (a.extract 1 a.size) kw)[0]!)))
    if a.size > 1 || !kw.isEmpty then typeError s!"{← clsName t}.hexdigest() takes no arguments ({a.size - 1} given)"
    return mkText (hexStr s.digest)

/-- Methods shared by every hash class. -/
def common (t : Value) (name : St → String) : BaseIO Unit := do
  let st (v : Value) : M (Cell St) := payload St v
  regS t "update" "obj, /" fun v a => do
    let b ← input a[0]!
    (← st v).modify fun s => { s with ctx := s.ctx.update b }
    return .none
  regS t "copy" "" fun v _ => do mkInst (typeOf v) (← (← st v).get)
  let sig (v : Value) : M St := do (← st v).get
  digests t
  let size (s : St) : Nat × Nat := match algs.lookup s.alg with
    | some p => p
    | none => (s.ctx.size, s.ctx.block)
  regGet t "name" fun v => return mkText (name (← sig v))
  regGet t "digest_size" fun v => return .int (size (← sig v)).1
  regGet t "block_size" fun v => return .int (size (← sig v)).2

def hidden (t : Value) (what : String) : BaseIO Unit := do
  regNoNew [t]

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
        mkInst t (fresh alg (← if a[0]! matches .unbound then pure ByteArray.empty else input a[0]!)))
    defMod m (return out.toList)
  let mut out := #[]
  for (alg, _, block) in algs.drop 6 do
    let t ← mkCls "_sha3" alg
    common t St.alg
    regNew t "data=b'', /, *, usedforsecurity=True" fun c a => do
      mkInst c (fresh alg (← if a[0]! matches .unbound then pure ByteArray.empty else input a[0]!))
    regGet t "_rate_bits" fun _ => return .int (block * 8)
    regGet t "_capacity_bits" fun _ => return .int (1600 - block * 8)
    regGet t "_suffix" fun _ => return .bytes ⟨#[if alg.startsWith "shake" then 0x1F else 6]⟩
    out := out.push (alg, t)
  defMod "_sha3" (return out.toList ++ [("implementation", .lit "generic 64-bit optimized implementation in Lean")])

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
      if leaf < 0 then valueError "value must be positive"
      if leaf ≥ 2 ^ 64 then raise "OverflowError" "Python int too large to convert to C unsigned long"
      if leaf > 0xFFFFFFFF then raise "OverflowError" "leaf_size is too large"
      let off ← opt 8 0
      if off < 0 then valueError "value must be positive"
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
      let ctx := Hash.blake2Init (w == 64) param (← (if a[11]! matches .unbound then pure false else truthy a[11]!))
      let ctx := if key.isEmpty then ctx else ctx.update (pad key (2 * w))
      mkInst c ({ alg, ctx := ctx.update data } : St)
    regV t "SALT_SIZE" (.int (w / 4))
    regV t "PERSON_SIZE" (.int (w / 4))
    regV t "MAX_KEY_SIZE" (.int w)
    regV t "MAX_DIGEST_SIZE" (.int w)
    out := out.push (alg, t)
  defMod "_blake2" (return out.toList ++ [("BLAKE2B_SALT_SIZE", .int 16), ("BLAKE2B_PERSON_SIZE", .int 16), ("BLAKE2B_MAX_KEY_SIZE", .int 64),
    ("BLAKE2B_MAX_DIGEST_SIZE", .int 64), ("BLAKE2S_SALT_SIZE", .int 8), ("BLAKE2S_PERSON_SIZE", .int 8), ("BLAKE2S_MAX_KEY_SIZE", .int 32),
    ("BLAKE2S_MAX_DIGEST_SIZE", .int 32)])

-- ============================================================
-- _hashlib
-- ============================================================

initialize hashT : Value ← mkCls "_hashlib" "HASH"
initialize xofT : Value ← mkCls "_hashlib" "HASHXOF" hashT
initialize hmacT : Value ← mkCls "_hashlib" "HMAC"
initialize unsupT : Value ← mkExcClass "UnsupportedDigestmodError" "_hashlib" (excT "ValueError")

/-- Those that CPython has from OpenSSL alone. -/
def sslOnly : List String := ["md5-sha1", "ripemd160", "sha512_224", "sha512_256", "sm3"]
/-- The names that CPython lists. -/
def sslNames : List String := algs.map (·.1) ++ ["blake2b", "blake2s"] ++ sslOnly
/-- Name used by CPython or by OpenSSL 3, in capital letters or not → name used here. -/
def algOf (n : String) : Option String :=
  if sslNames.contains n then some n else
  match n.toLower with
  | "md5" | "ssl3-md5" | "1.2.840.113549.2.5" => some "md5"
  | "sha1" | "sha-1" | "ssl3-sha1" | "1.3.14.3.2.26" => some "sha1"
  | "sha224" | "sha-224" | "sha2-224" | "2.16.840.1.101.3.4.2.4" => some "sha224"
  | "sha256" | "sha-256" | "sha2-256" | "2.16.840.1.101.3.4.2.1" => some "sha256"
  | "sha384" | "sha-384" | "sha2-384" | "2.16.840.1.101.3.4.2.2" => some "sha384"
  | "sha512" | "sha-512" | "sha2-512" | "2.16.840.1.101.3.4.2.3" => some "sha512"
  | "sha512-224" | "sha-512/224" | "sha2-512/224" | "2.16.840.1.101.3.4.2.5" => some "sha512_224"
  | "sha512-256" | "sha-512/256" | "sha2-512/256" | "2.16.840.1.101.3.4.2.6" => some "sha512_256"
  | "sha3-224" | "2.16.840.1.101.3.4.2.7" => some "sha3_224" | "sha3-256" | "2.16.840.1.101.3.4.2.8" => some "sha3_256"
  | "sha3-384" | "2.16.840.1.101.3.4.2.9" => some "sha3_384" | "sha3-512" | "2.16.840.1.101.3.4.2.10" => some "sha3_512"
  | "shake-128" | "shake128" | "2.16.840.1.101.3.4.2.11" => some "shake_128" | "shake-256" | "shake256" | "2.16.840.1.101.3.4.2.12" => some "shake_256"
  | "blake2b512" | "blake2b-512" | "1.3.6.1.4.1.1722.12.2.1.16" => some "blake2b" | "blake2s256" | "blake2s-256" | "1.3.6.1.4.1.1722.12.2.2.8" => some "blake2s"
  | "md5-sha1" => some "md5-sha1" | "sm3" | "1.2.156.10197.1.401" => some "sm3"
  | "ripemd160" | "ripemd-160" | "ripemd" | "rmd160" | "1.3.36.3.2.1" => some "ripemd160"
  | _ => none

structure Mac where
  alg : String
  mac : Hash.Mac
  deriving Inhabited

def unsupported {α : Type} (m : String) : M α := do throw (← call unsupT #[mkText m])
/-- What `PyUnicode_AsUTF8` refuses. -/
def cName (s : String) : M Unit := do if hasSurr s then discard <| encUtf8 s "strict"

/-- `digestmod` argument: a name, or a constructor of this module. -/
def modName (v : Value) : M String := do
  let n ← match v.prim with
    -- C reads it up to its first NUL
    | .str s | .wide s => do cName s; pure (s.takeWhile fun (c : Char) => c.toNat != 0).toString
    | _ => match v with
      | .bi n _ _ => if n.startsWith "openssl_" then pure (n.drop 8).toString else throw (← call unsupT #[mkText s!"Unsupported digestmod {← reprV v}"])
      | _ => throw (← call unsupT #[mkText s!"Unsupported digestmod {← reprV v}"])
  match algOf n with
  | some a => return a
  | none => unsupported "[digital envelope routines] unsupported"

-- ============================================================
-- Keys from passwords: with OpenSSL if the system has it, which is several times faster, else with `Hash.lean`
-- ============================================================

initialize cryptoLoaded : Cell (Option Bool) ← mkCell none
def crypto : BaseIO Bool := do
  if let some b := ← cryptoLoaded.get then return b
  -- RTLD_NOW | RTLD_LOCAL would do, but `_ssl` wants the same library for all
  let ok := (← Ffi.openLib ["libcrypto.so.3"] ["openssl@3/lib/libcrypto.3.dylib"])
  let ok := ok && (← ["EVP_MD_fetch", "PKCS5_PBKDF2_HMAC", "EVP_PBE_scrypt"].allM fun n => return (← Ffi.sym? n).isSome)
  cryptoLoaded.set (some ok)
  return ok

/-- Raise the last error of OpenSSL (`_setException`). -/
def sslFail {α : Type} (other : String) (fail : String → M α := valueError) : M α := do
  let code ← Ffi.c "ERR_peek_last_error"
  discard <| Ffi.c "ERR_clear_error"
  let text (f : String) : M (Option String) := do
    let p ← Ffi.c f #[.i code]
    if p == 0 then return none else return some (Ffi.fsDecode (← Ffi.cstrAt (Ffi.usz p)))
  let why ← if code == 0 then pure none else text "ERR_reason_error_string"
  let msg ← match why with
    | none => pure other
    | some why => match ← text "ERR_lib_error_string" with
      | some lib => pure s!"[{lib}] {why}"
      | none => pure why
  fail msg

/-- `PyLong_AsLong`. -/
def cLong (v : Value) : M Int := do
  let n ← index v
  if n < -(2 ^ 63) || n ≥ 2 ^ 63 then raise "OverflowError" "Python int too large to convert to C long"
  return n

/-- OpenSSL's name of an algorithm. -/
def cryptoName (n : String) : String :=
  match algOf n with
  | some "blake2b" => "blake2b512"
  | some "blake2s" => "blake2s256"
  | some a => a.replace "_" "-"
  | none => n

/-- `pbkdf2_hmac` once its arguments are read. -/
def pbkdf2 (name : String) (pw salt : ByteArray) (it : Int) (dklen : Value) : M Value := do
  let useSsl ← crypto
  let md ← if useSsl then Ffi.c "EVP_MD_fetch" #[.null, Ffi.z (cryptoName name).toUTF8, .null] else pure 0
  if useSsl && md == 0 then sslFail s!"unsupported hash type {name}" unsupported
  let own ← match algOf name with
    | some alg => pure (fresh alg).ctx
    | none => if useSsl then pure default else unsupported "[digital envelope routines] unsupported"
  try
    if pw.size > 0x7FFFFFFF then raise "OverflowError" "password is too long."
    if salt.size > 0x7FFFFFFF then raise "OverflowError" "salt is too long."
    if it < 1 then valueError "iteration value must be greater than 0."
    if it > 0x7FFFFFFF then raise "OverflowError" "iteration value is too great."
    -- digests of any length: OpenSSL refuses them, before version 3.2 without telling why
    let xof := (algOf name).any (·.startsWith "shake")
    let len ← if !(dklen matches .unbound | .none) then cLong dklen
      else if xof then pure 0
      else if useSsl then Ffi.ci "EVP_MD_get_size" #[.p (Ffi.usz md)] else pure (own.size : Int)
    if len < 1 then valueError "key length must be greater than 0."
    if len > 0x7FFFFFFF then raise "OverflowError" "key length is too great."
    if xof then valueError "[Provider routines] xof digests not allowed"
    if useSsl then
      let key ← Ffi.roomM len.toNat
      let ok ← Ffi.blockingInt "PKCS5_PBKDF2_HMAC" #[.b pw, .i pw.size, .b salt, .i salt.size, .i it, .p (Ffi.usz md), .i len, .b key]
      if ok == 0 then sslFail "unknown reasons"
      return .bytes key
    return .bytes (Hash.pbkdf2 own pw salt it.toNat len.toNat)
  finally
    if md != 0 then discard <| Ffi.c "EVP_MD_free" #[.p (Ffi.usz md)]

/-- `scrypt` once its arguments are read. -/
def scrypt (pw salt : ByteArray) (n r p maxmem dklen : Nat) : M Value := do
  let bad := "Invalid parameter combination for n, r, p, maxmem."
  if ← crypto then
    if let some f ← Ffi.sym? "EVP_PBE_scrypt" then
      -- `EVP_PBE_scrypt`; without room for a key it only checks the numbers
      let run (pw salt key : ByteArray) : BaseIO Bool := do
        let args := #[Ffi.Arg.b pw, .b salt, .b key]
        let out ← Ffi.dataPtr key
        let r ← Ffi.callOut f (← Ffi.dataPtr pw) pw.usize (← Ffi.dataPtr salt) salt.usize n.toUSize r.toUSize p.toUSize maxmem.toUSize (if key.isEmpty then 0 else out) key.usize
        Ffi.keepArgs args
        return Ffi.int32 (Ffi.toI r) != 0
      if !(← run .empty .empty .empty) then sslFail bad
      let key ← Ffi.roomM dklen
      if !(← run pw salt key) then sslFail "unknown reasons"
      return .bytes key
  if r == 0 || p == 0 then valueError bad
  let limit := if maxmem == 0 then 0x2000000 else maxmem
  if p * r ≥ 2 ^ 30 || (r < 4 && n ≥ 2 ^ (16 * r)) || 128 * r * p + 32 * r * (n + 2) * 4 > limit then valueError "[digital envelope routines] memory limit exceeded"
  let c := (fresh "sha256").ctx
  let b := Hash.pbkdf2 c pw salt 1 (128 * r * p)
  let mixed := (List.range p).foldl (fun o i => o ++ Hash.roMix (b.extract (128 * r * i) (128 * r * (i + 1))) n r) ByteArray.empty
  return .bytes (Hash.pbkdf2 c pw mixed 1 dklen)

def sslName (a : String) : String := if a == "blake2b" then "blake2b" else a

initialize do
  common hashT fun s => sslName s.alg
  hidden hashT "_hashlib.HASH"
  digests xofT
  hidden xofT "_hashlib.HASHXOF"
  hidden hmacT "_hashlib.HMAC"
  reg hashT "__repr__" fun a _ => do
    let s ← (← payload St a[0]!).get
    return mkText s!"<{s.alg} {← qualName (typeOf a[0]!)} object @ {← addrText a[0]!}>"
  let mk (alg : String) (v : Value) : M Value := do
    mkInst (if alg.startsWith "shake" then xofT else hashT) (fresh alg (← if v matches .unbound then pure ByteArray.empty else input v))
  let mc (v : Value) : M (Cell Mac) := payload Mac v
  regS hmacT "update" "msg" fun v a => do
    let b ← input a[0]!
    (← mc v).modify fun m => { m with mac := m.mac.update b }
    return .none
  regS hmacT "digest" "" fun v _ => return .bytes (← (← mc v).get).mac.digest
  regS hmacT "hexdigest" "" fun v _ => return mkText (hexStr (← (← mc v).get).mac.digest)
  regS hmacT "copy" "" fun v _ => do mkInst hmacT (← (← mc v).get)
  regGet hmacT "digest_size" fun v => return .int (← (← mc v).get).mac.outer.size
  regGet hmacT "block_size" fun v => return .int ((← (← mc v).get).mac.outer.block)
  regGet hmacT "name" fun v => return mkText ("hmac-" ++ (← (← mc v).get).alg)
  reg hmacT "__repr__" fun a _ => return mkText s!"<{(← (← mc a[0]!).get).alg} HMAC object @ {← addrText a[0]!}>"
  let ctors ← (algs.map (·.1)).mapM fun alg => fnS "_hashlib" ("openssl_" ++ alg) "string=b'', *, usedforsecurity=True" fun a => mk alg a[0]!
  defMod "_hashlib" do return ctors ++ [("HASH", hashT), ("HASHXOF", xofT), ("HMAC", hmacT), ("UnsupportedDigestmodError", unsupT), ("_GIL_MINSIZE", .int 2048),
    ("openssl_md_meth_names", ← (do
      match ← (call fsetT #[.tuple (sslNames.toArray.map mkText)]).toBaseIO with | .ok v => return v | .error _ => return .tuple #[])),
    ← fnS "_hashlib" "new" "name, string=b'', *, usedforsecurity=True" fun a => do
      let some n := a[0]!.prim.text? | typeError "name must be a string"
      if hasSurr n then if (points n).any isSurrN then typeError "name must be a string"
      if n.any (fun (c : Char) => c.toNat == 0) then typeError "name must be a string"
      let some alg := algOf n | unsupported "[digital envelope routines] unsupported"
      mk alg a[1]!,
    ← fnS "_hashlib" "get_fips_mode" "" fun _ => return .int 0,
    ← fnS "_hashlib" "hmac_new" "key, msg=b'', digestmod=None" fun a => do
      let key ← bytesArg a[0]!
      if a[2]! matches .unbound then typeError "Missing required parameter 'digestmod'."
      let alg ← modName a[2]!
      let text ← if a[1]! matches .unbound | .none then pure ByteArray.empty else input a[1]!
      mkInst hmacT ({ alg, mac := (Hash.Mac.init (fresh alg).ctx key).update text } : Mac),
    ← fnS "_hashlib" "hmac_digest" "key, msg, digest" fun a => do
      let alg ← modName a[2]!
      let key ← bytesArg a[0]!
      return .bytes ((Hash.Mac.init (fresh alg).ctx key).update (← bytesArg a[1]!)).digest,
    ← fnS "_hashlib" "pbkdf2_hmac" "hash_name, password, salt, iterations, dklen=None" fun a => do
      if a[0]! matches .none then typeError "pbkdf2_hmac() argument 'hash_name' must be str, not None"
      let some n := a[0]!.prim.text? | typeError s!"pbkdf2_hmac() argument 'hash_name' must be str, not {← typeName a[0]!}"
      cName n
      if n.any (fun (c : Char) => c.toNat == 0) then valueError "embedded null character"
      withBytes a[1]! fun pw => withBytes a[2]! fun salt => do
        let it ← cLong a[3]!
        pbkdf2 n pw salt it a[4]!,
    ← fnS "_hashlib" "scrypt" "password, *, salt=None, n=None, r=None, p=None, maxmem=0, dklen=64" fun a => do
      let pw ← bytesArg a[0]!
      if a[1]! matches .unbound then typeError "salt is required"
      let salt ← bytesArg a[1]!
      let whole (i : Nat) (name : String) : M (Option Int) := do
        match a[i]! with
        | .unbound => return none
        | .bool b => return some (if b then 1 else 0)
        | v => match v.prim with
          | .int n => return some n
          | .none => typeError s!"scrypt() argument '{name}' must be int, not None"
          | _ => typeError s!"scrypt() argument '{name}' must be int, not {← typeName v}"
      let (n, r, p) := (← whole 2 "n", ← whole 3 "r", ← whole 4 "p")
      let maxmem ← if a[5]! matches .unbound then pure 0 else cLong a[5]!
      let dklen ← if a[6]! matches .unbound then pure 64 else cLong a[6]!
      let uint (v : Option Int) (name : String) : M Nat := do
        match v with
        | some n => if n ≥ 0 && n < 2 ^ 64 then return n.toNat
        | none => pure ()
        typeError s!"{name} is required and must be an unsigned int"
      let n ← uint n "n"
      if n < 2 || n &&& (n - 1) != 0 then valueError "n must be a power of 2."
      let r ← uint r "r"
      let p ← uint p "p"
      if maxmem < 0 || maxmem > 0x7FFFFFFF then valueError "maxmem must be positive and smaller than 2147483647"
      if dklen < 1 || dklen > 0x7FFFFFFF then valueError "dklen must be greater than 0 and smaller than 2147483647"
      scrypt pw salt n r p maxmem.toNat dklen.toNat,
    ← fnS "_hashlib" "compare_digest" "a, b, /" fun a => do
      call (← getattr (← importModule "_operator") "_compare_digest") a]

end LeanPython.VM.HashMod
