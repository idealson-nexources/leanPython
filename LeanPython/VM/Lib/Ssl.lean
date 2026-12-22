/- `_ssl`: a port of CPython's `_ssl.c` on top of the system's OpenSSL 3, found at run time.
Without that library the module does not exist, as in a CPython built without it. -/
import LeanPython.VM.Lib.Socket
set_option autoImplicit false

namespace LeanPython.VM.SslMod
open Ffi SocketMod

/-- Names of the errors of OpenSSL: by library number, and by library and reason. -/
def errNames : Std.TreeMap Nat String × Std.TreeMap Nat String := Id.run do
  let mut libs : Std.TreeMap Nat String := {}
  let mut reasons : Std.TreeMap Nat String := {}
  for l in (include_str "../ssl_errors.txt").splitOn "\n" do
    match (l.trimAscii.toString).splitOn " " with
    | name :: num :: rest =>
      let n := num.toNat!
      libs := libs.insert n name
      for x in rest do
        if let [r, s] := x.splitOn ":" then reasons := reasons.insert (n * 0x1000000 + r.toNat!) s
    | _ => pure ()
  return (libs, reasons)
initialize errTab : Thunk (Std.TreeMap Nat String × Std.TreeMap Nat String) ← pure (Thunk.mk fun _ => errNames)

/-- The libraries are loaded when first needed. -/
initialize loaded : Cell (Option Bool) ← mkCell none
def load : BaseIO Bool := do
  if let some b := ← loaded.get then return b
  let mut ok := true
  for n in ["libcrypto.so.3", "libssl.so.3"] do
    -- RTLD_NOW | RTLD_GLOBAL
    if ((← c? "dlopen" #[z n.toUTF8, .i 0x102]).getD 0) == 0 then ok := false
  loaded.set (some ok)
  return ok

-- ============================================================
-- State of the objects
-- ============================================================

structure Ctx where
  ctx : USize
  protocol : Int
  checkHostname : Bool := false
  hostflags : Nat := 4
  pha : Bool := false
  /-- Length (4 bytes) and list of the protocols, in C memory. -/
  alpn : USize := 0
  msgCb : Value := .none
  sniCb : Value := .none
  keylogName : Value := .none
  keylogBio : USize := 0
instance : Nonempty Ctx := ⟨{ ctx := 0, protocol := 0 }⟩

/-- Object of a weak reference. -/
def refGet (w : Value) : BaseIO (Option Value) := do
  match w with | .obj _ _ (.weak r) => weakGet (← (r.ref WeakData).get) | _ => return none

structure Ssl where
  ssl : USize
  ctx : Value
  /-- Weak reference to the underlying socket, if any. -/
  sock : Option Value := none
  owner : Option Value := none
  hostname : Value := .none
  server : Bool
  seenZero : Bool := false
  /-- Outcome of the last operation: code of `SSL_get_error`, `errno`. -/
  err : Int × Nat := (0, 0)
  /-- Exception raised by a callback. -/
  exc : Option Value := none
instance : Nonempty Ssl := ⟨{ ssl := 0, ctx := .none, server := false }⟩

structure Mbio where
  bio : USize
  eof : Bool := false
  deriving Inhabited
structure Sess where
  sess : USize
  ctx : Value
instance : Nonempty Sess := ⟨⟨0, .none⟩⟩

def finalT (name : String) : BaseIO Value := do
  let t ← mkCls "_ssl" name
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t
initialize ctxT : Value ← finalT "_SSLContext"
initialize sslT : Value ← finalT "_SSLSocket"
initialize bioT : Value ← finalT "MemoryBIO"
initialize sessT : Value ← finalT "SSLSession"
initialize certT : Value ← finalT "Certificate"
initialize errT : Value ← mkCls "ssl" "SSLError" (excT "OSError") (dict := true) (weak := true)
def sub (n : String) : BaseIO Value := mkExcClass n "ssl" errT
initialize zeroT : Value ← sub "SSLZeroReturnError"
initialize readT : Value ← sub "SSLWantReadError"
initialize writeT : Value ← sub "SSLWantWriteError"
initialize syscallT : Value ← sub "SSLSyscallError"
initialize eofT : Value ← sub "SSLEOFError"
initialize verifyT : Value ← do
  let c ← mkTypeB "SSLCertVerificationError" #[errT, excT "ValueError"] "ssl"
  setFlags c (dict := true) (weak := true)
  openCls c
  return c

/-- The Python objects of the connections, for the callbacks. -/
initialize conns : Cell (Std.TreeMap USize WeakData) ← mkCell {}

@[extern c inline "lean_box(0)"] private opaque keepPrim (v : @& Value) : BaseIO Unit
/-- Keeps an object alive until here. -/
@[noinline] def keep (v : Value) : BaseIO Unit := keepPrim v

-- ============================================================
-- Errors
-- ============================================================

def errLib (e : Nat) : Nat := if e &&& 0x80000000 != 0 then 2 else (e >>> 23) &&& 0xFF
def errReason (e : Nat) : Nat := if e &&& 0x80000000 != 0 then e &&& 0x7FFFFFFF else e &&& 0x7FFFFF
def lastErr : M Nat := return (← c "ERR_peek_last_error").toNat
def clearErr : M Unit := discard <| c "ERR_clear_error"
def cstrV (p : Int) : BaseIO Value := do if p == 0 then return .none else return .str (fsDecode (← cstrAt (usz p)))

/-- Raise an error of class `cls` for the error `code` of OpenSSL (0: none) or with the text `msg`. -/
def sslErr {α : Type} (cls : Value) (st : Option Ssl) (no : Nat) (msg : Option String) (line code : Nat) : M α := do
  let (libs, reasons) := errTab.get
  let mut reason := Value.none
  let mut lib := Value.none
  let mut what := msg
  if code != 0 then
    if let some s := reasons.get? (errLib code * 0x1000000 + errReason code) then reason := .str s
    if let some s := libs.get? (errLib code) then lib := .str s
    if what.isNone then if let .str s := ← cstrV (← c "ERR_reason_error_string" #[.i code]) then what := some s
  let text := what.getD "unknown error"
  let mut verify : Option (Int × Value) := none
  if let some s := st then
    if isCls cls verifyT then
      let n ← c "SSL_get_verify_result" #[.p s.ssl]
      let why ← if n == 62 then pure (Value.str s!"Hostname mismatch, certificate is not valid for '{← strV s.hostname}'.")
        else if n == 64 then pure (Value.str s!"IP address mismatch, certificate is not valid for '{← strV s.hostname}'.")
        else cstrV (← c "X509_verify_cert_error_string" #[.i n])
      verify := some (n, why)
  let m ← match verify, reason, lib with
    | some (_, w), .str r, .str l => pure s!"[{l}: {r}] {text}: {← strV w} (_ssl.c:{line})"
    | _, .str r, .str l => pure s!"[{l}: {r}] {text} (_ssl.c:{line})"
    | _, _, .str l => pure s!"[{l}] {text} (_ssl.c:{line})"
    | _, _, _ => pure s!"{text} (_ssl.c:{line})"
  let e ← call cls #[.int (errReason no), .str m]
  setattr e "reason" reason
  setattr e "library" lib
  if let some (n, w) := verify then
    setattr e "verify_code" (.int n)
    setattr e "verify_message" w
  clearErr
  throw e
/-- `_setSSLError` without a text. -/
def lastError {α : Type} (line : Nat) : M α := do
  let e ← lastErr
  sslErr errT none e none line e
def textError {α : Type} (msg : String) (line : Nat) : M α := sslErr errT none 0 (some msg) line 0

/-- Exception of a callback, or `e` in the context of that exception. -/
def chain (st : Cell Ssl) (e : Option Value) : M Unit := do
  let x := (← st.get).exc
  st.modify ({ · with exc := none })
  match e, x with
  | none, none => return
  | some e, none => throw e
  | none, some x => throw x
  | some e, some x => setattr e "__context__" x; throw e

/-- Exception for the failure of an operation of a connection (`PySSL_SetError`). -/
def setError {α : Type} [Inhabited α] (r : Cell Ssl) (ret : Int) (line : Nat) : M α := do
  let s ← r.get
  let e ← lastErr
  let l := errLib e
  let why := errReason e
  let badCert := l == 20 && why == 134
  let act : M Unit := match s.err.1 with
    | 6 => sslErr zeroT s 6 (some "TLS/SSL connection has been closed (EOF)") line e
    | 2 => sslErr readT s 2 (some "The operation did not complete (read)") line e
    | 3 => sslErr writeT s 3 (some "The operation did not complete (write)") line e
    | 4 => sslErr errT s 4 (some "The operation did not complete (X509 lookup)") line e
    | 7 => sslErr errT s 7 (some "The operation did not complete (connect)") line e
    | 5 => do
      if e == 0 then
        let gone ← match s.sock with | none => pure none | some w => do pure (some (← refGet w).isNone)
        if ret == 0 || gone == some true then sslErr eofT s 8 (some "EOF occurred in violation of protocol") line 0
        if gone == some false && ret == -1 then
          clearErr
          if s.err.2 != 0 then osErrN s.err.2
          sslErr eofT s 8 (some "EOF occurred in violation of protocol") line 0
        sslErr syscallT s 5 (some "Some I/O error occurred") line 0
      if l == 2 then clearErr; osErrN why
      sslErr (if badCert then verifyT else errT) s 5 none line e
    | 1 => do
      if e == 0 then sslErr errT s 1 (some "A failure in the SSL library occurred") line e
      if l == 20 && why == 294 then sslErr eofT s 8 (some "EOF occurred in violation of protocol") line e
      if l == 2 then clearErr; osErrN why
      sslErr (if badCert then verifyT else errT) s 1 none line e
    | _ => sslErr errT s 10 (some "Invalid error code") line e
  try act catch x => chain r (some x)
  return default

-- ============================================================
-- Memory BIOs and certificates
-- ============================================================

def newBio : M USize := do
  let b ← c "BIO_new" #[.i (← c "BIO_s_mem")]
  if b == 0 then throw (← call errT #[.str "failed to allocate BIO"])
  return usz b
/-- Contents of a memory BIO. -/
def bioData (b : USize) : M ByteArray := do
  let p ← room 8
  let n ← c "BIO_ctrl" #[.p b, .i 3, .i 0, .b p]
  let a := u64 p 0
  if a == 0 || n < 0 then valueError "Not a memory BIO"
  memRead a.toUSize n.toNat
/-- What a function writes to a memory BIO. -/
def written (act : USize → M Unit) : M ByteArray := do
  let b ← newBio
  try
    act b
    bioData b
  finally discard <| c "BIO_free" #[.p b]
def firstLine (b : ByteArray) (max : Nat) : ByteArray :=
  let n := ((List.range b.size).find? (b[·]! == 10)).map (· + 1) |>.getD b.size
  b.extract 0 (min n max)
def utf8 (b : ByteArray) : M Value := return .str (← decUtf8 b "strict").1

def asn1Data (s : Int) : M ByteArray := do memRead (usz (← c "ASN1_STRING_get0_data" #[.i s])) (← ci "ASN1_STRING_length" #[.i s]).toNat

/-- Name or number of an object identifier. -/
def objTxt (obj : Int) (num : Bool) (l1 l2 : Nat) : M Value := do
  let f : Arg := .i (if num then 1 else 0)
  let b ← room 256
  let n ← ci "OBJ_obj2txt" #[.b b, .i 256, .i obj, f]
  if n < 0 then lastError l1
  if n == 0 && num then return .none
  if n ≤ 255 then return ← utf8 (b.extract 0 n.toNat)
  let b ← room (n.toNat + 1)
  if (← ci "OBJ_obj2txt" #[.b b, .i (n + 1), .i obj, f]) < 0 then lastError l2
  utf8 (b.extract 0 n.toNat)

/-- A name as a tuple of tuples of pairs. -/
def x509Name (name : Int) : M Value := do
  let mut dn := #[]
  let mut rdn := #[]
  let mut level : Int := -1
  for i in [0:(← ci "X509_NAME_entry_count" #[.i name]).toNat] do
    let e ← c "X509_NAME_get_entry" #[.i name, .i i]
    let l ← ci "X509_NAME_ENTRY_set" #[.i e]
    if level ≥ 0 && level != l then
      dn := dn.push (Value.tuple rdn)
      rdn := #[]
    level := l
    let key ← objTxt (← c "X509_NAME_ENTRY_get_object" #[.i e]) false 1031 1046
    let v ← c "X509_NAME_ENTRY_get_data" #[.i e]
    if (← ci "ASN1_STRING_type" #[.i v]) == 3 then rdn := rdn.push (Value.tuple #[key, .bytes (← asn1Data v)])
    else
      let p ← room 8
      let n ← ci "ASN1_STRING_to_UTF8" #[.b p, .i v]
      if n < 0 then lastError 1084
      let b ← memRead (u64 p 0).toUSize n.toNat
      discard <| c "CRYPTO_free" #[.i (u64 p 0), .null, .i 0]
      rdn := rdn.push (.tuple #[key, ← utf8 b])
  if !rdn.isEmpty then dn := dn.push (.tuple rdn)
  return .tuple dn

/-- Items of a stack. -/
def stack (s : Int) : M (Array Int) := do
  let n ← ci "OPENSSL_sk_num" #[.i s]
  (Array.range n.toNat).mapM fun (i : Nat) => c "OPENSSL_sk_value" #[.i s, .i i]
def ptrAt (p : Int) (off : Nat := 0) : M Int := return toI (← peek (usz p + off.toUSize))
def intAt (p : Int) (off : Nat := 0) : M Int := return (← peek32 (usz p + off.toUSize)).toInt32.toInt

def hexU (n : Nat) : String := (String.ofList (Nat.toDigits 16 n)).toUpper

def altNames (cert : Int) : M Value := do
  let names ← c "X509_get_ext_d2i" #[.i cert, .i 85, .null, .null]
  if names == 0 then return .none
  try
    let mut out := #[]
    for g in ← stack names do
      let kind ← intAt g
      let d ← ptrAt g 8
      let item ← match kind with
        | 4 => pure (Value.str "DirName", ← x509Name d)
        | 1 => pure (.str "email", ← utf8 (← asn1Data d))
        | 2 => pure (.str "DNS", ← utf8 (← asn1Data d))
        | 6 => pure (.str "URI", ← utf8 (← asn1Data d))
        | 8 => do
          let b ← room 2048
          let n ← ci "i2t_ASN1_OBJECT" #[.b b, .i 2047, .i d]
          if n < 0 then lastError 1314
          pure (.str "Registered ID", ← if n ≥ 2048 then pure (.str "<INVALID>") else utf8 (b.extract 0 n.toNat))
        | 7 => do
          let b ← asn1Data d
          pure (.str "IP Address", .str (if b.size == 4 then ".".intercalate (b.toList.map toString)
            else if b.size == 16 then ":".intercalate ((List.range 8).map fun i => hexU (b[2 * i]!.toNat * 256 + b[2 * i + 1]!.toNat)) else "<invalid>"))
        | _ => do
          if kind < 0 || kind > 8 then issue "RuntimeWarning" s!"Unknown general name type {kind}"
          let b := firstLine (← written fun b => discard <| c "GENERAL_NAME_print" #[.p b, .i g]) 2046
          match (List.range b.size).find? (b[·]! == 58) with
          | some i => pure (← utf8 (b.extract 0 i), ← utf8 (b.extract (i + 1) b.size))
          | none => valueError s!"Invalid value {fsDecode (b.extract 0 200)}"
      out := out.push (.tuple #[item.1, item.2])
    return .tuple out
  finally discard <| c "GENERAL_NAMES_free" #[.i names]

def tupleOrNone (a : Array Value) : Value := if a.isEmpty then .none else .tuple a

/-- Addresses given by the authority information access extension. -/
def aiaUris (cert : Int) (nid : Int) : M Value := do
  let info ← c "X509_get_ext_d2i" #[.i cert, .i 177, .null, .null]
  if info == 0 then return .none
  try
    let mut out := #[]
    for a in ← stack info do
      let loc ← ptrAt a 8
      if (← ci "OBJ_obj2nid" #[.i (← ptrAt a)]) == nid && (← intAt loc) == 6 then out := out.push (← utf8 (← asn1Data (← ptrAt loc 8)))
    return tupleOrNone out
  finally discard <| c "AUTHORITY_INFO_ACCESS_free" #[.i info]

def crlPoints (cert : Int) : M Value := do
  let dps ← c "X509_get_ext_d2i" #[.i cert, .i 103, .null, .null]
  if dps == 0 then return .none
  try
    let mut out := #[]
    for dp in ← stack dps do
      let p ← ptrAt dp
      -- only full names: the other form is not a list
      if p != 0 then if (← intAt p) == 0 then
        for g in ← stack (← ptrAt p 8) do
          if (← intAt g) == 6 then out := out.push (← utf8 (← asn1Data (← ptrAt g 8)))
    return tupleOrNone out
  finally discard <| c "CRL_DIST_POINTS_free" #[.i dps]

/-- Description of a certificate. -/
def decodeCert (cert : Int) : M Value := do
  let line (f : String) (arg : Int) : M Value := do utf8 (firstLine (← written fun b => discard <| c f #[.p b, .i arg]) 2046)
  let mut d := Dict.empty
  d := d.setStr "subject" (← x509Name (← c "X509_get_subject_name" #[.i cert]))
  d := d.setStr "issuer" (← x509Name (← c "X509_get_issuer_name" #[.i cert]))
  d := d.setStr "version" (.int ((← c "X509_get_version" #[.i cert]) + 1))
  d := d.setStr "serialNumber" (← line "i2a_ASN1_INTEGER" (← c "X509_get_serialNumber" #[.i cert]))
  d := d.setStr "notBefore" (← line "ASN1_TIME_print" (← c "X509_get0_notBefore" #[.i cert]))
  d := d.setStr "notAfter" (← line "ASN1_TIME_print" (← c "X509_get0_notAfter" #[.i cert]))
  let opt := #[("subjectAltName", ← altNames cert), ("OCSP", ← aiaUris cert 178), ("caIssuers", ← aiaUris cert 179),
    ("crlDistributionPoints", ← crlPoints cert)]
  for (k, v) in opt do if !(v matches .none) then d := d.setStr k v
  mkDict d

def certDer (cert : Int) : M Value := do
  let p ← room 8
  let n ← ci "i2d_X509" #[.i cert, .b p]
  if n < 0 then lastError 1750
  let b ← memRead (u64 p 0).toUSize n.toNat
  discard <| c "CRYPTO_free" #[.i (u64 p 0), .null, .i 0]
  return .bytes b

def newCert (p : Int) (up : Bool) : M Value := do
  if up then discard <| c "X509_up_ref" #[.i p]
  mkInst certT (usz p)
def certStack (s : Int) : M (Array Value) := do (← stack s).mapM (newCert · true)

/-- SHA-256 of the public keys never trusted (`distrusted_spki.h`). -/
def distrusted : List String := [
  "43bffa19d6ef651451f6841e019931e96f6f2eaeff28ab4b6f1ce4576de2717b", "49dd353dc2b919a3770645117d0e60c16115e7d1bc259eefe734b00ea434fe5f",
  "5c0660a2b164910d8ff589c18e14552e9e0ec237dcefe2cb736d41a4811f81a0", "63ecefee431d49523bc1136c4e72d0206a477086caf606cd5cf025686c109cf8",
  "92c063d67e8f14db71d288e11266ffdaf69cbf115f7bab14f3bc2f68d25e0e30", "e0254c7fcdc265e2f0f8a428dabb75ab4ae039b4872d62f5ee57f0877d5a8a41",
  "ebed6475c2c2d80fcb199f3fe8dd6e6b3ce60b77eb15d4e42c3dec0c6f5b5105", "ec4ffa1ad0ac88081314b7aaffef6a91f97cd57291bb5ba686c5415f5eb4f6b6"]

-- ============================================================
-- Functions called by OpenSSL
-- ============================================================

/-- Run Python code from a callback: the interpreter lock was released by the caller. -/
def locked {α : Type} (act : BaseIO α) : BaseIO α := do
  let (rel, acq) ← releaseHook.get
  acq
  let r ← act
  rel
  return r
def guarded (d : UInt32) (act : M UInt32) : BaseIO UInt32 := do
  match ← act.toBaseIO with | .ok r => return r | .error _ => return d

/-- Rejects the certificates of distrusted keys; uses no Python object. -/
@[export lp_ssl_verify] def verifyCb (ok : UInt32) (store : USize) : BaseIO UInt32 := do
  if ok == 0 then return 0
  guarded 0 do
    let cert ← c "X509_STORE_CTX_get_current_cert" #[.p store]
    if cert == 0 then return ok
    let p ← room 8
    let n ← ci "i2d_X509_PUBKEY" #[.i (← c "X509_get_X509_PUBKEY" #[.i cert]), .b p]
    let reject (why : Int) : M UInt32 := do discard <| c "X509_STORE_CTX_set_error" #[.p store, .i why]; return 0
    if n ≤ 0 || u64 p 0 == 0 then return ← reject 1
    let md ← room 64
    let r ← ci "EVP_Digest" #[.i (u64 p 0), .i n, .b md, .null, .i (← c "EVP_sha256"), .null]
    discard <| c "CRYPTO_free" #[.i (u64 p 0), .null, .i 0]
    if r != 1 then return ← reject 1
    let hex := String.join ((md.extract 0 32).toList.map fun x => String.ofList [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])
    if distrusted.contains hex then return ← reject 28
    return ok

/-- Chooses the protocol; `arg` is memory made by `_set_alpn_protocols`. -/
@[export lp_ssl_alpn] def alpnCb (_ out outlen client : USize) (clientLen : UInt32) (arg : USize) : BaseIO UInt32 := do
  let n ← peek32 arg
  let r ← c? "SSL_select_next_proto" #[.p out, .p outlen, .p (arg + 4), .i n.toNat, .p client, .i clientLen.toNat]
  return if r.map int32 == some 1 then 0 else 3

/-- The connection, its state, and the object given to Python callbacks. -/
def conn? (ssl : USize) : M (Option (Cell Ssl × Option Value)) := do
  let some w := (← conns.get).get? ssl | return none
  let some v ← weakGet w | return none
  let r ← payload Ssl v
  let s ← r.get
  let who ← match s.owner, s.sock with
    | some o, _ => refGet o
    | none, some o => refGet o
    | none, none => pure (some v)
  return some (r, who)

@[export lp_ssl_sni] def sniCb (ssl al _arg : USize) : BaseIO UInt32 := locked do
  guarded 2 do
    let some (r, who) ← conn? ssl | return 0
    let ctx := (← r.get).ctx
    let cb := (← (← payload Ctx ctx).get).sniCb
    if cb matches .none then return 0
    let fatal (code : UInt32) : M UInt32 := do poke32 al code; return 2
    let some who := who | return ← fatal 80
    let name ← c "SSL_get_servername" #[.p ssl, .i 0]
    let nv ← if name == 0 then pure Value.none else do
      let b ← cstrAt (usz name)
      try pure (Value.str (← decodeB b "ascii" "strict"))
      catch e => (← unraisableHook.get) e "Exception ignored in: " (.bytes b); return ← fatal 80
    let res ← try call cb #[who, nv, ctx] catch e =>
      (← unraisableHook.get) e "Exception ignored in: " cb
      return ← fatal 40
    if res matches .none then return 0
    try
      poke32 al (← cInt res).toInt32.toUInt32
      return 2
    catch e =>
      (← unraisableHook.get) e "Exception ignored in: " res
      return ← fatal 80

@[export lp_ssl_msg] def msgCb (wr version kind : UInt32) (buf len ssl _arg : USize) : BaseIO UInt32 := locked do
  guarded 0 do
    let some (r, who) ← conn? ssl | return 0
    let cb := (← (← payload Ctx (← r.get).ctx).get).msgCb
    if cb matches .none then return 0
    let b ← memRead buf len.toNat
    let at' (i : Nat) : Nat := (b[i]?.getD 0).toNat
    let (version, msg) : Int × Int := match kind.toNat with
      | 20 => (version.toInt32.toInt, 0x101)
      | 21 => (version.toInt32.toInt, at' 1)
      | 22 | 257 => (version.toInt32.toInt, at' 0)
      | 256 => (at' 1 * 256 + at' 2, at' 0)
      | _ => (version.toInt32.toInt, -1)
    try discard <| call cb #[who.getD .none, .str (if wr != 0 then "write" else "read"), .int version, .int kind.toInt32.toInt, .int msg, .bytes b]
    catch e => r.modify ({ · with exc := some e })
    return 0

@[export lp_ssl_keylog] def keylogCb (ssl line : USize) : BaseIO UInt32 := locked do
  guarded 0 do
    let some (r, _) ← conn? ssl | return 0
    let ctx ← (← payload Ctx (← r.get).ctx).get
    if ctx.keylogBio == 0 then return 0
    let n ← ci "BIO_puts" #[.p ctx.keylogBio, z ((← cstrAt line).push 10)]
    let e ← errno
    discard <| c "BIO_ctrl" #[.p ctx.keylogBio, .i 11, .i 0, .null]
    if n == -1 then
      try osErrN e ctx.keylogName catch x => r.modify ({ · with exc := some x })
    return 0

/-- Password given or asked during `load_cert_chain`. -/
structure Pw where
  callable : Value := .none
  password : ByteArray := .empty
  error : Option Value := none
initialize pws : Cell (Std.TreeMap USize (Cell Pw) × USize) ← mkCell ({}, 1)
def pwBytes (v : Value) (bad : String) : M ByteArray := do
  match v.prim with
  | .str s => encodeS s "utf-8" "strict"
  | .bytes _ | .bytearray _ => bytesArg v
  | _ => typeError bad
@[export lp_ssl_password] def pwCb (buf : USize) (size _rw : UInt32) (arg : USize) : BaseIO UInt32 := locked do
  let some r := (← pws.get).1.get? arg | return 0xFFFFFFFF
  if (← r.get).error.isSome then return 0xFFFFFFFF
  let act : M UInt32 := do
    let p ← r.get
    let b ← if p.callable matches .none then pure p.password else pwBytes (← call p.callable #[]) "password callback must return a string"
    if b.size > size.toNat then valueError s!"password cannot be longer than {size} bytes"
    memWrite buf b
    return b.size.toUInt32
  match ← act.toBaseIO with
  | .ok n => return n
  | .error e => r.modify ({ · with error := some e }); return 0xFFFFFFFF

@[extern c inline "({ extern uint32_t lp_ssl_verify(uint32_t, size_t); (size_t)lp_ssl_verify; })"] private opaque verifyAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_ssl_alpn(size_t, size_t, size_t, size_t, uint32_t, size_t); (size_t)lp_ssl_alpn; })"] private opaque alpnAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_ssl_sni(size_t, size_t, size_t); (size_t)lp_ssl_sni; })"] private opaque sniAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_ssl_msg(uint32_t, uint32_t, uint32_t, size_t, size_t, size_t, size_t); (size_t)lp_ssl_msg; })"] private opaque msgAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_ssl_keylog(size_t, size_t); (size_t)lp_ssl_keylog; })"] private opaque keylogAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_ssl_password(size_t, uint32_t, uint32_t, size_t); (size_t)lp_ssl_password; })"] private opaque pwAddr (u : Unit) : BaseIO USize

-- ============================================================
-- Connections
-- ============================================================

def cipherTuple (x : Int) : M Value := do
  return .tuple #[← cstrV (← c "SSL_CIPHER_get_name" #[.i x]), ← cstrV (← c "SSL_CIPHER_get_version" #[.i x]), .int (← ci "SSL_CIPHER_get_bits" #[.i x, .null])]
def cipherDict (x : Int) : M Value := do
  let b ← room 512
  discard <| c "SSL_CIPHER_description" #[.i x, .b b, .i 511]
  let desc := fsDecode (upToNul b)
  let bits ← room 4
  let strength ← ci "SSL_CIPHER_get_bits" #[.i x, .b bits]
  let name (f : String) : M Value := do
    let n ← ci f #[.i x]
    if n == 0 then return .none
    cstrV (← c "OBJ_nid2ln" #[.i n])
  mkDict (Dict.ofStrs [("id", .int ((← c "SSL_CIPHER_get_id" #[.i x]) % 0x100000000)), ("name", ← cstrV (← c "SSL_CIPHER_get_name" #[.i x])),
    ("protocol", ← cstrV (← c "SSL_CIPHER_get_version" #[.i x])), ("description", .str (if desc.endsWith "\n" then (desc.dropEnd 1).toString else desc)),
    ("strength_bits", .int strength), ("alg_bits", .int (i32 bits 0)), ("aead", .bool ((← ci "SSL_CIPHER_is_aead" #[.i x]) != 0)),
    ("symmetric", ← name "SSL_CIPHER_get_cipher_nid"), ("digest", ← name "SSL_CIPHER_get_digest_nid"), ("kea", ← name "SSL_CIPHER_get_kx_nid"),
    ("auth", ← name "SSL_CIPHER_get_auth_nid")])

inductive State where | nonblocking | blocking | timedOut | closed | ok
  deriving BEq

/-- Wait for the socket (`PySSL_select`). -/
def select (sock : Option Value) (write : Bool) (timeout : Int) : M State := do
  let some v := sock | return .nonblocking
  if timeout == 0 then return .nonblocking
  let s ← (← payload Sock v).get
  if timeout < 0 then return if s.timeout > 0 then .timedOut else .blocking
  if s.fd < 0 then return .closed
  let ok ← wait s.fd write (some ((← IO.monoNanosNow) + timeout.toNat))
  return if ok then .ok else .timedOut

/-- The socket of a connection, set (non-)blocking for OpenSSL; `none` for memory BIOs. -/
def sockOf (s : Ssl) (line : Nat) (closed : Bool := false) : M (Option Value) := do
  let some w := s.sock | return none
  let some v ← refGet w | textError "Underlying socket connection gone" line
  let k ← (← payload Sock v).get
  if closed && k.fd < 0 then textError "Underlying socket connection gone" line
  let nb : Int := if k.timeout ≥ 0 then 1 else 0
  for f in ["SSL_get_rbio", "SSL_get_wbio"] do discard <| c "BIO_ctrl" #[.i (← c f #[.p s.ssl]), .i 102, .i nb, .null]
  return some v
def timeoutOf (sock : Option Value) : M Int := do match sock with | some v => return (← (← payload Sock v).get).timeout | none => return 0

/-- One operation of OpenSSL, without the interpreter lock; its outcome is recorded. -/
def step (v : Value) (r : Cell Ssl) (failed : Int → Bool) (act : M Int) : M (Int × Int) := do
  let ssl := (← r.get).ssl
  let (n, e, en) ← blocking do
    let n ← act
    let en ← errno
    if failed n then return (n, ← ci "SSL_get_error" #[.p ssl, .i n], en)
    return (n, (0 : Int), (0 : Nat))
  r.modify ({ · with err := (e, en) })
  keep v
  return (n, e)

def raiseT {α : Type} (r : Cell Ssl) (cls : Value) (msg : String) : M α := do
  chain r (some (← call cls #[.str msg]))
  throw .none

/-- Repeat an operation until it is complete, waiting for the socket in between; the result of the last try. -/
partial def drive (v : Value) (r : Cell Ssl) (sock : Option Value) (failed : Int → Bool) (what : String) (l1 l2 : String) (act : M Int)
    (stop : Int → M Bool := fun _ => return false) : M (Option Int) := do
  let timeout ← timeoutOf sock
  let deadline : Int := (← IO.monoNanosNow) + timeout
  let rec go : M (Option Int) := do
    let (n, e) ← step v r failed act
    try (← signalHook.get) catch x => chain r (some x)
    let left ← if timeout > 0 then pure (deadline - (← IO.monoNanosNow)) else pure timeout
    if ← stop e then return none
    let st ← if e == 2 then select sock false left else if e == 3 then select sock true left else pure .ok
    match st with
    | .timedOut => raiseT r (excT "TimeoutError") s!"{l1}The {what} operation timed out"
    | .closed => raiseT r errT s!"{l2}Underlying socket has been closed."
    | .nonblocking => return some n
    | _ => if e == 2 || e == 3 then go else return some n
  go

def setVerify (ctx : USize) (n : Int) : M Unit := do
  let mode ← match n with | 0 => pure 0 | 1 => pure 1 | 2 => pure 3 | _ => valueError "invalid value for verify_mode"
  discard <| c "SSL_CTX_set_verify" #[.p ctx, .i mode, .p (← verifyAddr ())]

def setSession (v : Value) (x : Value) : M Unit := do
  let r ← payload Ssl v
  let s ← r.get
  if !isCls (typeOf x) sessT then typeError "Value is not a SSLSession."
  let k ← (← payload Sess x).get
  if (← (← payload Ctx s.ctx).get).ctx != (← (← payload Ctx k.ctx).get).ctx then valueError "Session refers to a different SSLContext."
  if s.server then valueError "Cannot set session for server-side SSLSocket."
  if (← ci "SSL_is_init_finished" #[.p s.ssl]) != 0 then valueError "Cannot set session after handshake."
  if (← ci "SSL_set_session" #[.p s.ssl, .p k.sess]) == 0 then lastError 2843

/-- Host name: used for SNI and for checking the certificate. -/
def configureHost (r : Cell Ssl) (ctx : Ctx) (host : ByteArray) : M Unit := do
  if host.isEmpty || host[0]! == 46 then valueError "server_hostname cannot be an empty string or start with a leading dot."
  let ssl := (← r.get).ssl
  let ip ← c "a2i_IPADDRESS" #[z host]
  if ip == 0 then clearErr
  try
    r.modify ({ · with hostname := .str (fsDecode host) })
    if ip == 0 then
      if (← c "SSL_ctrl" #[.p ssl, .i 55, .i 0, z host]) == 0 then lastError 767
    if ctx.checkHostname then
      let param ← c "SSL_get0_param" #[.p ssl]
      if ip == 0 then
        if (← ci "X509_VERIFY_PARAM_set1_host" #[.i param, z host, .i host.size]) == 0 then lastError 776
      else
        if (← ci "X509_VERIFY_PARAM_set1_ip" #[.i param, .i (← c "ASN1_STRING_get0_data" #[.i ip]), .i (← ci "ASN1_STRING_length" #[.i ip])]) == 0 then
          lastError 782
  finally if ip != 0 then discard <| c "ASN1_OCTET_STRING_free" #[.i ip]

def newSsl (ctxV : Value) (sock : Option Value) (server : Bool) (host owner session : Value) (bios : Option (USize × USize)) : M Value := do
  let hostname ← match host.prim with
    | .none | .unbound => pure none
    | .str s => do
      let b ← encodeS s "ascii" "strict"
      if b.data.contains 0 then typeError "argument must be encoded string without null bytes, not str"
      pure (some b)
    | _ => typeError s!"argument must be str, not {← typeName host}"
  let ctx ← (← payload Ctx ctxV).get
  if server && ctx.protocol == 16 then textError "Cannot create a server socket with a PROTOCOL_TLS_CLIENT context" 810
  if !server && ctx.protocol == 17 then textError "Cannot create a client socket with a PROTOCOL_TLS_SERVER context" 817
  clearErr
  let ssl := usz (← c "SSL_new" #[.p ctx.ctx])
  if ssl == 0 then lastError 842
  let v ← mkInst sslT ({ ssl, ctx := ctxV, server } : Ssl)
  let r ← payload Ssl v
  if let .obj cls d (.owned g (.opq p)) := v then
    let key ← nextKey.modifyGet fun k => (k, k + 1)
    conns.modify (·.insert ssl { kind := 0, addr := d.raw, alive := true, key, cls, own := g.addr, state := p.raw })
  let mut timeout : Int := -1
  match sock, bios with
  | some k, _ =>
    let s ← (← payload Sock k).get
    timeout := s.timeout
    discard <| c "SSL_set_fd" #[.p ssl, .i s.fd]
  | none, some (i, o) =>
    discard <| c "BIO_up_ref" #[.p i]
    discard <| c "BIO_up_ref" #[.p o]
    discard <| c "SSL_set_bio" #[.p ssl, .p i, .p o]
  | none, none => pure ()
  -- SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER | SSL_MODE_AUTO_RETRY
  discard <| c "SSL_ctrl" #[.p ssl, .i 33, .i 6, .null]
  if ctx.pha then
    if server then
      let mode ← ci "SSL_get_verify_mode" #[.p ssl]
      if mode.toNat &&& 1 != 0 then discard <| c "SSL_set_verify" #[.p ssl, .i ((mode.toNat ||| 8 : Nat) : Int), .i (← c "SSL_get_verify_callback" #[.p ssl])]
    else discard <| c "SSL_set_post_handshake_auth" #[.p ssl, .i 1]
  if let some h := hostname then configureHost r ctx h
  if sock.isSome && timeout ≥ 0 then
    for f in ["SSL_get_rbio", "SSL_get_wbio"] do discard <| c "BIO_ctrl" #[.i (← c f #[.p ssl]), .i 102, .i 1, .null]
  discard <| c (if server then "SSL_set_accept_state" else "SSL_set_connect_state") #[.p ssl]
  if let some k := sock then r.modify ({ · with sock := some (← mkWeak weakT k .none) })
  if !(owner matches .none | .unbound) then
    let w ← mkWeak weakT owner .none
    r.modify ({ · with owner := some w })
  if !(session matches .none | .unbound) then setSession v session
  keep ctxV
  return v

/-- Add the certificates found in some data. -/
def addCa (ctx : USize) (data : ByteArray) (pem : Bool) : M Unit := do
  if data.isEmpty then valueError "Empty certificate data"
  if data.size > 0x7FFFFFFF then raise "OverflowError" "Certificate data is too long."
  let b ← c "BIO_new_mem_buf" #[.b data, .i data.size]
  if b == 0 then textError "Can't allocate buffer" 3986
  try
    let store ← c "SSL_CTX_get_cert_store" #[.p ctx]
    let mut num := 0
    let mut eof := false
    repeat
      if !pem then
        if (← c "BIO_ctrl" #[.i b, .i 2, .i 0, .null]) != 0 then eof := true; break
      let cert ← if pem then c "PEM_read_bio_X509" #[.i b, .null, .i (← c "SSL_CTX_get_default_passwd_cb" #[.p ctx]), .i (← c "SSL_CTX_get_default_passwd_cb_userdata" #[.p ctx])]
        else c "d2i_X509_bio" #[.i b, .null]
      if cert == 0 then break
      let ok ← ci "X509_STORE_add_cert" #[.i store, .i cert]
      discard <| c "X509_free" #[.i cert]
      if ok == 0 then
        let e ← lastErr
        if errLib e == 11 && errReason e == 101 then clearErr else break
      num := num + 1
    let e ← lastErr
    if num == 0 then
      textError (if pem then "no start line: cadata does not contain a certificate" else "not enough data: cadata does not contain a certificate") 4035
    if (!pem && eof) || (pem && errLib e == 9 && errReason e == 108) then clearErr
    else if e != 0 then lastError 4048
    keep (.bytes data)
  finally discard <| c "BIO_free" #[.i b]

/-- Visit the objects of the certificate store of a context: 1 for certificates, 2 for revocation lists. -/
def storeObjs (ctx : USize) (f : Int → Int → M Unit) : M Unit := do
  let store ← c "SSL_CTX_get_cert_store" #[.p ctx]
  if (← ci "X509_STORE_lock" #[.i store]) == 0 then raise "MemoryError" "failed to query cert store"
  try
    for o in ← stack (← c "X509_STORE_get0_objects" #[.i store]) do f (← ci "X509_OBJECT_get_type" #[.i o]) o
  finally discard <| c "X509_STORE_unlock" #[.i store]

def hexL (n : Int) : String := String.ofList (Nat.toDigits 16 (if n < 0 then (n + 2 ^ 32).toNat else n.toNat))
def ciphers : String := "@SECLEVEL=2:ECDH+AESGCM:ECDH+CHACHA20:ECDH+AES:DHE+AES:!aNULL:!eNULL:!aDSS:!SHA1:!AESCCM"
def bitAnd (a b : Nat) : Nat := a &&& b
/-- The bits of `a` that are not in `b`. -/
def without (a b : Nat) : Nat := a ^^^ (a &&& b)

def fsArg (v : Value) (bad : String) : M (Option ByteArray) := do
  if v matches .none | .unbound then return none
  try return some (← pathOf v "path").b
  catch e => if ← isExc e "TypeError" then typeError bad else throw e

-- ============================================================
-- Contexts
-- ============================================================

initialize do
  let cell (v : Value) : M (Cell Ctx) := payload Ctx v
  let get (v : Value) : M Ctx := do (← cell v).get
  regStatic ctxT "__new__" fun a kw => do
    if !kw.isEmpty && isCls a[0]! ctxT then typeError "_SSLContext() takes no keyword arguments"
    if a.size != 2 then typeError s!"_SSLContext expected 1 argument, got {a.size - 1}"
    let proto ← cInt a[1]!
    let dep (n : String) : M Unit := issue "DeprecationWarning" s!"ssl.{n} is deprecated" 2
    let method ← match proto with
      | 1 => do if (← sym? "SSLv3_method").isSome then dep "PROTOCOL_SSLv3"
                pure "SSLv3_method"
      | 2 => do dep "PROTOCOL_TLS"; pure "TLS_method"
      | 3 => do dep "PROTOCOL_TLSv1"; pure "TLSv1_method"
      | 4 => do dep "PROTOCOL_TLSv1_1"; pure "TLSv1_1_method"
      | 5 => do dep "PROTOCOL_TLSv1_2"; pure "TLSv1_2_method"
      | 16 => pure "TLS_client_method"
      | 17 => pure "TLS_server_method"
      | _ => pure "-"
    let some m ← c? method #[] | valueError s!"invalid or unsupported protocol version {proto}"
    let ctx := usz (← c "SSL_CTX_new" #[.i m])
    if ctx == 0 then lastError 3094
    let v ← mkInst a[0]! ({ ctx, protocol := proto, checkHostname := proto == 16 } : Ctx)
    setVerify ctx (if proto == 16 then 2 else 0)
    -- SSL_OP_ALL, NO_SSLv3, NO_COMPRESSION, CIPHER_SERVER_PREFERENCE
    discard <| c "SSL_CTX_set_options" #[.p ctx, .i ((0x80000050 ||| 0x20000 ||| 0x400000 ||| (if proto == 1 then 0 else 0x2000000) : Nat) : Int)]
    if (← ci "SSL_CTX_set_cipher_list" #[.p ctx, z ciphers.toUTF8]) == 0 then
      clearErr
      throw (← call errT #[.str "No cipher can be selected."])
    if proto == 2 || proto > 15 then
      if (← c "SSL_CTX_ctrl" #[.p ctx, .i 123, .i 0x303, .null]) == 0 then
        clearErr
        valueError "Failed to set minimum protocol 0x303"
    -- SSL_MODE_RELEASE_BUFFERS
    discard <| c "SSL_CTX_ctrl" #[.p ctx, .i 33, .i 0x10, .null]
    discard <| c "SSL_CTX_set_session_id_context" #[.p ctx, z "Python".toUTF8, .i 7]
    let param ← c "SSL_CTX_get0_param" #[.p ctx]
    discard <| c "X509_VERIFY_PARAM_set_flags" #[.i param, .i 0x8000]
    discard <| c "X509_VERIFY_PARAM_set_hostflags" #[.i param, .i 4]
    discard <| c "SSL_CTX_set_post_handshake_auth" #[.p ctx, .i 0]
    return v
  regS ctxT "__del__" "" fun v _ => do
    let r ← cell v
    let s ← r.get
    if s.ctx != 0 then
      r.set { s with ctx := 0, alpn := 0, msgCb := .none, sniCb := .none, keylogBio := 0 }
      -- connections moved to another context may keep this one
      discard <| c "SSL_CTX_callback_ctrl" #[.p s.ctx, .i 53, .null]
      if s.keylogBio != 0 then
        discard <| c "SSL_CTX_set_keylog_callback" #[.p s.ctx, .null]
        discard <| c "BIO_free_all" #[.p s.keylogBio]
      discard <| c "SSL_CTX_set_alpn_select_cb" #[.p s.ctx, .null, .null]
      discard <| c "SSL_CTX_free" #[.p s.ctx]
      if s.alpn != 0 then discard <| c "free" #[.p s.alpn]
    return .none
  regS ctxT "set_ciphers" "cipherlist, /" fun v a => do
    let .str s := a[0]!.prim | typeError s!"set_ciphers() argument must be str, not {← typeName a[0]!}"
    if (← ci "SSL_CTX_set_cipher_list" #[.p (← get v).ctx, z (← noNul (← encodeS s "utf-8" "strict"))]) == 0 then
      clearErr
      throw (← call errT #[.str "No cipher can be selected."])
    return .none
  regS ctxT "get_ciphers" "" fun v _ => do
    let ssl ← c "SSL_new" #[.p (← get v).ctx]
    if ssl == 0 then lastError 3293
    try mkList (← (← stack (← c "SSL_get_ciphers" #[.i ssl])).mapM cipherDict)
    finally discard <| c "SSL_free" #[.i ssl]
  regS ctxT "_set_alpn_protocols" "protos, /" fun v a => do
    let b ← bytesArg a[0]!
    let r ← cell v
    let s ← r.get
    let p := usz (← c "malloc" #[.i (b.size + 5)])
    memWrite p (leBytes b.size 4 ++ b)
    if (← ci "SSL_CTX_set_alpn_protos" #[.p s.ctx, .b b, .i b.size]) != 0 then
      discard <| c "free" #[.p p]
      raise "MemoryError" ""
    discard <| c "SSL_CTX_set_alpn_select_cb" #[.p s.ctx, .p (← alpnAddr ()), .p p]
    r.set { s with alpn := p }
    if s.alpn != 0 then discard <| c "free" #[.p s.alpn]
    return .none
  -- attributes
  regGet ctxT "check_hostname" (fun v => return .bool (← get v).checkHostname) (some fun v x => do
    let b ← truthy x
    let r ← cell v
    let s ← r.get
    if b && (← ci "SSL_CTX_get_verify_mode" #[.p s.ctx]) == 0 then setVerify s.ctx 2
    r.modify ({ · with checkHostname := b }))
  regGet ctxT "_host_flags" (fun v => return .int (← get v).hostflags) (some fun v x => do
    let n ← index x
    let n := (n % 0x100000000).toNat
    let r ← cell v
    r.modify ({ · with hostflags := n })
    discard <| c "X509_VERIFY_PARAM_set_hostflags" #[.i (← c "SSL_CTX_get0_param" #[.p (← r.get).ctx]), .i n])
  let setMin (max : Bool) (v x : Value) : M Unit := do
    let n ← index x
    if n > 0x7FFFFFFF then raise "OverflowError" "Option is too long"
    let s ← get v
    if !([2, 16, 17] : List Int).contains s.protocol then valueError "The context's protocol doesn't support modification of highest and lowest version."
    match n with
    | 0x300 => issue "DeprecationWarning" "ssl.TLSVersion.SSLv3 is deprecated" 2
    | 0x301 => issue "DeprecationWarning" "ssl.TLSVersion.TLSv1 is deprecated" 2
    | 0x302 => issue "DeprecationWarning" "ssl.TLSVersion.TLSv1_1 is deprecated" 2
    | -2 | -1 | 0x303 | 0x304 => pure ()
    | _ => valueError s!"Unsupported TLS/SSL version 0x{hexL n}"
    let n := if max then (if n == -1 then 0 else if n == -2 then 0x301 else n) else (if n == -2 then 0 else if n == -1 then 0x304 else n)
    if (← c "SSL_CTX_ctrl" #[.p s.ctx, .i (if max then 124 else 123), .i n, .null]) == 0 then
      clearErr
      valueError s!"Unsupported protocol version 0x{hexL n}"
  regGet ctxT "minimum_version" (fun v => do
    let n ← c "SSL_CTX_ctrl" #[.p (← get v).ctx, .i 130, .i 0, .null]
    return .int (if n == 0 then -2 else n)) (some (setMin false))
  regGet ctxT "maximum_version" (fun v => do
    let n ← c "SSL_CTX_ctrl" #[.p (← get v).ctx, .i 131, .i 0, .null]
    return .int (if n == 0 then -1 else n)) (some (setMin true))
  regGet ctxT "keylog_filename" (fun v => return (← get v).keylogName) (some fun v x => do
    let r ← cell v
    let s ← r.get
    discard <| c "SSL_CTX_set_keylog_callback" #[.p s.ctx, .null]
    r.set { s with keylogName := .none, keylogBio := 0 }
    if s.keylogBio != 0 then discard <| c "BIO_free_all" #[.p s.keylogBio]
    if x matches .none then return
    let p ← pathOf x "open"
    audit "open" #[x, .str "a", .int 0]
    let f ← c "fopen" #[z p.b, z "a".toUTF8]
    if f == 0 then osErr x
    let b ← c "BIO_new_fp" #[.i f, .i 0x11]
    if b == 0 then throw (← call errT #[.str "Can't malloc memory for keylog file"])
    r.modify ({ · with keylogName := x, keylogBio := usz b })
    if (← c "BIO_ctrl" #[.i b, .i 133, .i 0, .null]) == 0 then
      discard <| c "BIO_puts" #[.i b, z "# TLS secrets log file, generated by OpenSSL / Python\n".toUTF8]
      discard <| c "BIO_ctrl" #[.i b, .i 11, .i 0, .null]
    discard <| c "SSL_CTX_set_keylog_callback" #[.p s.ctx, .p (← keylogAddr ())])
  regGet ctxT "_msg_callback" (fun v => return (← get v).msgCb) (some fun v x => do
    let r ← cell v
    r.modify ({ · with msgCb := .none })
    let set (p : USize) : M Unit := do discard <| c "SSL_CTX_set_msg_callback" #[.p (← r.get).ctx, .p p]
    if x matches .none then set 0
    else
      if !(← isCallable x) then set 0; typeError "not a callable object"
      r.modify ({ · with msgCb := x })
      set (← msgAddr ()))
  regGet ctxT "sni_callback" (fun v => return (← get v).sniCb) (some fun v x => do
    let r ← cell v
    if (← r.get).protocol == 16 then valueError "sni_callback cannot be set on TLS_CLIENT context"
    r.modify ({ · with sniCb := .none })
    let set (p : USize) : M Unit := do discard <| c "SSL_CTX_callback_ctrl" #[.p (← r.get).ctx, .i 53, .p p]
    if x matches .none then set 0
    else
      if !(← isCallable x) then set 0; typeError "not a callable object"
      r.modify ({ · with sniCb := x })
      set (← sniAddr ()))
  regGet ctxT "num_tickets" (fun v => do return .int (← c "SSL_CTX_get_num_tickets" #[.p (← get v).ctx])) (some fun v x => do
    let n ← index x
    if n < 0 then valueError "value must be non-negative"
    let s ← get v
    if s.protocol != 17 then valueError "SSLContext is not a server context."
    if (← ci "SSL_CTX_set_num_tickets" #[.p s.ctx, .i n]) != 1 then valueError "failed to set num tickets.")
  regGet ctxT "options" (fun v => do return .int ((← c "SSL_CTX_get_options" #[.p (← get v).ctx]) % 2 ^ 64)) (some fun v x => do
    let .int n := (match x with | .bool b => Value.int (if b then 1 else 0) | x => x.prim) | typeError s!"must be int, not {← typeName x}"
    if n < 0 then raise "OverflowError" "can't convert negative int to unsigned"
    if n ≥ 2 ^ 64 then raise "OverflowError" "int too big to convert"
    let s ← get v
    let old := ((← c "SSL_CTX_get_options" #[.p s.ctx]) % 2 ^ 64).toNat
    let clear := without old n.toNat
    let set := without n.toNat old
    if bitAnd set 0x3E000000 != 0 then issue "DeprecationWarning" "ssl.OP_NO_SSL*/ssl.OP_NO_TLS* options are deprecated" 2
    if clear != 0 then discard <| c "SSL_CTX_clear_options" #[.p s.ctx, .i clear]
    if set != 0 then discard <| c "SSL_CTX_set_options" #[.p s.ctx, .i set])
  regGet ctxT "post_handshake_auth" (fun v => return .bool (← get v).pha) (some fun v x => do
    let b ← truthy x
    (← cell v).modify ({ · with pha := b }))
  regGet ctxT "protocol" fun v => return .int (← get v).protocol
  regGet ctxT "security_level" fun v => do return .int (← ci "SSL_CTX_get_security_level" #[.p (← get v).ctx])
  regGet ctxT "verify_flags" (fun v => do return .int (← c "X509_VERIFY_PARAM_get_flags" #[.i (← c "SSL_CTX_get0_param" #[.p (← get v).ctx])])) (some fun v x => do
    let n := ((← index x) % 2 ^ 64).toNat
    let param ← c "SSL_CTX_get0_param" #[.p (← get v).ctx]
    let old := (← c "X509_VERIFY_PARAM_get_flags" #[.i param]).toNat
    let clear := without old n
    let set := without n old
    if clear != 0 then if (← ci "X509_VERIFY_PARAM_clear_flags" #[.i param, .i clear]) == 0 then lastError 3447
    if set != 0 then if (← ci "X509_VERIFY_PARAM_set_flags" #[.i param, .i set]) == 0 then lastError 3453)
  regGet ctxT "verify_mode" (fun v => do
    match bitAnd (← ci "SSL_CTX_get_verify_mode" #[.p (← get v).ctx]).toNat 3 with
    | 0 => return .int 0
    | 1 => return .int 1
    | 3 => return .int 2
    | _ => throw (← call errT #[.str "invalid return value from SSL_CTX_get_verify_mode"])) (some fun v x => do
    let n ← cInt x
    let s ← get v
    if n == 0 && s.checkHostname then valueError "Cannot set verify_mode to CERT_NONE when check_hostname is enabled."
    setVerify s.ctx n)
  -- certificates
  regS ctxT "load_cert_chain" "certfile, keyfile=None, password=None" fun v a => do
    clearErr
    let some cert ← fsArg a[0]! "certfile should be a valid filesystem path" | typeError "certfile should be a valid filesystem path"
    let key ← fsArg a[1]! "keyfile should be a valid filesystem path"
    let ctx := (← get v).ctx
    let pw ← mkCell ({} : Pw)
    let asked := !(a[2]! matches .none | .unbound)
    if asked then
      if ← isCallable a[2]! then pw.set { callable := a[2]! }
      else pw.set { password := ← pwBytes a[2]! "password should be a string or callable" }
    let oldCb ← c "SSL_CTX_get_default_passwd_cb" #[.p ctx]
    let oldArg ← c "SSL_CTX_get_default_passwd_cb_userdata" #[.p ctx]
    let id := (← pws.get).2
    pws.modify fun (m, n) => (m.insert id pw, n + 1)
    if asked then
      discard <| c "SSL_CTX_set_default_passwd_cb" #[.p ctx, .p (← pwAddr ())]
      discard <| c "SSL_CTX_set_default_passwd_cb_userdata" #[.p ctx, .p id]
    try
      let tried (r : Int) (line : Nat) (sys : Bool := true) : M Unit := do
        let e ← errno
        if int32 r == 1 then return
        if let some x := (← pw.get).error then clearErr; throw x
        if sys && e != 0 then clearErr; osErrN e
        lastError line
      tried (← blocking (c "SSL_CTX_use_certificate_chain_file" #[.p ctx, z cert])) 3916
      tried (← blocking (c "SSL_CTX_use_PrivateKey_file" #[.p ctx, z (key.getD cert), .i 1])) 3937
      tried (← blocking (c "SSL_CTX_check_private_key" #[.p ctx])) 3945 false
    finally
      discard <| c "SSL_CTX_set_default_passwd_cb" #[.p ctx, .i oldCb]
      discard <| c "SSL_CTX_set_default_passwd_cb_userdata" #[.p ctx, .i oldArg]
      pws.modify fun (m, n) => (m.erase id, n)
    keep v
    return .none
  regS ctxT "load_verify_locations" "cafile=None, capath=None, cadata=None" fun v a => do
    let none' (x : Value) : Bool := x matches .none | .unbound
    if none' a[0]! && none' a[1]! && none' a[2]! then typeError "cafile, capath and cadata cannot be all omitted"
    let file ← fsArg a[0]! "cafile should be a valid filesystem path"
    let dir ← fsArg a[1]! "capath should be a valid filesystem path"
    let ctx := (← get v).ctx
    let bad {α : Type} : M α := typeError "cadata should be an ASCII string or a bytes-like object"
    match a[2]!.prim with
    | .none | .unbound => pure ()
    | .str s =>
      if s.any (fun (x : Char) => x.toNat ≥ 128) then bad
      addCa ctx s.toUTF8 true
    | x => match ← bytesOf? x with
      | some b => addCa ctx b false
      | none => bad
    if file.isSome || dir.isSome then
      let arg (x : Option ByteArray) : Arg := match x with | some b => z b | none => .null
      let r := int32 (← blocking (c "SSL_CTX_load_verify_locations" #[.p ctx, arg file, arg dir]))
      if r != 1 then
        let e ← errno
        if e != 0 then clearErr; osErrN e
        lastError 4167
    keep v
    return .none
  regS ctxT "load_dh_params" "path, /" fun v a => do
    let p ← pathOf a[0]! "open"
    audit "open" #[a[0]!, .str "rb", .int 0]
    let f ← c "fopen" #[z p.b, z "rb".toUTF8]
    if f == 0 then osErr a[0]!
    let dh ← blocking (c "PEM_read_DHparams" #[.i f, .null, .null, .null])
    let e ← errno
    discard <| c "fclose" #[.i f]
    if dh == 0 then
      if e != 0 then clearErr; osErrN e a[0]!
      lastError 4221
    let r ← c "SSL_CTX_ctrl" #[.p (← get v).ctx, .i 3, .i 0, .i dh]
    discard <| c "DH_free" #[.i dh]
    if r == 0 then lastError 4227
    return .none
  regS ctxT "_wrap_socket" "sock, server_side, server_hostname=None, *, owner=None, session=None" fun v a => do
    if !(← isInstance a[0]! sockT) then typeError s!"_wrap_socket() argument 'sock' must be _socket.socket, not {← typeName a[0]!}"
    newSsl v (some a[0]!) (← truthy a[1]!) a[2]! a[3]! a[4]! none
  regS ctxT "_wrap_bio" "incoming, outgoing, server_side, server_hostname=None, *, owner=None, session=None" fun v a => do
    for (n, x) in [("incoming", a[0]!), ("outgoing", a[1]!)] do
      if !(← isInstance x bioT) then typeError s!"_wrap_bio() argument '{n}' must be _ssl.MemoryBIO, not {← typeName x}"
    let b ← newSsl v none (← truthy a[2]!) a[3]! a[4]! a[5]! (some ((← (← payload Mbio a[0]!).get).bio, (← (← payload Mbio a[1]!).get).bio))
    keep a[0]!
    keep a[1]!
    return b
  regS ctxT "session_stats" "" fun v _ => do
    let ctx := (← get v).ctx
    let ks : List (String × Int) := [("number", 20), ("connect", 21), ("connect_good", 22), ("connect_renegotiate", 23), ("accept", 24), ("accept_good", 25),
      ("accept_renegotiate", 26), ("hits", 27), ("misses", 29), ("timeouts", 30), ("cache_full", 31)]
    mkDict (Dict.ofStrs (← ks.mapM fun (k, n) => return (k, Value.int (← c "SSL_CTX_ctrl" #[.p ctx, .i n, .i 0, .null]))))
  regS ctxT "set_default_verify_paths" "" fun v _ => do
    if int32 (← blocking (c "SSL_CTX_set_default_verify_paths" #[.p (← get v).ctx])) == 0 then lastError 4363
    return .none
  regS ctxT "set_ecdh_curve" "name, /" fun v a => do
    let p ← pathOf a[0]! "set_ecdh_curve"
    let nid ← ci "OBJ_sn2nid" #[z p.b]
    if nid == 0 then valueError s!"unknown elliptic curve name {← reprV a[0]!}"
    if (← c "SSL_CTX_ctrl" #[.p (← get v).ctx, .i 91, .i 1, .b (leBytes nid 4)]) == 0 then lastError 4402
    return .none
  regS ctxT "cert_store_stats" "" fun v _ => do
    let n ← mkCell ((0, 0, 0) : Int × Int × Int)
    storeObjs (← get v).ctx fun kind o => do
      if kind == 1 then
        let ca ← ci "X509_check_ca" #[.i (← c "X509_OBJECT_get0_X509" #[.i o])]
        n.modify fun (x, r, k) => (x + 1, r, if ca != 0 then k + 1 else k)
      else if kind == 2 then n.modify fun (x, r, k) => (x, r + 1, k)
    let (x, r, k) ← n.get
    mkDict (Dict.ofStrs [("x509", .int x), ("crl", .int r), ("x509_ca", .int k)])
  regS ctxT "get_ca_certs" "binary_form=False" fun v a => do
    let bin ← optBool a[0]! false
    let out ← mkCell (#[] : Array Value)
    storeObjs (← get v).ctx fun kind o => do
      if kind == 1 then
        let x ← c "X509_OBJECT_get0_X509" #[.i o]
        if (← ci "X509_check_ca" #[.i x]) != 0 then
          let d ← if bin then certDer x else decodeCert x
          out.modify (·.push d)
    mkList (← out.get)

-- ============================================================
-- Methods of the connections, buffers, sessions and certificates
-- ============================================================

initialize do
  for (t, n) in [(sslT, "_SSLSocket"), (sessT, "SSLSession"), (certT, "Certificate")] do
    regStatic t "__new__" fun _ _ => typeError s!"cannot create '_ssl.{n}' instances"
  let cell (v : Value) : M (Cell Ssl) := payload Ssl v
  let get (v : Value) : M Ssl := do (← cell v).get
  regS sslT "__del__" "" fun v _ => do
    let r ← cell v
    let s ← r.get
    if s.ssl != 0 then
      conns.modify (·.erase s.ssl)
      r.set { s with ssl := 0 }
      -- SSL_SENT_SHUTDOWN
      discard <| c "SSL_set_shutdown" #[.p s.ssl, .i (((← ci "SSL_get_shutdown" #[.p s.ssl]).toNat ||| 1 : Nat) : Int)]
      discard <| c "SSL_free" #[.p s.ssl]
    return .none
  regS sslT "do_handshake" "" fun v _ => do
    let r ← cell v
    let s ← r.get
    let sock ← sockOf s 952
    let some n ← drive v r sock (· < 1) "handshake" "_ssl.c:993: " "_ssl.c:997: " (ci "SSL_do_handshake" #[.p s.ssl]) | return .none
    if n < 1 then setError r n 1011
    chain r none
    return .none
  regS sslT "write" "b, /" fun v a => do
    let b ← bytesArg a[0]!
    let r ← cell v
    let s ← r.get
    let sock ← sockOf s 2356
    match ← select sock true (← timeoutOf sock) with
    | .timedOut => raiseT r (excT "TimeoutError") "The write operation timed out"
    | .closed => raiseT r errT "Underlying socket has been closed."
    | _ => pure ()
    let cnt ← room 8
    let some n ← drive v r sock (· == 0) "write" "" "" (ci "SSL_write_ex" #[.p s.ssl, .b b, .i b.size, .b cnt]) | return .none
    if n == 0 then setError r n 2428
    chain r none
    return .int (u64 cnt 0)
  regS sslT "pending" "" fun v _ => do
    let r ← cell v
    let s ← r.get
    let (n, _) ← step v r (· < 0) (ci "SSL_pending" #[.p s.ssl])
    if n < 0 then setError r n 2458
    return .int n
  reg sslT "read" fun a kw => do
    if !kw.isEmpty then typeError "_SSLSocket.read() takes no keyword arguments"
    if a.size < 2 || a.size > 3 then typeError "_ssl._SSLSocket.read requires 1 to 2 arguments"
    let v := a[0]!
    let r ← cell v
    let s ← r.get
    let mut len ← ssize a[1]!
    let dest ← match a[2]? with
      | some b => some <$> (try needWritable b catch e =>
          if ← isExc e "TypeError" then typeError s!"read() argument 2 must be read-write bytes-like object, not {← typeName b}" else throw e)
      | none => pure none
    if dest.isNone && len < 0 then valueError "size should not be negative"
    let sock ← sockOf s 2499
    if let some m := dest then
      if len ≤ 0 || len > m.nbytes then
        len := m.nbytes
        if len > 0x7FFFFFFF then raise "OverflowError" "maximum length can't fit in a C 'int'"
        if len == 0 then return .int 0
    else if len == 0 then return .bytes .empty
    let b ← room len.toNat
    let cnt ← room 8
    let n ← drive v r sock (· == 0) "read" "" "" (ci "SSL_read_ex" #[.p s.ssl, .b b, .i len, .b cnt]) fun e =>
      if e == 6 then return (← ci "SSL_get_shutdown" #[.p s.ssl]) == 2 else return false
    let got ← match n with
      | none => pure 0
      | some n => do
        if n == 0 then setError r n 2581
        chain r none
        pure (u64 cnt 0)
    let b := if got == b.size then b else b.extract 0 got
    match dest with
    | some m => m.write b; return .int got
    | none => return .bytes b
  regS sslT "shutdown" "" fun v _ => do
    let r ← cell v
    let s ← r.get
    let sock ← sockOf s 2627 true
    let timeout ← timeoutOf sock
    let deadline : Int := (← IO.monoNanosNow) + timeout
    let mut zeros := 0
    let mut ret : Int := 0
    repeat do
      if (← r.get).seenZero then discard <| c "SSL_set_read_ahead" #[.p s.ssl, .i 0]
      let (n, e) ← step v r (· < 0) (ci "SSL_shutdown" #[.p s.ssl])
      ret := n
      if n > 0 then break
      if n == 0 then
        zeros := zeros + 1
        if zeros > 1 then break
        r.modify ({ · with seenZero := true })
        continue
      let left ← if timeout > 0 then pure (deadline - (← IO.monoNanosNow)) else pure timeout
      if e != 2 && e != 3 then break
      match ← select sock (e == 3) left with
      | .timedOut => raiseT r (excT "TimeoutError") s!"The {if e == 2 then "read" else "write"} operation timed out"
      | .ok => pure ()
      | _ => break
    if ret < 0 then setError r ret 2707
    chain r none
    return sock.getD .none
  regS sslT "getpeercert" "binary_mode=False, /" fun v a => do
    let s ← get v
    if (← ci "SSL_is_init_finished" #[.p s.ssl]) == 0 then valueError "handshake not done yet"
    let p ← c "SSL_get1_peer_certificate" #[.p s.ssl]
    if p == 0 then return .none
    try
      if ← optBool a[0]! false then certDer p
      else if (← ci "SSL_CTX_get_verify_mode" #[.i (← c "SSL_get_SSL_CTX" #[.p s.ssl])]).toNat &&& 1 == 0 then mkDict .empty
      else decodeCert p
    finally discard <| c "X509_free" #[.i p]
  regS sslT "get_verified_chain" "" fun v _ => do
    let x ← c "SSL_get0_verified_chain" #[.p (← get v).ssl]
    if x == 0 then return .none
    mkList (← certStack x)
  regS sslT "get_unverified_chain" "" fun v _ => do
    let s ← get v
    let x ← c "SSL_get_peer_cert_chain" #[.p s.ssl]
    if x == 0 then return .none
    let l ← certStack x
    if !s.server then return ← mkList l
    let p ← c "SSL_get1_peer_certificate" #[.p s.ssl]
    mkList (#[← if p == 0 then pure Value.none else newCert p false] ++ l)
  regS sslT "shared_ciphers" "" fun v _ => do
    let s ← get v
    let mine ← c "SSL_get_ciphers" #[.p s.ssl]
    if mine == 0 then return .none
    let theirs ← c "SSL_get_client_ciphers" #[.p s.ssl]
    if theirs == 0 then return .none
    let l ← (← stack mine).filterM fun x => return (← ci "OPENSSL_sk_find" #[.i theirs, .i x]) ≥ 0
    mkList (← l.mapM cipherTuple)
  regS sslT "cipher" "" fun v _ => do
    let x ← c "SSL_get_current_cipher" #[.p (← get v).ssl]
    if x == 0 then return .none
    cipherTuple x
  regS sslT "version" "" fun v _ => do
    let s ← get v
    if (← ci "SSL_is_init_finished" #[.p s.ssl]) == 0 then return .none
    match ← cstrV (← c "SSL_get_version" #[.p s.ssl]) with
    | .str "unknown" => return .none
    | x => return x
  regS sslT "selected_alpn_protocol" "" fun v _ => do
    let p ← room 8
    let n ← room 4
    discard <| c "SSL_get0_alpn_selected" #[.p (← get v).ssl, .b p, .b n]
    if u64 p 0 == 0 then return .none
    utf8 (← memRead (u64 p 0).toUSize (u32 n 0))
  regS sslT "compression" "" fun v _ => do
    let m ← c "SSL_get_current_compression" #[.p (← get v).ssl]
    if m == 0 then return .none
    let t ← ci "COMP_get_type" #[.i m]
    if t == 0 then return .none
    cstrV (← c "OBJ_nid2sn" #[.i t])
  regS sslT "get_channel_binding" "cb_type='tls-unique'" fun v a => do
    let kind ← match a[0]!.prim with
      | .unbound => pure "tls-unique"
      | .str s => pure s
      | _ => typeError s!"get_channel_binding() argument 'cb_type' must be str, not {← typeName a[0]!}"
    if kind != "tls-unique" then valueError s!"'{kind}' channel binding type not implemented"
    let s ← get v
    let b ← room 128
    let own := ((← ci "SSL_session_reused" #[.p s.ssl]) != 0) != !s.server
    let n ← c (if own then "SSL_get_finished" else "SSL_get_peer_finished") #[.p s.ssl, .b b, .i 128]
    if n == 0 then return .none
    return .bytes (b.extract 0 n.toNat)
  regS sslT "verify_client_post_handshake" "" fun v _ => do
    if (← ci "SSL_verify_client_post_handshake" #[.p (← get v).ssl]) == 0 then lastError 2782
    return .none
  regGet sslT "context" (fun v => return (← get v).ctx) (some fun v x => do
    if !(← isInstance x ctxT) then typeError "The value must be a SSLContext"
    let r ← cell v
    r.modify ({ · with ctx := x })
    let k ← (← payload Ctx x).get
    let ssl := (← r.get).ssl
    discard <| c "SSL_set_SSL_CTX" #[.p ssl, .p k.ctx]
    discard <| c "SSL_set_msg_callback" #[.p ssl, .p (← if k.msgCb matches .none then pure 0 else msgAddr ())])
  regGet sslT "server_side" fun v => return .bool (← get v).server
  regGet sslT "server_hostname" fun v => return (← get v).hostname
  regGet sslT "owner" (fun v => do
    match (← get v).owner with
    | none => return .none
    | some w => return (← refGet w).getD .none) (some fun v x => do
    let w ← mkWeak weakT x .none
    (← cell v).modify ({ · with owner := some w }))
  regGet sslT "session" (fun v => do
    let s ← get v
    let p ← c "SSL_get1_session" #[.p s.ssl]
    if p == 0 then return .none
    mkInst sessT ({ sess := usz p, ctx := s.ctx } : Sess)) (some setSession)
  regGet sslT "session_reused" fun v => do return .bool ((← ci "SSL_session_reused" #[.p (← get v).ssl]) != 0)
  -- memory buffers
  let bio (v : Value) : M (Cell Mbio) := payload Mbio v
  let pend (v : Value) : M Int := do c "BIO_ctrl_pending" #[.p (← (← bio v).get).bio]
  regStatic bioT "__new__" fun a kw => do
    if isCls a[0]! bioT && (a.size > 1 || !kw.isEmpty) then
      typeError (if kw.isEmpty then s!"MemoryBIO expected 0 arguments, got {a.size - 1}" else "MemoryBIO() takes no keyword arguments")
    let b ← newBio
    -- an empty buffer is not the end
    discard <| c "BIO_set_flags" #[.p b, .i 9]
    discard <| c "BIO_ctrl" #[.p b, .i 130, .i (-1), .null]
    mkInst a[0]! ({ bio := b } : Mbio)
  regS bioT "__del__" "" fun v _ => do
    let r ← bio v
    let s ← r.get
    r.set { s with bio := 0 }
    if s.bio != 0 then discard <| c "BIO_free" #[.p s.bio]
    return .none
  regGet bioT "pending" fun v => return .int (← pend v)
  regGet bioT "eof" fun v => do return .bool ((← pend v) == 0 && (← (← bio v).get).eof)
  regS bioT "read" "size=-1, /" fun v a => do
    let n ← if a[0]! matches .unbound then pure (-1) else cInt a[0]!
    let avail := min (← pend v) 0x7FFFFFFF
    let n := if n < 0 || n > avail then avail else n
    if n == 0 then return .bytes .empty
    let b ← room n.toNat
    let k ← ci "BIO_read" #[.p (← (← bio v).get).bio, .b b, .i n]
    if k < 0 then lastError 4917
    return .bytes (b.extract 0 k.toNat)
  regS bioT "write" "b, /" fun v a => do
    let b ← bytesArg a[0]!
    if b.size > 0x7FFFFFFF then raise "OverflowError" "string longer than 2147483647 bytes"
    let s ← (← bio v).get
    if s.eof then throw (← call errT #[.str "cannot write() after write_eof()"])
    let n ← ci "BIO_write" #[.p s.bio, .b b, .i b.size]
    if n < 0 then
      if b.isEmpty then clearErr; return .int 0
      lastError 4963
    return .int n
  regS bioT "write_eof" "" fun v _ => do
    let r ← bio v
    r.modify ({ · with eof := true })
    let b := (← r.get).bio
    discard <| c "BIO_clear_flags" #[.p b, .i 15]
    discard <| c "BIO_ctrl" #[.p b, .i 130, .i 0, .null]
    return .none
  -- sessions
  let sess (v : Value) : M USize := do return (← (← payload Sess v).get).sess
  let sid (v : Value) : M ByteArray := do
    let n ← room 4
    let p ← c "SSL_SESSION_get_id" #[.p (← sess v), .b n]
    memRead (usz p) (u32 n 0)
  regS sessT "__del__" "" fun v _ => do
    let r ← payload Sess v
    let s ← r.get
    r.set { s with sess := 0 }
    if s.sess != 0 then discard <| c "SSL_SESSION_free" #[.p s.sess]
    return .none
  regS sessT "__eq__" "value, /" fun v a => do
    if !isCls (typeOf a[0]!) sessT then return .notImpl
    return .bool ((← sid v) == (← sid a[0]!))
  regS sessT "__ne__" "value, /" fun v a => do
    if !isCls (typeOf a[0]!) sessT then return .notImpl
    return .bool ((← sid v) != (← sid a[0]!))
  regV sessT "__hash__" .none
  regGet sessT "has_ticket" fun v => do return .bool ((← ci "SSL_SESSION_has_ticket" #[.p (← sess v)]) != 0)
  regGet sessT "id" fun v => return .bytes (← sid v)
  regGet sessT "ticket_lifetime_hint" fun v => do return .int (← c "SSL_SESSION_get_ticket_lifetime_hint" #[.p (← sess v)])
  regGet sessT "time" fun v => do return .int (← c "SSL_SESSION_get_time" #[.p (← sess v)])
  regGet sessT "timeout" fun v => do return .int (← c "SSL_SESSION_get_timeout" #[.p (← sess v)])
  -- certificates
  let cert (v : Value) : M USize := do (← payload USize v).get
  regS certT "__del__" "" fun v _ => do
    let r ← payload USize v
    let p ← r.get
    r.set 0
    if p != 0 then discard <| c "X509_free" #[.p p]
    return .none
  regS certT "public_bytes" "format=Encoding.PEM" fun v a => do
    let f ← if a[0]! matches .unbound then pure 1 else cInt a[0]!
    let fn ← match f with | 1 => pure "PEM_write_bio_X509" | 0x101 => pure "PEM_write_bio_X509_AUX" | 2 => pure "i2d_X509_bio" | _ => valueError "Unsupported format"
    let x ← cert v
    let b ← written fun b => do if (← ci fn #[.p b, .p x]) != 1 then lastError 66
    keep v
    if f == 2 then return .bytes b
    utf8 b
  regS certT "get_info" "" fun v _ => do
    let d ← decodeCert (toI (← cert v))
    keep v
    return d
  regS certT "__repr__" "" fun v _ => do
    let x ← cert v
    let b ← written fun b => do
      -- XN_FLAG_RFC2253
      if (← ci "X509_NAME_print_ex" #[.p b, .i (← c "X509_get_subject_name" #[.p x]), .i 0, .i 0x1110317]) ≤ 0 then lastError 137
    keep v
    let .str s ← utf8 b | return .none
    return .str s!"<_ssl.Certificate '{s}'>"
  regS certT "__hash__" "" fun v _ => do
    let h ← c "X509_subject_name_hash" #[.p (← cert v)]
    return .int (h % 0x100000000)
  let same (v x : Value) : M Bool := do return (← ci "X509_cmp" #[.p (← cert v), .p (← cert x)]) == 0
  regS certT "__eq__" "value, /" fun v a => do
    if !isCls (typeOf a[0]!) certT then return .notImpl
    return .bool (← same v a[0]!)
  regS certT "__ne__" "value, /" fun v a => do
    if !isCls (typeOf a[0]!) certT then return .notImpl
    return .bool (!(← same v a[0]!))
  regS errT "__str__" "" fun v _ => do
    if let .str s := ← excField v "strerror" then return .str s
    return .str (← strV (← getattr v "args"))

-- ============================================================
-- The module
-- ============================================================

def constText : String := "ALERT_DESCRIPTION_CLOSE_NOTIFY=0 ALERT_DESCRIPTION_UNEXPECTED_MESSAGE=10 ALERT_DESCRIPTION_BAD_RECORD_MAC=20 \
  ALERT_DESCRIPTION_RECORD_OVERFLOW=22 ALERT_DESCRIPTION_DECOMPRESSION_FAILURE=30 ALERT_DESCRIPTION_HANDSHAKE_FAILURE=40 \
  ALERT_DESCRIPTION_BAD_CERTIFICATE=42 ALERT_DESCRIPTION_UNSUPPORTED_CERTIFICATE=43 ALERT_DESCRIPTION_CERTIFICATE_REVOKED=44 \
  ALERT_DESCRIPTION_CERTIFICATE_EXPIRED=45 ALERT_DESCRIPTION_CERTIFICATE_UNKNOWN=46 ALERT_DESCRIPTION_ILLEGAL_PARAMETER=47 \
  ALERT_DESCRIPTION_UNKNOWN_CA=48 ALERT_DESCRIPTION_ACCESS_DENIED=49 ALERT_DESCRIPTION_DECODE_ERROR=50 ALERT_DESCRIPTION_DECRYPT_ERROR=51 \
  ALERT_DESCRIPTION_PROTOCOL_VERSION=70 ALERT_DESCRIPTION_INSUFFICIENT_SECURITY=71 ALERT_DESCRIPTION_INTERNAL_ERROR=80 \
  ALERT_DESCRIPTION_USER_CANCELLED=90 ALERT_DESCRIPTION_NO_RENEGOTIATION=100 ALERT_DESCRIPTION_UNSUPPORTED_EXTENSION=110 \
  ALERT_DESCRIPTION_CERTIFICATE_UNOBTAINABLE=111 ALERT_DESCRIPTION_UNRECOGNIZED_NAME=112 \
  ALERT_DESCRIPTION_BAD_CERTIFICATE_STATUS_RESPONSE=113 ALERT_DESCRIPTION_BAD_CERTIFICATE_HASH_VALUE=114 \
  ALERT_DESCRIPTION_UNKNOWN_PSK_IDENTITY=115 CERT_NONE=0 CERT_OPTIONAL=1 CERT_REQUIRED=2 ENCODING_DER=2 ENCODING_PEM=1 \
  HOSTFLAG_ALWAYS_CHECK_SUBJECT=1 HOSTFLAG_MULTI_LABEL_WILDCARDS=8 HOSTFLAG_NEVER_CHECK_SUBJECT=32 HOSTFLAG_NO_PARTIAL_WILDCARDS=4 \
  HOSTFLAG_NO_WILDCARDS=2 HOSTFLAG_SINGLE_LABEL_SUBDOMAINS=16 OP_ALL=2147483728 OP_CIPHER_SERVER_PREFERENCE=4194304 OP_ENABLE_KTLS=8 \
  OP_ENABLE_MIDDLEBOX_COMPAT=1048576 OP_IGNORE_UNEXPECTED_EOF=128 OP_LEGACY_SERVER_CONNECT=4 OP_NO_COMPRESSION=131072 \
  OP_NO_RENEGOTIATION=1073741824 OP_NO_SSLv2=0 OP_NO_SSLv3=33554432 OP_NO_TICKET=16384 OP_NO_TLSv1=67108864 OP_NO_TLSv1_1=268435456 \
  OP_NO_TLSv1_2=134217728 OP_NO_TLSv1_3=536870912 OP_SINGLE_DH_USE=0 OP_SINGLE_ECDH_USE=0 PROTOCOL_SSLv23=2 PROTOCOL_TLS=2 \
  PROTOCOL_TLS_CLIENT=16 PROTOCOL_TLS_SERVER=17 PROTOCOL_TLSv1=3 PROTOCOL_TLSv1_1=4 PROTOCOL_TLSv1_2=5 PROTO_MAXIMUM_SUPPORTED=-1 \
  PROTO_MINIMUM_SUPPORTED=-2 PROTO_SSLv3=768 PROTO_TLSv1=769 PROTO_TLSv1_1=770 PROTO_TLSv1_2=771 PROTO_TLSv1_3=772 SSL_ERROR_EOF=8 \
  SSL_ERROR_INVALID_ERROR_CODE=10 SSL_ERROR_SSL=1 SSL_ERROR_SYSCALL=5 SSL_ERROR_WANT_CONNECT=7 SSL_ERROR_WANT_READ=2 \
  SSL_ERROR_WANT_WRITE=3 SSL_ERROR_WANT_X509_LOOKUP=4 SSL_ERROR_ZERO_RETURN=6 VERIFY_ALLOW_PROXY_CERTS=64 VERIFY_CRL_CHECK_CHAIN=12 \
  VERIFY_CRL_CHECK_LEAF=4 VERIFY_DEFAULT=0 VERIFY_X509_PARTIAL_CHAIN=524288 VERIFY_X509_STRICT=32 VERIFY_X509_TRUSTED_FIRST=32768"

/-- Description of an object identifier. -/
def objInfo (o : Int) : M Value := do
  let nid ← ci "OBJ_obj2nid" #[.i o]
  if nid == 0 then valueError "Unknown object"
  return .tuple #[.int nid, ← cstrV (← c "OBJ_nid2sn" #[.i nid]), ← cstrV (← c "OBJ_nid2ln" #[.i nid]), ← objTxt o true 1031 1046]

def versionInfo (v : Nat) : Value :=
  .tuple (#[v >>> 28, (v >>> 20) &&& 0xFF, (v >>> 12) &&& 0xFF, (v >>> 4) &&& 0xFF, v &&& 0xF].map fun (n : Nat) => .int n)

initialize do
  nativeCond.modify (·.insert "_ssl" load)
  defMod "_ssl" do
    discard <| load
    let has (f : String) : BaseIO Value := return .bool (← sym? f).isSome
    let num := ((← c? "OpenSSL_version_num" #[]).getD 0).toNat
    return (constText.splitOn " ").filterMap (fun p => match p.splitOn "=" with | [k, v] => some (k, Value.int (v.toInt?.getD 0)) | _ => none) ++ [
    ("_SSLContext", ctxT), ("_SSLSocket", sslT), ("MemoryBIO", bioT), ("SSLSession", sessT), ("Certificate", certT),
    ("SSLError", errT), ("SSLCertVerificationError", verifyT), ("SSLZeroReturnError", zeroT), ("SSLWantWriteError", writeT), ("SSLWantReadError", readT),
    ("SSLSyscallError", syscallT), ("SSLEOFError", eofT),
    ("_DEFAULT_CIPHERS", .str ciphers),
    ("HAS_SNI", .bool true), ("HAS_TLS_UNIQUE", .bool true), ("HAS_ECDH", .bool true), ("HAS_NPN", .bool false), ("HAS_ALPN", .bool true),
    ("HAS_SSLv2", .bool false), ("HAS_SSLv3", ← has "SSLv3_method"), ("HAS_TLSv1", ← has "TLSv1_method"), ("HAS_TLSv1_1", ← has "TLSv1_1_method"),
    ("HAS_TLSv1_2", ← has "TLSv1_2_method"), ("HAS_TLSv1_3", .bool true),
    ("OPENSSL_VERSION_NUMBER", .int num), ("OPENSSL_VERSION_INFO", versionInfo num), ("_OPENSSL_API_VERSION", versionInfo num),
    ("OPENSSL_VERSION", ← cstrV ((← c? "OpenSSL_version" #[.i 0]).getD 0)),
    ← fnS "_ssl" "RAND_add" "string, entropy, /" fun a => do
      let b ← match a[0]!.prim with | .str s => encodeS s "utf-8" "strict" | _ => bytesArg a[0]!
      discard <| toFloat a[1]!
      discard <| c "RAND_seed" #[.b b, .i b.size]
      return .none,
    ← fnS "_ssl" "RAND_bytes" "n, /" fun a => do
      let n ← cInt a[0]!
      if n < 0 then valueError "num must be positive"
      let b ← room n.toNat
      if (← ci "RAND_bytes" #[.b b, .i n]) != 1 then
        let e ← c "ERR_get_error"
        throw (← call errT #[.int e, ← cstrV (← c "ERR_reason_error_string" #[.i e])])
      return .bytes b,
    ← fnS "_ssl" "RAND_status" "" fun _ => return .bool ((← ci "RAND_status") != 0),
    ← fnS "_ssl" "get_default_verify_paths" "" fun _ => do
      return .tuple (← #["X509_get_default_cert_file_env", "X509_get_default_cert_file", "X509_get_default_cert_dir_env", "X509_get_default_cert_dir"].mapM
        fun f => do cstrV (← c f)),
    ← fnS "_ssl" "txt2obj" "txt, name=False" fun a => do
      let .str s := a[0]!.prim | typeError s!"txt2obj() argument 'txt' must be str, not {← typeName a[0]!}"
      let name ← optBool a[1]! false
      let o ← c "OBJ_txt2obj" #[z (← noNul (← encodeS s "utf-8" "strict")), .i (if name then 0 else 1)]
      if o == 0 then clearErr; valueError s!"unknown object '{s.take 100}'"
      try objInfo o finally discard <| c "ASN1_OBJECT_free" #[.i o],
    ← fnS "_ssl" "nid2obj" "nid, /" fun a => do
      let n ← cInt a[0]!
      if n < 0 then valueError "NID must be positive."
      let o ← c "OBJ_nid2obj" #[.i n]
      if o == 0 then clearErr; valueError s!"unknown NID {n}"
      objInfo o,
    ← fnS "_ssl" "_test_decode_cert" "path, /" fun a => do
      let p ← pathOf a[0]! "_test_decode_cert"
      let b ← c "BIO_new" #[.i (← c "BIO_s_file")]
      try
        -- BIO_C_SET_FILENAME, BIO_CLOSE | BIO_FP_READ
        if (← c "BIO_ctrl" #[.i b, .i 108, .i 3, z p.b]) ≤ 0 then clearErr; throw (← call errT #[.str "Can't open file"])
        let x ← c "PEM_read_bio_X509" #[.i b, .null, .null, .null]
        if x == 0 then clearErr; throw (← call errT #[.str "Error decoding PEM-encoded file"])
        try decodeCert x finally discard <| c "X509_free" #[.i x]
      finally discard <| c "BIO_free" #[.i b]]

end LeanPython.VM.SslMod
