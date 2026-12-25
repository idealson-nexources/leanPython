/- `_gdbm`, `_dbm` (with the compatibility library of GDBM) and `_uuid`, over the system's libraries found at run time. -/
import LeanPython.VM.Lib.Posix
set_option autoImplicit false

namespace LeanPython.VM.DbmMod
open Ffi

@[extern c inline "({ struct lp_datum { size_t p, n; }; struct lp_datum d_ = ((struct lp_datum(*)(size_t,size_t,size_t))#1)(#2,#3,#4); ((size_t*)#5)[0] = d_.p; ((size_t*)#5)[1] = d_.n; 0; })"]
private opaque callPair (f db p n out : USize) : BaseIO UInt32

/-- `dlopen` with RTLD_NOW | RTLD_GLOBAL. -/
def dlopen (name : String) (mac : String) : BaseIO Bool := openLib [name] [mac]
initialize loaded : Cell (Option Bool × Option Bool) ← mkCell (none, none)
initialize uuidLoaded : Cell (Option Bool) ← mkCell none
def loadGdbm : BaseIO Bool := do
  if let some b := (← loaded.get).1 then return b
  let ok ← dlopen "libgdbm.so.6" "gdbm/lib/libgdbm.6.dylib"
  loaded.modify fun (_, b) => (some ok, b)
  return ok
def loadDbm : BaseIO Bool := do
  if let some b := (← loaded.get).2 then return b
  let ok ← if isMac then pure (← sym? "dbm_open").isSome else pure ((← loadGdbm) && (← dlopen "libgdbm_compat.so.4" ""))
  loaded.modify fun (a, _) => (a, some ok)
  return ok
def loadUuid : BaseIO Bool := do
  -- in the C library of macOS
  if isMac then return true
  if let some b := ← uuidLoaded.get then return b
  let ok ← dlopen "libuuid.so.1" ""
  uuidLoaded.set (some ok)
  return ok

structure Db where
  db : USize := 0
  size : Option Nat := none
  writable : Bool := true
  deriving Inhabited

def finalT (module name : String) : BaseIO Value := do
  let t ← mkCls module name
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t
initialize gdbmT : Value ← finalT "_gdbm" "gdbm"
initialize dbmT : Value ← finalT "_dbm" "dbm"
initialize gdbmErr : Value ← mkExcClass "error" "_gdbm" (excT "OSError")
initialize dbmErr : Value ← mkExcClass "error" "_dbm" (excT "OSError")

def fail {α : Type} (cls : Value) (msg : String) : M α := do throw (← call cls #[.str msg])
/-- Error of the system, if any, or of GDBM. -/
def gdbmError {α : Type} (e : Nat) (msg : String) (file : Option Value := none) : M α := do
  if e != 0 then throw (← call gdbmErr (#[.int e, .str (← strerror e)] ++ file.toArray))
  let n ← peek32 (usz (← c "gdbm_errno_location"))
  let p ← c "gdbm_strerror" #[.i n.toNat]
  fail gdbmErr (← if p == 0 then pure msg else fsDecode <$> cstrAt (usz p))
def gdbmErrno : M Nat := return (← peek32 (usz (← c "gdbm_errno_location"))).toNat

/-- Function returning a `datum`: its bytes; `free` when the caller owns them. -/
def datum (fn : String) (db : USize) (key : Option ByteArray) (free : Bool) : M (Option ByteArray) := do
  let some f ← sym? fn | raise "NotImplementedError" s!"{fn}() is not available on this platform"
  let out ← room 16
  let k := (key.getD .empty).push 0
  discard <| callPair f db (← if key.isSome then dataPtr k else pure 0) (k.size - 1).toUSize (← dataPtr out)
  let p := (u64 out 0).toUSize
  if k.size == 0 || p == 0 then return none
  let n := (i32 out 8).toNat
  let b ← if n == 0 then pure .empty else memAt p n
  if free then discard <| c "free" #[.p p]
  return some b

def textOrBytes (v : Value) (bad : M ByteArray) : M ByteArray := do
  match v.prim with
  | .str s => encodeS s "utf-8" "strict"
  | .bytearray _ => bad
  | _ => match ← bytesOf? v with | some b => return b | none => bad
def key (v : Value) (where' : String := "argument") : M ByteArray := do
  textOrBytes v (do typeError s!"{where'} must be read-only bytes-like object, not {← typeName v}")

/-- What differs between the two kinds of databases. -/
structure Kind where
  cls : Value
  err : Value
  gdbm : Bool
  closedMsg : String
def gKind : Kind := ⟨gdbmT, gdbmErr, true, "GDBM object has already been closed"⟩
def dKind : Kind := ⟨dbmT, dbmErr, false, "DBM object has already been closed"⟩

def state (v : Value) : M (Cell Db) := payload Db v
def opened (k : Kind) (v : Value) : M (Cell Db × USize) := do
  let r ← state v
  let s ← r.get
  if s.db == 0 then fail k.err k.closedMsg
  return (r, s.db)
def fetch (k : Kind) (db : USize) (b : ByteArray) : M (Option ByteArray) :=
  if k.gdbm then datum "gdbm_fetch" db b true else datum "dbm_fetch" db b false
def keys (k : Kind) (db : USize) : M (Array Value) := do
  let mut out := #[]
  let mut cur ← if k.gdbm then datum "gdbm_firstkey" db none true else datum "dbm_firstkey" db none false
  repeat
    let some b := cur | break
    out := out.push (.bytes b)
    cur ← if k.gdbm then datum "gdbm_nextkey" db b true else datum "dbm_nextkey" db none false
  return out
def checkErr (db : USize) : M Unit := do
  if (← ci "dbm_error" #[.p db]) != 0 then
    discard <| c "dbm_clearerr" #[.p db]
    fail dbmErr ""
def close (k : Kind) (v : Value) : M Value := do
  let r ← state v
  let s ← r.get
  r.set { s with db := 0 }
  if s.db != 0 then discard <| c (if k.gdbm then "gdbm_close" else "dbm_close") #[.p s.db]
  return .none
def keyError {α : Type} (v : Value) : M α := do throw (← mkExc (excT "KeyError") #[v])
def get? (k : Kind) (v x : Value) (where' : String := "argument") : M (Option Value) := do
  let b ← key x where'
  let (_, db) ← opened k v
  let some r ← fetch k db b | return none
  if !k.gdbm then checkErr db
  return some (.bytes r)
def store (k : Kind) (v x y : Value) : M Unit := do
  let what := "gdbm mappings have bytes or string indices only"
  let kb ← textOrBytes x (typeError (if k.gdbm then what else "dbm mappings have bytes or string keys only"))
  let (r, db) ← opened k v
  let s ← r.get
  r.set { s with size := none }
  let datum' (b : ByteArray) : Array Arg := #[z b, .i b.size]
  if y matches .unbound then
    if (← ci (if k.gdbm then "gdbm_delete" else "dbm_delete") (#[.p db] ++ datum' kb)) < 0 then
      if k.gdbm then
        -- GDBM_ITEM_NOT_FOUND
        if (← gdbmErrno) == 15 then keyError x
        gdbmError 0 "gdbm_delete() error"
      discard <| c "dbm_clearerr" #[.p db]
      if s.writable then keyError x else fail dbmErr "cannot delete item from database"
  else
    let vb ← textOrBytes y (typeError (if k.gdbm then what else "dbm mappings have bytes or string elements only"))
    if (← ci (if k.gdbm then "gdbm_store" else "dbm_store") (#[.p db] ++ datum' kb ++ datum' vb ++ #[.i 1])) < 0 then
      if k.gdbm then gdbmError (← errno) "gdbm_store() error"
      discard <| c "dbm_clearerr" #[.p db]
      fail dbmErr "cannot add item to database"
  if !k.gdbm then checkErr db

initialize do
  for k in [gKind, dKind] do
    let t := k.cls
    let n := if k.gdbm then "gdbm" else "dbm"
    regStatic t "__new__" fun _ _ => typeError s!"cannot create '_{n}.{n}' instances"
    regS t "__del__" "" fun v _ => close k v
    regS t "close" "" fun v _ => close k v
    regS t "__enter__" "" fun v _ => return v
    reg t "__exit__" fun a _ => close k a[0]!
    regS t "keys" "" fun v _ => do mkList (← keys k (← opened k v).2)
    regS t "__len__" "" fun v _ => do
      let (r, db) ← opened k v
      let n ← match (← r.get).size with
        | some n => pure n
        | none =>
          if k.gdbm then
            let out ← room 8
            if (← ci "gdbm_count" #[.p db, .b out]) == -1 then gdbmError (← errno) "gdbm_count() error"
            pure (u64 out 0)
          else pure (← keys k db).size
      r.modify ({ · with size := some n })
      return .int n
    regS t "__bool__" "" fun v _ => do
      let (r, db) ← opened k v
      if let some n := (← r.get).size then return .bool (n != 0)
      let some _ ← (if k.gdbm then datum "gdbm_firstkey" db none true else datum "dbm_firstkey" db none false)
        | r.modify ({ · with size := some 0 }); return .bool false
      return .bool true
    regS t "__getitem__" "key, /" fun v a => do match ← get? k v a[0]! with | some x => return x | none => keyError a[0]!
    regS t "__setitem__" "key, value, /" fun v a => do store k v a[0]! a[1]!; return .none
    regS t "__delitem__" "key, /" fun v a => do store k v a[0]! .unbound; return .none
    regS t "__contains__" "key, /" fun v a => do
      let (_, db) ← opened k v
      let b ← match a[0]!.prim with
        | .str s => encodeS s "utf-8" "strict"
        | .bytes b => pure b
        | _ => typeError s!"{n} key must be bytes or string, not {← typeName a[0]!}"
      if k.gdbm then return .bool ((← ci "gdbm_exists" #[.p db, z b, .i b.size]) != 0)
      return .bool (← fetch k db b).isSome
    regS t "get" "key, default=, /" fun v a => do
      return (← get? k v a[0]! (if k.gdbm then "argument" else "get() argument 1")).getD (dUnb a[1]! .none)
    regS t "setdefault" "key, default=, /" fun v a => do
      if let some x ← get? k v a[0]! (if k.gdbm then "argument" else "setdefault() argument 1") then return x
      let d := dUnb a[1]! (if k.gdbm then .none else .bytes .empty)
      store k v a[0]! d
      if !k.gdbm then return d
      match ← get? k v a[0]! with | some x => return x | none => keyError a[0]!
  regS gdbmT "firstkey" "" fun v _ => do
    return ((← datum "gdbm_firstkey" (← opened gKind v).2 none true).map Value.bytes).getD .none
  regS gdbmT "nextkey" "key, /" fun v a => do
    let b ← key a[0]! "nextkey() argument 1"
    return ((← datum "gdbm_nextkey" (← opened gKind v).2 b true).map Value.bytes).getD .none
  regS gdbmT "reorganize" "" fun v _ => do
    if (← ci "gdbm_reorganize" #[.p (← opened gKind v).2]) < 0 then gdbmError (← errno) "gdbm_reorganize() error"
    return .none
  regS gdbmT "sync" "" fun v _ => do
    discard <| c "gdbm_sync" #[.p (← opened gKind v).2]
    return .none

def flagText (v : Value) : M String := do
  match v.prim with
  | .unbound => return "r"
  | .str s => if s.contains '\x00' then valueError "embedded null character" else return s
  | _ => typeError s!"open() argument 2 must be str, not {← typeName v}"
def nameArg (v : Value) : M ByteArray := do
  match (← fspathV v).prim with
  | .str s => noNul (← fsEncode s)
  | .bytes b => noNul b
  | _ => return .empty

initialize do
  nativeCond.modify (·.insert "_gdbm" loadGdbm)
  nativeCond.modify (·.insert "_dbm" loadDbm)
  nativeCond.modify (·.insert "_uuid" loadUuid)
  defMod "_gdbm" do
    discard <| loadGdbm
    let version ← match ← sym? "gdbm_version_number" with
      | some p => pure (Value.tuple #[.int (← peek32 p).toNat, .int (← peek32 (p + 4)).toNat, .int (← peek32 (p + 8)).toNat])
      | none => pure .none
    return [("error", gdbmErr), ("open_flags", .str "rwcnfsu"), ("_GDBM_VERSION", version),
      ← fnS "_gdbm" "open" "filename, flags=, mode=, /" fun a => do
        let fl ← flagText a[1]!
        let mode ← if a[2]! matches .unbound then pure 0o666 else cInt a[2]!
        let mut n : Nat ← match fl.toList.head? with
          | some 'r' => pure 0 | some 'w' => pure 1 | some 'c' => pure 2 | some 'n' => pure 3
          | _ => fail gdbmErr "First flag must be one of 'r', 'w', 'c' or 'n'"
        for x in fl.toList.drop 1 do
          match x with
          | 'f' => n := n ||| 0x10
          | 's' => n := n ||| 0x20
          | 'u' => n := n ||| 0x40
          | x => fail gdbmErr s!"Flag '{x}' is not supported."
        let b ← nameArg a[0]!
        let db ← c "gdbm_open" #[z b, .i 0, .i n, .i mode, .null]
        if db == 0 then gdbmError (← errno) "gdbm_open() error" (some (.str (fsDecode b)))
        mkInst gdbmT ({ db := usz db } : Db)]
  defMod "_dbm" do
    discard <| loadDbm
    return [("error", dbmErr), ("library", .str "GNU gdbm"),
      ← fnS "_dbm" "open" "filename, flags=, mode=, /" fun a => do
        let fl ← flagText a[1]!
        let mode ← if a[2]! matches .unbound then pure 0o666 else cInt a[2]!
        -- O_RDWR | O_CREAT | O_TRUNC
        let n : Nat ← match fl with
          | "r" => pure 0 | "w" => pure 2 | "rw" => pure (plat 0x42 0x202) | "c" => pure (plat 0x42 0x202) | "n" => pure (plat 0x242 0x602)
          | _ => fail dbmErr "arg 2 to open should be 'r', 'w', 'c', or 'n'"
        let b ← nameArg a[0]!
        let db ← c "dbm_open" #[z b, .i n, .i mode]
        if db == 0 then
          let e ← errno
          throw (← call dbmErr #[.int e, .str (← strerror e), .str (fsDecode b)])
        mkInst dbmT ({ db := usz db, writable := n != 0 } : Db)]
  defMod "_uuid" do
    discard <| loadUuid
    return [("has_uuid_generate_time_safe", .int (plat 1 0)),
      ← fnS "_uuid" "generate_time_safe" "" fun _ => do
        let b ← room 16
        if isMac then
          discard <| c "uuid_generate_time" #[.b b]
          return .tuple #[.bytes (b.extract 0 16), .none]
        let r ← ci "uuid_generate_time_safe" #[.b b]
        return .tuple #[.bytes (b.extract 0 16), .int r]]

end LeanPython.VM.DbmMod
