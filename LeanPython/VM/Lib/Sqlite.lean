/- `_sqlite3`: a port of CPython's `Modules/_sqlite` on top of the system's SQLite library, found at run time.
Without that library the module written in Python (`PythonLib/src/_sqlite3`) is used. -/
import LeanPython.VM.Lib.Socket
import LeanPython.VM.Lib.Thread
set_option autoImplicit false

namespace LeanPython.VM.SqliteMod
open Ffi

initialize loaded : Cell (Option Bool) ← mkCell none
def load : BaseIO Bool := do
  if let some b := ← loaded.get then return b
  -- RTLD_NOW | RTLD_GLOBAL
  let ok := (← openLib ["libsqlite3.so.0"] ["sqlite/lib/libsqlite3.dylib", "/usr/lib/libsqlite3.dylib"]) && ((← c? "sqlite3_initialize" #[]).map int32) == some 0
  loaded.set (some ok)
  return ok

@[extern c inline "((uint32_t(*)(size_t,uint32_t,double))#1)(#2,#3,#4)"] private opaque callPID (f p : USize) (i : UInt32) (d : Float) : BaseIO UInt32
@[extern c inline "({ ((void(*)(size_t,double))#1)(#2,#3); 0; })"] private opaque callPD (f p : USize) (d : Float) : BaseIO UInt32
@[extern c inline "((double(*)(size_t,uint32_t))#1)(#2,#3)"] private opaque getD (f p : USize) (i : UInt32) : BaseIO Float
@[extern c inline "lean_box(0)"] private opaque keepPrim (v : @& Value) : BaseIO Unit
/-- Keeps an object alive until here. -/
@[noinline] def keep (v : Value) : BaseIO Unit := keepPrim v
def dbl (name : String) (p : USize) (i : Nat := 0) : BaseIO Float := do
  match ← sym? name with | some f => getD f p i.toUInt32 | none => return 0

-- ============================================================
-- State of the objects
-- ============================================================

structure Con where
  db : USize := 0
  inited : Bool := false
  detect : Nat := 0
  iso : Option String := some ""
  /-- 1: enabled, 0: disabled, -1: legacy transaction control. -/
  auto : Int := -1
  checkThread : Bool := false
  thread : Nat := 0
  cache : Value := .none
  /-- Open blobs by their address in SQLite, not held; they leave when closed. -/
  blobs : Std.TreeMap USize WeakData := {}
  rowFactory : Value := .none
  textFactory : Value := .none
  /-- Handlers: trace, progress, authorizer. -/
  hooks : Array Value := #[.none, .none, .none]
instance : Nonempty Con := ⟨{}⟩

structure Stmt where
  st : USize
  dml : Bool
  deriving Inhabited

structure Cur where
  con : Value := .none
  desc : Value := .none
  casts : Option (Array Value) := none
  arraysize : Int := 1
  lastrowid : Value := .none
  rowcount : Int := -1
  rowFactory : Value := .none
  stmt : Option Value := none
  closed : Bool := false
  locked : Bool := false
  inited : Bool := false
instance : Nonempty Cur := ⟨{}⟩

structure Blob where
  con : Value
  blob : USize
  offset : Int := 0
instance : Nonempty Blob := ⟨⟨.none, 0, 0⟩⟩

structure Row where
  data : Value
  desc : Value
instance : Nonempty Row := ⟨⟨.none, .none⟩⟩

def finalT (name : String) : BaseIO Value := do
  let t ← mkCls "sqlite3" name
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t
initialize conT : Value ← finalT "Connection"
initialize curT : Value ← do let t ← finalT "Cursor"; setFlags t (weak := true); return t
initialize stmtT : Value ← finalT "Statement"
initialize blobT : Value ← do let t ← finalT "Blob"; setFlags t (weak := true); return t
initialize rowT : Value ← mkCls "sqlite3" "Row"
initialize protoT : Value ← mkCls "sqlite3" "PrepareProtocol"

initialize errorT : Value ← mkExcClass "Error" "sqlite3" (excT "Exception")
initialize warningT : Value ← mkExcClass "Warning" "sqlite3" (excT "Exception")
initialize interfaceT : Value ← mkExcClass "InterfaceError" "sqlite3" errorT
initialize databaseT : Value ← mkExcClass "DatabaseError" "sqlite3" errorT
def dbErr (n : String) : BaseIO Value := mkExcClass n "sqlite3" databaseT
initialize internalT : Value ← dbErr "InternalError"
initialize operationalT : Value ← dbErr "OperationalError"
initialize programmingT : Value ← dbErr "ProgrammingError"
initialize integrityT : Value ← dbErr "IntegrityError"
initialize dataT : Value ← dbErr "DataError"
initialize notSupportedT : Value ← dbErr "NotSupportedError"
def excClasses : List (String × Value) := [("Error", errorT), ("Warning", warningT), ("InterfaceError", interfaceT), ("DatabaseError", databaseT),
  ("InternalError", internalT), ("OperationalError", operationalT), ("ProgrammingError", programmingT), ("IntegrityError", integrityT),
  ("DataError", dataT), ("NotSupportedError", notSupportedT)]

/-- Converters by upper-case name, adapters by type and protocol; whether a basic type has an adapter. -/
initialize converters : Value ← mkDict Dict.empty
initialize adapters : Value ← mkDict Dict.empty
initialize baseAdapted : Cell Bool ← mkCell false
initialize tracebacks : Cell Bool ← mkCell false

-- ============================================================
-- Constants
-- ============================================================

def errorCodes : Thunk (List (String × Nat)) := Thunk.mk fun _ => ("ABORT=4 AUTH=23 BUSY=5 CANTOPEN=14 CONSTRAINT=19 CORRUPT=11 DONE=101 EMPTY=16 ERROR=1 FORMAT=24 FULL=13 INTERNAL=2 INTERRUPT=9 IOERR=10 LOCKED=6 \
  MISMATCH=20 MISUSE=21 NOLFS=22 NOMEM=7 NOTADB=26 NOTFOUND=12 OK=0 PERM=3 PROTOCOL=15 RANGE=25 READONLY=8 ROW=100 SCHEMA=17 TOOBIG=18 NOTICE=27 \
  WARNING=28 ABORT_ROLLBACK=516 BUSY_RECOVERY=261 CANTOPEN_FULLPATH=782 CANTOPEN_ISDIR=526 CANTOPEN_NOTEMPDIR=270 CORRUPT_VTAB=267 IOERR_ACCESS=3338 \
  IOERR_BLOCKED=2826 IOERR_CHECKRESERVEDLOCK=3594 IOERR_CLOSE=4106 IOERR_DELETE=2570 IOERR_DELETE_NOENT=5898 IOERR_DIR_CLOSE=4362 IOERR_DIR_FSYNC=1290 \
  IOERR_FSTAT=1802 IOERR_FSYNC=1034 IOERR_LOCK=3850 IOERR_NOMEM=3082 IOERR_RDLOCK=2314 IOERR_READ=266 IOERR_SEEK=5642 IOERR_SHMLOCK=5130 \
  IOERR_SHMMAP=5386 IOERR_SHMOPEN=4618 IOERR_SHMSIZE=4874 IOERR_SHORT_READ=522 IOERR_TRUNCATE=1546 IOERR_UNLOCK=2058 IOERR_WRITE=778 \
  LOCKED_SHAREDCACHE=262 READONLY_CANTLOCK=520 READONLY_RECOVERY=264 CONSTRAINT_CHECK=275 CONSTRAINT_COMMITHOOK=531 CONSTRAINT_FOREIGNKEY=787 \
  CONSTRAINT_FUNCTION=1043 CONSTRAINT_NOTNULL=1299 CONSTRAINT_PRIMARYKEY=1555 CONSTRAINT_TRIGGER=1811 CONSTRAINT_UNIQUE=2067 CONSTRAINT_VTAB=2323 \
  READONLY_ROLLBACK=776 IOERR_MMAP=6154 NOTICE_RECOVER_ROLLBACK=539 NOTICE_RECOVER_WAL=283 BUSY_SNAPSHOT=517 IOERR_GETTEMPPATH=6410 \
  WARNING_AUTOINDEX=284 CANTOPEN_CONVPATH=1038 IOERR_CONVPATH=6666 CONSTRAINT_ROWID=2579 READONLY_DBMOVED=1032 AUTH_USER=279 IOERR_VNODE=6922 \
  IOERR_AUTH=7178 OK_LOAD_PERMANENTLY=256 IOERR_BEGIN_ATOMIC=7434 IOERR_COMMIT_ATOMIC=7690 IOERR_ROLLBACK_ATOMIC=7946 ERROR_MISSING_COLLSEQ=257 \
  ERROR_RETRY=513 READONLY_CANTINIT=1288 READONLY_DIRECTORY=1544 CORRUPT_SEQUENCE=523 LOCKED_VTAB=518 CANTOPEN_DIRTYWAL=1294 ERROR_SNAPSHOT=769 \
  CANTOPEN_SYMLINK=1550 CONSTRAINT_PINNED=2835 OK_SYMLINK=512 BUSY_TIMEOUT=773 CORRUPT_INDEX=779 IOERR_DATA=8202 IOERR_CORRUPTFS=8458" |> (pieces · 32)).filterMap fun p => match pieces p 61 with
  | [k, v] => some ("SQLITE_" ++ k, v.toNat!) | _ => none
def otherCodes : Thunk (List (String × Nat)) := Thunk.mk fun _ => ("DENY=1 IGNORE=2 CREATE_INDEX=1 CREATE_TABLE=2 CREATE_TEMP_INDEX=3 CREATE_TEMP_TABLE=4 CREATE_TEMP_TRIGGER=5 CREATE_TEMP_VIEW=6 CREATE_TRIGGER=7 \
  CREATE_VIEW=8 DELETE=9 DROP_INDEX=10 DROP_TABLE=11 DROP_TEMP_INDEX=12 DROP_TEMP_TABLE=13 DROP_TEMP_TRIGGER=14 DROP_TEMP_VIEW=15 DROP_TRIGGER=16 \
  DROP_VIEW=17 INSERT=18 PRAGMA=19 READ=20 SELECT=21 TRANSACTION=22 UPDATE=23 ATTACH=24 DETACH=25 ALTER_TABLE=26 REINDEX=27 ANALYZE=28 CREATE_VTABLE=29 \
  DROP_VTABLE=30 FUNCTION=31 SAVEPOINT=32 RECURSIVE=33 LIMIT_LENGTH=0 LIMIT_SQL_LENGTH=1 LIMIT_COLUMN=2 LIMIT_EXPR_DEPTH=3 LIMIT_COMPOUND_SELECT=4 \
  LIMIT_VDBE_OP=5 LIMIT_FUNCTION_ARG=6 LIMIT_ATTACHED=7 LIMIT_LIKE_PATTERN_LENGTH=8 LIMIT_VARIABLE_NUMBER=9 LIMIT_TRIGGER_DEPTH=10 \
  LIMIT_WORKER_THREADS=11 DBCONFIG_ENABLE_FKEY=1002 DBCONFIG_ENABLE_TRIGGER=1003 DBCONFIG_ENABLE_FTS3_TOKENIZER=1004 DBCONFIG_ENABLE_LOAD_EXTENSION=1005 \
  DBCONFIG_NO_CKPT_ON_CLOSE=1006 DBCONFIG_ENABLE_QPSG=1007 DBCONFIG_TRIGGER_EQP=1008 DBCONFIG_RESET_DATABASE=1009 DBCONFIG_DEFENSIVE=1010 \
  DBCONFIG_WRITABLE_SCHEMA=1011 DBCONFIG_DQS_DDL=1014 DBCONFIG_DQS_DML=1013 DBCONFIG_LEGACY_ALTER_TABLE=1012 DBCONFIG_ENABLE_VIEW=1015 \
  DBCONFIG_LEGACY_FILE_FORMAT=1016 DBCONFIG_TRUSTED_SCHEMA=1017" |> (pieces · 32)).filterMap fun p => match pieces p 61 with
  | [k, v] => some ("SQLITE_" ++ k, v.toNat!) | _ => none
/-- Codes of `sqlite3_db_config` that take an integer. -/
def intConfigs (_ : Unit) : List Nat := (otherCodes.get.filter (·.1.startsWith "SQLITE_DBCONFIG_")).map (·.2)

-- ============================================================
-- Errors
-- ============================================================

def fail {α : Type} (cls : Value) (msg : String) : M α := do throw (← call cls #[mkText msg])

def textAt (p : Int) : BaseIO String := do if p == 0 then return "" else return fsDecode (← cstrAt (usz p))

/-- Exception for the last error of a database, if there is one. -/
def dbError? (db : USize) : M (Option Value) := do
  let code ← ci "sqlite3_errcode" #[.p db]
  if code == 0 then return none
  let cls := match code.toNat % 256 with
    | 2 | 12 => internalT
    | 7 => excT "MemoryError"
    | 1 | 3 | 4 | 5 | 6 | 8 | 9 | 10 | 13 | 14 | 15 | 16 | 17 => operationalT
    | 11 => databaseT
    | 18 => dataT
    | 19 | 20 => integrityT
    | 21 | 25 => interfaceT
    | _ => databaseT
  if code == 7 then return some (← call cls #[])
  let ext ← ci "sqlite3_extended_errcode" #[.p db]
  let e ← call cls #[mkText (← textAt (← c "sqlite3_errmsg" #[.p db]))]
  setattr e "sqlite_errorcode" (.int ext)
  setattr e "sqlite_errorname" (mkText (((errorCodes.get.find? fun (_, n) => (n : Int) == ext).map (·.1)).getD "unknown"))
  return some e
def dbError {α : Type} (db : USize) : M α := do
  match ← dbError? db with
  | some e => throw e
  | none => raise "SystemError" "error return without exception set"

def argS (fn what : String) (v : Value) : M ByteArray := do
  let some s := v.prim.text? | typeError s!"{fn}() {what} must be str, not {← typeName v}"
  let b ← encodeS s "utf-8" "strict"
  if b.data.contains 0 then valueError "embedded null character"
  return b

def toInt64 (v : Value) : M Int := do
  let n := match v.prim with | .int n => n | .bool b => if b then 1 else 0 | _ => 0
  if n > 0x7FFFFFFFFFFFFFFF || n < -0x8000000000000000 then raise "OverflowError" "Python int too large to convert to SQLite INTEGER"
  return n
def isInt (v : Value) : Bool := v.prim matches .int _ | .bool _
def isStr (v : Value) : Bool := v.prim matches .str _ | .wide _

def checkThread (s : Con) : M Unit := do
  if s.checkThread then
    let t ← LeanPython.VM.ident
    if t != s.thread then
      fail programmingT s!"SQLite objects created in a thread can only be used in that same thread. The object was created in thread id {s.thread} and this is thread id {t}."
def checkCon (s : Con) : M Unit := do
  if !s.inited then fail programmingT "Base Connection.__init__ not called."
  if s.db == 0 then fail programmingT "Cannot operate on a closed database."
def conOf (v : Value) : M Con := do (← payload Con v).get
/-- State of a connection that can be used here. -/
def con (v : Value) : M Con := do
  let s ← conOf v
  checkThread s
  checkCon s
  return s

-- ============================================================
-- Functions called by SQLite
-- ============================================================

/-- Python objects of the callbacks, by the number given to SQLite as their context. -/
initialize contexts : Cell (Std.TreeMap USize (BaseIO (Option Value))) ← mkCell {}
/-- Instances of the aggregates being computed. -/
initialize aggregates : Cell (Std.TreeMap USize Value) ← mkCell {}
initialize counter : Cell USize ← mkCell 1
def fresh : BaseIO USize := counter.modifyGet fun n => (n, n + 1)
def addContext (f : Value) : BaseIO USize := do
  let n ← fresh
  contexts.modify (·.insert n (pure (some f)))
  return n
/-- Exception of a collation function, to raise when the statement returns. -/
initialize pending : Cell (ByThread Value) ← mkCell #[]

def guarded (d : UInt32) (act : M UInt32) : BaseIO UInt32 := do
  match ← act.toBaseIO with | .ok r => return r | .error _ => return d

def callable (id : USize) : M Value := do
  let some get := (← contexts.get).get? id | return .none
  return (← get).getD .none
def report (e f : Value) : BaseIO Unit := do
  if ← tracebacks.get then (← unraisableHook.get) e "Exception ignored in: " f
def userData (ctx : USize) : M Value := do callable (usz (← c "sqlite3_user_data" #[.p ctx]))

def sqlError (ctx : USize) (e : Value) (msg : String) : M Unit := do
  if ← isExc e "MemoryError" then discard <| c "sqlite3_result_error_nomem" #[.p ctx]
  else if ← isExc e "OverflowError" then discard <| c "sqlite3_result_error_toobig" #[.p ctx]
  else discard <| c "sqlite3_result_error" #[.p ctx, z msg.toUTF8, .i (-1)]
  report e (← userData ctx)

def setResult (ctx : USize) (v : Value) : M Unit := do
  match v.prim with
  | .none => discard <| c "sqlite3_result_null" #[.p ctx]
  | .int _ | .bool _ => discard <| c "sqlite3_result_int64" #[.p ctx, .i (← toInt64 v)]
  | .float x => if let some f ← sym? "sqlite3_result_double" then discard <| callPD f ctx x
  | .str s | .wide s =>
    let b ← encodeS s "utf-8" "strict"
    if b.size > 0x7FFFFFFF then raise "OverflowError" "string is longer than INT_MAX bytes"
    discard <| c "sqlite3_result_text" #[.p ctx, z b, .i b.size, .i (-1)]
  | _ =>
    let some b ← bytesOf? v | fail programmingT s!"User-defined functions cannot return '{← typeName v}' values to SQLite"
    if b.size > 0x7FFFFFFF then raise "OverflowError" "BLOB longer than INT_MAX bytes"
    discard <| c "sqlite3_result_blob" #[.p ctx, z b, .i b.size, .i (-1)]

def params (n : UInt32) (argv : USize) : M (Array Value) := do
  let mut r := #[]
  for i in [0:n.toNat] do
    let v ← peek (argv + 8 * i.toUSize)
    let x : Value ← match ← ci "sqlite3_value_type" #[.p v] with
      | 1 => pure (.int (← c "sqlite3_value_int64" #[.p v]))
      | 2 => pure (.float (← dbl "sqlite3_value_double" v))
      | 3 => do
        let p := usz (← c "sqlite3_value_text" #[.p v])
        pure (mkText (← decodeB (← memAt p (← ci "sqlite3_value_bytes" #[.p v]).toNat) "utf-8" "strict"))
      | 4 => do
        let p := usz (← c "sqlite3_value_blob" #[.p v])
        let n := (← ci "sqlite3_value_bytes" #[.p v]).toNat
        pure (.bytes (← if n == 0 then pure .empty else memAt p n))
      | _ => pure .none
    r := r.push x
  return r

@[export lp_sq_func] def funcCb (ctx : USize) (n : UInt32) (argv : USize) : BaseIO UInt32 := withTurn fun _ => do
  guarded 0 do
    try setResult ctx (← call (← userData ctx) (← params n argv))
    catch e => sqlError ctx e "user-defined function raised exception"
    return 0

/-- Place for the number of the instance of an aggregate. -/
def slot (ctx : USize) (make : Bool) : M USize := return usz (← c "sqlite3_aggregate_context" #[.p ctx, .i (if make then 8 else 0)])

@[export lp_sq_step] def stepCb (ctx : USize) (n : UInt32) (argv : USize) : BaseIO UInt32 := withTurn fun _ => do
  guarded 0 do
    let p ← slot ctx true
    if p == 0 then
      sqlError ctx (← mkExc (excT "MemoryError") #[]) "unable to allocate SQLite aggregate context"
      return 0
    if (← peek p) == 0 then
      let o ← try call (← userData ctx) #[] catch e =>
        sqlError ctx e "user-defined aggregate's '__init__' method raised error"
        return 0
      let id ← fresh
      aggregates.modify (·.insert id o)
      memWrite p (leBytes (toI id) 8)
    let some o := (← aggregates.get).get? (← peek p) | return 0
    let f ← try getattr o "step" catch e =>
      sqlError ctx e "user-defined aggregate's 'step' method not defined"
      return 0
    try discard <| call f (← params n argv)
    catch e => sqlError ctx e "user-defined aggregate's 'step' method raised error"
    return 0

@[export lp_sq_final] def finalCb (ctx : USize) : BaseIO UInt32 := withTurn fun _ => do
  guarded 0 do
    let p ← slot ctx false
    -- no row, or `__init__` failed
    if p == 0 then return 0
    let id ← peek p
    let some o := (← aggregates.get).get? id | return 0
    aggregates.modify (·.erase id)
    try setResult ctx (← callMeth o "finalize" #[])
    catch e => sqlError ctx e (if ← isExc e "AttributeError" then "user-defined aggregate's 'finalize' method not defined" else "user-defined aggregate's 'finalize' method raised error")
    return 0

@[export lp_sq_value] def valueCb (ctx : USize) : BaseIO UInt32 := withTurn fun _ => do
  guarded 0 do
    let some o := (← aggregates.get).get? (← peek (← slot ctx true)) | return 0
    let v ← try callMeth o "value" #[] catch e =>
      sqlError ctx e (if ← isExc e "AttributeError" then "user-defined aggregate's 'value' method not defined" else "user-defined aggregate's 'value' method raised error")
      return 0
    try setResult ctx v catch e => sqlError ctx e "unable to set result from user-defined aggregate's 'value' method"
    return 0

@[export lp_sq_inverse] def inverseCb (ctx : USize) (n : UInt32) (argv : USize) : BaseIO UInt32 := withTurn fun _ => do
  guarded 0 do
    let some o := (← aggregates.get).get? (← peek (← slot ctx true)) | return 0
    let f ← try getattr o "inverse" catch e =>
      sqlError ctx e "user-defined aggregate's 'inverse' method not defined"
      return 0
    let a ← try params n argv catch e =>
      sqlError ctx e "unable to build arguments for user-defined aggregate's 'inverse' method"
      return 0
    try discard <| call f a catch e => sqlError ctx e "user-defined aggregate's 'inverse' method raised error"
    return 0

@[export lp_sq_destroy] def destroyCb (ctx : USize) : BaseIO UInt32 := withTurn fun _ => do
  contexts.modify (·.erase ctx)
  return 0

@[export lp_sq_auth] def authCb (ctx : USize) (action : UInt32) (a b d s : USize) : BaseIO UInt32 := withTurn fun _ => do
  guarded 1 do
    let f ← callable ctx
    let str (p : USize) : M Value := do if p == 0 then return .none else return mkText (← decodeB (← cstrAt p) "utf-8" "strict")
    try
      let r ← call f #[.int action.toNat, ← str a, ← str b, ← str d, ← str s]
      if isInt r then return (← cInt r).toInt32.toUInt32
    catch e => report e f
    -- SQLITE_DENY
    return 1

@[export lp_sq_progress] def progressCb (ctx : USize) : BaseIO UInt32 := withTurn fun _ => do
  guarded 1 do
    let f ← callable ctx
    try return if ← truthy (← call f #[]) then 1 else 0
    catch e => report e f; return 1

@[export lp_sq_trace] def traceCb (kind : UInt32) (ctx stmt sql : USize) : BaseIO UInt32 := withTurn fun _ => do
  guarded 0 do
    if kind != 1 then return 0
    let f ← callable ctx
    let p ← c "sqlite3_expanded_sql" #[.p stmt]
    let text ← if p == 0 then do
        report (← call dataT #[.lit "Expanded SQL string exceeds the maximum string length"]) f
        cstrAt sql
      else do
        let b ← cstrAt (usz p)
        discard <| c "sqlite3_free" #[.i p]
        pure b
    try discard <| call f #[mkText (← decodeB text "utf-8" "strict")] catch e => report e f
    return 0

@[export lp_sq_collate] def collateCb (ctx : USize) (n : UInt32) (a : USize) (m : UInt32) (b : USize) : BaseIO UInt32 := withTurn fun _ => do
  if (← mine pending).isSome then return 0
  let str (p : USize) (n : UInt32) : M Value := do return mkText (← decodeB (← if n == 0 then pure .empty else memAt p n.toNat) "utf-8" "strict")
  let act : M UInt32 := do
    let r ← call (← callable ctx) #[← str a n, ← str b m]
    let some k ← index? r | return 0
    return if k > 0 then 1 else if k < 0 then 0xFFFFFFFF else 0
  match ← act.toBaseIO with
  | .ok r => return r
  | .error e => setMine pending (some e); return 0

@[extern c inline "({ extern uint32_t lp_sq_func(size_t,uint32_t,size_t); (size_t)lp_sq_func; })"] private opaque funcAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_sq_step(size_t,uint32_t,size_t); (size_t)lp_sq_step; })"] private opaque stepAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_sq_final(size_t); (size_t)lp_sq_final; })"] private opaque finalAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_sq_value(size_t); (size_t)lp_sq_value; })"] private opaque valueAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_sq_inverse(size_t,uint32_t,size_t); (size_t)lp_sq_inverse; })"] private opaque inverseAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_sq_destroy(size_t); (size_t)lp_sq_destroy; })"] private opaque destroyAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_sq_auth(size_t,uint32_t,size_t,size_t,size_t,size_t); (size_t)lp_sq_auth; })"] private opaque authAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_sq_progress(size_t); (size_t)lp_sq_progress; })"] private opaque progressAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_sq_trace(uint32_t,size_t,size_t,size_t); (size_t)lp_sq_trace; })"] private opaque traceAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_sq_collate(size_t,uint32_t,size_t,uint32_t,size_t); (size_t)lp_sq_collate; })"] private opaque collateAddr (u : Unit) : BaseIO USize

-- ============================================================
-- Statements and transactions
-- ============================================================

/-- `sqlite3_prepare_v2`: result code, statement, and offset of the text left. -/
def prepare (db : USize) (sql : ByteArray) : M (Int × USize × Nat) := do
  let text := sql.push 0
  let out ← room 16
  let tail ← room 16
  let rc ← blockingInt "sqlite3_prepare_v2" #[.p db, .b text, .i text.size, .b out, .b tail]
  let at' ← dataPtr text
  let t := u64 tail 0
  return (rc, (u64 out 0).toUSize, if t == 0 then sql.size else t - at'.toNat)

/-- Run a statement that returns no row. -/
def exec (db : USize) (sql : String) : M Unit := do
  let (rc, st, _) ← prepare db (rawOf sql).toUTF8
  if rc != 0 then dbError db
  discard <| blocking "sqlite3_step" #[.p st]
  if (← blockingInt "sqlite3_finalize" #[.p st]) != 0 then dbError db
/-- Run the statement `st` to its end, the rows apart: the last result of `step`, the address of `sqlite3_step`. This runs without the turn, which would be
asked for again at each row otherwise. -/
@[extern c inline "({ uint32_t r_; do r_ = ((uint32_t(*)(size_t))#1)(#2); while (r_ == 100); (size_t)r_; })"] private opaque drainPrim (step st : USize) : BaseIO USize
@[export lp_sq_drain] def drain (step st : USize) : BaseIO USize := drainPrim step st
@[extern c inline "({ extern size_t lp_sq_drain(size_t,size_t); (size_t)lp_sq_drain; })"] private opaque drainAddr (u : Unit) : BaseIO USize
def runOut (st : USize) : M Unit := do
  let some step ← sym? "sqlite3_step" | raise "NotImplementedError" "sqlite3_step() is not available on this platform"
  discard <| callOut (← drainAddr ()) step st
def autocommit (db : USize) : M Bool := return (← ci "sqlite3_get_autocommit" #[.p db]) != 0

/-- Position of the first character of a statement, after blanks and comments. -/
partial def lstrip (b : ByteArray) (i : Nat) : Option Nat :=
  let at' (i : Nat) : UInt8 := b[i]?.getD 0
  match at' i with
  | 0 => none
  | 32 | 9 | 12 | 10 | 13 => lstrip b (i + 1)
  | 45 => if at' (i + 1) != 45 then some i else line (i + 2)
  | 47 => if at' (i + 1) != 42 then some i else block (i + 2)
  | _ => some i
where
  line (i : Nat) : Option Nat := match b[i]?.getD 0 with
    | 0 => none
    | 10 => lstrip b (i + 1)
    | _ => line (i + 1)
  block (i : Nat) : Option Nat := match b[i]?.getD 0 with
    | 0 => none
    | 42 => if b[i + 1]?.getD 0 == 47 then lstrip b (i + 2) else block (i + 1)
    | _ => block (i + 1)

def newStmt (s : Con) (sql : Value) : M Value := do
  let some t := sql.prim.text? | typeError s!"argument 1 must be str, not {← typeName sql}"
  let b ← encodeS t "utf-8" "strict"
  -- SQLITE_LIMIT_SQL_LENGTH
  if b.size > (← ci "sqlite3_limit" #[.p s.db, .i 1, .i (-1)]) then fail dataT "query string is too large"
  if b.data.contains 0 then fail programmingT "the query contains a null character"
  let (rc, st, tail) ← prepare s.db b
  if rc != 0 then dbError s.db
  if (lstrip b tail).isSome then
    discard <| c "sqlite3_finalize" #[.p st]
    fail programmingT "You can only execute one statement at a time."
  let dml := match lstrip b 0 with
    | some i =>
      let w := (b.extract i (i + 7)).toList.map fun x => (Char.ofNat x.toNat).toLower
      let w := String.ofList w
      w.startsWith "insert" || w.startsWith "update" || w.startsWith "delete" || w == "replace"
    | none => false
  mkInst stmtT ({ st, dml } : Stmt)
def stmtOf (v : Value) : M Stmt := do (← payload Stmt v).get
def reset (v : Value) : M Unit := do
  let s ← stmtOf v
  if s.st != 0 then discard <| blockingInt "sqlite3_reset" #[.p s.st]
  keep v
def busy (v : Value) : M Bool := do
  let r ← ci "sqlite3_stmt_busy" #[.p (← stmtOf v).st]
  keep v
  return r != 0

-- ============================================================
-- Adaptation and parameters
-- ============================================================

def adapt (obj proto : Value) (alt : Option Value) : M Value := do
  if let .dict r := adapters then
    if let some f ← dictGet? (← rdDict r) (.tuple #[typeOf obj, proto]) then return ← call f #[obj]
  for (o, n, a) in [(proto, "__adapt__", obj), (obj, "__conform__", proto)] do
    if let some f ← tryAttr o n then
      try
        let r ← call f #[a]
        if !(r matches .none) then return r
      catch e => if !(← isExc e "TypeError") then throw e
  match alt with
  | some v => return v
  | none => fail programmingT "can't adapt"

def bindOne (st : USize) (i : Nat) (v : Value) : M Int := do
  match v.prim with
  | .none => ci "sqlite3_bind_null" #[.p st, .i i]
  | .int _ | .bool _ => ci "sqlite3_bind_int64" #[.p st, .i i, .i (← toInt64 v)]
  | .float x =>
    let some f ← sym? "sqlite3_bind_double" | return 1
    return (← callPID f st i.toUInt32 x).toInt32.toInt
  | .str s | .wide s =>
    let b ← encodeS s "utf-8" "strict"
    if b.size > 0x7FFFFFFF then raise "OverflowError" "string longer than INT_MAX bytes"
    ci "sqlite3_bind_text" #[.p st, .i i, z b, .i b.size, .i (-1)]
  | _ =>
    let some b ← bytesOf? v | fail programmingT s!"Error binding parameter {i}: type '{← typeName v}' is not supported"
    if b.size > 0x7FFFFFFF then raise "OverflowError" "BLOB longer than INT_MAX bytes"
    ci "sqlite3_bind_blob" #[.p st, .i i, z b, .i b.size, .i (-1)]

def bindParams (db st : USize) (ps : Value) : M Unit := do
  let needed := (← ci "sqlite3_bind_parameter_count" #[.p st]).toNat
  let put (i : Nat) (v : Value) : M Unit := do
    let v ← match v with
      | .int _ | .float _ | .str _ | .wide _ | .bytearray _ => if ← baseAdapted.get then adapt v protoT (some v) else pure v
      | _ => adapt v protoT (some v)
    let rc ← try bindOne st i v catch e =>
      match ← dbError? db with
      | some x => setattr x "__context__" e; throw x
      | none => throw e
    if rc != 0 then dbError db
  let isDict := ps.prim matches .dict _
  let isSeq ← if isDict then pure false else match ps with
    | .tuple _ | .list _ => pure true
    | .cls _ => pure false
    | _ => pure (← special ps "__getitem__").isSome
  if isSeq then
    let items ← match ps with
      | .tuple a => pure (some a)
      | .list r => some <$> rdList r
      | _ => pure none
    let n ← match items with
      | some a => pure (a.size : Int)
      | none => match ← lenOpt ps with | some n => pure n | none => typeError s!"object of type '{← typeName ps}' has no len()"
    if n != needed then
      fail programmingT s!"Incorrect number of bindings supplied. The current statement uses {needed}, and there are {n} supplied."
    for i in [0:needed] do
      let name ← c "sqlite3_bind_parameter_name" #[.p st, .i (i + 1)]
      if name != 0 then
        let s ← textAt name
        if !s.startsWith "?" then
          issue "DeprecationWarning" s!"Binding {i + 1} ('{s}') is a named parameter, but you supplied a sequence which requires nameless (qmark) placeholders. Starting with Python 3.14 an sqlite3.ProgrammingError will be raised."
      put (i + 1) (← match ps, items with
        | .list r, _ => do match (← rdList r)[i]? with | some x => pure x | none => indexError "list index out of range"
        | _, some a => pure (a[i]?.getD .none)
        | _, none => (← getitemHook.get) ps (.int i))
  else if isDict then
    for i in [1:needed + 1] do
      let name ← c "sqlite3_bind_parameter_name" #[.p st, .i i]
      if name == 0 then
        fail programmingT s!"Binding {i} has no name, but you supplied a dictionary (which has only names)."
      let s := String.ofList ((← textAt name).toList.drop 1)
      let missing {α : Type} : M α := fail programmingT s!"You did not supply a value for binding parameter :{s}."
      let v ← match ps with
        | .dict r => do match ← dictGet? (← rdDict r) (mkText s) with | some v => pure v | none => missing
        | _ => try (← getitemHook.get) ps (mkText s) catch e => if ← isExc e "LookupError" then missing else throw e
      put i v
  else fail programmingT "parameters are of unsupported type"

-- ============================================================
-- Cursors
-- ============================================================

def cur (v : Value) : M (Cell Cur) := payload Cur v
def notRecursive (s : Cur) : M Unit := do
  if s.locked then fail programmingT "Recursive use of cursors not allowed."
def checkCur (s : Cur) : M Con := do
  if !s.inited then fail programmingT "Base Cursor.__init__ not called."
  if s.closed then fail programmingT "Cannot operate on a closed cursor."
  let k ← con s.con
  notRecursive s
  return k

def newCursor (v : Value) (factory : Option Value) : M Value := do
  let s ← con v
  let r ← call (factory.getD curT) #[v]
  if !(← isSubclassRaw (typeOf r) curT) then typeError s!"factory must return a cursor, not {← typeName r}"
  if !(s.rowFactory matches .none) then (← cur r).modify ({ · with rowFactory := s.rowFactory })
  return r

def converter (name : ByteArray) : M (Option Value) := do
  let .dict r := converters | return none
  dictGet? (← rdDict r) (← callMeth (mkText (← decodeB name "utf-8" "strict")) "upper" #[])

/-- Converters of the columns, for `detect_types`. -/
def castMap (k : Con) (st : USize) : M (Array Value) := do
  let mut out := #[]
  for i in [0:(← ci "sqlite3_column_count" #[.p st]).toNat] do
    let mut f := none
    if k.detect &&& 2 != 0 then
      let name ← cstrAt (usz (← c "sqlite3_column_name" #[.p st, .i i]))
      let mut start := none
      for (x, j) in name.toList.zipIdx do
        if x == 91 then start := some (j + 1)
        else if x == 93 then
          if let some b := start then
            f ← converter (name.extract b j)
            break
    if f.isNone && k.detect &&& 1 != 0 then
      let p ← c "sqlite3_column_decltype" #[.p st, .i i]
      if p != 0 then
        let d ← cstrAt (usz p)
        f ← converter (d.extract 0 ((d.toList.findIdx? fun x => x == 32 || x == 40).getD d.size))
    out := out.push (f.getD .none)
  return out

def columnName (k : Con) (b : ByteArray) : M Value := do
  let mut n := b.size
  if k.detect &&& 2 != 0 then
    if let some i := b.toList.findIdx? (· == 91) then n := if i > 0 && b[i - 1]! == 32 then i - 1 else i
  return mkText (← decodeB (b.extract 0 n) "utf-8" "strict")

/-- Execute a statement once, or for each group of parameters. -/
def query (v : Value) (many : Bool) (sql : Value) (arg : Option Value) : M Value := do
  let r ← cur v
  let k ← checkCur (← r.get)
  r.modify ({ · with locked := true })
  try
    let it ← if many then getIter (arg.getD .none) else pure .none
    r.modify ({ · with desc := .none })
    if let some s := (← r.get).stmt then reset s
    let mut sv ← call k.cache #[sql]
    r.modify ({ · with stmt := some sv })
    if many && (← ci "sqlite3_stmt_readonly" #[.p (← stmtOf sv).st]) != 0 then
      fail programmingT "executemany() can only execute DML statements."
    if ← busy sv then
      sv ← newStmt k sql
      r.modify ({ · with stmt := some sv })
    let s ← stmtOf sv
    reset sv
    r.modify ({ · with rowcount := if s.dml then 0 else -1 })
    if k.auto == -1 && s.dml then
      if let some iso := k.iso then if ← autocommit k.db then exec k.db ("BEGIN " ++ iso)
    let mut first := true
    repeat
      let ps ← if many then do
          match ← next? it with | some p => pure p | none => break
        else if first then pure (arg.getD (.tuple #[])) else break
      bindParams k.db s.st ps
      setMine pending none
      let rc ← blockingInt "sqlite3_step" #[.p s.st]
      let e ← mine pending
      setMine pending none
      if rc != 100 && rc != 101 then
        if let some e := e then report e .none
        -- the empty statement
        if let some e := ← dbError? k.db then throw e
        break
      if k.detect != 0 then
        try
          let m ← castMap k s.st
          r.modify ({ · with casts := some m })
        catch e =>
          let x ← call operationalT #[.lit "Error while building row_cast_map"]
          setattr x "__cause__" e
          throw x
      let cols := (← ci "sqlite3_column_count" #[.p s.st]).toNat
      if cols > 0 && (← r.get).desc matches .none then
        let mut d := #[]
        for i in [0:cols] do
          let n ← columnName k (← cstrAt (usz (← c "sqlite3_column_name" #[.p s.st, .i i])))
          d := d.push (.tuple #[n, .none, .none, .none, .none, .none, .none])
        r.modify ({ · with desc := .tuple d })
      if rc == 101 then
        if s.dml then
          let n ← ci "sqlite3_changes" #[.p k.db]
          r.modify fun c => { c with rowcount := c.rowcount + n }
        reset sv
      if let some e := e then throw e
      first := false
    if !many then
      let id ← c "sqlite3_last_insert_rowid" #[.p k.db]
      r.modify ({ · with lastrowid := .int id })
    r.modify ({ · with locked := false })
    if !(← busy sv) then r.modify ({ · with stmt := none })
    return v
  catch e =>
    let s ← r.get
    r.set { s with locked := false, stmt := none, rowcount := -1 }
    if let some x := s.stmt then reset x
    throw e

/-- The value of a column of the current row. -/
def column (k : Con) (st : USize) (i : Nat) (conv : Value) : M Value := do
  let raw (fn : String) : M ByteArray := do
    let p := usz (← c fn #[.p st, .i i])
    let n := (← ci "sqlite3_column_bytes" #[.p st, .i i]).toNat
    if p == 0 || n == 0 then return .empty
    memAt p n
  if !(conv matches .none) then
    if (← c "sqlite3_column_blob" #[.p st, .i i]) == 0 then return .none
    return ← call conv #[.bytes (← raw "sqlite3_column_blob")]
  match ← ci "sqlite3_column_type" #[.p st, .i i] with
  | 5 => return .none
  | 1 => return .int (← c "sqlite3_column_int64" #[.p st, .i i])
  | 2 => return .float (← dbl "sqlite3_column_double" st i)
  | 3 =>
    let b ← raw "sqlite3_column_text"
    let f := k.textFactory
    if isCls f strT then
      try return mkText (← decodeB b "utf-8" "strict")
      catch e =>
        if !(← isExc e "UnicodeDecodeError") then throw e
        let name ← cstrAt (usz (← c "sqlite3_column_name" #[.p st, .i i]))
        let m := "Could not decode to UTF-8 column '".toUTF8 ++ name ++ "' with text '".toUTF8 ++ upToNul b ++ "'".toUTF8
        fail operationalT (← decodeB (m.extract 0 198) "ascii" "replace")
    if isCls f bytesT then return .bytes b
    call f #[.bytes b]
  | _ => return .bytes (← raw "sqlite3_column_blob")

/-- The next row, if any. -/
def nextRow (v : Value) : M (Option Value) := do
  let r ← cur v
  let s ← r.get
  let k ← checkCur s
  let some sv := s.stmt | return none
  let q ← stmtOf sv
  r.modify ({ · with locked := true })
  let row ← try
      let n := (← ci "sqlite3_data_count" #[.p q.st]).toNat
      let mut a := Array.mkEmpty n
      for i in [0:n] do
        a := a.push (← column k q.st i (if k.detect != 0 then ((s.casts.getD #[])[i]?).getD .none else .none))
      pure (Value.tuple a)
    finally r.modify ({ · with locked := false })
  setMine pending none
  let rc ← blockingInt "sqlite3_step" #[.p q.st]
  if rc == 101 then
    if q.dml then
      let n ← ci "sqlite3_changes" #[.p k.db]
      r.modify ({ · with rowcount := n })
    reset sv
    r.modify ({ · with stmt := none })
  else if rc != 100 then
    let e ← dbError? k.db
    reset sv
    r.modify ({ · with stmt := none })
    if let some e := e then throw e
  if let some e := ← mine pending then setMine pending none; throw e
  let f := (← r.get).rowFactory
  if f matches .none then return some row
  return some (← call f #[v, row])

partial def fetch (v : Value) (max : Int) : M Value := do
  let mut out := #[]
  repeat
    match ← nextRow v with
    | none => break
    | some x => out := out.push x
    if (out.size : Int) == max then break
  mkList out

initialize do
  reg curT "__init__" fun all kw => do
    if !kw.isEmpty then typeError "Cursor() takes no keyword arguments"
    if all.size != 2 then typeError s!"Cursor expected 1 argument, got {all.size - 1}"
    let v := all[0]!
    let a := #[all[1]!]
    if !(← isSubclassRaw (typeOf a[0]!) conT) then typeError s!"Cursor() argument 1 must be sqlite3.Connection, not {← typeName a[0]!}"
    let r ← cur v
    notRecursive (← r.get)
    r.modify fun s => { s with con := a[0]!, stmt := none, casts := none, desc := .none, lastrowid := .none, arraysize := 1, closed := false, rowcount := -1, rowFactory := .none }
    checkThread (← conOf a[0]!)
    r.modify ({ · with inited := true })
    return .none
  reg protoT "__init__" fun _ _ => return .none
  regMaker curT fun c _ _ => mkInst c ({} : Cur)
  regEnd curT fun v => do
    let r ← cur v
    let s ← r.get
    r.set { s with stmt := none }
    if let some q := s.stmt then reset q
    return .none
  regS curT "__iter__" "" fun v _ => return v
  regS curT "__next__" "" fun v _ => do
    match ← nextRow v with | some x => return x | none => throw (← mkExcF (excT "StopIteration") #[] Dict.empty)
  regS curT "execute" "sql, parameters=, /" fun v a => do
    if !isStr a[0]! then typeError s!"execute() argument 1 must be str, not {← typeName a[0]!}"
    query v false a[0]! (if a[1]! matches .unbound then none else some a[1]!)
  regS curT "executemany" "sql, seq_of_parameters, /" fun v a => do
    if !isStr a[0]! then typeError s!"executemany() argument 1 must be str, not {← typeName a[0]!}"
    query v true a[0]! (some a[1]!)
  regS curT "executescript" "sql_script, /" fun v a => do
    let sql ← argS "executescript" "argument" a[0]!
    let k ← checkCur (← (← cur v).get)
    if sql.size > (← ci "sqlite3_limit" #[.p k.db, .i 1, .i (-1)]) then fail dataT "query string is too large"
    if k.auto == -1 && !(← autocommit k.db) then
      if (← blockingInt "sqlite3_exec" #[.p k.db, z "COMMIT".toUTF8, .null, .null, .null]) != 0 then dbError k.db
    let mut at' := 0
    repeat
      let text := sql.extract at' sql.size
      let (rc, st, tail) ← prepare k.db text
      if rc != 0 then dbError k.db
      runOut st
      if (← blockingInt "sqlite3_finalize" #[.p st]) != 0 then dbError k.db
      at' := at' + tail
      if at' ≥ sql.size then break
    return v
  regS curT "fetchone" "" fun v _ => return (← nextRow v).getD .none
  regS curT "fetchmany" "size=" fun v a => do
    fetch v (← if a[0]! matches .unbound then pure (← (← cur v).get).arraysize else cInt a[0]!)
  regS curT "fetchall" "" fun v _ => fetch v (-1)
  regS curT "setinputsizes" "sizes, /" fun _ _ => return .none
  regS curT "setoutputsize" "size, column=, /" fun _ _ => return .none
  regS curT "close" "" fun v _ => do
    let r ← cur v
    let s ← r.get
    notRecursive s
    if s.con matches .none then fail programmingT "Base Cursor.__init__ not called."
    discard <| con s.con
    if let some q := s.stmt then reset q
    r.modify ({ · with stmt := none, closed := true })
    return .none
  let get (n : String) (f : Cur → Value) (set : Option (Value → Value → M Unit) := none) : BaseIO Unit :=
    regGet curT n (fun v => return f (← (← cur v).get)) set true
  get "connection" (·.con)
  get "description" (·.desc)
  get "lastrowid" (·.lastrowid)
  get "rowcount" (.int ·.rowcount)
  get "arraysize" (.int ·.arraysize) (some fun v x => do
    if x matches .unbound then typeError "can't delete numeric/char attribute"
    let n ← cInt x
    (← cur v).modify ({ · with arraysize := n }))
  get "row_factory" (·.rowFactory) (some fun v x => do (← cur v).modify ({ · with rowFactory := dUnb x .none }))

-- ============================================================
-- Statements and blobs
-- ============================================================

def closeBlob (r : Cell Blob) : M Unit := do
  let b ← r.get
  if b.blob != 0 then
    r.set { b with blob := 0 }
    (← payload Con b.con).modify fun s => { s with blobs := s.blobs.erase b.blob }
    discard <| blockingInt "sqlite3_blob_close" #[.p b.blob]
def blobOf (v : Value) : M (Cell Blob × Blob × Con) := do
  let r ← payload Blob v
  let b ← r.get
  let k ← conOf b.con
  checkCon k
  checkThread k
  if b.blob == 0 then fail programmingT "Cannot operate on a closed blob."
  return (r, b, k)
def blobError (k : Con) (rc : Int) : M Unit := do
  if rc == 4 then fail operationalT "Cannot operate on an expired blob handle"
  if rc != 0 then dbError k.db
def blobRead (b : Blob) (k : Con) (n at' : Nat) : M ByteArray := do
  if n == 0 then return .empty
  let out ← roomM n
  blobError k (← blockingInt "sqlite3_blob_read" #[.p b.blob, .b out, .i n, .i at'])
  return out.extract 0 n
def blobLen (b : Blob) : M Nat := do if b.blob == 0 then return 0 else return (← ci "sqlite3_blob_bytes" #[.p b.blob]).toNat
def blobWrite (b : Blob) (k : Con) (d : ByteArray) (at' : Nat) : M Unit := do
  if d.size > (← blobLen b) - at' then valueError "data longer than blob length"
  blobError k (← blockingInt "sqlite3_blob_write" #[.p b.blob, z d, .i d.size, .i at'])
/-- `v` is the blob, which `__index__` of `x` may close: it has no bytes then. -/
def blobIndex (v x : Value) : M Nat := do
  let i ← index x
  let b ← (← payload Blob v).get
  if i > 0x7FFFFFFFFFFFFFFF || i < -0x8000000000000000 then indexError s!"cannot fit '{← typeName x}' into an index-sized integer"
  let n ← blobLen b
  let j := if i < 0 then i + n else i
  if j < 0 || j ≥ n then indexError "Blob index out of range"
  return j.toNat

initialize do
  for (t, n) in [(stmtT, "Statement"), (blobT, "Blob")] do
    regNoNew [t]
  regEnd stmtT fun v => do
    let r ← payload Stmt v
    let s ← r.get
    r.set { s with st := 0 }
    if s.st != 0 then discard <| blockingInt "sqlite3_finalize" #[.p s.st]
    return .none
  regEnd blobT fun v => do closeBlob (← payload Blob v); return .none
  regS blobT "close" "" fun v _ => do
    let r ← payload Blob v
    let k ← conOf (← r.get).con
    checkCon k
    checkThread k
    closeBlob r
    return .none
  regS blobT "__enter__" "" fun v _ => do discard <| blobOf v; return v
  regS blobT "__exit__" "type, val, tb, /" fun v _ => do
    let (r, _, _) ← blobOf v
    closeBlob r
    return .bool false
  regS blobT "read" "length=, /" fun v a => do
    let n ← if a[0]! matches .unbound then pure (-1) else cInt a[0]!
    let (r, b, k) ← blobOf v
    let left : Int := (← blobLen b) - b.offset
    let n := if n < 0 || n > left then left else n
    let d ← blobRead b k n.toNat b.offset.toNat
    r.modify fun b => { b with offset := b.offset + n }
    return .bytes d
  regS blobT "write" "data, /" fun v a => do
    withBytes a[0]! fun d => do
      let (r, b, k) ← blobOf v
      blobWrite b k d b.offset.toNat
      r.modify fun b => { b with offset := b.offset + d.size }
      return .none
  regS blobT "seek" "offset, origin=, /" fun v a => do
    let o ← cInt a[0]!
    let w ← if a[1]! matches .unbound then pure 0 else cInt a[1]!
    let (r, b, _) ← blobOf v
    let n : Int ← blobLen b
    let base ← match w with
      | 0 => pure 0
      | 1 => pure b.offset
      | 2 => pure n
      | _ => valueError "'origin' should be os.SEEK_SET, os.SEEK_CUR, or os.SEEK_END"
    if o + base > 0x7FFFFFFF then raise "OverflowError" "seek offset results in overflow"
    if o + base < 0 || o + base > n then valueError "offset out of blob range"
    r.modify ({ · with offset := o + base })
    return .none
  regS blobT "tell" "" fun v _ => do let (_, b, _) ← blobOf v; return .int b.offset
  regS blobT "__len__" "" fun v _ => do let (_, b, _) ← blobOf v; return .int (← blobLen b)
  regS blobT "__getitem__" "key, /" fun v a => do
    let (r, b, k) ← blobOf v
    match a[0]! with
    | .slice x y s =>
      let (x, y, s) ← sliceNums x y s
      let b ← r.get
      let (lo, st, n) ← sliceSpan x y s (← blobLen b)
      if n == 0 then return .bytes .empty
      if st == 1 then return .bytes (← blobRead b k n lo.toNat)
      let d ← blobRead b k (← blobLen b) 0
      return .bytes ⟨pick d.data (lo, st, n)⟩
    | x =>
      if (← special x "__index__").isNone then typeError "Blob indices must be integers"
      let i ← blobIndex v x
      return .int ((← blobRead b k 1 i)[0]!).toNat
  let store (v x d : Value) : M Value := do
    let (r, b, k) ← blobOf v
    match x with
    | .slice p q s =>
      if d matches .unbound then typeError "Blob doesn't support slice deletion"
      let (p, q, s) ← sliceNums p q s
      let len ← blobLen (← r.get)
      let (lo, st, n) ← sliceSpan p q s len
      if n == 0 then return .none
      let d ← bytesArg d
      let (_, b, k) ← blobOf v
      if d.size != n then indexError "Blob slice assignment is wrong size"
      if st == 1 then blobWrite b k d lo.toNat
      else
        let mut all := (← blobRead b k len 0).data
        for i in [0:n] do all := all.set! (lo + st * (i : Int)).toNat d[i]!
        blobWrite b k ⟨all⟩ 0
    | x =>
      if (← special x "__index__").isNone then typeError "Blob indices must be integers"
      if d matches .unbound then typeError "Blob doesn't support item deletion"
      if !isInt d then typeError s!"'{← typeName d}' object cannot be interpreted as an integer"
      let i ← blobIndex v x
      let n ← index d
      if n < 0 || n > 255 then valueError "byte must be in range(0, 256)"
      blobWrite b k ⟨#[n.toNat.toUInt8]⟩ i
    return .none
  regS blobT "__setitem__" "key, value, /" fun v a => store v a[0]! a[1]!
  regS blobT "__delitem__" "key, /" fun v a => store v a[0]! .unbound

-- ============================================================
-- Rows
-- ============================================================

def rowOf (v : Value) : M Row := do (← payload Row v).get
def names (r : Row) : Array Value := match r.desc with
  | .tuple a => a.map fun d => match d with | .tuple x => x[0]?.getD .none | _ => .none
  | _ => #[]
initialize do
  regNew rowT "cursor, data, /" fun cls a => do
    if !(← isSubclassRaw (typeOf a[0]!) curT) then typeError s!"Row() argument 1 must be sqlite3.Cursor, not {← typeName a[0]!}"
    if !(a[1]!.prim matches .tuple _) then typeError s!"Row() argument 2 must be tuple, not {← typeName a[1]!}"
    mkInst cls ({ data := a[1]!, desc := (← (← cur a[0]!).get).desc } : Row)
  regS rowT "keys" "" fun v _ => do mkList (names (← rowOf v))
  regS rowT "__iter__" "" fun v _ => do getIter (← rowOf v).data
  regS rowT "__len__" "" fun v _ => do
    let .tuple a := (← rowOf v).data.prim | return .int 0
    return .int a.size
  regS rowT "__hash__" "" fun v _ => do
    let r ← rowOf v
    return .int ((← hashV r.desc) ^^^ (← hashV r.data)).toInt64.toInt
  regS rowT "__getitem__" "key, /" fun v a => do
    let r ← rowOf v
    let .tuple d := r.data.prim | return .none
    let x := a[0]!
    if isInt x then
      let i ← index x
      if i > 0x7FFFFFFFFFFFFFFF || i < -0x8000000000000000 then indexError s!"cannot fit '{← typeName x}' into an index-sized integer"
      let j := if i < 0 then i + d.size else i
      if j < 0 || j ≥ d.size then indexError "tuple index out of range"
      return d[j.toNat]!
    if let .slice .. := x then return ← (← getitemHook.get) r.data x
    let some s := x.prim.text? | indexError "Index must be int or string"
    if r.desc matches .none then indexError s!"No item with key {← reprV x}"
    let low (s : String) : String := s.map Char.toLower
    for (n, i) in (names r).zipIdx do
      if let some t := n.text? then
        if t == s || (isAsciiS s && isAsciiS t && low s == low t) then
          match d[i]? with | some v => return v | none => indexError "tuple index out of range"
    indexError "No item with that key"
  let cmp (neg : Bool) (v x : Value) : M Value := do
    if !(← isSubclassRaw (typeOf x) rowT) then return .notImpl
    let r ← rowOf v
    let s ← rowOf x
    let same ← if ← (← eqHook.get) r.desc s.desc then (← eqHook.get) r.data s.data else pure false
    return .bool (same != neg)
  regS rowT "__eq__" "value, /" fun v a => cmp false v a[0]!
  regS rowT "__ne__" "value, /" fun v a => cmp true v a[0]!

-- ============================================================
-- Connections
-- ============================================================

def closeDb (r : Cell Con) : M Unit := do
  let s ← r.get
  if s.db == 0 then return
  let e ← try
      if s.auto == 0 && !(← autocommit s.db) then exec s.db "ROLLBACK"
      pure none
    catch e => pure (some e)
  r.set { s with db := 0 }
  discard <| blockingInt "sqlite3_close_v2" #[.p s.db]
  r.modify ({ · with hooks := #[.none, .none, .none] })
  for i in [0:3] do contexts.modify (·.erase (s.db * 8 + i.toUSize))
  if let some e := e then throw e

def isoLevel (v : Value) : M (Option String) := do
  match v.prim with
  | .none => return none
  | .str s | .wide s =>
    if s.contains '\x00' then valueError "embedded null character"
    let u := s.map Char.toUpper
    if ["", "DEFERRED", "IMMEDIATE", "EXCLUSIVE"].contains u then return some u
    valueError "isolation_level string must be '', 'DEFERRED', 'IMMEDIATE', or 'EXCLUSIVE'"
  | _ => typeError "isolation_level must be str or None"
def autoMode (v : Value) : M Int := do
  match v with
  | .bool b => return if b then 1 else 0
  | v => if v.prim matches .int (-1) then return -1
    valueError "autocommit must be True, False, or sqlite3.LEGACY_TRANSACTION_CONTROL"

def commit (v : Value) (sql : String) : M Unit := do
  let s ← con v
  if s.auto == -1 then
    if !(← autocommit s.db) then exec s.db sql
  else if s.auto == 0 then
    exec s.db sql
    exec s.db "BEGIN"

/-- Handler number `i` of a connection, called through `cb`, or none. -/
def setHook (v f : Value) (i : Nat) (install : USize → USize → M Int) (cb : BaseIO USize) : M Int := do
  let r ← payload Con v
  let s ← r.get
  let put (f : Value) : M Unit := r.modify fun s => { s with hooks := s.hooks.set! i f }
  let ids := s.db * 8 + i.toUSize
  if f matches .none then
    let rc ← install 0 0
    put .none
    contexts.modify (·.erase ids)
    return rc
  -- these entries go when the database is closed
  let w ← ownWeak v
  contexts.modify (·.insert ids do
    let some o ← weakGet (← (w.ref WeakData).get) | return none
    match ← (payload Con o).toBaseIO with
    | .ok r => return (← r.get).hooks[i]?
    | .error _ => return none)
  let rc ← install (← cb) ids
  put f
  return rc

def createFn (db : USize) (name : ByteArray) (n flags : Int) (ctx : USize) (f step final value inverse destroy : USize) (window : Bool) : M Int := do
  let nm := name.push 0
  let some g ← sym? (if window then "sqlite3_create_window_function" else "sqlite3_create_function_v2")
    | fail notSupportedT "create_window_function() requires SQLite 3.25.0 or higher"
  let p ← dataPtr nm
  let r ← if window then callOut g db p (usz n) (usz flags) ctx step final value inverse destroy
    else callOut g db p (usz n) (usz flags) ctx f step final destroy
  return if nm.size == 0 then 1 else int32 (toI r)

initialize do
  regMaker conT fun c _ _ => mkInst c ({} : Con)
  regS conT "__init__" "database, timeout=, detect_types=, isolation_level=, check_same_thread=, factory=, cached_statements=, uri=, *, autocommit=" fun v a => do
    let r ← payload Con v
    let or (i : Nat) (d : Value) := dUnb a[i]! d
    let timeout ← toFloat (or 1 (.float 5))
    let detect ← cInt (or 2 (.int 0))
    let iso ← isoLevel (or 3 (.lit ""))
    let check ← truthy (or 4 (.bool true))
    let cached ← cInt (or 6 (.int 128))
    let uri ← truthy (or 7 (.bool false))
    let auto ← autoMode (or 8 (.int (-1)))
    VM.audit "sqlite3.connect" #[a[0]!]
    let path ← do
      pure (← fsPath a[0]!).b
    if (← r.get).inited then
      r.modify ({ · with inited := false, cache := .none, rowFactory := .none, textFactory := .none })
      closeDb r
    let out ← room 16
    -- SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_URI
    let rc ← blockingInt "sqlite3_open_v2" #[z path, .b out, .i (if uri then 0x46 else 6), .null]
    if rc == 0 then discard <| c "sqlite3_busy_timeout" #[.i (u64 out 0), .i (timeout * 1000).toInt32.toInt]
    let db := (u64 out 0).toUSize
    if db == 0 then outOfMemory
    try
      if rc != 0 then dbError db
      let cache ← call (← call (← getattr (← importModule "functools") "lru_cache") #[.int cached]) #[v]
      r.set { db, detect := detect.toNat, iso, auto, checkThread := check, thread := ← LeanPython.VM.ident, cache, textFactory := strT }
      VM.audit "sqlite3.connect/handle" #[v]
    catch e =>
      r.set { checkThread := check, thread := ← LeanPython.VM.ident }
      discard <| ci "sqlite3_close" #[.p db]
      throw e
    r.modify ({ · with inited := true })
    if auto == 0 then exec db "BEGIN"
    return .none
  regS conT "__del__" "" fun v _ => do
    let r ← payload Con v
    try closeDb r catch e => (← unraisableHook.get) e "Exception ignored in: " v
    return .none
  reg conT "__call__" fun a kw => do
    let s ← con a[0]!
    if !kw.isEmpty then typeError "_sqlite3.Connection() takes no keyword arguments"
    if a.size != 2 then typeError s!"function takes exactly 1 argument ({a.size - 1} given)"
    newStmt s a[1]!
  regS conT "cursor" "factory=" fun v a => newCursor v (if a[0]! matches .unbound then none else some a[0]!)
  regS conT "blobopen" "table, column, row, /, *, readonly=, name=" fun v a => do
    let t ← argS "blobopen" "argument 1" a[0]!
    let col ← argS "blobopen" "argument 2" a[1]!
    if !isInt a[2]! then typeError "expected 'int'"
    let row ← toInt64 a[2]!
    let ro ← optBool a[3]! false
    let name ← argS "blobopen" "argument 'name'" (dUnb a[4]! (.lit "main"))
    let s ← con v
    let out ← room 16
    let rc ← blockingInt "sqlite3_blob_open" #[.p s.db, z name, z t, z col, .i row, .i (if ro then 0 else 1), .b out]
    if rc == 21 then fail interfaceT (← textAt (← c "sqlite3_errstr" #[.i rc]))
    if rc != 0 then dbError s.db
    let b ← mkInst blobT ({ con := v, blob := (u64 out 0).toUSize } : Blob)
    let w ← weakOf b
    (← payload Con v).modify fun s => { s with blobs := s.blobs.insert (u64 out 0).toUSize w }
    return b
  regS conT "close" "" fun v _ => do
    let r ← payload Con v
    let s ← r.get
    checkThread s
    if !s.inited then fail programmingT "Base Connection.__init__ not called."
    for (_, w) in s.blobs.toList do if let some b ← weakGet w then closeBlob (← payload Blob b)
    r.modify ({ · with cache := .none })
    closeDb r
    return .none
  regS conT "commit" "" fun v _ => do commit v "COMMIT"; return .none
  regS conT "rollback" "" fun v _ => do commit v "ROLLBACK"; return .none
  regS conT "create_function" "name, narg, func, *, deterministic=" fun v a => do
    let name ← argS "create_function" "argument 'name'" a[0]!
    let n ← cInt a[1]!
    let det ← optBool a[3]! false
    let s ← con v
    let id ← addContext a[2]!
    let rc ← createFn s.db name n (if det then 0x801 else 1) id (← funcAddr ()) 0 0 0 0 (← destroyAddr ()) false
    if rc != 0 then fail operationalT "Error creating function"
    return .none
  regS conT "create_aggregate" "name, n_arg, aggregate_class" fun v a => do
    let name ← argS "create_aggregate" "argument 'name'" a[0]!
    let n ← cInt a[1]!
    let s ← con v
    let id ← addContext a[2]!
    let rc ← createFn s.db name n 1 id 0 (← stepAddr ()) (← finalAddr ()) 0 0 (← destroyAddr ()) false
    if rc != 0 then fail operationalT "Error creating aggregate"
    return .none
  regS conT "create_window_function" "name, num_params, aggregate_class, /" fun v a => do
    let name ← argS "create_window_function" "argument 1" a[0]!
    let n ← cInt a[1]!
    let s ← con v
    let rc ← if a[2]! matches .none then createFn s.db name n 1 0 0 0 0 0 0 0 true else do
      let id ← addContext a[2]!
      createFn s.db name n 1 id 0 (← stepAddr ()) (← finalAddr ()) (← valueAddr ()) (← inverseAddr ()) (← destroyAddr ()) true
    if rc != 0 then fail programmingT (← textAt (← c "sqlite3_errstr" #[.i rc]))
    return .none
  regS conT "create_collation" "name, callback, /" fun v a => do
    let name ← argS "create_collation" "argument 1" a[0]!
    let s ← con v
    let rc ← if a[1]! matches .none then blockingInt "sqlite3_create_collation_v2" #[.p s.db, z name, .i 1, .null, .null, .null] else do
      if !(← isCallable a[1]!) then typeError "parameter must be callable"
      let id ← addContext a[1]!
      let (cb, d) := (← collateAddr (), ← destroyAddr ())
      let rc ← blockingInt "sqlite3_create_collation_v2" #[.p s.db, z name, .i 1, .p id, .p cb, .p d]
      -- the destructor is not called on failure
      if rc != 0 then contexts.modify (·.erase id)
      pure rc
    if rc != 0 then dbError s.db
    return .none
  regS conT "set_authorizer" "authorizer_callback" fun v a => do
    let s ← con v
    let rc ← setHook v a[0]! 2 (fun f x => ci "sqlite3_set_authorizer" #[.p s.db, .p f, .p x]) (authAddr ())
    if rc != 0 then fail operationalT "Error setting authorizer callback"
    return .none
  regS conT "set_progress_handler" "progress_handler, n" fun v a => do
    let n ← cInt a[1]!
    let s ← con v
    discard <| setHook v a[0]! 1 (fun f x => ci "sqlite3_progress_handler" #[.p s.db, .i (if f == 0 then 0 else n), .p f, .p x]) (progressAddr ())
    return .none
  regS conT "set_trace_callback" "trace_callback" fun v a => do
    let s ← con v
    -- SQLITE_TRACE_STMT
    discard <| setHook v a[0]! 0 (fun f x => ci "sqlite3_trace_v2" #[.p s.db, .i 1, .p f, .p x]) (traceAddr ())
    return .none
  for (n, many) in [("execute", false), ("executemany", true)] do
    regS conT n (if many then "sql, parameters, /" else "sql, parameters=, /") fun v a => do
      if !isStr a[0]! then typeError s!"{n}() argument 1 must be str, not {← typeName a[0]!}"
      query (← newCursor v none) many a[0]! (if a[1]! matches .unbound then none else some a[1]!)
  regS conT "executescript" "sql_script, /" fun v a => do
    let k ← newCursor v none
    discard <| callMeth k "executescript" #[a[0]!]
    return k
  regS conT "interrupt" "" fun v _ => do
    let s ← conOf v
    checkCon s
    discard <| c "sqlite3_interrupt" #[.p s.db]
    return .none
  regS conT "iterdump" "" fun v _ => do
    checkCon (← conOf v)
    call (← getattr (← importModule "sqlite3.dump") "_iterdump") #[v]
  regS conT "backup" "target, *, pages=, progress=, name=, sleep=" fun v a => do
    if !(← isSubclassRaw (typeOf a[0]!) conT) then typeError s!"backup() argument 'target' must be sqlite3.Connection, not {← typeName a[0]!}"
    let pages ← if a[1]! matches .unbound then pure (-1) else cInt a[1]!
    let progress := dUnb a[2]! .none
    let name ← argS "backup" "argument 'name'" (dUnb a[3]! (.lit "main"))
    let sleep ← if a[4]! matches .unbound then pure 0.25 else toFloat a[4]!
    let s ← con v
    let t ← conOf a[0]!
    checkCon t
    if t.db == s.db then valueError "target cannot be the same connection instance"
    if !(progress matches .none) && !(← isCallable progress) then typeError "progress argument must be a callable"
    let pages := if pages == 0 then -1 else pages
    let h ← blocking "sqlite3_backup_init" #[.p t.db, z "main".toUTF8, .p s.db, z name]
    if h == 0 then dbError t.db
    repeat
      let rc ← blockingInt "sqlite3_backup_step" #[.i h, .i pages]
      if !(progress matches .none) then
        try discard <| call progress #[.int rc, .int (← ci "sqlite3_backup_remaining" #[.i h]), .int (← ci "sqlite3_backup_pagecount" #[.i h])]
        catch e => discard <| blockingInt "sqlite3_backup_finish" #[.i h]; throw e
      if rc == 5 || rc == 6 then discard <| blockingInt "sqlite3_sleep" #[.i (sleep * 1000).toInt32.toInt]
      else if rc != 0 then break
    if (← blockingInt "sqlite3_backup_finish" #[.i h]) != 0 then dbError t.db
    return .none
  regS conT "serialize" "*, name=" fun v a => do
    let name ← argS "serialize" "argument 'name'" (dUnb a[0]! (.lit "main"))
    let s ← con v
    let size ← room 16
    let mut p ← blocking "sqlite3_serialize" #[.p s.db, z name, .b size, .i 1]
    let copied := p == 0
    if copied then p ← blocking "sqlite3_serialize" #[.p s.db, z name, .b size, .i 0]
    if p == 0 then fail operationalT s!"unable to serialize '{fsDecode name}'"
    let b ← memAt (usz p) (u64 size 0)
    if copied then discard <| c "sqlite3_free" #[.i p]
    return .bytes b
  regS conT "deserialize" "data, /, *, name=" fun v a => do
    let d ← match a[0]!.prim with | .str s | .wide s => encodeS s "utf-8" "strict" | _ => bytesArg a[0]!
    let name ← argS "deserialize" "argument 'name'" (dUnb a[1]! (.lit "main"))
    let s ← con v
    let p ← c "sqlite3_malloc64" #[.i d.size]
    if p == 0 then outOfMemory
    memWrite (usz p) d
    -- SQLITE_DESERIALIZE_FREEONCLOSE | SQLITE_DESERIALIZE_RESIZEABLE
    if (← blockingInt "sqlite3_deserialize" #[.p s.db, z name, .i p, .i d.size, .i d.size, .i 3]) != 0 then dbError s.db
    return .none
  regS conT "__enter__" "" fun v _ => do checkCon (← conOf v); return v
  regS conT "__exit__" "type, value, traceback, /" fun v a => do
    if a.all (· matches .none) then
      try commit v "COMMIT" catch e =>
        try commit v "ROLLBACK" catch x => setattr x "__context__" e; throw x
        throw e
    else commit v "ROLLBACK"
    return .bool false
  let limit (v : Value) (cat n : Int) : M Value := do
    let s ← con v
    let old ← ci "sqlite3_limit" #[.p s.db, .i cat, .i n]
    if old < 0 then fail programmingT "'category' is out of bounds"
    return .int old
  regS conT "setlimit" "category, limit, /" fun v a => do limit v (← cInt a[0]!) (← cInt a[1]!)
  regS conT "getlimit" "category, /" fun v a => do limit v (← cInt a[0]!) (-1)
  let config (v : Value) (op : Int) (on : Int) : M Int := do
    let s ← con v
    if !((intConfigs ()).any fun n => (n : Int) == op) then valueError s!"unknown config 'op': {op}"
    let out ← room 16
    if (← ci "sqlite3_db_config" #[.p s.db, .i op, .i on, .b out]) != 0 then dbError s.db
    return i32 out 0
  regS conT "setconfig" "op, enable=, /" fun v a => do
    let on : Int := if ← optBool a[1]! true then 1 else 0
    if (← config v (← cInt a[0]!) on) != on then fail operationalT "Unable to set config"
    return .none
  regS conT "getconfig" "op, /" fun v a => do return .bool ((← config v (← cInt a[0]!) (-1)) != 0)
  let open' (v : Value) : M Con := do let s ← conOf v; checkCon s; return s
  regGet conT "isolation_level" (fun v => do return match (← open' v).iso with | some s => mkText s | none => .none) (some fun v x => do
    if x matches .unbound then raise "AttributeError" "cannot delete attribute"
    if x matches .none then
      (← payload Con v).modify ({ · with iso := none })
      commit v "COMMIT"
    else
      let i ← isoLevel x
      (← payload Con v).modify ({ · with iso := i }))
  regGet conT "total_changes" fun v => do return .int (← ci "sqlite3_total_changes" #[.p (← open' v).db])
  regGet conT "in_transaction" fun v => do return .bool (!(← autocommit (← open' v).db))
  regGet conT "autocommit" (fun v => do
    return match (← con v).auto with | 1 => .bool true | 0 => .bool false | n => .int n) (some fun v x => do
    let s ← con v
    let m ← autoMode x
    (← payload Con v).modify ({ · with auto := m })
    if m == 1 then if !(← autocommit s.db) then exec s.db "COMMIT"
    if m == 0 then if ← autocommit s.db then exec s.db "BEGIN")
  for (n, t) in excClasses do regGet conT n (fun _ => return t) none true
  regGet conT "row_factory" (fun v => return (← conOf v).rowFactory) (some fun v x => do (← payload Con v).modify ({ · with rowFactory := dUnb x .none })) true
  regGet conT "text_factory" (fun v => return (← conOf v).textFactory) (some fun v x => do (← payload Con v).modify ({ · with textFactory := dUnb x .none })) true

-- ============================================================
-- The module
-- ============================================================

/-- The methods that depend on how the library was made. -/
def extensionMethods : BaseIO Unit := do
  if (← sym? "sqlite3_load_extension").isNone then return
  regS conT "enable_load_extension" "enable, /" fun v a => do
    let on ← truthy a[0]!
    VM.audit "sqlite3.enable_load_extension" #[v, .bool on]
    let s ← con v
    if (← ci "sqlite3_enable_load_extension" #[.p s.db, .i (if on then 1 else 0)]) != 0 then fail operationalT "Error enabling load extension"
    return .none
  regS conT "load_extension" "name, /, *, entrypoint=" fun v a => do
    let name ← argS "load_extension" "argument 1" a[0]!
    let entry ← if a[1]! matches .unbound | .none then pure Arg.null else z <$> argS "load_extension" "argument 'entrypoint'" a[1]!
    VM.audit "sqlite3.load_extension" #[v, a[0]!]
    let s ← con v
    let out ← room 16
    if (← ci "sqlite3_load_extension" #[.p s.db, z name, entry, .b out]) != 0 then
      let m ← textAt (u64 out 0)
      discard <| c "sqlite3_free" #[.i (u64 out 0)]
      fail operationalT m
    return .none

initialize do
  nativeCond.modify (·.insert "_sqlite3" load)
  defMod "_sqlite3" do
    if ← load then extensionMethods
    let m := "_sqlite3"
    let safe := match (← c? "sqlite3_threadsafe" #[]).map int32 with | some 1 => 3 | some 2 => 1 | _ => 0
    let version ← match ← c? "sqlite3_libversion" #[] with | some p => textAt p | none => pure ""
    return (errorCodes.get ++ otherCodes.get).map (fun (k, n) => (k, Value.int n)) ++ excClasses ++ [
      ("PARSE_DECLTYPES", .int 1), ("PARSE_COLNAMES", .int 2), ("LEGACY_TRANSACTION_CONTROL", .int (-1)),
      ("Connection", conT), ("Cursor", curT), ("Blob", blobT), ("Row", rowT), ("PrepareProtocol", protoT),
      ("adapters", adapters), ("converters", converters), ("_deprecated_version", .lit "2.6.0"),
      ("sqlite_version", mkText version), ("threadsafety", .int safe),
      ("connect", ← fnV "connect" fun a kw => do
        let f := match a[5]? with | some f => f | none => ((kw.find? (·.1 == "factory")).map (·.2)).getD conT
        callKw f a kw),
      ← fnS m "complete_statement" "statement" fun a => do
        return .bool ((← ci "sqlite3_complete" #[z (← argS "complete_statement" "argument 'statement'" a[0]!)]) != 0),
      ← fnS m "register_adapter" "type, adapter, /" fun a => do
        if [intT, floatT, strT, bytearrayT].any (isCls a[0]!) then baseAdapted.set true
        if !(a[0]! matches .cls _) then typeError s!"register_adapter() argument 1 must be type, not {← typeName a[0]!}"
        if let .dict r := adapters then dictSetR r (.tuple #[a[0]!, protoT]) a[1]!
        return .none,
      ← fnS m "register_converter" "typename, converter, /" fun a => do
        if !isStr a[0]! then typeError s!"register_converter() argument 1 must be str, not {← typeName a[0]!}"
        if let .dict r := converters then dictSetR r (← callMeth a[0]! "upper" #[]) a[1]!
        return .none,
      ← fnS m "enable_callback_tracebacks" "enable, /" fun a => do tracebacks.set ((← cInt a[0]!) != 0); return .none,
      ← fnS m "adapt" "obj, proto=, alt=, /" fun a => adapt a[0]! (dUnb a[1]! protoT) (if a[2]! matches .unbound then none else some a[2]!)]

end LeanPython.VM.SqliteMod
