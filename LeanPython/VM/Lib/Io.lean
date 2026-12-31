/- `_io`: files, buffers and text streams. -/
import LeanPython.VM.Memview
import LeanPython.VM.Lib.Codecs
import LeanPython.VM.Lib.Posix
set_option autoImplicit false

namespace LeanPython.VM
open Ffi

/-- What `PyFile_SetOpenCodeHook` gave. -/
initialize openCodeHook : Cell (Option (Value → M Value)) ← mkCell none

initialize unsupT : Value ← do
  let c ← mkTypeB "UnsupportedOperation" #[excT "OSError", excT "ValueError"] "io"
  openCls c
  return c
def unsup {α : Type} (m : String) : M α := do throw (← call unsupT #[mkText m])

initialize ioBaseT : Value ← do
  let t ← mkCls "_io" "_IOBase" (dict := true) (weak := true)
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t
initialize rawBaseT : Value ← mkCls "_io" "_RawIOBase" ioBaseT
initialize bufBaseT : Value ← mkCls "_io" "_BufferedIOBase" ioBaseT
initialize textBaseT : Value ← mkCls "_io" "_TextIOBase" ioBaseT
initialize fileIOT : Value ← mkCls "_io" "FileIO" rawBaseT
initialize bytesIOT : Value ← mkCls "_io" "BytesIO" bufBaseT
/-- What the views of a `BytesIO` refer to. -/
initialize bytesIOBufT : Value ← mkCls "_io" "_BytesIOBuffer" (final := true)
initialize stringIOT : Value ← mkCls "_io" "StringIO" textBaseT
initialize bufCommonT : Value ← mkCls "_io" "_BufferedIOMixin" bufBaseT
initialize bufReaderT : Value ← mkCls "_io" "BufferedReader" bufBaseT
initialize bufWriterT : Value ← mkCls "_io" "BufferedWriter" bufBaseT
initialize bufRandomT : Value ← mkCls "_io" "BufferedRandom" bufBaseT
initialize bufPairT : Value ← mkCls "_io" "BufferedRWPair" bufBaseT
initialize textIOT : Value ← mkCls "_io" "TextIOWrapper" textBaseT
initialize nlDecT : Value ← mkCls "_io" "IncrementalNewlineDecoder" objectT

def closedErr {α : Type} : M α := valueError "I/O operation on closed file."
def isClosed (v : Value) : M Bool := do truthy (← getattr v "closed")
def chkClosed (v : Value) : M Unit := do if ← isClosed v then closedErr
def blockErr {α : Type} (n : Nat) : M α := do
  throw (← call (excT "BlockingIOError") #[.int (Ffi.plat 11 35), .lit "write could not complete without blocking", .int n])
def bytesResult (v : Value) (what : String) : M ByteArray := do
  match v.prim with | .bytes b => return b | _ => typeError s!"{what}, not '{← typeName v}'"
/-- Offset given to a seek or a truncation. -/
def offT (v : Value) : M Int := do
  match ← index? v with
  | some n =>
    if n > 0x7FFFFFFFFFFFFFFF || n < -0x8000000000000000 then raise "OverflowError" "cannot fit 'int' into an offset-sized integer"
    return n
  | none => typeError s!"'{← typeName v}' object cannot be interpreted as an integer"
/-- `PyLong_Check` -/
def isLong (v : Value) : Bool := v.prim matches .int _ | .bool _
/-- An `int` of C: `whence`, 0 when it is absent. -/
def whenceArg (v : Value) : M Int := do
  if v matches .unbound then return 0
  let n ← index v
  if n > 0x7FFFFFFF || n < -0x80000000 then raise "OverflowError" "Python int too large to convert to C int"
  return n
/-- Size argument: `None` and absent stand for -1. As all arguments, it is to be read before the state of the stream: its `__index__` may change
the stream, or close it. -/
def sizeArg (v : Value) : M Int := do
  match v with
  | .none | .unbound => return -1
  | v =>
    let some n ← index? v | typeError s!"argument should be integer or None, not '{← typeName v}'"
    if n > 0x7FFFFFFFFFFFFFFF || n < -0x8000000000000000 then raise "OverflowError" s!"cannot fit '{← typeName v}' into an index-sized integer"
    return n

/-- The same for `truncate`, where `None` is the present position. -/
def sizeArg? (v : Value) : M (Option Int) := do if v matches .unbound | .none then return none else some <$> sizeArg v

def readAll (v : Value) : M Value := do
  let mut out := ByteArray.empty
  let mut any := false
  repeat
    let d ← callMeth v "read" #[.int 8192]
    if d matches .none then
      if !any then return .none
      break
    let b ← bytesResult d "read() should return bytes" |> fun (x : M ByteArray) => do
      match d.prim with | .bytes _ => x | _ => typeError "read() should return bytes"
    if b.size == 0 then break
    any := true
    if (out.size + b.size) / 0x1000000 != out.size / 0x1000000 then sizeOk (2 * (out.size + b.size))
    out := out ++ b
  return .bytes out

/-- Thread that runs (a copy of `curThread`, which is not known here), and number of forks this process comes from. -/
initialize ioThread : Cell Nat ← mkCell 0
initialize ioForks : Cell Nat ← mkCell 0
def ioMe : BaseIO Nat := do return (← ioForks.get) <<< 48 + ((← ioThread.get) &&& 0xFFFFFFFFFFFF) + 1

def initIOBase : BaseIO Unit := do
  afterForkChild.modify fun old => do old; ioForks.modify (· + 1)
  -- as those of a type written in C: it has no text
  let dict ← ((← dictDescr.get) ioBaseT).1
  if let .desc _ d := dict then (d.ref DescData).modify ({ · with doc := .none })
  regV ioBaseT "__dict__" dict
  let t := ioBaseT
  let un (c : Value) (n sig msg : String) : BaseIO Unit := regS c n sig fun _ _ => unsup msg
  regS t "seek" "offset, whence=, /" fun _ a => do
    discard <| whenceArg a[0]!; discard <| whenceArg a[1]!
    unsup "seek"
  regS t "tell" "" fun v _ => callMeth v "seek" #[.int 0, .int 1]
  un t "truncate" "size=, /" "truncate"
  let internalClosed (v : Value) : M Bool := do
    let some d ← dictOf? v | return false
    return ((← rdDict d).getStr? "__IOBase_closed").isSome
  regS t "flush" "" fun v _ => do if ← internalClosed v then closedErr else return .none
  regS t "close" "" fun v _ => do
    if ← internalClosed v then return .none
    let r ← (callMeth v "flush" #[]).toBaseIO
    if let some d ← dictOf? v then modDict d (·.setStr "__IOBase_closed" (.bool true))
    match r with | .ok _ => return .none | .error e => throw e
  regGet t "closed" fun v => return .bool (← internalClosed v)
  regS t "__del__" "" fun v _ => do
    let closed ← try (some <$> isClosed v) catch _ => pure none
    if closed.getD false then return .none
    if closed.isNone then return .none
    if let some d ← dictOf? v then modDict d (·.setStr "_finalizing" (.bool true))
    try discard <| callMeth v "close" #[] catch _ => pure ()
    return .none
  for (n, w) in [("seekable", "seekable"), ("readable", "readable"), ("writable", "writable")] do
    regS t n "" fun _ _ => return .bool false
    let cn := "_check" ++ String.singleton n.front.toUpper ++ (n.drop 1).toString
    reg t cn fun a _ => do
      if !(← truthy (← callMeth a[0]! n #[])) then unsup s!"File or stream is not {w}." else return .bool true
  reg t "_checkClosed" fun a _ => do chkClosed a[0]!; return .none
  un t "fileno" "" "fileno"
  regS t "isatty" "" fun v _ => do chkClosed v; return .bool false
  regS t "__enter__" "" fun v _ => do chkClosed v; return v
  reg t "__exit__" fun a _ => callMeth a[0]! "close" #[]
  regS t "__iter__" "" fun v _ => do chkClosed v; return v
  regS t "__next__" "" fun v _ => do
    let l ← callMeth v "readline" #[]
    if (← pyLen l) == 0 then stopIter .none else return l
  regS t "readline" "size=, /" fun v a => do
    let limit ← sizeArg a[0]!
    let hasPeek := (← tryAttr v "peek").isSome
    let mut out := ByteArray.empty
    while limit < 0 || out.size < limit do
      let mut n : Nat := 1
      if hasPeek then
        let p ← callMeth v "peek" #[.int 1]
        let .bytes b := p.prim | raise "OSError" s!"peek() should have returned a bytes object, not '{← typeName p}'"
        if b.size > 0 then
          n := match b.data.idxOf? 10 with | some i => i + 1 | none => b.size
          if limit ≥ 0 then n := min n (limit - out.size).toNat
      let r ← callMeth v "read" #[.int n]
      let .bytes b := r.prim | raise "OSError" s!"read() should have returned a bytes object, not '{← typeName r}'"
      if b.size == 0 then break
      out := out ++ b
      if b[b.size - 1]! == 10 then break
    return .bytes out
  regS t "readlines" "hint=, /" fun v a => do
    let h ← sizeArg a[0]!
    let mut out := #[]
    let mut n := 0
    let it ← getIter v
    repeat
      let some l ← next? it | break
      out := out.push l
      if h > 0 then
        n := n + (← pyLen l)
        if n > h then break
    mkList out
  regS t "writelines" "lines, /" fun v a => do
    chkClosed v
    let it ← getIter a[0]!
    repeat
      let some l ← next? it | break
      discard <| callMeth v "write" #[l]
    return .none
  -- raw streams
  regS rawBaseT "read" "size=, /" fun v a => do
    let n ← sizeArg a[0]!
    if n < 0 then return ← callMeth v "readall" #[]
    let r ← mkU (repByte n.toNat 0 : ByteArray)
    match ← callMeth v "readinto" #[.bytearray r] with
    | .none => return .none
    | k =>
      let k ← ssize k
      return .bytes ((← (r.ref ByteArray).get).extract 0 k.toNat)
  regS rawBaseT "readall" "" fun v _ => readAll v
  for n in ["readinto", "write"] do reg rawBaseT n fun _ _ => raise "NotImplementedError" ""
  -- buffered streams
  un bufBaseT "detach" "" "detach"
  for n in ["read", "read1"] do regS bufBaseT n "size=, /" fun _ a => do discard <| whenceArg a[0]!; unsup n
  un bufBaseT "write" "b, /" "write"
  for (n, m) in [("readinto", "read"), ("readinto1", "read1")] do
    regS bufBaseT n "buffer, /" fun v a => do
      let w ← needWritable a[0]! s!"{n}() argument must be read-write bytes-like object, not {← typeName a[0]!}"
      let r ← callMeth v m #[.int w.nbytes]
      let .bytes b := r.prim | typeError "read() should return bytes"
      if b.size > w.nbytes then valueError s!"read() returned too much data: {w.nbytes} bytes requested, {b.size} returned"
      w.write b
      return .int b.size
  -- text streams
  un textBaseT "detach" "" "detach"
  un textBaseT "read" "size=, /" "read"
  un textBaseT "readline" "size=, /" "readline"
  un textBaseT "write" "s, /" "write"
  for n in ["encoding", "newlines", "errors"] do regGet textBaseT n fun _ => return .none

-- ============================================================
-- FileIO
-- ============================================================

structure FileSt where
  fd : Int := -1
  created : Bool := false
  readable : Bool := false
  writable : Bool := false
  appending : Bool := false
  seekable : Option Bool := none
  closefd : Bool := true
  blksize : Nat := 8192
instance : Nonempty FileSt := ⟨{}⟩

def fullName (v : Value) : M String := do
  let c := typeOf v
  return s!"{← strV (← getattr c "__module__")}.{← strV (← getattr c "__qualname__")}"

/-- `repr` of the `name` of the file `v`, which may be that file. -/
def nameRepr (v n : Value) : M String := do
  let r ← withReprGuard v "\x00" (reprV n)
  if r == "\x00" then raise "RuntimeError" s!"reentrant call inside {← fullName v}.__repr__"
  return r

def fileSt (v : Value) : M (Cell FileSt) := payload FileSt v
def fileOpen (v : Value) : M FileSt := do
  let s ← (← fileSt v).get
  if s.fd < 0 then valueError "I/O operation on closed file"
  return s
def FileSt.mode (s : FileSt) : String :=
  if s.created then (if s.readable then "xb+" else "xb") else if s.appending then (if s.readable then "ab+" else "ab")
  else if s.readable then (if s.writable then "rb+" else "rb") else "wb"

/-- Read once; `none` when it would block. -/
def fdReadOpt (fd : Int) (n : Nat) : M (Option ByteArray) := do
  sizeOk n
  let b ← room n
  let r ← blocking "read" #[.i fd, .b b, .i n]
  if int32 r == -1 then
    match linuxErr (← errno) with
    | 11 => return none
    | 4 => (← signalHook.get); return some (← fdRead fd n)
    | _ => osErr
  return some (if r.toNat == b.size then b else b.extract 0 r.toNat)
partial def fdWriteOpt (fd : Int) (b : ByteArray) : M (Option Nat) := do
  if fd == 1 && (← capture.get).isSome then
    capture.modify (·.map (·.push (fsDecode b)))
    return some b.size
  let r ← blocking "write" #[.i fd, .b b, .i b.size]
  if int32 r == -1 then
    match linuxErr (← errno) with
    | 11 => return none
    | 4 => (← signalHook.get); fdWriteOpt fd b
    | _ => osErr
  else return some r.toNat
/-- What is left of a file. The descriptor is asked for before each read: another thread may close the file meanwhile, and the system give the same
number to another one. -/
partial def fdReadAll (fd : M Int) (hint : Nat) : M (Option ByteArray) := do
  let mut out := ByteArray.empty
  let mut want := hint
  repeat
    match ← fdReadOpt (← fd) want with
    | none => if out.size == 0 then return none else break
    | some b =>
      if b.size == 0 then break
      if out.size > 0 then sizeOk (2 * (out.size + b.size))
      out := if out.size == 0 then b else out ++ b
      want := max 65536 (min out.size 16777216)
  return some out
def fileReadAll (r : Cell FileSt) : M (Option ByteArray) := do
  let s ← r.get
  let st ← statRaw s.fd .empty 0x1000
  let pos ← c "lseek" #[.i s.fd, .i 0, .i 1]
  let hint := match st with
    | some b => if pos ≥ 0 && (statSize b : Int) ≥ pos then (statSize b - pos.toNat) + 1 else 8192
    | none => 8192
  fdReadAll (return (← r.get).fd) (max hint 512)

/-- Warning about a file left open, issued when it is finalized. -/
def deallocWarn (v src : Value) : M Unit := do
  let s ← (← fileSt v).get
  if s.fd ≥ 0 && s.closefd then
    let msg := mkText s!"unclosed file {← reprV src}"
    discard <| call (← getattr (← importModule "_warnings") "warn") #[msg, excT "ResourceWarning", .int 1, src]
def isFinalizing (v : Value) : M Bool := do
  let some d ← dictOf? v | return false
  return ((← rdDict d).getStr? "_finalizing").isSome
/-- The member `_finalizing`, which `__del__` of `_IOBase` sets. -/
def regFinalizing (t : Value) : BaseIO Unit :=
  regGet t "_finalizing" (fun v => return .bool (← isFinalizing v)) (member := true) (some fun v x => do
    let .bool b := x | typeError (if x matches .unbound then "can't delete numeric/char attribute" else "attribute value type must be bool")
    if let some d ← dictOf? v then if b then modDict d (·.setStr "_finalizing" x) else discard <| dropStr d "_finalizing")
def fileCloseFd (v : Value) : M Unit := do
  let r ← fileSt v
  let s ← r.get
  if s.fd ≥ 0 && s.closefd then
    r.modify ({ · with fd := -1 })
    if int32 (← c "close" #[.i s.fd]) == -1 then if (← errno) != 4 then osErr
  else r.modify ({ · with fd := -1 })

def fileInit (v file : Value) (mode : String) (closefd : Bool) (opener : Value) : M Unit := do
  let r ← fileSt v
  if (← r.get).fd ≥ 0 then if (← r.get).closefd then fileCloseFd v else r.modify ({ · with fd := -1 })
  let fd ← match file.prim with
    | .int _ | .bool _ => do
      let n ← index file
      if n > 0x7FFFFFFF || n < -0x80000000 then typeError s!"expected str, bytes or os.PathLike object, not {← typeName file}"
      if n < 0 then valueError "negative file descriptor"
      pure n
    | .float _ => typeError "integer argument expected, got float" |> fun (_ : M Int) => pure (-1)
    | _ => if (← bytesOf? file).isNone && !(file.prim matches .str _ | .wide _) then (do match ← index? file with | some n => (if n < 0 then valueError "negative file descriptor" else pure n) | none => pure (-1)) else pure (-1)
  let mut st : FileSt := { closefd }
  let mut rwa := 0
  let mut plus := false
  let bad {α : Type} : M α := valueError "Must have exactly one of create/read/write/append mode and at most one plus"
  let mut flags : Nat := 0
  for ch in mode.toList do
    match ch with
    | 'x' => if rwa > 0 then bad
             rwa := 1; st := { st with created := true, writable := true }; flags := flags ||| plat 0o300 0xA00
    | 'r' => if rwa > 0 then bad
             rwa := 1; st := { st with readable := true }
    | 'w' => if rwa > 0 then bad
             rwa := 1; st := { st with writable := true }; flags := flags ||| plat 0o1100 0x600
    | 'a' => if rwa > 0 then bad
             rwa := 1; st := { st with writable := true, appending := true }; flags := flags ||| plat 0o2100 0x208
    | 'b' => pure ()
    | '+' => if plus then bad
             plus := true; st := { st with readable := true, writable := true }
    | _ => valueError s!"invalid mode: {mode}"
  if rwa == 0 then bad
  flags := flags ||| (if st.readable && st.writable then 2 else if st.readable then 0 else 1) ||| plat 0o2000000 0x1000000
  if fd < 0 then discard <| fsPath file
  audit "open" #[file, mkText mode, .int flags]
  if fd ≥ 0 then st := { st with fd }
  else
    let p ← fsPath file
    if !closefd then valueError "Cannot use closefd=False with file name"
    if opener matches .none | .unbound then
      let n ← match ← Vfs.open? p.b flags file (dirErr := 21) with
        | some fd => pure fd
        | none => sys "open" #[z p.b, .i flags, .i 0o666] file
      st := { st with fd := int32 n }
    else
      let x ← call opener #[file, .int flags]
      let n ← match x.prim with
        | .int _ => cInt x
        | _ => typeError "expected integer from opener"
      if n < 0 then valueError s!"opener returned {n}"
      discard <| c "fcntl" #[.i n, .i 2, .i 1]
      st := { st with fd := n }
  try
    match ← statRaw st.fd .empty 0x1000 with
    | some b =>
      if statMode b &&& 0o170000 == 0o040000 then
        osErrN 21 file
      let bs := u32 b 4
      st := { st with blksize := if bs > 1 then bs else 8192 }
    | none => if (← errno) == 9 then osErrN 9
    r.set st
    setattr v "name" file
    if st.appending then
      if int32 (← c "lseek" #[.i st.fd, .i 0, .i 2]) == -1 && fd < 0 then
        let e ← errno
        if e != 29 then osErrN e
  catch e =>
    -- a descriptor given by the caller stays open
    r.modify ({ · with fd := -1 })
    if fd < 0 then discard <| c "close" #[.i st.fd]
    throw e

def fileSeek (s : FileSt) (off : Int) (whence : Int) : M Int := do
  let r ← c "lseek" #[.i s.fd, .i off, .i whence]
  if r < 0 then osErr else return r
def fileSeekable (v : Value) : M Bool := do
  let r ← fileSt v
  match (← r.get).seekable with
  | some b => return b
  | none =>
    let ok := (← c "lseek" #[.i (← r.get).fd, .i 0, .i 1]) ≥ 0
    r.modify ({ · with seekable := some ok })
    return ok

def initFileIO : BaseIO Unit := do
  let t := fileIOT
  regStatic t "__new__" fun a _ => mkInst a[0]! ({} : FileSt)
  regS t "__init__" "file, mode=, closefd=, opener=" fun v a => do
    let m ← match a[1]! with | .unbound => pure "r" | m => match m.prim with | .str s | .wide s => pure s | _ => typeError s!"FileIO() argument 'mode' must be str, not {← typeName m}"
    fileInit v a[0]! m (← optBool a[2]! true) a[3]!
    return .none
  let modeErr {α : Type} (w : String) : M α := unsup s!"File not open for {w}"
  let opt (b : Option ByteArray) : Value := match b with | some b => .bytes b | none => .none
  regS t "read" "size=, /" fun v a => do
    let n ← sizeArg a[0]!
    let s ← fileOpen v
    if !s.readable then modeErr "reading"
    if n < 0 then return opt (← fileReadAll (← fileSt v))
    return opt (← fdReadOpt s.fd (min n.toNat 0x7ffff000))
  regS t "readall" "" fun v _ => do
    discard <| fileOpen v
    return opt (← fileReadAll (← fileSt v))
  regS t "readinto" "buffer, /" fun v a => do
    let w ← needWritable a[0]! s!"readinto() argument 1 must be read-write bytes-like object, not {← typeName a[0]!}"
    let s ← fileOpen v
    if !s.readable then modeErr "reading"
    match ← fdReadOpt s.fd w.nbytes with
    | none => return .none
    | some b => w.write b; return .int b.size
  regS t "write" "b, /" fun v a => do
    withBytes a[0]! fun b => do
      let s ← fileOpen v
      if !s.writable then modeErr "writing"
      match ← fdWriteOpt s.fd b with | none => return .none | some n => return .int n
  regS t "seek" "pos, whence=, /" fun v a => do
    let w ← whenceArg a[1]!
    let s ← fileOpen v
    if a[0]!.prim matches .float _ then typeError "'float' object cannot be interpreted as an integer"
    return .int (← fileSeek s (← offT a[0]!) w)
  regS t "tell" "" fun v _ => do return .int (← fileSeek (← fileOpen v) 0 1)
  regS t "truncate" "size=, /" fun v a => do
    let s ← fileOpen v
    if !s.writable then modeErr "writing"
    let n ← match a[0]! with | .unbound | .none => fileSeek s 0 1 | x => offT x
    discard <| sys "ftruncate" #[.i s.fd, .i n]
    return .int n
  regS t "close" "" fun v _ => do
    let s ← (← fileSt v).get
    -- `_IOBase.close` flushes and marks the object
    let r ← (do discard <| call (← getattr rawBaseT "close") #[v] : M Unit).toBaseIO
    if !s.closefd then (← fileSt v).modify ({ · with fd := -1 })
    else
      if ← isFinalizing v then deallocWarn v v
      fileCloseFd v
    match r with | .ok _ => return .none | .error e => throw e
  regS t "seekable" "" fun v _ => do discard <| fileOpen v; return .bool (← fileSeekable v)
  regS t "readable" "" fun v _ => do return .bool (← fileOpen v).readable
  regS t "writable" "" fun v _ => do return .bool (← fileOpen v).writable
  regS t "fileno" "" fun v _ => do return .int (← fileOpen v).fd
  regS t "isatty" "" fun v _ => do return .bool ((← ci "isatty" #[.i (← fileOpen v).fd]) == 1)
  regS t "_dealloc_warn" "source, /" fun v a => do deallocWarn v a[0]!; return .none
  regFinalizing t
  regGet t "closed" fun v => return .bool ((← (← fileSt v).get).fd < 0)
  regGet t "closefd" fun v => return .bool (← (← fileSt v).get).closefd
  regGet t "mode" fun v => return mkText (← (← fileSt v).get).mode
  regGet t "_blksize" (fun v => return .int (← (← fileSt v).get).blksize) (some fun v x => do let n ← index x; (← fileSt v).modify ({ · with blksize := n.toNat })) true
  regS t "__repr__" "" fun v _ => do
    let s ← (← fileSt v).get
    if s.fd < 0 then return .lit "<_io.FileIO [closed]>"
    let cf := if s.closefd then "True" else "False"
    match ← tryAttr v "name" with
    | none => return mkText s!"<_io.FileIO fd={s.fd} mode='{s.mode}' closefd={cf}>"
    | some n => return mkText s!"<_io.FileIO name={← nameRepr v n} mode='{s.mode}' closefd={cf}>"
  cannotPickle t

-- ============================================================
-- BytesIO
-- ============================================================

structure BIO where
  /-- `ByteArray` -/
  data : U
  pos : Nat := 0
  closed : Bool := false
instance : Nonempty BIO := ⟨⟨Classical.choice inferInstance, 0, false⟩⟩

def bioSt (v : Value) : M (Cell BIO × BIO) := do
  let c ← payload BIO v
  let s ← c.get
  if s.closed then closedErr
  return (c, s)

/-- Position after the next line end, at most `lim`. -/
partial def lineEnd (b : ByteArray) (i lim : Nat) : Nat :=
  if i ≥ lim then lim else if b.get! i == 10 then i + 1 else lineEnd b (i + 1) lim

def bioWrite (c : Cell BIO) (s : BIO) (b : ByteArray) : M Unit := do
  noExports s.data
  if b.size == 0 then return
  let n := (← (s.data.ref ByteArray).get).size
  -- past the end there are zeros first, made apart: then two larger places, one after the other
  if s.pos > n then sizeOk (4 * (s.pos + b.size)) else cellRoom s.data (s.pos + b.size - n)
  if s.pos > n then (s.data.ref ByteArray).modify fun d => d ++ repByte (s.pos - n) 0
  (s.data.ref ByteArray).modify fun d => if s.pos == d.size then d ++ b else b.copySlice 0 d s.pos b.size
  c.modify ({ · with pos := s.pos + b.size })

def initBytesIO : BaseIO Unit := do
  let t := bytesIOT
  /- `write_bytes` -/
  let put (v x : Value) : M Nat := do
    let (c, s) ← bioSt v
    noExports s.data
    if let .bytes b := x then bioWrite c s b; return b.size
    -- the `__buffer__` of an object may use the stream
    let m ← needBuf x
    let (c, s) ← bioSt v
    let b ← m.bytes
    bioWrite c s b
    return b.size
  regStatic t "__new__" fun a _ => do mkInst a[0]! ({ data := ← mkU ByteArray.empty } : BIO)
  regS t "__init__" "initial_bytes=" fun v a => do
    let c ← payload BIO v
    let s ← c.get
    noExports s.data
    c.set { s with data := ← mkU ByteArray.empty, pos := 0 }
    match a[0]! with
    | .unbound | .none => pure ()
    | .bytes b => c.set { data := ← mkU b }
    | x => discard <| put v x; c.modify ({ · with pos := 0 })
    return .none
  for n in ["readable", "writable", "seekable"] do regS t n "" fun v _ => do discard <| bioSt v; return .bool true
  regS t "flush" "" fun v _ => do discard <| bioSt v; return .none
  regS t "isatty" "" fun v _ => do discard <| bioSt v; return .bool false
  regS t "tell" "" fun v _ => do return .int (← bioSt v).2.pos
  -- to look at; what is given back whole is that of `cellBytes`
  let get (s : BIO) : BaseIO ByteArray := (s.data.ref ByteArray).get
  let rd (v n : Value) : M Value := do
    let k ← sizeArg n
    let (c, s) ← bioSt v
    let b ← get s
    let left := b.size - s.pos
    let k := if k < 0 then left else min k.toNat left
    c.modify ({ · with pos := s.pos + k })
    return .bytes (← if k == b.size then cellBytes s.data else pure (b.extract s.pos (s.pos + k)))
  regS t "read" "size=, /" fun v a => rd v a[0]!
  regS t "read1" "size=, /" fun v a => rd v a[0]!
  let line (v : Value) (k : Int) : M ByteArray := do
    let (c, s) ← bioSt v
    let b ← get s
    let lim := if k < 0 then b.size else min b.size (s.pos + k.toNat)
    let e := if s.pos ≥ b.size then s.pos else lineEnd b s.pos lim
    c.modify ({ · with pos := e })
    return b.extract s.pos e
  regS t "readline" "size=, /" fun v a => do return .bytes (← line v (← sizeArg a[0]!))
  regS t "__next__" "" fun v _ => do
    let l ← line v (-1)
    if l.size == 0 then stopIter .none else return .bytes l
  regS t "readlines" "size=, /" fun v a => do
    discard <| bioSt v
    let h ← match a[0]! with
      | .unbound | .none => pure (-1 : Int)
      | x => if isLong x then ssize x else typeError s!"integer argument expected, got '{← typeName x}'"
    let mut out := #[]
    let mut n := 0
    repeat
      let l ← line v (-1)
      if l.size == 0 then break
      out := out.push (.bytes l)
      n := n + l.size
      if h > 0 && n ≥ h then break
    mkList out
  regS t "readinto" "buffer, /" fun v a => do
    let w ← needWritable a[0]! s!"readinto() argument must be read-write bytes-like object, not {← typeName a[0]!}"
    let (c, s) ← bioSt v
    let b ← get s
    let k := min w.nbytes (b.size - s.pos)
    let part := b.extract s.pos (s.pos + k)
    c.modify ({ · with pos := s.pos + k })
    w.write part
    return .int k
  regS t "write" "b, /" fun v a => do
    return .int (← put v a[0]!)
  regS t "writelines" "lines, /" fun v a => do
    discard <| bioSt v
    let it ← getIter a[0]!
    repeat
      let some l ← next? it | break
      discard <| put v l
    return .none
  regS t "seek" "pos, whence=, /" fun v a => do
    let p ← ssize a[0]!
    let w ← whenceArg a[1]!
    let (c, s) ← bioSt v
    if w == 0 && p < 0 then valueError s!"negative seek value {p}"
    let base : Int ← match w with
      | 0 => pure 0
      | 1 => pure s.pos
      | 2 => pure ((← get s).size : Int)
      | _ => valueError s!"invalid whence ({w}, should be 0, 1 or 2)"
    if p > 0x7FFFFFFFFFFFFFFF - base then raise "OverflowError" "new position too large"
    let q := (max 0 (base + p)).toNat
    c.modify ({ · with pos := q })
    return .int q
  regS t "truncate" "size=, /" fun v a => do
    let n ← sizeArg? a[0]!
    let (_, s) ← bioSt v
    noExports s.data
    let n := n.getD s.pos
    if n < 0 then valueError s!"negative size value {n}"
    if n < (← get s).size then (s.data.ref ByteArray).modify fun b => b.extract 0 n.toNat
    return .int n
  regS t "getvalue" "" fun v _ => do let (_, s) ← bioSt v; return .bytes (← cellBytes s.data)
  regS t "getbuffer" "" fun v _ => do let (_, s) ← bioSt v; return ← viewNew (← viewOn (← mkObj bytesIOBufT v) s.data)
  regNoNew [bytesIOBufT]
  regBuffer bytesIOBufT true (fun b => do
    let (_, s) ← bioSt b.prim
    return ← viewOn b s.data)
  regS t "close" "" fun v _ => do
    let c ← payload BIO v
    let s ← c.get
    if !s.closed then
      noExports s.data
      c.set { data := ← mkU ByteArray.empty, closed := true }
    return .none
  regGet t "closed" fun v => return .bool (← (← payload BIO v).get).closed
  regS t "__getstate__" "" fun v _ => do
    let (_, s) ← bioSt v
    let d ← match ← dictOf? v with
      | some d => if (← rdDict d).live == 0 then pure Value.none else pure (.dict (← mkU (← rdDict d).copy))
      | none => pure .none
    return .tuple #[.bytes (← cellBytes s.data), .int s.pos, d]
  regS t "__setstate__" "state, /" fun v a => do
    let .tuple xs := a[0]!.prim | typeError s!"{← typeName v}.__setstate__ argument should be 3-tuple, got {← typeName a[0]!}"
    if xs.size < 3 then typeError s!"{← typeName v}.__setstate__ argument should be 3-tuple, got tuple"
    let (c, s) ← bioSt v
    noExports s.data
    c.set { data := ← mkU ByteArray.empty }
    discard <| put v xs[0]!
    if !isLong xs[1]! then typeError s!"second item of state must be an integer, not {← typeName xs[1]!}"
    let p ← ssize xs[1]!
    if p < 0 then valueError "position value cannot be negative"
    c.modify ({ · with pos := p.toNat })
    match xs[2]!.prim with
    | .none => pure ()
    | .dict d => if let some m ← dictOf? v then for (k, x) in (← rdDict d).items do dictSetR m k x
    | _ => typeError s!"third item of state should be a dict, got a {← typeName xs[2]!}"
    return .none
  regS t "__sizeof__" "" fun v _ => do let s ← (← payload BIO v).get; let n := (← get s).size; return .int ((← sizesOf (typeOf v)).1 + if n == 0 then 0 else 33 + n : Nat)

-- ============================================================
-- Newlines
-- ============================================================

structure NlDec where
  dec : Value := .none
  translate : Bool := false
  pendingcr : Bool := false
  /-- 1: `\n`, 2: `\r`, 4: `\r\n`. -/
  seen : Nat := 0
  errors : Value := .none
  ok : Bool := false
instance : Nonempty NlDec := ⟨{}⟩

def newlinesV (n : Nat) : Value := match n with
  | 1 => .lit "\n" | 2 => .lit "\r" | 4 => .lit "\r\n" | 3 => .tuple #[.lit "\r", .lit "\n"] | 5 => .tuple #[.lit "\n", .lit "\r\n"]
  | 6 => .tuple #[.lit "\r", .lit "\r\n"] | 7 => .tuple #[.lit "\r", .lit "\n", .lit "\r\n"] | _ => .none

abbrev hasByte := hasChar

/-- Does a character begin at the byte `i` that is written as two (`Points.lean`)? -/
def escAt (b : ByteArray) (i : Nat) : Bool := i + 7 < b.size && b.get! i == 0xF4 && b.get! (i + 1) == 0x8F && b.get! (i + 2) == 0xA0 && b.get! (i + 3) == 0x80
/-- Newline handling of a piece of decoded text. -/
def nlFeed (c : Cell NlDec) (s : String) (final : Bool) : BaseIO String := do
  let st ← c.get
  let mut s := s
  if st.pendingcr && (final || !s.isEmpty) then
    s := "\r" ++ s
    c.modify ({ · with pendingcr := false })
  if !final && s.endsWith "\r" then
    s := (s.dropEnd 1).toString
    c.modify ({ · with pendingcr := true })
  if s.isEmpty then return s
  if !hasByte s '\r' then
    if st.seen &&& 1 == 0 && hasByte s '\n' then c.modify ({ · with seen := st.seen ||| 1 })
    return s
  let mut seen := st.seen
  let mut out := ""
  let mut prev := false
  for ch in s.toList do
    if prev then
      if ch == '\n' then seen := seen ||| 4 else seen := seen ||| 2
    else if ch == '\n' then seen := seen ||| 1
    if st.translate then
      if ch == '\r' then out := out.push '\n'
      else if ch == '\n' && prev then pure ()
      else out := out.push ch
    prev := ch == '\r'
  if prev then seen := seen ||| 2
  c.modify ({ · with seen })
  return if st.translate then out else s

def nlDecode (v : Value) (input : Value) (final : Bool) : M String := do
  let c ← payload NlDec v
  let st ← c.get
  if !st.ok then valueError "IncrementalNewlineDecoder.__init__() not called"
  let x ← if st.dec matches .none then pure input else callMeth st.dec "decode" #[input, .bool final]
  let some s := x.prim.text? | typeError s!"decoder should return a string result, not '{← typeName x}'"
  nlFeed c s final

def initNlDec : BaseIO Unit := do
  let t := nlDecT
  regMaker t fun c _ _ => mkInst c ({} : NlDec)
  regS t "__init__" "decoder, translate, errors=" fun v a => do
    (← payload NlDec v).set { dec := a[0]!, translate := ← truthy a[1]!, errors := dUnb a[2]! (.lit "strict"), ok := true }
    return .none
  let st (v : Value) : M (Cell NlDec) := do
    let c ← payload NlDec v
    if !(← c.get).ok then valueError "IncrementalNewlineDecoder.__init__() not called"
    return c
  regS t "decode" "input, final=" fun v a => do return mkText (← nlDecode v a[0]! (← optBool a[1]! false))
  regS t "getstate" "" fun v _ => do
    let s ← (← st v).get
    let (b, f) ← if s.dec matches .none then pure (Value.bytes .empty, 0) else do
      let r ← callMeth s.dec "getstate" #[]
      let .tuple #[b, f] := r.prim | typeError "illegal decoder state"
      pure (b, ← index f)
    return .tuple #[b, .int (f * 2 + (if s.pendingcr then 1 else 0))]
  regS t "setstate" "state, /" fun v a => do
    let c ← st v
    let .tuple #[b, f] := a[0]!.prim | typeError "state argument must be a tuple"
    let f ← index f
    c.modify ({ · with pendingcr := f % 2 == 1 })
    let d := (← c.get).dec
    if d matches .none then return .none
    callMeth d "setstate" #[.tuple #[b, .int (f / 2)]]
  regS t "reset" "" fun v _ => do
    let c ← st v
    c.modify ({ · with seen := 0, pendingcr := false })
    let d := (← c.get).dec
    if d matches .none then return .none
    callMeth d "reset" #[]
  regGet t "newlines" fun v => return newlinesV (← (← st v).get).seen

/-- Settings derived from the `newline` argument. -/
structure NlMode where
  universal : Bool := true
  translate : Bool := true
  readnl : Option String := none
  writenl : Option String := none
def nlMode (v : Value) (what : String) (dflt : Option String := none) : M NlMode := do
  let nl ← match v with
    | .unbound => pure dflt
    | .none => pure none
    | v => match v.prim with
      | .str s | .wide s => pure (some s)
      | _ => typeError s!"{if what == "StringIO" then "newline" else what ++ "() argument 'newline'"} must be str or None, not {← typeName v}"
  if let some s := nl then
    if !["", "\n", "\r", "\r\n"].contains s then valueError s!"illegal newline value: {← reprV (mkText s)}"
  return { universal := nl.isNone || nl == some "", translate := nl.isNone, readnl := nl
           writenl := match nl with | some "\r" => some "\r" | some "\r\n" => some "\r\n" | _ => none }

-- ============================================================
-- StringIO
-- ============================================================

structure SIO where
  buf : String := ""
  n : Nat := 0
  /-- Is some character of `buf` written as two (`Points.lean`)? -/
  esc : Bool := false
  /-- Position in characters and in bytes. -/
  pos : Nat := 0
  bpos : Nat := 0
  closed : Bool := false
  ok : Bool := false
  nl : NlMode := {}
  dec : Option Value := none
instance : Nonempty SIO := ⟨{}⟩

def sioSt (v : Value) : M (Cell SIO × SIO) := do
  let c ← payload SIO v
  let s ← c.get
  if s.closed then valueError "I/O operation on closed file"
  if !s.ok then valueError "I/O operation on uninitialized object"
  return (c, s)

/-- Offset of the character `k` in the buffer, from what is nearest: the start, the end or the place where it is. -/
def SIO.offset (s : SIO) (k : Nat) : Nat :=
  let z := s.buf.utf8ByteSize
  if z == s.n then min k s.n else if k ≥ s.n then z else
  if s.esc then forthP s.buf 0 k else
  let here := if s.pos ≤ s.n then (if s.pos ≤ k then k - s.pos else s.pos - k) else k
  (if k ≤ here && k ≤ s.n - k then charsForth s.buf 0 k.toUSize
    else if s.n - k ≤ here then charsBack s.buf z.toUSize (s.n - k).toUSize
    else if s.pos ≤ k then charsForth s.buf s.bpos.toUSize here.toUSize
    else charsBack s.buf s.bpos.toUSize here.toUSize).toNat

def sioWrite (c : Cell SIO) (t : String) : M Unit := do
  let s ← c.get
  let t ← match s.dec with | some d => (do nlFeed (← payload NlDec d) t true) | none => pure t
  let t := match s.nl.writenl with | some w => t.replace "\n" w | none => t
  if t.isEmpty then return
  if s.pos + t.length > 0x3FFFFFFFFFFFFFFE then raise "OverflowError" "new buffer size too large"
  if s.pos != s.n then sizeOk (3 * (s.buf.utf8ByteSize + s.pos + t.utf8ByteSize)) else if s.n != 0 then textRoom s.buf t.utf8ByteSize
  let k := lenP t
  if hasEsc t then c.modify ({ · with esc := true })
  if s.pos == s.n then
    c.modify fun s => { s with buf := if s.n == 0 then t else s.buf ++ t, n := s.n + k, pos := s.pos + k, bpos := s.bpos + t.utf8ByteSize }
  else if s.pos > s.n then
    c.modify fun s => let b := (s.buf.pushn '\x00' (s.pos - s.n)) ++ t; { s with buf := b, n := s.pos + k, pos := s.pos + k, bpos := b.utf8ByteSize }
  else
    let e := s.offset (s.pos + k)
    -- the cell must be the only one that has the buffer
    let (at_, n, z) := (s.bpos, s.n, t.utf8ByteSize)
    if s.esc then c.modify fun s => { s with buf := String.Pos.Raw.extract s.buf 0 ⟨at_⟩ ++ t ++ String.Pos.Raw.extract s.buf ⟨e⟩ s.buf.rawEndPos, n := max n (s.pos + k), pos := s.pos + k, bpos := at_ + z } else
    c.modify fun s => { s with buf := textSplice s.buf at_.toUSize e.toUSize t (max n (s.pos + k)).toUSize, n := max n (s.pos + k), pos := s.pos + k, bpos := at_ + z }

/-- How `strLineEnd` names the newlines of a mode. -/
def NlMode.kind (nl : NlMode) : UInt8 :=
  if nl.translate || nl.readnl == some "\n" then 0 else if nl.universal then 1 else if nl.readnl == some "\r" then 2 else 3

/-- End of the line starting at byte `i`: after `\n`, or what the newline mode says. -/
def lineEndNl (b : ByteArray) (i : Nat) (nl : NlMode) : Option Nat :=
  let e := bytesLineEnd b i.toUSize nl.kind
  if e == 0 then none else some e.toNat

def charCount (b : ByteArray) (i j : Nat) : Nat := Id.run do
  let mut n := 0
  let mut k := i
  while k < j do
    let x := b.get! k
    -- a character written as two (`Points.lean`)
    if x == 0xF4 && escAt b k then k := k + 4
    if x &&& 0xC0 != 0x80 then n := n + 1
    k := k + 1
  return n
/-- Byte position `k` characters after `i`. -/
partial def advChars (b : ByteArray) (i k : Nat) : Nat :=
  if k == 0 || i ≥ b.size then min i b.size else
  let x := b.get! i
  if x == 0xF4 && escAt b i then advChars b (i + 8) (k - 1) else
  advChars b (i + (if x < 0x80 then 1 else if x < 0xE0 then 2 else if x < 0xF0 then 3 else 4)) (k - 1)

def initStringIO : BaseIO Unit := do
  let t := stringIOT
  regStatic t "__new__" fun a _ => mkInst a[0]! ({} : SIO)
  let start (c : Cell SIO) (ini : Option String) (nl : NlMode) : M Unit := do
    let dec ← if nl.universal then some <$> mkInst nlDecT ({ translate := nl.translate, ok := true } : NlDec) else pure none
    c.set { ok := true, nl, dec }
    if let some s := ini then
      sioWrite c s
      c.modify ({ · with pos := 0, bpos := 0 })
  regS t "__init__" "initial_value=, newline=" fun v a => do
    let nl ← nlMode a[1]! "StringIO" (some "\n")
    let ini ← match a[0]! with
      | .unbound | .none => pure none
      | x => match x.prim with | .str s | .wide s => pure (some s) | _ => typeError s!"initial_value must be str or None, not {← typeName x}"
    start (← payload SIO v) ini nl
    return .none
  for n in ["readable", "writable", "seekable"] do regS t n "" fun v _ => do discard <| sioSt v; return .bool true
  regS t "tell" "" fun v _ => do return .int (← sioSt v).2.pos
  regS t "getvalue" "" fun v _ => do return mkText (← sioSt v).2.buf
  regS t "write" "s, /" fun v a => do
    let some s := a[0]!.prim.text? | typeError s!"string argument expected, got '{← typeName a[0]!}'"
    let (c, _) ← sioSt v
    sioWrite c s
    return .int (lenP s)
  regS t "read" "size=, /" fun v a => do
    let k ← sizeArg a[0]!
    let (c, s) ← sioSt v
    let left := s.n - s.pos
    let k := if k < 0 then left else min k.toNat left
    if k == 0 then return .lit ""
    if k == s.n && s.pos == 0 then
      c.set { s with pos := s.n, bpos := s.buf.utf8ByteSize }
      return mkText s.buf
    let e := if k == left then s.buf.utf8ByteSize else if s.buf.utf8ByteSize == s.n then s.bpos + k else if s.esc then forthP s.buf s.bpos k else (charsForth s.buf s.bpos.toUSize k.toUSize).toNat
    c.set { s with pos := s.pos + k, bpos := e }
    return mkText (String.Pos.Raw.extract s.buf ⟨s.bpos⟩ ⟨e⟩)
  let line (v : Value) (k : Int) : M String := do
    let (c, s) ← sioSt v
    if s.pos ≥ s.n || k == 0 then return ""
    let size := s.buf.utf8ByteSize
    let e := (strLineEnd s.buf s.bpos.toUSize s.nl.kind).toNat
    let e := if e == 0 then size else e
    let e := if k ≥ 0 then min e (if size == s.n then s.bpos + k.toNat else if s.esc then forthP s.buf s.bpos k.toNat else (charsForth s.buf s.bpos.toUSize k.toNat.toUSize).toNat) else e
    let n := if size == s.n then e - s.bpos else if s.esc then lenP (String.Pos.Raw.extract s.buf ⟨s.bpos⟩ ⟨e⟩) else (strCount s.buf s.bpos.toUSize e.toUSize).toNat
    if e - s.bpos > 0x40000 then sizeOk (e - s.bpos)
    c.set { s with pos := s.pos + n, bpos := e }
    return String.Pos.Raw.extract s.buf ⟨s.bpos⟩ ⟨e⟩
  regS t "readline" "size=, /" fun v a => do return mkText (← line v (← sizeArg a[0]!))
  regS t "__next__" "" fun v _ => do
    let l ← if isCls (typeOf v) stringIOT then line v (-1) else do
      let r ← callMeth v "readline" #[]
      match r.prim with | .str s | .wide s => pure s | _ => raise "OSError" s!"readline() should have returned a str object, not '{← typeName r}'"
    if l.isEmpty then stopIter .none else return mkText l
  regS t "seek" "pos, whence=, /" fun v a => do
    let p ← ssize a[0]!
    let w ← whenceArg a[1]!
    let (c, s) ← sioSt v
    if w != 0 && w != 1 && w != 2 then valueError s!"Invalid whence ({w}, should be 0, 1 or 2)"
    if w == 0 && p < 0 then valueError s!"Negative seek position {p}"
    if w != 0 && p != 0 then raise "OSError" "Can't do nonzero cur-relative seeks"
    let q := if w == 0 then p.toNat else if w == 1 then s.pos else s.n
    c.set { s with pos := q, bpos := s.offset q }
    return .int q
  regS t "truncate" "pos=, /" fun v a => do
    let n ← sizeArg? a[0]!
    let (c, s) ← sioSt v
    let n := n.getD s.pos
    if n < 0 then valueError s!"Negative size value {n}"
    if n < s.n then
      let b := String.Pos.Raw.extract s.buf 0 ⟨s.offset n.toNat⟩
      c.set { s with buf := b, n := n.toNat, bpos := min s.bpos b.utf8ByteSize }
    return .int n
  regS t "close" "" fun v _ => do (← payload SIO v).modify ({ · with closed := true, buf := "" }); return .none
  regGet t "closed" fun v => do
    let s ← (← payload SIO v).get
    if !s.ok then valueError "I/O operation on uninitialized object"
    return .bool s.closed
  regGet t "line_buffering" fun v => do discard <| sioSt v; return .bool false
  regGet t "newlines" fun v => do
    match (← sioSt v).2.dec with | none => return .none | some d => getattr d "newlines"
  regS t "__getstate__" "" fun v _ => do
    let (_, s) ← sioSt v
    let d ← match ← dictOf? v with
      | some d => if (← rdDict d).live == 0 then pure Value.none else pure (.dict (← mkU (← rdDict d).copy))
      | none => pure .none
    return .tuple #[mkText s.buf, (match s.nl.readnl with | some x => mkText x | none => .none), .int s.pos, d]
  regS t "__setstate__" "state, /" fun v a => do
    let c ← payload SIO v
    if (← c.get).closed then valueError "I/O operation on closed file"
    let .tuple xs := a[0]!.prim | typeError s!"{← typeName v}.__setstate__ argument should be 4-tuple, got {← typeName a[0]!}"
    if xs.size < 4 then typeError s!"{← typeName v}.__setstate__ argument should be 4-tuple, got tuple"
    let nl ← nlMode xs[1]! "StringIO"
    let ini ← match xs[0]!.prim with | .str s | .wide s => pure s | .none => pure "" | _ => typeError s!"initial_value must be str or None, not {← typeName xs[0]!}"
    start c none nl
    -- the value is taken as it is, newlines included
    c.modify fun s => { s with buf := ini, n := lenP ini, esc := hasEsc ini }
    if !isLong xs[2]! then typeError s!"third item of state must be an integer, got {← typeName xs[2]!}"
    let p ← ssize xs[2]!
    if p < 0 then valueError "position value cannot be negative"
    c.modify fun s => { s with pos := p.toNat, bpos := if s.esc then forthP ini 0 p.toNat else (charsForth ini 0 p.toNat.toUSize).toNat }
    match xs[3]!.prim with
    | .none => pure ()
    | .dict d => if let some m ← dictOf? v then for (k, x) in (← rdDict d).items do dictSetR m k x
    | _ => typeError s!"fourth item of state should be a dict, got a {← typeName xs[3]!}"
    return .none

-- ============================================================
-- Buffered streams
-- ============================================================

structure BufSt where
  /-- What works on it (`ioMe`), 0 when it is free. -/
  owner : Nat := 0
  raw : Value := .none
  size : Nat := 8192
  rbuf : ByteArray := .empty
  rpos : Nat := 0
  wbuf : ByteArray := .empty
  readable : Bool := false
  writable : Bool := false
  detached : Bool := false
  ok : Bool := false
instance : Nonempty BufSt := ⟨{}⟩

def bufSt (v : Value) : M (Cell BufSt × BufSt) := do
  let c ← payload BufSt v
  let s ← c.get
  if !s.ok then valueError (if s.detached then "raw stream has been detached" else "I/O operation on uninitialized object")
  return (c, s)
def isRawFile (v : Value) : Bool := isCls (typeOf v) fileIOT
def rawClosed (raw : Value) : M Bool := do
  if isRawFile raw then return (← (← fileSt raw).get).fd < 0 else isClosed raw
/-- Run `x` alone on a buffered stream: raw streams let other threads, or signal handlers, run. -/
def bufLock {α : Type} (v : Value) (x : M α) : M α := do
  let c ← payload BufSt v
  let me ← ioMe
  if (← c.get).owner != 0 then
    if (← c.get).owner == me then raise "RuntimeError" s!"reentrant call inside {← reprV v}"
    -- the other thread may not exist in this process, or never run again
    while (← c.get).owner != 0 && (← c.get).owner >>> 48 == me >>> 48 && !(← finalizing.get) do discard <| blocking "usleep" #[.i 200]
  c.modify ({ · with owner := me })
  let r ← x.toBaseIO
  c.modify ({ · with owner := 0 })
  match r with | .ok r => return r | .error e => throw e
def bufOpen (v : Value) (what : String) : M (Cell BufSt × BufSt) := do
  let (c, s) ← bufSt v
  if ← rawClosed s.raw then valueError s!"{what} of closed file"
  return (c, s)

def rawTell (raw : Value) : M Int := do
  let r ← callMeth raw "tell" #[]
  let n ← offT r
  if n < 0 then raise "OSError" s!"Raw stream returned invalid position {n}"
  return n
def rawSeek (raw : Value) (o w : Int) : M Int := do
  let r ← callMeth raw "seek" #[.int o, .int w]
  let n ← offT r
  if n < 0 then raise "OSError" s!"Raw stream returned invalid position {n}"
  return n
/-- One read of the raw stream. -/
def rawRead (raw : Value) (n : Nat) : M (Option ByteArray) := do
  if isRawFile raw then
    let s ← fileOpen raw
    if !s.readable then unsup "File not open for reading"
    return ← fdReadOpt s.fd n
  let r ← mkU (repByte n 0)
  match ← callMeth raw "readinto" #[← viewNew (← viewOn (.bytearray r) r)] with
  | .none => return none
  | k =>
    let i ← try index k catch e =>
      let x ← mkExc (excT "OSError") #[.lit "raw readinto() failed"]
      setattr x "__cause__" e
      throw x
    if i < 0 || i > n then raise "OSError" s!"raw readinto() returned invalid length {i} (should have been between 0 and {n})"
    return some ((← (r.ref ByteArray).get).extract 0 i.toNat)
def rawWrite (raw : Value) (b : ByteArray) : M (Option Nat) := do
  if isRawFile raw then
    let s ← fileOpen raw
    if !s.writable then unsup "File not open for writing"
    return ← fdWriteOpt s.fd b
  match ← callMeth raw "write" #[← viewNew (viewConst (.bytes b) b)] with
  | .none => return none
  | k =>
    let some i ← index? k | raise "OSError" "raw write() failed"
    if i < 0 || i > b.size then raise "OSError" s!"raw write() returned invalid length {i} (should have been between 0 and {b.size})"
    return some i.toNat

/-- Write out what is buffered; raises `BlockingIOError` if the stream would block. -/
partial def bufFlushW (c : Cell BufSt) : M Unit := do
  let s ← c.get
  if s.wbuf.size == 0 then return
  match ← rawWrite s.raw s.wbuf with
  | none => blockErr 0
  | some n =>
    c.modify fun s => { s with wbuf := if n == s.wbuf.size then .empty else s.wbuf.extract n s.wbuf.size }
    if n < s.wbuf.size then
      -- a signal may have cut it short
      (← signalHook.get)
      bufFlushW c
/-- Drop unread data, putting the raw stream where the reader is. -/
def bufRewind (c : Cell BufSt) : M Unit := do
  let s ← c.get
  let left := s.rbuf.size - s.rpos
  if left > 0 then discard <| rawSeek s.raw (-left) 1
  c.modify ({ · with rbuf := .empty, rpos := 0 })
def bufFlushAll (c : Cell BufSt) : M Unit := do
  let s ← c.get
  if s.writable then
    bufFlushW c
    if s.readable then bufRewind c

def bufWrite (c : Cell BufSt) (b : ByteArray) : M Unit := do
  let s ← c.get
  if s.readable && s.rbuf.size > 0 then bufRewind c
  if s.wbuf.size + b.size ≤ s.size then
    c.modify fun s => { s with wbuf := if s.wbuf.size == 0 then b else s.wbuf ++ b }
    return
  try bufFlushW c
  catch e =>
    if !(← isExc e "BlockingIOError") then throw e
    let have_ := (← c.get).wbuf.size
    if have_ + b.size ≤ s.size then
      c.modify fun s => { s with wbuf := s.wbuf ++ b }
      return
    let room := s.size - have_
    c.modify fun s => { s with wbuf := s.wbuf ++ b.extract 0 room }
    blockErr room
  let mut o := 0
  while b.size - o > s.size do
    match ← rawWrite s.raw (if o == 0 then b else b.extract o b.size) with
    | none =>
      c.modify ({ · with wbuf := b.extract o (o + s.size) })
      blockErr (o + s.size)
    | some n =>
      if n < b.size - o then (← signalHook.get)
      o := o + n
  c.modify ({ · with wbuf := b.extract o b.size })

/-- Refill the empty read buffer; `none` when it would block. -/
def bufFill (c : Cell BufSt) : M (Option Nat) := do
  let s ← c.get
  match ← rawRead s.raw s.size with
  | none => return none
  | some b => c.modify ({ · with rbuf := b, rpos := 0 }); return some b.size
def bufTake (c : Cell BufSt) (n : Nat) : BaseIO ByteArray := do
  let s ← c.get
  let r := s.rbuf.extract s.rpos (s.rpos + n)
  c.modify ({ · with rpos := s.rpos + r.size })
  return r

def bufReadN (c : Cell BufSt) (n : Nat) : M Value := do
  let s ← c.get
  if s.rbuf.size - s.rpos ≥ n then return .bytes (← bufTake c n)
  if s.writable then bufFlushW c
  let mut out ← bufTake c n
  while out.size < n do
    let want := n - out.size
    if want ≥ s.size then
      -- whole blocks go straight to the result
      match ← rawRead s.raw (want / s.size * s.size) with
      | none => return if out.size == 0 then .none else .bytes out
      | some b =>
        if b.size == 0 then return .bytes out
        out := out ++ b
    else
      match ← bufFill c with
      | none => return if out.size == 0 then .none else .bytes out
      | some 0 => return .bytes out
      | some _ => out := out ++ (← bufTake c want)
  return .bytes out
def bufReadAll (c : Cell BufSt) : M Value := do
  let s ← c.get
  let head ← bufTake c s.rbuf.size
  if s.writable then bufFlushW c
  c.modify ({ · with rbuf := .empty, rpos := 0 })
  if isRawFile s.raw then
    let f ← fileOpen s.raw
    if !f.readable then unsup "File not open for reading"
    match ← fileReadAll (← fileSt s.raw) with
    | none => return if head.size == 0 then .none else .bytes head
    | some b => return .bytes (if head.size == 0 then b else head ++ b)
  if let some f ← tryAttr s.raw "readall" then
    match ← call f #[] with
    | .none => return if head.size == 0 then .none else .bytes head
    | r => match r.prim with
      | .bytes b => return .bytes (if head.size == 0 then b else head ++ b)
      | _ => typeError "readall() should return bytes"
  let mut out := head
  repeat
    let r ← callMeth s.raw "read" #[]
    match r.prim with
    | .none => return if out.size == 0 then .none else .bytes out
    | .bytes b =>
      if b.size == 0 then break
      out := out ++ b
    | _ => typeError "read() should return bytes"
  return .bytes out
def bufRead1 (c : Cell BufSt) (n : Int) : M ByteArray := do
  let s ← c.get
  let n := if n < 0 then s.size else n.toNat
  if n == 0 then return .empty
  let have_ := s.rbuf.size - s.rpos
  if have_ > 0 then return ← bufTake c (min n have_)
  if s.writable then bufFlushW c
  c.modify ({ · with rbuf := .empty, rpos := 0 })
  return (← rawRead s.raw n).getD .empty
partial def bufReadLine (c : Cell BufSt) (lim : Int) : M ByteArray := do
  let mut out := ByteArray.empty
  repeat
    let s ← c.get
    if s.rpos < s.rbuf.size then
      let e := if lim < 0 then s.rbuf.size else min s.rbuf.size (s.rpos + (lim - out.size).toNat)
      let k := lineEnd s.rbuf s.rpos e
      let part ← bufTake c (k - s.rpos)
      out := if out.size == 0 then part else out ++ part
      if out.size > 0 && out[out.size - 1]! == 10 || (lim ≥ 0 && out.size ≥ lim) then return out
    else
      if lim ≥ 0 && out.size ≥ lim then return out
      if s.writable then bufFlushW c
      match ← bufFill c with
      | none | some 0 => return out
      | _ => pure ()
  return out

def checkCan (raw : Value) (n : String) : M Unit := do
  if !(← truthy (← callMeth raw n #[])) then unsup s!"File or stream is not {n}."

def initBuffered : BaseIO Unit := do
  for (t, r, w, name) in [(bufReaderT, true, false, "BufferedReader"), (bufWriterT, false, true, "BufferedWriter"), (bufRandomT, true, true, "BufferedRandom")] do
    regMaker t fun c _ _ => mkInst c ({} : BufSt)
    regFinalizing t
    regS t "__init__" "raw, buffer_size=" fun v a => do
      let c ← payload BufSt v
      let n ← match a[1]! with | .unbound => pure (8192 : Int) | x => ssize x
      c.modify ({ · with ok := false, detached := false })
      if r && w then checkCan a[0]! "seekable"
      if r then checkCan a[0]! "readable"
      if w then checkCan a[0]! "writable"
      if n ≤ 0 then valueError "buffer size must be strictly positive"
      sizeOk n.toNat
      c.set { raw := a[0]!, size := n.toNat, readable := r, writable := w, ok := true }
      try discard <| rawTell a[0]! catch e => if ← isExc e "Exception" then pure () else throw e
      return .none
    -- shared
    regGet t "raw" (fun v => do
      let s ← (← payload BufSt v).get
      return s.raw) (member := true)
    regGet t "closed" fun v => return .bool (← rawClosed (← bufSt v).2.raw)
    regGet t "name" fun v => do getattr (← bufSt v).2.raw "name"
    regGet t "mode" fun v => do getattr (← bufSt v).2.raw "mode"
    for m in ["seekable", "fileno", "isatty"] do regS t m "" fun v _ => do callMeth (← bufSt v).2.raw m #[]
    regS t "readable" "" fun v _ => do if r then callMeth (← bufSt v).2.raw "readable" #[] else return .bool false
    regS t "writable" "" fun v _ => do if w then callMeth (← bufSt v).2.raw "writable" #[] else return .bool false
    regS t "_dealloc_warn" "source, /" fun v a => do
      let s ← (← payload BufSt v).get
      if s.ok then if let some f ← tryAttr s.raw "_dealloc_warn" then try discard <| call f #[a[0]!] catch _ => pure ()
      return .none
    regS t "flush" "" fun v _ => do
      let (c, s) ← bufSt v
      if r && !w then return ← callMeth s.raw "flush" #[]
      if ← rawClosed s.raw then valueError "flush of closed file"
      bufLock v (bufFlushAll c)
      return .none
    regS t "close" "" fun v _ => do
      let (_, s) ← bufSt v
      if ← rawClosed s.raw then return .none
      if ← isFinalizing v then if let some f ← tryAttr s.raw "_dealloc_warn" then try discard <| call f #[v] catch _ => pure ()
      let e1 ← (do discard <| callMeth v "flush" #[] : M Unit).toBaseIO
      let e2 ← (do bufLock v (do discard <| callMeth s.raw "close" #[]) : M Unit).toBaseIO
      (← payload BufSt v).modify ({ · with rbuf := .empty, rpos := 0, wbuf := .empty })
      match e1, e2 with
      | .ok _, .ok _ => return .none
      | .error e, .ok _ => throw e
      | .ok _, .error e => throw e
      | .error e, .error f =>
        if (← excField f "__context__") matches .none then if let .exc x := f.prim then modExc x ({ · with context := e })
        throw f
    regS t "detach" "" fun v _ => do
      let (c, s) ← bufSt v
      discard <| callMeth v "flush" #[]
      c.modify ({ · with ok := false, detached := true, raw := .none })
      return s.raw
    regS t "tell" "" fun v _ => do
      let (_, s) ← bufSt v
      let p ← rawTell s.raw
      let q := p - (s.rbuf.size - s.rpos : Nat) + s.wbuf.size
      return .int (max 0 q)
    regS t "seek" "target, whence=, /" fun v a => do
      let wh ← whenceArg a[1]!
      discard <| bufSt v
      if ![0, 1, 2, 3, 4].contains wh then valueError s!"whence value {wh} unsupported"
      let (c, s) ← bufOpen v "seek"
      checkCan s.raw "seekable"
      let target ← offT a[0]!
      if (wh == 0 || wh == 1) && (← c.get).rpos < (← c.get).rbuf.size && (← c.get).wbuf.size == 0 then
        let cur ← rawTell s.raw
        let s ← c.get
        let avail : Int := (s.rbuf.size - s.rpos : Nat)
        let off := if wh == 0 then target - (cur - avail) else target
        if avail > 0 && off ≥ -(s.rpos : Int) && off ≤ avail then
          c.modify ({ · with rpos := (s.rpos + off).toNat })
          return .int (max 0 (cur - avail + off))
      bufLock v do
        if s.writable then bufFlushW c
        let s ← c.get
        let target := if wh == 1 then target - (s.rbuf.size - s.rpos : Nat) else target
        let n ← rawSeek s.raw target wh
        c.modify ({ · with rbuf := .empty, rpos := 0 })
        return .int n
    regS t "truncate" "pos=, /" fun v a => do
      let (c, s) ← bufOpen v "truncate"
      if !s.writable then unsup "truncate"
      bufLock v do
        bufFlushAll c
        let p := dUnb a[0]! .none
        let p ← if p matches .none then .int <$> rawTell s.raw else pure p
        callMeth s.raw "truncate" #[p]
    regS t "__repr__" "" fun v _ => do
      let n ← try tryAttr v "name" catch e => if ← isExc e "ValueError" then pure none else throw e
      match n with
      | none => return mkText s!"<{← fullName v}>"
      | some n => return mkText s!"<{← fullName v} name={← nameRepr v n}>"
    regS t "__sizeof__" "" fun v _ => do
      let s := (← bufSt v).2
      -- closing frees the buffer
      return .int (152 + (if ← rawClosed s.raw then 0 else s.size) : Nat)
    cannotPickle t
    let _ := name
    if r then
      regS t "read" "size=, /" fun v a => do
        let n ← sizeArg a[0]!
        if n < -1 then valueError "read length must be non-negative or -1"
        let (c, _) ← bufOpen v "read"
        bufLock v (if n < 0 then bufReadAll c else bufReadN c n.toNat)
      regS t "read1" "size=, /" fun v a => do
        let n ← if a[0]! matches .unbound then pure (-1) else ssize a[0]!
        let (c, _) ← bufOpen v "read"
        return .bytes (← bufLock v (bufRead1 c n))
      regS t "peek" "size=, /" fun v a => do
        if !(a[0]! matches .unbound) then discard <| ssize a[0]!
        let (c, s) ← bufOpen v "peek"
        bufLock v do
          if s.writable then bufFlushW c
          let s ← c.get
          if s.rpos < s.rbuf.size then return .bytes (s.rbuf.extract s.rpos s.rbuf.size)
          match ← bufFill c with
          | none => return .bytes .empty
          | some _ => return .bytes (← c.get).rbuf
    else
      -- `read` and `read1` of any other buffered stream, but the size is read as here
      for n in ["read", "read1"] do regS t n "size=, /" fun _ a => do discard <| whenceArg a[0]!; unsup n
    if r then
      regS t "readline" "size=, /" fun v a => do
        let n ← sizeArg a[0]!
        let (c, _) ← bufOpen v "readline"
        return .bytes (← bufLock v (bufReadLine c n))
      regS t "__next__" "" fun v _ => do
        if isCls (typeOf v) t then
          let (c, _) ← bufOpen v "readline"
          let l ← bufLock v (bufReadLine c (-1))
          if l.size == 0 then stopIter .none else return .bytes l
        let l ← callMeth v "readline" #[]
        let .bytes b := l.prim | raise "OSError" s!"readline() should have returned a bytes object, not '{← typeName l}'"
        if b.size == 0 then stopIter .none else return l
      for (n, once) in [("readinto", false), ("readinto1", true)] do
        regS t n "buffer, /" fun v a => do
          let m ← needWritable a[0]! s!"{n}() argument must be read-write bytes-like object, not {← typeName a[0]!}"
          let (c, s) ← bufOpen v n
          if m.nbytes == 0 then return .int 0
          if once then
            let r ← bufLock v do
              let head ← bufTake c m.nbytes
              if head.size == m.nbytes then return some head
              if s.writable then bufFlushW c
              c.modify ({ · with rbuf := .empty, rpos := 0 })
              let left := m.nbytes - head.size
              -- one read at most, and none into the buffer when there is something to return
              if left > s.size then
                match ← rawRead s.raw left with
                | none => return if head.size == 0 then none else some head
                | some b => return some (head ++ b)
              if head.size > 0 then return some head
              match ← bufFill c with
              | none => return none
              | some k => return some (← bufTake c (min k left))
            let some b := r | return .none
            m.write b
            return .int b.size
          match ← bufLock v (bufReadN c m.nbytes) with
          | .bytes b => m.write b; return .int b.size
          | v => return v
    if w then
      regS t "write" "buffer, /" fun v a => do
        withBytes a[0]! fun b => do
          bufLock v do
            let (c, _) ← bufOpen' v
            bufWrite c b
          return .int b.size
  -- a pair of streams
  let t := bufPairT
  let part (v : Value) (i : Nat) : M Value := do
    let x := (← (← payload (Array Value) v).get)
    if x.size < 2 then valueError "I/O operation on uninitialized object"
    return x[i]!
  regMaker t fun c _ _ => mkInst c (#[] : Array Value)
  regS t "__init__" "reader, writer, buffer_size=, /" fun v a => do
    checkCan a[0]! "readable"; checkCan a[1]! "writable"
    let n := dUnb a[2]! (.int 8192)
    (← payload (Array Value) v).set #[← call bufReaderT #[a[0]!, n], ← call bufWriterT #[a[1]!, n]]
    return .none
  for (m, i) in [("read", 0), ("peek", 0), ("read1", 0), ("readinto", 0), ("readinto1", 0), ("readable", 0), ("write", 1), ("flush", 1), ("writable", 1)] do
    reg t m fun a kw => do callMeth (← part a[0]! i) m (a.extract 1 a.size) kw
  regS t "close" "" fun v _ => do
    let e ← (do discard <| callMeth (← part v 1) "close" #[] : M Unit).toBaseIO
    let e2 ← (do discard <| callMeth (← part v 0) "close" #[] : M Unit).toBaseIO
    match e, e2 with
    | .ok _, .ok _ => return .none
    | .error e, .ok _ => throw e
    | .ok _, .error e => throw e
    | .error e, .error f =>
      if (← excField f "__context__") matches .none then if let .exc x := f.prim then modExc x ({ · with context := e })
      throw f
  regS t "isatty" "" fun v _ => do
    let r ← callMeth (← part v 1) "isatty" #[]
    if ← truthy r then return r else callMeth (← part v 0) "isatty" #[]
  regGet t "closed" fun v => do getattr (← part v 1) "closed"
  cannotPickle t
where
  bufOpen' (v : Value) : M (Cell BufSt × BufSt) := do
    let (c, s) ← bufSt v
    if ← rawClosed s.raw then valueError "write to closed file"
    return (c, s)

-- ============================================================
-- TextIOWrapper
-- ============================================================

structure TextSt where
  buffer : Value := .none
  encoding : String := "utf-8"
  errors : String := "strict"
  nl : NlMode := {}
  lineBuf : Bool := false
  writeThrough : Bool := false
  /-- 1: UTF-8, 2: ASCII, 3: Latin-1, 0: through the encoder. -/
  fast : Nat := 0
  encoder : Option Value := none
  readable : Bool := false
  writable : Bool := false
  decoder : Option Value := none
  pending : ByteArray := .empty
  /-- UTF-8 text decoded and position in it. -/
  dec : ByteArray := .empty
  dpos : Nat := 0
  snap : Option (Int × ByteArray) := none
  /-- `decoded_chars` of CPython is not NULL: a chunk was read since the last write, seek or end, even one without text. -/
  got : Bool := false
  seekable : Bool := false
  telling : Bool := false
  hasRead1 : Bool := false
  b2c : Float := 0
  chunk : Nat := 8192
  ok : Bool := false
  detached : Bool := false
instance : Nonempty TextSt := ⟨{}⟩

def textSt (v : Value) : M (Cell TextSt × TextSt) := do
  let c ← payload TextSt v
  let s ← c.get
  if !s.ok then valueError (if s.detached then "underlying buffer has been detached" else "I/O operation on uninitialized object")
  return (c, s)
/-- Is the stream below a buffer over a file, both unmodified? -/
def plainBuf (b : Value) : Bool := let c := typeOf b; isCls c bufReaderT || isCls c bufWriterT || isCls c bufRandomT
def textOpen (v : Value) : M (Cell TextSt × TextSt) := do
  let (c, s) ← textSt v
  let closed ← if plainBuf s.buffer then (do let b ← (← payload BufSt s.buffer).get; if b.ok then rawClosed b.raw else isClosed s.buffer) else isClosed s.buffer
  if closed then closedErr
  return (c, s)

def fastEnc (e : String) : Nat := match normEncName e with
  | "utf_8" | "utf8" => 1 | "ascii" | "us_ascii" => 2 | "latin_1" | "latin1" | "iso8859_1" | "iso_8859_1" => 3 | _ => 0

def textFlushW (c : Cell TextSt) : M Unit := do
  let s ← c.get
  if s.pending.size == 0 then return
  c.modify ({ · with pending := .empty })
  if isCls (typeOf s.buffer) bufWriterT then
    let (b, st) ← bufSt s.buffer
    bufLock s.buffer do
      if ← rawClosed st.raw then valueError "write to closed file"
      bufWrite b s.pending
  else discard <| callMeth s.buffer "write" #[.bytes s.pending]

def textWrite (v : Value) (t : String) : M Unit := do
  let (c, s) ← textOpen v
  if !s.writable then unsup "not writable"
  textOk t 3
  let nl := (s.nl.writenl.isSome || s.lineBuf) && hasByte t '\n'
  let t' := match s.nl.writenl with | some w => if nl then t.replace "\n" w else t | none => t
  let flush := s.lineBuf && (nl || hasByte t '\r')
  let b ← match s.fast with
    | 1 => encUtf8 t' s.errors
    | 2 => encNarrow t' s.errors true
    | 3 => encNarrow t' s.errors false
    | _ => match s.encoder with
      | some e => do
        let r ← callMeth e "encode" #[mkText t']
        match r.prim with | .bytes b => pure b | _ => typeError s!"encoder should return a bytes object, not '{← typeName r}'"
      | none => unsup "not writable"
  -- writing may add to what is pending
  if b.size ≥ s.chunk then while (← c.get).pending.size > 0 do textFlushW c
  if (← c.get).pending.size > 0 && (← c.get).pending.size + b.size > s.chunk then textFlushW c
  c.modify fun s => { s with pending := if s.pending.size == 0 then b else s.pending ++ b }
  if (← c.get).pending.size ≥ s.chunk || flush || s.writeThrough then textFlushW c
  if flush then
    if isCls (typeOf s.buffer) bufWriterT then bufLock s.buffer (bufFlushAll (← bufSt s.buffer).1) else discard <| callMeth s.buffer "flush" #[]
  if s.snap.isSome then c.modify ({ · with dec := .empty, dpos := 0, snap := none, got := false })
  if let some d := s.decoder then discard <| callMeth d "reset" #[]

/-- The decoder, created when it is first needed. -/
def textDecoder (c : Cell TextSt) : M Value := do
  let s ← c.get
  if let some d := s.decoder then return d
  if !s.readable then unsup "not readable"
  let info ← lookupCodec s.encoding
  let d ← call (← getattr info "incrementaldecoder") #[mkText s.errors]
  let d ← if s.nl.universal then mkInst nlDecT ({ dec := d, translate := s.nl.translate, ok := true } : NlDec) else pure d
  c.modify ({ · with decoder := some d })
  return d
def runDecoder (d input : Value) (final : Bool) : M String := do
  if isCls (typeOf d) nlDecT then return ← nlDecode d input final
  let r ← callMeth d "decode" #[input, .bool final]
  match r.prim with | .str s | .wide s => return s | _ => typeError s!"decoder should return a string result, not '{← typeName r}'"
def decState (d : Value) : M (ByteArray × Int) := do
  let r ← callMeth d "getstate" #[]
  let .tuple #[b, f] := r.prim | typeError "illegal decoder state"
  let .bytes b := b.prim | typeError s!"illegal decoder state: the first item should be a bytes object, not '{← typeName b}'"
  return (b, ← index f)

/-- Read and decode a chunk; false at the end. -/
def textChunk (c : Cell TextSt) (hint : Nat := 0) : M Bool := do
  let d ← textDecoder c
  let s ← c.get
  let st ← if s.telling then some <$> decState d else pure none
  let hint := if hint > 0 then (max s.b2c 1.0 * hint.toFloat).toUInt64.toNat else 0
  let m := if s.hasRead1 then "read1" else "read"
  let r ← callMeth s.buffer m #[.int (max s.chunk hint)]
  let some b ← (match r with | .none => pure none | r => bytesOf? r) | typeError s!"underlying {m}() should have returned a bytes-like object, not '{← typeName r}'"
  let eof := b.size == 0
  let t ← runDecoder d r eof
  let u := t.toUTF8
  let n := if u.size == t.length then u.size else lenP t
  c.modify ({ · with got := true, dec := u, dpos := 0, b2c := if n > 0 then b.size.toFloat / n.toFloat else 0 })
  if let some (db, f) := st then c.modify ({ · with snap := some (f, db ++ b) })
  return !eof || n > 0

def textRest (c : Cell TextSt) : BaseIO ByteArray := do
  let s ← c.get
  c.modify ({ · with dpos := s.dec.size })
  return if s.dpos == 0 then s.dec else s.dec.extract s.dpos s.dec.size
def utf8S (b : ByteArray) : String := (utf8? b).getD ""

/-- The next line, if the text decoded so far holds it whole. Iterating (`iter`) turns `tell` off. -/
def textLine? (c : Cell TextSt) (iter : Bool) : BaseIO (Option String) := do
  let s ← c.get
  let dec := s.dec
  let i := s.dpos
  let nl := s.nl
  if i < dec.size then
    if let some e := lineEndNl dec i nl then
      if !(nl.universal && !nl.translate && e == dec.size && dec.get! (e - 1) == 13) then
        -- `s` is not used any more: the state is changed in place
        c.modify fun s => { s with dpos := e, telling := s.telling && !iter }
        return some (textOf dec i.toUSize e.toUSize)
  return none

def textReadLine (c : Cell TextSt) (lim : Int) : M String := do
  textFlushW c
  discard <| textDecoder c
  -- a line inside the decoded text
  if lim < 0 then if let some l ← textLine? c false then return l
  let nl := (← c.get).nl
  let mut line ← textRest c
  let mut from_ := 0
  let mut end_ := none
  repeat
    if let some e := lineEndNl line from_ nl then
      end_ := some e
      break
    if lim ≥ 0 && line.size > 0 && charCount line 0 line.size ≥ lim then break
    -- a carriage return at the end may be followed by a newline
    from_ := if line.size > 0 && line.get! (line.size - 1) == 13 then line.size - 1 else line.size
    let mut more := true
    repeat
      more ← textChunk c
      if !more || (← c.get).dec.size > 0 then break
    if (← c.get).dec.size == 0 then
      c.modify ({ · with dec := .empty, dpos := 0, snap := none, got := false })
      return utf8S (if lim ≥ 0 then line.extract 0 (advChars line 0 lim.toNat) else line)
    line := line ++ (← textRest c)
  let e := end_.getD line.size
  let e := if lim ≥ 0 then min e (advChars line 0 lim.toNat) else e
  c.modify fun s => { s with dpos := s.dpos - (line.size - e) }
  return utf8S (line.extract 0 e)

def textRead (c : Cell TextSt) (n : Int) : M String := do
  let d ← textDecoder c
  textFlushW c
  let s ← c.get
  if n < 0 then
    let r ← callMeth s.buffer "read" #[]
    let t ← if r matches .none then typeError "can't concat NoneType to bytes" |> fun (_ : M String) => runDecoder d (.bytes .empty) true else runDecoder d r true
    let head ← textRest c
    c.modify fun s => { s with dec := .empty, dpos := 0, snap := none, got := s.got && s.snap.isNone }
    return if head.size == 0 then t else utf8S head ++ t
  let mut out := ByteArray.empty
  let mut left := n.toNat
  let mut eof := false
  while left > 0 && !eof do
    let s ← c.get
    let e := advChars s.dec s.dpos left
    if e > s.dpos then
      let part := s.dec.extract s.dpos e
      left := left - charCount part 0 part.size
      out := if out.size == 0 then part else out ++ part
      c.modify ({ · with dpos := e })
    else eof := !(← textChunk c left)
  return utf8S out

def encReset (c : Cell TextSt) (start : Bool) : M Unit := do
  if let some e := (← c.get).encoder then
    if start then discard <| callMeth e "reset" #[] else discard <| callMeth e "setstate" #[.int 0]

def mkEncoder (c : Cell TextSt) : M Unit := do
  let s ← c.get
  let fast := fastEnc s.encoding
  c.modify ({ · with fast, encoder := none, decoder := none })
  if s.writable && fast == 0 then
    let info ← lookupCodec s.encoding
    let e ← call (← getattr info "incrementalencoder") #[mkText s.errors]
    c.modify ({ · with encoder := some e })
  if s.seekable && s.writable && fast == 0 then
    if !(← eqv (← callMeth s.buffer "tell" #[]) (.int 0)) then encReset c false

def checkEncoding (e : String) : M Unit := do
  discard <| encUtf8 e "strict"
  if e.any (fun (c : Char) => c.toNat == 0) then valueError "embedded null character"
  if fastEnc e != 0 then return
  let info ← lookupCodec e
  if let some t ← tryAttr info "_is_text_encoding" then
    if !(← truthy t) then raise "LookupError" s!"'{e}' is not a text encoding; use codecs.open() to handle arbitrary codecs"

/-- `-X warn_default_encoding`. -/
initialize warnDefaultEnc : Cell Bool ← mkCell false
def defaultEncWarning (level : Nat) : M Unit := do
  if ← warnDefaultEnc.get then issue "EncodingWarning" "'encoding' argument not specified" level

def textInit (v buffer enc errors nl : Value) (lineBuf thru : Bool) : M Unit := do
  let c ← payload TextSt v
  c.modify ({ · with ok := false, detached := false })
  let errors ← match errors with
    | .none | .unbound => pure "strict"
    | e => match e.prim with | .str s | .wide s => pure s | _ => typeError s!"TextIOWrapper() argument 'errors' must be str or None, not {← typeName e}"
  if errors.any (fun (c : Char) => c.toNat == 0) then valueError "embedded null character"
  discard <| encUtf8 errors "strict"
  let nl ← nlMode nl "TextIOWrapper"
  let enc ← match enc with
    | .none | .unbound =>
      defaultEncWarning 1
      textEnc
    | e => match e.prim with
      | .str "locale" => localeEnc.get
      | .str s | .wide s => pure s
      | _ => typeError s!"TextIOWrapper() argument 'encoding' must be str or None, not {← typeName e}"
  checkEncoding enc
  if let some f ← devCheck.get then f enc errors
  let readable ← truthy (← callMeth buffer "readable" #[])
  let writable ← truthy (← callMeth buffer "writable" #[])
  let seekable ← truthy (← callMeth buffer "seekable" #[])
  let hasRead1 := (← tryAttr buffer "read1").isSome
  c.set { buffer, encoding := enc, errors, nl, lineBuf, writeThrough := thru, readable, writable, seekable, telling := seekable, hasRead1 }
  mkEncoder c
  c.modify ({ · with ok := true })

def textFlush (c : Cell TextSt) : M Unit := do
  c.modify fun s => { s with telling := s.seekable }
  textFlushW c
  discard <| callMeth (← c.get).buffer "flush" #[]

/-- Position of the stream `v` as an opaque number. -/
def textTell (v : Value) (c : Cell TextSt) : M Int := do
  let s ← c.get
  if !s.seekable then unsup "underlying stream is not seekable"
  if !s.telling then raise "OSError" "telling position disabled by next() call"
  textFlushW c
  discard <| callMeth v "flush" #[]
  let pos ← index (← callMeth s.buffer "tell" #[])
  let (some d, some (flags, input)) := (s.decoder, s.snap) | return pos
  let pos := pos - input.size
  if s.dpos == 0 then return pos + flags * (1 <<< 64 : Nat)
  -- the numbers of `cookie_type`, one after the other: 8 bytes, 4, 4, 4 and 1
  let mut skip := charCount s.dec 0 s.dpos
  let saved ← callMeth d "getstate" #[]
  let set (f : Int) : M Unit := do discard <| callMeth d "setstate" #[.tuple #[.bytes .empty, .int f]]
  let run : M Int := do
    let mut flags := flags
    let mut skip := skip
    let mut skipB := min (s.b2c * skip.toFloat).toUInt64.toNat input.size
    let mut back := 1
    let mut found := false
    while skipB > 0 do
      set flags
      let n := lenP (← runDecoder d (.bytes (input.extract 0 skipB)) false)
      if n ≤ skip then
        let (b, f) ← decState d
        if b.size == 0 then
          flags := f
          skip := skip - n
          found := true
          break
        skipB := skipB - b.size
        back := 1
      else
        skipB := skipB - back
        back := back * 2
    if !found then
      skipB := 0
      set flags
    let mut startPos := pos + skipB
    let mut startFlags := flags
    if skip == 0 then return startPos + startFlags * (1 <<< 64 : Nat)
    let mut fed := 0
    let mut eof := false
    let mut chars := 0
    let mut i := skipB
    let mut done := false
    while i < input.size do
      fed := fed + 1
      chars := chars + lenP (← runDecoder d (.bytes (input.extract i (i + 1))) false)
      let (b, f) ← decState d
      if b.size == 0 && chars ≤ skip then
        startPos := startPos + fed
        skip := skip - chars
        startFlags := f
        fed := 0
        chars := 0
      if chars ≥ skip then done := true; break
      i := i + 1
    if !done then
      chars := chars + lenP (← runDecoder d (.bytes .empty) true)
      eof := true
      if chars < skip then raise "OSError" "can't reconstruct logical file position"
    let sh (n : Int) (k : Nat) : Int := n * (1 <<< k : Nat)
    return startPos + sh startFlags 64 + sh fed 96 + sh skip 128 + (if eof then sh 1 160 else 0)
  let r ← run.toBaseIO
  discard <| callMeth d "setstate" #[saved]
  match r with | .ok n => return n | .error e => throw e

def textSeek (v : Value) (c : Cell TextSt) (cookie : Value) (whence : Int) : M Value := do
  let s ← c.get
  if !s.seekable then unsup "underlying stream is not seekable"
  let mut k := cookie
  if whence == 1 then
    if !(← eqv k (.int 0)) then unsup "can't do nonzero cur-relative seeks"
    k ← callMeth v "tell" #[]
  else if whence == 2 then
    if !(← eqv k (.int 0)) then unsup "can't do nonzero end-relative seeks"
    discard <| callMeth v "flush" #[]
    c.modify ({ · with dec := .empty, dpos := 0, snap := none, got := false })
    if let some d := s.decoder then discard <| callMeth d "reset" #[]
    let r ← callMeth s.buffer "seek" #[.int 0, .int 2]
    encReset c (← eqv r (.int 0))
    return r
  else if whence != 0 then valueError s!"invalid whence ({whence}, should be 0, 1 or 2)"
  if ← truthy (← richcmp .lt k (.int 0)) then valueError s!"negative seek position {← reprV k}"
  discard <| callMeth v "flush" #[]
  let n ← match k with | .int n => pure n | _ => index (← call intT #[k])
  let n := n.toNat
  if n >>> 168 != 0 then raise "OverflowError" "int too big to convert"
  let part (i : Nat) : Nat := (n >>> i) % (1 <<< 32)
  let (start, flags, feed, skip, eof) := (n % (1 <<< 64), part 64, part 96, part 128, (n >>> 160) != 0)
  discard <| callMeth s.buffer "seek" #[.int start]
  c.modify ({ · with dec := .empty, dpos := 0, snap := none, got := false })
  if s.readable && (s.decoder.isSome || flags != 0 || skip != 0) then
    let d ← textDecoder c
    if start == 0 && flags == 0 then discard <| callMeth d "reset" #[]
    else discard <| callMeth d "setstate" #[.tuple #[.bytes .empty, .int flags]]
    if skip > 0 then
      let r ← callMeth s.buffer "read" #[.int feed]
      let .bytes b := r.prim | typeError s!"underlying read() should have returned a bytes object, not '{← typeName r}'"
      c.modify ({ · with snap := some ((flags : Int), b) })
      let t ← runDecoder d r eof
      if lenP t < skip then raise "OSError" "can't restore logical file position"
      let u := t.toUTF8
      c.modify ({ · with got := true, dec := u, dpos := advChars u 0 skip })
    else c.modify ({ · with snap := some ((flags : Int), .empty) })
  -- the decoder is made later than in CPython, and has nothing to go back to
  else if s.readable then c.modify ({ · with snap := some (0, .empty) })
  encReset c (n == 0)
  return k

def initTextIO : BaseIO Unit := do
  let t := textIOT
  regMaker t fun c _ _ => mkInst c ({} : TextSt)
  regFinalizing t
  regS t "__init__" "buffer, encoding=, errors=, newline=, line_buffering=, write_through=" fun v a => do
    textInit v a[0]! a[1]! a[2]! a[3]! (← optBool a[4]! false) (← optBool a[5]! false)
    return .none
  regS t "write" "text, /" fun v a => do
    let some s := a[0]!.prim.text? | typeError s!"write() argument must be str, not {← typeName a[0]!}"
    textWrite v s
    return .int (lenP s)
  regS t "read" "size=, /" fun v a => do
    let n ← sizeArg a[0]!
    let (c, _) ← textOpen v
    return mkText (← textRead c n)
  regS t "readline" "size=, /" fun v a => do
    let n ← match a[0]! with | .unbound => pure (-1) | x => do
      if (← index? x).isNone then typeError s!"'{← typeName x}' object cannot be interpreted as an integer"
      ssize x
    let (c, _) ← textOpen v
    return mkText (← textReadLine c n)
  lineHook.set fun v u => do
    let .obj k .. := v | return .unbound
    if !isCls k textIOT then return .unbound
    let c := u.ref TextSt
    let s ← c.get
    if !s.ok || s.pending.size != 0 || s.decoder.isNone || !plainBuf s.buffer then return .unbound
    let b ← (← payload BufSt s.buffer).get
    if !b.ok || (← rawClosed b.raw) then return .unbound
    match ← textLine? c true with
    | some l => return mkText l
    | none => return .unbound
  regS t "__next__" "" fun v _ => do
    let (c, _) ← textSt v
    c.modify ({ · with telling := false })
    let l ← if isCls (typeOf v) textIOT then do discard <| textOpen v; textReadLine c (-1) else do
      let r ← callMeth v "readline" #[]
      match r.prim with | .str s | .wide s => pure s | _ => raise "OSError" s!"readline() should have returned a str object, not '{← typeName r}'"
    if l.isEmpty then
      c.modify fun s => { s with snap := none, telling := s.seekable }
      stopIter .none
    return mkText l
  regS t "flush" "" fun v _ => do let (c, _) ← textOpen v; textFlush c; return .none
  regS t "tell" "" fun v _ => do let (c, _) ← textOpen v; return .int (← textTell v c)
  regS t "seek" "cookie, whence=, /" fun v a => do
    let w ← whenceArg a[1]!
    let (c, _) ← textOpen v
    textSeek v c a[0]! w
  regS t "truncate" "pos=, /" fun v a => do
    discard <| textSt v
    discard <| callMeth v "flush" #[]
    callMeth (← textSt v).2.buffer "truncate" #[dUnb a[0]! .none]
  regS t "detach" "" fun v _ => do
    let (c, s) ← textSt v
    discard <| callMeth v "flush" #[]
    c.modify ({ · with ok := false, detached := true, buffer := .none })
    return s.buffer
  regS t "close" "" fun v _ => do
    let (_, s) ← textSt v
    if ← isClosed s.buffer then return .none
    if ← isFinalizing v then if let some f ← tryAttr s.buffer "_dealloc_warn" then try discard <| call f #[v] catch _ => pure ()
    let e1 ← (do discard <| callMeth v "flush" #[] : M Unit).toBaseIO
    let e2 ← (do discard <| callMeth s.buffer "close" #[] : M Unit).toBaseIO
    match e1, e2 with
    | .ok _, .ok _ => return .none
    | .error e, .ok _ => throw e
    | .ok _, .error e => throw e
    | .error e, .error f =>
      if (← excField f "__context__") matches .none then if let .exc x := f.prim then modExc x ({ · with context := e })
      throw f
  regS t "reconfigure" "*, encoding=, errors=, newline=, line_buffering=, write_through=" fun v a => do
    let (c, s) ← textSt v
    let given (x : Value) : Bool := !(x matches .unbound | .none)
    if s.got && (given a[0]! || given a[1]! || !(a[2]! matches .unbound)) then
      unsup "It is not possible to set the encoding or newline of stream after the first read"
    let nl ← if a[2]! matches .unbound then pure s.nl else nlMode a[2]! "reconfigure"
    let flag (x : Value) (old : Bool) : M Bool := do
      if x matches .unbound | .none then return old
      let n ← index x
      if n < -(2 ^ 63) || n ≥ 2 ^ 63 then raise "OverflowError" "Python int too large to convert to C long"
      return n != 0
    let lb ← flag a[3]! s.lineBuf
    let wt ← flag a[4]! s.writeThrough
    for (x, n) in [(a[0]!, "encoding"), (a[1]!, "errors")] do
      if given x && !(x.prim matches .str _ | .wide _) then typeError s!"reconfigure() argument '{n}' must be str or None, not {← typeName x}"
    let loc ← localeEnc.get
    let enc := match a[0]!.prim with | .str "locale" => loc | .str e | .wide e => e | _ => s.encoding
    let errors := match a[1]!.prim with | .str e | .wide e => e | _ => if given a[0]! then "strict" else s.errors
    if given a[0]! then
      if enc.any (fun (c : Char) => c.toNat == 0) then raise "LookupError" s!"unknown encoding: {(enc.splitOn "\x00").headD ""}"
      checkEncoding enc
    discard <| encUtf8 errors "strict"
    discard <| callMeth v "flush" #[]
    c.modify ({ · with lineBuf := lb, writeThrough := wt, nl, encoding := enc, errors })
    if given a[0]! || given a[1]! || !(a[2]! matches .unbound) then mkEncoder c
    return .none
  for m in ["seekable", "readable", "writable", "fileno", "isatty"] do regS t m "" fun v _ => do callMeth (← textSt v).2.buffer m #[]
  let g (n : String) (f : TextSt → Value) : BaseIO Unit := regGet t n fun v => do
    -- kept once detached
    let s ← (← payload TextSt v).get
    if !s.ok && !s.detached then valueError "I/O operation on uninitialized object"
    return f s
  g "errors" fun s => mkText s.errors
  let m (n : String) (f : TextSt → Value) : BaseIO Unit := regGet t n (fun v => return f (← (← payload TextSt v).get)) (member := true)
  m "encoding" fun s => if s.ok || s.detached then mkText s.encoding else .none
  m "line_buffering" fun s => .bool s.lineBuf
  m "write_through" fun s => .bool s.writeThrough
  regGet t "buffer" (fun v => return (← (← payload TextSt v).get).buffer) (member := true)
  regGet t "name" fun v => do getattr (← textSt v).2.buffer "name"
  regGet t "closed" fun v => do getattr (← textSt v).2.buffer "closed"
  regGet t "newlines" fun v => do
    match (← textSt v).2.decoder with
    | some d => return (← tryAttr d "newlines").getD .none
    | none => return .none
  regGet t "_CHUNK_SIZE" (fun v => return .int (← textSt v).2.chunk) (some fun v x => do
    if x matches .unbound then attrError "cannot delete attribute"
    let n ← ssize x
    if n ≤ 0 then valueError "a strictly positive integer is required"
    (← textSt v).1.modify ({ · with chunk := n.toNat }))
  regS t "__repr__" "" fun v _ => do
    let s ← (← payload TextSt v).get
    if !s.ok && !s.detached then valueError "I/O operation on uninitialized object"
    let at_ (n : String) : M String := do
      match ← (try tryAttr v n catch e => if ← isExc e "ValueError" then pure none else throw e) with
      | some x => return s!" {n}={← nameRepr v x}"
      | none => return ""
    return mkText s!"<_io.TextIOWrapper{← at_ "name"}{← at_ "mode"} encoding={← reprV (mkText s.encoding)}>"
  cannotPickle t

-- ============================================================
-- open and the standard streams
-- ============================================================

def pyOpen (a : Array Value) : M Value := do
  let file := a[0]!
  let file ← match file.prim with | .int _ | .bool _ | .str _ | .wide _ | .bytes _ => pure file | _ => if (← index? file).isSome then pure file else fspathV file
  let str (i : Nat) (n : String) : M (Option String) := do
    match a[i]! with
    | .unbound | .none => return none
    | v => match v.prim with | .str s | .wide s => return some s | _ => typeError s!"open() argument '{n}' must be str or None, not {← typeName v}"
  let mode ← match a[1]! with
    | .unbound => pure "r"
    | v => match v.prim with | .str s | .wide s => pure s | _ => typeError s!"open() argument 'mode' must be str, not {← typeName v}"
  let buffering ← match a[2]! with | .unbound => pure (-1) | v => cInt v
  let enc ← str 3 "encoding"
  let errors ← str 4 "errors"
  let nl ← str 5 "newline"
  let closefd ← optBool a[6]! true
  let cs := mode.toList
  if cs.any (fun c => !("axrwb+t".any (fun (d : Char) => d == c))) || cs.eraseDups.length != cs.length then valueError s!"invalid mode: '{mode}'"
  let has (c : Char) : Bool := cs.contains c
  let binary := has 'b'
  let updating := has '+'
  let raw := (if has 'x' then "x" else "") ++ (if has 'r' then "r" else "") ++ (if has 'w' then "w" else "") ++ (if has 'a' then "a" else "") ++ (if updating then "+" else "")
  if has 't' && binary then valueError "can't have text and binary mode at once"
  if ([has 'x', has 'r', has 'w', has 'a'].filter id).length != 1 then valueError "must have exactly one of create/read/write/append mode"
  if binary && enc.isSome then valueError "binary mode doesn't take an encoding argument"
  if binary && errors.isSome then valueError "binary mode doesn't take an errors argument"
  if binary && nl.isSome then valueError "binary mode doesn't take a newline argument"
  if binary && buffering == 1 then
    issue "RuntimeWarning" "line buffering (buffering=1) isn't supported in binary mode, the default buffer size will be used"
  let f ← call fileIOT #[file, mkText raw, .bool closefd, dUnb a[7]! .none]
  let act : M Value := do
    let mut lineBuf := false
    let mut n := buffering
    if n < 0 && (← ci "isatty" #[.i (← fileOpen f).fd]) == 1 then n := -1; lineBuf := true
    if n == 1 then lineBuf := true; n := -1
    if n < 0 then n := (← fileOpen f).blksize
    if n == 0 then
      if !binary then valueError "can't have unbuffered text I/O"
      return f
    let cls := if updating then bufRandomT else if has 'r' then bufReaderT else bufWriterT
    let b ← call cls #[f, .int n]
    if binary then return b
    let s (o : Option String) : Value := match o with | some s => mkText s | none => .none
    let t ← call textIOT #[b, s enc, s errors, s nl, .bool lineBuf]
    setattr t "mode" (mkText mode)
    return t
  try act catch e =>
    try discard <| callMeth f "close" #[] catch _ => pure ()
    throw e

/-- A standard stream over descriptor `fd`; `None` if it is not open. -/
def stdStream (fd : Nat) (enc errors : String) (unbuffered : Bool := false) : M Value := do
  let name := ["<stdin>", "<stdout>", "<stderr>"][fd]!
  let write := fd != 0
  if ((← closedStd) >>> fd) &&& 1 == 1 then
    -- the runtime has put `/dev/null` there
    discard <| ci "close" #[.i fd]
    return .none
  -- the names shown for the streams are those of the codecs
  let enc ← if enc == "utf-8" || enc == "ascii" then pure enc else strV (← getattr (← lookupCodec enc) "name")
  let raw ← mkInst fileIOT ({ fd, readable := !write, writable := write, closefd := false } : FileSt)
  setattr raw "name" (mkText name)
  let tty := (← ci "isatty" #[.i fd]) == 1
  let buf ← if unbuffered && write then pure raw else mkInst (if write then bufWriterT else bufReaderT) ({ raw, readable := !write, writable := write, ok := true } : BufSt)
  let seekable ← fileSeekable raw
  let t ← mkInst textIOT ({ buffer := buf, encoding := enc, errors, nl := { writenl := none, universal := !write, translate := !write, readnl := if write then some "\n" else none }
                            lineBuf := (tty || fd == 2) && !unbuffered, writeThrough := unbuffered && write, fast := fastEnc enc, readable := !write, writable := write
                            seekable, telling := seekable, hasRead1 := !write, ok := true } : TextSt)
  setattr t "mode" (mkText (if write then "w" else "r"))
  if fastEnc enc == 0 then mkEncoder (← payload TextSt t)
  return t

def initIoMod : BaseIO Unit := do
  fileClasses.set #[textBaseT, bufBaseT, rawBaseT]
  regStatic bufCommonT "__new__" fun _ _ => typeError "abstract"
  let (_, open_) ← fnS "_io" "open" "file, mode=, buffering=, encoding=, errors=, newline=, closefd=, opener=" pyOpen
  modDict builtinsD (·.setStr "open" open_)
  defMod "_io" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_io" n sig g
    return [("DEFAULT_BUFFER_SIZE", .int 8192), ("BlockingIOError", excT "BlockingIOError"), ("UnsupportedOperation", unsupT),
      ("_IOBase", ioBaseT), ("_RawIOBase", rawBaseT), ("_BufferedIOBase", bufBaseT), ("_TextIOBase", textBaseT), ("FileIO", fileIOT),
      ("BytesIO", bytesIOT), ("_BytesIOBuffer", bytesIOBufT), ("StringIO", stringIOT), ("BufferedReader", bufReaderT), ("BufferedWriter", bufWriterT), ("BufferedRandom", bufRandomT),
      ("BufferedRWPair", bufPairT), ("TextIOWrapper", textIOT), ("IncrementalNewlineDecoder", nlDecT),
      ("open", open_),
      ← f "open_code" "path" fun a => do
        if !(a[0]!.prim matches .str _ | .wide _) then typeError s!"open_code() argument 'path' must be str, not {← typeName a[0]!}"
        if let some h ← openCodeHook.get then return ← h a[0]!
        pyOpen #[a[0]!, .lit "rb", .unbound, .unbound, .unbound, .unbound, .unbound, .unbound],
      ← f "text_encoding" "encoding, stacklevel=, /" fun a => do
        if !(a[0]! matches .none) then return a[0]!
        let level ← if a[1]! matches .unbound then pure 2 else do pure (← ssize a[1]!).toNat
        defaultEncWarning level
        return mkText (if ← utf8Mode.get then "utf-8" else "locale")]

initialize initIOBase
initialize initFileIO
initialize initBytesIO
initialize initNlDec
initialize initStringIO
initialize initBuffered
initialize initTextIO
initialize initIoMod

end LeanPython.VM
