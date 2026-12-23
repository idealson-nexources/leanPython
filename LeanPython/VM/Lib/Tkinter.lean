/- `_tkinter`: a port of CPython's `_tkinter.c` over the system's Tcl and Tk, found at run time. -/
import LeanPython.VM.Lib.Posix
import LeanPython.VM.Lib.Misc
set_option autoImplicit false

namespace LeanPython.VM.TkinterMod
open Ffi

@[extern c inline "((size_t(*)(double))#1)(#2)"] private opaque callD (f : USize) (x : Float) : BaseIO USize
@[extern c inline "(((size_t*)#1)[0]=#2, lean_box(0))"] private opaque pokePtr (p v : USize) : BaseIO Unit

initialize loaded : Cell (Option Bool) ← mkCell none
def load : BaseIO Bool := do
  if let some b := ← loaded.get then return b
  let mut ok := false
  for v in ["8.6"] do
    if !ok then
      ok := true
      for n in ["tcl", "tk"] do
        let mut found := false
        for suffix in [".so", ".so.0"] do
          if !found then found := ((← c? "dlopen" #[z s!"lib{n}{v}{suffix}".toUTF8, .i 0x102]).getD 0) != 0
        ok := ok && found
  loaded.set (some ok)
  return ok

initialize errT : Value ← mkExcClass "TclError" "_tkinter" (excT "Exception")
def finalT (name : String) : BaseIO Value := do
  let t ← mkCls "_tkinter" name
  if let .cls r := t then modCls r ({ · with hasDel := true })
  regStatic t "__new__" fun _ _ => typeError s!"cannot create '_tkinter.{name}' instances"
  return t
initialize appT : Value ← finalT "tkapp"
initialize timerT : Value ← finalT "tktimertoken"
initialize objT : Value ← finalT "Tcl_Obj"

/-- Types of the Tcl objects that have a Python counterpart. -/
structure Types where
  oldBoolean : USize := 0
  boolean : USize := 0
  byteArray : USize := 0
  double : USize := 0
  int : USize := 0
  wideInt : USize := 0
  bignum : USize := 0
  list : USize := 0
  string : USize := 0
  utf32 : USize := 0
  deriving Inhabited

structure App where
  interp : USize
  wantobjects : Bool := false
  threaded : Bool := true
  thread : Int := 0
  dispatching : Bool := false
  trace : Value := .none
  types : Types := {}
instance : Nonempty App := ⟨{ interp := 0 }⟩
structure TclObj where
  value : USize
  string : Option Value := none
instance : Nonempty TclObj := ⟨{ value := 0 }⟩
structure Timer where
  token : USize := 0
  id : USize := 0
  func : Option Value := none
instance : Nonempty Timer := ⟨{}⟩

structure State where
  quit : Bool := false
  /-- Exception of a callback, to raise when the main loop ends. -/
  failed : Option Value := none
  busyWait : Int := 20
instance : Nonempty State := ⟨{}⟩
initialize st : Cell State ← mkCell {}

initialize counter : Cell USize ← mkCell 1
def fresh : BaseIO USize := counter.modifyGet fun n => (n, n + 1)
/-- Python objects of the commands, timers and file handlers, by the number given to Tcl. -/
initialize commands : Cell (Std.TreeMap USize (Value × Value)) ← mkCell {}
initialize timers : Cell (Std.TreeMap USize Value) ← mkCell {}
initialize files : Cell (Std.TreeMap USize (Int × Value × Value)) ← mkCell {}
/-- Work for the thread of an interpreter. -/
initialize jobs : Cell (Std.TreeMap USize (BaseIO Unit)) ← mkCell {}

-- ============================================================
-- Objects of Tcl
-- ============================================================

def incr (o : USize) : BaseIO Unit := do discard <| c? "Tcl_DbIncrRefCount" #[.p o, .b (ByteArray.mk #[0]), .i 0]
def decr (o : USize) : BaseIO Unit := do discard <| c? "Tcl_DbDecrRefCount" #[.p o, .b (ByteArray.mk #[0]), .i 0]
def typeOfObj (o : USize) : BaseIO USize := peek (o + 24)

/-- A supplementary character is encoded by Tcl as two surrogates of three bytes, and a null character as `C0 80`. -/
def fromTcl (b : ByteArray) : String := Id.run do
  if let some s := String.fromUTF8? b then return s
  let at' (i : Nat) : Nat := (b[i]?.getD 0).toNat
  let mut r := ByteArray.empty
  let mut i := 0
  while i < b.size do
    if at' i == 0xC0 && at' (i + 1) == 0x80 then
      r := r.push 0
      i := i + 2
    else if at' i == 0xED && at' (i + 1) / 16 == 0xA && at' (i + 2) / 64 == 2
        && at' (i + 3) == 0xED && at' (i + 4) / 16 == 0xB && at' (i + 5) / 64 == 2 then
      let high := (at' (i + 1) % 16) * 64 + at' (i + 2) % 64
      let low := (at' (i + 4) % 16) * 64 + at' (i + 5) % 64
      r := r ++ (String.singleton (Char.ofNat (0x10000 + high * 1024 + low))).toUTF8
      i := i + 6
    else
      r := r.push b[i]!
      i := i + 1
  return fsDecode r
def text (o : USize) : M Value := do
  let n ← room 4
  let p ← c "Tcl_GetStringFromObj" #[.p o, .b n]
  return .str (fromTcl (← memRead (usz p) (i32 n 0).toNat))
def result (a : App) : M Value := do text (usz (← c "Tcl_GetObjResult" #[.p a.interp]))
def fail {α : Type} (a : App) : M α := do throw (← call errT #[← result a])
def check (a : App) (r : Int) : M Unit := do if int32 r == 1 then fail a

def strObj (b : ByteArray) : M USize := return usz (← c "Tcl_NewStringObj" #[z b, .i b.size])

partial def asObj (v : Value) : M USize := do
  match v with
  | .bool b => return usz (← c "Tcl_NewBooleanObj" #[.i (if b then 1 else 0)])
  | .int n =>
    if n ≥ -0x8000000000000000 && n < 0x8000000000000000 then return usz (← c "Tcl_NewLongObj" #[.i n])
    let big ← room 24
    discard <| c "TclBN_mp_init" #[.b big]
    let r ← ci "TclBN_mp_read_radix" #[.b big, z (String.ofList (Nat.toDigits 16 n.natAbs)).toUTF8, .i 16]
    if r != 0 then raise "MemoryError" ""
    if n < 0 then poke32 ((← dataPtr big) + 8) 1
    return usz (← c "Tcl_NewBignumObj" #[.b big])
  | _ =>
  match v.prim with
  | .bytes b => return usz (← c "Tcl_NewByteArrayObj" #[z b, .i b.size])
  | .float x =>
    let some f ← sym? "Tcl_NewDoubleObj" | raise "NotImplementedError" "Tcl_NewDoubleObj() is not available on this platform"
    callD f x
  | .str s =>
    let b ← fsEncode s
    if !b.data.contains 0 then return ← strObj b
    strObj (b.foldl (init := .empty) fun r x => if x == 0 then (r.push 0xC0).push 0x80 else r.push x)
  | .tuple a => list a
  | .list r => list (← rdList r)
  | _ =>
    if isCls (typeOf v) objT then return (← (← payload TclObj v).get).value
    asObj (.str (← strV v))
where
  list (a : Array Value) : M USize := do
    let l := usz (← c "Tcl_NewListObj" #[.i 0, .null])
    for x in a do discard <| c "Tcl_ListObjAppendElement" #[.null, .p l, .p (← asObj x)]
    return l

def fromBignum (a : App) (o : USize) : M Value := do
  let big ← room 24
  check a (← c "Tcl_GetBignumFromObj" #[.p a.interp, .p o, .b big])
  let n ← ci "TclBN_mp_unsigned_bin_size" #[.b big]
  let out ← room (n.toNat + 8)
  let size ← room 8
  pokePtr (← dataPtr size) (usz n)
  let r ← ci "TclBN_mp_to_unsigned_bin_n" #[.b big, .b out, .b size]
  let neg := u32 big 8 == 1
  discard <| c "TclBN_mp_clear" #[.b big]
  if r != 0 then raise "MemoryError" ""
  let v := (out.extract 0 n.toNat).foldl (init := 0) fun r x => r * 256 + x.toNat
  return .int (if neg then -(v : Int) else v)

partial def fromObj (a : App) (o : USize) : M Value := do
  let t ← typeOfObj o
  let y := a.types
  if t == 0 || t == y.string || t == y.utf32 then return ← text o
  if t == y.boolean || t == y.oldBoolean then
    let b ← room 4
    check a (← c "Tcl_GetBooleanFromObj" #[.p a.interp, .p o, .b b])
    return .bool (u32 b 0 != 0)
  if t == y.byteArray then
    let n ← room 4
    let p ← c "Tcl_GetByteArrayFromObj" #[.p o, .b n]
    return .bytes (← memRead (usz p) (i32 n 0).toNat)
  if t == y.double then return .float (Float.ofBits (← peek (o + 32)).toUInt64)
  if t == y.int || t == y.wideInt then
    let b ← room 8
    if int32 (← c "Tcl_GetWideIntFromObj" #[.p a.interp, .p o, .b b]) == 0 then return .int (u64 b 0).toUInt64.toInt64.toInt
    discard <| c "Tcl_ResetResult" #[.p a.interp]
    return ← fromBignum a o
  if t == y.bignum then return ← fromBignum a o
  if t == y.list then return ← elements a o
  -- the type of large integers is not registered
  if y.bignum == 0 && fsDecode (← cstrAt (← peek t)) == "bignum" then return ← fromBignum a o
  incr o
  mkInst objT ({ value := o } : TclObj)
where
  elements (a : App) (o : USize) : M Value := do
    let n ← room 4
    let v ← room 8
    check a (← c "Tcl_ListObjGetElements" #[.p a.interp, .p o, .b n, .b v])
    let mut objs := #[]
    for i in [0:(i32 n 0).toNat] do objs := objs.push (← peek ((u64 v 0).toUSize + 8 * i.toUSize))
    return .tuple (← objs.mapM (fromObj a))

def objectResult (a : App) : M Value := do
  if !a.wantobjects then return ← result a
  let o := usz (← c "Tcl_GetObjResult" #[.p a.interp])
  incr o
  try fromObj a o finally decr o

-- ============================================================
-- Functions called by Tcl
-- ============================================================

/-- Run Python code from a callback: the interpreter lock was released by the caller. -/
def locked {α : Type} (act : BaseIO α) : BaseIO α := do
  let (rel, acq) ← releaseHook.get
  acq
  let r ← act
  rel
  return r
/-- Exceptions wait for the end of the main loop. -/
def guarded (act : M Unit) : BaseIO UInt32 := do
  match ← act.toBaseIO with
  | .ok _ => return 0
  | .error e => st.modify ({ · with failed := some e }); return 1

@[export lp_tk_command] def commandCb (id interp : USize) (objc : UInt32) (objv : USize) : BaseIO UInt32 := locked do guarded do
  let some (_, f) := (← commands.get).get? id | return
  let mut args := #[]
  for i in [1:objc.toNat] do args := args.push (← text (← peek (objv + 8 * i.toUSize)))
  let r ← call f args
  discard <| c "Tcl_SetObjResult" #[.p interp, .p (← asObj r)]
@[export lp_tk_deleted] def deletedCb (id : USize) : BaseIO UInt32 := locked do
  let old := (← commands.get).get? id
  commands.modify (·.erase id)
  return if old.isSome then 1 else 0
@[export lp_tk_timer] def timerCb (id : USize) : BaseIO UInt32 := locked do guarded do
  let some t := (← timers.get).get? id | return
  timers.modify (·.erase id)
  let r ← payload Timer t
  let some f := (← r.get).func | return
  r.modify ({ · with func := none })
  discard <| call f #[]
@[export lp_tk_file] def fileCb (id : USize) (mask : UInt32) : BaseIO UInt32 := locked do guarded do
  let some (_, f, file) := (← files.get).get? id | return
  discard <| call f #[file, .int mask.toNat]
@[export lp_tk_event] def eventCb (ev : USize) (_ : UInt32) : BaseIO UInt32 := locked do
  let id ← peek (ev + 16)
  let job := (← jobs.get).get? id
  jobs.modify (·.erase id)
  if let some j := job then j
  return 1
@[extern c inline "({ extern uint32_t lp_tk_command(size_t,size_t,uint32_t,size_t); (size_t)lp_tk_command; })"] private opaque commandAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_tk_deleted(size_t); (size_t)lp_tk_deleted; })"] private opaque deletedAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_tk_timer(size_t); (size_t)lp_tk_timer; })"] private opaque timerAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_tk_file(size_t,uint32_t); (size_t)lp_tk_file; })"] private opaque fileAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_tk_event(size_t,uint32_t); (size_t)lp_tk_event; })"] private opaque eventAddr (u : Unit) : BaseIO USize

-- ============================================================
-- Interpreters
-- ============================================================

def currentThread : M Int := c "Tcl_GetCurrentThread"
def foreign (a : App) : M Bool := do if a.threaded then return a.thread != (← currentThread) else return false
def sleepMs (n : Int) : M Unit := do discard <| blocking (c "usleep" #[.i (n * 1000)])

/-- Run `job` in the thread of the interpreter when it is another one. -/
def onThread (r : Cell App) (job : M Value) : M Value := do
  let a ← r.get
  if !(← foreign a) then return ← job
  for _ in [0:10] do if !(← r.get).dispatching then sleepMs 100
  if !(← r.get).dispatching then raise "RuntimeError" "main thread is not in main loop"
  let sem := usz (← c "malloc" #[.i 32])
  discard <| c "sem_init" #[.p sem, .i 0, .i 0]
  let out : Cell (Option (Except Value Value)) ← mkCell none
  let id ← fresh
  jobs.modify (·.insert id do
    out.set (some (← job.toBaseIO))
    discard <| c? "sem_post" #[.p sem])
  let ev := usz (← c "Tcl_Alloc" #[.i 24])
  pokePtr ev (← eventAddr ())
  pokePtr (ev + 8) 0
  pokePtr (ev + 16) id
  discard <| c "Tcl_ThreadQueueEvent" #[.i a.thread, .p ev, .i 0]
  discard <| c "Tcl_ThreadAlert" #[.i a.thread]
  while (← ci "sem_trywait" #[.p sem]) != 0 do discard <| blocking (c "sem_wait" #[.p sem] <* c "sem_post" #[.p sem])
  discard <| c "sem_destroy" #[.p sem]
  discard <| c "free" #[.p sem]
  match ← out.get with
  | some (.ok v) => return v
  | some (.error e) => throw e
  | none => raise "RuntimeError" "main thread is not in main loop"
def sameThread (a : App) : M Unit := do if ← foreign a then raise "RuntimeError" "Calling Tcl from different apartment"

/-- Call of Tcl, during which other threads and callbacks may run. -/
def tcl (name : String) (args : Array Arg) : M Int := blocking (c name args)

def trace (a : App) (args : Array Value) : M Unit := do
  if !(a.trace matches .none) then discard <| call a.trace #[.tuple args]

/-- Text argument; `what` is the start of the error message. -/
def textArg (what : String) (v : Value) (kinds : String := "str") : M ByteArray := do
  let .str s := v.prim | typeError s!"{what} must be {kinds}, not {← typeName v}"
  let b ← encodeS s "utf-8" "strict"
  noNul b
def strs (l : List String) : Value := .tuple (l.toArray.map .str)
def utf8Of (b : ByteArray) : String := fsDecode b

def callArgs (args : Value) : M (Array USize) := do
  let items ← match args.prim with
    | .tuple a => pure a
    | .list r => rdList r
    | _ => pure #[args]
  let mut objs := #[]
  try
    for v in items do
      if v matches .none then break
      let o ← asObj v
      incr o
      objs := objs.push o
  catch e =>
    for o in objs do decr o
    throw e
  return objs

def callTcl (r : Cell App) (args : Array Value) : M Value := do
  let args : Value := match args with
    | #[x] => if x.prim matches .tuple _ then x else .tuple args
    | _ => .tuple args
  onThread r do
    let a ← r.get
    if !(a.trace matches .none) then discard <| call a.trace #[args]
    let objs ← callArgs args
    let mem ← room (8 * objs.size + 8)
    let base ← dataPtr mem
    for h : i in [0:objs.size] do pokePtr (base + 8 * i.toUSize) objs[i]
    try
      check a (← tcl "Tcl_EvalObjv" #[.p a.interp, .i objs.size, .b mem, .i 0x60000])
      objectResult a
    finally for o in objs do decr o

/-- Name of a variable. -/
def varName (v : Value) : M ByteArray := do
  if isCls (typeOf v) objT then return ← cstrAt (usz (← c "Tcl_GetString" #[.p (← (← payload TclObj v).get).value]))
  match v.prim with
  | .bytes b => noNul b "embedded null byte"
  | .str s => noNul (← encodeS s "utf-8" "strict")
  | _ => typeError s!"must be str, bytes or Tcl_Obj, not {(← typeName v).take 50}"
def element (n1 n2 : ByteArray) : Value := .str s!"{utf8Of n1}({utf8Of n2})"
def argCount (fn : String) (a : Array Value) (lo hi : Nat) : M Unit := do
  if a.size < lo then typeError s!"{fn}() takes at least {lo} argument{if lo == 1 then "" else "s"} ({a.size} given)"
  if a.size > hi then typeError s!"{fn}() takes at most {hi} argument{if hi == 1 then "" else "s"} ({a.size} given)"

def setVar (glob : Bool) (r : Cell App) (args : Array Value) : M Value := onThread r do
  let a ← r.get
  let (n1, n2) ← match args with
    | #[n, _] => pure (← varName n, none)
    | #[n, m, _] => pure (← textArg "setvar() argument 1" n, some (← textArg "setvar() argument 2" m))
    | _ => typeError "setvar requires 2 to 3 arguments"
  let v := args.back!
  let o ← asObj v
  let name := match n2 with | some m => element n1 m | none => .str (utf8Of n1)
  trace a ((if glob then #[.str "uplevel", .str "#0"] else #[]) ++ #[.str "set", name, v])
  let ok ← tcl "Tcl_SetVar2Ex" #[.p a.interp, z n1, (match n2 with | some m => z m | none => .null), .p o, .i (if glob then 0x201 else 0x200)]
  if ok == 0 then fail a
  return .none
def getVar (glob : Bool) (r : Cell App) (args : Array Value) : M Value := onThread r do
  let a ← r.get
  argCount "getvar" args 1 2
  let n1 ← varName args[0]!
  let n2 ← args[1]?.mapM (textArg "getvar() argument 2")
  let o ← tcl "Tcl_GetVar2Ex" #[.p a.interp, z n1, (match n2 with | some m => z m | none => .null), .i (if glob then 0x201 else 0x200)]
  if o == 0 then fail a
  if a.wantobjects then fromObj a (usz o) else text (usz o)
def unsetVar (glob : Bool) (r : Cell App) (args : Array Value) : M Value := onThread r do
  let a ← r.get
  argCount "unsetvar" args 1 2
  let n1 ← textArg "unsetvar() argument 1" args[0]!
  let n2 ← args[1]?.mapM (textArg "unsetvar() argument 2")
  let name := match n2 with | some m => element n1 m | none => .str (utf8Of n1)
  trace a ((if glob then #[.str "uplevel", .str "#0"] else #[]) ++ #[.str "unset", name])
  check a (← tcl "Tcl_UnsetVar2" #[.p a.interp, z n1, (match n2 with | some m => z m | none => .null), .i (if glob then 0x201 else 0x200)])
  return .none

def createApp (args : Array Value) : M Value := do
  let opt (i : Nat) (d : Option ByteArray) (none? : Bool) : M (Option ByteArray) := do
    let v := args[i]!
    if v matches .unbound then return d
    if none? then
      if v matches .none then return none
    let b ← textArg s!"create() argument {i + 1}" v (if none? then "str or None" else "str")
    return some b
  let screen ← opt 0 none true
  discard <| opt 1 none false
  let cls := (← opt 2 none false).getD "Tk".toUTF8
  let interactive ← optBool args[3]! false
  let wantobjects ← optBool args[4]! false
  let wantTk ← optBool args[5]! true
  let sync ← optBool args[6]! false
  let use ← opt 7 none true
  let i := usz (← tcl "Tcl_CreateInterp" #[])
  let threaded := (← c "Tcl_GetVar2Ex" #[.p i, z "tcl_platform".toUTF8, z "threaded".toUTF8, .i 1]) != 0
  let ty (n : String) : M USize := return usz (← c "Tcl_GetObjType" #[z n.toUTF8])
  let ofObj (o : USize) : M USize := do let t ← typeOfObj o; incr o; decr o; return t
  let true' ← strObj "true".toUTF8
  discard <| c "Tcl_GetBooleanFromObj" #[.null, .p true', .b (← room 4)]
  let mut int ← ty "int"
  if int == 0 then int ← ofObj (usz (← c "Tcl_NewLongObj" #[.i 0]))
  let types : Types := {
    oldBoolean := ← ty "boolean"
    boolean := ← ofObj true'
    byteArray := ← ofObj (usz (← c "Tcl_NewByteArrayObj" #[.null, .i 0]))
    double := ← ty "double"
    int
    wideInt := ← ty "wideInt"
    bignum := ← ty "bignum"
    list := ← ty "list"
    string := ← ty "string"
    utf32 := ← ty "utf32string" }
  let a : App := { interp := i, wantobjects, threaded, thread := ← currentThread, types }
  let v ← mkInst appT a
  discard <| tcl "Tcl_DeleteCommand" #[.p i, z "exit".toUTF8]
  let set (n : String) (x : ByteArray) : M Unit := do discard <| tcl "Tcl_SetVar2" #[.p i, z n.toUTF8, .null, z x, .i 1]
  if let some s := screen then discard <| tcl "Tcl_SetVar2" #[.p i, z "env".toUTF8, z "DISPLAY".toUTF8, z s, .i 1]
  set "tcl_interactive" (if interactive then "1" else "0").toUTF8
  let first := cls[0]?.getD 0
  set "argv0" (if first ≥ 65 && first ≤ 90 then cls.set! 0 (first + 32) else cls)
  if !wantTk then set "_tkinter_skip_tk_init" "1".toUTF8
  if sync || use.isSome then
    set "argv" ((if sync then "-sync" else "").toUTF8 ++ (match use with
      | some u => (if sync then " -use " else "-use ").toUTF8 ++ u
      | none => .empty))
  for lib in if wantTk then ["Tcl", "Tk"] else ["Tcl"] do
    if int32 (← tcl (lib ++ "_Init") #[.p i]) == 1 then
      toStderr s!"{lib}_Init error: {← strV (← result a)}\n"
      fail a
  return v

def mainloop (r : Cell App) (threshold : Int) : M Value := do
  let a ← r.get
  sameThread a
  r.modify ({ · with dispatching := true })
  st.modify ({ · with quit := false })
  try
    while (← ci "Tk_GetNumMainWindows") > threshold && !(← st.get).quit && (← st.get).failed.isNone do
      let n ← tcl "Tcl_DoOneEvent" #[.i (if a.threaded then 0 else 2)]
      if !a.threaded && n == 0 then sleepMs (← st.get).busyWait
      (← signalHook.get)
      if int32 n < 0 then break
  finally
    r.modify ({ · with dispatching := false })
  let s ← st.get
  st.set { s with quit := false, failed := none }
  if let some e := s.failed then throw e
  return .none

partial def flatten (v : Value) (out : Array Value) (depth : Nat := 0) : M (Array Value) := do
  if depth > 1000 then valueError "nesting too deep in _flatten"
  let items ← match v.prim with
    | .tuple a => pure a
    | .list r => rdList r
    | _ => typeError "argument must be sequence"
  let mut out := out
  for x in items do
    if x.prim matches .tuple _ | .list _ then out ← flatten x out (depth + 1)
    else if !(x matches .none) then out := out.push x
  return out

def tclObjOf (v : Value) : M (Option USize) := do
  if isCls (typeOf v) objT then return some (← (← payload TclObj v).get).value else return none

def splitList (a : App) (v : Value) : M Value := do
  if let some o ← tclObjOf v then return ← fromObj.elements a o
  let b ← match v.prim with
    | .tuple _ => return v
    | .list r => return .tuple (← rdList r)
    | .str s => encodeS s "utf-8" "strict"
    | _ => match ← (if v.prim matches .bytes _ | .bytearray _ then bytesOf? v else pure none) with
      | some b => pure b
      | none => typeError s!"splitlist() argument must be str, bytes or bytearray, not {← typeName v}"
  if b.data.contains 0 then valueError "embedded null byte"
  let n ← room 4
  let p ← room 8
  check a (← c "Tcl_SplitList" #[.p a.interp, z b, .b n, .b p])
  let argv := (u64 p 0).toUSize
  let mut r := #[]
  for i in [0:(i32 n 0).toNat] do r := r.push (.str (fromTcl (← cstrAt (← peek (argv + 8 * i.toUSize)))))
  discard <| c "Tcl_Free" #[.p argv]
  return .tuple r

/-- Evaluation of a text by a function of Tcl. -/
def evaluated (r : Cell App) (fn what : String) (v : Value) (traced : ByteArray → List String) (extra : Array Arg := #[])
    (get : App → M Value := result) : M Value := do
  let b ← textArg s!"{what}() argument" v
  let a ← r.get
  sameThread a
  if !(traced b).isEmpty then trace a ((traced b).toArray.map .str)
  check a (← tcl fn (#[.p a.interp, z b] ++ extra))
  get a

initialize
  let app (v : Value) : M (Cell App) := do
    let r ← payload App v
    if (← r.get).interp == 0 then raise "RuntimeError" "the Tcl interpreter has been deleted"
    return r
  let m (n sig : String) (f : Cell App → Array Value → M Value) := regS appT n sig fun v a => do f (← app v) a
  let va (n : String) (f : Cell App → Array Value → M Value) := reg appT n fun a kw => do
    if !kw.isEmpty then typeError s!"_tkinter.tkapp.{n}() takes no keyword arguments"
    f (← app a[0]!) (a.extract 1 a.size)
  lateClasses.modify (·.push appT)
  regS appT "__del__" "" fun v _ => do
    let r ← payload App v
    let i := (← r.get).interp
    if i != 0 then
      r.modify ({ · with interp := 0 })
      discard <| tcl "Tcl_DeleteInterp" #[.p i]
    return .none
  m "willdispatch" "" fun r _ => do r.modify ({ · with dispatching := true }); return .none
  va "wantobjects" fun r a => do
    argCount "wantobjects" a 0 1
    match a[0]? with
    | none => return .bool (← r.get).wantobjects
    | some v => let b ← truthy v; r.modify ({ · with wantobjects := b }); return .none
  m "settrace" "func, /" fun r a => do r.modify ({ · with trace := a[0]! }); return .none
  m "gettrace" "" fun r _ => return (← r.get).trace
  va "call" callTcl
  m "eval" "script, /" fun r a => evaluated r "Tcl_Eval" "eval" a[0]! fun b => ["eval", utf8Of b]
  m "evalfile" "fileName, /" fun r a => evaluated r "Tcl_EvalFile" "evalfile" a[0]! fun b => ["source", utf8Of b]
  m "record" "script, /" fun r a => evaluated r "Tcl_RecordAndEval" "record" a[0]! (fun b => ["history", "add", utf8Of b, "exec"]) #[.i 0x10000]
  m "adderrorinfo" "msg, /" fun r a => do
    let b ← textArg "adderrorinfo() argument" a[0]!
    sameThread (← r.get)
    discard <| tcl "Tcl_AddErrorInfo" #[.p (← r.get).interp, z b]
    return .none
  va "setvar" (setVar false)
  va "globalsetvar" (setVar true)
  va "getvar" (getVar false)
  va "globalgetvar" (getVar true)
  va "unsetvar" (unsetVar false)
  va "globalunsetvar" (unsetVar true)
  m "getint" "arg, /" fun r a => do
    if a[0]!.prim matches .int _ | .bool _ then return a[0]!
    let o ← match ← tclObjOf a[0]! with
      | some o => pure o
      | none => strObj (← textArg "getint() argument" a[0]!)
    incr o
    try fromBignum (← r.get) o finally decr o
  m "getdouble" "arg, /" fun r a => do
    let v := a[0]!
    if v matches .float _ then return v
    let p ← r.get
    let out ← room 8
    if let some o ← tclObjOf v then check p (← c "Tcl_GetDoubleFromObj" #[.p p.interp, .p o, .b out])
    else if v.prim matches .str _ then check p (← c "Tcl_GetDouble" #[.p p.interp, z (← textArg "getdouble() argument" v), .b out])
    else
      if !(v.prim matches .int _ | .bool _ | .float _) && (← tryAttr v "__float__").isNone && (← tryAttr v "__index__").isNone then  -- read anyway: only looked up
        typeError s!"getdouble() argument must be str, not {← typeName v}"
      return .float (← toFloat v)
    return .float (Float.ofBits (u64 out 0).toUInt64)
  m "getboolean" "arg, /" fun r a => do
    match a[0]!.prim with
    | .int n => return .bool (n != 0)
    | .bool b => return .bool b
    | _ =>
    let p ← r.get
    let out ← room 4
    match ← tclObjOf a[0]! with
    | some o => check p (← c "Tcl_GetBooleanFromObj" #[.p p.interp, .p o, .b out])
    | none => check p (← c "Tcl_GetBoolean" #[.p p.interp, z (← textArg "getboolean() argument" a[0]!), .b out])
    return .bool (u32 out 0 != 0)
  let expr (b : ByteArray) := ["expr", utf8Of b]
  m "exprstring" "s, /" fun r a => evaluated r "Tcl_ExprString" "exprstring" a[0]! expr
  m "exprlong" "s, /" fun r a => do
    let out ← room 8
    evaluated r "Tcl_ExprLong" "exprlong" a[0]! expr #[.b out] fun _ => return .int (u64 out 0).toUInt64.toInt64.toInt
  m "exprdouble" "s, /" fun r a => do
    let out ← room 8
    evaluated r "Tcl_ExprDouble" "exprdouble" a[0]! expr #[.b out] fun _ => return .float (Float.ofBits (u64 out 0).toUInt64)
  m "exprboolean" "s, /" fun r a => do
    let out ← room 4
    evaluated r "Tcl_ExprBoolean" "exprboolean" a[0]! expr #[.b out] fun _ => return .int (i32 out 0)
  m "splitlist" "arg, /" fun r a => do splitList (← r.get) a[0]!
  regS appT "createcommand" "name, func, /" fun v args => do
    let r ← payload App v
    let b ← textArg "createcommand() argument 1" args[0]!
    if !(← isCallable args[1]!) then typeError "command not callable"
    trace (← r.get) #[.str "proc", .str (utf8Of b), .tuple #[], args[1]!]
    onThread r do
      let id ← fresh
      commands.modify (·.insert id (v, args[1]!))
      if (← tcl "Tcl_CreateObjCommand" #[.p (← r.get).interp, z b, .p (← commandAddr ()), .p id, .p (← deletedAddr ())]) == 0 then
        commands.modify (·.erase id)
        throw (← call errT #[.str "can't create Tcl command"])
      return .none
  m "deletecommand" "name, /" fun r args => do
    let b ← textArg "deletecommand() argument" args[0]!
    trace (← r.get) #[.str "rename", .str (utf8Of b), .str ""]
    onThread r do
      if int32 (← tcl "Tcl_DeleteCommand" #[.p (← r.get).interp, z b]) == -1 then throw (← call errT #[.str "can't delete Tcl command"])
      return .none
  m "createfilehandler" "file, mask, func, /" fun r args => do
    let mask ← cInt args[1]!
    let a ← r.get
    sameThread a
    let fd ← fdPos args[0]!
    if !(← isCallable args[2]!) then typeError "bad argument list"
    trace a #[.str "#", .str "createfilehandler", .int fd, .int mask, args[2]!]
    let id ← fresh
    files.modify (·.insert id (fd, args[2]!, args[0]!))
    discard <| tcl "Tcl_CreateFileHandler" #[.i fd, .i mask, .p (← fileAddr ()), .p id]
    return .none
  m "deletefilehandler" "file, /" fun r args => do
    let a ← r.get
    sameThread a
    let fd ← fdPos args[0]!
    trace a #[.str "#", .str "deletefilehandler", .int fd]
    discard <| tcl "Tcl_DeleteFileHandler" #[.i fd]
    let old := (← files.get).toList.filter fun (_, n, _) => n == fd
    for (id, _) in old do files.modify (·.erase id)
    return .none
  m "createtimerhandler" "milliseconds, func, /" fun r args => do
    let ms ← cInt args[0]!
    if !(← isCallable args[1]!) then typeError "bad argument list"
    let a ← r.get
    sameThread a
    trace a #[.str "after", .int ms, args[1]!]
    let id ← fresh
    let t ← mkInst timerT ({ id, func := some args[1]! } : Timer)
    timers.modify (·.insert id t)
    let token ← c "Tcl_CreateTimerHandler" #[.i ms, .p (← timerAddr ()), .p id]
    (← payload Timer t).modify ({ · with token := usz token })
    return t
  m "mainloop" "threshold=, /" fun r a => do mainloop r (← if a[0]! matches .unbound then pure 0 else cInt a[0]!)
  m "dooneevent" "flags=, /" fun _ a => do
    let fl ← if a[0]! matches .unbound then pure 0 else cInt a[0]!
    return .int (int32 (← tcl "Tcl_DoOneEvent" #[.i fl]))
  m "quit" "" fun _ _ => do st.modify ({ · with quit := true }); return .none
  m "interpaddr" "" fun r _ => return .int (← r.get).interp.toNat
  m "loadtk" "" fun r _ => do
    let a ← r.get
    sameThread a
    check a (← tcl "Tcl_Eval" #[.p a.interp, z "info exists     tk_version".toUTF8])
    if !((← result a) matches .str "1") then check a (← tcl "Tk_Init" #[.p a.interp])
    return .none

  regS timerT "deletetimerhandler" "" fun v _ => do
    let r ← payload Timer v
    let t ← r.get
    if t.token != 0 && t.func.isSome then discard <| c "Tcl_DeleteTimerHandler" #[.p t.token]
    r.set { t with token := 0, func := none }
    timers.modify (·.erase t.id)
    return .none
  regS timerT "__repr__" "" fun v _ => do
    return .str s!"<tktimertoken at {addrText v}{if (← (← payload Timer v).get).func.isNone then ", handler deleted" else ""}>"

  let str (v : Value) : M Value := do
    let r ← payload TclObj v
    match (← r.get).string with | some s => return s | none => text (← r.get).value
  let kind (v : Value) : M String := do
    let t ← typeOfObj (← (← payload TclObj v).get).value
    if t == 0 then return "" else return fromTcl (← cstrAt (← peek t))
  regS objT "__del__" "" fun v _ => do
    let r ← payload TclObj v
    let o := (← r.get).value
    if o != 0 then
      r.modify ({ · with value := 0 })
      decr o
    return .none
  regGet objT "typename" fun v => return .str (← kind v)
  regGet objT "string" fun v => do
    let s ← str v
    (← payload TclObj v).modify ({ · with string := some s })
    return s
  regS objT "__str__" "" fun v _ => str v
  regS objT "__repr__" "" fun v _ => do return .str s!"<{← kind v} object: {← reprV (← str v)}>"
  regV objT "__hash__" .none
  let cmp (n : String) (f : Int → Bool) := regS objT n "other, /" fun v a => do
    let (some x, some y) := (← tclObjOf v, ← tclObjOf a[0]!) | return .notImpl
    if x == y then return .bool (f 0)
    let get (o : USize) : M ByteArray := do cstrAt (usz (← c "Tcl_GetString" #[.p o]))
    let (p, q) := (← get x, ← get y)
    return .bool (f (if p.data == q.data then 0 else if (p.toList.map (·.toNat)) < (q.toList.map (·.toNat)) then -1 else 1))
  cmp "__eq__" (· == 0)
  cmp "__ne__" (· != 0)
  cmp "__lt__" (· < 0)
  cmp "__le__" (· ≤ 0)
  cmp "__gt__" (· > 0)
  cmp "__ge__" (· ≥ 0)

  nativeCond.modify (·.insert "_tkinter" load)
  defMod "_tkinter" do
    discard <| load
    let exe ← getattr (← importModule "sys") "executable"
    if let .str s := exe then discard <| c "Tcl_FindExecutable" #[z (← fsEncode s)]
    return [("TclError", errT), ("TkappType", appT), ("TkttType", timerT), ("Tcl_Obj", objT),
      ("READABLE", .int 2), ("WRITABLE", .int 4), ("EXCEPTION", .int 8), ("WINDOW_EVENTS", .int 4), ("FILE_EVENTS", .int 8),
      ("TIMER_EVENTS", .int 16), ("IDLE_EVENTS", .int 32), ("ALL_EVENTS", .int (-3)), ("DONT_WAIT", .int 2),
      ("TK_VERSION", .str "8.6"), ("TCL_VERSION", .str "8.6"),
      ← fnS "_tkinter" "_flatten" "item, /" fun a => do
        match a[0]!.prim with
        | .dict _ | .set _ | .fset _ | .int _ | .none => typeError s!"{← typeName a[0]!} is not a sequence"
        | _ => pure ()
        if !(a[0]!.prim matches .tuple _ | .list _) && (← pyLen a[0]!) == 0 then return .tuple #[]  -- read anyway: the length of a tuple or list
        return .tuple (← flatten a[0]! #[]),
      ← fnS "_tkinter" "create" "screenName=, baseName=, className=, interactive=, wantobjects=, wantTk=, sync=, use=, /" createApp,
      ← fnS "_tkinter" "setbusywaitinterval" "new_val, /" fun a => do
        let n ← cInt a[0]!
        if n < 0 then valueError "busywaitinterval must be >= 0"
        st.modify ({ · with busyWait := n })
        return .none,
      ← fnS "_tkinter" "getbusywaitinterval" "" fun _ => return .int (← st.get).busyWait]

end LeanPython.VM.TkinterMod
