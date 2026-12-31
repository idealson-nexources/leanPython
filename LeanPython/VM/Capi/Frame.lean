/- Code objects, frames, tracebacks, functions, cells, generators and what evaluates them, as Cython and other generators of C code use them (`Objects/codeobject.c`, `Objects/frameobject.c`, `Objects/funcobject.c`, `Objects/cellobject.c`, `Objects/genobject.c`, `Objects/classobject.c`, `Objects/structseq.c`, `Python/ceval.c`, `Python/traceback.c`). -/
import LeanPython.VM.Capi.TypeApi
import LeanPython.VM.Capi.Abstract
import LeanPython.VM.Bytecode.CodeType
import LeanPython.VM.Lib.Opcode
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 sym? usz toI int32)
open Off

/-- Size of a `PyTypeObject`. -/
abbrev typeSize : USize := 416

def int (n : UInt32) : Value := .int n.toInt32.toInt
/-- `METH_...` of functions made here for C, which take positional arguments only. -/
def native0 (name : String) (f : Array Value → M Value) : BaseIO Value := do
  return .bi name 0 (← mkU ({ fn := fun a kw => do
    if !kw.isEmpty then typeError s!"{name}() takes no keyword arguments"
    f a } : NFn))
/-- Borrowed references to what no object in C holds: frames, their variables. The last ones are kept. -/
initialize loans : Cell (Array USize) ← mkCell #[]
initialize loanAt : Cell Nat ← mkCell 0
def loan (v : Value) : BaseIO USize := do
  let p ← toC v
  let i ← loanAt.get
  let old := (← loans.get)[i]?.getD 0
  loans.modify fun a => if i < a.size then a.set! i p else a.push p
  loanAt.set ((i + 1) % 256)
  decRef? old
  return p

-- ============================================================
-- Code objects
-- ============================================================

def newCode (argc posonly kwonly nlocals stack flags : UInt32) (code consts names varnames freevars cellvars filename name qualname : USize) (first : UInt32)
    (lines excs : USize) : M Value := do
  let v (p : USize) : M Value := fromC p
  call codeT #[int argc, int posonly, int kwonly, int nlocals, int stack, int flags, ← v code, ← v consts, ← v names, ← v varnames, ← v filename, ← v name,
    ← v qualname, int first, ← v lines, ← v excs, ← v freevars, ← v cellvars]
@[export PyUnstable_Code_NewWithPosOnlyArgs] def codeNewPos (argc posonly kwonly nlocals stack flags : UInt32)
    (code consts names varnames freevars cellvars filename name qualname : USize) (first : UInt32) (lines excs : USize) : BaseIO USize :=
  obj (newCode argc posonly kwonly nlocals stack flags code consts names varnames freevars cellvars filename name qualname first lines excs)
@[export PyUnstable_Code_New] def codeNew (argc kwonly nlocals stack flags : UInt32)
    (code consts names varnames freevars cellvars filename name qualname : USize) (first : UInt32) (lines excs : USize) : BaseIO USize :=
  obj (newCode argc 0 kwonly nlocals stack flags code consts names varnames freevars cellvars filename name qualname first lines excs)

/-- What `emptyCode` made for a file, a name and a line: extensions ask for the same places again, one code object for each line of a traceback. -/
initialize emptyCodes : Cell (Std.HashMap (String × String × Int) (CodeInfo × Block)) ← mkCell {}
/-- Code that raises an `AssertionError` if it runs. -/
def emptyCode (file name : String) (line : Int) : M Value := do
  if let some (info, body) := (← emptyCodes.get)[(file, name, line)]? then return (← Compile.mkCode info body).self
  let e := Value.tuple #[]
  let zero := Value.int 0
  let v ← call codeT #[zero, zero, zero, zero, .int 1, zero, .bytes ⟨#[151, 0, 74, 0, 130, 1]⟩, e, e, e, mkText file, mkText name, mkText name, .int line, .bytes ⟨#[0xEA, 0]⟩, .bytes .empty, e, e]
  let c ← codeOf v
  emptyCodes.modify fun m => (if m.size < 1024 then m else {}).insert (file, name, line) (c.info, c.body)
  return v
@[export PyCode_NewEmpty] def codeNewEmpty (file name : USize) (line : UInt32) : BaseIO USize := obj do
  let some f := (← utf8At file).text? | badCall
  let some n := (← utf8At name).text? | badCall
  emptyCode f n line.toInt32.toInt

def codeAttr (name : String) (p : USize) : BaseIO USize := obj do getattr (← fromC p) name
@[export PyCode_GetCode] def codeGetCode (p : USize) : BaseIO USize := codeAttr "co_code" p
@[export PyCode_GetVarnames] def codeGetVarnames (p : USize) : BaseIO USize := codeAttr "co_varnames" p
@[export PyCode_GetCellvars] def codeGetCellvars (p : USize) : BaseIO USize := codeAttr "co_cellvars" p
@[export PyCode_GetFreevars] def codeGetFreevars (p : USize) : BaseIO USize := codeAttr "co_freevars" p

/-- Line, end line, column, end column of the instruction at an offset; -1 where there is none. -/
def location (code : Value) (addr : UInt32) : M (Array Int) := do
  let a := addr.toInt32.toInt
  if a < 0 then return #[← index (← getattr code "co_firstlineno"), -1, -1, -1]
  let mut i := 0
  let mut out := #[(-1 : Int), -1, -1, -1]
  for t in ← toArr (← callMeth code "co_positions" #[]) do
    if i == a / 2 then
      if let .tuple xs := t then out := xs.map fun x => match x with | .int n => n | _ => -1
      break
    i := i + 1
  return out
@[export PyCode_Addr2Line] def codeAddr2Line (p : USize) (addr : UInt32) : BaseIO USize := api (0 - 1) do return usz (← location (← fromC p) addr)[0]!
@[export PyCode_Addr2Location] def codeAddr2Location (p : USize) (addr : UInt32) (l c el ec : USize) : BaseIO USize := api 0 do
  let a ← location (← fromC p) addr
  for (q, i) in [(l, 0), (el, 1), (c, 2), (ec, 3)] do poke32 q (usz a[i]!).toUInt32
  return 1

/-- Data that debuggers attach to a code object (`co_extra`): freed with it. -/
initialize extraT : Value ← mkType "codeextra" (some objectT)
/-- The functions that free them, one for each index given out. -/
initialize freeExtra : Cell (Array USize) ← mkCell #[]
initialize
  regEnd extraT fun v => do
    let a ← (← payload (Array USize) v).get
    let fs ← freeExtra.get
    for x in a, i in [0:a.size] do if x != 0 && fs[i]?.getD 0 != 0 then discard <| callC fs[i]! x
    return .none
  if let .cls r := extraT then modCls r ({ · with hasDel := true })
@[export PyUnstable_Eval_RequestCodeExtraIndex] def requestExtra (free : USize) : BaseIO USize := do
  let n := (← freeExtra.get).size
  if n ≥ 255 then return 0 - 1
  freeExtra.modify (·.push free)
  return n.toUSize
def codeAttrs (p : USize) : M U := do
  let v@(.obj _ a _) ← fromC p | badCall
  if !isCls (typeOf v) codeT then badCall
  return a
def extrasOf (a : U) : M (Array USize) := do
  let some x := (← rdDict a).getStr? "$extra" | return #[]
  (← payload (Array USize) x).get
@[export PyUnstable_Code_GetExtra] def codeGetExtra (p i out : USize) : BaseIO USize := int0 do
  poke out ((← extrasOf (← codeAttrs p))[i.toNat]?.getD 0)
@[export PyUnstable_Code_SetExtra] def codeSetExtra (p i x : USize) : BaseIO USize := int0 do
  let d ← codeAttrs p
  let fs ← freeExtra.get
  if i.toNat ≥ fs.size then badCall
  if let some e := (← rdDict d).getStr? "$extra" then
    let c ← payload (Array USize) e
    let a ← c.get
    let old := a[i.toNat]?.getD 0
    c.set ((a ++ Array.replicate (i.toNat + 1 - a.size) 0).set! i.toNat x)
    if old != 0 && fs[i.toNat]! != 0 then discard <| callC fs[i.toNat]! old
  else
    let e ← newObj extraT (.opq (← mkU ((Array.replicate (i.toNat + 1) 0).set! i.toNat x)))
    (d.ref Dict).modify (·.setStr "$extra" e)

/-- Fields of the block of a code object. -/
def fillCode (v : Value) (p : USize) : M Unit := do
  let i := (← codeOf v).info
  let ob (o : USize) (x : Value) : M Unit := do poke (p + o) (← toC x)
  let n32 (o : USize) (n : Nat) : BaseIO Unit := poke32 (p + o) n.toUInt32
  n32 code.co_flags i.flags
  n32 code.co_argcount i.npos
  n32 code.co_posonlyargcount i.nposonly
  n32 code.co_kwonlyargcount i.nkw
  n32 code.co_firstlineno i.line
  -- a block that slept still has them (`codeRest`)
  if (← peek (p + code.co_filename)) == 0 then
    ob code.co_filename (mkText i.file)
    ob code.co_name (mkText i.name)
    ob code.co_qualname (mkText i.qual)
  if (← peek (p + code.co_names)) != 0 then return
  if ← crowd.get then return
  let strs (a : Array String) : Value := .tuple (a.map mkText)
  -- CPython's bytecode is made from the source of the whole module, which takes 5 to 30 ms: not because a function goes to C, where these fields are
  -- hardly read. How many variables there are is known without it, and the names but for their order (`rawKnown`)
  let raw ← if i.raw.isSome then some <$> Bytecode.rawOf v else Bytecode.cached v
  let (vars, cells, both, frees, names) := match raw with
    | some r =>
      let count (f : Nat → Bool) := (r.locals.filter (f ·.2)).size
      (count (· &&& 32 != 0), count (· &&& 64 != 0), count fun k => k &&& 96 == 96, count (· &&& 128 != 0), r.names)
    | none => variables i
  n32 code.co_nlocals vars
  n32 code.co_ncellvars cells
  n32 code.co_nfreevars frees
  n32 code.co_nlocalsplus (vars + cells - both + frees)
  ob code.co_names (strs names)
where
  /-- How many local variables, cells, variables that are both, captured variables; names that the code uses. -/
  variables (i : CodeInfo) : Nat × Nat × Nat × Nat × Array String := Id.run do
    let mut vars : Array String := #[]
    let mut cells : Array String := #[]
    let mut both := 0
    for h : k in [0:i.slotNames.size] do
      let some n := shownSlot i.slotNames[k] | continue
      if i.caps.any (·.2 == k) then continue
      -- a variable of a comprehension is one of the function
      let mark := n != i.slotNames[k]
      let cell := i.cells.contains k
      if cell then if !cells.contains n then cells := cells.push n
      if cell && k < i.params.size then both := both + 1
      if (if cell then k < i.params.size else mark || i.flags &&& 2 != 0) then if !vars.contains n then vars := vars.push n
    return (vars.size, cells.size, both, i.caps.size, i.names.filter fun n => n != Compile.asksAdaptive && n != Compile.callsTracer)
/-- The bytecode of a code object that C code may know was made: its names have the order that the instructions count on. -/
initialize Bytecode.rawKnown.set fun v r => do
  let key ← keyOf v
  let p ← mirrorAt key
  if p == 0 then return
  let sleeps ← asleep p
  if sleeps then
    if (← peek (workAt p)) &&& codeRest == 0 then return
    -- the one of a code object that ended
    if !(← ownsSleeper (key &&& ~~~7)) then return
  let old ← peek (p + code.co_names)
  if old == 0 then return
  poke (p + code.co_names) (← toC (.tuple (r.names.map mkText)))
  if sleeps then return ← decRef? old
  -- C code may be looking at them
  lend.retire (← extraOf p) old
def freeCode (p : USize) : BaseIO Unit := do
  for o in [code.co_filename, code.co_name, code.co_qualname, code.co_names] do decRef? (← peek (p + o))

-- ============================================================
-- Frames and tracebacks
-- ============================================================

def frameNew (code globals : Value) (locals : Value) : M Frame := do
  let c ← codeOf code
  let .dict g := globals.prim | badCall
  noteGlobals globals
  let (ns, nsObj) := match locals with | .dict d => (some d, Value.unbound) | .none | .unbound => (none, .unbound) | x => (none, x)
  -- its bytecode may have more slots than the function: those of what runs
  let code ← observedIn c g
  -- a frame has no function: the variables of enclosing functions are not set
  let caps ← code.info.caps.mapM fun _ => return Value.cell (← mkU Value.unbound)
  let fr : Frame := { locals := ← mkCell (← mkLocals code.info #[] caps), globals := g, ns, nsObj, code, builtins := ← builtinsFor g globals }
  -- before it runs, its line is the first one; the code of a whole module starts before line 1
  markPos fr (if c.info.name == "<module>" && c.info.raw.isNone then packPos 0 1 0 0 else packPos c.info.line c.info.line 0 0)
  return fr
@[export PyFrame_New] def pyFrameNew (_ts code globals locals : USize) : BaseIO USize := obj do
  frameObj (← frameNew (← fromC code) (← fromC globals) (← if locals == 0 then pure .unbound else fromC locals))
/-- C code writes `f_lineno` in the block. -/
def frameLineAt : USize := 40
def lineOf (p : USize) (f : Frame) : BaseIO Nat := do
  let n := (← peek32 (p + frameLineAt)).toNat
  if n != 0 then return n
  let q ← framePos f
  return if q == 0 then f.code.info.line else posLine q
def frameC (p : USize) : M Frame := do frameOf (← fromC p)
@[export PyFrame_GetLineNumber] def frameGetLineNumber (p : USize) : BaseIO USize := leaf (0 - 1) do return (← lineOf p (← frameC p)).toUSize
@[export PyFrame_GetCode] def frameGetCode (p : USize) : BaseIO USize := obj do return (← frameC p).code.self
@[export PyFrame_GetBack] def frameGetBack (p : USize) : BaseIO USize := api 0 do
  match ← getattr (← fromC p) "f_back" with | .none => return 0 | v => toC v
@[export PyFrame_GetLocals] def frameGetLocals (p : USize) : BaseIO USize := obj do localsOf (← frameC p)
@[export PyFrame_GetGlobals] def frameGetGlobals (p : USize) : BaseIO USize := obj do let f ← frameC p; globalsOf f.globals f.builtins
@[export PyFrame_GetBuiltins] def frameGetBuiltins (p : USize) : BaseIO USize := obj do builtinsOf (← frameC p).builtins
@[export PyFrame_GetGenerator] def frameGetGenerator (p : USize) : BaseIO USize := api 0 do
  match ← frameGen (← frameC p) with | .none => return 0 | g => toC g
@[export PyFrame_GetLasti] def frameGetLasti (p : USize) : BaseIO USize := api (0 - 1) do return usz (← index (← getattr (← fromC p) "f_lasti"))
def frameVar (p : USize) (name : Value) : M Value := do
  let some n := name.prim.text? | typeError s!"name must be str, not {← typeName name}"
  let f ← frameC p
  let l ← localsOf f
  let names := f.code.info.slotNames
  if !(names.contains n) && !(match l with | .dict _ => false | _ => true) then
    if f.ns.isNone then raise "NameError" s!"variable '{n}' does not exist"
  try getitem l (mkText n) catch e => if ← isExc e "KeyError" then raise "NameError" s!"variable '{n}' does not exist" else throw e
@[export PyFrame_GetVar] def frameGetVar (p name : USize) : BaseIO USize := obj do frameVar p (← fromC name)
@[export PyFrame_GetVarString] def frameGetVarString (p name : USize) : BaseIO USize := obj do frameVar p (← utf8At name)
@[export PyFrame_FastToLocalsWithError] def frameFastToLocals (p : USize) : BaseIO USize := int0 do discard <| localsOf (← frameC p)
@[export PyFrame_FastToLocals] def frameFastToLocals0 (p : USize) : BaseIO Unit := do
  let act : M Unit := do discard <| localsOf (← frameC p)
  discard <| act.toBaseIO
/-- Variables of a frame from its dictionary `f_locals`. -/
@[export PyFrame_LocalsToFast] def frameLocalsToFast (p : USize) (clear : UInt32) : BaseIO Unit := do
  let act : M Unit := do
    let f ← frameC p
    let some (.dict d) := (← rdDict (← frameDict f)).getStr? "f_locals" | return
    let d ← rdDict d
    for h : i in [0:f.code.info.slotNames.size] do
      let some n := shownSlot f.code.info.slotNames[i] | continue
      match ← d.ask n, (← f.locals.get)[i]! with
      | some v, .cell c => (c.ref Value).set v
      | some v, _ => f.locals.modify (·.set! i v)
      | none, .cell c => if clear != 0 then (c.ref Value).set .unbound
      | none, _ => if clear != 0 then f.locals.modify (·.set! i .unbound)
  discard <| act.toBaseIO

def traceOn (e : Value) (f : Frame) (line : Nat) : M Unit := do
  if let .exc r := e.prim then
    let tb ← mkObj tracebackT (.opq (← mkU ({ frame := f, pos := packPos line line 0 0, next := (← rdExc r).tb, lasti := if (← framePos f) == 0 then some (-1) else none } : TbData)))
    modExc r ({ · with tb })
/-- Add a frame to the traceback of the current exception. -/
def traceHere (f : Frame) (line : Nat) : M Unit := do
  let some e ← getErr | return
  traceOn e f line
  setErr e
initialize addTrace.set fun e name file line => do
  traceOn e (← frameNew (← emptyCode file name line) (← mkDict .empty) .unbound) line
@[export PyTraceBack_Here] def tracebackHere (p : USize) : BaseIO USize := leaf (0 - 1) do
  let f ← frameC p
  traceHere f (← lineOf p f)
  return 0
@[export PyLean_PyTraceback_Add] def tracebackAdd (name file : USize) (line : UInt32) : BaseIO Unit := do
  let act : M Unit := do
    let old ← getErr
    try
      let c ← emptyCode (← cstr file) (← cstr name) line.toInt32.toInt
      let f ← frameNew c (← mkDict .empty) .unbound
      if let some e := old then setErr e
      traceHere f line.toNat
    catch _ => if let some e := old then setErr e
  discard <| act.toBaseIO
@[export PyTraceBack_Print] def tracebackPrint (tb file : USize) : BaseIO USize := int0 do
  if tb == 0 then return
  let t ← fromC tb
  if !isCls (typeOf t) tracebackT then badCall
  let out ← fromC file
  discard <| callMeth out "write" #[.lit "Traceback (most recent call last):\n"]
  discard <| callKw (← getattr (← importModule "traceback") "print_tb") #[t] #[("file", out)]

-- ============================================================
-- Evaluation
-- ============================================================

@[export PyEval_GetFrame] def evalGetFrame : BaseIO USize := do
  match ← frameNow with
  | some f => loan (← frameObj f)
  | none => return 0
/-- The frame of the thread, a new reference. -/
@[export PyThreadState_GetFrame] def tstateGetFrame (_ts : USize) : BaseIO USize := do
  match ← frameNow with
  | some f => toC (← frameObj f)
  | none => return 0
@[export PyEval_GetGlobals] def evalGetGlobals : BaseIO USize := do
  match ← frameNow with
  | some f => loan (← globalsOf f.globals f.builtins)
  | none => return 0
@[export PyEval_GetBuiltins] def evalGetBuiltins : BaseIO USize := do
  match ← frameNow with
  | some f => loan (← builtinsOf f.builtins)
  | none => loan (.dict builtinsD)
@[export PyEval_GetLocals] def evalGetLocals : BaseIO USize := api 0 do
  match ← frameNow with
  | some f => loan (← localsOf f)
  | none => systemError "frame does not exist"
@[export PyLean_PyEval_GetBuiltin] def evalGetBuiltin (name : USize) : BaseIO USize := obj do
  let b ← evalGetBuiltins
  try getitem (← fromC b) (← fromC name) catch e =>
    if ← isExc e "KeyError" then raise "AttributeError" (← strV (← fromC name)) else throw e

def nsOf (p : USize) : M (Option U × Value) := do
  if p == 0 then return (none, .unbound)
  match ← fromC p with
  | .dict d => return (some d, .unbound)
  | .none => return (none, .unbound)
  | v => return (none, v)
@[export PyEval_EvalCode] def evalCode (co globals locals : USize) : BaseIO USize := obj do
  if globals == 0 then systemError "PyEval_EvalCodeEx: NULL globals"
  let go ← fromC globals
  let .dict g := go.prim | systemError "PyEval_EvalCode: globals must be a dict"
  noteGlobals go
  let (ns, nsObj) ← nsOf locals
  runModule (← codeOf (← fromC co)) g ns nsObj (obj := go)
@[export PyEval_EvalCodeEx] def evalCodeEx (co globals locals args : USize) (argc : UInt32) (kws : USize) (kwc : UInt32) (defs : USize) (defc : UInt32)
    (kwdefs closure : USize) : BaseIO USize := obj do
  if globals == 0 then systemError "PyEval_EvalCodeEx: NULL globals"
  let go ← fromC globals
  let .dict g := go.prim | badCall
  noteGlobals go
  let code ← codeOf (← fromC co)
  let i := code.info
  let caps ← if closure == 0 then pure #[] else (← tupleOf closure).mapM fun c => match cell? c with | some u => pure (Value.cell u) | none => badCall
  if i.flags &&& 1 == 0 then
    let (ns, nsObj) ← nsOf locals
    return ← runModule code g ns nsObj caps go
  let mut kw := #[]
  for k in [0:kwc.toNat] do
    let q := kws + (k * 16).toUSize
    let some n := ((← fromC (← peek q)).prim).text? | typeError s!"{i.qual}() keywords must be strings"
    kw := kw.push (n, ← fromC (← peek (q + 8)))
  let kwDefaults ← if kwdefs == 0 then pure Value.none else fromC kwdefs
  if !(kwDefaults.prim matches .none | .dict _) then
    -- CPython looks there for the arguments that are missing
    for n in i.params.extract i.npos (i.npos + i.nkw) do if !(kw.any (·.1 == n)) then badCall
  let f ← mkU ({ code := ← observedIn code g, defaults := ← argArr defs defc.toNat, kwDefaults, caps, globals := g, attrs := ← mkU Dict.empty, name := i.name, qual := i.qual, builtins := ← builtinsFor g go } : FuncData)
  callKw (.func f) (← argArr args argc.toNat) kw
@[export PyEval_EvalFrameEx] def evalFrameEx (p : USize) (exc : UInt32) : BaseIO USize := obj do
  if exc != 0 then raise "NotImplementedError" "a frame cannot be resumed with an exception"
  runSeen { ← frameC p with back := ← curFrame.get, callPos := ← curPos.get }
@[export PyEval_EvalFrame] def evalFrame (p : USize) : BaseIO USize := evalFrameEx p 0

-- PEP 523: a C function evaluates the frames. It gets a block laid out as `_PyInterpreterFrame`, made for this evaluation, which
-- `_PyEval_EvalFrameDefault` takes back; the interpreter has no other. As in CPython, what the block of a call owns belongs to the evaluator until then.
abbrev Off.iframe.f_code : USize := 0
abbrev Off.iframe.f_funcobj : USize := 16
abbrev Off.iframe.f_globals : USize := 24
abbrev Off.iframe.f_builtins : USize := 32
abbrev Off.iframe.f_locals : USize := 40
abbrev Off.iframe.frame_obj : USize := 48
abbrev Off.iframe.prev_instr : USize := 56
abbrev Off.iframe.stacktop : USize := 64
abbrev Off.iframe.owner : USize := 70
abbrev Off.iframe.localsplus : USize := 72
abbrev Off.code.co_code_adaptive : USize := 192
/-- The frames that were given to C and have not run: what runs one, with the exception to raise there. -/
initialize lentFrames : Cell (Std.HashMap USize (Option Value → M Value)) ← mkCell {}
@[export PyLean_PyEval_EvalFrameDefault] def evalFrameDefault (_ts frame : USize) (exc : UInt32) : BaseIO USize := obj do
  let some run ← lentFrames.modifyGet fun m => (m[frame]?, m.erase frame)
    | raise "NotImplementedError" "_PyEval_EvalFrameDefault runs only a frame that the interpreter gave to be evaluated, and only once"
  if exc == 0 then return ← deeper (run none)
  let some e ← getErr | systemError "_PyEval_EvalFrameDefault: no exception to raise"
  deeper (run (some e))

/-- The function of a frame, or one that has its code. -/
def funcOf (e : Evaluation) : M Value := do
  if !(e.func matches .unbound) then return e.func
  let i := e.fr.code.info
  let l ← e.fr.locals.get
  let caps := i.caps.map fun (_, k) => l[k]!
  return .func (← mkU ({ code := e.fr.code, defaults := #[], caps := caps, globals := e.fr.globals, attrs := ← mkU Dict.empty, name := i.name, qual := i.qual, builtins := e.fr.builtins } : FuncData))
/-- The places in `localsplus` of what a frame has now, and the slot of each: the arguments when it begins, all variables when a generator goes on. -/
def framePlaces (e : Evaluation) : M (Nat × Array (Nat × Nat)) := do
  let i := e.fr.code.info
  let mut out := #[]
  if e.sent.isNone then
    for k in [0:i.params.size] do out := out.push (k, k)
    if let some r ← if i.raw.isSome then pure i.raw else Bytecode.cached e.fr.code.self then return (r.locals.size, out)
    let (vars, cells, both, frees, _) := fillCode.variables i
    return (vars + cells - both + frees, out)
  let raw ← Bytecode.rawOf e.fr.code.self
  for h : k in [0:raw.locals.size] do
    let (n, kind) := raw.locals[k]
    if kind &&& 16 != 0 then continue
    if let some j := i.slotNames.findIdx? (· == n) then out := out.push (k, j)
  return (raw.locals.size, out)
/-- What a slot shows to C: a cell only where CPython has made it already. -/
def slotC (e : Evaluation) (v : Value) (isCell : Bool) : BaseIO Value := do
  match v with
  | .cell u => if e.sent.isSome && isCell then return v else (u.ref Value).get
  | _ => return v
open Off.iframe in
initialize evalHook.set fun g e => do
  let fr := e.fr
  let (n, places) ← framePlaces e
  let kinds ← if e.sent.isSome then pure (← Bytecode.rawOf fr.code.self).locals else pure #[]
  let func ← funcOf e
  -- `f_lasti` of a generator; a frame that begins is before its first instruction
  let lasti ← if e.sent.isSome then lastiAt fr (← framePos fr) e.created !e.created else pure (-2)
  let f ← callocC (localsplus + (n + 1).toUSize * 8)
  if f == 0 then outOfMemory
  let put (o : USize) (v : Value) : M Unit := do poke (f + o) (← toC v)
  put f_code fr.code.self
  put f_funcobj func
  put f_globals (← globalsOf fr.globals fr.builtins)
  put f_builtins (← builtinsOf fr.builtins)
  if let some d := fr.ns then put f_locals (.dict d) else if !(fr.nsObj matches .unbound) then put f_locals fr.nsObj
    else if fr.code.info.flags &&& 1 == 0 then put f_locals (.dict fr.globals)
  poke (f + prev_instr) ((← peek (f + f_code)) + Off.code.co_code_adaptive + usz lasti)
  let slots ← fr.locals.get
  let mut given := #[]
  for (k, j) in places do
    let v ← slotC e slots[j]! ((kinds[k]?.map (·.2)).getD 0 &&& 192 != 0)
    let p ← if v matches .unbound then pure 0 else toC v
    poke (f + localsplus + k.toUSize * 8) p
    given := given.push p
  let top := localsplus + n.toUSize * 8
  match e.sent with
  | none => poke32 (f + stacktop) n.toUInt32
  | some inp =>
    poke8 (f + owner) 1
    if ← hasFrameObj fr then put frame_obj (← frameObj fr)
    -- the value sent is on the top of the stack; what the interpreter keeps under it has no place there
    put top (match inp with | .ok v => v | .error _ => .none)
    poke32 (f + stacktop) (n + 1).toUInt32
  let code ← peek (f + f_code)
  let ns ← peek (f + f_locals)
  -- the references of the block
  let drop : BaseIO Unit := do
    for o in [f_code, f_funcobj, f_locals, frame_obj] do
      decRef? (← peek (f + o))
      poke (f + o) 0
    for k in [0:n + 1] do
      decRef? (← peek (f + localsplus + k.toUSize * 8))
      poke (f + localsplus + k.toUSize * 8) 0
  -- what C has changed goes into the frame
  let takeBack : M Unit := do
    let (code', ns') := (← peek (f + f_code), ← peek (f + f_locals))
    if code' != code || ns' != ns then raise "NotImplementedError" "C code cannot give another code or namespace to a frame"
    for k in [0:n] do
      let now ← peek (f + localsplus + k.toUSize * 8)
      match places.findIdx? (·.1 == k) with
      | none => if now != 0 then raise "NotImplementedError" "C code cannot set a variable that a frame does not have yet"
      | some a =>
        if now == given[a]! then continue
        let v ← if now == 0 then pure Value.unbound else fromC now
        let j := places[a]!.2
        match (← fr.locals.get)[j]!, v with
        | .cell _, .cell _ => if e.sent.isSome then fr.locals.modify (·.set! j v) else raise "NotImplementedError" "C code cannot put a cell in the place of an argument"
        | .cell u, _ => (u.ref Value).set v
        | _, _ => fr.locals.modify (·.set! j v)
  lentFrames.modify (·.insert f fun exc => do
    let r ← takeBack.toBaseIO
    let run ← if e.sent.isSome && exc.isNone then do
        let now ← peek (f + top)
        let was := match e.sent with | some (.ok v) => v | _ => .none
        let v ← if now == 0 then pure was else fromC now
        if (← v.is was) then pure (e.go none) else raise "NotImplementedError" "C code cannot change the value sent to a generator"
      else pure (e.go exc)
    drop
    if let .error x := r then throw x
    run)
  let exc ← match e.sent with
    | some (.error x) => do setErr x; pure 1
    | _ => pure 0
  let r ← (callC g (← tstate.get) f exc).toBaseIO
  -- the block of a generator stays the interpreter's; that of a call is the evaluator's, which has cleared it if it did not have it run
  if e.sent.isSome then drop
  lentFrames.modify (·.erase f)
  decRef? (← peek (f + f_globals))
  decRef? (← peek (f + f_builtins))
  cfree f
  match r with
  | .ok r => result r (pure "the evaluator of frames")
  | .error x => throw x

@[extern c inline "({ extern size_t PyLean_PyEval_EvalFrameDefault(size_t, size_t, uint32_t); (size_t)PyLean_PyEval_EvalFrameDefault; })"] private opaque ownEval (u : Unit) : USize
/-- Is this the interpreter that runs? -/
def needRunning (interp : USize) : M Unit := do
  if interp != (← peek ((← tstate.get) + Off.ts.interp)) then raise "NotImplementedError" "the evaluation of frames of another interpreter than the one that runs"
@[export PyLean_PyInterpreterState_SetEvalFrameFunc] def setEvalFrameFunc (interp f : USize) : BaseIO Unit := do
  discard <| int0 do
    needRunning interp
    let f := if f == ownEval () then 0 else f
    frameEval.set f
    Mon.setWatching (f != 0)
@[export PyLean_PyInterpreterState_GetEvalFrameFunc] def getEvalFrameFunc (interp : USize) : BaseIO USize := leaf 0 do
  needRunning interp
  let f ← frameEval.get
  return if f == 0 then ownEval () else f
@[export PyUnstable_InterpreterFrame_GetCode] def iframeCode (f : USize) : BaseIO USize := do
  let c ← peek (f + Off.iframe.f_code)
  incRef c
  return c
/-- The offset in bytes of the last instruction, -2 before the first one. -/
def iframeAt (f : USize) : BaseIO USize := return (← peek (f + Off.iframe.prev_instr)) - (← peek (f + Off.iframe.f_code)) - Off.code.co_code_adaptive
@[export PyUnstable_InterpreterFrame_GetLasti] def iframeLasti (f : USize) : BaseIO USize := iframeAt f
@[export PyUnstable_InterpreterFrame_GetLine] def iframeLine (f : USize) : BaseIO USize := do codeAddr2Line (← peek (f + Off.iframe.f_code)) (← iframeAt f).toUInt32

@[export PyEval_MergeCompilerFlags] def mergeFlags (cf : USize) : BaseIO USize := do
  let own ← peek32 cf
  let some f ← frameNow | return if own != 0 then 1 else 0
  let fl := f.code.info.flags &&& 0x1FE0000
  poke32 cf (own ||| fl.toUInt32)
  return if own != 0 || fl != 0 then 1 else 0

@[export Py_GetRecursionLimit] def getRecursionLimit : BaseIO USize := return (← recLimit.get).toUSize
@[export Py_SetRecursionLimit] def setRecursionLimit (n : UInt32) : BaseIO Unit := recLimit.set n.toNat
/-- C code has a count of its own, in the state of the thread. -/
@[export Py_EnterRecursiveCall] def enterRecursive (whr : USize) : BaseIO USize := do
  let q := (← tstate.get) + ts.c_recursion_remaining
  let n ← peek32 q
  if n.toInt32 ≤ 0 || (← stackLow) then
    return ← leaf (0 - 1) do raise "RecursionError" s!"maximum recursion depth exceeded{← if whr == 0 then pure "" else cstr whr}"
  poke32 q (n - 1)
  return 0
/-- What the old macro of `Py_EnterRecursiveCall` calls once it has counted. -/
@[export PyLean_Py_CheckRecursiveCall] def checkCounted (t whr : USize) : BaseIO USize := do
  let q := t + ts.c_recursion_remaining
  let n ← peek32 q
  if n.toInt32 > 0 then return 0
  poke32 q (n + 1)
  leaf (0 - 1) do raise "RecursionError" s!"maximum recursion depth exceeded{← if whr == 0 then pure "" else cstr whr}"
@[export Py_LeaveRecursiveCall] def leaveRecursive : BaseIO Unit := do
  let q := (← tstate.get) + ts.c_recursion_remaining
  poke32 q ((← peek32 q) + 1)

/-- Texts returned as `const char*`, which stay. -/
initialize frameTexts : Cell (Std.HashMap String USize) ← mkCell {}
def text (s : String) : BaseIO USize := do
  if let some p := (← frameTexts.get)[s]? then return p
  let p ← cdup s
  frameTexts.modify (·.insert s p)
  return p
@[export PyEval_GetFuncName] def getFuncName (f : USize) : BaseIO USize := leaf 0 do
  match ← fromC f with
  | .meth _ (.func r) _ | .func r => text (← rdFunc r).name
  | .bi n .. | .meth _ (.bi n ..) _ => text n
  | _ => peek ((← tyOf f) + ty.tp_name)
@[export PyEval_GetFuncDesc] def getFuncDesc (f : USize) : BaseIO USize := leaf 0 do
  text (match ← fromC f with | .meth .. | .func _ | .bi .. => "()" | _ => " object")

/-- A trace or profile function of C, as one of Python. -/
def tracer (f arg : USize) : M Value := do
  if f == 0 then return .none
  let me ← mkCell Value.none
  let a ← if arg == 0 then pure Value.unbound else fromC arg
  let t ← native0 "trace" fun xs => do
    let what := ["call", "exception", "line", "return", "c_call", "c_exception", "c_return", "opcode"].findIdx (· == match xs[1]! with | .str s | .wide s => s | _ => "")
    let fr ← toC xs[0]!
    let x ← toC xs[2]!
    let s ← if arg == 0 then pure 0 else toC a
    let r ← (callC f s fr what.toUSize x).toBaseIO
    decRef fr; decRef x; decRef? s
    match r with
    | .error e => throw e
    | .ok r => if int32 (toI r) != 0 then match ← getErr with
        | some e => throw e
        | none => systemError "a trace function failed without setting an exception"
    me.get
  me.set t
  return t
def setTracer (name : String) (f arg : USize) : M Unit := do discard <| call (← getattr (← importModule "sys") name) #[← tracer f arg]
@[export PyEval_SetTrace] def evalSetTrace (f arg : USize) : BaseIO Unit := do
  discard <| int0 do
    setTracer "settrace" f arg
    traceAll.set (f != 0)
@[export PyEval_SetProfile] def evalSetProfile (f arg : USize) : BaseIO Unit := do discard <| int0 (setTracer "setprofile" f arg)
@[export PyEval_SetTraceAllThreads] def evalSetTraceAll (f arg : USize) : BaseIO Unit := do
  discard <| int0 do
    setTracer "_settraceallthreads" f arg
    traceAll.set (f != 0)
@[export PyEval_SetProfileAllThreads] def evalSetProfileAll (f arg : USize) : BaseIO Unit := do discard <| int0 (setTracer "_setprofileallthreads" f arg)

-- ============================================================
-- Functions
-- ============================================================

@[export PyCode_Optimize] def codeOptimize (code _consts _names _lines : USize) : BaseIO USize := do
  incRef code
  return code
private def stackEffect (op arg : UInt32) (jump : Option Bool) : BaseIO UInt32 := do
  let n (x : UInt32) : Int := x.toInt32.toInt
  match if n op < 0 then none else Opcode.effect op.toNat (n arg) jump with
  | some k => return (Ffi.usz k).toUInt32
  | none => return 0x7FFFFFFF
@[export PyCompile_OpcodeStackEffect] def opcodeStackEffect (op arg : UInt32) : BaseIO UInt32 := stackEffect op arg none
/-- `jump`: 0 no, 1 yes, -1 the greater of both. -/
@[export PyCompile_OpcodeStackEffectWithJump] def opcodeStackEffectJump (op arg jump : UInt32) : BaseIO UInt32 :=
  stackEffect op arg (if jump >>> 31 != 0 then none else some (jump != 0))

def newFunction (code globals : USize) (qual : USize) : M Value := do
  let f ← call funcT #[← fromC code, ← fromC globals]
  if qual != 0 then setattr f "__qualname__" (← fromC qual)
  return f
@[export PyFunction_New] def functionNew (code globals : USize) : BaseIO USize := obj (newFunction code globals 0)
@[export PyFunction_NewWithQualName] def functionNewQual (code globals qual : USize) : BaseIO USize := obj (newFunction code globals qual)
/-- Borrowed attribute of a function; NULL without an exception for `None`. -/
def functionAttr (p : USize) (tag : UInt64) (get : FuncData → M Value) : BaseIO USize := leaf 0 do
  let .func r ← fromC p | badCall
  match ← get (← rdFunc r) with
  | .none | .unbound => return 0
  | v => lend p tag v
@[export PyFunction_GetCode] def functionGetCode (p : USize) : BaseIO USize := functionAttr p 1 fun d => return d.code.self
@[export PyFunction_GetGlobals] def functionGetGlobals (p : USize) : BaseIO USize := functionAttr p 2 fun d => globalsOf d.globals d.builtins
@[export PyFunction_GetModule] def functionGetModule (p : USize) : BaseIO USize := leaf 0 do
  let v ← fromC p
  if !(v matches .func _) then badCall
  match ← getattr v "__module__" with | .unbound => return 0 | v => lend p 3 v
@[export PyFunction_GetDefaults] def functionGetDefaults (p : USize) : BaseIO USize :=
  functionAttr p 4 fun d => return d.defaultsV
@[export PyFunction_GetKwDefaults] def functionGetKwDefaults (p : USize) : BaseIO USize := functionAttr p 5 fun d => return d.kwDefaults
@[export PyFunction_GetClosure] def functionGetClosure (p : USize) : BaseIO USize := leaf 0 do
  if !((← fromC p) matches .func _) then badCall
  peek (p + func.func_closure)
@[export PyFunction_GetAnnotations] def functionGetAnnotations (p : USize) : BaseIO USize := leaf 0 do
  -- the dict takes the place of the tuple in the block too, where macros read it
  if let .func r ← fromC p then
    if (← rdFunc r).ann matches .tuple _ then
      let q ← toC (← annotationsOf r)
      let old ← peek (p + Off.func.func_annotations)
      poke (p + Off.func.func_annotations) q
      decRef? old
  return ← functionAttr p 7 fun d => return d.ann
def functionSet (p v : USize) (name what : String) (ok : Value → Bool) : BaseIO USize := int0 do
  let f ← fromC p
  if !(f matches .func _) then badCall
  let x ← if v == 0 then pure Value.none else fromC v
  if !(x matches .none) && !ok x.prim then systemError what
  setattr f name x
@[export PyFunction_SetDefaults] def functionSetDefaults (p v : USize) : BaseIO USize := functionSet p v "__defaults__" "non-tuple default args" (· matches .tuple _)
@[export PyFunction_SetKwDefaults] def functionSetKwDefaults (p v : USize) : BaseIO USize :=
  functionSet p v "__kwdefaults__" "non-dict keyword only default args" (· matches .dict _)
@[export PyFunction_SetAnnotations] def functionSetAnnotations (p v : USize) : BaseIO USize := functionSet p v "__annotations__" "non-dict annotations" (· matches .dict _)
@[export PyFunction_SetClosure] def functionSetClosure (p v : USize) : BaseIO USize := int0 do
  let .func r ← fromC p | badCall
  let caps ← match ← fromC v with
    | .none => pure #[]
    | .tuple a => a.mapM fun c => match cell? c with | some u => pure (Value.cell u) | none => badCall
    | x => systemError s!"expected tuple for closure, got '{← typeName x}'"
  if caps.size != (← rdFunc r).caps.size then raise "NotImplementedError" "the size of a closure cannot change"
  (r.ref FuncData).modify ({ · with caps })
  let old ← peek (p + func.func_closure)
  if !caps.isEmpty then incRef v
  poke (p + func.func_closure) (if caps.isEmpty then 0 else v)
  if old != 0 then lateRefs.modify (·.push old)
/-- `functionVectorcall` stands for the code of the function, as in CPython. -/
@[extern c inline "({ extern size_t PyLean_PyFunction_Vectorcall(size_t, size_t, size_t, size_t); (size_t)PyLean_PyFunction_Vectorcall; })"] private opaque ownVector (u : Unit) : USize
@[export PyFunction_SetVectorcall] def functionSetVectorcall (p f : USize) : BaseIO Unit := do
  discard <| int0 do
    let .func r ← fromC p | badCall
    (r.ref FuncData).modify fun d => { d with vector := if f == ownVector () then 0 else f }.withCode d.code
@[export PyLean_PyFunction_Vectorcall] def functionVectorcall (f args n names : USize) : BaseIO USize := obj do
  let k := (n &&& 0x7FFFFFFFFFFFFFFF).toNat
  let v ← fromC f
  let a ← argArr args k
  let kw ← fastStub.kwAfter args k names
  -- the function that took the place of the code may come here for what the code does
  if let .func r := v then
    let d ← (r.ref FuncData).get
    if d.vector != 0 then return ← deeper (callFuncS r { d with vector := 0 } a kw)
  callNamed v a kw
initialize vectorHook.set fun g f args kw => do
  let name : BaseIO String := return match ← (reprV f).toBaseIO with | .ok r => r | .error _ => "a function"
  withC f fun p => do result (← vecCall (fun v a b c d => callC v a b c d) g p args kw) name

@[export PyMethod_Function] def methodFunction (p : USize) : BaseIO USize := leaf 0 do
  match ← fromC p with | .meth _ f _ => lend p 1 (boundFn f) | _ => badCall
@[export PyMethod_Self] def methodSelf (p : USize) : BaseIO USize := leaf 0 do
  match ← fromC p with | .meth s _ _ => lend p 2 s | _ => badCall

/-- Functions of C that become methods when they are found in a class. -/
initialize instanceMethodT : Value ← mkCls "builtins" "instancemethod"
def instanceFunc (v : Value) : M Value := do
  match v with | .obj _ _ (.opq u) => if isCls (typeOf v) instanceMethodT then return ← (u.ref Value).get else badCall | _ => badCall
initialize
  let t := instanceMethodT
  if let .cls r := t then modCls r ({ · with hasGetattribute := true })
  reg t "__call__" fun a kw => do callKw (← instanceFunc a[0]!) (a.extract 1 a.size) kw
  reg t "__get__" fun a _ => do
    let f ← instanceFunc a[0]!
    return match a[1]?.getD .none with | .none => f | o => LeanPython.VM.methodOf o f
  regGet t "__func__" instanceFunc none true
  regNew t "function, /" fun c a => do
    if !(← isCallable a[0]!) then typeError "first argument must be callable"
    mkInst c a[0]!
  reg t "__getattribute__" fun a _ => do
    let some n := a[1]!.prim.text? | typeError s!"attribute name must be string, not '{← typeName a[1]!}'"
    if (← lookupMro t n).isNone then return ← getattr (← instanceFunc a[0]!) n
    match ← objAttr a[0]! n with | some v => return v | none => noAttr a[0]! n
  reg t "__eq__" fun a _ => do
    if !(isCls (typeOf a[1]!) t) then return .notImpl
    richcmp .eq (← instanceFunc a[0]!) (← instanceFunc a[1]!)
  regV t "__hash__" .none
  regGet t "__doc__" (fun v => do getattr (← instanceFunc v) "__doc__") none true
  reg t "__repr__" fun a _ => do
    let f ← instanceFunc a[0]!
    let n ← match ← getattr? f "__name__" with | some (.str s) | some (.wide s) => pure s | _ => pure "?"
    return mkText s!"<instancemethod {n} at {← addrText f}>"
@[export PyInstanceMethod_New] def instanceMethodNew (f : USize) : BaseIO USize := obj do mkInst instanceMethodT (← fromC f)
@[export PyInstanceMethod_Function] def instanceMethodFunction (p : USize) : BaseIO USize := leaf 0 do lend p 1 (← instanceFunc (← fromC p))

-- ============================================================
-- Cells and generators
-- ============================================================

def cellRef : USize := 16
@[export PyCell_New] def cellNew (v : USize) : BaseIO USize := api 0 do
  toC (cellV (.cell (← mkU (← if v == 0 then pure Value.unbound else fromC v))))
def cellOf (p : USize) : M U := do match cell? (← fromC p) with | some u => return u | none => badCall
@[export PyCell_Get] def cellGet (p : USize) : BaseIO USize := leaf 0 do
  match ← ((← cellOf p).ref Value).get with | .unbound => return 0 | v => toC v
@[export PyCell_Set] def cellSet (p v : USize) : BaseIO USize := int0 do
  let u ← cellOf p
  let x ← if v == 0 then pure .unbound else fromC v
  (u.ref Value).set x
  if v != 0 then incRef v
  let old ← peek (p + cellRef)
  poke (p + cellRef) v
  cellNote p u x
  decRef? old

def noFrameGen : BaseIO USize := obj do raise "NotImplementedError" "a generator cannot be made from a frame"
@[export PyGen_New] def genNew (_ : USize) : BaseIO USize := noFrameGen
@[export PyGen_NewWithQualName] def genNewQual (_ _ _ : USize) : BaseIO USize := noFrameGen
@[export PyCoro_New] def coroNew (_ _ _ : USize) : BaseIO USize := noFrameGen
@[export PyAsyncGen_New] def asyncGenNew (_ _ _ : USize) : BaseIO USize := noFrameGen
@[export PyGen_GetCode] def genGetCode (p : USize) : BaseIO USize := obj do
  match ← fromC p with | .gen _ r => return (← (r.ref GenState).get).frame.code.self | _ => badCall
@[export PyLean_PyGen_SetStopIterationValue] def genSetStop (v : USize) : BaseIO USize := int0 do
  setErr (← mkExc (excT "StopIteration") #[← if v == 0 then pure .none else fromC v])
/-- The value of the `StopIteration` that is set, `None` if nothing is. -/
@[export PyLean_PyGen_FetchStopIterationValue] def genFetchStop (out : USize) : BaseIO USize := do
  match ← getErr with
  | none => poke out (← toC .none); return 0
  | some e =>
    if ← matchesExc e (excT "StopIteration") then
      let act : M Value := getattr e "value"
      match ← act.toBaseIO with
      | .ok v => poke out (← toC v); return 0
      | .error e => setErr e; return 0 - 1
    setErr e
    return 0 - 1

-- ============================================================
-- Struct sequences
-- ============================================================

structure SeqDesc where
  name : String
  doc : Value
  fields : Array (String × Value)
  visible : Nat
def readDesc (d : USize) : M SeqDesc := do
  let unnamed ← peek (← symAddr "PyStructSequence_UnnamedField")
  let mut fields := #[]
  let mut q ← peek (d + 16)
  while (← peek q) != 0 do
    let n ← peek q
    -- a name that no attribute has
    fields := fields.push (← if n == unnamed then pure s!"$unnamed{fields.size}" else cstr n, ← docAt (← peek (q + 8)))
    q := q + 16
  return { name := ← cstr (← peek d), doc := ← docAt (← peek (d + 8)), fields, visible := (← peek32 (d + 24)).toNat }
def seqClass (d : USize) : M Value := do
  let s ← readDesc d
  let parts := s.name.splitOn "."
  let module := if parts.length > 1 then ".".intercalate parts.dropLast else "builtins"
  let c ← mkStructSeq module parts.getLast! (s.fields.map (·.1)).toList s.visible (s.fields.filter (·.1.startsWith "$")).size
  if let .cls r := c then modDict (← rdCls r).ns (·.setStr "__doc__" s.doc)
  for (n, doc) in s.fields do if !n.startsWith "$" then
    if let some _ := doc.text? then if let some (.desc _ u) ← lookupMro c n then (u.ref DescData).modify ({ · with doc })
  return c
@[export PyStructSequence_NewType] def structSeqNewType (d : USize) : BaseIO USize := obj (seqClass d)
/-- The type stands in memory of the caller: it gets a copy of ours, which nobody has seen. -/
@[export PyStructSequence_InitType2] def structSeqInitType (t d : USize) : BaseIO USize := int0 do
  let c ← seqClass d
  let .cls r := c | badCall
  let p ← typeC c
  memcpy t p typeSize
  mirrorSet r.raw t
@[export PyStructSequence_InitType] def structSeqInitType0 (t d : USize) : BaseIO Unit := do discard <| structSeqInitType t d
def seqFields (c : Value) : M (Nat × Nat) := do
  let get (n : String) : M Nat := do match ← getattr c n with | .int n => return n.toNat | _ => typeError s!"Missed attribute '{n}' of type {← clsName c}"
  return (← get "n_sequence_fields", ← get "n_fields")
/-- The items that the tuple hides stand after the others in a block that C fills. -/
@[export PyStructSequence_New] def structSeqNew (t : USize) : BaseIO USize := leaf 0 do
  let (visible, all) ← seqFields (← clsOf t)
  let p ← newBlock t (tuple.ob_item + all.toUSize * 8)
  poke (p + var.ob_size) visible.toUSize
  return p
@[export PyStructSequence_SetItem] def structSeqSetItem (p i v : USize) : BaseIO Unit := do
  let q := p + tuple.ob_item + i * 8
  let old ← peek q
  poke q v
  decRef? old
@[export PyStructSequence_GetItem] def structSeqGetItem (p i : USize) : BaseIO USize := do
  if (← peek (wordAt p)) == 0 || i < (← peek (p + var.ob_size)) then return ← peek (p + tuple.ob_item + i * 8)  -- read anyway: `p` is a tuple
  leaf 0 do
    let .obj _ d _ ← fromC p | badCall
    let n := (← peek (p + var.ob_size)).toNat
    lend p i.toUInt64 ((← rdDict d).slots[i.toNat - n]?.getD .none)

initialize
  let old ← readMore.get
  readMore.set fun c p v => do
    let v ← old c p v
    match v with
    | .obj _ d (.tuple a) =>
      let .int n := (← lookupMro c "n_fields").getD .none | return v
      let mut hidden := #[]
      for i in [a.size:n.toNat] do
        let q ← peek (p + tuple.ob_item + i.toUSize * 8)
        hidden := hidden.push (← if q == 0 then pure Value.none else fromC q)
      if hidden.size > 0 then modDict d fun d => { d with slots := hidden }
      return v
    | _ => return v

-- ============================================================
-- Blocks
-- ============================================================

def fillRuntime (v : Value) (p : USize) : M Unit := do
  let ob (o : USize) (x : Value) : M Unit := do if !(x matches .none | .unbound) then poke (p + o) (← toC x)
  -- a block that slept still has its texts (`funcRest`), which may be others now
  let text (o : USize) (s : String) : M Unit := do
    let old ← peek (p + o)
    if old != 0 then
      if let some t := (← getV (← peek (wordAt old))).text? then if t == s then return
      decRef? old
    poke (p + o) (← toC (mkText s))
  match v with
  | .func r =>
    let d ← rdFunc r
    ob func.func_globals (← globalsOf d.globals d.builtins)
    ob func.func_builtins (← builtinsOf d.builtins)
    text func.func_name d.name
    text func.func_qualname d.qual
    ob func.func_code d.code.self
    if !(d.defaultsV matches .none) then ob func.func_defaults d.defaultsV
    ob func.func_kwdefaults d.kwDefaults
    if !d.caps.isEmpty then ob func.func_closure (.tuple (d.caps.map cellV))
    match ← (if d.module matches .unbound then do pure (((← rdDict d.globals).getStr? "__name__").getD .none) else pure d.module) with
    | .str s | .wide s => text func.func_module s
    | m =>
      let old ← peek (p + func.func_module)
      poke (p + func.func_module) 0
      decRef? old
      ob func.func_module m
    ob func.func_annotations d.ann
  | .obj c _ (.opq u) =>
    if isCls c codeT then fillCode v p
    -- `PyInstanceMethod_GET_FUNCTION` reads it (pybind11, for each method that it adds to those of the same name)
    else if isCls c instanceMethodT then poke (p + Off.meth.im_func) (← toC (← (u.ref Value).get))
    else if isCls c cellT then
      let x ← (u.ref Value).get
      if !(x matches .unbound) then poke (p + cellRef) (← toC x)
      cellNote p u x
      lendCell p
  | _ => pure ()
def freeRuntime (v : Value) (p : USize) : BaseIO Unit := do
  match v with
  | .func _ =>
    for o in [func.func_globals, func.func_builtins, func.func_name, func.func_qualname, func.func_code, func.func_defaults, func.func_kwdefaults, func.func_closure,
        func.func_module, func.func_annotations] do
      decRef? (← peek (p + o))
  | .obj c _ (.opq _) =>
    if isCls c codeT then freeCode p
    else if isCls c instanceMethodT then decRef? (← peek (p + Off.meth.im_func))
    else if isCls c cellT then
      forgetCell p
      dropWord (← peek (cellSeen p))
      decRef? (← peek (p + cellRef))
  | _ => pure ()
initialize
  for kind in [0, 2] do moreFill.also kind fun v _ p => do
    ignoring "Exception ignored in the block of: " v (fillRuntime v p)
  for kind in [0, 2] do moreFree.also kind freeRuntime
  moreRest.set fun v p => do
    match v with
    | .func _ =>
      -- its module stays when it is a text, which holds nothing
      let m ← peek (p + func.func_module)
      let keep ← if m == 0 then pure true else pure ((← getV (← peek (wordAt m))) matches .str _ | .wide _)
      for o in [func.func_globals, func.func_builtins, func.func_code, func.func_defaults, func.func_kwdefaults, func.func_closure, func.func_annotations] ++
          (if keep then [] else [func.func_module]) do
        let q ← peek (p + o)
        poke (p + o) 0
        decRef? q
      return funcRest
    | .obj c _ (.opq _) => return if isCls c codeT then codeRest else 0
    | _ => return 0

initialize nativeCall.set fun f args kw => do
  let name : BaseIO String := return match ← (reprV f).toBaseIO with | .ok r => r | .error _ => "a function"
  if let .cls r := f then
    let t ← mirrorGet r.raw
    let v ← if t == 0 then pure 0 else peek (t + ty.tp_vectorcall)
    if v == 0 then
      -- a type of C from its call to its end: one crossing for `tp_new` and `tp_init`
      if t == 0 then return none
      if !(← callsC t) then return none
      let k ← if kw.isEmpty then pure 0 else toC (← mkDict (← dictOfKw kw))
      let o ← (withTuple args 0 fun a => inC (typeCall t a k)).toBaseIO
      decRef? k
      match o with
      | .ok o => return some (← result o name)
      | .error e => throw e
    return some (← withC f fun p => do result (← vecCall (fun v a b c d => callC v a b c d) v p args kw) name)
  let p ← nativeOf f
  if p == 0 then return none
  let t ← tyOf p
  let v ← vectorOf p
  if v != 0 then return some (← withC f fun p => do result (← vecCall (fun v a b c d => callC v a b c d) v p args kw) name)
  let g ← peek (t + ty.tp_call)
  if g == 0 || g == (← genericStubs.get).getD "tp_call" 0 then return none
  return some (← result (← callV g #[f, .tuple args, ← packKw kw]) name)

underscored frameNames "_Py_CheckRecursiveCall _PyTraceback_Add _PyEval_GetBuiltin _PyEval_EvalFrameDefault _PyInterpreterState_SetEvalFrameFunc _PyInterpreterState_GetEvalFrameFunc _PyFunction_Vectorcall _PyGen_SetStopIterationValue _PyGen_FetchStopIterationValue"

end LeanPython.VM.Capi
