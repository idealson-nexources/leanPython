/- The part of `_testinternalcapi` that gives access to the stages of the compiler. -/
import LeanPython.VM.Ffi
import LeanPython.VM.Bytecode.CodeType
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM.Bytecode

partial def constOf (v : Value) : M K := do
  match v with
  | .none => return .none_
  | .ellipsis => return .ellipsis
  | .bool b => return .bool b
  | .int n => return .int n
  | .float x => return .float (rawBits x)
  | .complex x y => return .complex (rawBits x) (rawBits y)
  | .str s => return .str s
  | .bytes b => return .bytes b
  | .tuple xs => return .tuple (← xs.toList.mapM constOf)
  | _ => raise "NotImplementedError" s!"constant of type {← typeName v}"

/-- Instructions given as 6-tuples, whose jumps hold the number of an instruction. -/
def readInstrs (v : Value) : M (Array Instr × Array Int) := do
  let .list r := v.prim | typeError "expected a list"
  let mut out := #[]
  let mut labels := #[]
  let xs ← rdList r
  for x in xs do
    let .tuple t := x.prim | valueError "expected a 6-tuple"
    if t.size != 6 then valueError "expected a 6-tuple"
    let n (i : Nat) : M Int := index t[i]!
    let o := (← n 0).toNat
    let a ← if hasArg o || hasTarget o then n 1 else pure 0
    let mut a := a.toNat
    if hasTarget o then
      if a ≥ xs.size then valueError "label out of range"
      labels := labels.push (a : Int)
      a := labels.size - 1
    out := out.push { op := o, arg := a, loc := { l := ← n 2, el := ← n 3, c := ← n 4, ec := ← n 5 } }
  return (out, labels)
def showInstr (o a : Nat) (l : Loc) : Value := .tuple #[.int o, .int a, .int l.l, .int l.el, .int l.c, .int l.ec]

def numbered (a : Array String) : BaseIO Value := do
  let mut d := Dict.empty
  for h : i in [0:a.size] do d := d.setStr a[i] (.int i)
  return .dict (← mkU d)

/-- `_Py_EncodeLocaleEx` and `_Py_DecodeLocaleEx`: conversion of names given to the system. -/
def localeEx (decode : Bool) (a : Array Value) : M Value := do
  let what := if decode then "decode" else "encode"
  let errors ← match dUnb a[2]! .none with
    | .none => pure "strict"
    | v => match v.prim with | .str s | .wide s => pure s | _ => typeError s!"{what}_locale_ex() argument 3 must be str, not {← typeName v}"
  if !["strict", "surrogateescape", "surrogatepass"].contains errors then valueError "unsupported error handler"
  let enc ← call (← getattr (.module sysD) "getfilesystemencoding") #[]
  try callMeth a[0]! what #[enc, mkText errors]
  catch e =>
    if !(← isExc e "UnicodeError") then throw e
    raise "RuntimeError" s!"{what} error: pos={← strV (← getattr e "start")}, reason={if decode then "decoding" else "encoding"} error"

/-- Calls that any thread of an interpreter may make, as those of `_PyEval_AddPendingCall`: its number and the function. -/
initialize waiting : Cell (Array (Nat × M Unit)) ← mkCell #[]
/-- Put a call, if there is room. -/
def addCall (interp : Nat) (f : M Unit) : BaseIO Bool := do
  if ((← waiting.get).filter (·.1 == interp)).size ≥ 31 then return false
  waiting.modify (·.push (interp, f))
  alert
  return true
/-- Functions of `_testinternalcapi` that need the C API. -/
initialize moreTests : Cell (M (List (String × Value))) ← mkCell (pure [])
initialize waitingBusy : Cell Bool ← mkCell false
initialize attendHook.modify fun old => do
  old
  let me := (← curInterp.get).id
  let n := ((← waiting.get).filter (·.1 == me)).size
  if n == 0 then
    if (← waiting.get).size > 0 then alert
  else if !(← waitingBusy.get) then
    waitingBusy.set true
    try
      -- one that is put again is for another thread
      for _ in [0:n] do
        let some i := (← waiting.get).findIdx? (·.1 == me) | break
        let f := (← waiting.get)[i]!.2
        waiting.modify fun q => q.extract 0 i ++ q.extract (i + 1) q.size
        f
    finally
      waitingBusy.set false
      if (← waiting.get).size > 0 then alert

/-- `_PyCompile_CodeGen`: what the code generator makes of a tree, before any optimization, and what it knows of the unit. -/
def codegen (ast optimize mode_ : Value) : M Value := do
  let mode := match mode_ with | .int 1 => SrcMode.eval | .int 2 => .single | _ => .exec
  let some (tree, _) ← (← unAstHook.get) ast mode | typeError "expected an AST"
  match ← (Gen.topUnit tree { optimize := (← index optimize).toNat, interactive := mode == .single }).toBaseIO with
  | .error e => raise "SystemError" e
  | .ok u =>
    let mut consts := Dict.empty
    let pool ← mkCell {}
    let mut n := 0
    for k in u.consts do
      let v ← match k with
        | .code _ => raise "NotImplementedError" "code objects that are not optimized"
        | .bool b => pure (.tuple #[boolT, .bool b])
        | .bytes b => pure (.tuple #[bytesT, .bytes b])
        | .none_ | .ellipsis | .int _ | .str _ => constant pool #[] k
        | k => do let v ← constant pool #[] k; pure (.tuple #[typeOf v, v])
      consts ← dictSet consts v (.int n)
      n := n + 1
    let is_ := u.ins.map fun x => showInstr x.op (if hasTarget x.op then u.labels[x.arg]!.toNat else x.arg) x.loc
    -- a module has no qualified name there
    let md := Dict.ofStrs [("name", mkText u.name), ("consts", .dict (← mkU consts)), ("names", ← numbered u.names.arr),
      ("varnames", ← numbered u.vars.arr), ("cellvars", ← numbered u.cells.arr), ("freevars", ← numbered u.frees.arr),
      ("argcount", .int u.argc), ("posonlyargcount", .int u.posonly), ("kwonlyargcount", .int u.kwonly)]
    return .tuple #[← mkList is_, .dict (← mkU md)]
/-- `_PyCompile_OptimizeCfg`. -/
def optimizeCfg (instrs consts nlocals : Value) : M Value := do
  let (is_, labels) ← readInstrs instrs
  let .list cr := consts.prim | typeError "expected a list"
  let ks ← (← rdList cr).mapM constOf
  let go : Flow.FM (Array K × Array Value) := do
    Flow.ofInstrs is_ labels
    let ks ← Flow.optimizeUnit ks (match nlocals with | .int n => n.toNat | _ => 0) 0 1
    let order ← Flow.order
    let mut at_ : Std.HashMap Nat Nat := {}
    let mut n := 0
    for i in order do
      at_ := at_.insert i n
      n := n + (← Flow.bb i).ins.size
    let mut out := #[]
    for i in order do
      for x in (← Flow.bb i).ins do out := out.push (showInstr x.op (if hasTarget x.op then at_.getD x.target 0 else x.arg) x.loc)
    return (ks, out)
  match go.run {} with
  | .error e _ => valueError e
  | .ok (ks, out) _ =>
    (cr.ref (Array Value)).set (← ks.mapM (constant (← mkCell {}) #[]))
    mkList out
/-- `_PyCompile_Assemble`, from a dict with what `_PyCompile_CodeUnitMetadata` has. -/
def assembleCode (file instrs metadata : Value) : M Value := do
  let (is_, labels) ← readInstrs instrs
  let get (n : String) : M Value := getitem metadata (mkText n)
  let str (v : Value) : M String := do match v.prim with | .str s | .wide s => return s | _ => typeError "expected a string"
  -- the keys, in the order of the numbers that they have there
  let keys (n : String) : M (Array Value) := do
    let .dict r := (← get n).prim | typeError "expected a dict"
    let its ← (← rdDict r).items.mapM fun (k, v) => do return (k, ← index v)
    return (its.qsort fun a b => a.2 < b.2).map (·.1)
  let names (n : String) : M Names := do
    let mut t : Names := {}
    for x in ← keys n do t := (t.add (← str x)).2
    return t
  let num (n : String) : M Nat := do return (← index (← get n)).toNat
  let mut hidden := {}
  for x in ← toArr (← get "fasthidden") do hidden := hidden.insert (← str x) true
  -- a tuple is there for what cannot be a key as it is: its second item is the constant
  let consts ← (← keys "consts").mapM fun k => match k with | .tuple #[_, v] => constOf v | k => constOf k
  let m : Meta := {
    name := ← str (← get "name"), qual := ← str (← get "qualname"), argc := ← num "argcount", posonly := ← num "posonlyargcount"
    kwonly := ← num "kwonlyargcount", flags := 0, first := ← num "firstlineno", vars := ← names "varnames", cells := ← names "cellvars"
    frees := ← names "freevars", hidden := hidden, names := (← names "names").arr, consts := consts, nparams := 0 }
  match assemble m is_ labels true with
  | .error e => valueError e
  | .ok c =>
    let r : Raw := { code := c.code, lines := c.lines, excs := c.excs, consts := ← c.consts.mapM (constant (← mkCell {}) #[]), names := c.names, stack := c.stack, locals := c.locals }
    build { name := c.name, qual := c.qual, file := ← str file, line := c.first, npos := c.argc, nposonly := c.posonly, nkw := c.kwonly, flags := c.flags } r none

initialize
  defMod "_testinternalcapi" do return (← (← moreTests.get)) ++ [
    ← fnS "_testinternalcapi" "EncodeLocaleEx" "text, current_locale=0, errors=, /" (localeEx false),
    ← fnS "_testinternalcapi" "DecodeLocaleEx" "data, current_locale=0, errors=, /" (localeEx true),
    ← fnS "_testinternalcapi" "normalize_path" "filename, /" fun a => do callMeth (← (← importHook.get) "posix") "_path_normpath" a,
    ← fnS "_testinternalcapi" "gh_119213_getargs" "spam=None" fun a => do return a[0]!,
    ("SIZEOF_PYGC_HEAD", .int 16),
    ← fnS "_testinternalcapi" "get_recursion_depth" "" fun _ => do
        let mut n := 0
        let mut f ← curFrame.get
        repeat
          let some g := f | break
          n := n + 1
          f := g.back
        return .int n,
    ← fnS "_testinternalcapi" "write_perf_map_entry" "code_addr, code_size, entry_name, /" fun a => do
        let some n := a[2]!.prim.text? | typeError "entry_name must be str"
        let r ← Ffi.c "PyUnstable_WritePerfMapEntry" #[.i (← index a[0]!), .i (← index a[1]!), .b (n.toUTF8.push 0)]
        return .int (Ffi.int32 r),
    ← fnS "_testinternalcapi" "perf_map_state_teardown" "" fun _ => do
        discard <| Ffi.c "PyUnstable_PerfMapState_Fini"
        return .none,
    ← fnS "_testinternalcapi" "get_interp_settings" "interpid=-1, /" fun a => do
        let id ← if a[0]! matches .unbound then pure (-1) else index a[0]!
        let me ← curInterp.get
        let i ← if id < 0 || id == me.id then pure me else if id == 0 then pure {} else raise "NotImplementedError" s!"{id}"
        return .dict (← mkU (Dict.ofStrs [("feature_flags", .int i.flags), ("own_gil", .bool i.ownGil)])),
    ← fnS "_testinternalcapi" "pending_threadfunc" "callable, /, *, ensure_added=False" fun a => do
        repeat
          if ← addCall (← curInterp.get).id (do discard <| call a[0]! #[]) then return .bool true
          if !(← truthy a[1]!) then return .bool false
          curPos.set (← curPos.get)
          (← attendHook.get)
        return .bool false,
    ← fnS "_testinternalcapi" "iframe_getcode" "frame, /" fun a => do return (← frameOf a[0]!).code.self,
    ← fnS "_testinternalcapi" "iframe_getlasti" "frame, /" fun a => do discard <| frameOf a[0]!; getattr a[0]! "f_lasti",
    ← fnS "_testinternalcapi" "iframe_getline" "frame, /" fun a => do discard <| frameOf a[0]!; getattr a[0]! "f_lineno",
    ← fnS "_testinternalcapi" "compiler_codegen" "ast, filename, optimize, compile_mode=0" fun a => do codegen a[0]! a[2]! a[3]!,
    ← fnS "_testinternalcapi" "optimize_cfg" "instructions, consts, nlocals" fun a => do optimizeCfg a[0]! a[1]! a[2]!,
    ← fnS "_testinternalcapi" "assemble_code_object" "filename, instructions, metadata" fun a => do assembleCode a[0]! a[1]! a[2]!]

end LeanPython.VM.Bytecode
