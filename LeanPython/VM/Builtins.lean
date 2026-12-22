/- Built-in functions, `print`, dynamic evaluation and traceback text. -/
import LeanPython.VM.Types
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

/-- `sys.stdout` as created at start-up; `print` bypasses it while it is still in place. -/
initialize stdoutObj : Cell Value ← mkCell .none

def writeOut (s : String) : M Unit := do
  if (← capture.get).isSome then capture.modify (·.map (·.push s))
  else io do (← IO.getStdout).putStr s
def writeErr (s : String) : M Unit := io do (← IO.getStderr).putStr s

def pyPrint (a : Array Value) (kw : Kw) : M Value := do
  let txt (n d : String) : M String := do
    match (kw.find n).getD .none with
    | .none => return d
    | v => strArg v n
  for (k, _) in kw do
    if !["sep", "end", "file", "flush"].contains k then typeError s!"print() got an unexpected keyword argument '{k}'"
  let sep ← txt "sep" " "
  let mut s := ""
  for h : i in [0:a.size] do
    if i > 0 then s := s ++ sep
    s := s ++ (← strV a[i])
  s := s ++ (← txt "end" "\n")
  let file ← match (kw.find "file").getD .none with
    | .none => match (← rdDict sysModules).getStr? "sys" with
      | some (.module d) => pure (((← rdDict d).getStr? "stdout").getD .none)
      | _ => pure .none
    | f => pure f
  if (file matches .none) || file.is (← stdoutObj.get) then writeOut s
  else discard <| callMeth file "write" #[.str s]
  return .none

def isCallable (v : Value) : M Bool := do
  match v with
  | .func _ | .bi .. | .meth .. | .cls _ | .staticm _ => return true
  | .obj c _ _ => return (← lookupMro c "__call__").any fun f => !(f matches .none)
  | _ => return false

/-- `sum`, with the compensated float summation of Python 3.12. -/
def pySum (xs : Array Value) (start : Value) : M Value := do
  let mut acc := start
  let mut i := 0
  while i < xs.size do
    match acc, xs[i]! with
    | .int a, .int b => acc := .int (a + b); i := i + 1
    | .float _, _ => break
    | a, b => acc ← binop .add a b; i := i + 1
  if let .float f0 := acc then
    let mut f := f0
    let mut c := 0.0
    while i < xs.size do
      match xs[i]! with
      | .float x =>
        let t := f + x
        c := c + (if f.abs ≥ x.abs then (f - t) + x else (x - t) + f)
        f := t
        i := i + 1
      | .int n => f := f + intToFloat n; i := i + 1
      | _ => break
    acc := .float (if c != 0 && c.isFinite then f + c else f)
    while i < xs.size do
      acc ← binop .add acc xs[i]!
      i := i + 1
  return acc

def minMax (name : String) (op : CmpOp) (a : Array Value) (kw : Kw) : M Value := do
  let xs ← match a.size with
    | 0 => typeError s!"{name} expected at least 1 argument, got 0"
    | 1 => toArr a[0]!
    | _ => pure a
  let key := (kw.find "key").getD .none
  if xs.isEmpty then
    match kw.find "default" with
    | some d => return d
    | none => valueError s!"{name}() iterable argument is empty"
  let k (v : Value) : M Value := if key matches .none then return v else call key #[v]
  let mut best := xs[0]!
  let mut bk ← k best
  for h : i in [1:xs.size] do
    let y ← k xs[i]
    if ← truthy (← compareOp op y bk) then
      best := xs[i]
      bk := y
  return best

/-- Current local variables as a dict. -/
def localsOf (fr : Frame) : M Value := do
  match fr.ns with
  | some ns => return .dict ns
  | none =>
    if fr.names.isEmpty then return .dict fr.globals
    let mut d := Dict.empty
    for h : i in [0:fr.names.size] do
      let n := fr.names[i]
      if !(n.startsWith "$" || n.startsWith ".") && i < (← fr.locals.get).size then
        match ← rawLoc fr i with
        | .unbound => pure ()
        | v => d := d.setStr n v
    mkDict d

def dynEnv (a : Array Value) (kw : Kw) : M (U × Option U) := do
  let some fr ← curFrame.get | raise "RuntimeError" "no frame"
  let toD (v : Value) (n : String) : M U := do
    match v.prim with | .dict r => return r | _ => typeError s!"{n} must be a dict, not {← typeName v}"
  match argOr a kw 1 "globals" .none, argOr a kw 2 "locals" .none with
  | .none, .none => match ← localsOf fr with
    | .dict l => return (fr.globals, if l.addr == fr.globals.addr then none else some l)
    | _ => return (fr.globals, none)
  | .none, l => return (fr.globals, some (← toD l "locals"))
  | g, l => do
    let g ← toD g "globals"
    if ((← rdDict g).getStr? "__builtins__").isNone then modDict g (·.setStr "__builtins__" (.module builtinsD))
    let l ← if l matches .none then pure none else some <$> toD l "locals"
    return (g, l.filter fun l => l.addr != g.addr)

def srcOf (v : Value) : M (String × String) := do
  match v with
  | .obj .. => return (← strArg (← getattr v "co_code") "source", ← strArg (← getattr v "co_filename") "file")
  | _ => match ← bytesOf? v with
    | some b => return (← decodeB b "utf-8" "strict", "<string>")
    | none => return (← strArg v "source", "<string>")

def pyEval (a : Array Value) (kw : Kw) : M Value := do
  let (src, file) ← srcOf a[0]!
  let (g, l) ← dynEnv a kw
  let src := (stripBy isSpace src) ++ "\n"
  let code ← match ← parseAst src file with
    | [.expr e sp] => match Compile.module [.assign [.name "%eval" sp] e sp] file true with
      | .ok c => pure c
      | .error m => compileError m src file
    | _ => syntaxError "invalid syntax" 1 0 src file
  -- the result lands in a scratch namespace layered over the locals
  let ns ← mkU (← match l with | some l => rdDict l | none => pure Dict.empty)
  runModule code g (some ns)
  let r := ((← rdDict ns).getStr? "%eval").getD .none
  for (k, v) in (← rdDict ns).items do
    if let .str n := k then if n != "%eval" then modDict (l.getD g) (·.setStr n v)
  return r

def codeMode (v : Value) : BaseIO String := do
  let .obj _ d _ := v | return ""
  return match (← rdDict d).getStr? "co_mode" with | some (.str m) => m | _ => ""

def pyExec (a : Array Value) (kw : Kw) : M Value := do
  let (src, file) ← srcOf a[0]!
  let (g, l) ← dynEnv a kw
  if (← codeMode a[0]!) == "single" then
    -- an interactive statement: expressions show their value
    let ss := (← parseAst src file).map fun s => match s with
      | .expr e sp => .expr (.call (.name "__show__" sp) [e] [] sp) sp
      | s => s
    match Compile.module ss file l.isSome with
    | .ok c => runModule c g l
    | .error m => compileError m src file
    return .none
  runModule (← parseCode src file l.isSome) g l
  return .none

def intPrefix (n : Int) (b : Nat) (p : String) : String := (if n < 0 then "-" else "") ++ p ++ natBase n.natAbs b

/-- Lines of `traceback.format_exception`. -/
partial def formatExc (e : Value) : M String := do
  let attr (n : String) : M Value := return (← tryAttr e n).getD .none
  let mut s := ""
  let cause ← attr "__cause__"
  if !(cause matches .none) then
    s := s ++ (← formatExc cause) ++ "\nThe above exception was the direct cause of the following exception:\n\n"
  else
    let ctx ← attr "__context__"
    if !(ctx matches .none) && !(← truthy (← attr "__suppress_context__")) then
      s := s ++ (← formatExc ctx) ++ "\nDuring handling of the above exception, another exception occurred:\n\n"
  if let some (.tuple fs) ← tryAttr (← attr "__traceback__") "frames" then
    unless fs.isEmpty do s := s ++ "Traceback (most recent call last):\n"
    s := s ++ (← frameText (← fs.filterMapM fun f => do match f with
      | .tuple #[.str f, .int l, .str n] => return some (f, l.toNat, n)
      | _ => return none))
  if ← isExc e "SyntaxError" then
    if let (.str f, .int l) := (← attr "filename", ← attr "lineno") then
      s := s ++ s!"  File \"{f}\", line {l}\n"
      if let .str t ← attr "text" then
        let body := stripBy isSpace t
        let lead := (t.toList.takeWhile (· == ' ')).length
        if !body.isEmpty then
          let off := match ← attr "offset" with | .int o => o.toNat - 1 - lead | _ => 0
          s := s ++ "    " ++ body ++ "\n    " ++ String.ofList (List.replicate off ' ') ++ "^\n"
      let c ← getattr (typeOf e) "__qualname__"
      return s ++ (← strV c) ++ ": " ++ (← strV (← attr "msg")) ++ "\n"
  return s ++ (← headline e) ++ "\n"
where
  frameText (fs : Array (String × Nat × String)) : M String := do
    let mut s := ""
    let mut prev := ("", 0, "")
    let mut same := 0
    let more (n : Nat) := if n > 3 then s!"  [Previous line repeated {n - 3} more time{if n > 4 then "s" else ""}]\n" else ""
    for (f, l, n) in fs do
      if prev == (f, l, n) then
        same := same + 1
      else
        s := s ++ more same
        prev := (f, l, n)
        same := 1
      if same > 3 then continue
      s := s ++ s!"  File \"{f}\", line {l}, in {if n.isEmpty then "<module>" else n}\n"
      if ← isFile f then
        if let some t := ((← io (IO.FS.lines f))[l - 1]?) then
          let t := stripBy isSpace t
          if !t.isEmpty then s := s ++ "    " ++ t ++ "\n"
    return s ++ more same
  headline (e : Value) : M String := do
    let c := typeOf e
    let n ← match ← getattr? c "__module__", ← getattr c "__qualname__" with
      | some (.str m), .str q => pure (if m == "builtins" || m == "__main__" then q else m ++ "." ++ q)
      | _, _ => clsName c
    let m ← try strV e catch _ => pure "<exception str() failed>"
    let mut s := if m.isEmpty then n else n ++ ": " ++ m
    if let some ns ← tryAttr e "__notes__" then
      for x in ← toArr ns do s := s ++ "\n" ++ (← strV x)
    return s

def initBuiltins : BaseIO Unit := do
  let ty (v : Value) := do modDict builtinsD (·.setStr (← clsName v) v)
  for t in [objectT, typeT, intT, boolT, floatT, complexT, strT, bytesT, bytearrayT, mviewT, tupleT, listT, dictT, setT, fsetT,
      sliceT, rangeT, propT, staticT, classmT, superT, mapT, filterT, zipT, enumT, reversedT, baseExcT] do ty t
  for (n, _) in excTree do
    unless n == "BaseExceptionGroup" do ty (excT n)
  for (n, v) in [("EnvironmentError", excT "OSError"), ("IOError", excT "OSError"), ("NotImplemented", .notImpl), ("Ellipsis", .ellipsis),
      ("__debug__", .bool true), ("__name__", .str "builtins")] do
    modDict builtinsD (·.setStr n v)
  let b (n : String) (lo hi : Nat) (f : Array Value → M Value) := builtin n fun a kw => do
    if !kw.isEmpty then typeError s!"{n}() takes no keyword arguments"
    if a.size < lo || a.size > hi then
      if lo == hi then typeError s!"{n}() takes exactly {if lo == 1 then "one argument" else s!"{lo} arguments"} ({a.size} given)"
      arity n a lo hi
    f a
  builtin "print" pyPrint
  b "len" 1 1 fun a => return .int (← pyLen a[0]!)
  b "repr" 1 1 fun a => return .str (← reprV a[0]!)
  b "ascii" 1 1 fun a => return .str (← asciiV a[0]!)
  b "abs" 1 1 fun a => do
    match a[0]! with
    | .int n => return .int n.natAbs
    | v => match ← special v "__abs__" with
      | some f => call f #[v]
      | none => typeError s!"bad operand type for abs(): '{← typeName v}'"
  builtin "round" fun a kw => pyRound (argOr a kw 0 "number" .none) (argOr a kw 1 "ndigits" .none)
  b "divmod" 2 2 fun a => do
    -- the reflected method of a subclass goes first
    if (← isSubclassRaw (typeOf a[1]!) (typeOf a[0]!)) && !(← isSubclassRaw (typeOf a[0]!) (typeOf a[1]!)) then
      if let some f ← special a[1]! "__rdivmod__" then
        match ← call f #[a[1]!, a[0]!] with
        | .notImpl => pure ()
        | r => return r
    if let some f ← special a[0]! "__divmod__" then
      match ← call f a with
      | .notImpl => pure ()
      | r => return r
    if let some f ← special a[1]! "__rdivmod__" then
      match ← call f #[a[1]!, a[0]!] with
      | .notImpl => pure ()
      | r => return r
    return .tuple #[← binop .floorDiv a[0]! a[1]!, ← binop .mod a[0]! a[1]!]
  builtin "pow" fun a kw => do
    let x := argOr a kw 0 "base" .none
    let y := argOr a kw 1 "exp" .none
    match argOr a kw 2 "mod" .none with
    | .none => binop .pow x y
    | m => match ← special x "__pow__" with
      | some f => call f #[x, y, m]
      | none => typeError "unsupported operand type(s) for pow()"
  builtin "sum" fun a kw => do pySum (← toArr a[0]!) (argOr a kw 1 "start" (.int 0))
  builtin "min" (minMax "min" .lt)
  builtin "max" (minMax "max" .gt)
  builtin "sorted" fun a kw => do
    if a.size != 1 then typeError s!"sorted expected 1 argument, got {a.size}"
    mkList (← sortV (← toArr a[0]!) ((kw.find "key").getD .none) (← truthy ((kw.find "reverse").getD (.bool false))))
  b "any" 1 1 fun a => do
    let r ← mkCell false
    forEach a[0]! fun x => do if ← truthy x then r.set true; return false else return true
    return .bool (← r.get)
  b "all" 1 1 fun a => do
    let r ← mkCell true
    forEach a[0]! fun x => do if ← truthy x then return true else r.set false; return false
    return .bool (← r.get)
  b "iter" 1 2 fun a => if a.size == 2 then mkIter "callable_iterator" (.call a[0]! a[1]!) else getIter a[0]!
  b "next" 1 2 fun a => do
    match a[0]! with
    | v@(.obj ..) =>
      let some f ← special v "__next__" | typeError s!"'{← typeName v}' object is not an iterator"
      if a.size == 1 then call f #[v] else
        try call f #[v] catch e => if ← isExc e "StopIteration" then return a[1]! else throw e
    | v => match ← next? v with
      | some x => return x
      | none => if a.size == 2 then return a[1]! else stopIter (← genRet v)
  b "__async_iter__" 1 1 fun a => do
    if (← lookupMro (typeOf a[0]!) "__aiter__").isNone then
      typeError s!"'async for' requires an object with __aiter__ method, got {← typeName a[0]!}"
    callMeth a[0]! "__aiter__" #[]
  b "aiter" 1 1 fun a => callMeth a[0]! "__aiter__" #[]
  b "anext" 1 1 fun a => callMeth a[0]! "__anext__" #[]
  b "hash" 1 1 fun a => return .int (← hashV a[0]!).toInt64.toInt
  b "id" 1 1 fun a => do match a[0]!.handle? with
    | some u => return .int u.addr.toNat
    | none =>
      let n ← try (fun h => h.toNat % 0x7FFFFFFFFFFF) <$> hashV a[0]! catch _ => pure 1
      return .int n
  b "callable" 1 1 fun a => return .bool (← isCallable a[0]!)
  b "isinstance" 2 2 fun a => return .bool (← isInstance a[0]! a[1]!)
  b "issubclass" 2 2 fun a => do
    if !(a[0]! matches .cls _) then typeError "issubclass() arg 1 must be a class"
    return .bool (← isSubclass a[0]! a[1]!)
  b "getattr" 2 3 fun a => do
    let n ← strArg a[1]! "attribute name"
    if a.size == 3 then return (← tryAttr a[0]! n).getD a[2]! else getattr a[0]! n
  b "hasattr" 2 2 fun a => return .bool (← tryAttr a[0]! (← strArg a[1]! "attribute name")).isSome
  b "setattr" 3 3 fun a => do setattr a[0]! (← strArg a[1]! "attribute name") a[2]!; return .none
  b "delattr" 2 2 fun a => do delattr a[0]! (← strArg a[1]! "attribute name"); return .none
  b "vars" 0 1 fun a => do
    match a[0]? with
    | none => match ← curFrame.get with | some f => localsOf f | none => return .none
    | some v => match ← getattr? v "__dict__" with
      | some d => return d
      | none => typeError "vars() argument must have __dict__ attribute"
  b "dir" 0 1 fun a => do
    match a[0]? with
    | none => match ← curFrame.get with
      | some f => mkList (← sortV (← toArr (← localsOf f)) .none false)
      | none => return .none
    | some v => match ← special v "__dir__" with
      | some f@(.func _) => mkList (← sortV (← toArr (← call f #[v])) .none false)
      | _ => mkList (← dirOf v)
  b "globals" 0 0 fun _ => do match ← curFrame.get with | some f => return .dict f.globals | none => return .none
  b "locals" 0 0 fun _ => do match ← curFrame.get with | some f => localsOf f | none => return .none
  b "ord" 1 1 fun a => do
    let n ← match a[0]!.prim with
      | .str s => if s.length == 1 then return .int s.toList.head!.toNat else pure s.length
      | v => match ← bytesOf? v with
        | some b => if b.size == 1 then return .int (b.get! 0).toNat else pure b.size
        | none => typeError s!"ord() expected string of length 1, but {← typeName v} found"
    typeError s!"ord() expected a character, but string of length {n} found"
  b "chr" 1 1 fun a => do
    let n ← index a[0]!
    if n < 0 || n > 0x10FFFF then valueError "chr() arg not in range(0x110000)"
    return .str (Char.ofNat n.toNat).toString
  b "bin" 1 1 fun a => return .str (intPrefix (← index a[0]!) 2 "0b")
  b "oct" 1 1 fun a => return .str (intPrefix (← index a[0]!) 8 "0o")
  b "hex" 1 1 fun a => return .str (intPrefix (← index a[0]!) 16 "0x")
  b "format" 1 2 fun a => return .str (← formatV a[0]! (← strArg (a[1]?.getD (.str "")) "format() argument 2"))
  b "input" 0 1 fun a => do
    if let some p := a[0]? then writeOut (← strV p)
    let l ← io do (← IO.getStdout).flush; (← IO.getStdin).getLine
    if l.isEmpty then raise "EOFError" "EOF when reading a line"
    return .str (if l.endsWith "\n" then (l.dropEnd 1).toString else l)
  builtin "open" fun a kw => do callKw (← getattr (← importModule "io") "open") a kw
  builtin "eval" fun a kw => do
    let m ← codeMode a[0]!
    if m == "exec" || m == "single" then pyExec a kw else pyEval a kw
  b "__show__" 1 1 fun a => do
    if !(a[0]! matches .none) then
      discard <| call (← getattr (← importModule "sys") "displayhook") #[a[0]!]
    return .none
  builtin "exec" pyExec
  builtin "compile" fun a kw => do
    let (src, _) ← srcOf a[0]!
    let file ← strV (argOr a kw 1 "filename" (.str "<string>"))
    let mode ← strV (argOr a kw 2 "mode" (.str "exec"))
    if mode != "eval" then discard <| parseCode src file
    if !["exec", "eval", "single"].contains mode then valueError "compile() mode must be 'exec', 'eval' or 'single'"
    return .obj codeT (← mkU (Dict.ofStrs [("co_code", .str src), ("co_mode", .str mode), ("co_filename", .str file), ("co_name", .str "<module>")])) .unbound
  builtin "__import__" fun a kw => do
    let n ← strArg a[0]! "module name"
    let from_ := argOr a kw 3 "fromlist" .none
    let m ← importModule n
    if ← truthy from_ then return m else importModule (n.splitOn ".").head!
  for n in ["exit", "quit"] do
    b n 0 1 fun a => do throw (← mkExc (excT "SystemExit") a)
  -- helpers emitted by the compiler
  b "__handled__" 0 0 fun _ => curExc.get
  builtin "__typeparam__" fun a _ => do
    let .int k := a[1]?.getD (.int 0) | return .none
    call (← getattr (← importModule "typing") (if k == 0 then "TypeVar" else if k == 1 then "TypeVarTuple" else "ParamSpec")) #[a[0]!]
  builtin "__generic__" fun a _ => do getitem (← getattr (← importModule "typing") "Generic") (.tuple a)
  builtin "__typealias__" fun a _ => do call (← getattr (← importModule "typing") "TypeAliasType") a
  -- lets the embedded library extend built-in classes
  b "__patch__" 3 3 fun a => do regV a[0]! (← strArg a[1]! "name") a[2]!; return .none
  aliasHook.set fun c i => do call (← getattr (← importModule "typing") "_alias") #[c, i]

end LeanPython.VM
