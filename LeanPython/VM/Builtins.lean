/- Built-in functions, `print`, dynamic evaluation and traceback text. -/
import LeanPython.VM.Excs
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

/-- Output collected instead of being printed (see `interpret`). -/
initialize capture : Cell (Option (Array String)) ← mkCell none

/-- `write` of an unmodified text stream; false if the object is something else. -/
initialize stdWrite : Cell (Value → String → M Bool) ← mkCell fun _ _ => pure false
def writeTo (f : Value) (s : String) : M Unit := do
  if !(← (← stdWrite.get) f s) then discard <| callMeth f "write" #[mkText s]
/-- A standard stream as it is now; `None` when missing. -/
def stdNow (n : String) : BaseIO Value := return ((← rdDict sysD).getStr? n).getD .none
/-- Direct output to a descriptor, for when there is no `sys.stderr`. -/
def writeErr (s : String) : M Unit := io do (← IO.getStderr).putStr s

def pyPrint (a : Array Value) (kw : Kw) : M Value := do
  let mut sep := " "
  let mut fin := "\n"
  -- a separator or an end of a subclass of `str` is asked each time for its text
  let mut sepV := Value.none
  let mut finV := Value.none
  let again (v : Value) (s : String) : M String := if v matches .obj .. then strV v else pure s
  let mut file := Value.none
  let mut flush := false
  let txt (n : String) (v : Value) (d : String) : M String := do
    match v with
    | .none => return d
    | v => match v.prim with
      | .str s | .wide s => return s
      | _ => typeError s!"{n} must be None or a string, not {← typeName v}"
  onlyNamed kw "print()" ["sep", "end", "file", "flush"]
  if let some v := kw.find "sep" then sep ← txt "sep" v " "; sepV := v
  for (k, v) in kw do
    match k with
    | "sep" => pure ()
    | "end" => fin ← txt k v "\n"; finV := v
    | "file" => file := v
    | "flush" => flush ← truthy v
    | _ => pure ()
  if file matches .none then
    match (← rdDict sysD).getStr? "stdout" with
    | some f => file := f
    | none => raise "RuntimeError" "lost sys.stdout"
  if file matches .none then return .none
  if ← (← stdWrite.get) file "" then
    let mut s := ""
    for h : i in [0:a.size] do
      if i > 0 then s := s ++ (← again sepV sep)
      s := s ++ (← strV a[i])
    discard <| (← stdWrite.get) file (s ++ (← again finV fin))
  else
    for h : i in [0:a.size] do
      if i > 0 then discard <| callMeth file "write" #[mkText (← again sepV sep)]
      discard <| callMeth file "write" #[mkText (← strV a[i])]
    discard <| callMeth file "write" #[mkText (← again finV fin)]
  if flush then discard <| callMeth file "flush" #[]
  return .none

def isCallable (v : Value) : M Bool := do
  match v with
  | .func _ | .bi .. | .meth .. | .cls _ => return true
  | _ => return (← lookupMro (← typeOfM v) "__call__").isSome

partial def sumInts (it : Value) (a : Int) : M (Int × Value) := do
  match ← nextV it with
  | .int b => sumInts it (a + b)
  | x => return (a, x)
/-- Floats are summed with a compensation. -/
partial def sumFloats (it : Value) (f c : Float) : M (Float × Value) := do
  match ← nextV it with
  | .float x =>
    let t := f + x
    sumFloats it t (c + (if f.abs ≥ x.abs then (f - t) + x else (x - t) + f))
  | .int n => if n.natAbs < 0x8000000000000000 then sumFloats it (f + intToFloat n) c else return (fin f c, .int n)
  | .bool b => sumFloats it (if b then f + 1 else f) c
  | x => return (fin f c, x)
where fin (f c : Float) : Float := if c != 0 && c.isFinite then f + c else f
partial def sumRest (it acc : Value) : M Value := do
  match ← nextV it with
  | .unbound => return acc
  | x => sumRest it (← binop .add acc x)
/-- `sum`, with the compensated float summation of Python 3.12. -/
partial def pySum (v start : Value) : M Value := do
  let it ← getIter v
  if start.prim matches .str _ | .wide _ then typeError "sum() can't sum strings [use ''.join(seq) instead]"
  if start.prim matches .bytes _ then typeError "sum() can't sum bytes [use b''.join(seq) instead]"
  if start.prim matches .bytearray _ then typeError "sum() can't sum bytearray [use b''.join(seq) instead]"
  go it start
where
  go (it acc : Value) : M Value := do
    let rest : M Value := do
      let x ← nextV it
      if x matches .unbound then return acc
      go it (← binop .add acc x)
    match acc with
    | .int a =>
      -- more than a C `long`: added one by one
      if a.natAbs ≥ 0x8000000000000000 then return ← rest
      let (a, x) ← sumInts it a
      if x matches .unbound then return .int a
      go it (← binop .add (.int a) x)
    | .float f =>
      let (f, x) ← sumFloats it f 0
      if x matches .unbound then return .float f
      sumRest it (← binop .add (.float f) x)
    | _ => rest

partial def minMaxLoop (it : Value) (op : CmpOp) (key best bk : Value) : M Value := do
  match ← nextV it with
  | .unbound => return best
  | x =>
    let y ← if key matches .none then pure x else call key #[x]
    let better ← match op, y, bk with
      | .lt, .int a, .int b => pure (a < b : Bool)
      | .gt, .int a, .int b => pure (b < a : Bool)
      | _, _, _ => truthy (← compareOp op y bk)
    if better then minMaxLoop it op key x y else minMaxLoop it op key best bk
def minMax (name : String) (op : CmpOp) (a : Array Value) (kw : Kw) : M Value := do
  if a.isEmpty then typeError s!"{name} expected at least 1 argument, got 0"
  if kw.size > 2 then typeError s!"{name}() takes at most 2 keyword arguments ({kw.size} given)"
  onlyNamed kw s!"{name}()" ["key", "default"]
  if a.size > 1 && (kw.find "default").isSome then typeError s!"Cannot specify a default for {name}() with multiple positional arguments"
  let it ← getIter (if a.size == 1 then a[0]! else .tuple a)
  let key := (kw.find "key").getD .none
  match ← nextV it with
  | .unbound => match kw.find "default" with
    | some d => return d
    | none => valueError s!"{name}() iterable argument is empty"
  | x => minMaxLoop it op key x (← if key matches .none then pure x else call key #[x])

/-- Syntax tree conversions, installed by `Ast.lean`: tree to `ast` object, `ast` object to tree. -/
initialize astHook : Cell ((List Syn.Stmt ⊕ Syn.Expr) → SrcMode → M Value) ← mkCell fun _ _ => raise "NotImplementedError" "ast objects"
/-- The same tree as plain tuples and lists, for `marshal`; and back. -/
initialize packTree : Cell ((List Syn.Stmt ⊕ Syn.Expr) → SrcMode → Array (Syn.Constant × Value) → BaseIO Value) ← mkCell fun _ _ _ => pure .none
initialize unpackTree : Cell (Value → SrcMode → M (Option ((List Syn.Stmt ⊕ Syn.Expr) × Array (Syn.Constant × Value)))) ← mkCell fun _ _ => pure none
initialize unAstHook : Cell (Value → SrcMode → M (Option ((List Syn.Stmt ⊕ Syn.Expr) × Array (Syn.Constant × Value)))) ← mkCell fun _ _ => pure none

def noNulls {α : Type} : M α := do
  let m := Value.lit "source code string cannot contain null bytes"
  throw (← mkExcF (excT "SyntaxError") #[m] (Dict.ofStrs [("msg", m)]))

/-- Text of source code given as `str` or bytes. -/
def srcText (v : Value) (fn : String) (file : String := "<string>") : M String := do
  let s ← match v.prim with
    | .str s | .wide s => pure s
    | _ => return ← decode v
  if hasSurr s then discard <| encodeS s "utf-8" "strict"
  if hasChar s '\x00' then noNulls
  return if s.startsWith "\uFEFF" then (rawOf s |>.drop 1).toString else rawOf s
where
  none? : M String := typeError s!"{fn}() arg 1 must be a string, bytes or {if fn == "compile" then "AST" else "code"} object"
  decode (v : Value) : M String := do match ← bytesPlain? v with
    | some b => (← decodeHook.get) b file true
    | none => none?

/-- Encoding named by a comment in the first two lines (PEP 263), in normal form. -/
def cookie? (b : ByteArray) : Option String := Id.run do
  let mut i := 0
  for _ in [0:2] do
    let st := i
    while i < b.size && b[i]! != 10 && b[i]! != 13 do i := i + 1
    let line := latin1 (b.extract st i)
    let t := (line.dropWhile fun c => c == ' ' || c == '\t' || c == '\x0c').toString
    if !t.startsWith "#" then
      if t.isEmpty then
        i := i + (if b[i]? == some 13 && b[i + 1]? == some 10 then 2 else 1)
        continue
      return none
    let mut rest := t
    repeat do
      match rest.splitOn "coding" with
      | _ :: q :: qs =>
        rest := "coding".intercalate (q :: qs)
        if rest.startsWith ":" || rest.startsWith "=" then
          let n := ((rest.drop 1).dropWhile fun c => c == ' ' || c == '\t').takeWhile fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'
          if !n.isEmpty then
            let n := n.toString
            let low := (String.ofList (n.toList.take 12)).toLower.replace "_" "-"
            if low == "utf-8" || low.startsWith "utf-8-" then return some "utf-8"
            for l in ["latin-1", "iso-8859-1", "iso-latin-1"] do if low == l || low.startsWith (l ++ "-") then return some "iso-8859-1"
            return some n
      | _ => break
    i := i + (if b[i]? == some 13 && b[i + 1]? == some 10 then 2 else 1)
  return none

/-- Where the string starts that the byte `i` belongs to, if a one-line string of the line starting at `start` holds it. -/
def inString (b : ByteArray) (start i : Nat) : Option Nat := Id.run do
  let mut q : Option (Nat × UInt8) := none
  let mut k := start
  while k < i do
    let c := b[k]!
    match q with
    | some (_, d) => if c == 92 then k := k + 1 else if c == d then q := none
    | none => if c == 35 then return none else if c == 34 || c == 39 then q := some (k, c)
    k := k + 1
  return q.map (·.1)

/-- Is it a byte of a name? -/
def ofName (x : UInt8) : Bool := x ≥ 0x80 || x == 95 || (48 ≤ x && x ≤ 57) || (65 ≤ x && x ≤ 90) || (97 ≤ x && x ≤ 122)

/-- The source with a `?` for each byte outside of ASCII in its comments: CPython does not look at them when it has the bytes in memory, as for a module that is imported. -/
def plainComments (b : ByteArray) : ByteArray := Id.run do
  let mut b := b
  let mut i := 0
  while i < b.size do
    let c := b[i]!
    if c == 35 then
      while i < b.size && b[i]! != 10 do
        if b[i]! ≥ 0x80 then b := b.set! i 63
        i := i + 1
    else if c == 34 || c == 39 then
      let long := i + 2 < b.size && b[i + 1]! == c && b[i + 2]! == c
      i := i + (if long then 3 else 1)
      while i < b.size do
        if b[i]! == 92 then i := i + 2
        else if long then
          if i + 2 < b.size && b[i]! == c && b[i + 1]! == c && b[i + 2]! == c then i := i + 3; break
          i := i + 1
        else
          i := i + 1
          if b[i - 1]! == c || b[i - 1]! == 10 then break
    else i := i + 1
  return b

/-- Does it end within a character? -/
def cut (b : ByteArray) : Bool := Id.run do
  for k in [1:4] do
    if k > b.size then return false
    let x := b[b.size - k]!
    if x < 0x80 then return false
    if x ≥ 0xC0 then return k < (if x < 0xE0 then 2 else if x < 0xF0 then 3 else 4)
  return false

/-- Text of source code given as bytes, in memory or read from a file. -/
def decodeSource (b : ByteArray) (file : String) (inMem : Bool) : M String := do
  if inMem then if (findBytes b ⟨#[0]⟩ 0).isSome then noNulls
  let bom := b.size ≥ 3 && b[0]! == 0xEF && b[1]! == 0xBB && b[2]! == 0xBF
  let b := if bom then b.extract 3 b.size else b
  let ck := cookie? b
  let fail {α : Type} (m : String) : M α := do
    let pos := if inMem then #[mkText file, .int 0, .int (-1), .none] else #[.none, .none, .none, .none]
    throw (← mkExcF (excT "SyntaxError") (if inMem then #[mkText m, .tuple pos] else #[mkText m]) (Dict.ofStrs
      [("msg", mkText m), ("filename", pos[0]!), ("lineno", pos[1]!), ("offset", pos[2]!), ("text", .none), ("end_lineno", .none), ("end_offset", .none)]))
  if !inMem then if let some i := findBytes b ⟨#[0]⟩ 0 then
    let start := i - ((b.extract 0 i).data.toList.reverse.takeWhile (· != 10)).length
    let line := (b.extract 0 i).data.foldl (fun n x => if x == 10 then n + 1 else n) 1
    let text ← decodeB (b.extract start i) "utf-8" "replace"
    Syn.raiseAt "source code cannot contain null bytes" (line, 0, line, 0) (mkText text) file
  match ck.getD "utf-8" with
  | "utf-8" =>
    if let some s := utf8? b then return s
    let b := if inMem then plainComments b else b
    if let some s := utf8? b then return s
    -- the first byte that cannot be decoded, its line and where that starts
    let mut line := 1
    let mut start := 0
    let mut i := 0
    while i < b.size do
      let x := b[i]!.toNat
      let n := if x < 0x80 then 1 else if x < 0xE0 then 2 else if x < 0xF0 then 3 else 4
      if i + n > b.size || (String.fromUTF8? (b.extract i (i + n))).isNone then break
      i := i + n
      if x == 10 then
        line := line + 1
        start := i
    if !inMem && ck.isNone && !bom then
      fail s!"Non-UTF-8 code starting with '\\x{hexPad (b[i]?.getD 0).toNat 2}' in file {file} on line {line}, but no encoding declared; see https://peps.python.org/pep-0263/ for details"
    let mut stop := i
    while stop < b.size && b[stop]! != 10 do stop := stop + 1
    let text ← decodeB (b.extract start stop) "utf-8" "replace"
    -- in a string, the error is that of its contents
    let from_ := inString b start i
    -- the prefix of a string, or the name that the byte is part of
    let mut first := from_.getD i
    while first > start && ofName b[first - 1]! do first := first - 1
    let col := (← decodeB (b.extract start (if from_.isNone then i else first)) "utf-8" "strict") |> lenP
    -- where that string or that name ends
    let close := Id.run do
      let mut k := (from_.map (· + 1)).getD first
      match from_ with
      | none => while k < stop && ofName b[k]! do k := k + 1
      | some q => while k < stop && b[k]! != b[q]! do k := k + (if b[k]! == 92 then 2 else 1)
      return min k stop
    let why ← try discard <| decodeB (b.extract ((from_.map (· + 1)).getD first) close) "utf-8" "strict"; pure "" catch e => strV e
    -- CPython counts the bytes up to the end of the string in the text where the wrong ones were replaced; it gives no end outside of strings
    let last : Int := match from_ with
      | none => -1
      | some _ =>
        let whole := text.toUTF8.extract 0 (close + 1 - start)
        whole.data.foldl (fun n x => if x &&& 0xC0 == 0x80 then n else n + 1) 0 + (if cut whole then 0 else 1)
    Syn.raiseAt s!"(unicode error) {why}" (line, (col : Int) + 1, line, last) (mkText (text ++ "\n")) file
  | enc =>
    if bom then fail s!"encoding problem: {enc} with BOM"
    try rawOf <$> decodeB b enc "strict" catch e =>
      if (← isExc e "LookupError") || (← isExc e "UnicodeError") then
        let m ← strV e
        fail (if !inMem then s!"encoding problem: {enc}" else if m.startsWith "unknown encoding" then s!"unknown encoding: {enc}" else m)
      throw e
initialize decodeHook.set decodeSource

/-- `CO_FUTURE_DIVISION`, `ABSOLUTE_IMPORT`, `WITH_STATEMENT`, `PRINT_FUNCTION`, `UNICODE_LITERALS`, `GENERATOR_STOP`. -/
def oldFutures : Nat := 0xBE0000
/-- Code flags the running code hands on to `compile`, `eval` and `exec`. -/
def inherited : BaseIO Compile.Options := do
  let fl := match ← curFrame.get with | some f => f.code.info.flags | none => 0
  return { file := "", annotations := fl &&& 0x1000000 != 0, barry := fl &&& 0x400000 != 0, old := fl &&& oldFutures }

/-- Namespaces for `eval` and `exec`: globals, local dict, local mapping, globals as an object. -/
def dynEnv (fn : String) (a : Array Value) (kw : Kw) : M (U × Option U × Value × Value) := do
  let fr? ← curFrame.get
  if a.size > 3 then typeError s!"{fn} expected at most 3 arguments, got {a.size}"
  let gv := opt a 1
  let lv := opt a 2
  noteGlobals gv
  let g ← match gv.prim with
    | .none => do let some fr := fr? | raise "SystemError" "globals and locals cannot be NULL"
                  pure fr.globals
    | .dict g => pure g
    | _ =>
      if fn == "exec" then typeError s!"exec() globals must be a dict, not {← typeName gv}"
      typeError (if (← special gv "__getitem__").isSome then "globals must be a real dict; try eval(code, {}, mapping)" else "globals must be a dict")
  let l ← match lv with
    | .none => match fr? with
      | some fr => if gv matches .none then localsOf fr else pure (.dict g)
      | none => pure (.dict g)
    | l => pure l
  if (← askStr g "__builtins__") matches .unbound then
    putStr g "__builtins__" (← match fr? with | some fr => builtinsOf fr.builtins | none => pure (.dict builtinsD))
  if let some b ← (← rdDict g).ask "__builtins__" then
    if b matches .int _ | .none | .str _ | .wide _ | .float _ | .tuple _ | .list _ then typeError s!"'{← typeName b}' object is not subscriptable"
  -- a subclass of dict sees the names stored and read by module code
  if gv.prim matches .dict _ then if !(gv matches .dict _) then if let .dict d := l then if d.addr == g.addr then return (g, none, gv, gv)
  let obj ← match gv, fr? with | .none, some fr => globalsOf fr.globals fr.builtins | _, _ => pure gv
  match l with
  | .dict d => return (g, if d.addr == g.addr then none else some d, .unbound, obj)
  | l =>
    if (← special l "__getitem__").isNone then
      if fn == "eval" then typeError "locals must be a mapping" else typeError s!"locals must be a mapping or None, not {← typeName l}"
    return (g, some (← mkU Dict.empty), l, obj)

def isCode (v : Value) : Bool := isCls (typeOf v) codeT

/-- Code for eval() or exec(). -/
def dynCode (fn : String) (v : Value) (caps : Value) : M (Code × Array Value) := do
  if isCode v then
    let c ← codeOf v
    let n := c.info.caps.size
    if fn == "eval" && n > 0 then typeError "code object passed to eval() may not contain free variables"
    match caps with
    | .none => if n > 0 then typeError s!"code object requires a closure of exactly length {n}" else return (c, #[])
    | .tuple cs =>
      if n == 0 then typeError "cannot use a closure with this code object"
      if cs.size != n || cs.any (cell? · |>.isNone) then typeError s!"code object requires a closure of exactly length {n}"
      return (c, cs.map fun v => match cell? v with | some u => .cell u | none => v)
    | _ => typeError s!"code object requires a closure of exactly length {n}"
  if !(caps matches .none) then typeError "closure can only be used when source is a code object"
  let s ← srcText v fn
  audit "compile" #[match v.prim with | .str s | .wide s => .bytes (rawOf s).toUTF8 | _ => v, .lit "<string>"]
  let s := if fn == "eval" then (s.dropWhile fun c => c == ' ' || c == '\t').toString else s
  return (← parseCode s "<string>" (if fn == "eval" then .eval else .exec) (← inherited), #[])

def pyEval (fn : String) (a : Array Value) (kw : Kw) : M Value := do
  if fn == "exec" then
    if a.isEmpty then typeError "exec() takes at least 1 positional argument (0 given)"
    if a.size + kw.size > 4 then typeError s!"exec() takes at most 4 arguments ({a.size + kw.size} given)"
    if a.size > 3 then typeError s!"exec() takes at most 3 positional arguments ({a.size} given)"
    onlyNamed kw "exec()" ["closure"]
  else if !kw.isEmpty then typeError s!"{fn}() takes no keyword arguments"
  if a.isEmpty then typeError s!"{fn} expected at least 1 argument, got 0"
  let (g, l, lo, go) ← dynEnv fn a kw
  let (c, caps) ← dynCode fn a[0]! ((kw.find "closure").getD .none)
  audit "exec" #[c.self]
  let r ← runModule c g l lo caps go
  return if fn == "exec" then .none else r

def pyCompile (a : Array Value) (kw : Kw) (typed := false) : M Value := do
  let names := ["source", "filename", "mode", "flags", "dont_inherit", "optimize", "_feature_version"]
  onlyNamed kw "compile()" names
  let g (i : Nat) (d : Value) := argOr a kw i names[i]! d
  for i in [0:3] do if g i .unbound matches .unbound then typeError s!"compile() missing required argument '{names[i]!}' (pos {i + 1})"
  let file ← match (g 1 .none).prim with
    | .str s | .wide s => pure s
    | .bytes b => decodeB b "utf-8" "surrogateescape"
    | _ => match ← special (g 1 .none) "__fspath__" with
      | some f => match ← call f #[g 1 .none] with
        | .bytes b => decodeB b "utf-8" "surrogateescape"
        | v => strV v
      | none => typeError s!"expected str, bytes or os.PathLike object, not {← typeName (g 1 .none)}"
  if hasChar file '\x00' then valueError "embedded null character"
  let mode ← strArg (g 2 .none) "compile() argument 'mode'"
  let fl := (← index (g 3 (.int 0))).toNat
  let optimize ← index (g 5 (.int (-1)))
  if fl &&& (0x1FE0000 ||| 0x400000 ||| 0x7710) != fl then valueError "compile(): unrecognised flags"
  if optimize < -1 || optimize > 2 then valueError "compile(): invalid optimize value"
  let onlyAst := fl &&& 0x400 != 0
  let version ← if onlyAst then index (g 6 (.int (-1))) else pure (-1)
  let version := if version < 0 then 12 else version
  let m ← match mode with
    | "exec" => pure SrcMode.exec
    | "eval" => pure .eval
    | "single" => pure .single
    | "func_type" => if onlyAst then pure .funcType else valueError "compile() mode 'func_type' requires flag PyCF_ONLY_AST"
    | _ => valueError (if onlyAst then "compile() mode must be 'exec', 'eval', 'single' or 'func_type'" else "compile() mode must be 'exec', 'eval' or 'single'")
  let inh ← if ← truthy (g 4 (.bool false)) then pure { file } else inherited
  let level ← if optimize == -1 then optLevel.get else pure optimize.toNat
  let o : Compile.Options := { inh with file, optimize := level, interactive := m == .single, topAwait := fl &&& 0x2000 != 0
                                        annotations := inh.annotations || fl &&& 0x1000000 != 0, barry := inh.barry || fl &&& 0x400000 != 0, old := inh.old ||| fl &&& oldFutures }
  if ← audited.get then
    let src := g 0 .none
    audit "compile" #[match src.prim with | .str s | .wide s => .bytes (rawOf s).toUTF8 | .bytes _ => src | _ => .none, mkText file]
  if onlyAst then
    if let .obj .. := g 0 .none then if ← isInstance (g 0 .none) (← getattr (← importModule "_ast") "AST") then return g 0 .none
  let (tree, src, isTree, given) ← match ← (← unAstHook.get) (g 0 .none) m with
    | some (t, given) => if onlyAst then return g 0 .none else pure (t, "", true, given)
    | none => do
      if isCode (g 0 .none) then typeError "compile() arg 1 must be a string, bytes or AST object"
      let s ← srcText (g 0 .none) "compile" file
      -- as `importlib` and `py_compile` call it
      if m == .exec && fl == 0 && !o.annotations && !o.barry && file.startsWith "/" && file.endsWith ".py" then if (g 0 .none).prim matches .bytes _ then
        return (← sharedCode s file level).self
      pure (← parseSrc s file m (fl &&& 0x4000 != 0) (fl &&& 0x200 != 0) o.barry (onlyAst && fl &&& 0x1000 != 0) version typed, s, false, #[])
  if onlyAst then return ← (← astHook.get) tree m
  let org ← originOf src m o
  let pack ← packTree.get
  return (← compileAst tree src { o with given, origin := some (if isTree then { org with tree := some (pack tree m given) } else org) }).self

def intPrefix (n : Int) (b : Nat) (p : String) : String := (if n < 0 then "-" else "") ++ p ++ natBase n.natAbs b

/-- `dir()` of an object. -/
def pyDir (v : @& Value) : M Value := do
  -- a module may hide its dictionary
  if v matches .obj _ _ (.module _) then
    if let some d ← tryAttr v "__dict__" then if !(d.prim matches .dict _) then typeError s!"{← typeName v}.__dict__ is not a dictionary"
  let some f ← special v "__dir__" | typeError "object does not provide __dir__"
  let v' ← oneMore v
  let names ← call f #[v]
  held v'
  mkList (← sortV (← toArr names) .none false)

/-- `__import__`. -/
def pyImport (a : Array Value) (kw : Kw) : M Value := do
  onlyNamed kw "__import__()" ["name", "globals", "locals", "fromlist", "level"]
  let nv := argOr a kw 0 "name" .unbound
  if nv matches .unbound then typeError "__import__() missing required argument 'name' (pos 1)"
  let some n := nv.prim.text? | typeError s!"module name must be a string"
  let level ← index (argOr a kw 4 "level" (.int 0))
  if level < 0 then valueError "level must be >= 0"
  let from_ := argOr a kw 3 "fromlist" .none
  let abs ← if level == 0 then pure n else
    match (argOr a kw 1 "globals" .none).prim with
    | .dict g => absName g n level.toNat
    | .none => raise "KeyError" "'__name__' not in globals"
    | _ => typeError "globals must be a dict"
  if abs.isEmpty then valueError "Empty module name"
  let m ← importModule abs
  let hasFrom ← truthy from_
  if hasFrom then
    submodules m abs (← toArr from_)
    return m
  if level == 0 then importModule (n.splitOn ".").head!
  else if n.isEmpty then return m
  else
    -- the part of the absolute name that stands for the first component of `n`
    let cut := (n.splitOn ".").length - 1
    importModule (".".intercalate ((abs.splitOn ".").take ((abs.splitOn ".").length - cut)))

/-- Lines of `traceback.format_exception`. -/
partial def formatExc (e : Value) : M String := do
  let attr (n : String) : M Value := return (← tryAttr e n).getD .none
  let mut s := ""
  let cause ← attr "__cause__"
  if !(cause matches .none) then
    s := s ++ (← formatExc cause) ++ "\nThe above exception was the direct cause of the following exception:\n\n"
  else
    let ctx ← attr "__context__"
    if !(ctx matches .none) && !(← truthy (← attr "__suppress_context__")) then  -- read anyway: every exception has it
      s := s ++ (← formatExc ctx) ++ "\nDuring handling of the above exception, another exception occurred:\n\n"
  let mut fs := #[]
  let mut tb ← attr "__traceback__"
  repeat
    if tb matches .none then break
    let d ← (← tbOf tb).get
    let i := d.frame.code.info
    fs := fs.push (i.file, posLine d.pos, i.name)
    tb := d.next
  unless fs.isEmpty do s := s ++ "Traceback (most recent call last):\n" ++ (← frameText fs)
  if ← isExc e "SyntaxError" then
    if let (some f, .int l) := ((← attr "filename").text?, ← attr "lineno") then
      s := s ++ s!"  File \"{f}\", line {l}\n"
      if let some t := (← attr "text").text? then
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
      | some (.str m), .str q | some (.wide m), .str q | some (.str m), .wide q | some (.wide m), .wide q => pure (if m == "builtins" || m == "__main__" then q else m ++ "." ++ q)
      | _, _ => clsName c
    let m ← try strV e catch _ => pure "<exception str() failed>"
    let mut s := if m.isEmpty then n else n ++ ": " ++ m
    if let some ns ← tryAttr e "__notes__" then
      for x in ← toArr ns do s := s ++ "\n" ++ (← strV x)
    return s

/-- `len(x)`, called without an array for the argument. `fn` answers for what is not built in. A name of its own: theorems speak of it (`docs/kernel.md`). -/
def lenOne (fn : Array Value → Kw → M Value) (x : Value) : M Value := do
  match x with
  | .list r => return .int (← rdList r).size
  | .dict r => return .int (← rdDict r).live
  | .tuple a => return .int a.size
  | .str s => return .int s.length
  | .wide s => return .int (lenP s)
  | .set r | .fset r => return .int (← rdSet r).used
  | _ => fn #[x] #[]

/-- `input` with editing, set by the `readline` module: files, prompt; `none` when they are not the terminal. -/
initialize editHook : Cell (Option (Value → Value → Option Value → M (Option Value))) ← mkCell none

def initBuiltins : BaseIO Unit := do
  let ty (v : Value) := do modDict builtinsD (·.setStr (← clsName v) v)
  for t in [objectT, typeT, intT, boolT, floatT, complexT, strT, bytesT, bytearrayT, mviewT, tupleT, listT, dictT, setT, fsetT,
      sliceT, rangeT, propT, staticT, classmT, superT, mapT, filterT, zipT, enumT, reversedT, baseExcT] do ty t
  for (n, _) in excTree do ty (excT n)
  for (n, v) in [("EnvironmentError", excT "OSError"), ("IOError", excT "OSError"), ("NotImplemented", .notImpl), ("Ellipsis", .ellipsis),
      ("None", .none), ("True", .bool true), ("False", .bool false), ("__debug__", .bool true), ("__name__", .lit "builtins"), ("__doc__", docOf "builtins")] do
    modDict builtinsD (·.setStr n v)
  let b (n : String) (lo hi : Nat) (f : Array Value → M Value) := builtin n fun a kw => do
    if !kw.isEmpty then typeError s!"{n}() takes no keyword arguments"
    if a.size < lo || a.size > hi then
      if lo == 0 && hi == 0 then typeError s!"{n}() takes no arguments ({a.size} given)"
      if lo == 1 && hi == 1 then typeError s!"{n}() takes exactly one argument ({a.size} given)"
      arity n a lo hi
    f a
  let attrN (v : Value) : M String := do
    match v.prim with | .str s | .wide s => return s | _ => typeError s!"attribute name must be string, not '{← typeName v}'"
  builtin "print" pyPrint
  b "len" 1 1 fun a => do
    let n ← pyLen a[0]!
    if n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "Python int too large to convert to C ssize_t"
    return .int n
  b "repr" 1 1 fun a => reprObj a[0]!
  b "ascii" 1 1 fun a => do
    let r ← reprObj a[0]!
    let some s := r.prim.text? | return r
    if s.utf8ByteSize == s.length then return r else return mkText (asciiText s)
  b "abs" 1 1 fun a => do
    match a[0]! with
    | v@(.int n) => return if n ≥ 0 then v else .int n.natAbs
    | v => match ← special v "__abs__" with
      | some f => call f #[v]
      | none => typeError s!"bad operand type for abs(): '{← typeName v}'"
  builtin "round" fun a kw => do
    onlyNamed kw "round()" ["number", "ndigits"]
    pyRound (argOr a kw 0 "number" .none) (argOr a kw 1 "ndigits" .none)
  b "divmod" 2 2 fun a => do
    let x := a[0]!
    let y := a[1]!
    let try_ (v : Value) (n : String) (o : Value) : M (Option Value) := do
      match ← special v n with
      | some f => match ← call f #[v, o] with | .notImpl => return none | r => return some r
      | none => return none
    let same := isCls (← typeOfM x) (← typeOfM y)
    -- the reflected method of a subclass goes first
    let first := !same && (← isSubclassRaw (← typeOfM y) (← typeOfM x))
    if first then if let some r ← try_ y "__rdivmod__" x then return r
    if let some r ← try_ x "__divmod__" y then return r
    if !same && !first then if let some r ← try_ y "__rdivmod__" x then return r
    typeError s!"unsupported operand type(s) for divmod(): '{← typeName x}' and '{← typeName y}'"
  builtin "pow" fun a kw => do
    if a.size + kw.size > 3 then typeError s!"pow() takes at most 3 {if a.isEmpty then "keyword " else ""}arguments ({a.size + kw.size} given)"
    let x := argOr a kw 0 "base" .unbound
    let y := argOr a kw 1 "exp" .unbound
    if x matches .unbound then typeError "pow() missing required argument 'base' (pos 1)"
    if y matches .unbound then typeError "pow() missing required argument 'exp' (pos 2)"
    for (k, _) in kw do if let some i := ["base", "exp", "mod"].idxOf? k then if i < a.size then typeError s!"argument for pow() given by name ('{k}') and position ({i + 1})"
    onlyNamed kw "pow()" ["base", "exp", "mod"]
    match argOr a kw 2 "mod" .none with
    | .none => binop .pow x y
    | m =>
      let bad {α : Type} : M α := do typeError s!"unsupported operand type(s) for ** or pow(): '{← typeName x}', '{← typeName y}', '{← typeName m}'"
      let num (v : Value) : Bool := v matches .int _ | .bool _ | .float _ | .complex ..
      for v in [x, y, m] do
        if v matches .obj .. then break
        if v matches .float _ then typeError "pow() 3rd argument not allowed unless all arguments are integers"
        if (v matches .complex ..) && num x && num y && num m then valueError "complex modulo"
      if let some f ← special x "__pow__" then match ← call f #[x, y, m] with | .notImpl => pure () | r => return r
      -- the built-in classes of the other operands may accept it; `__rpow__` of a Python class is not used
      for u in [y, m] do
        if !isCls (typeOf u) (typeOf x) then if let some (.bi _ _ f) ← special u "__rpow__" then
          match ← (← (f.ref NFn).get).fn #[y, x, m] #[] with | .notImpl => pure () | r => return r
      bad
  builtin "sum" fun a kw => do
    if a.isEmpty then typeError "sum() takes at least 1 positional argument (0 given)"
    onlyNamed kw "sum()" ["start"]
    pySum a[0]! (argOr a kw 1 "start" (.int 0))
  builtin "min" (minMax "min" .lt)
  builtin "max" (minMax "max" .gt)
  builtin "sorted" fun a kw => do
    if a.size != 1 then typeError s!"sorted expected 1 argument, got {a.size}"
    let items ← toArr a[0]!
    onlyNamed kw "sort()" ["key", "reverse"]
    mkList (← sortV items ((kw.find "key").getD .none) (← truthy ((kw.find "reverse").getD (.bool false))))
  b "any" 1 1 fun a => do
    let r ← mkCell false
    forEach a[0]! fun x => do if ← truthy x then r.set true; return false else return true
    return .bool (← r.get)
  b "all" 1 1 fun a => do
    let r ← mkCell true
    forEach a[0]! fun x => do if ← truthy x then return true else r.set false; return false
    return .bool (← r.get)
  b "iter" 1 2 fun a => do
    if a.size == 1 then return ← getIter a[0]!
    if !(← isCallable a[0]!) then typeError "iter(v, w): v must be callable"
    mkIter "callable_iterator" (.call a[0]! a[1]!)
  b "next" 1 2 fun a => do
    match a[0]! with
    | v@(.gen 0 r) =>
      match ← (← genHook.get) r (.ok .none) with
      | some x => return x
      | none => if a.size == 2 then return a[1]! else
        let _ := v
        stopGen (← (r.ref GenState).get).ret
    | v@(.iter ..) => match ← if a.size == 2 then next? v else iterNext? v with
      | some x => return x
      | none => if a.size == 2 then return a[1]! else stopIter .none
    | v =>
      if let .obj _ _ (.owned g _) := v then if g.block != 0 then
        if let some x ← (← nativeNext.get) v (a.size == 1) then
          if !(x matches .unbound) then return x
          if a.size == 2 then return a[1]! else stopIter .none
      let some f ← special v "__next__" | typeError s!"'{← typeName v}' object is not an iterator"
      if a.size == 1 then call f #[v] else
        try call f #[v] catch e => if ← isExc e "StopIteration" then return a[1]! else throw e
  b "aiter" 1 1 fun a => do
    let some f ← special a[0]! "__aiter__" | typeError s!"'{← typeName a[0]!}' object is not an async iterable"
    let r ← call f a
    if (← special r "__anext__").isNone then typeError s!"aiter() returned not an async iterator of type '{← typeName r}'"
    return r
  b "anext" 1 2 fun a => do
    let some f ← special a[0]! "__anext__" | typeError s!"'{← typeName a[0]!}' object is not an async iterator"
    let r ← call f #[a[0]!]
    if a.size == 1 then return r
    mkIter "anext_awaitable" (.agen r 0 a[1]!)
  b "hash" 1 1 fun a => return .int (← hashV a[0]!).toInt64.toInt
  b "id" 1 1 fun a => do
    let mut n ← match a[0]! with | v@(.mproxy _) => (← proxyId.get) v | v => pyId v
    -- these are others in each interpreter, although their place is the same
    let p ← place.get
    if p != 0 then if let some u := a[0]!.handle? then
      if [sysModules, sysD, builtinsD].any (·.addr == u.addr) then n := n + p.toNat
    let i := Value.int n
    audit "builtins.id" #[i]
    return i
  b "callable" 1 1 fun a => return .bool (← isCallable a[0]!)
  b "isinstance" 2 2 fun a => return .bool (← isInstance a[0]! a[1]!)
  -- what these do not know goes the usual way: code of Python that they would call sees the references that the array holds
  let quick (n : String) (f : NFn → NFn) : BaseIO Unit := do
    if let some (.bi _ _ r) := (← rdDict builtinsD).getStr? n then (r.ref NFn).modify f
  quick "len" fun d => { d with one := some (lenOne d.fn) }
  quick "isinstance" fun d => { d with two := some fun x c => do
    if let .cls r := c then if (← rdCls r).mcls matches .unbound then return .bool (← isInstance x c)
    d.fn #[x, c] #[] }
  b "issubclass" 2 2 fun a => return .bool (← isSubclass a[0]! a[1]!)
  b "getattr" 2 3 fun a => do
    let n ← attrN a[1]!
    if a[1]! matches .obj .. then
      let r ← try attrByKey a[0]! a[1]! n none catch e => if a.size == 3 then if ← isExc e "AttributeError" then pure none else throw e else throw e
      match r with | some v => return v | none => if a.size == 3 then return a[2]! else noAttr a[0]! n
    if a.size == 3 then return (← tryAttr a[0]! n).getD a[2]! else getattr a[0]! n
  b "hasattr" 2 2 fun a => do
    let n ← attrN a[1]!
    if a[1]! matches .obj .. then
      return .bool (← try attrByKey a[0]! a[1]! n none catch e => if ← isExc e "AttributeError" then pure none else throw e).isSome
    return .bool (← tryAttr a[0]! n).isSome
  b "setattr" 3 3 fun a => do
    let n ← attrN a[1]!
    if a[1]! matches .obj .. then discard <| attrByKey a[0]! a[1]! n a[2]! else setattr a[0]! n a[2]!
    return .none
  b "delattr" 2 2 fun a => do
    let n ← attrN a[1]!
    if a[1]! matches .obj .. then discard <| attrByKey a[0]! a[1]! n (some .unbound) else delattr a[0]! n
    return .none
  b "vars" 0 1 fun a => do
    match a[0]? with
    | none => match ← curFrame.get with | some f => localsOf f | none => return .none
    | some v => match ← tryAttr v "__dict__" with
      | some d => return d
      | none => typeError "vars() argument must have __dict__ attribute"
  b "dir" 0 1 fun a => do
    match a[0]? with
    | none => match ← curFrame.get with
      | some f => mkList (← sortV (← toArr (← match ← localsOf f with | .dict d => pure (Value.dict d) | l => callMeth l "keys" #[])) .none false)
      | none => return .none
    | some v => pyDir v
  b "globals" 0 0 fun _ => do match ← curFrame.get with | some f => globalsOf f.globals f.builtins | none => return .none
  b "locals" 0 0 fun _ => do match ← curFrame.get with | some f => localsOf f | none => return .none
  b "ord" 1 1 fun a => do
    let n ← match a[0]!.prim with
      | .str s | .wide s => let p := points s; if p.size == 1 then return .int p[0]! else pure p.size
      | v => match ← bytesOf? v with
        | some b => if b.size == 1 then return .int (b.get! 0).toNat else pure b.size
        | none => typeError s!"ord() expected string of length 1, but {← typeName v} found"
    typeError s!"ord() expected a character, but string of length {n} found"
  b "chr" 1 1 fun a => do
    let n ← index a[0]!
    if n < -0x80000000 || n > 0x7FFFFFFF then raise "OverflowError" "Python int too large to convert to C int"
    if n < 0 || n > 0x10FFFF then valueError "chr() arg not in range(0x110000)"
    return mkText (strN n.toNat)
  b "bin" 1 1 fun a => return mkText (intPrefix (← index a[0]!) 2 "0b")
  b "oct" 1 1 fun a => return mkText (intPrefix (← index a[0]!) 8 "0o")
  b "hex" 1 1 fun a => return mkText (intPrefix (← index a[0]!) 16 "0x")
  b "format" 1 2 fun a => do
    if let some s := a[1]? then if !(s.prim matches .str _ | .wide _) then typeError s!"format() argument 2 must be str, not {← if s matches .none then pure "None" else typeName s}"
    formatObj a[0]! (a[1]?.getD (.lit ""))
  b "input" 0 1 fun a => do
    let mut fs := #[]
    for n in ["stdin", "stdout", "stderr"] do
      let f ← stdNow n
      if f matches .none then raise "RuntimeError" s!"input(): lost sys.{n}"
      fs := fs.push f
    audit "builtins.input" #[a[0]?.getD .none]
    if let some f ← tryAttr fs[2]! "flush" then discard <| call f #[]
    if let some read := ← editHook.get then if let some l ← read fs[0]! fs[1]! a[0]? then
      audit "builtins.input/result" #[l]
      return l
    if let some p := a[0]? then writeTo fs[1]! (← strV p)
    if let some f ← tryAttr fs[1]! "flush" then discard <| call f #[]
    let l ← callMeth fs[0]! "readline" #[]
    let some l := l.prim.text? | typeError "object.readline() returned non-string"
    if l.isEmpty then raise "EOFError" "EOF when reading a line"
    let l := mkText (if l.endsWith "\n" then (l.dropEnd 1).toString else l)
    audit "builtins.input/result" #[l]
    return l
  builtin "breakpoint" fun a kw => do
    match (← rdDict sysD).getStr? "breakpointhook" with
    | some h =>
      audit "builtins.breakpoint" #[h]
      callKw h a kw
    | none => raise "RuntimeError" "lost sys.breakpointhook"
  builtin "eval" (pyEval "eval")
  builtin "exec" (pyEval "exec")
  builtin "compile" pyCompile
  builtin "__import__" pyImport
  builtin "__build_class__" fun a kw => do
    if a.size < 2 then typeError "__build_class__: not enough arguments"
    let .func f := a[0]! | typeError "__build_class__: func must be a function"
    if !(a[1]!.prim matches .str _ | .wide _) then typeError "__build_class__: name is not a string"
    let fd ← (f.ref FuncData).get
    buildClass fd.code fd.caps fd.globals fd.builtins (← strArg a[1]! "name") (a.extract 2 a.size) kw (← curPos.get)
initialize
  initStr
  initBytes
  initProtocols
  initObject
  initType
  initFuncs
  initGens
  initCode
  initWeak
  initExcs
  initBuiltins
  modDict sysModules (·.setStr "builtins" (.module builtinsD))

end LeanPython.VM
