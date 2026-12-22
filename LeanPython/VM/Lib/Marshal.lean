/- `marshal` and `_imp`. -/
import LeanPython.VM.Lib.Sys
set_option autoImplicit false

namespace LeanPython.VM

-- ============================================================
-- Writing
-- ============================================================

structure MW where
  out : ByteArray := .empty
  version : Nat := 4
  refs : Std.HashMap String Nat := {}

def MW.byte (w : MW) (c : Char) : MW := { w with out := w.out.push c.toNat.toUInt8 }
def MW.raw (w : MW) (b : ByteArray) : MW := { w with out := w.out ++ b }
def MW.long (w : MW) (n : Int) : MW := w.raw (Ffi.leBytes n 4)

partial def mdump (w : MW) (v : Value) (lvl : Nat := 0) : M MW := do
  if lvl ≥ 2000 then valueError "object too deeply nested to marshal"
  match v with
  | .none => return w.byte 'N'
  | .bool b => return w.byte (if b then 'T' else 'F')
  | .ellipsis => return w.byte '.'
  | .int n =>
    if -0x80000000 ≤ n && n ≤ 0x7FFFFFFF then return (w.byte 'i').long n
    let mut ds := #[]
    let mut m := n.natAbs
    while m > 0 do
      ds := ds.push (m % 32768)
      m := m / 32768
    let mut w := (w.byte 'l').long (if n < 0 then -(ds.size : Int) else ds.size)
    for (d : Nat) in ds do w := w.raw (Ffi.leBytes d 2)
    return w
  | .float f =>
    if w.version > 1 then return (w.byte 'g').raw (Ffi.leBytes f.toBits.toNat 8)
    let s := (← reprV v).toUTF8
    return ((w.byte 'f').raw ⟨#[s.size.toUInt8]⟩).raw s
  | .complex a b =>
    if w.version > 1 then return ((w.byte 'y').raw (Ffi.leBytes a.toBits.toNat 8)).raw (Ffi.leBytes b.toBits.toNat 8)
    let mut w := w.byte 'x'
    for f in [a, b] do
      let s := (← reprV (.float f)).toUTF8
      w := (w.raw ⟨#[s.size.toUInt8]⟩).raw s
    return w
  | _ =>
  if isCls v (excT "StopIteration") then return w.byte 'S'
  -- objects met before are written as references
  let key := match v with
    | .str s => "s" ++ s
    | .tuple #[] => "t"
    | v => s!"{idOf v}"
  let mut w := w
  let mut fl : UInt8 := 0
  if w.version ≥ 3 && !(v matches .tuple #[]) then
    if let some (i : Nat) := w.refs[key]? then return (w.byte 'r').long (i : Int)
    w := { w with refs := w.refs.insert key w.refs.size }
    fl := 0x80
  let tag (w : MW) (c : Char) : MW := { w with out := w.out.push (c.toNat.toUInt8 ||| fl) }
  let items (w : MW) (xs : Array Value) : M MW := xs.foldlM (fun w x => mdump w x (lvl + 1)) w
  match v with
  | .str s =>
    if w.version ≥ 4 && s.utf8ByteSize == s.length then
      if s.length < 256 then return ((tag w 'z').raw ⟨#[s.length.toUInt8]⟩).raw s.toUTF8
      return ((tag w 'a').long s.length).raw s.toUTF8
    let b ← encodeS s "utf-8" "surrogatepass"
    return ((tag w 'u').long b.size).raw b
  | .bytes b => return ((tag w 's').long b.size).raw b
  | .tuple xs =>
    if w.version ≥ 4 && xs.size < 256 then items ((tag w ')').raw ⟨#[xs.size.toUInt8]⟩) xs else items ((tag w '(').long xs.size) xs
  | .list r => let xs ← rdList r; items ((tag w '[').long xs.size) xs
  | .dict r =>
    let mut o := tag w '{'
    for (k, x) in (← rdDict r).items do o ← mdump (← mdump o k (lvl + 1)) x (lvl + 1)
    return o.byte '0'
  | .set _ | .fset _ =>
    let xs ← toArr v
    -- in the order of what is written for the items
    let ks ← xs.mapM fun x => return ((← mdump { version := w.version } x (lvl + 1)).out, x)
    let ks := ks.qsort fun a b => a.1.data.toList < b.1.data.toList
    items ((tag w (if v matches .set _ then '<' else '>')).long xs.size) (ks.map (·.2))
  | _ =>
    if isCode v then
      let c ← codeOf v
      let some o := c.info.origin | valueError "unmarshallable object"
      let b (x : Bool) : Value := .int (if x then 1 else 0)
      let mut more : Array Value := #[]
      if let some t := o.tree then more := #[← t]
      return ← mdump (tag w 'c') (.tuple (#[.str o.src, .str c.info.file, .int o.mode, .int o.optimize, b o.topAwait, b o.annotations, b o.barry, .int c.info.no] ++ more)) (lvl + 1)
    match ← bytesOf? v with
    | some b => return ((tag w 's').long b.size).raw b
    | none => valueError "unmarshallable object"

-- ============================================================
-- Reading
-- ============================================================

structure MR where
  take : Nat → M ByteArray
  refs : Cell (Array Value)
  /-- Modules compiled again, by source and file. -/
  codes : Cell (List (String × String × Array Code))

def recompile (r : MR) (o : Origin) (file : String) (no : Nat) : M Value := do
  let known ← r.codes.get
  let cs ← match (if o.tree.isSome then [] else known).find? fun (s, f, _) => s == o.src && f == file with
    | some (_, _, cs) => pure cs
    | none => do
      let box ← mkCell #[]
      let mode := match o.mode with | 1 => SrcMode.eval | 2 => .single | _ => .exec
      let tree ← match o.tree with
        | some t => match ← (← unpackTree.get) (← t) mode with | some t => pure t | none => valueError "bad marshal data (syntax tree)"
        | none => parseSrc o.src file mode (barry := o.barry)
      discard <| compileAst tree o.src
        { file, optimize := o.optimize, interactive := mode == .single, topAwait := o.topAwait, annotations := o.annotations, barry := o.barry, origin := some o, codes := some box }
      let cs ← box.get
      if o.tree.isNone then r.codes.modify ((o.src, file, cs) :: ·)
      pure cs
  match cs.find? (·.info.no == no) with
  | some c => return c.self
  | none => valueError "bad marshal data (unknown code object)"

partial def mload (r : MR) (lvl : Nat := 0) : M Value := do
  let bad {α : Type} (m : String) : M α := valueError s!"bad marshal data ({m})"
  if lvl ≥ 2000 then valueError "recursion limit exceeded"
  let hd ← r.take 1
  if hd.size == 0 then raise "EOFError" "EOF read where object expected"
  let need (n : Nat) : M ByteArray := do
    let b ← r.take n
    if b.size < n then raise "EOFError" "marshal data too short"
    return b
  let long : M Int := do return Ffi.i32 (← need 4) 0
  let byte : M Nat := do return ((← need 1).get! 0).toNat
  let size (what : String) : M Nat := do
    let n ← long
    if n < 0 then bad s!"{what} size out of range"
    return n.toNat
  let t := hd.get! 0
  let flag := t &&& 0x80 != 0
  let ty := Char.ofNat (t &&& 0x7F).toNat
  let keep (v : Value) : M Value := do
    if flag then r.refs.modify (·.push v)
    return v
  -- containers take their number before their items
  let reserve : M Nat := do
    let i := (← r.refs.get).size
    if flag then r.refs.modify (·.push .unbound)
    return i
  let fill (i : Nat) (v : Value) : M Value := do
    if flag then r.refs.modify (·.setIfInBounds i v)
    return v
  let item (what : String) : M Value := do
    let v ← mload r (lvl + 1)
    if v matches .dummy then typeError s!"NULL object in marshal data for {what}"
    return v
  let flt : M Float := do return Float.ofBits (Ffi.u64 (← need 8) 0).toUInt64
  let fstr : M Float := do
    let b ← need (← byte)
    match ← call floatT #[.str (String.fromUTF8? b |>.getD "")] with | .float f => return f | _ => return 0
  match ty with
  | '0' => return .dummy
  | 'N' => return .none
  | 'S' => return excT "StopIteration"
  | '.' => return .ellipsis
  | 'F' => return .bool false
  | 'T' => return .bool true
  | 'i' => keep (.int (← long))
  | 'I' => do let b ← need 8; keep (.int (Ffi.i64 b 0))
  | 'l' =>
    let n ← long
    if n == 0 then return ← keep (.int 0)
    if n.natAbs > 0x7FFFFFFF then bad "long size out of range"
    let b ← need (2 * n.natAbs)
    let mut x := 0
    for i in [0:n.natAbs] do
      let k := n.natAbs - 1 - i
      let d := (b.get! (2 * k)).toNat + 256 * (b.get! (2 * k + 1)).toNat
      if d ≥ 32768 then bad "digit out of range in long"
      if i == 0 && d == 0 then bad "unnormalized long data"
      x := x * 32768 + d
    keep (.int (if n < 0 then -(x : Int) else x))
  | 'g' => keep (.float (← flt))
  | 'f' => keep (.float (← fstr))
  | 'y' => do let a ← flt; keep (.complex a (← flt))
  | 'x' => do let a ← fstr; keep (.complex a (← fstr))
  | 's' => do let n ← size "bytes object"; keep (.bytes (← need n))
  | 'a' | 'A' => do let n ← size "string"; keep (.str (latin1' (← need n)))
  | 'z' | 'Z' => do let n ← byte; keep (.str (latin1' (← need n)))
  | 'u' | 't' => do let n ← size "string"; keep (.str (← decodeB (← need n) "utf-8" "surrogatepass"))
  | ')' | '(' =>
    let n ← if ty == ')' then byte else size "tuple"
    let i ← reserve
    let mut xs := #[]
    for _ in [0:n] do xs := xs.push (← item "tuple")
    fill i (.tuple xs)
  | '[' =>
    let n ← size "list"
    let l ← mkU (#[] : Array Value)
    discard <| keep (.list l)
    for _ in [0:n] do let x ← item "list"; (l.ref (Array Value)).modify (·.push x)
    return .list l
  | '{' =>
    let d ← mkU Dict.empty
    discard <| keep (.dict d)
    repeat
      let k ← mload r (lvl + 1)
      if k matches .dummy then break
      let v ← mload r (lvl + 1)
      if v matches .dummy then break
      dictSetR d k v
    return .dict d
  | '<' | '>' =>
    let n ← size "set"
    if ty == '<' then
      let s ← mkU PSet.empty
      discard <| keep (.set s)
      for _ in [0:n] do
        let x ← item "set"
        let c ← (s.ref PSet).get
        (s.ref PSet).set (← setAdd c x)
      return .set s
    let i ← reserve
    let mut s := PSet.empty
    for _ in [0:n] do s ← setAdd s (← item "set")
    fill i (.fset (← mkU s))
  | 'c' =>
    let i ← reserve
    match ← mload r (lvl + 1) with
    | .tuple xs =>
      let #[.str src, .str file, .int mode, .int opt, .int ta, .int an, .int ba, .int no] := xs.extract 0 8 | bad "code object of another implementation"
      fill i (← recompile r { src, tree := xs[8]?.map pure, mode := mode.toNat, optimize := opt.toNat, topAwait := ta != 0, annotations := an != 0, barry := ba != 0 } file no.toNat)
    | _ => bad "code object of another implementation"
  | 'r' =>
    let n ← long
    let refs ← r.refs.get
    let v := if n < 0 then Value.unbound else refs[n.toNat]?.getD .unbound
    if v matches .unbound then bad "invalid reference"
    return v
  | _ => bad "unknown type code"

def mloadTop (take : Nat → M ByteArray) : M Value := do
  let v ← mload { take, refs := ← mkCell #[], codes := ← mkCell [] }
  if v matches .dummy then typeError "NULL object in marshal data for object"
  return v
def mloadBytes (b : ByteArray) : M Value := do
  let pos ← mkCell 0
  mloadTop fun n => do
    let p ← pos.get
    pos.set (p + n)
    return b.extract p (p + n)

-- ============================================================
-- Modules
-- ============================================================

/-- SipHash-1-3 of a string of bytes. -/
def sip13 (k0 k1 : UInt64) (b : ByteArray) : UInt64 := Id.run do
  let rotl (x : UInt64) (n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))
  let round : UInt64 × UInt64 × UInt64 × UInt64 → UInt64 × UInt64 × UInt64 × UInt64 := fun (v0, v1, v2, v3) =>
    let v0 := v0 + v1; let v1 := rotl v1 13 ^^^ v0; let v0 := rotl v0 32
    let v2 := v2 + v3; let v3 := rotl v3 16 ^^^ v2
    let v0 := v0 + v3; let v3 := rotl v3 21 ^^^ v0
    let v2 := v2 + v1; let v1 := rotl v1 17 ^^^ v2; let v2 := rotl v2 32
    (v0, v1, v2, v3)
  let word (i n : Nat) : UInt64 := Id.run do
    let mut w : UInt64 := 0
    for j in [0:n] do w := w ||| ((b.get! (i + j)).toUInt64 <<< (8 * j).toUInt64)
    return w
  let mut v := (k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d, k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573)
  for i in [0:b.size / 8] do
    let m := word (8 * i) 8
    v := (v.1, v.2.1, v.2.2.1, v.2.2.2 ^^^ m)
    v := round v
    v := (v.1 ^^^ m, v.2)
  let last := word (b.size / 8 * 8) (b.size % 8) ||| ((b.size % 256).toUInt64 <<< 56)
  v := (v.1, v.2.1, v.2.2.1, v.2.2.2 ^^^ last)
  v := round v
  v := (v.1 ^^^ last, v.2.1, v.2.2.1 ^^^ 0xff, v.2.2.2)
  v := round (round (round v))
  return v.1 ^^^ v.2.1 ^^^ v.2.2.1 ^^^ v.2.2.2

/-- Frozen modules: name, source among the embedded ones, original name. -/
def frozen : List (String × String × String) := [("_frozen_importlib", "importlib._bootstrap", "importlib._bootstrap"),
  ("_frozen_importlib_external", "importlib._bootstrap_external", "importlib._bootstrap_external"), ("zipimport", "zipimport", "zipimport"),
  ("__hello__", "__hello__", "__hello__"), ("__hello_alias__", "__hello__", "__hello__"), ("__phello_alias__", "__hello__", "__hello__"), ("__phello_alias__.spam", "__hello__", "__hello__"),
  ("__phello__", "__phello__", "__phello__"), ("__phello__.__init__", "__phello__", "<__phello__"), ("__phello__.ham", "__phello__.ham", "__phello__.ham"),
  ("__phello__.ham.__init__", "__phello__.ham", "<__phello__.ham"), ("__phello__.ham.eggs", "__phello__.ham.eggs", "__phello__.ham.eggs"), ("__phello__.spam", "__phello__.spam", "__phello__.spam"),
  ("__hello_only__", "", "")]
def frozenPkg (n : String) : Bool := ["__phello__", "__phello__.ham", "__phello_alias__"].contains n

initialize importLock : Cell (Nat × Nat) ← mkCell (0, 0)
initialize frozenOverride : Cell Int ← mkCell 0

def initMarshal : BaseIO Unit := do
  defMod "marshal" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "marshal" n sig g
    let ver (v : Value) : M Nat := return (max 0 (← optInt v 4)).toNat
    return [("version", .int 4),
      ← f "dumps" "value, version=, /" fun a => do
        audit "marshal.dumps" #[a[0]!, .int (← ver a[1]!)]
        return .bytes (← mdump { version := ← ver a[1]! } a[0]!).out,
      ← f "dump" "value, file, version=, /" fun a => do
        audit "marshal.dumps" #[a[0]!, .int (← ver a[2]!)]
        callMeth a[1]! "write" #[.bytes (← mdump { version := ← ver a[2]! } a[0]!).out],
      ← f "loads" "bytes, /" fun a => do
        let some b ← bytesOf? a[0]! | typeError s!"a bytes-like object is required, not '{← typeName a[0]!}'"
        audit "marshal.loads" #[.bytes b]
        mloadBytes b,
      ← f "load" "file, /" fun a => do
        let r ← callMeth a[0]! "read" #[.int 0]
        if !(r.prim matches .bytes _) then typeError s!"file.read() returned not bytes but {← typeName r}"
        audit "marshal.load" #[]
        mloadTop fun n => do
          let buf ← call bytearrayT #[.int n]
          let got ← ssize (← callMeth a[0]! "readinto" #[← call mviewT #[buf]])
          if got > n then valueError s!"read() returned too much data: {n} bytes requested, {got} returned"
          return ((← bytesOf? buf).getD .empty).extract 0 got.toNat]
  -- the library embedded in the executable
  defMod "_embed" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_embed" n sig g
    let str (v : Value) : String := match v with | .str s => s | _ => ""
    return [← f "is_package" "name, /" fun a => do
        let n := str a[0]!
        if !(← embedded.get).contains n then return .none
        return .bool ((← libPackages.get).contains n),
      ← f "source" "name, /" fun a => do match (← embedded.get)[str a[0]!]? with | some s => return .str s | none => return .none,
      ← f "names" "" fun _ => do
        let lib ← embedded.get
        mkList (lib.toArray.map fun x => .str x.1)]
  defMod "_imp" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_imp" n sig g
    let name (v : Value) : M String := do match v.prim with | .str s => return s | _ => typeError s!"argument must be str, not {← typeName v}"
    let find (n : String) : M (Option (String × String × String)) := do
      let lib ← embedded.get
      -- what the start needs stays when frozen modules are off
      if (← frozenOverride.get) < 0 && n != "_frozen_importlib" && n != "_frozen_importlib_external" && n != "zipimport" then return none
      match frozen.find? (·.1 == n) with
      | some x => return if x.2.1.isEmpty || lib.contains x.2.1 then some x else none
      | none => return none
    let err (n m : String) : M Value := do
      throw (← mkExcF (excT "ImportError") #[.str m] (Dict.ofStrs [("msg", .str m), ("name", .str n)]))
    let code (x : String × String × String) : M Value := do
      let src := (← embedded.get)[x.2.1]?.getD ""
      return (← parseCode (if x.2.1.isEmpty then "initialized = True\nprint(\"Hello world!\")\n" else src)
        s!"<frozen {if x.2.2.isEmpty then x.1 else if x.2.2.startsWith "<" then (x.2.2.drop 1).toString else x.2.2}>").self
    let builtinMod (n : String) : M Value := do
      match n with
      | "sys" => return .module sysD
      | "builtins" => return .module builtinsD
      | _ =>
        let some init := (← natives.get)[n]? | return .none
        let d ← newModule n none false
        for (k, v) in (← init).items do if let .str k := k then modDict d (·.setStr k v)
        return .module d
    return [("check_hash_based_pycs", .str "default"),
      ← f "extension_suffixes" "" fun _ => mkList #[],
      ← f "lock_held" "" fun _ => return .bool ((← importLock.get).2 > 0),
      ← f "acquire_lock" "" fun _ => do importLock.modify fun (o, n) => (o, n + 1); return .none,
      ← f "release_lock" "" fun _ => do
        if (← importLock.get).2 == 0 then raise "RuntimeError" "not holding the import lock"
        importLock.modify fun (o, n) => (o, n - 1)
        return .none,
      ← f "is_builtin" "name, /" fun a => do
        let n ← name a[0]!
        let known := (← natives.get).contains n
        return .int (if n == "sys" || n == "builtins" then -1 else if known then 1 else 0),
      ← f "is_frozen" "name, /" fun a => do return .bool (← find (← name a[0]!)).isSome,
      ← f "is_frozen_package" "name, /" fun a => do
        let n ← name a[0]!
        if (← find n).isNone then return ← err n s!"No such frozen object named {strRepr n}"
        return .bool (frozenPkg n),
      ← f "find_frozen" "name, /, *, withdata=" fun a => do
        let n ← name a[0]!
        let some x ← find n | return .none
        let data ← if ← optBool a[1]! false then pure (Value.bytes (← mdump {} (← code x)).out) else pure .none
        return .tuple #[data, .bool (frozenPkg n), if x.2.2.isEmpty then .none else .str x.2.2],
      ← f "get_frozen_object" "name, data=, /" fun a => do
        let n ← name a[0]!
        match a[1]! with
        | .unbound | .none => pure ()
        | d =>
          let some b ← bytesOf? d | typeError s!"a bytes-like object is required, not '{← typeName d}'"
          if b.size == 0 then return ← err n s!"Frozen object named {strRepr n} is invalid"
          let c ← try mloadBytes b catch _ => return ← err n s!"Frozen object named {strRepr n} is invalid"
          if !isCode c then typeError s!"frozen object {strRepr n} is not a code object"
          return c
        let some x ← find n | err n s!"No such frozen object named {strRepr n}"
        code x,
      ← f "init_frozen" "name, /" fun a => do
        let n ← name a[0]!
        let some x ← find n | return .none
        let d ← newModule n none (frozenPkg n)
        modDict sysModules (·.setStr n (.module d))
        discard <| runModule (← codeOf (← code x)) d
        return .module d,
      ← f "_frozen_module_names" "" fun _ => mkList (frozen.toArray.map fun x => .str x.1),
      ← f "_override_frozen_modules_for_tests" "override, /" fun a => do frozenOverride.set (← index a[0]!); return .none,
      ← f "_override_multi_interp_extensions_check" "override, /" fun _ => return .int 0,
      ← f "create_builtin" "spec, /" fun a => do
        let n ← name (← getattr a[0]! "name")
        if (← natives.get).contains n then if let some m := (← rdDict sysModules).getStr? n then return m
        builtinMod n,
      ← f "exec_builtin" "mod, /" fun a => do
        if let some (.str n) := ← tryAttr a[0]! "__name__" then if let some f := (← nativeExec.get)[n]? then f
        return .int 0,
      ← f "create_dynamic" "spec, file=, /" fun a => do
        let n ← name (← getattr a[0]! "name")
        let file ← name (← getattr a[0]! "origin")
        if n.contains '\x00' || file.contains '\x00' then valueError "embedded null character"
        err n s!"{n}: extension modules written in C cannot be loaded",
      ← f "exec_dynamic" "mod, /" fun _ => return .int 0,
      ← f "_fix_co_filename" "code, path, /" fun a => do
        if !isCode a[0]! then typeError s!"_fix_co_filename() argument 1 must be code, not {← typeName a[0]!}"
        let file ← name a[1]!
        let c ← codeOf a[0]!
        if c.info.file != file then
          if let some o := c.info.origin then
            let v ← recompile { take := fun _ => pure .empty, refs := ← mkCell #[], codes := ← mkCell [] } o file c.info.no
            if let (.obj _ _ (.opq u), .obj _ _ (.opq w)) := (a[0]!, v) then (u.ref Code).set (← (w.ref Code).get)
        return .none,
      ← f "source_hash" "key, source" fun a => do
        let some b ← bytesOf? a[1]! | typeError s!"a bytes-like object is required, not '{← typeName a[1]!}'"
        return .bytes (Ffi.leBytes (sip13 (UInt64.ofInt (← index a[0]!)) 0 b).toNat 8)]

initialize initMarshal

end LeanPython.VM
