/- `marshal` and `_imp`. -/
import LeanPython.VM.Lib.Sys
import LeanPython.VM.Bytecode.CodeType
set_option autoImplicit false

namespace LeanPython.VM

-- ============================================================
-- Writing
-- ============================================================

structure MW where
  out : ByteArray := .empty
  version : Nat := 4
  refs : Std.HashMap String Nat := {}
  /-- Within a code object: how often each object is referred to (see `codeRefs`). -/
  counts : Option (Std.HashMap String Nat) := none
  /-- Names of the module the code object comes from. -/
  idents : Std.HashSet String := {}

def MW.byte (w : MW) (c : Char) : MW := { w with out := w.out.push c.toNat.toUInt8 }
def MW.raw (w : MW) (b : ByteArray) : MW := { w with out := w.out ++ b }
def MW.long (w : MW) (n : Int) : MW := w.raw (Ffi.leBytes n 4)

/-- Does CPython intern this string when it is a constant? -/
def nameLike (s : String) : Bool := s.length ≤ 1 && s.toList.all (·.toNat < 256) || s.toList.all fun c => c.isAlphanum || c == '_'

/-- `marshal` writes 2,000 levels at most. What looks at an object before that must not go on for ever either. -/
def notDeeper (lvl : Nat := 0) : M Unit := do
  if lvl ≥ 2000 || (← stackLow) then valueError "object too deeply nested to marshal"

/-- Identity of a constant as the compiler of CPython merges them. -/
partial def constKey (v : Value) (lvl : Nat := 0) : M String := do
  notDeeper lvl
  match v with
  | .none => return "N"
  | .bool b => return if b then "T" else "F"
  | .ellipsis => return "."
  | .int n => return s!"i{n}"
  | .float f => return s!"f{rawBits f}"
  | .complex a b => return s!"c{rawBits a},{rawBits b}"
  | .str s | .wide s => return s!"s{s.length}:{s}"
  | .bytes b => return s!"b{b.size}:" ++ rawKey b
  | .tuple xs =>
    let mut s := "("
    for x in xs do s := s ++ (← constKey x (lvl + 1)) ++ ","
    return s ++ ")"
  | .fset _ =>
    let ks ← (← toArr v).mapM (constKey · (lvl + 1))
    return "{" ++ String.intercalate "," (ks.qsort (· < ·)).toList ++ "}"
  | v => return s!"o{(← idOf v)}"

/-- Objects that always exist, so that they never have only one reference. -/
def lasting : Value → Bool
  | .int n => -5 ≤ n && n ≤ 256
  | .str s | .wide s => s.length ≤ 1 && s.toList.all fun c => c.toNat < 256
  | .bytes b => b.size ≤ 1
  | .tuple xs => xs.isEmpty
  | _ => false

partial def hasNaN : Value → Bool
  | .float f => f.isNaN
  | .complex a b => a.isNaN || b.isNaN
  | .tuple xs => xs.any hasNaN
  | _ => false

/-- Names used by a code object and those below it. -/
partial def identsOf (v : Value) (m : Std.HashSet String) : M (Std.HashSet String) := do
  notDeeper
  let r ← Bytecode.rawOf v
  let mut m := (m.insert (← codeOf v).info.name).insertMany r.names
  for (n, _) in r.locals do m := m.insert n
  for k in r.consts do if isCode k then m ← identsOf k m
  return m

/-- A set of constants is made anew for each function if one of its strings was interned before as a name: by the parser, or
because a built-in type has an attribute of that name. -/
def remade (idents : Std.HashSet String) (v : Value) : M Bool := do
  if !(v matches .fset _) then return false
  let known (s : String) : BaseIO Bool := do
    if idents.contains s then return true
    for t in [objectT, strT, bytesT, listT, dictT, setT, intT, floatT, typeT, funcT, codeT, genT] do
      if let .cls r := t then if ((← rdDict (← rdCls r).ns).getStr? s).isSome then return true
    return false
  (← toArr v).anyM fun | .str s | .wide s => (do return s.length > 1 && nameLike s && (← known s)) | _ => pure false

/-- In the body of a class, `__qualname__` is set from the qualified name itself, unless an equal constant came before. -/
def ownsQual (c : Code) (r : Raw) (before : Bool) : Bool :=
  !before && c.info.flags &&& 1 == 0 && r.names.contains "__qualname__" && r.consts.any fun | .str s | .wide s => s == c.info.qual | _ => false

/-- The parts of a code object that are objects, in the order `marshal` writes them; the line number comes before the last two. -/
def codeParts (c : Code) (r : Raw) : Array Value :=
  #[.bytes r.code, .tuple r.consts, .tuple (r.names.map mkText), .tuple (r.locals.map (mkText ·.1)), .bytes ⟨r.locals.map (·.2.toUInt8)⟩
    , mkText c.info.file, mkText c.info.name, mkText c.info.qual, .bytes r.lines, .bytes r.excs]

/-- Count the references to each object below a code object. The compiler merges equal constants, names, tables of
locations and of exceptions of a module. -/
partial def codeRefs (idents : Std.HashSet String) (v : Value) (m : Std.HashMap String Nat) : M (Std.HashMap String Nat) := do
  notDeeper
  let r ← Bytecode.rawOf v
  let c ← codeOf v
  let parts := codeParts c r
  let ownQual := ownsQual c r (m.getD (← constKey (mkText c.info.qual)) 0 > 0)
  let mut m := m
  for h : i in [0:parts.size] do
    -- those have no other owner, or are always written as names
    if i == 0 || i == 4 || i == 5 || i == 6 || (i == 7 && !ownQual) then continue
    if i == 2 || i == 3 then
      -- the names themselves are always written as such
      let k ← constKey parts[i]
      m := m.insert k (m.getD k 0 + 1)
      continue
    m ← count parts[i] m
  return m
where
  count (v : Value) (m : Std.HashMap String Nat) : M (Std.HashMap String Nat) := do
    if ← remade idents v then return ← (← toArr v).foldlM (fun m x => count x m) m
    let k ← constKey v
    let n := m.getD k 0
    let mut m := m.insert k (n + 1)
    if n > 0 then return m
    if isCode v then return ← codeRefs idents v m
    match v with
    | .tuple xs => for x in xs do m ← count x m
    | .fset _ => for x in ← toArr v do m ← count x m
    | _ => pure ()
    return m

/-- An interned string. -/
def wname (w : MW) (s : String) : M MW := do
  let key := "I" ++ s
  let mut w := w
  let mut fl : UInt8 := 0
  if w.version ≥ 3 then
    if let some (i : Nat) := w.refs[key]? then return (w.byte 'r').long (i : Int)
    w := { w with refs := w.refs.insert key w.refs.size }
    fl := 0x80
  let tag (c : Char) : MW := { w with out := w.out.push (c.toNat.toUInt8 ||| fl) }
  if w.version ≥ 4 && s.utf8ByteSize == s.length then
    if s.length < 256 then return ((tag 'Z').raw ⟨#[s.length.toUInt8]⟩).raw s.toUTF8
    return ((tag 'A').long s.length).raw s.toUTF8
  let b ← encodeS s "utf-8" "surrogatepass"
  return ((tag (if w.version ≥ 3 then 't' else 'u')).long b.size).raw b

partial def mdump (w : MW) (v : Value) (lvl : Nat := 0) : M MW := do
  notDeeper lvl
  match v with
  | .none => return w.byte 'N'
  | .bool b => return w.byte (if b then 'T' else 'F')
  | .ellipsis => return w.byte '.'
  | _ =>
  if isCls v (excT "StopIteration") then return w.byte 'S'
  if let some s := v.text? then if ← (if w.counts.isSome then pure (nameLike s) else pure (oneText s) <||> isInterned s) then return ← wname w s
  -- objects met before are written as references
  -- in code, by what the compiler of CPython merges; elsewhere by the object
  let key ← if w.counts.isNone then (return s!"o{← idOf v}") else match v with
    | .int _ | .float _ | .complex .. | .str _ | .wide _ | .bytes _ | .tuple _ | .fset _ => constKey v
    | v => pure s!"o{← idOf v}"
  let mut w := w
  let mut fl : UInt8 := 0
  let single ← match w.counts with
    | some m => if m.getD key 1 ≤ 1 && !lasting v || hasNaN v then pure true else remade w.idents v
    | none => pure false
  if w.version ≥ 3 && !single then
    if let some (i : Nat) := w.refs[key]? then return (w.byte 'r').long (i : Int)
    w := { w with refs := w.refs.insert key w.refs.size }
    fl := 0x80
  let tag (w : MW) (c : Char) : MW := { w with out := w.out.push (c.toNat.toUInt8 ||| fl) }
  let items (w : MW) (xs : Array Value) : M MW := do
    let mut w := w
    for h : i in [0:xs.size] do
      -- the text, and the table of what may be referred to
      if i &&& 0xFFFF == 0xFFFF then sizeOk (3 * w.out.size + 24 * w.refs.size)
      w ← mdump w xs[i] (lvl + 1)
    return w
  match v with
  | .int n =>
    if -0x80000000 ≤ n && n ≤ 0x7FFFFFFF then return (tag w 'i').long n
    let mut ds := #[]
    let mut m := n.natAbs
    while m > 0 do
      ds := ds.push (m % 32768)
      m := m / 32768
    let mut o := (tag w 'l').long (if n < 0 then -(ds.size : Int) else ds.size)
    for (d : Nat) in ds do o := o.raw (Ffi.leBytes d 2)
    return o
  | .float f =>
    if w.version > 1 then return (tag w 'g').raw (Ffi.leBytes (rawBits f).toNat 8)
    let s := (← reprV v).toUTF8
    return ((tag w 'f').raw ⟨#[s.size.toUInt8]⟩).raw s
  | .complex a b =>
    if w.version > 1 then return ((tag w 'y').raw (Ffi.leBytes (rawBits a).toNat 8)).raw (Ffi.leBytes (rawBits b).toNat 8)
    let mut o := tag w 'x'
    for f in [a, b] do
      let s := (← reprV (.float f)).toUTF8
      o := (o.raw ⟨#[s.size.toUInt8]⟩).raw s
    return o
  | .str s | .wide s =>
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
    let ks ← xs.mapM fun x => return ((← mdump { version := w.version, counts := w.counts, idents := w.idents } x (lvl + 1)).out, x)
    let ks := ks.qsort fun a b => bytesLt a.1 b.1
    -- sorting them takes one more reference to each
    let more ← ks.foldlM (init := w.counts) fun m (_, x) => do
      let some m := m | return none
      let k ← constKey x
      return some (m.insert k (m.getD k 0 + 1))
    items { (tag w (if v matches .set _ then '<' else '>')).long xs.size with counts := more } (ks.map (·.2))
  | _ =>
    if isCode v then
      let c ← codeOf v
      let r ← Bytecode.rawOf v
      let outer := w.counts
      if outer.isNone then
        let idents ← identsOf v {}
        w := { w with counts := some (← codeRefs idents v {}), idents }
      let ownQual := ownsQual c r w.refs[← constKey (mkText c.info.qual)]?.isSome
      let i := c.info
      w := tag w 'c'
      for n in [i.npos, i.nposonly, i.nkw, r.stack, i.flags] do w := w.long (n : Int)
      let parts := codeParts c r
      -- `co_code` is made for the occasion and kept by the code object
      w := (w.byte (if w.version ≥ 3 then Char.ofNat 0xF3 else 's')).long r.code.size |>.raw r.code
      if w.version ≥ 3 then w := { w with refs := w.refs.insert s!"code {(← idOf v)}" w.refs.size }
      -- a string that is not merged with others, known as `key` if more than one object refers to it
      let lone (w : MW) (s key : String) : M MW := do
        if let some (i : Nat) := w.refs[key]? then return (w.byte 'r').long (i : Int)
        let k ← constKey (mkText s)
        let shared := key != "" && w.version ≥ 3
        let o ← mdump { version := w.version, counts := some (({} : Std.HashMap String Nat).insert k (if shared then 2 else 1)) } (mkText s) (lvl + 1)
        let w := w.raw o.out
        return if shared then { w with refs := w.refs.insert key w.refs.size } else w
      let generic := i.name.startsWith "<generic parameters of "
      let nameKey ← if i.qual == i.name then (return s!"name {← idOf v}") else pure ""
      for h : k in [1:parts.size] do
        if k == 8 then w := w.long (i.line : Int)
        let alone : Std.HashMap String Nat := {}
        w ← match k, parts[k] with
          | 2, v@(.tuple xs) | 3, v@(.tuple xs) => do
            let key ← constKey v
            let old := w.refs[key]?
            if old.isSome then mdump w v (lvl + 1) else
              -- the tuple as such, then its names
              let shared := (w.counts.getD {}).getD key 1 > 1 || xs.isEmpty
              let mut o := w
              if w.version ≥ 3 && shared then o := { o with refs := o.refs.insert key o.refs.size }
              let high : UInt8 := if w.version ≥ 3 && shared then 0x80 else 0
              o := if w.version ≥ 4 && xs.size < 256 then (o.raw ⟨#[41 ||| high, xs.size.toUInt8]⟩) else (o.raw ⟨#[40 ||| high]⟩).long xs.size
              for x in xs do if let some s := x.text? then o ← wname o s
              pure o
          | 4, v => if r.locals.isEmpty then mdump w v (lvl + 1) else do
            let counts := w.counts
            pure { ← mdump { w with counts := some alone, version := min w.version 2 } v (lvl + 1) with counts, version := w.version }
          | 5, v@(.str s) | 5, v@(.wide s) => if nameLike s then mdump w v (lvl + 1) else lone w s s!"file {s}"
          | 6, .str s | 6, .wide s => if generic then lone w s nameKey else wname w s
          | 7, v@(.str s) | 7, v@(.wide s) =>
            if s == i.name then (if generic then lone w s nameKey else wname w s)
            else if ownQual then mdump w v (lvl + 1)
            else lone w s ""
          | _, v => mdump w v (lvl + 1)
      return { w with counts := outer }
    match ← bytesPlain? v with
    | some b => return ((tag w 's').long b.size).raw b
    | none => valueError "unmarshallable object"

-- ============================================================
-- Reading
-- ============================================================

structure MR where
  take : Nat → M ByteArray
  refs : Cell (Array Value)

/-- The code object `no` of a source compiled again for another file. -/
def recompile (o : Origin) (file : String) (no : Nat) : M Value := do
  let box ← mkCell #[]
  let mode := match o.mode with | 1 => SrcMode.eval | 2 => .single | _ => .exec
  let (tree, given) ← match o.tree with
    | some t => match ← (← unpackTree.get) (← t) mode with | some t => pure t | none => valueError "bad syntax tree"
    | none => pure (← parseSrc o.src file mode (barry := o.barry), #[])
  discard <| compileAst tree o.src
    { file, given, optimize := o.optimize, interactive := mode == .single, topAwait := o.topAwait, annotations := o.annotations, barry := o.barry, old := o.old, origin := some o, codes := some box }
  match (← box.get).find? (·.info.no == no) with
  | some c => return c.self
  | none => valueError "unknown code object"

/-- Code without a source, for another file. -/
partial def moved (c : Code) (old new : String) : M Code := do
  if c.info.file != old then return c
  let some r := c.info.raw | return c
  let consts ← r.consts.mapM fun v => do if isCode v then return (← moved (← codeOf v) old new).self else return v
  let r := { r with consts }
  codeOf (← Bytecode.build { c.info with file := new } r none)

partial def mload (r : MR) (lvl : Nat := 0) : M Value := do
  let bad {α : Type} (m : String) : M α := valueError s!"bad marshal data ({m})"
  if lvl ≥ 2000 || (← stackLow) then valueError "recursion limit exceeded"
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
  let flt : M Float := do return ofRawBits (Ffi.u64 (← need 8) 0).toUInt64
  let fstr : M Float := do
    let b ← need (← byte)
    match ← call floatT #[mkText (String.fromUTF8? b |>.getD "")] with | .float f => return f | _ => return 0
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
  | 'a' | 'A' => do let n ← size "string"; let s := latin1' (← need n); keep (mkText (if ty == 'A' then interned s else s))
  | 'z' | 'Z' => do let n ← byte; let s := latin1' (← need n); keep (mkText (if ty == 'Z' then interned s else s))
  | 'u' | 't' => do let n ← size "string"; let s ← decodeB (← need n) "utf-8" "surrogatepass"; keep (mkText (if ty == 't' then interned s else s))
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
    let nat : M Nat := do
      let n ← long
      if n < 0 then bad "code"
      return n.toNat
    let npos ← nat
    let nposonly ← nat
    let nkw ← nat
    let stack ← nat
    let flags ← nat
    let bs : M ByteArray := do match ← item "code object" with | .bytes b => return b | _ => bad "code"
    let str : M String := do match ← item "code object" with | .str s | .wide s => return s | _ => bad "code"
    let tup : M (Array Value) := do match ← item "code object" with | .tuple xs => return xs | _ => bad "code"
    let strs : M (Array String) := do (← tup).mapM fun | .str s | .wide s => return s | _ => bad "code"
    let code ← bs
    let consts ← tup
    let names ← strs
    let vars ← strs
    let kinds ← bs
    if vars.size != kinds.size then bad "code"
    let file ← str
    let name ← str
    let qual ← str
    let line ← nat
    let lines ← bs
    let excs ← bs
    fill i (← Bytecode.build { name, qual, file, line, npos, nposonly, nkw, flags, hasVar := flags &&& 4 != 0, hasKw := flags &&& 8 != 0 }
      { code, lines, excs, consts, names, stack, locals := vars.zip (kinds.data.map (·.toNat)) } none)
  | 'r' =>
    let n ← long
    let refs ← r.refs.get
    let v := if n < 0 then Value.unbound else refs[n.toNat]?.getD .unbound
    if v matches .unbound then bad "invalid reference"
    return v
  | _ => bad "unknown type code"

def mloadTop (take : Nat → M ByteArray) : M Value := do
  let v ← mload { take, refs := ← mkCell #[] }
  if v matches .dummy then typeError "NULL object in marshal data for object"
  return v
def mloadBytes (b : ByteArray) : M Value := do
  let pos ← mkCell 0
  mloadTop fun n => do
    let p ← pos.get
    pos.set (p + n)
    return Tree.cutBytes b p n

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
  ("_frozen_importlib_external", "importlib._bootstrap_external", "importlib._bootstrap_external"), ("zipimport", "zipimport", "zipimport")] ++
  frozenLib.flatMap (fun n => if n == "os" then [("os.path", "posixpath", "posixpath"), (n, n, n)] else [(n, n, n)]) ++
  [("__hello__", "__hello__", "__hello__"), ("__hello_alias__", "__hello__", "__hello__"), ("__phello_alias__", "__hello__", "__hello__"), ("__phello_alias__.spam", "__hello__", "__hello__"),
  ("__phello__", "__phello__", "__phello__"), ("__phello__.__init__", "__phello__", "<__phello__"), ("__phello__.ham", "__phello__.ham", "__phello__.ham"),
  ("__phello__.ham.__init__", "__phello__.ham", "<__phello__.ham"), ("__phello__.ham.eggs", "__phello__.ham.eggs", "__phello__.ham.eggs"), ("__phello__.spam", "__phello__.spam", "__phello__.spam"),
  ("__hello_only__", "", "")]
def frozenPkg (n : String) : Bool := ["__phello__", "__phello__.ham", "__phello_alias__"].contains n

/-- Code of a frozen module. -/
def frozenCodeOf (x : String × String × String) : M Value := do
  let src := (← frozenSource x.2.1).getD ""
  return (← libCode (if x.2.1.isEmpty then "initialized = True\nprint(\"Hello world!\")\n" else src)
    s!"<frozen {if x.2.2.isEmpty then "frozen_only" else if x.2.2.startsWith "<" then (x.2.2.drop 1).toString else x.2.2}>").self

/-- Loading of modules made of machine code (`Capi/Module.lean`): spec, name, file; module. -/
initialize createDynamic : Cell (Value → String → String → M Value) ← mkCell fun _ _ _ => raise "NotImplementedError" "extension modules are not available"
initialize execDynamic : Cell (Value → M Int) ← mkCell fun _ => return 0

/-- Hash of the files that decide how code is written, with those of `Tree.version`. -/
def dumpVersion : UInt64 := mixHash Tree.version (UInt64.ofNat (files_hash% "Marshal.lean" "../Bytecode/Assemble.lean" "../Bytecode/CodeType.lean"
  "../Bytecode/Codegen.lean" "../Bytecode/Flow.lean" "../Bytecode/Fold.lean" "../Bytecode/Jump.lean" "../Bytecode/Op.lean"))

/-- What `marshal.dumps` gives. For the code of a module in a file it is kept by the contents of the source, since installing a package writes
it in every environment: all but the name of the file, whose place comes first. -/
def dumpAll (v : Value) : M ByteArray := do
  let whole : M ByteArray := do return (← mdump {} v).out
  if !isCode v then return ← whole
  let i := (← codeOf v).info
  let some o := i.origin | whole
  if i.name != "<module>" || i.raw.isSome || o.mode != 0 || o.topAwait || o.annotations || o.barry || o.old != 0 || o.tree.isSome
    || !i.file.startsWith "/" || !i.file.endsWith ".py" then return ← whole
  let file := (← mdump { counts := some (({} : Std.HashMap String Nat).insert (← constKey (mkText i.file)) 2) } (mkText i.file)).out
  if let some b ← Tree.getShared o.src o.optimize "marshal" dumpVersion then
    let p := natAt b 0 8 false
    return b.extract 8 (8 + p) ++ file ++ b.extract (8 + p) b.size
  let b ← whole
  if ← writesPyc then if let some p := findBytes b file 0 then if (findBytes b file (p + 1)).isNone then
    Tree.putShared o.src o.optimize "marshal" dumpVersion (putNat p 8 false .empty ++ b.extract 0 p ++ b.extract (p + file.size) b.size)
  return b

def initMarshal : BaseIO Unit := do
  defMod "marshal" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "marshal" n sig g
    let ver (v : Value) : M Nat := return (max 0 (← optInt v 4)).toNat
    return [("version", .int 4),
      ← f "dumps" "value, version=, /" fun a => do
        audit "marshal.dumps" #[a[0]!, .int (← ver a[1]!)]
        let n ← ver a[1]!
        if n == 4 then return .bytes (← dumpAll a[0]!)
        return .bytes (← mdump { version := n } a[0]!).out,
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
          return Tree.cutBytes ((← bytesOf? buf).getD .empty) 0 got.toNat]
  -- the library embedded in the executable
  defMod "_embed" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_embed" n sig g
    let str (v : Value) : String := match v with | .str s | .wide s => s | _ => ""
    return [← f "is_replacement" "name, /" fun a => do
        let some n := a[0]!.text? | return .bool false
        return .bool ((← replacements.get).contains n),
      -- `compile` for `_repl`, whose lines come one after the other
      ← f "compile_typed" "source, filename, mode, flags, dont_inherit, /" fun a => pyCompile a #[] (typed := true),
      ← f "is_package" "name, /" fun a => do
        let n := str a[0]!
        if !(← embedded.get).contains n then return .none
        return .bool ((← libPackages.get).contains n),
      ← f "source" "name, /" fun a => do match (← embedded.get)[str a[0]!]? with | some s => return mkText s | none => return .none,
      ← f "code" "name, path, optimize, /" fun a => do
        let some s := (← embedded.get)[str a[0]!]? | return .none
        return (← libCode (completed (str a[0]!) s) (str a[1]!) (← index a[2]!).toNat).self,
      -- compiled code as `Tree.lean` keeps it, for the `.pyc` file with these contents
      ← f "keep" "code, data, /" fun a => do
        let some d ← bytesOf? a[1]! | return .none
        if isCode a[0]! then if ← writesPyc then
          let c ← codeOf a[0]!
          if let some o := c.info.origin then if !(← Tree.isShared o.src o.optimize) then Tree.keep c (Tree.pycKey d)
        return .none,
      -- what we write after the data of a `.pyc` file, where `marshal` does not look: it tells whether these are still what we wrote, and of what source
      ← f "mark" "code, data, /" fun a => do
        let some d ← bytesOf? a[1]! | typeError "a bytes-like object is required"
        if !isCode a[0]! then return .bytes (Tree.pycEnd d none)
        return .bytes (Tree.pycEnd d (← codeOf a[0]!).info.origin),
      ← f "find" "path, data, /" fun a => do
        let some b ← bytesOf? a[1]! | return .none
        match ← ownPyc (str a[0]!) b with
        | .code c => return c.self
        | .again src =>
          let level ← optLevel.get
          let c ← sharedCode src (str a[0]!) level
          if !(← Tree.isShared src level) then Tree.keep c (Tree.pycKey (Tree.pycData b))
          return c.self
        | .changed => return .none,
      -- for tests: a code object written and read again, `None` if it cannot be written; whether that changes nothing
      ← f "round" "code, /" fun a => do
        let c ← codeOf a[0]!
        let some b ← Tree.encode c true 5 | return .none
        let some d ← Tree.decode b none c.info.file 5 | return .bool false
        return .tuple #[d.self, .bool ((← Tree.encode d true 5) == some b), .int b.size],
      -- the modules written in Lean over a library that this system has: in CPython they are files of the library's directory
      ← f "optional" "" fun _ => do
        let names := (← nativeCond.get).toArray.qsort (·.1 < ·.1)
        mkList ((← names.filterM (·.2)).map (mkText ·.1)),
      ← f "is_optional" "name, /" fun a => do return .bool ((← nativeCond.get).contains (str a[0]!)),
      ← f "names" "" fun _ => do
        let lib ← embedded.get
        mkList (lib.toArray.map fun x => mkText x.1)]
  defMod "_imp" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_imp" n sig g
    let name (v : Value) : M String := do match v.prim with | .str s | .wide s => return s | _ => typeError s!"argument must be str, not {← typeName v}"
    let find (n : String) : M (Option (String × String × String)) := do
      -- what the start needs stays when frozen modules are off
      if !(← useFrozen) && n != "_frozen_importlib" && n != "_frozen_importlib_external" && n != "zipimport" then return none
      match frozen.find? (·.1 == n) with
      | some x => if x.2.1.isEmpty then return some x else return if (← frozenSource x.2.1).isSome then some x else none
      | none => return none
    let err (n m : String) : M Value := do
      throw (← mkExcF (excT "ImportError") #[mkText m] (Dict.ofStrs [("msg", mkText m), ("name", mkText n)]))
    let builtinMod (n : String) : M Value := do
      match n with
      | "sys" => return .module sysD
      | "builtins" => return .module builtinsD
      | _ =>
        let some init := ← native? n | return .none
        let d ← newModule n none false
        for (k, v) in (← init).items do if let some k := k.text? then modDict d (·.setStr k v)
        return .module d
    return [("check_hash_based_pycs", .str "default"),
      ← f "extension_suffixes" "" fun _ => mkList (extSuffixes.toArray.map mkText),
      ← f "lock_held" "" fun _ => return .bool ((← Ffi.importLock.get).2 > 0),
      ← f "acquire_lock" "" fun _ => do Ffi.acquireImport; return .none,
      ← f "release_lock" "" fun _ => do
        if (← Ffi.importLock.get).2 == 0 then raise "RuntimeError" "not holding the import lock"
        Ffi.releaseImport
        return .none,
      ← f "is_builtin" "name, /" fun a => do
        let n ← name a[0]!
        if n == "sys" || n == "builtins" then return .int (-1)
        return .int (if (← native? n).isSome then 1 else 0),
      ← f "is_frozen" "name, /" fun a => do return .bool (← find (← name a[0]!)).isSome,
      ← f "is_frozen_package" "name, /" fun a => do
        let n ← name a[0]!
        if (← find n).isNone then return ← err n s!"No such frozen object named {strRepr n}"
        return .bool (frozenPkg n),
      ← f "find_frozen" "name, /, *, withdata=" fun a => do
        let n ← name a[0]!
        let some x ← find n | return .none
        let data ← if ← optBool a[1]! false then pure (Value.bytes (← mdump {} (← frozenCodeOf x)).out) else pure .none
        return .tuple #[data, .bool (frozenPkg n), if x.2.2.isEmpty then .none else mkText x.2.2],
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
        frozenCodeOf x,
      ← f "init_frozen" "name, /" fun a => do
        let n ← name a[0]!
        let some x ← find n | return .none
        -- in the module of that name, if there is one
        let d ← match (← rdDict sysModules).getStr? n with
          | some (.module d) => pure d
          | _ => do
            let d ← newModule n none (frozenPkg n)
            modDict sysModules (·.setStr n (.module d))
            pure d
        if frozenPkg n then let path ← mkList #[]; modDict d (·.setStr "__path__" path)
        discard <| runModule (← codeOf (← frozenCodeOf x)) d
        modDict d (·.setStr "__origname__" (if x.2.2.isEmpty then .none else mkText x.2.2))
        return .module d,
      ← f "_frozen_module_names" "" fun _ => do mkList (((if ← useFrozen then frozen else frozen.take 3).map fun x => mkText x.1).toArray),
      ← f "_override_frozen_modules_for_tests" "override, /" fun a => do frozenOverride.set (← index a[0]!); return .none,
      ← f "_override_multi_interp_extensions_check" "override, /" fun a => do
        let i ← curInterp.get
        if i.id == 0 then raise "RuntimeError" "_imp._override_multi_interp_extensions_check() cannot be used in the main interpreter"
        curInterp.set { i with override := ← cInt a[0]! }
        return .int i.override,
      ← f "create_builtin" "spec, /" fun a => do
        let n ← name (← getattr a[0]! "name")
        if (← native? n).isSome then if let some m := (← rdDict sysModules).getStr? n then return m
        builtinMod n,
      ← f "exec_builtin" "mod, /" fun a => do
        if let some (.str n) := ← tryAttr a[0]! "__name__" then if let some f := (← nativeExec.get)[n]? then f  -- one form: names of modules
        return .int 0,
      ← f "create_dynamic" "spec, file=, /" fun a => do
        let n ← name (← getattr a[0]! "name")
        let file ← name (← getattr a[0]! "origin")
        if n.contains '\x00' || file.contains '\x00' then valueError "embedded null character"
        (← createDynamic.get) a[0]! n file,
      ← f "exec_dynamic" "mod, /" fun a => do return .int (← (← execDynamic.get) a[0]!),
      ← f "_fix_co_filename" "code, path, /" fun a => do
        if !isCode a[0]! then typeError s!"_fix_co_filename() argument 1 must be code, not {← typeName a[0]!}"
        let file ← name a[1]!
        let c ← codeOf a[0]!
        if c.info.file != file then
          let v ← match c.info.origin with
            | some o => recompile o file c.info.no
            | none => pure (← moved c c.info.file file).self
          if let (.obj _ _ (.opq u), .obj _ _ (.opq w)) := (a[0]!, v) then (u.ref Code).set (← (w.ref Code).get)
        return .none,
      ← f "source_hash" "key, source" fun a => do
        let some b ← bytesOf? a[1]! | typeError s!"a bytes-like object is required, not '{← typeName a[1]!}'"
        return .bytes (Ffi.leBytes (sip13 (UInt64.ofInt (← index a[0]!)) 0 b).toNat 8)]

initialize
  initMarshal
  pycHooks.set (some { loads := mloadBytes, dumps := dumpAll })

end LeanPython.VM
