/- `_sre`: matcher for the code produced by CPython's `re._compiler`. -/
import LeanPython.VM.Lib.SreMatch
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (CmpOp)

-- ============================================================
-- Python objects
-- ============================================================

structure Pat where
  pattern : Value
  flags : Int
  code : Array Nat
  /-- Made at the first search: many patterns are compiled when a module is imported, and few are used. -/
  later : Thunk Sre.Prog
  groups : Nat
  groupindex : Value
  indexgroup : Value
  /-- Pattern on bytes; `none` when it matches both. -/
  bytes : Option Bool
instance : Nonempty Pat := ⟨⟨.none, 0, #[], default, 0, .none, .none, none⟩⟩

structure Mat where
  pat : Value
  string : Value
  subj : Subj
  isBytes : Bool
  pos : Nat
  endpos : Nat
  start : Nat
  stop : Nat
  marks : Sre.Marks
instance : Nonempty Mat := ⟨⟨.none, .none, default, false, 0, 0, 0, 0, default⟩⟩

structure Tmpl where
  literal : Value
  /-- Group and the text after it. -/
  items : Array (Nat × Value)
instance : Nonempty Tmpl := ⟨⟨.none, #[]⟩⟩
structure Scan where
  pat : Value
  string : Value
  start : Nat
  endpos : Nat
  pos : Nat
  advance : Bool := false
  done : Bool := false
  /-- A mutable subject keeps its size for as long as the scanner lives. -/
  token : Option U := none
instance : Nonempty Scan := ⟨⟨.none, .none, 0, 0, 0, false, false, none⟩⟩

initialize patternT : Value ← mkCls "re" "Pattern" (weak := true) (final := true)
initialize matchT : Value ← mkCls "re" "Match" (final := true)
initialize templateT : Value ← mkCls "_sre" "SRE_Template" (final := true)
initialize scannerT : Value ← mkCls "_sre" "SRE_Scanner" (final := true)
/-- The last texts searched, as `re` reads them. Invariant: the second part is what `subject` makes of the first; both are values that nothing changes, and an entry is used for a text that is equal. A short one has its own place: a parser looks at such between two places of its long text. -/
initialize lastSubj : Cell (Array (String × Subj)) ← mkCell #[]
initialize lastShort : Cell (String × Subj) ← mkCell ("", .narrow .empty)

/-- Characters of a string or buffer; whether it is bytes; what keeps the buffer in use. -/
def subject (v : Value) : M (Subj × Bool × Option U) := do
  match v.prim with
  | .str s =>
    let short := s.utf8ByteSize < 128
    if short then
      if s.utf8ByteSize < 16 then if s.utf8ByteSize == s.length then return (.narrow s.toUTF8, false, none)
      let (t, x) ← lastShort.get
      if t == s then return (x, false, none)
    else if let some (_, x) := (← lastSubj.get).find? fun (t, _) => t == s then return (x, false, none)
    let x := if s.utf8ByteSize == s.length then Subj.narrow s.toUTF8 else .wide (s.foldl (fun a c => a.push (ordC c)) (Array.mkEmpty s.length))
    if short then lastShort.set (s, x) else lastSubj.modify (recentPut · s x)
    return (x, false, none)
  | .bytes b => return (.narrow b, true, none)
  | _ => match ← bufPlain? v with
    | some m => return (.narrow (← m.bytes), true, m.token)
    | none => typeError s!"expected string or bytes-like object, got '{← typeName v}'"

def rdPat (v : Value) : M Pat := do
  if !isCls (typeOf v) patternT then typeError s!"expected a pattern object, not '{← typeName v}'"
  (← payload Pat v).get

structure Run where
  p : Pat
  subj : Subj
  isBytes : Bool
  pos : Nat
  endpos : Nat
  /-- The subject, when it is exactly a `str` or `bytes`: its whole slice is itself. -/
  whole : Value := .unbound
  /-- As long as this is held, a mutable subject keeps its size. -/
  token : Option U := none
def startRun (pv s : Value) (pos : Int := 0) (endpos : Int := 0x7FFFFFFFFFFFFFFF) : M Run := do
  let p ← rdPat pv
  let (subj, isBytes, token) ← subject s
  if p.bytes == some false && isBytes then typeError "cannot use a string pattern on a bytes-like object"
  if p.bytes == some true && !isBytes then typeError "cannot use a bytes pattern on a string-like object"
  let n := subj.size
  let e := (min (max endpos 0) n).toNat
  let i := (min (max pos 0) n).toNat
  return { p, subj, isBytes, pos := i, endpos := e, whole := if s matches .str _ | .bytes _ then s else .unbound, token }
def Run.slice (r : Run) (i j : Nat) : Value :=
  if i == 0 && j == r.subj.size && !(r.whole matches .unbound) then r.whole else if r.isBytes then .bytes (r.subj.bytes i j) else .str (r.subj.str i j)
def Run.group (r : Run) (a : Array Nat) (g : Nat) (d : Value) : Value :=
  match Sre.Marks.span { a } g with | some (i, j) => r.slice i j | none => d
def Run.ctx (r : Run) (all : Bool := false) (advance : USize := Sre.NOWHERE) : Sre.Ctx := { prog := r.p.later.get, s := r.subj, stop := r.endpos.toUSize, all, advance }
def Run.mat (r : Run) (pv s : Value) (b e : USize) (a : Array Nat) (last : Nat) : Mat :=
  { pat := pv, string := s, subj := r.subj, isBytes := r.isBytes, pos := r.pos, endpos := r.endpos, start := b.toNat, stop := e.toNat, marks := { a, last } }

def Mat.span (m : Mat) (g : Nat) : Int × Int :=
  if g == 0 then (m.start, m.stop) else
  match m.marks.span (g - 1) with
  | some (i, j) => (i, j)
  | none => (-1, -1)
def Mat.text (m : Mat) (g : Nat) (d : Value := .none) : Value :=
  let (i, j) := m.span g
  if i < 0 then d else if i == 0 && j == m.subj.size && m.string matches .str _ | .bytes _ then m.string else if m.isBytes then .bytes (m.subj.bytes i.toNat j.toNat) else .str (m.subj.str i.toNat j.toNat)
def Mat.group (m : Mat) (v : Value) : M Nat := do
  let p ← rdPat m.pat
  let bad {α : Type} : M α := indexError "no such group"
  let n ← match ← index? v with
    | some n => pure n
    | none =>
      let .dict d := p.groupindex.prim | bad
      match ← dictGet? (← rdDict d) v with
      | some x => index x
      | none => bad
  if n < 0 || n > p.groups then bad
  return n.toNat

/-- Replacement string or template object. -/
def getTemplate (pv t : Value) : M (Value ⊕ Tmpl) := do
  let lit ← match t.prim with
    | .str s => pure !(s.any (fun (c : Char) => c == '\\'))
    | .bytes b => pure !(b.data.contains 92)
    | _ => match ← bytesOf? t with | some b => pure !(b.data.contains 92) | none => pure false
  if lit then return .inl t
  let r ← call (← getattr (← importModule "re") "_compile_template") #[pv, t]
  if !isCls (typeOf r) templateT then raise "RuntimeError" s!"the result of compiling a replacement string is {← typeName r}, not a re.Template object"
  let x ← (← payload Tmpl r).get
  return if x.items.isEmpty then .inl x.literal else .inr x

/-- Joins pieces of the kind of the subject. -/
def joinPieces (isBytes : Bool) (xs : Array Value) : M Value := do
  if isBytes then
    let mut out := ByteArray.empty
    for x in xs, i in [0:xs.size] do
      match ← bytesOf? x with
      | some b => out := out ++ b
      | none => typeError s!"sequence item {i}: expected a bytes-like object, {← typeName x} found"
    return .bytes out
  let mut out := ""
  for x in xs, i in [0:xs.size] do
    match x.prim with
    | .str s => out := out ++ s
    | _ => typeError s!"sequence item {i}: expected str instance, {← typeName x} found"
  return .str out
def expandT (t : Tmpl) (m : Mat) : M Value := do
  let mut xs := #[t.literal]
  for (g, lit) in t.items do
    match m.text g with
    | .none => pure ()
    | v => xs := xs.push v
    if !(lit matches .none) then xs := xs.push lit
  joinPieces m.isBytes xs

def subx (pv repl s : Value) (count : Int) : M (Value × Nat) := do
  let callable ← isCallable repl
  let t ← if callable then pure (.inl repl) else getTemplate pv repl
  let r ← startRun pv s
  if count < 0 then return (whole s r, 0)
  let most := count.toNat.toUSize
  -- a text or bytes in place of each match
  match r.subj, t with
  | .narrow b, .inl (.str x) => if !r.isBytes && isAsciiS x then
      let (out, n) := Sre.replaceA r.ctx b x most
      return (if n == 0 then whole s r else .str out, n)
  | .narrow b, .inl (.bytes x) => if r.isBytes then
      let (out, n) := Sre.replace r.ctx b x 0 most 0 (.emptyWithCapacity b.size)
      return (if n == 0 then whole s r else .bytes out, n)
  | _, _ => pure ()
  let mut out := #[]
  let mut n : Nat := 0
  let mut i := 0
  let mut c := r.ctx
  while count == 0 || (n : Int) < count do
    let .yes b e a last := Sre.search c i | break
    if i < b then out := out.push (r.slice i.toNat b.toNat)
    let item ← if callable then do call repl #[← mkInst matchT (r.mat pv s b e a last)] else match t with
      | .inl v => pure v
      | .inr t => expandT t (r.mat pv s b e a last)
    if !(item matches .none) then out := out.push item
    c := c.after b e
    i := e
    n := n + 1
  if n == 0 then
    -- the subject itself, as a plain string
    match s with
    | .str _ | .bytes _ => return (s, 0)
    | _ => pure ()
  if i.toNat < r.endpos then out := out.push (r.slice i.toNat r.endpos)
  let all ← joinPieces r.isBytes out
  -- the functions called for the matches found the subject in use
  Gc.hold r.token
  return (all, n)
where
  whole (s : Value) (r : Run) : Value := if s matches .str _ | .bytes _ then s else r.slice 0 r.endpos

def initSre : BaseIO Unit := do
  regStatic templateT "__new__" fun _ _ => typeError "cannot create '_sre.SRE_Template' instances"
  let t := patternT
  regStatic t "__new__" fun _ _ => typeError "cannot create 're.Pattern' instances"
  regStatic scannerT "__new__" fun _ _ => typeError "cannot create '_sre.SRE_Scanner' instances"
  regStatic matchT "__new__" fun _ _ => typeError "cannot create 're.Match' instances"
  let one (n : String) (f : Run → Sre.Hit) : BaseIO Unit := regS t n "string, pos=, endpos=" fun v a => do
    let r ← startRun v a[0]! (← match a[1]! with | .unbound => pure 0 | x => ssize x) (← match a[2]! with | .unbound => pure 0x7FFFFFFFFFFFFFFF | x => ssize x)
    match f r with
    | .yes b e m last => mkInst matchT (r.mat v a[0]! b e m last)
    | .no => return .none
  one "match" fun r => Sre.matchAt r.ctx r.pos.toUSize
  one "fullmatch" fun r => Sre.matchAt (r.ctx (all := true)) r.pos.toUSize
  one "search" fun r => Sre.search r.ctx r.pos.toUSize
  let posArg (x : Value) (d : Int) : M Int := match x with | .unbound => pure d | x => ssize x
  regS t "findall" "string, pos=, endpos=" fun v a => do
    let r ← startRun v a[0]! (← posArg a[1]! 0) (← posArg a[2]! 0x7FFFFFFFFFFFFFFF)
    if r.pos > r.endpos then return ← mkList #[]
    mkList (match r.p.groups with
      | 0 => Sre.eachHit r.ctx (fun out b e _ => out.push (r.slice b.toNat e.toNat)) r.pos.toUSize 0 #[]
      | 1 => Sre.eachHit r.ctx (fun out _ _ a => out.push (r.group a 0 (r.slice 0 0))) r.pos.toUSize 0 #[]
      | n => Sre.eachHit r.ctx (fun out _ _ a => out.push (.tuple ((Array.range n).map fun k => r.group a k (r.slice 0 0)))) r.pos.toUSize 0 #[])
  let scanner (v : Value) (a : Array Value) : M Value := do
    let r ← startRun v a[0]! (← posArg a[1]! 0) (← posArg a[2]! 0x7FFFFFFFFFFFFFFF)
    mkInst scannerT ({ pat := v, string := a[0]!, start := r.pos, endpos := r.endpos, pos := r.pos, token := r.token } : Scan)
  let step (sv : Value) (search : Bool) : M Value := do
    let c ← payload Scan sv
    let s ← c.get
    if s.done then return .none
    let r ← startRun s.pat s.string s.start s.endpos
    let ctx := r.ctx (advance := if s.advance then s.pos.toUSize else Sre.NOWHERE)
    match if search then Sre.search ctx s.pos.toUSize else Sre.matchAt ctx s.pos.toUSize with
    | .no => c.modify ({ · with done := true }); return .none
    | .yes b e m last =>
      c.modify ({ · with pos := e.toNat, advance := e == b })
      mkInst matchT (r.mat s.pat s.string b e m last)
  regS t "scanner" "string, pos=, endpos=" scanner
  regS t "finditer" "string, pos=, endpos=" fun v a => do
    let s ← scanner v a
    mkIter "callable_iterator" (.call (← fnV "search" fun _ _ => step s true) .none)
  regS scannerT "match" "" fun v _ => step v false
  regS scannerT "search" "" fun v _ => step v true
  regGet scannerT "pattern" fun v => return (← (← payload Scan v).get).pat
  regS t "sub" "repl, string, count=" fun v a => do return (← subx v a[0]! a[1]! (← posArg a[2]! 0)).1
  regS t "subn" "repl, string, count=" fun v a => do let (r, n) ← subx v a[0]! a[1]! (← posArg a[2]! 0); return .tuple #[r, .int n]
  regS t "split" "string, maxsplit=" fun v a => do
    let r ← startRun v a[0]!
    let mx ← posArg a[1]! 0
    if mx < 0 then return ← mkList #[r.slice 0 r.endpos]
    let (out, last) := Sre.eachHit r.ctx (fun (out, last) b e a =>
      let out := out.push (r.slice last b.toNat)
      ((List.range r.p.groups).foldl (fun out k => out.push (r.group a k .none)) out, e.toNat)) 0 mx.toNat.toUSize ((#[], 0) : Array Value × Nat)
    mkList (out.push (r.slice last r.endpos))
  regGet t "pattern" (fun v => return (← rdPat v).pattern) none true
  regGet t "flags" (fun v => return .int (← rdPat v).flags) none true
  regGet t "groups" (fun v => return .int (← rdPat v).groups) none true
  regGet t "groupindex" fun v => do
    let p ← rdPat v
    return .mproxy p.groupindex
  for c in [patternT, matchT] do
    regS c "__copy__" "" fun v _ => return v
    regS c "__deepcopy__" "memo, /" fun v _ => return v
    regClass c "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  let same (a b : Value) : M Bool := do
    let x ← rdPat a; let y ← rdPat b
    return x.flags == y.flags && x.bytes == y.bytes && x.groups == y.groups && x.code == y.code && (← eqv x.pattern y.pattern)  -- read anyway: patterns are texts
  regS t "__eq__" "other, /" fun v a => do if !isCls (typeOf a[0]!) patternT then return .notImpl else return .bool ((← v.is a[0]!) || (← same v a[0]!))
  regS t "__ne__" "other, /" fun v a => do if !isCls (typeOf a[0]!) patternT then return .notImpl else return .bool !((← v.is a[0]!) || (← same v a[0]!))
  regS t "__hash__" "" fun v _ => do
    let p ← rdPat v
    return .int ((← hashV p.pattern) ^^^ hash p.code ^^^ hash p.flags).toInt64.toInt
  regS t "__repr__" "" fun v _ => do
    let p ← rdPat v
    let names := [("re.IGNORECASE", 2), ("re.LOCALE", 4), ("re.MULTILINE", 8), ("re.DOTALL", 16), ("re.VERBOSE", 64), ("re.DEBUG", 128), ("re.ASCII", 256)]
    let mut fl := p.flags.toNat
    if p.bytes != some true && fl &&& (4 ||| 256 ||| 32) == 32 then fl := fl - 32
    let mut out := #[]
    for (n, k) in names do if fl &&& k != 0 then out := out.push n; fl := fl - k
    if fl != 0 then out := out.push s!"0x{String.ofList (Nat.toDigits 16 fl)}"
    let s ← reprV p.pattern
    let s := (s.take 200).toString
    return .str (if out.isEmpty then s!"re.compile({s})" else s!"re.compile({s}, {"|".intercalate out.toList})")
  -- match objects
  let mt := matchT
  let md (v : Value) : M Mat := do
    let m ← (← payload Mat v).get
    -- the text of a mutable subject is the present one
    if m.string matches .str _ | .bytes _ then return m
    return { m with subj := (← subject m.string).1 }
  reg mt "group" fun a _ => do
    let m ← md a[0]!
    match a.size with
    | 1 => return m.text 0
    | 2 => return m.text (← m.group a[1]!)
    | _ => return .tuple (← (a.extract 1 a.size).mapM fun x => do return m.text (← m.group x))
  regS mt "__getitem__" "key, /" fun v a => do let m ← md v; return m.text (← m.group a[0]!)
  let groupsOf (m : Mat) : M Nat := return (← rdPat m.pat).groups
  regS mt "groups" "default=" fun v a => do
    let m ← md v
    return .tuple ((Array.range (← groupsOf m)).map fun g => m.text (g + 1) (dUnb a[0]! .none))
  regS mt "groupdict" "default=" fun v a => do
    let m ← md v
    let p ← rdPat m.pat
    let r ← mkU Dict.empty
    if let .dict d := p.groupindex.prim then for (k, g) in (← rdDict d).items do dictSetR r k (m.text (← index g).toNat (dUnb a[0]! .none))
    return .dict r
  let grp (m : Mat) (x : Value) : M Nat := match x with | .unbound => pure 0 | x => m.group x
  regS mt "start" "group=, /" fun v a => do let m ← md v; return .int (m.span (← grp m a[0]!)).1
  regS mt "end" "group=, /" fun v a => do let m ← md v; return .int (m.span (← grp m a[0]!)).2
  regS mt "span" "group=, /" fun v a => do let m ← md v; let (i, j) := m.span (← grp m a[0]!); return .tuple #[.int i, .int j]
  regS mt "expand" "template" fun v a => do
    let m ← md v
    match ← getTemplate m.pat a[0]! with
    | .inl x => return x
    | .inr t => expandT t m
  regGet mt "pos" (fun v => return .int (← md v).pos) none true
  regGet mt "endpos" (fun v => return .int (← md v).endpos) none true
  regGet mt "string" (fun v => return (← md v).string) none true
  regGet mt "re" (fun v => return (← md v).pat) none true
  regGet mt "lastindex" fun v => do let m ← md v; return if m.marks.last > 0 then .int m.marks.last else .none
  regGet mt "lastgroup" fun v => do
    let m ← md v
    if m.marks.last == 0 then return .none
    match (← rdPat m.pat).indexgroup.prim with
    | .tuple t => return t[m.marks.last]?.getD .none
    | _ => return .none
  regGet mt "regs" fun v => do
    let m ← md v
    return .tuple ((Array.range ((← groupsOf m) + 1)).map fun g => let (i, j) := m.span g; .tuple #[.int i, .int j])
  regS mt "__repr__" "" fun v _ => do
    let m ← md v
    return .str s!"<re.Match object; span=({m.start}, {m.stop}), match={← reprV (m.text 0)}>"
  defMod "_sre" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_sre" n sig g
    let ch (v : Value) : M Nat := do return (← index v).toNat
    return [("copyright", .str " SRE 2.2.2 Copyright (c) 1997-2002 by Secret Labs AB "), ("MAGIC", .int 20221023),
      ("CODESIZE", .int 4), ("MAXREPEAT", .int 4294967295), ("MAXGROUPS", .int 1073741823),
      ← f "getcodesize" "" fun _ => return .int 4,
      ← f "ascii_iscased" "character, /" fun a => do let n ← ch a[0]!; return .bool (n < 128 && (chrN n).isAlpha),
      ← f "unicode_iscased" "character, /" fun a => do let n ← ch a[0]!; return .bool (Uni.sreLower n != n || ordC (Uni.mapCase Uni.tUpper.get (chrN n)).front != n),
      ← f "ascii_tolower" "character, /" fun a => do return .int (Sre.lowerA (← ch a[0]!)),
      ← f "unicode_tolower" "character, /" fun a => do return .int (Uni.sreLower (← ch a[0]!)),
      ← f "compile" "pattern, flags, code, groups, groupindex, indexgroup" fun a => do
        let .list l := a[2]!.prim | typeError s!"compile() argument 'code' must be list, not {← typeName a[2]!}"
        if !(a[4]!.prim matches .dict _) then typeError s!"compile() argument 'groupindex' must be dict, not {← typeName a[4]!}"
        if !(a[5]!.prim matches .tuple _) then typeError s!"compile() argument 'indexgroup' must be tuple, not {← typeName a[5]!}"
        let code ← (← rdList l).mapM fun v => do
          let n ← index v
          if n < 0 || n > 4294967295 then raise "OverflowError" "regular expression code size limit exceeded"
          return n.toNat
        if code.isEmpty then raise "RuntimeError" "invalid SRE code"
        let b ← match a[0]!.prim with
          | .none => pure none
          | .str _ => pure (some false)
          | _ => pure (some true)
        let groups := (← index a[3]!).toNat
        -- a narrow subject of a pattern on texts is in ASCII
        let some met := Sre.walk code | raise "RuntimeError" "invalid SRE code"
        let later := Thunk.mk fun _ => (Sre.build code met groups (if b == some false then 128 else 256)).getD default
        mkInst patternT ({ pattern := a[0]!, flags := ← index a[1]!, code, later, groups, groupindex := a[4]!, indexgroup := a[5]!, bytes := b } : Pat),
      ← f "template" "pattern, template, /" fun a => do
        let xs ← toArr a[1]!
        if xs.size % 2 != 1 then typeError "invalid template"
        let mut items := #[]
        for k in [0:xs.size / 2] do
          let .int g := xs[2 * k + 1]!.prim | typeError "an integer is required"
          if g < 0 then typeError "invalid template"
          let lit := xs[2 * k + 2]!
          let empty ← match lit with | .none => pure true | v => do pure ((← pyLen v) == 0)
          items := items.push (g.toNat, if empty then .none else lit)
        mkInst templateT ({ literal := xs[0]!, items } : Tmpl)]

initialize initSre

end LeanPython.VM
