/- `_sre`: matcher for the code produced by CPython's `re._compiler`. -/
import LeanPython.VM.Memview
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (CmpOp)

/-- Characters of a subject: one byte each, or code points. -/
inductive Subj where
  | narrow (b : ByteArray)
  | wide (a : Array Nat)
instance : Inhabited Subj := ⟨.narrow .empty⟩
@[inline] def Subj.size : Subj → Nat | .narrow b => b.size | .wide a => a.size
@[inline] def Subj.get (s : Subj) (i : Nat) : Nat := match s with | .narrow b => (b.get! i).toNat | .wide a => a[i]!
def Subj.str (s : Subj) (i j : Nat) : String := match s with
  | .narrow b => (String.fromUTF8? (b.extract i j)).getD ""
  | .wide a => (a.extract i j).foldl (fun s n => s.push (chrN n)) ""
def Subj.bytes (s : Subj) (i j : Nat) : ByteArray := match s with | .narrow b => b.extract i j | .wide _ => .empty

namespace Sre

/-- Repetition being matched: position of its arguments, number of items matched so far, where the last one began. -/
inductive Rep where
  | nil
  | mk (p : Nat) (count : Int) (last : Option Nat) (prev : Rep)
deriving Inhabited

structure Marks where
  a : Array Int
  last : Int := -1
deriving Inhabited

/-- What to try when the current path fails. -/
inductive Choice where
  | goto (pc ptr : Nat) (m : Marks) (r : Rep)
  /-- Greedy repetition of one character: tail, start, number to give back next, minimum. -/
  | one (tail base n min : Nat) (m : Marks) (r : Rep)
  /-- Lazy one: item, tail, position, remaining number. -/
  | lazy (item tail ptr left : Nat) (m : Marks) (r : Rep)
  | branch (p ptr : Nat) (m : Marks) (r : Rep)
  /-- Body of a repetition failed at its last count: go on with the tail. -/
  | tail (pc ptr : Nat) (m : Marks) (r : Rep)
  /-- Lazy repetition: try the body once more. -/
  | body (p ptr : Nat) (count : Int) (m : Marks) (prev : Rep) (last : Option Nat) (max : Nat)
deriving Inhabited

structure Ctx where
  code : Array Nat
  s : Subj
  stop : Nat
  all : Bool := false
  /-- An empty match here does not count. -/
  advance : Option Nat := none
deriving Inhabited

def maxRep : Nat := 4294967295

def lowerA (n : Nat) : Nat := if 65 ≤ n && n ≤ 90 then n + 32 else n
def upperA (n : Nat) : Nat := if 97 ≤ n && n ≤ 122 then n - 32 else n
def upperU (n : Nat) : Nat :=
  if n < 128 then upperA n else
  let s := Uni.mapCase Uni.tUpper.get (chrN n)
  if s.length == 1 then ordC s.front else n
def isLineU (n : Nat) : Bool := (10 ≤ n && n ≤ 13) || (0x1C ≤ n && n ≤ 0x1E) || n == 0x85 || n == 0x2028 || n == 0x2029
def alnumA (n : Nat) : Bool := (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)
def wordA (n : Nat) : Bool := alnumA n || n == 95
def wordU (n : Nat) : Bool := if n < 128 then wordA n else Uni.alnum n

def category (c n : Nat) : Bool :=
  let r := match c / 2 with
    | 0 => 48 ≤ n && n ≤ 57
    | 1 => n == 32 || (9 ≤ n && n ≤ 13)
    | 2 => wordA n
    | 3 => n == 10
    | 4 => wordA n
    | 5 => if n < 128 then 48 ≤ n && n ≤ 57 else Uni.decimalP n
    | 6 => if n < 128 then n == 32 || (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 31) else isSpace (chrN n)
    | 7 => wordU n
    | _ => isLineU n
  r != (c % 2 == 1)

partial def charset (code : Array Nat) (i n : Nat) (ok : Bool := true) : Bool :=
  match code[i]! with
  | 0 => !ok
  | 16 => if code[i + 1]! == n then ok else charset code (i + 2) n ok
  | 8 => if category code[i + 1]! n then ok else charset code (i + 2) n ok
  | 9 => if n < 256 && (code[i + 1 + n / 32]! >>> (n % 32)) &&& 1 == 1 then ok else charset code (i + 9) n ok
  | 22 => if code[i + 1]! ≤ n && n ≤ code[i + 2]! then ok else charset code (i + 3) n ok
  | 42 =>
    let u := upperU n
    if (code[i + 1]! ≤ n && n ≤ code[i + 2]!) || (code[i + 1]! ≤ u && u ≤ code[i + 2]!) then ok else charset code (i + 3) n ok
  | 21 => charset code (i + 1) n (!ok)
  | 10 =>
    let cnt := code[i + 1]!
    let blocks := i + 2 + 64
    if n < 0x10000 && (let block := (code[i + 2 + n / 256 / 4]! >>> (8 * (n / 256 % 4))) % 256
        (code[blocks + (block * 256 + n % 256) / 32]! >>> (n % 32)) &&& 1 == 1) then ok
    else charset code (blocks + cnt * 8) n ok
  | _ => false

/-- Does the one-character instruction at `pc` accept `n`? `none` for other instructions. -/
@[inline] def oneChar (code : Array Nat) (pc n : Nat) : Option Bool :=
  match code[pc]! with
  | 16 => some (n == code[pc + 1]!)
  | 20 => some (n != code[pc + 1]!)
  | 13 => some (charset code (pc + 2) n)
  | 2 => some (n != 10)
  | 3 => some true
  | 8 => some (category code[pc + 1]! n)
  | 32 => some (lowerA n == code[pc + 1]!)
  | 33 => some (lowerA n != code[pc + 1]!)
  | 40 => some (Uni.sreLower n == code[pc + 1]!)
  | 41 => some (Uni.sreLower n != code[pc + 1]!)
  | 36 => some (n == code[pc + 1]! || lowerA n == code[pc + 1]! || upperA n == code[pc + 1]!)
  | 37 => some !(n == code[pc + 1]! || lowerA n == code[pc + 1]! || upperA n == code[pc + 1]!)
  | 31 => some (charset code (pc + 2) (lowerA n))
  | 39 => some (charset code (pc + 2) (Uni.sreLower n))
  | 35 => some (charset code (pc + 2) (lowerA n) || charset code (pc + 2) (upperA n))
  | _ => none
/-- Position after a one-character instruction. -/
@[inline] def afterChar (code : Array Nat) (pc : Nat) : Nat :=
  match code[pc]! with | 2 | 3 => pc + 1 | 13 | 31 | 35 | 39 => pc + 1 + code[pc + 1]! | _ => pc + 2

def at_ (c : Ctx) (k ptr : Nat) : Bool :=
  let bound (w : Nat → Bool) : Bool :=
    if c.stop == 0 then false else (ptr > 0 && w (c.s.get (ptr - 1))) != (ptr < c.stop && w (c.s.get ptr))
  match k with
  | 0 | 2 => ptr == 0
  | 1 => ptr == 0 || c.s.get (ptr - 1) == 10
  | 3 | 8 => bound wordA
  | 4 | 9 => c.stop != 0 && !bound wordA
  | 5 => ptr == c.stop || (ptr + 1 == c.stop && c.s.get ptr == 10)
  | 6 => ptr == c.stop || c.s.get ptr == 10
  | 7 => ptr == c.stop
  | 10 => bound wordU
  | 11 => c.stop != 0 && !bound wordU
  | _ => false

partial def countOne (c : Ctx) (pc ptr lim : Nat) : Nat :=
  if ptr < lim && oneChar c.code pc (c.s.get ptr) == some true then countOne c pc (ptr + 1) lim else ptr

def sameText (c : Ctx) (i j ptr : Nat) (f : Nat → Nat) : Bool :=
  ptr + (j - i) ≤ c.stop && (List.range (j - i)).all fun k => f (c.s.get (i + k)) == f (c.s.get (ptr + k))

mutual

/-- Match from `pc`; with `failed` go to the last choice instead. Returns the end and the groups. -/
partial def go (c : Ctx) (failed : Bool) (pc ptr : Nat) (m : Marks) (r : Rep) (st : List Choice) : Option (Nat × Marks) :=
  let code := c.code
  if failed then
    match st with
    | [] => none
    | .goto pc ptr m r :: st | .tail pc ptr m r :: st => go c false pc ptr m r st
    | .one tail base n lo m r :: st =>
      -- skip lengths after which the tail cannot start
      let n := if code[tail]! == 16 then skipBack c code[tail + 1]! base n lo else some n
      match n with
      | none => go c true 0 0 m r st
      | some n => go c false tail (base + n) m r (if n > lo then .one tail base (n - 1) lo m r :: st else st)
    | .lazy item tail ptr left m r :: st =>
      if left == 0 || ptr ≥ c.stop then go c true 0 0 m r st else
      match itemOnce c item ptr m r with
      | some p => go c false tail p m r (.lazy item tail p (if left == maxRep then left else left - 1) m r :: st)
      | none => go c true 0 0 m r st
    | .branch p ptr m r :: st =>
      if code[p]! == 0 then go c true 0 0 m r st
      else go c false (p + 1) ptr m r (.branch (p + code[p]!) ptr m r :: st)
    | .body p ptr count m prev last max :: st =>
      if (count ≥ max && max != maxRep) || last == some ptr then go c true 0 0 m prev st
      else go c false (p + 3) ptr m (.mk p count (some ptr) prev) st
  else
  let p := pc + 1
  match code[pc]! with
  | 16 => if ptr < c.stop && c.s.get ptr == code[p]! then go c false (p + 1) (ptr + 1) m r st else go c true 0 0 m r st
  | 1 =>
    if (c.all && ptr != c.stop) || c.advance == some ptr then go c true 0 0 m r st else some (ptr, m)
  | 17 =>
    let i := code[p]!
    go c false (p + 1) ptr { a := m.a.setIfInBounds i ptr, last := if i % 2 == 1 then (i / 2 + 1 : Nat) else m.last } r st
  | 6 => go c (!at_ c code[p]! ptr) (p + 1) ptr m r st
  | 15 | 14 => go c false (p + code[p]!) ptr m r st
  | 7 => go c true 0 0 m r (.branch p ptr m r :: st)
  | 23 => go c false (p + code[p]!) ptr m (.mk p (-1) none r) st
  | 18 =>
    match r with
    | .nil => none
    | .mk q count last prev =>
      let count := count + 1
      let (lo, hi) := (code[q + 1]!, code[q + 2]!)
      if count < lo then go c false (q + 3) ptr m (.mk q count last prev) st
      else if (count < hi || hi == maxRep) && last != some ptr then
        go c false (q + 3) ptr m (.mk q count (some ptr) prev) (.tail p ptr m prev :: st)
      else go c false p ptr m prev st
  | 19 =>
    match r with
    | .nil => none
    | .mk q count last prev =>
      let count := count + 1
      let (lo, hi) := (code[q + 1]!, code[q + 2]!)
      if count < lo then go c false (q + 3) ptr m (.mk q count last prev) st
      else go c false p ptr m prev (.body q ptr count m prev last hi :: st)
  | 24 | 29 =>
    let (lo, hi) := (code[p + 1]!, code[p + 2]!)
    if ptr + lo > c.stop then go c true 0 0 m r st else
    let e := countItem c (p + 3) ptr (if hi == maxRep then c.stop else min c.stop (ptr + hi)) m r
    let n := e - ptr
    if n < lo then go c true 0 0 m r st else
    let tail := p + code[p]!
    if code[pc]! == 29 then go c false tail e m r st
    else go c true 0 0 m r (.one tail ptr n lo m r :: st)
  | 26 =>
    let (lo, hi) := (code[p + 1]!, code[p + 2]!)
    if ptr + lo > c.stop then go c true 0 0 m r st else
    let e := if lo == 0 then ptr else countItem c (p + 3) ptr (ptr + lo) m r
    if e - ptr < lo then go c true 0 0 m r st else
    let tail := p + code[p]!
    go c false tail e m r (.lazy (p + 3) tail e (if hi == maxRep then hi else hi - lo) m r :: st)
  | 4 =>
    if ptr < code[p + 1]! then go c true 0 0 m r st else
    match go { c with all := false, advance := none } false (p + 2) (ptr - code[p + 1]!) m r [] with
    | some (_, m) => go c false (p + code[p]!) ptr m r st
    | none => go c true 0 0 m r st
  | 5 =>
    if ptr ≥ code[p + 1]! && (go { c with all := false, advance := none } false (p + 2) (ptr - code[p + 1]!) m r []).isSome then go c true 0 0 m r st
    else go c false (p + code[p]!) ptr m r st
  | 27 =>
    match go { c with all := false, advance := none } false (p + 1) ptr m r [] with
    | some (e, m) => go c false (p + code[p]!) e m r st
    | none => go c true 0 0 m r st
  | 28 =>
    match possessive { c with all := false, advance := none } (p + 3) code[p + 1]! code[p + 2]! 0 ptr none m r with
    | some (e, m) => go c false (p + code[p]! + 1) e m r st
    | none => go c true 0 0 m r st
  | 11 | 30 | 34 | 38 =>
    let g := code[p]!
    let (i, j) := (m.a[2 * g]!, m.a[2 * g + 1]!)
    let f := match code[pc]! with | 11 => id | 38 => Uni.sreLower | _ => lowerA
    if i < 0 || j < i || !sameText c i.toNat j.toNat ptr f then go c true 0 0 m r st
    else go c false (p + 1) (ptr + (j - i).toNat) m r st
  | 12 =>
    let g := code[p]!
    let (i, j) := (m.a[2 * g]!, m.a[2 * g + 1]!)
    go c false (if i < 0 || j < i then p + code[p + 1]! else p + 2) ptr m r st
  | 0 => go c true 0 0 m r st
  | _ =>
    if ptr < c.stop && oneChar code pc (c.s.get ptr) == some true then go c false (afterChar code pc) (ptr + 1) m r st
    else go c true 0 0 m r st

/-- Largest count, at most `n`, followed by the character `ch`. -/
partial def skipBack (c : Ctx) (ch base n lo : Nat) : Option Nat :=
  if base + n < c.stop && c.s.get (base + n) == ch then some n else if n ≤ lo then none else skipBack c ch base (n - 1) lo

partial def itemOnce (c : Ctx) (pc ptr : Nat) (m : Marks) (r : Rep) : Option Nat :=
  if ptr ≥ c.stop then none else
  match oneChar c.code pc (c.s.get ptr) with
  | some true => some (ptr + 1)
  | some false => none
  | none => (go { c with all := false, advance := none } false pc ptr m r []).map (·.1)

partial def countItem (c : Ctx) (pc ptr lim : Nat) (m : Marks) (r : Rep) : Nat :=
  if ptr ≥ lim then ptr else
  if (oneChar c.code pc 0).isSome then countOne c pc ptr lim else
  match itemOnce c pc ptr m r with
  | some p => if p == ptr then ptr else countItem c pc p lim m r
  | none => ptr

partial def possessive (c : Ctx) (item lo hi count ptr : Nat) (last : Option Nat) (m : Marks) (r : Rep) : Option (Nat × Marks) :=
  if count < lo then
    match go c false item ptr m (.mk 0 (-1) none r) [] with
    | some (e, m) => possessive c item lo hi (count + 1) e none m r
    | none => none
  else if (count < hi || hi == maxRep) && last != some ptr then
    match go c false item ptr m (.mk 0 (-1) none r) [] with
    | some (e, m') => possessive c item lo hi (count + 1) e (some ptr) m' r
    | none => some (ptr, m)
  else some (ptr, m)

end

partial def skipByte (b : ByteArray) (ch : UInt8) (i stop : Nat) : Nat :=
  if i < stop && b.get! i != ch then skipByte b ch (i + 1) stop else i
@[specialize] partial def skipUntil (ok : Nat → Bool) (s : Subj) (i stop : Nat) : Nat :=
  if i < stop && !ok (s.get i) then skipUntil ok s (i + 1) stop else i

/-- First match at or after `i`: start, end and groups. -/
partial def search (c : Ctx) (i groups : Nat) : Option (Nat × Nat × Marks) :=
  let code := c.code
  let info := code[0]! == 14
  let minW := if info then code[3]! else 0
  let flags := if info then code[2]! else 0
  let pc := if info then 1 + code[1]! else 0
  -- where a match can start, from the beginning of the pattern
  let next (i : Nat) : Nat :=
    if flags &&& 1 != 0 && code[5]! > 0 then
      let ch := code[7]!
      match c.s with
      | .narrow b => if ch < 256 then skipByte b ch.toUInt8 i c.stop else c.stop
      | s => skipUntil (· == ch) s i c.stop
    else if flags &&& 4 != 0 then skipUntil (fun n => charset code 5 n) c.s i c.stop
    else i
  let filtered := flags &&& 5 != 0
  -- `\A…` and `^…` without `re.MULTILINE`
  let once := code[pc]! == 6 && (code[pc + 1]! == 0 || code[pc + 1]! == 2)
  let rec loop (c : Ctx) (i0 : Nat) : Option (Nat × Nat × Marks) :=
    let i := next i0
    let c := if i != i0 && c.advance.isSome then { c with advance := none } else c
    if i + minW > c.stop || (filtered && i ≥ c.stop) then none else
    match go c false pc i { a := Array.replicate (2 * groups) (-1) } .nil [] with
    | some (e, m) => some (i, e, m)
    | none => if once then none else loop (if c.advance.isSome then { c with advance := none } else c) (i + 1)
  loop c i

def matchAt (c : Ctx) (i groups : Nat) : Option (Nat × Nat × Marks) :=
  (go c false 0 i { a := Array.replicate (2 * groups) (-1) } .nil []).map fun (e, m) => (i, e, m)

end Sre

-- ============================================================
-- Python objects
-- ============================================================

structure Pat where
  pattern : Value
  flags : Int
  code : Array Nat
  groups : Nat
  groupindex : Value
  indexgroup : Value
  /-- Pattern on bytes; `none` when it matches both. -/
  bytes : Option Bool
instance : Nonempty Pat := ⟨⟨.none, 0, #[], 0, .none, .none, none⟩⟩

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
instance : Nonempty Scan := ⟨⟨.none, .none, 0, 0, 0, false, false⟩⟩

initialize patternT : Value ← mkCls "re" "Pattern" (weak := true) (final := true)
initialize matchT : Value ← mkCls "re" "Match" (final := true)
initialize templateT : Value ← mkCls "_sre" "SRE_Template" (final := true)
initialize scannerT : Value ← mkCls "_sre" "SRE_Scanner" (final := true)
initialize lastSubj : Cell (Option (Value × Subj)) ← mkCell none

/-- Characters of a string or buffer; whether it is bytes. -/
def subject (v : Value) : M (Subj × Bool) := do
  match v.prim with
  | .str s =>
    if s.utf8ByteSize < 16 then if s.utf8ByteSize == s.length then return (.narrow s.toUTF8, false)
    if let some (.str t, x) ← lastSubj.get then if t == s then return (x, false)
    let x := if s.utf8ByteSize == s.length then Subj.narrow s.toUTF8 else .wide (s.foldl (fun a c => a.push (ordC c)) (Array.mkEmpty s.length))
    lastSubj.set (some (.str s, x))
    return (x, false)
  | .bytes b => return (.narrow b, true)
  | _ => match ← bytesPlain? v with
    | some b => return (.narrow b, true)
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
def startRun (pv s : Value) (pos : Int := 0) (endpos : Int := 0x7FFFFFFFFFFFFFFF) : M Run := do
  let p ← rdPat pv
  let (subj, isBytes) ← subject s
  if p.bytes == some false && isBytes then typeError "cannot use a string pattern on a bytes-like object"
  if p.bytes == some true && !isBytes then typeError "cannot use a bytes pattern on a string-like object"
  let n := subj.size
  let e := (min (max endpos 0) n).toNat
  let i := (min (max pos 0) n).toNat
  return { p, subj, isBytes, pos := min i e, endpos := e, whole := if s matches .str _ | .bytes _ then s else .unbound }
def Run.slice (r : Run) (i j : Nat) : Value :=
  if i == 0 && j == r.subj.size && !(r.whole matches .unbound) then r.whole else if r.isBytes then .bytes (r.subj.bytes i j) else .str (r.subj.str i j)
def Run.ctx (r : Run) (all : Bool := false) (advance : Option Nat := none) : Sre.Ctx := { code := r.p.code, s := r.subj, stop := r.endpos, all, advance }
def Run.mat (r : Run) (pv s : Value) (x : Nat × Nat × Sre.Marks) : BaseIO Value :=
  mkInst matchT ({ pat := pv, string := s, subj := r.subj, isBytes := r.isBytes, pos := r.pos, endpos := r.endpos, start := x.1, stop := x.2.1, marks := x.2.2 } : Mat)

def Mat.span (m : Mat) (g : Nat) : Int × Int :=
  if g == 0 then (m.start, m.stop) else
  let (i, j) := (m.marks.a[2 * (g - 1)]!, m.marks.a[2 * (g - 1) + 1]!)
  if i < 0 || j < 0 || j < i then (-1, -1) else (i, j)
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
  let mut out := #[]
  let mut n : Nat := 0
  let mut i := 0
  let mut at_ := 0
  let mut adv := none
  while count == 0 || (n : Int) < count do
    let some x := Sre.search (r.ctx (advance := adv)) at_ r.p.groups | break
    let (b, e, _) := x
    if i < b then out := out.push (r.slice i b)
    let item ← if callable then call repl #[← r.mat pv s x] else match t with
      | .inl v => pure v
      | .inr t => do expandT t (← (← payload Mat (← r.mat pv s x)).get)
    if !(item matches .none) then out := out.push item
    i := e
    n := n + 1
    adv := if e == b then some e else none
    at_ := e
  if n == 0 then
    -- the subject itself, as a plain string
    match s with
    | .str _ | .bytes _ => return (s, 0)
    | _ => pure ()
  if i < r.endpos then out := out.push (r.slice i r.endpos)
  return (← joinPieces r.isBytes out, n)

def initSre : BaseIO Unit := do
  regStatic templateT "__new__" fun _ _ => typeError "cannot create '_sre.SRE_Template' instances"
  let t := patternT
  regStatic t "__new__" fun _ _ => typeError "cannot create 're.Pattern' instances"
  regStatic scannerT "__new__" fun _ _ => typeError "cannot create '_sre.SRE_Scanner' instances"
  regStatic matchT "__new__" fun _ _ => typeError "cannot create 're.Match' instances"
  let one (n : String) (f : Run → Option (Nat × Nat × Sre.Marks)) : BaseIO Unit := regS t n "string, pos=, endpos=" fun v a => do
    let r ← startRun v a[0]! (← match a[1]! with | .unbound => pure 0 | x => ssize x) (← match a[2]! with | .unbound => pure 0x7FFFFFFFFFFFFFFF | x => ssize x)
    match f r with
    | some x => r.mat v a[0]! x
    | none => return .none
  one "match" fun r => Sre.matchAt r.ctx r.pos r.p.groups
  one "fullmatch" fun r => Sre.matchAt (r.ctx (all := true)) r.pos r.p.groups
  one "search" fun r => Sre.search r.ctx r.pos r.p.groups
  let posArg (x : Value) (d : Int) : M Int := match x with | .unbound => pure d | x => ssize x
  regS t "findall" "string, pos=, endpos=" fun v a => do
    let r ← startRun v a[0]! (← posArg a[1]! 0) (← posArg a[2]! 0x7FFFFFFFFFFFFFFF)
    let mut out := #[]
    let mut i := r.pos
    let mut adv := none
    repeat
      if i > r.endpos then break
      let some (b, e, m) := Sre.search (r.ctx (advance := adv)) i r.p.groups | break
      let g (k : Nat) : Value :=
        let (x, y) := (m.a[2 * k]!, m.a[2 * k + 1]!)
        if x < 0 || y < x then r.slice 0 0 else r.slice x.toNat y.toNat
      out := out.push (match r.p.groups with
        | 0 => r.slice b e
        | 1 => g 0
        | n => .tuple ((Array.range n).map g))
      adv := if e == b then some e else none
      i := e
    mkList out
  let scanner (v : Value) (a : Array Value) : M Value := do
    let r ← startRun v a[0]! (← posArg a[1]! 0) (← posArg a[2]! 0x7FFFFFFFFFFFFFFF)
    mkInst scannerT ({ pat := v, string := a[0]!, start := r.pos, endpos := r.endpos, pos := r.pos } : Scan)
  let step (sv : Value) (search : Bool) : M Value := do
    let c ← payload Scan sv
    let s ← c.get
    if s.done then return .none
    let r ← startRun s.pat s.string s.start s.endpos
    let ctx := r.ctx (advance := if s.advance then some s.pos else none)
    match if search then Sre.search ctx s.pos r.p.groups else Sre.matchAt ctx s.pos r.p.groups with
    | none => c.modify ({ · with done := true }); return .none
    | some x =>
      c.modify ({ · with pos := x.2.1, advance := x.2.1 == x.1 })
      r.mat s.pat s.string x
  regS t "scanner" "string, pos=, endpos=" scanner
  regS t "finditer" "string, pos=, endpos=" fun v a => do
    -- a mutable subject keeps its size for as long as the iterator lives
    let lease ← match a[0]! with
      | .bytearray r => some <$> exportOf r
      | _ => pure none
    let s ← scanner v a
    mkIter "callable_iterator" (.call (← fnV "search" fun _ _ => do
      let r ← step s true
      Gc.hold lease
      return r) .none)
  regS scannerT "match" "" fun v _ => step v false
  regS scannerT "search" "" fun v _ => step v true
  regGet scannerT "pattern" fun v => return (← (← payload Scan v).get).pat
  regS t "sub" "repl, string, count=" fun v a => do return (← subx v a[0]! a[1]! (← posArg a[2]! 0)).1
  regS t "subn" "repl, string, count=" fun v a => do let (r, n) ← subx v a[0]! a[1]! (← posArg a[2]! 0); return .tuple #[r, .int n]
  regS t "split" "string, maxsplit=" fun v a => do
    let r ← startRun v a[0]!
    let mx ← posArg a[1]! 0
    let mut out := #[]
    let mut n := 0
    let mut last := 0
    let mut i := 0
    let mut adv := none
    while mx == 0 || n < mx do
      let some (b, e, m) := Sre.search (r.ctx (advance := adv)) i r.p.groups | break
      out := out.push (r.slice last b)
      for k in [0:r.p.groups] do
        let (x, y) := (m.a[2 * k]!, m.a[2 * k + 1]!)
        out := out.push (if x < 0 || y < x then .none else r.slice x.toNat y.toNat)
      n := n + 1
      adv := if e == b then some e else none
      last := e
      i := e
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
  regS t "__eq__" "other, /" fun v a => do if !isCls (typeOf a[0]!) patternT then return .notImpl else return .bool (v.is a[0]! || (← same v a[0]!))
  regS t "__ne__" "other, /" fun v a => do if !isCls (typeOf a[0]!) patternT then return .notImpl else return .bool !(v.is a[0]! || (← same v a[0]!))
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
  regGet mt "lastindex" fun v => do let m ← md v; return if m.marks.last ≥ 0 then .int m.marks.last else .none
  regGet mt "lastgroup" fun v => do
    let m ← md v
    if m.marks.last < 0 then return .none
    match (← rdPat m.pat).indexgroup.prim with
    | .tuple t => return t[m.marks.last.toNat]?.getD .none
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
        mkInst patternT ({ pattern := a[0]!, flags := ← index a[1]!, code, groups := (← index a[3]!).toNat, groupindex := a[4]!, indexgroup := a[5]!, bytes := b } : Pat),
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
