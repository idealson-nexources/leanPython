/- The matcher behind `_sre`: the code of CPython's `re._compiler` is made into nodes once, and these are walked. -/
import LeanPython.VM.Memview
set_option autoImplicit false

namespace LeanPython.VM

/-- Characters of a subject: one byte each (`bytes`, or a text in ASCII), or code points. -/
inductive Subj where
  | narrow (b : ByteArray)
  | wide (a : Array Nat)
instance : Inhabited Subj := ⟨.narrow .empty⟩
@[inline] def Subj.size : Subj → Nat | .narrow b => b.size | .wide a => a.size
/-- The text of some bytes in ASCII. -/
@[extern c inline "lean_mk_string_unchecked((const char*)lean_sarray_cptr(#1) + #2, #3, #3)"]
private opaque asciiPrim (b : @& ByteArray) (i n : USize) : String
def Subj.str (s : Subj) (i j : Nat) : String := match s with
  | .narrow b => if i < j && j ≤ b.size then asciiPrim b i.toUSize (j - i).toUSize else ""
  | .wide a => (a.extract i j).foldl (fun s n => s.push (chrN n)) ""
def Subj.bytes (s : Subj) (i j : Nat) : ByteArray := match s with | .narrow b => b.extract i j | .wide _ => .empty

namespace Sre

theorem below {i : USize} {n : Nat} (h : i < USize.ofNat n) : i.toNat < n := by
  have h := USize.lt_iff_toNat_lt.mp h
  rw [USize.toNat_ofNat'] at h
  exact Nat.lt_of_lt_of_le h (Nat.mod_le ..)
@[inline] def byteAt (b : ByteArray) (i : USize) : UInt8 := if h : i < b.usize then b.uget i (below h) else 0
@[inline] def charAt (s : Subj) (i : USize) : UInt32 := match s with
  | .narrow b => (byteAt b i).toUInt32
  | .wide a => if h : i < a.usize then (a.uget i (below h)).toUInt32 else 0

-- ============================================================
-- Characters
-- ============================================================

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
def oneChar (code : Array Nat) (pc n : Nat) : Option Bool :=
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
def afterChar (code : Array Nat) (pc : Nat) : Nat :=
  match code[pc]! with | 2 | 3 => pc + 1 | 13 | 31 | 35 | 39 => pc + 1 + code[pc + 1]! | _ => pc + 2

-- ============================================================
-- Nodes
-- ============================================================

/- A table has one byte for each character below 256: 0 when it is refused, 1 when it is accepted, 2 when `oneChar` must tell. It must for all
characters from 256. As the set of the characters with which something can begin, only 0 counts; an empty table then says that nothing is known. -/

/-- One instruction. Positions are those of nodes; the node 0 fails. -/
inductive Node where
  | fail
  | success
  | lit (ch : UInt32) (next : USize)
  /-- One character: its table, and its place in the code. -/
  | char (t : ByteArray) (at_ : Nat) (next : USize)
  | mark (i : Nat) (next : USize)
  | at_ (k : Nat) (next : USize)
  /-- Alternatives: this one, what it can begin with, and the others. `cut`: in a narrow subject no other can match where this one can begin. -/
  | alt (first : ByteArray) (body next : USize) (cut : Bool)
  /-- The same for one that begins with a given character. -/
  | altLit (ch : UInt32) (body next : USize) (cut : Bool)
  /-- Alternatives that begin with different characters: which one for each, from 1, then where they are; `chain` tries them all. -/
  | switch (which : ByteArray) (bodies : Array Nat) (chain : USize)
  | rep (until_ : USize)
  /-- The end of the body of a repetition, with what the body and the tail can begin with. -/
  | maxUntil (bodyF tailF : ByteArray) (body tail lo hi : USize)
  | minUntil (tailF : ByteArray) (body tail lo hi : USize)
  /-- Greedy repetition of one character. `cut`: in a narrow subject giving characters back is of no use. -/
  | many (t first : ByteArray) (at_ : Nat) (tail lo hi : USize) (cut : Bool)
  | lazy (t first : ByteArray) (at_ : Nat) (tail lo hi : USize)
  | assert (body next back : USize) (positive : Bool)
  | atomic (body next : USize)
  | possessive (body next lo hi : USize)
  | group (kind g : Nat) (next : USize)
  | cond (g : Nat) (yes no : USize)
deriving Inhabited

/-- What something can begin with, while the nodes are made. -/
inductive First where
  | any
  | lit (ch : Nat)
  | table (t : ByteArray)
deriving Inhabited

def zeros : ByteArray := ⟨Array.replicate 256 0⟩

def First.tab : First → ByteArray
  | .any => .empty
  | .lit c => if c < 256 then zeros.set! c 1 else zeros
  | .table t => t
def First.or : First → First → First
  | .any, _ | _, .any => .any
  | .lit c, .table t | .table t, .lit c => .table (if c < 256 then t.set! c 1 else t)
  | .lit a, x@(.lit b) => if a == b then x else .table (let t := x.tab; if a < 256 then t.set! a 1 else t)
  | .table a, .table b => .table (Id.run do
    let mut a := a
    for i in [0:256] do if b[i]! != 0 then a := a.set! i 1
    return a)
/-- Is there no character below `lim` with which both can begin? -/
def First.apart (lim : Nat) : First → First → Bool
  | .any, _ | _, .any => false
  | .lit a, .lit b => a != b
  | .lit c, .table t | .table t, .lit c => c ≥ 256 || t[c]! == 0
  | .table a, .table b => (List.range lim).all fun i => a[i]! == 0 || b[i]! == 0

/-- Do characters from 128 need Unicode's tables, which are read only when one is met? -/
partial def needsUni (code : Array Nat) (pc : Nat) : Bool :=
  match code[pc]! with
  | 8 => code[pc + 1]! ≥ 10
  | 39 | 40 | 41 => true
  | 13 | 31 | 35 => set (pc + 2)
  | _ => false
where set (i : Nat) : Bool := match code[i]! with
  | 16 => set (i + 2)
  | 8 => code[i + 1]! ≥ 10 || set (i + 2)
  | 9 => set (i + 9)
  | 22 => set (i + 3)
  | 42 => true
  | 21 => set (i + 1)
  | 10 => set (i + 2 + 64 + code[i + 1]! * 8)
  | _ => false

def tableOf (code : Array Nat) (pc : Nat) : ByteArray := Id.run do
  let uni := needsUni code pc
  let mut t := ByteArray.emptyWithCapacity 256
  for n in [0:256] do t := t.push (if uni && n ≥ 128 then 2 else if oneChar code pc n == some true then 1 else 0)
  return t

structure Prog where
  code : Array Nat
  nodes : Array Node
  start : USize
  first : ByteArray
  /-- What every match begins with, as bytes. -/
  lead : ByteArray
  minWidth : USize
  /-- A match can only be where the search begins. -/
  once : Bool
  /-- A match can only be at the beginning of a line: `^` with `re.MULTILINE` comes first, in groups or not. -/
  line : Bool
  /-- The groups when none is set. -/
  blank : Array Nat
deriving Inhabited

def maxRep : Nat := 4294967295
/-- No position. -/
def NOWHERE : USize := 0 - 1

/-- Instructions that `pc` goes to; all are after it. -/
partial def targets (code : Array Nat) (pc : Nat) : Option (List Nat) :=
  let p := pc + 1
  let skip := p + code.getD p 0
  match code[pc]! with
  | 0 | 1 => some []
  | 17 | 6 | 11 | 30 | 34 | 38 => some [p + 1]
  | 15 | 14 => some [skip]
  | 7 => some (alts p #[]).toList
  | 23 => some [skip, p + 3]
  | 18 | 19 => some [p]
  | 24 | 26 | 29 => if (oneChar code (p + 3) 0).isSome then some [skip] else none
  | 4 | 5 => some [p + 2, skip]
  | 27 => some [p + 1, skip]
  | 28 => some [p + 3, skip + 1]
  | 12 => some [p + code[p + 1]!, p + 2]
  | _ => if (oneChar code pc 0).isSome then some [afterChar code pc] else none
where
  -- a loop: there may be more alternatives than the stack has room for
  alts (q : Nat) (acc : Array Nat) : Array Nat := if code[q]! == 0 then acc else alts (q + code[q]!) (acc.push (q + 1))

/-- Where the instructions of a program are; `none` if it is not one of `re._compiler`. -/
partial def walk (code : Array Nat) : Option (Array Bool) := do
  let mut todo := [0]
  let mut met : Array Bool := Array.replicate code.size false
  repeat
    let pc :: rest := todo | break
    todo := rest
    if pc ≥ code.size then failure
    if met[pc]! then continue
    met := met.set! pc true
    todo := (← targets code pc) ++ todo
    -- a repetition ends with its own instruction
    if code[pc]! == 23 && !(ends (pc + 1 + code[pc + 1]!)) then failure
  return met
where
  ends (pc : Nat) : Bool := match code.getD pc 0 with
    | 18 | 19 => true
    | 15 | 14 => ends (pc + 1 + code.getD (pc + 1) 0)
    | _ => false

/-- Is `^` with `re.MULTILINE` asked before any character? -/
def atLine (nodes : Array Node) (pc : USize) : Nat → Bool
  | 0 => false
  | n + 1 => match nodes[pc.toNat]! with
    | .at_ k next => k == 1 || atLine nodes next n
    | .mark _ next => atLine nodes next n
    | _ => false

/-- The nodes of a program that `walk` went through; characters below `lim` are those that a narrow subject has. -/
def build (code : Array Nat) (met : Array Bool) (groups lim : Nat) : Option Prog := do
  -- from the last one to the first: what a node goes to is always there before it
  let mut nodes : Array Node := #[.fail]
  let mut firsts : Array First := #[.table zeros]
  let mut place : Array Nat := Array.replicate code.size 0
  let hiOf (n : Nat) : USize := if n == maxRep then NOWHERE else n.toUSize
  for k in [0:code.size] do
    let pc := code.size - 1 - k
    if !met[pc]! then continue
    let p := pc + 1
    let skip := p + code.getD p 0
    let pl := place
    let fs := firsts
    -- a jump is where it leads to
    if code[pc]! == 15 || code[pc]! == 14 then
      place := place.set! pc pl[skip]!
      continue
    let to (q : Nat) : USize := pl[q]!.toUSize
    let first (q : Nat) : First := fs[pl[q]!]!
    let (n, f) : Node × First ← match code[pc]! with
      | 0 => pure (.fail, .table zeros)
      | 1 => pure (.success, .any)
      | 16 => pure (.lit code[p]!.toUInt32 (to (p + 1)), .lit code[p]!)
      | 17 => pure (.mark code[p]! (to (p + 1)), first (p + 1))
      | 6 => pure (.at_ code[p]! (to (p + 1)), first (p + 1))
      | 7 => do
        let bodies := (targets code pc).getD []
        -- the last alternative first
        let mut rest : First := .table zeros
        let mut next := 0
        let mut cuts := true
        let mut last : Node := .fail
        for b in bodies.reverse do
          let f := first b
          let cut := f.apart lim rest
          cuts := cuts && cut
          last := match f with
            | .lit c => .altLit c.toUInt32 (to b) next cut
            | _ => .alt f.tab (to b) next cut
          rest := f.or rest
          next := nodes.size.toUSize
          nodes := nodes.push last
          firsts := firsts.push rest
        if cuts && 2 < bodies.length && bodies.length < 256 then
          let mut which := zeros
          for b in bodies, i in [1:bodies.length + 1] do
            match first b with
            | .lit c => if c < 256 then which := which.set! c i.toUInt8
            | f => let t := f.tab; for c in [0:256] do if t[c]! != 0 then which := which.set! c i.toUInt8
          pure (.switch which (bodies.map (pl[·]!)).toArray next, rest)
        else pure (last, rest)
      | 23 => do
        let (lo, hi) := (code[p + 1]!, hiOf code[p + 2]!)
        let u := pl[skip]!
        let f := first (p + 3)
        let (t, tail) ← match nodes[u]! with
          | .maxUntil _ _ _ t _ _ | .minUntil _ _ t _ _ => some (t, fs[t.toNat]!)
          | _ => none
        nodes := nodes.set! u (match nodes[u]! with
          | .maxUntil .. => .maxUntil f.tab tail.tab (to (p + 3)) t lo.toUSize hi
          | _ => .minUntil tail.tab (to (p + 3)) t lo.toUSize hi)
        pure (.rep u.toUSize, if lo > 0 then f else f.or tail)
      | 18 => pure (.maxUntil .empty .empty 0 (to p) 0 0, .any)
      | 19 => pure (.minUntil .empty 0 (to p) 0 0, .any)
      | 24 | 29 | 26 => do
        let (lo, hi) := (code[p + 1]!, hiOf code[p + 2]!)
        let t := tableOf code (p + 3)
        let (item, tail) := (First.table t, first skip)
        let f := if lo > 0 then item else item.or tail
        if code[pc]! == 26 then pure (.lazy t tail.tab (p + 3) (to skip) lo.toUSize hi, f)
        else pure (.many t (if code[pc]! == 29 then .empty else tail.tab) (p + 3) (to skip) lo.toUSize hi (code[pc]! == 29 || item.apart lim tail), f)
      | 4 => pure (.assert (to (p + 2)) (to skip) code[p + 1]!.toUSize true, first skip)
      | 5 => pure (.assert (to (p + 2)) (to skip) code[p + 1]!.toUSize false, first skip)
      | 27 => pure (.atomic (to (p + 1)) (to skip), first (p + 1))
      | 28 =>
        let f := first (p + 3)
        pure (.possessive (to (p + 3)) (to (skip + 1)) code[p + 1]!.toUSize (hiOf code[p + 2]!), if code[p + 1]! > 0 then f else f.or (first (skip + 1)))
      | 12 => pure (.cond code[p]! (to (p + 2)) (to (p + code[p + 1]!)), (first (p + 2)).or (first (p + code[p + 1]!)))
      | 11 | 30 | 34 | 38 => pure (.group code[pc]! code[p]! (to (p + 1)), .any)
      | _ => let t := tableOf code pc; pure (.char t pc (to (afterChar code pc)), .table t)
    place := place.set! pc nodes.size
    nodes := nodes.push n
    firsts := firsts.push f
  let info := code[0]! == 14
  let pc := if info then 1 + code[1]! else 0
  let n := code.getD 5 0
  let lead := if info && code[2]! &&& 1 != 0 && n > 0 then code.extract 7 (7 + n) else #[]
  return {
    code, nodes
    blank := Array.replicate (2 * groups) 0
    start := place[0]!.toUSize
    first := firsts[place[0]!]!.tab
    lead := if lead.all (· < 256) then ⟨lead.map (·.toUInt8)⟩ else .empty
    minWidth := if info then code[3]!.toUSize else 0
    line := atLine nodes place[0]!.toUSize nodes.size
    -- `\A…` and `^…` without `re.MULTILINE`
    once := code[pc]! == 6 && (code[pc + 1]! == 0 || code[pc + 1]! == 2) }

-- ============================================================
-- Matching
-- ============================================================

/-- Repetitions being matched, the innermost first: items matched so far, and where the last one began. -/
inductive Rep where
  | nil
  | mk (prev : Rep) (count last : USize)
deriving Inhabited

/-- What to try when the current path fails, the last choice first. The groups are changed in place: `undo` gives one its former value. -/
inductive Stack where
  | nil
  | goto (r : Rep) (st : Stack) (pc ptr : USize)
  | undo (st : Stack) (i old last : Nat)
  /-- `many` at `pc`: ends from `e` down to `low`. -/
  | many (r : Rep) (st : Stack) (pc low e : USize)
  /-- `lazy` at `pc`: ends after `e`, up to `lim`. -/
  | lazy (r : Rep) (st : Stack) (pc e lim : USize)
  /-- `minUntil` at `pc`: the body once more. -/
  | body (prev : Rep) (st : Stack) (pc ptr count last : USize)
deriving Inhabited

/-- Groups: for each its start and its end, plus 1 (0: not set); and the last one closed. -/
structure Marks where
  a : Array Nat
  last : Nat := 0
deriving Inhabited
def Marks.span (m : Marks) (g : Nat) : Option (Nat × Nat) :=
  let (i, j) := (m.a[2 * g]!, m.a[2 * g + 1]!)
  if i == 0 || j < i then none else some (i - 1, j - 1)

inductive Res where
  | no
  | yes (m : Array Nat) (last : Nat) (e : USize)
deriving Inhabited

structure Ctx where
  prog : Prog
  s : Subj
  stop : USize
  /-- The match must end with the subject. -/
  all : Bool := false
  /-- An empty match here does not count. -/
  advance : USize := NOWHERE
deriving Inhabited

@[noinline] def slow (code : @& Array Nat) (pc : @& Nat) (n : UInt32) : Bool := oneChar code pc n.toNat == some true
@[inline] def hit (code : Array Nat) (t : ByteArray) (pc : Nat) (n : UInt32) : Bool :=
  let v := if n < 256 then byteAt t n.toUSize else 2
  v == 1 || (v == 2 && slow code pc n)
/-- Can something that begins with `first` be at `i`? -/
@[inline] def may (s : Subj) (stop : USize) (first : ByteArray) (i : USize) : Bool :=
  first.usize == 0 || (i < stop && (let n := charAt s i; n ≥ 256 || byteAt first n.toUSize != 0))

partial def countNarrow (b t : @& ByteArray) (i lim : USize) : USize :=
  if i < lim && byteAt t (byteAt b i).toUSize == 1 then countNarrow b t (i + 1) lim else i
partial def countAll (code : @& Array Nat) (s : @& Subj) (t : @& ByteArray) (pc : @& Nat) (i lim : USize) : USize :=
  if i < lim && hit code t pc (charAt s i) then countAll code s t pc (i + 1) lim else i
/-- End of the characters that the instruction accepts, from `i`. -/
@[inline] def count (code : Array Nat) (s : Subj) (t : ByteArray) (pc : Nat) (i lim : USize) : USize :=
  match s with
  | .narrow b =>
    let e := countNarrow b t i lim
    if e < lim && byteAt t (byteAt b e).toUSize == 2 then countAll code s t pc e lim else e
  | s => countAll code s t pc i lim
/-- Last end from `e` down to `low` after which the tail can begin. -/
partial def backTo (s : @& Subj) (stop : USize) (first : @& ByteArray) (low e : USize) : USize :=
  if may s stop first e then e else if e ≤ low then NOWHERE else backTo s stop first low (e - 1)
/-- Next end after `i` where the tail can begin, over characters that the instruction accepts. -/
partial def onTo (code : @& Array Nat) (s : @& Subj) (stop : USize) (t first : @& ByteArray) (pc : @& Nat) (i lim : USize) : USize :=
  if i < lim && hit code t pc (charAt s i) then
    if may s stop first (i + 1) then i + 1 else onTo code s stop t first pc (i + 1) lim
  else NOWHERE
/-- First position from `i` where a match can begin. -/
partial def skipTo (s : @& Subj) (stop : USize) (first : @& ByteArray) (i : USize) : USize :=
  if i < stop && !(let n := charAt s i; n ≥ 256 || byteAt first n.toUSize != 0) then skipTo s stop first (i + 1) else i

def atPlace (s : @& Subj) (stop : USize) (k : @& Nat) (ptr : USize) : Bool :=
  let line (i : USize) := charAt s i == 10
  let bound (w : Nat → Bool) : Bool := if stop == 0 then false else (ptr > 0 && w (charAt s (ptr - 1)).toNat) != (ptr < stop && w (charAt s ptr).toNat)
  match k with
  | 0 | 2 => ptr == 0
  | 1 => ptr == 0 || line (ptr - 1)
  | 3 | 8 => bound wordA
  | 4 | 9 => stop != 0 && !bound wordA
  | 5 => ptr == stop || (ptr + 1 == stop && line ptr)
  | 6 => ptr == stop || line ptr
  | 7 => ptr == stop
  | 10 => bound wordU
  | 11 => stop != 0 && !bound wordU
  | _ => false

/-- End of the text of a group (from `i` to `j`) found again at `ptr`. -/
def again (s : @& Subj) (stop : USize) (kind i j : @& Nat) (ptr : USize) : USize :=
  let n := j - i
  let p := ptr.toNat
  let f : Nat → Nat := match kind with | 11 => id | 38 => Uni.sreLower | _ => lowerA
  let get (k : Nat) := f (charAt s k.toUSize).toNat
  if n == 0 || p + n ≤ stop.toNat && (List.range n).all (fun k => get (i + k) == get (p + k)) then ptr + n.toUSize else NOWHERE

@[inline] def nodeAt (p : Array Node) (i : USize) : Node := if h : i < p.usize then p.uget i (below h) else .fail
@[inline] def Subj.isNarrow (s : Subj) : Bool := s matches .narrow _

mutual

/-- Match from the node `pc` at `ptr`, with the groups `a` and the last one closed. -/
partial def go (c : @& Ctx) (pc ptr : USize) (a : Array Nat) (last : Nat) (r : Rep) (st : Stack) : Res :=
  match nodeAt c.prog.nodes pc with
  | .fail =>
    match st with
    | .nil => .no
    | .goto r st pc ptr => go c pc ptr a last r st
    | .undo st i old last => go c 0 0 (a.set! i old) last .nil st
    | .many r st pc low e =>
      match nodeAt c.prog.nodes pc with
      | .many _ first _ tail _ _ _ =>
        let e := backTo c.s c.stop first low e
        if e == NOWHERE then go c 0 0 a last r st
        else go c tail e a last r (if e == low then st else .many r st pc low (e - 1))
      | _ => .no
    | .lazy r st pc e lim =>
      match nodeAt c.prog.nodes pc with
      | .lazy t first i tail _ _ =>
        let e := onTo c.prog.code c.s c.stop t first i e lim
        if e == NOWHERE then go c 0 0 a last r st else go c tail e a last r (.lazy r st pc e lim)
      | _ => .no
    | .body prev st pc ptr count l =>
      match nodeAt c.prog.nodes pc with
      | .minUntil _ body _ _ hi => if count ≥ hi || l == ptr then go c 0 0 a last prev st else go c body ptr a last (.mk prev (count + 1) ptr) st
      | _ => .no
  | .success => if (c.all && ptr != c.stop) || ptr == c.advance then go c 0 0 a last r st else .yes a last ptr
  | .lit ch next => if ptr < c.stop && charAt c.s ptr == ch then go c next (ptr + 1) a last r st else go c 0 0 a last r st
  | .char t i next => if ptr < c.stop && hit c.prog.code t i (charAt c.s ptr) then go c next (ptr + 1) a last r st else go c 0 0 a last r st
  | .mark i next =>
    let l := if i % 2 == 1 then i / 2 + 1 else last
    match st with
    | .nil => go c next ptr (a.set! i (ptr.toNat + 1)) l r .nil
    | st => let old := a[i]!; go c next ptr (a.set! i (ptr.toNat + 1)) l r (.undo st i old last)
  | .at_ k next => if atPlace c.s c.stop k ptr then go c next ptr a last r st else go c 0 0 a last r st
  | .alt first body next cut =>
    if may c.s c.stop first ptr then go c body ptr a last r (if next == 0 || (cut && Subj.isNarrow c.s) then st else .goto r st next ptr)
    else go c next ptr a last r st
  | .altLit ch body next cut =>
    if ptr < c.stop && charAt c.s ptr == ch then go c body ptr a last r (if next == 0 || (cut && Subj.isNarrow c.s) then st else .goto r st next ptr)
    else go c next ptr a last r st
  | .switch which bodies chain =>
    match c.s with
    | .narrow b =>
      let i := if ptr < c.stop then byteAt which (byteAt b ptr).toUSize else 0
      go c (if i == 0 then 0 else bodies[i.toNat - 1]!.toUSize) ptr a last r st
    | _ => go c chain ptr a last r st
  | .rep u => go c u ptr a last (.mk r 0 NOWHERE) st
  | .maxUntil bodyF tailF body tail lo hi =>
    match r with
    | .nil => .no
    | .mk prev count l =>
      if count < lo then go c body ptr a last (.mk prev (count + 1) l) st
      else if count < hi && l != ptr && may c.s c.stop bodyF ptr then
        if may c.s c.stop tailF ptr then go c body ptr a last (.mk prev (count + 1) ptr) (.goto prev st tail ptr)
        else go c body ptr a last (.mk prev (count + 1) ptr) st
      else go c tail ptr a last prev st
  | .minUntil tailF body tail lo _ =>
    match r with
    | .nil => .no
    | .mk prev count l =>
      if count < lo then go c body ptr a last (.mk prev (count + 1) l) st
      else if may c.s c.stop tailF ptr then go c tail ptr a last prev (.body prev st pc ptr count l)
      else go c 0 0 a last prev (.body prev st pc ptr count l)
  | .many t first i tail lo hi cut =>
    -- `ptr` is after the end when a program asks for a match there
    if ptr > c.stop || c.stop - ptr < lo then go c 0 0 a last r st else
    let e := count c.prog.code c.s t i ptr (if hi ≥ c.stop - ptr then c.stop else ptr + hi)
    if e - ptr < lo then go c 0 0 a last r st else
    if cut && (first.usize == 0 || Subj.isNarrow c.s) then
      if may c.s c.stop first e then go c tail e a last r st else go c 0 0 a last r st
    -- the end of the pattern (the last instruction, so the first node made)
    else if tail == 1 && !c.all then go c tail e a last r st
    else if e > ptr + lo && may c.s c.stop first e then go c tail e a last r (.many r st pc (ptr + lo) (e - 1))
    else go c 0 0 a last r (.many r st pc (ptr + lo) e)
  | .lazy t first i tail lo hi =>
    -- `ptr` is after the end when a program asks for a match there
    if ptr > c.stop || c.stop - ptr < lo then go c 0 0 a last r st else
    let e := if lo == 0 then ptr else count c.prog.code c.s t i ptr (ptr + lo)
    if e - ptr < lo then go c 0 0 a last r st else
    let st := Stack.lazy r st pc e (if hi ≥ c.stop - ptr then c.stop else ptr + hi)
    if may c.s c.stop first e then go c tail e a last r st else go c 0 0 a last r st
  | .assert body next back positive =>
    if ptr < back then (if positive then go c 0 0 a last r st else go c next ptr a last r st) else
    match inner c body (ptr - back) a last r with
    | .yes a' last' _ => if positive then go c next ptr a' last' r (redo a last a' st) else go c 0 0 a last r st
    | .no => if positive then go c 0 0 a last r st else go c next ptr a last r st
  | .atomic body next =>
    match inner c body ptr a last r with
    | .yes a' last' e => go c next e a' last' r (redo a last a' st)
    | .no => go c 0 0 a last r st
  | .possessive body next lo hi =>
    match all c body lo hi 0 ptr NOWHERE a last r with
    | .yes a' last' e => go c next e a' last' r (redo a last a' st)
    | .no => go c 0 0 a last r st
  | .group kind g next =>
    let (i, j) := (a[2 * g]!, a[2 * g + 1]!)
    if i == 0 || j < i then go c 0 0 a last r st else
    let e := again c.s c.stop kind (i - 1) (j - 1) ptr
    if e == NOWHERE then go c 0 0 a last r st else go c next e a last r st
  | .cond g yes no =>
    let (i, j) := (a[2 * g]!, a[2 * g + 1]!)
    go c (if i == 0 || j < i then no else yes) ptr a last r st

/-- A part of the pattern on its own. -/
partial def inner (c : @& Ctx) (pc ptr : USize) (a : Array Nat) (last : Nat) (r : Rep) : Res :=
  if c.all || c.advance != NOWHERE then go { c with all := false, advance := NOWHERE } pc ptr a last r .nil else go c pc ptr a last r .nil

/-- As many matches of the body as there are, without a way back. -/
partial def all (c : @& Ctx) (body lo hi n ptr before : USize) (a : Array Nat) (last : Nat) (r : Rep) : Res :=
  if n < lo then
    match inner c body ptr a last r with
    | .yes a last e => all c body lo hi (n + 1) e NOWHERE a last r
    | .no => .no
  else if n < hi && before != ptr then
    match inner c body ptr a last r with
    | .yes a last e => all c body lo hi (n + 1) e ptr a last r
    | .no => .yes a last ptr
  else .yes a last ptr

/-- The choices, with what gives the groups their values in `a` back after they have become those of `b`. -/
partial def redo (a : @& Array Nat) (last : Nat) (b : @& Array Nat) (st : Stack) : Stack :=
  match st with
  | .nil => .nil
  -- a pattern without groups has nothing to give back, not even a last one
  | st => if a.isEmpty then st else (List.range a.size).foldl (fun st i => if a[i]! == b[i]! then st else .undo st i a[i]! last) (.undo st 0 (a.getD 0 0) last)

end

/-- A match: where it begins and ends, its groups (see `Marks`). -/
inductive Hit where
  | no
  | yes (b e : USize) (a : Array Nat) (last : Nat)
deriving Inhabited

@[extern c inline "({ \n%:ifdef __APPLE__\nextern size_t lp_memmem(size_t, size_t, size_t, size_t);\n%:define LP_MEMMEM(a, b, c, d) ((void*)lp_memmem((size_t)(a), b, (size_t)(c), d))\n%:else\nextern void* memmem(const void*, size_t, const void*, size_t);\n%:define LP_MEMMEM memmem\n%:endif\n const uint8_t* s_ = lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#2); \
  const uint8_t* r_ = #3 >= #4 ? 0 : n_ == 1 ? __builtin_memchr(s_ + #3, *lean_sarray_cptr(#2), #4 - #3) : LP_MEMMEM(s_ + #3, #4 - #3, lean_sarray_cptr(#2), n_); \
  r_ ? (size_t)(r_ - s_) : (size_t)-1; })"]
private opaque findPrim (s t : @& ByteArray) (i stop : USize) : USize
def newline : ByteArray := ⟨#[10]⟩
/-- Where the bytes `t` are next in `s`, before `stop`. -/
def find (s t : @& ByteArray) (i stop : USize) : USize := if stop ≤ s.usize then findPrim s t i stop else NOWHERE

/-- First beginning of a line from `i` on, `NOWHERE` if there is none up to `stop`. -/
partial def lineFrom (s : @& Subj) (stop i : USize) : USize :=
  if i > stop then NOWHERE else if i == 0 then 0 else match s with
  | .narrow b =>
    let j := find b newline (i - 1) stop
    if j == NOWHERE then NOWHERE else j + 1
  | _ => if charAt s (i - 1) == 10 then i else lineFrom s stop (i + 1)

/-- First match at or after `i`. -/
partial def search (c : @& Ctx) (i : USize) : Hit :=
  let p := c.prog
  let i := if p.once then i else if p.line then lineFrom c.s c.stop i else match c.s with
    | .narrow b => if p.lead.usize != 0 then find b p.lead i c.stop else if p.first.usize != 0 then skipTo c.s c.stop p.first i else i
    | _ => if p.first.usize != 0 then skipTo c.s c.stop p.first i else i
  if i > c.stop || c.stop - i < p.minWidth || (p.first.usize != 0 && i == c.stop) then .no else
  match go c p.start i p.blank 0 .nil .nil with
  | .yes a last e => .yes i e a last
  | .no => if p.once then .no else search c (i + 1)

/-- Match at `i`. -/
def matchAt (c : @& Ctx) (i : USize) : Hit :=
  if c.stop - i < c.prog.minWidth then .no else
  match go c c.prog.start i c.prog.blank 0 .nil .nil with
  | .yes a last e => .yes i e a last
  | .no => .no

/-- To look for the next match after one from `b` to `e`: an empty one does not count twice. -/
@[inline] def Ctx.after (c : Ctx) (b e : USize) : Ctx :=
  if b == e then { c with advance := e } else if c.advance == NOWHERE then c else { c with advance := NOWHERE }

/-- `f` over the matches from `i`, `left` at most (0: all). -/
@[specialize] partial def eachHit {σ : Type} [Inhabited σ] (c : Ctx) (f : σ → USize → USize → Array Nat → σ) (i left : USize) (s : σ) : σ :=
  match search c i with
  | .no => s
  | .yes b e a _ => let s := f s b e a; if left == 1 then s else eachHit (c.after b e) f e (left - 1) s

@[extern c inline "lean_mk_string_unchecked((const char*)lean_sarray_cptr(#1), lean_sarray_size(#1), lean_sarray_size(#1))"]
private opaque asciiAll (b : @& ByteArray) : String
@[inline] private def putBytes (out b : ByteArray) (i e : USize) : ByteArray :=
  if i < e then let k := out.size; b.copySlice i.toNat out k (e - i).toNat false else out
/-- A subject of bytes with each match replaced with `new`; how many there were. -/
partial def replace (c : Ctx) (b new : @& ByteArray) (i left : USize) (n : Nat) (out : ByteArray) : ByteArray × Nat :=
  match search c i with
  | .no => (putBytes out b i c.stop, n)
  | .yes j e _ _ =>
    let out := putBytes out b i j
    let k := out.size
    let out := new.copySlice 0 out k new.size false
    if left == 1 then (putBytes out b e c.stop, n + 1) else replace (c.after j e) b new e (left - 1) (n + 1) out
/-- The same for a text in ASCII, with a text in ASCII. -/
def replaceA (c : Ctx) (b : ByteArray) (new : String) (left : USize) : String × Nat :=
  let (out, n) := replace c b new.toUTF8 0 left 0 (.emptyWithCapacity b.size)
  (asciiAll out, n)

end Sre
end LeanPython.VM
