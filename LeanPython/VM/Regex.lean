/- Backtracking regular expressions with Python's syntax. -/
import LeanPython.VM.Text
set_option autoImplicit false

namespace LeanPython.VM.Regex

/-- One item of a character class. -/
inductive CC where
  | range (a b : Nat)
  /-- `d`, `w`, `s` or their negations. -/
  | cls (c : Char)
  deriving Inhabited

inductive Re where
  | empty
  | set (neg : Bool) (items : Array CC) (icase : Bool)
  | any (nl : Bool)
  | seq (a b : Re)
  | alt (a b : Re)
  | rep (r : Re) (lo : Nat) (hi : Option Nat) (greedy poss : Bool)
  | group (i : Nat) (r : Re)
  | back (i : Nat) (icase : Bool)
  | look (ahead neg : Bool) (r : Re)
  | cond (i : Nat) (a b : Re)
  | atomic (r : Re)
  /-- `^` `$` (with multiline flag), `A` `Z` `b` `B`. -/
  | anchor (c : Char) (multi : Bool)
  deriving Inhabited

structure Prog where
  re : Re
  groups : Nat
  names : List (String × Nat)
  flags : Nat
  deriving Inhabited

-- flag values as in the `re` module
def fI := 2
def fM := 8
def fS := 16
def fX := 64
def has (fl f : Nat) : Bool := fl &&& f != 0

structure PS where
  s : Array Char
  i : Nat := 0
  groups : Nat := 0
  names : List (String × Nat) := []
  flags : Nat

abbrev P := StateT PS (Except String)

def peek (k : Nat := 0) : P (Option Char) := do let st ← get; return st.s[st.i + k]?
def skip (k : Nat := 1) : P Unit := modify fun st => { st with i := st.i + k }
def fail {α : Type} (m : String) : P α := do throw s!"{m} at position {(← get).i}"
def eat (c : Char) : P Bool := do if (← peek) == some c then skip; return true else return false

partial def nat? (acc : Option Nat := none) : P (Option Nat) := do
  match ← peek with
  | some c => if c.isDigit then skip; nat? (some (acc.getD 0 * 10 + (c.toNat - 48))) else return acc
  | none => return acc

partial def until_ (stop : Char) (acc : String := "") : P String := do
  match ← peek with
  | none => fail s!"missing {stop}, unterminated name"
  | some c => skip; if c == stop then return acc else until_ stop (acc.push c)

partial def hexN (n : Nat) (acc : Nat := 0) : P Nat := do
  if n == 0 then return acc
  match (← peek).bind digitVal with
  | some d => if d < 16 then skip; hexN (n - 1) (acc * 16 + d) else fail "incomplete escape"
  | none => fail "incomplete escape"

/-- Escape after the backslash: a class or a literal character. -/
def escape (inSet : Bool) : P (CC ⊕ Char) := do
  let some c ← peek | fail "bad escape (end of pattern)"
  skip
  match c with
  | 'd' | 'D' | 'w' | 'W' | 's' | 'S' => return .inl (.cls c)
  | 'n' => return .inr '\n'
  | 't' => return .inr '\t'
  | 'r' => return .inr '\r'
  | 'f' => return .inr (Char.ofNat 12)
  | 'v' => return .inr (Char.ofNat 11)
  | 'a' => return .inr (Char.ofNat 7)
  | '0' => return .inr (Char.ofNat 0)
  | 'x' => return .inr (Char.ofNat (← hexN 2))
  | 'u' => return .inr (Char.ofNat (← hexN 4))
  | 'U' => return .inr (Char.ofNat (← hexN 8))
  | 'b' => if inSet then return .inr (Char.ofNat 8) else fail "bad escape"
  | c => if c.isAlpha then fail s!"bad escape \\{c}" else return .inr c

partial def parseSet (acc : Array CC) (first : Bool) : P (Array CC) := do
  let some c ← peek | fail "unterminated character set"
  skip
  if c == ']' && !first then return acc
  let it ← if c == '\\' then escape true else pure (.inr c)
  match it with
  | .inl k => parseSet (acc.push k) false
  | .inr a =>
    if (← peek) == some '-' && (← peek 1) != some ']' && (← peek 1).isSome then
      skip
      let some d ← peek | fail "unterminated character set"
      skip
      let e ← if d == '\\' then escape true else pure (.inr d)
      match e with
      | .inl _ => fail s!"bad character range {a}-{d}"
      | .inr b =>
        if b.toNat < a.toNat then fail s!"bad character range {a}-{b}"
        parseSet (acc.push (.range a.toNat b.toNat)) false
    else parseSet (acc.push (.range a.toNat a.toNat)) false

def lit (c : Char) : P Re := do return .set false #[.range c.toNat c.toNat] (has (← get).flags fI)

mutual
partial def pAlt : P Re := do
  let a ← pSeq .empty
  if ← eat '|' then return .alt a (← pAlt) else return a

partial def pSeq (acc : Re) : P Re := do
  match ← peek with
  | none | some '|' | some ')' => return acc
  | some c =>
    if has (← get).flags fX then
      if isSpace c then skip; return ← pSeq acc
      if c == '#' then
        repeat do
          match ← peek with
          | none => break
          | some c => skip; if c == '\n' then break
        return ← pSeq acc
    let some a ← pAtom | pSeq acc
    let r ← pQuant a
    pSeq (match acc with | .empty => r | _ => .seq acc r)

partial def pQuant (a : Re) : P Re := do
  let st ← get
  let q ← match ← peek with
    | some '*' => do skip; pure (some (0, none))
    | some '+' => do skip; pure (some (1, none))
    | some '?' => do skip; pure (some (0, some 1))
    | some '{' => do
      skip
      let lo ← nat?
      let hi ← if ← eat ',' then (do let h ← nat?; pure (some h)) else pure (lo.map some)
      if (← peek) == some '}' && !(lo.isNone && hi == none) then
        skip
        pure (some (lo.getD 0, hi.getD none))
      else set st; pure none
    | _ => pure none
  match q with
  | none => return a
  | some (lo, hi) =>
    if hi.any (· < lo) then fail "min repeat greater than max repeat"
    let lazy ← eat '?'
    let poss ← if lazy then pure false else eat '+'
    if [some '*', some '+', some '?'].contains (← peek) then fail "multiple repeat"
    return .rep a lo hi (!lazy) poss

partial def pAtom : P (Option Re) := do
  let some c ← peek | return none
  let fl := (← get).flags
  match c with
  | '.' => skip; return some (.any (has fl fS))
  | '^' => skip; return some (.anchor '^' (has fl fM))
  | '$' => skip; return some (.anchor '$' (has fl fM))
  | '[' => do
    skip
    let neg ← eat '^'
    return some (.set neg (← parseSet #[] true) (has fl fI))
  | '*' | '+' | '?' => fail "nothing to repeat"
  | '(' => skip; pGroup fl
  | '{' => do
    skip
    return some (← lit '{')
  | '\\' => do
    skip
    match ← peek with
    | some 'b' => skip; return some (.anchor 'b' false)
    | some 'B' => skip; return some (.anchor 'B' false)
    | some 'A' => skip; return some (.anchor 'A' false)
    | some 'Z' => skip; return some (.anchor 'Z' false)
    | some d =>
      if d.isDigit && d != '0' then
        let n := (← nat?).getD 0
        if n > (← get).groups then fail s!"invalid group reference {n}"
        return some (.back n (has fl fI))
      match ← escape false with
      | .inl k => return some (.set false #[k] false)
      | .inr c => return some (← lit c)
    | none => fail "bad escape (end of pattern)"
  | c => skip; return some (← lit c)

partial def pGroup (fl : Nat) : P (Option Re) := do
  let close (r : Re) : P (Option Re) := do
    if !(← eat ')') then fail "missing ), unterminated subpattern"
    modify fun st => { st with flags := fl }
    return some r
  let capture (name : Option String) : P (Option Re) := do
    let n := (← get).groups + 1
    modify fun st => { st with groups := n, names := st.names ++ (name.map (·, n)).toList }
    let r ← pAlt
    close (.group n r)
  if !(← eat '?') then return ← capture none
  let some c ← peek | fail "unexpected end of pattern"
  skip
  match c with
  | ':' => close (← pAlt)
  | '=' => close (.look true false (← pAlt))
  | '!' => close (.look true true (← pAlt))
  | '>' => close (.atomic (← pAlt))
  | '#' => discard <| until_ ')'; return none
  | '<' =>
    if ← eat '=' then close (.look false false (← pAlt))
    else if ← eat '!' then close (.look false true (← pAlt))
    else fail "unknown extension ?<"
  | 'P' =>
    if ← eat '<' then
      let n ← until_ '>'
      if !isIdentS n then fail s!"bad character in group name {strRepr n}"
      if ((← get).names.lookup n).isSome then fail s!"redefinition of group name {strRepr n}"
      capture (some n)
    else if ← eat '=' then
      let n ← until_ ')'
      match (← get).names.lookup n with
      | some i => return some (.back i (has fl fI))
      | none => fail s!"unknown group name {strRepr n}"
    else fail "unknown extension ?P"
  | '(' =>
    let n ← until_ ')'
    let names := (← get).names
    let some i := n.toNat?.orElse fun _ => names.lookup n | fail s!"unknown group name {strRepr n}"
    match ← pAlt with
    | .alt a b => close (.cond i a b)
    | a => close (.cond i a .empty)
  | _ =>
    -- inline flags
    modify fun st => { st with i := st.i - 1 }
    let rec go (on : Bool) (fl' : Nat) : P (Nat × Char) := do
      let some c ← peek | fail "missing -, : or )"
      skip
      match c with
      | ')' | ':' => return (fl', c)
      | '-' => go false fl'
      | c =>
        let some b := [('i', 2), ('m', 8), ('s', 16), ('x', 64), ('a', 256), ('u', 32), ('L', 4)].lookup c | fail "unknown extension"
        go on (if on then fl' ||| b else fl' - (fl' &&& b))
    let (fl', e) ← go true fl
    modify fun st => { st with flags := fl' }
    if e == ')' then return none
    close (← pAlt)
end

def compile (src : String) (flags : Nat) : Except String Prog := do
  let (r, st) ← pAlt.run { s := src.toList.toArray, flags }
  if st.i < st.s.size then throw s!"unbalanced parenthesis at position {st.i}"
  return { re := r, groups := st.groups, names := st.names, flags := st.flags }

-- ============================================================
-- Matching
-- ============================================================

def isWord (c : Char) : Bool := c == '_' || c.isAlphanum || (c.toNat ≥ 128 && isAlphaC c)

def inCC (n : Nat) (c : Char) : CC → Bool
  | .range a b => a ≤ n && n ≤ b
  | .cls 'd' => c.isDigit | .cls 'D' => !c.isDigit
  | .cls 'w' => isWord c | .cls 'W' => !isWord c
  | .cls 's' => isSpace c | .cls _ => !isSpace c

def inSet (neg : Bool) (items : Array CC) (icase : Bool) (c : Char) : Bool :=
  let hit (c : Char) := items.any (inCC c.toNat c)
  (hit c || (icase && (hit (lowerC c) || hit ((upperC c).toList.head!)))) != neg

abbrev Caps := Array (Option (Nat × Nat))
abbrev Res := Option (Nat × Caps)

/-- Test for expressions consuming exactly one character. -/
def single? : Re → Option (Char → Bool)
  | .set n it ic => some (inSet n it ic)
  | .any nl => some fun c => nl || c != '\n'
  | _ => none

variable (s : Array Char) (stop : Nat)

partial def m (r : Re) (i : Nat) (cs : Caps) (k : Nat → Caps → Res) : Res :=
  match r with
  | .empty => k i cs
  | .set n it ic => if i < stop && inSet n it ic s[i]! then k (i + 1) cs else none
  | .any nl => if i < stop && (nl || s[i]! != '\n') then k (i + 1) cs else none
  | .seq a b => m a i cs fun i cs => m b i cs k
  | .alt a b => match m a i cs k with | some r => some r | none => m b i cs k
  | .group n r => m r i cs fun j cs => k j (cs.set! n (some (i, j)))
  | .atomic r => match m r i cs fun i cs => some (i, cs) with
    | some (i, cs) => k i cs
    | none => none
  | .back n ic => match cs[n]?.join with
    | none => none
    | some (a, b) =>
      let len := b - a
      if i + len ≤ stop && (List.range len).all fun j => s[a + j]! == s[i + j]! || (ic && lowerC s[a + j]! == lowerC s[i + j]!) then k (i + len) cs else none
  | .look ahead neg r =>
    let res := if ahead then m r i cs fun i cs => some (i, cs)
      else (List.range (i + 1)).findSome? fun d => m r (i - d) cs fun j cs => if j == i then some (j, cs) else none
    match res, neg with
    | some (_, cs'), false => k i cs'
    | none, true => k i cs
    | _, _ => none
  | .cond n a b => if (cs[n]?.join).isSome then m a i cs k else m b i cs k
  | .anchor c multi =>
    let word (j : Nat) := j < s.size && isWord s[j]!
    let wb := (i > 0 && word (i - 1)) != word i
    let ok := match c with
      | '^' => i == 0 || (multi && s[i - 1]! == '\n')
      | '$' => i == stop || (i + 1 == stop && s[i]! == '\n') || (multi && s[i]! == '\n')
      | 'A' => i == 0
      | 'Z' => i == stop
      | 'b' => wb
      | _ => !wb
    if ok then k i cs else none
  | .rep r lo hi greedy poss =>
    match single? r with
    | some p =>
      let lim := match hi with | some h => min stop (i + h) | none => stop
      if greedy then
        let top := run p i lim
        if poss then (if top ≥ i + lo then k top cs else none) else down (i + lo) top cs k
      else
        let first := run p i (min lim (i + lo))
        if first < i + lo then none else up p first lim cs k
    | none =>
      if poss then m (.atomic (.rep r lo hi greedy false)) i cs k
      else loop r lo hi greedy 0 i cs k
where
  run (p : Char → Bool) (i lim : Nat) : Nat := if i < lim && p s[i]! then run p (i + 1) lim else i
  down (lo i : Nat) (cs : Caps) (k : Nat → Caps → Res) : Res :=
    if i < lo then none else
    match k i cs with
    | some r => some r
    | none => if i == 0 then none else down lo (i - 1) cs k
  up (p : Char → Bool) (i lim : Nat) (cs : Caps) (k : Nat → Caps → Res) : Res :=
    match k i cs with
    | some r => some r
    | none => if i < lim && p s[i]! then up p (i + 1) lim cs k else none
  loop (r : Re) (lo : Nat) (hi : Option Nat) (greedy : Bool) (n i : Nat) (cs : Caps) (k : Nat → Caps → Res) : Res :=
    let more (_ : Unit) := if hi.any (n ≥ ·) then none else
      -- an empty iteration past the minimum would loop forever
      m r i cs fun j cs => if j == i && n ≥ lo then none else loop r lo hi greedy (n + 1) j cs k
    if n < lo then more ()
    else if greedy then match more () with | some r => some r | none => k i cs
    else match k i cs with | some r => some r | none => more ()

/-- `mode`: 0 match at `pos`, 1 search, 2 full match. -/
partial def exec (p : Prog) (mode pos : Nat) : Option Caps :=
  let r := m s stop p.re pos (Array.replicate (p.groups + 1) none) fun j cs =>
    if mode == 2 && j != stop then none else some (j, cs)
  match r with
  | some (j, cs) => some (cs.set! 0 (some (pos, j)))
  | none => if mode == 1 && pos < stop then exec p mode (pos + 1) else none

end LeanPython.VM.Regex
