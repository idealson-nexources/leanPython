/- Parser for valid programs. When it fails, `Grammar.lean` finds the message CPython gives. -/
import LeanPython.VM.Tokens
set_option autoImplicit false

namespace LeanPython.VM.Syn

structure PS where
  i : Nat := 0
  /-- How much deeper the source may still be nested. -/
  room : Nat := 0
  /-- Type comments, by line and column of the node they are for. -/
  notes : Array ((Nat × Nat) × String) := #[]
abbrev P := ReaderT (Array Tok) (EStateM Err PS)

namespace Parse

@[inline] def pos : P Nat := return (← get).i
@[inline] def tk : P Tk := do return ((← read)[(← get).i]!).1
def tkAt (k : Nat) : P Tk := do return (((← read)[(← get).i + k]?).getD (.eof, {})).1
@[inline] def next : P Unit := modify fun s => { s with i := s.i + 1 }
/-- Range from token `a` to the last one consumed. -/
@[inline] def sp (a : Nat) : P Sp := do let t ← read; return (t[a]!.2).to (t[(← get).i - 1]!).2
def fail {α : Type} : P α := do
  match (← read)[(← get).i]! with
  | (.bad e, _) => throw e
  | (_, p) => throw ⟨"invalid syntax", p, 0⟩
def isOp (s : String) : P Bool := return match ← tk with | .op t => t == s | _ => false
def eat (s : String) : P Bool := do if ← isOp s then next; return true else return false
/-- `eat s` only if `c`; `c && (← eat s)` would always consume. -/
def eatIf (c : Bool) (s : String) : P Bool := do if c then eat s else return false
def need (s : String) : P Unit := do if !(← eat s) then fail
def ident : P String := do match ← tk with | .name n => next; return n | _ => fail
def newline : P Unit := do match ← tk with | .newline => next | _ => fail
/-- A type comment, for the node that starts at token `a`. -/
def note (a : Nat) : P Unit := do
  if let .tc s ← tk then
    let p := (← read)[a]!.2
    modify fun st => { st with i := st.i + 1, notes := st.notes.push ((p.l, p.c), s) }
def tooDeep : Err := ⟨"MemoryError: Parser stack overflowed - Python source too complex to parse", {}, 0⟩
def attempt {α : Type} (x : P α) : P (Option α) := do
  let s ← get
  try return some (← x)
  catch e =>
    -- another way to read it would not be the one that CPython takes
    if e.msg == tooDeep.msg then throw e
    set s; return none
/-- The nesting that is read at once. For more, `Grammar.lean` says first whether CPython's parser reads it: it counts its rules, up to 6,000, and no
count here gives the same places (`parseSrc`, `Eval.lean`). -/
def most : Nat := 2000
/-- Bound the nesting of the input. -/
@[inline] def deeper {α : Type} (x : P α) : P α := do
  let d := (← get).room
  if d == 0 then throw tooDeep
  modify ({ · with room := d - 1 })
  let r ← x
  modify ({ · with room := d })
  return r

/-- Check an expression used as an assignment target. -/
partial def target (star : Bool) : Expr → P Unit
  | .name .. | .attribute .. | .subscript .. => pure ()
  | .tuple es _ | .list_ es _ => es.forM (target true)
  | .starred e _ => if star then target false e else fail
  | _ => fail
partial def delTarget : Expr → P Unit
  | .name .. | .attribute .. | .subscript .. => pure ()
  | .tuple es _ | .list_ es _ => es.forM delTarget
  | _ => fail
def single : Expr → P Unit
  | .name .. | .attribute .. | .subscript .. => pure ()
  | _ => fail

def binPrec : String → Option (Nat × BinOp)
  | "|" => some (1, .bitOr) | "^" => some (2, .bitXor) | "&" => some (3, .bitAnd)
  | "<<" => some (4, .lShift) | ">>" => some (4, .rShift)
  | "+" => some (5, .add) | "-" => some (5, .sub)
  | "*" => some (6, .mult) | "/" => some (6, .div) | "//" => some (6, .floorDiv) | "%" => some (6, .mod) | "@" => some (6, .matMult)
  | _ => none

def augOp : String → Option BinOp
  | "+=" => some .add | "-=" => some .sub | "*=" => some .mult | "/=" => some .div | "//=" => some .floorDiv | "%=" => some .mod
  | "@=" => some .matMult | "&=" => some .bitAnd | "|=" => some .bitOr | "^=" => some .bitXor | "<<=" => some .lShift | ">>=" => some .rShift
  | "**=" => some .pow | _ => none

def cmpOp? : P (Option CmpOp) := do
  let .op s ← tk | return none
  let one (c : CmpOp) : P (Option CmpOp) := do next; return some c
  match s with
  | "==" => one .eq | "!=" => one .notEq | "<" => one .lt | "<=" => one .ltE | ">" => one .gt | ">=" => one .gtE | "in" => one .in_
  | "is" => next; if ← eat "not" then return some .isNot else return some .is_
  | "not" => match ← tkAt 1 with
    | .op "in" => next; next; return some .notIn
    | _ => return none
  | _ => return none

/-- Tokens that cannot start an expression, ending an optional trailing comma. -/
def exprStart : P Bool := do
  match ← tk with
  | .name _ | .num _ | .str .. | .bytes _ | .fstr _ => return true
  | .op s => return ["(", "[", "{", "-", "+", "~", "...", "None", "True", "False", "not", "lambda", "await"].contains s
  | .bad _ => fail
  | _ => return false

/-- Add a piece of a string, joining text to the text before it. -/
def pushPart (parts : Array Expr) (e : Expr) : Array Expr :=
  match e, parts.back? with
  | .constant (.string t _) q, some (.constant (.string s u) p) => parts.pop.push (.constant (.string (s ++ t) u) (p.to q))
  | e, _ => parts.push e

mutual

partial def expression : P Expr := deeper do
  let a ← pos
  if ← isOp "lambda" then
    next
    let ps ← params true
    need ":"
    let b ← expression
    return .lambda_ ps b (← sp a)
  let e ← disjunction
  if ← isOp "if" then
    next
    let c ← disjunction
    need "else"
    let f ← expression
    return .ifExp c e f (← sp a)
  return e

partial def disjunction : P Expr := do
  let a ← pos
  let e ← conjunction
  if !(← isOp "or") then return e
  let mut es := #[e]
  while ← eat "or" do es := es.push (← conjunction)
  return .boolOp .or_ es.toList (← sp a)

partial def conjunction : P Expr := do
  let a ← pos
  let e ← inversion
  if !(← isOp "and") then return e
  let mut es := #[e]
  while ← eat "and" do es := es.push (← inversion)
  return .boolOp .and_ es.toList (← sp a)

partial def inversion : P Expr := do
  let a ← pos
  if ← eat "not" then
    let e ← deeper inversion
    return .unaryOp .not_ e (← sp a)
  let e ← binary 1
  let mut rest := #[]
  repeat do
    let some op ← cmpOp? | break
    rest := rest.push (op, ← binary 1)
  if rest.isEmpty then return e
  return .compare e rest.toList (← sp a)

/-- Operators from `|` (level 1) to `*` (level 6). -/
partial def binary (lvl : Nat) : P Expr := do
  let a ← pos
  let mut e ← factor
  repeat do
    let .op s ← tk | break
    let some (p, op) := binPrec s | break
    if p < lvl then break
    next
    let r ← binary (p + 1)
    e := .binOp e op r (← sp a)
  return e

partial def bitwiseOr : P Expr := binary 1

partial def factor : P Expr := do
  let a ← pos
  let un (op : UnaryOp) : P Expr := do next; let e ← deeper factor; return .unaryOp op e (← sp a)
  match ← tk with
  | .op "-" => un .uSub
  | .op "+" => un .uAdd
  | .op "~" => un .invert
  | _ =>
    let b ← if ← eat "await" then
        let e ← primary
        pure (Expr.await_ e (← sp a))
      else primary
    if ← eat "**" then
      let e ← deeper factor
      return .binOp b .pow e (← sp a)
    return b

partial def primary : P Expr := do
  let a ← pos
  let mut e ← atom
  repeat do
    match ← tk with
    | .op "." => next; let n ← ident; e := .attribute e n (← sp a)
    | .op "(" =>
      let o ← pos
      next
      let (as, ks) ← callArgs o
      e := .call e as ks (← sp a)
    | .op "[" =>
      next
      let i ← slices
      need "]"
      e := .subscript e i (← sp a)
    | _ => break
  return e

/-- Arguments after the `(` at token `o`, with the closing parenthesis. -/
partial def callArgs (o : Nat) : P (List Expr × List CallKeyword) := deeper do
  let mut as := #[]
  let mut ks := #[]
  let mut dstar := false
  repeat do
    if ← eat ")" then break
    let a ← pos
    match ← tk with
    | .op "**" =>
      next
      let e ← expression
      ks := ks.push (CallKeyword.mk none e (← sp a))
      dstar := true
    | .op "*" =>
      if dstar then fail
      next
      let e ← expression
      as := as.push (.starred e (← sp a))
    | t =>
      let kw ← match t with
        | .name _ => match ← tkAt 1 with | .op "=" => pure true | _ => pure false
        | _ => pure false
      if kw then
        let n ← ident
        next
        let e ← expression
        ks := ks.push (CallKeyword.mk (some n) e (← sp a))
      else
        if !ks.isEmpty then fail
        let e ← namedExpr
        if (← isOp "for") || (← isOp "async") then
          -- a generator expression must be the only argument
          if !as.isEmpty then fail
          let gs ← compFor
          need ")"
          as := as.push (.generatorExp e gs (← sp o))
          break
        as := as.push e
    if ← eat ")" then break
    need ","
  return (as.toList, ks.toList)

partial def slices : P Expr := deeper do
  let a ← pos
  let one : P Expr := do
    let s ← pos
    if ← eat "*" then let e ← expression; return .starred e (← sp s)
    let named ← match ← tk with | .name _ => pure ((← tkAt 1) matches .op ":=") | _ => pure false
    let lo ← if ← isOp ":" then pure none else some <$> namedExpr
    if named && (← isOp ":") then fail
    if !(← isOp ":") then match lo with | some e => return e | none => fail
    next
    let stops : P Bool := return (← isOp ":") || (← isOp "]") || (← isOp ",")
    let hi ← if ← stops then pure none else some <$> expression
    let st ← if ← eat ":" then (if ← stops then pure none else some <$> expression) else pure none
    return .slice lo hi st (← sp s)
  let e ← one
  if !(← isOp ",") then
    return match e with | .starred _ p => .tuple [e] p | _ => e
  let mut es := #[e]
  while ← eat "," do
    if ← isOp "]" then break
    es := es.push (← one)
  return .tuple es.toList (← sp a)

partial def compFor : P (List Comprehension) := do
  let mut gs := #[]
  repeat do
    let as ← if ← isOp "async" then (do next; pure true) else pure false
    if !as && !(← isOp "for") then break
    need "for"
    let t ← targets
    need "in"
    let it ← disjunction
    let mut ifs := #[]
    while ← eat "if" do ifs := ifs.push (← disjunction)
    gs := gs.push (Comprehension.mk t it ifs.toList as)
  return gs.toList

/-- Targets of a `for`, up to `in`. -/
partial def targets : P Expr := do
  let a ← pos
  let one : P Expr := do
    let s ← pos
    if ← eat "*" then let e ← bitwiseOr; return .starred e (← sp s)
    bitwiseOr
  let e ← one
  if !(← isOp ",") then target true e; return e
  let mut es := #[e]
  while ← eat "," do
    if (← isOp "in") || (← isOp "=") then break
    es := es.push (← one)
  let t := Expr.tuple es.toList (← sp a)
  target true t
  return t

partial def namedExpr : P Expr := do
  match ← tk with
  | .name n => match ← tkAt 1 with
    | .op ":=" =>
      let a ← pos
      next
      let np ← sp a
      next
      let v ← expression
      return .namedExpr (.name n np) v (← sp a)
    | _ => expression
  | _ => expression

partial def starNamed : P Expr := do
  let a ← pos
  if ← eat "*" then let e ← bitwiseOr; return .starred e (← sp a)
  namedExpr

partial def starExpr : P Expr := do
  let a ← pos
  if ← eat "*" then let e ← bitwiseOr; return .starred e (← sp a)
  expression

partial def starExprs : P Expr := do
  let a ← pos
  let e ← starExpr
  if !(← isOp ",") then return e
  let mut es := #[e]
  while ← eat "," do
    if !((← isOp "*") || (← exprStart)) then break
    es := es.push (← starExpr)
  return .tuple es.toList (← sp a)

partial def yieldOr (x : P Expr) : P Expr := do
  if !(← isOp "yield") then return ← x
  let a ← pos
  next
  if ← eat "from" then
    let e ← expression
    return .yieldFrom e (← sp a)
  if (← isOp "*") || (← exprStart) then
    let e ← starExprs
    return .yield_ (some e) (← sp a)
  return .yield_ none (← sp a)

/-- Comma-separated items before `close`. -/
partial def items (first : Expr) (close : String) : P (List Expr) := do
  let mut es := #[first]
  while ← eat "," do
    if ← isOp close then break
    es := es.push (← starNamed)
  return es.toList

partial def fparts (ps : Array FPart) : P (List Expr) := do
  let mut out := #[]
  for p in ps do
    match p with
    | .lit s p => if !s.isEmpty then out := pushPart out (.constant (.string s) p)
    | .bad e => throw e
    | .expr toks _ conv spec p =>
      let d := (← get).room
      let e ← match ((do let e ← yieldOr starExprs; (match ← tk with | .eof => pure () | _ => fail); return e : P Expr).run toks).run { i := 0, room := d - 1 } with
        | .ok e _ => pure e
        | .error e _ => throw e
      let sp' ← match spec with
        | some (ps, q) => some <$> (return Expr.fstring (← fparts ps) q)
        | none => pure none
      out := out.push (.formattedValue e conv sp' p)
  return out.toList

/-- Adjacent string literals. -/
partial def strings : P Expr := do
  let a ← pos
  match ← tk, ← tkAt 1 with
  | .str s u, .op _ | .str s u, .newline => next; return .constant (.string s u) (← sp a)
  | _, _ => pure ()
  let mut parts : Array Expr := #[]
  let mut isF := false
  let mut isB := false
  let mut n := 0
  let mut u0 := false
  let mut bs := ByteArray.empty
  repeat do
    let q := (← read)[← pos]!.2
    match ← tk with
    | .str s u =>
      if isB then fail
      if n == 0 then u0 := u
      -- join a run of plain literals first
      let mut buf := s
      let mut q := q
      repeat do
        match ← tkAt 1 with
        | .str t _ => next; buf := buf ++ t; q := q.to (← read)[← pos]!.2
        | _ => break
      parts := pushPart parts (.constant (.string buf u) q)
    | .fstr ps =>
      if isB then fail
      isF := true
      for e in ← fparts ps do parts := pushPart parts e
    | .bytes b =>
      if n > 0 && !isB then fail
      isB := true
      bs := bs ++ b
    | _ => break
    next
    n := n + 1
  let p ← sp a
  if isB then return .constant (.bytes bs) p
  if isF then return .fstring (parts.toList.filter fun e => match e with | .constant (.string "" _) _ => false | _ => true) p
  match parts[0]? with
  | some (Expr.constant (.string s _) _) => return .constant (.string s u0) p
  | _ => fail

partial def atom : P Expr := do
  let a ← pos
  match ← tk with
  | .name n => next; return .name n (← sp a)
  | .num c => next; return .constant c (← sp a)
  | .str .. | .bytes _ | .fstr _ => strings
  | .op s => match s with
    | "(" => deeper do
      next
      if ← eat ")" then return .tuple [] (← sp a)
      if ← isOp "yield" then
        let e ← yieldOr fail
        need ")"
        return e
      let e ← starNamed
      match ← tk with
      | .op ")" =>
        if e matches .starred .. then fail
        next
        return e
      | .op "," =>
        let es ← items e ")"
        need ")"
        return .tuple es (← sp a)
      | _ =>
        if e matches .starred .. then fail
        let gs ← compFor
        if gs.isEmpty then fail
        need ")"
        return .generatorExp e gs (← sp a)
    | "[" => deeper do
      next
      if ← eat "]" then return .list_ [] (← sp a)
      let e ← starNamed
      if (← isOp "for") || (← isOp "async") then
        if e matches .starred .. then fail
        let gs ← compFor
        need "]"
        return .listComp e gs (← sp a)
      let es ← items e "]"
      need "]"
      return .list_ es (← sp a)
    | "{" => deeper do
      next
      if ← eat "}" then return .dict [] (← sp a)
      let isDict ← isOp "**"
      if !isDict then
        let walrus := match ← tkAt 1 with | .op ":=" => true | _ => false
        let e ← starNamed
        if !(← isOp ":") then
          if (← isOp "for") || (← isOp "async") then
            if e matches .starred .. then fail
            let gs ← compFor
            need "}"
            return .setComp e gs (← sp a)
          let es ← items e "}"
          need "}"
          return .set_ es (← sp a)
        if walrus || e matches .starred .. then fail
        next
        let v ← expression
        if (← isOp "for") || (← isOp "async") then
          let gs ← compFor
          need "}"
          return .dictComp e v gs (← sp a)
        let mut ps := #[(some e, v)]
        while ← eat "," do
          if ← isOp "}" then break
          ps := ps.push (← pair)
        need "}"
        return .dict ps.toList (← sp a)
      let mut ps := #[← pair]
      while ← eat "," do
        if ← isOp "}" then break
        ps := ps.push (← pair)
      need "}"
      return .dict ps.toList (← sp a)
    | "None" => next; return .constant .none_ (← sp a)
    | "True" => next; return .constant .true_ (← sp a)
    | "False" => next; return .constant .false_ (← sp a)
    | "..." => next; return .constant .ellipsis (← sp a)
    | _ => fail
  | _ => fail

partial def pair : P (Option Expr × Expr) := do
  if ← eat "**" then return (none, ← bitwiseOr)
  let k ← expression
  need ":"
  return (some k, ← expression)

/-- Parameters of a function (up to `)`) or of a lambda (up to `:`). -/
partial def params (lam : Bool) : P Arguments := do
  let close := if lam then ":" else ")"
  let arg (star : Bool) : P Arg := do
    let a ← pos
    let n ← ident
    let ann ← if ← eatIf (!lam) ":" then
        let s ← pos
        if ← eatIf (star) "*" then
          let e ← bitwiseOr
          pure (some (Expr.starred e (← sp s)))
        else some <$> expression
      else pure none
    return .mk n ann (← sp a)
  let mut po : Array Arg := #[]
  let mut ps : Array Arg := #[]
  let mut ds : Array Expr := #[]
  let mut va : Option Arg := none
  let mut ko : Array Arg := #[]
  let mut kd : Array (Option Expr) := #[]
  let mut kw : Option Arg := none
  let mut slash := false
  let mut star := false
  let mut bare := false
  repeat do
    if ← isOp close then break
    if kw.isSome then fail
    let first ← pos
    let first := match ← tk with | .op "*" | .op "**" => first + 1 | _ => first
    match ← tk with
    | .op "/" =>
      if slash || star || ps.isEmpty then fail
      next
      slash := true
      po := ps
      ps := #[]
    | .op "**" => next; kw := some (← arg false)
    | .op "*" =>
      if star then fail
      next
      star := true
      if ← isOp "," then bare := true else va := some (← arg true)
    | _ =>
      let x ← arg false
      let d ← if ← eat "=" then some <$> expression else pure none
      if star then
        ko := ko.push x
        kd := kd.push d
      else
        ps := ps.push x
        match d with
        | some d => ds := ds.push d
        | none => if !ds.isEmpty then fail
    note first
    if ← isOp close then break
    need ","
    if !(star && bare && ko.isEmpty) then note first
  if bare && ko.isEmpty then fail
  return .mk po.toList ps.toList va ko.toList kd.toList kw ds.toList

end

-- ============================================================
-- Patterns
-- ============================================================

def signed : P Expr := do
  let a ← pos
  let num : P Expr := do match ← tk with | .num c => let s ← pos; next; return .constant c (← sp s) | _ => fail
  let real ← if ← eat "-" then (do let e ← num; pure (Expr.unaryOp .uSub e (← sp a))) else num
  match ← tk with
  | .op "+" => next; let i ← imag; return .binOp real .add i (← sp a)
  | .op "-" => next; let i ← imag; return .binOp real .sub i (← sp a)
  | _ => return real
where
  imag : P Expr := do match ← tk with
    | .num c@(.imaginary _) => let s ← pos; next; return .constant c (← sp s)
    | _ => fail

def dotted (a : Nat) : P Expr := do
  let mut e := Expr.name (← ident) (← sp a)
  while ← eat "." do let n ← ident; e := .attribute e n (← sp a)
  return e

mutual
partial def pattern : P MatchPattern := deeper do
  let a ← pos
  let first ← closed
  let mut ps := #[first]
  while ← eat "|" do ps := ps.push (← closed)
  let p ← if ps.size == 1 then pure first else return ← asPart (.matchOr ps.toList (← sp a)) a
  asPart p a
where
  asPart (p : MatchPattern) (a : Nat) : P MatchPattern := do
    if ← eat "as" then
      let n ← ident
      if n == "_" then fail
      return .matchAs (some p) (some n) (← sp a)
    return p

partial def maybeStar : P MatchPattern := do
  let a ← pos
  if ← eat "*" then
    let n ← ident
    return .matchStar (if n == "_" then none else some n) (← sp a)
  pattern

partial def closed : P MatchPattern := do
  let a ← pos
  match ← tk with
  | .num _ | .op "-" => let e ← signed; return .matchValue e (← sp a)
  | .str .. | .bytes _ | .fstr _ => let e ← strings; return .matchValue e (← sp a)
  | .op "None" => next; return .matchSingleton .none_ (← sp a)
  | .op "True" => next; return .matchSingleton .true_ (← sp a)
  | .op "False" => next; return .matchSingleton .false_ (← sp a)
  | .name n =>
    let e ← dotted a
    if ← isOp "(" then
      next
      let mut ps := #[]
      let mut ns := #[]
      let mut ks := #[]
      repeat do
        if ← eat ")" then break
        match ← tk, ← tkAt 1 with
        | .name n, .op "=" => next; next; ns := ns.push n; ks := ks.push (← pattern)
        | _, _ =>
          if !ns.isEmpty then fail
          ps := ps.push (← pattern)
        if ← eat ")" then break
        need ","
      return .matchClass e ps.toList ns.toList ks.toList (← sp a)
    if e matches .name .. then return .matchAs none (if n == "_" then none else some n) (← sp a)
    return .matchValue e (← sp a)
  | .op "(" =>
    next
    if ← eat ")" then return .matchSequence [] (← sp a)
    let p ← maybeStar
    if (← isOp ")") && !(p matches .matchStar ..) then next; return p
    need ","
    let ps ← more ")" p
    return .matchSequence ps (← sp a)
  | .op "[" =>
    next
    if ← eat "]" then return .matchSequence [] (← sp a)
    let p ← maybeStar
    if ← eat "]" then return .matchSequence [p] (← sp a)
    need ","
    let ps ← more "]" p
    return .matchSequence ps (← sp a)
  | .op "{" =>
    next
    let mut ks := #[]
    let mut ps := #[]
    let mut rest := none
    repeat do
      if ← eat "}" then break
      if rest.isSome then fail
      if ← eat "**" then
        let n ← ident
        if n == "_" then fail
        rest := some n
      else
        let k ← match ← tk with
          | .num _ | .op "-" => signed
          | .str .. | .bytes _ | .fstr _ => strings
          | .op "None" | .op "True" | .op "False" => atom
          | _ => (do let e ← dotted (← pos); if e matches .name .. then fail else pure e)
        need ":"
        ks := ks.push k
        ps := ps.push (← pattern)
      if ← eat "}" then break
      need ","
    return .matchMapping ks.toList ps.toList rest (← sp a)
  | _ => fail
where
  more (close : String) (p : MatchPattern) : P (List MatchPattern) := do
    let mut ps := #[p]
    repeat do
      if ← eat close then break
      ps := ps.push (← maybeStar)
      if ← eat close then break
      need ","
    return ps.toList
end

def topPattern : P MatchPattern := do
  let a ← pos
  let p ← maybeStar
  if !(← isOp ",") then if p matches .matchStar .. then fail else return p
  let mut ps := #[p]
  while ← eat "," do
    if (← isOp ":") || (← isOp "if") then break
    ps := ps.push (← maybeStar)
  return .matchSequence ps.toList (← sp a)

-- ============================================================
-- Statements
-- ============================================================

def dottedName : P String := do
  let mut s ← ident
  while ← eat "." do s := s ++ "." ++ (← ident)
  return s

def names : P (List String) := do
  let mut ns := #[← ident]
  while ← eat "," do ns := ns.push (← ident)
  return ns.toList

def typeParams : P (List TypeParam) := do
  if !(← eat "[") then return []
  let mut ts := #[]
  repeat do
    let a ← pos
    let k ← if ← eat "*" then pure 1 else if ← eat "**" then pure 2 else pure 0
    let n ← ident
    let b ← if ← eatIf (k == 0) ":" then some <$> expression else pure none
    ts := ts.push ⟨k, n, b, ← sp a⟩
    if ← eat "]" then break
    need ","
    if ← eat "]" then break
  return ts.toList

def simple : P Stmt := do
  let a ← pos
  match ← tk with
  | .op "return" =>
    next
    let v ← if (← isOp "*") || (← exprStart) then some <$> starExprs else pure none
    return .return_ v (← sp a)
  | .op "pass" => next; return .pass_ (← sp a)
  | .op "break" => next; return .break_ (← sp a)
  | .op "continue" => next; return .continue_ (← sp a)
  | .op "raise" =>
    next
    if !(← exprStart) then return .raise_ none none (← sp a)
    let e ← expression
    let c ← if ← eat "from" then some <$> expression else pure none
    return .raise_ (some e) c (← sp a)
  | .op "global" => next; let ns ← names; return .global_ ns (← sp a)
  | .op "nonlocal" => next; let ns ← names; return .nonlocal_ ns (← sp a)
  | .op "assert" =>
    next
    let e ← expression
    let m ← if ← eat "," then some <$> expression else pure none
    return .assert_ e m (← sp a)
  | .op "del" =>
    next
    let mut es := #[]
    repeat do
      let e ← bitwiseOr
      delTarget e
      es := es.push e
      if !(← eat ",") then break
      if !(← exprStart) then break
    match ← tk with | .op ";" | .newline => pure () | _ => fail
    return .delete es.toList (← sp a)
  | .op "import" =>
    next
    let mut as := #[]
    repeat do
      let s ← pos
      let n ← dottedName
      let as' ← if ← eat "as" then some <$> ident else pure none
      as := as.push ⟨n, as', ← sp s⟩
      if !(← eat ",") then break
    return .import_ as.toList (← sp a)
  | .op "from" =>
    next
    let mut lvl := 0
    repeat do
      if ← eat "." then lvl := lvl + 1 else if ← eat "..." then lvl := lvl + 3 else break
    let m ← if lvl > 0 && (← isOp "import") then pure none else some <$> dottedName
    need "import"
    let s ← pos
    if ← eat "*" then return .importFrom m [⟨"*", none, ← sp s⟩] lvl (← sp a)
    let paren ← eat "("
    let mut as := #[]
    repeat do
      let s ← pos
      let n ← ident
      let as' ← if ← eat "as" then some <$> ident else pure none
      as := as.push ⟨n, as', ← sp s⟩
      if !(← eat ",") then break
      if paren && (← isOp ")") then break
    if paren then need ")"
    return .importFrom m as.toList lvl (← sp a)
  | .name "type" =>
    if let .name _ ← tkAt 1 then
      next
      let s ← pos
      let n := Expr.name (← ident) (← sp s)
      let tps ← typeParams
      need "="
      let v ← expression
      return .typeAlias n tps v (← sp a)
    expr a
  | _ => expr a
where
  expr (a : Nat) : P Stmt := do
    let e ← yieldOr starExprs
    let .op s ← tk | return .expr e (← sp a)
    match s with
    | "=" =>
      let mut ts := #[]
      let mut e := e
      while ← eat "=" do
        target true e
        ts := ts.push e
        e ← yieldOr starExprs
      let p ← sp a
      note a
      return .assign ts.toList e p
    | ":" =>
      single e
      let isParen := match (← read)[a]!.1 with | .op "(" => true | _ => false
      let simple := !isParen && e matches .name ..
      next
      let ann ← expression
      let v ← if ← eat "=" then some <$> yieldOr starExprs else pure none
      return .annAssign e ann v simple (← sp a)
    | _ => match augOp s with
      | some op =>
        single e
        next
        let v ← yieldOr starExprs
        return .augAssign e op v (← sp a)
      | none => return .expr e (← sp a)

def simples (acc : Array Stmt) : P (Array Stmt) := do
  let mut ss := acc
  repeat do
    ss := ss.push (← simple)
    if ← eat ";" then
      if (← tk) matches .newline then next; break
    else newline; break
  return ss

mutual

partial def block : P (List Stmt) := deeper do
  match ← tk with
  | .newline =>
    next
    match ← tk with
    | .indent => next
    | _ => fail
    let mut ss := #[]
    repeat do
      match ← tk with
      | .dedent => next; break
      | .eof => break
      | _ => ss ← statement ss
    return ss.toList
  | _ => return (← simples #[]).toList

partial def statement (acc : Array Stmt) : P (Array Stmt) := do
  match ← tk with
  | .op s =>
    match s with
    | "if" | "while" | "for" | "try" | "with" | "def" | "class" | "async" | "@" => return acc.push (← compound s)
    | _ => simples acc
  | .name "match" =>
    -- cheap test first: a `match` statement ends its line with `:`
    match ← tkAt 1 with
    | .op "=" | .op "." | .op ")" | .op "," | .op ":" | .op "+=" | .op "==" | .newline | .eof => simples acc
    | _ => match ← attempt matchStmt with
      | some s => return acc.push s
      | none => simples acc
  | _ => simples acc

partial def matchStmt : P Stmt := do
  let a ← pos
  next
  let s ← pos
  let e ← starNamed
  let subj ← if ← isOp "," then pure (Expr.tuple (← items e ":") (← sp s)) else pure e
  if subj matches .starred .. then fail
  need ":"
  newline
  match ← tk with | .indent => next | _ => fail
  let mut cs := #[]
  repeat do
    match ← tk with
    | .dedent => next; break
    | .name "case" =>
      next
      let p ← topPattern
      let g ← if ← eat "if" then some <$> namedExpr else pure none
      need ":"
      cs := cs.push (MatchCase.mk p g (← block))
    | _ => fail
  if cs.isEmpty then fail
  return .match_ subj cs.toList (← sp' a)
where
  sp' (a : Nat) : P Sp := blockSp a

/-- Range of a compound statement: up to its last real token. -/
partial def blockSp (a : Nat) : P Sp := do
  let t ← read
  let mut i := (← get).i - 1
  while i > a && (match t[i]!.1 with | .dedent | .newline | .indent | .eof => true | _ => false) do i := i - 1
  return t[a]!.2.to t[i]!.2

partial def compound (s : String) : P Stmt := do
  let a ← pos
  match s with
  | "if" => ifStmt
  | "while" =>
    next
    let c ← namedExpr
    need ":"
    let b ← block
    let e ← elseBlock
    return .while_ c b e (← blockSp a)
  | "try" => tryStmt
  | "@" =>
    let mut ds := #[]
    while ← eat "@" do
      ds := ds.push (← namedExpr)
      newline
    let a ← pos
    match ← tk with
    | .op "def" => return .functionDef (← funcDef a ds.toList)
    | .op "async" => next; return .asyncFunctionDef (← funcDef a ds.toList)
    | .op "class" => classDef ds.toList
    | _ => fail
  | "def" => return .functionDef (← funcDef a [])
  | "class" => classDef []
  | "for" => forStmt a false
  | "with" => withStmt a false
  | _ => do
    next
    match ← tk with
    | .op "def" => return .asyncFunctionDef (← funcDef a [])
    | .op "for" => forStmt a true
    | .op "with" => withStmt a true
    | _ => fail

partial def elseBlock : P (List Stmt) := do
  if ← eat "else" then need ":"; block else return []

partial def ifStmt : P Stmt := do
  let a ← pos
  next
  let c ← namedExpr
  need ":"
  let b ← block
  let e ← if ← isOp "elif" then deeper (return [← ifStmt]) else elseBlock
  return .if_ c b e (← blockSp a)

partial def forStmt (a : Nat) (as : Bool) : P Stmt := do
  next
  let t ← targets
  need "in"
  let it ← starExprs
  need ":"
  note a
  let b ← block
  let e ← elseBlock
  let p ← blockSp a
  return if as then .asyncFor t it b e p else .for_ t it b e p

partial def withStmt (a : Nat) (as : Bool) : P Stmt := do
  next
  let item : P WithItem := do
    let e ← expression
    if ← eat "as" then
      let s ← pos
      let t ← if ← eat "*" then (do let e ← bitwiseOr; pure (Expr.starred e (← sp s))) else bitwiseOr
      target true t
      match ← tk with | .op "," | .op ")" | .op ":" => pure () | _ => fail
      return ⟨e, some t⟩
    return ⟨e, none⟩
  let paren ← if ← isOp "(" then attempt do
      next
      let mut is_ := #[← item]
      while ← eat "," do
        if ← isOp ")" then break
        is_ := is_.push (← item)
      need ")"
      need ":"
      return is_
    else pure none
  let is_ ← match paren with
    | some is_ => pure is_
    | none =>
      let mut is_ := #[← item]
      while ← eat "," do is_ := is_.push (← item)
      need ":"
      pure is_
  note a
  let b ← block
  let p ← blockSp a
  return if as then .asyncWith is_.toList b p else .with_ is_.toList b p

partial def tryStmt : P Stmt := do
  let a ← pos
  next
  need ":"
  let b ← block
  let mut hs := #[]
  let mut star := false
  repeat do
    if !(← isOp "except") then break
    let s ← pos
    next
    let st ← eat "*"
    if !hs.isEmpty && st != star then fail
    star := st
    let t ← if !st && (← isOp ":") then pure none else some <$> expression
    let n ← if ← eatIf (t.isSome) "as" then some <$> ident else pure none
    need ":"
    let body ← block
    hs := hs.push (ExceptHandler.mk t n body (← blockSp s))
  let e ← if hs.isEmpty then pure [] else elseBlock
  let f ← if ← eat "finally" then (do need ":"; block) else pure []
  if hs.isEmpty && f.isEmpty then fail
  let p ← blockSp a
  return if star then .tryStar_ b hs.toList e f p else .try_ b hs.toList e f p

partial def funcDef (a : Nat) (ds : List Expr) : P FunctionDef := do
  need "def"
  let n ← ident
  let tps ← typeParams
  need "("
  let ps ← params false
  need ")"
  let r ← if ← eat "->" then some <$> expression else pure none
  need ":"
  note a
  if let .newline ← tk then if let .tc _ ← tkAt 1 then
    if !((← read)[(← pos) - 1]!.1 matches .tc _) then
      next
      note a
  let b ← block
  return .mk n ps b ds r tps (← blockSp a)

partial def classDef (ds : List Expr) : P Stmt := do
  let a ← pos
  need "class"
  let n ← ident
  let tps ← typeParams
  let o ← pos
  let (bs, ks) ← if ← eat "(" then callArgs o else pure ([], [])
  -- a bare generator expression is only allowed in calls
  if let [.generatorExp _ _ p] := bs then
    let q := (← read)[o]!.2
    if p.l == q.l && p.c == q.c then fail
  need ":"
  let b ← block
  return .classDef (.mk n bs ks b ds tps (← blockSp a))

end

def file : P (List Stmt) := do
  let mut ss := #[]
  repeat do
    match ← tk with
    | .eof => break
    | _ => ss ← statement ss
  return ss.toList

/-- `eval` input. -/
def evalInput : P Expr := do
  let e ← starExprs
  while (← tk) matches .newline do next
  match ← tk with | .eof => return e | _ => fail

/-- `func_type` input, as a pair. -/
def funcType : P Expr := do
  need "("
  let mut es := #[]
  -- after `*` only `**` may come, and nothing after that
  let mut last := 0
  repeat do
    if last > 0 then if ← isOp ")" then break
    let k ← match ← tk with | .op "*" => pure 1 | .op "**" => pure 2 | _ => pure 0
    if es.isEmpty then if ← isOp ")" then break
    if last > 0 && k ≤ last then fail
    if k > 0 then next
    last := k
    es := es.push (← expression)
    if !(← eat ",") then break
    if ← isOp ")" then fail
  need ")"
  need "->"
  let r ← expression
  while (← tk) matches .newline do next
  match ← tk with | .eof => return .tuple [.tuple es.toList {}, r] {} | _ => fail

/-- Message when `single` input holds more than one statement. -/
def multiple : String := "multiple statements found while compiling a single statement"

def isCompound : Stmt → Bool
  | .functionDef .. | .asyncFunctionDef .. | .classDef .. | .if_ .. | .for_ .. | .asyncFor .. | .while_ .. | .try_ .. | .tryStar_ .. | .with_ .. | .asyncWith ..
  | .match_ .. => true
  | _ => false

/-- One interactive statement. -/
def interactive : P (List Stmt) := do
  match ← tk with
  | .newline => next; return [.pass_ {}]
  | .eof => return []
  | _ =>
    let ss ← statement #[]
    let i ← pos
    let t ← read
    let rest := (t.extract i t.size).filter fun (t, _) => !(t matches .newline | .dedent | .eof)
    let some (t1, p) := rest[0]? | return ss.toList
    if ss.back?.any isCompound then
      -- a compound statement must be followed by an empty line
      match t1 with | .bad e => throw e | _ => throw ⟨"invalid syntax", p, 0⟩
    else throw ⟨multiple, t[i - 1]!.2, 0⟩

/-- Result of a parser, and type comments met. `room`: how deep the stack allows the source to be nested. -/
def run {α : Type} (x : P α) (toks : Array Tok) (room : Nat := most) : Except Err (α × Array ((Nat × Nat) × String)) :=
  match (x.run toks).run { room } with
  | .ok a s => .ok (a, s.notes)
  | .error e _ => .error e

end Parse
end LeanPython.VM.Syn
