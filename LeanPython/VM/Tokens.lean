/- Tokenizer. Works on UTF-8 bytes; columns are byte offsets in their line. -/
import LeanPython.VM.Syntax
import LeanPython.VM.NumFmt
import Std.Data.HashSet
set_option autoImplicit false

namespace LeanPython.VM.Syn

/-- Message (prefixed with a class name and `: ` unless `SyntaxError`) and position. -/
structure Err where
  msg : String
  p : Sp
  /-- Line reached by the tokenizer: the text shown ends with a newline only if it is not further than `p`. -/
  at_ : Nat := 0
  deriving Inhabited
/-- Of a warning: is it the parser that tells of it, when it takes the string? (`at_` is 1 for the escapes that CPython's tokenizer tells of) -/
def Err.ofParser (w : Err) : Bool := w.msg.contains "escape sequence" && w.at_ == 0

/-- Value of `Err.at_` for the errors of the symbol tables, whose exceptions have the message as only argument. -/
def fromSymtab : Nat := 1000000008

/-- Column values standing for the offsets 0 and -1. -/
def colZero : Nat := 1000000006
def colNone : Nat := 1000000007

/-- `lineno, offset, end_lineno, end_offset`, in characters; in bytes for the errors found after parsing. -/
def Err.offsets (e : Err) (src : String) (raw : Bool := false) : Nat × Int × Nat × Int := Id.run do
  let ls := src.splitOn "\n"
  let conv (l c : Nat) : Int :=
    if c == colZero then 0 else if c == colNone then -1 else
    let t := (ls[l - 1]?).getD ""
    let c := if raw || e.p.el == e.p.l then c else min c t.utf8ByteSize
    if raw || t.length == t.utf8ByteSize then c + 1 else Id.run do
      let mut b := 0
      let mut n := 0
      for ch in t.toList do
        if b ≥ c then return n + 1
        b := b + ch.utf8Size
        n := n + 1
      return n + 1 + (c - b)
  -- the end column is measured in the first line, as CPython does
  (e.p.l, conv e.p.l e.p.c, e.p.el, conv e.p.l e.p.ec)

mutual
inductive Tk where
  /-- An identifier; keywords are `op`. -/
  | name (n : String)
  | num (c : Constant)
  | str (s : String) (u : Bool)
  | bytes (b : ByteArray)
  | fstr (parts : Array FPart)
  | op (s : String)
  | newline | indent | dedent | eof
  /-- Text of a `# type:` comment, when they count. -/
  | tc (s : String)
  | bad (e : Err)
inductive FPart where
  | lit (s : String) (p : Sp)
  /-- Tokens of the expression, its text after `=` handling, conversion, format spec. -/
  | expr (toks : Array (Tk × Sp)) (dbg : Option String) (conv : Option Char) (spec : Option (Array FPart × Sp)) (p : Sp)
  /-- An error met after the previous part. -/
  | bad (e : Err)
end
instance : Inhabited Tk := ⟨.eof⟩
abbrev Tok := Tk × Sp

def keywords : Std.HashSet String := Std.HashSet.ofList ["False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue",
  "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass",
  "raise", "return", "try", "while", "with", "yield"]

/-- `unicodedata.lookup`, identifier classes and NFKC, provided by the Unicode tables. -/
structure UniFns where
  lookup : String → Option String := fun _ => none
  charName : Char → Option String := fun _ => none
  isStart : Char → Bool := fun c => c.toNat > 127
  isCont : Char → Bool := fun c => c.toNat > 127
  nfkc : String → String := id
  /-- Most digits of a decimal integer; 0 for no limit. -/
  digits : Nat := 4300
  /-- Can `\N{…}` be used? -/
  names : Bool := true
instance : Inhabited UniFns := ⟨{}⟩
initialize uniFns : IO.Ref UniFns ← IO.mkRef {}

structure LS where
  /-- Byte position, line, byte offset of the line start. -/
  i : Nat := 0
  line : Nat := 1
  bol : Nat := 0
  toks : Array Tok := #[]
  /-- Open brackets with their position. -/
  parens : List (Char × Sp) := []
  /-- Indentation columns, with tabs to 8 and to 1. -/
  indents : List (Nat × Nat) := [(0, 0)]
  warns : Array Err := #[]
  /-- Wrong escapes of the f-string that is read (`fBody`), as `cookText` gives them. -/
  late : Array (Nat × Nat × String) := #[]
  /-- Quote and size of the f-string whose expression is being read. -/
  fq : Option (Char × Bool) := none
  /-- Number of f-strings being read. -/
  fn : Nat := 0
  /-- The input is read as if it ended with a newline. -/
  nl : Bool := true
  /-- Lines given at a prompt: an empty one is a token, which ends a block, and so is a first line without code. -/
  typed : Bool := false
  /-- Are `# type:` comments read? -/
  comments : Bool := false
  /-- Line and tag of the `# type: ignore` comments. -/
  ignores : Array (Nat × String) := #[]

abbrev L := ReaderT (ByteArray × UniFns) (EStateM Err LS)

namespace Lex

@[inline] def byte (i : Nat) : L Char := do
  let b := (← read).1
  return if h : i < b.size then Char.ofNat b[i].toNat else '\x00'
@[inline] def size : L Nat := return (← read).1.size
def text (a b : Nat) : L String := return (String.fromUTF8? ((← read).1.extract a b)).getD ""
/-- Position of byte `i` of the current line. -/
def here (i : Nat) : L Sp := do let s ← get; return ⟨s.line, i - s.bol, s.line, i - s.bol⟩
def spanTo (a : Sp) (j : Nat) : L Sp := do let s ← get; return ⟨a.l, a.c, s.line, j - s.bol⟩
/-- `Err.at_` of errors raised by the tokenizer at the end of the input. -/
def eofErr : Nat := 1000000001
/-- Errors that CPython's parser raises, rather than its tokenizer. -/
def byParser (m : String) : Bool := m.endsWith "was never closed" || ["unexpected ", "IndentationError: ", "TabError: ", "(unicode error)", "bytes can only"].any (m.startsWith ·)
def fail {α : Type} (m : String) (p : Sp) : L α := do throw ⟨m, p, ← (if byParser m then return (← get).line else return 1000000000)⟩
def failAt {α : Type} (m : String) (i : Nat) : L α := do fail m (← here i)
def push (t : Tk) (p : Sp) : L Unit := modify fun s => { s with toks := s.toks.push (t, p) }

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_' || c.toNat > 127
def isIdCont (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat > 127
def utf8Len (c : Char) : Nat := if c.toNat < 0x80 then 1 else if c.toNat < 0xE0 then 2 else if c.toNat < 0xF0 then 3 else 4

/-- The first place from `i` on whose byte does not have the property `p`. -/
@[specialize] partial def runEnd (p : Char → Bool) (b : ByteArray) (i : Nat) : Nat :=
  if i < b.size && p (Char.ofUInt8 (b.get! i)) then runEnd p b (i + 1) else i
@[inline] def takeWhile (p : Char → Bool) (i : Nat) : L Nat := return runEnd p (← read).1 i

def hexU (n : Nat) : String := (hexPad n 4).toUpper

/-- The identifier from `i` to `j`, where its letters end; its end. -/
def identTo (i j : Nat) : L (String × Nat) := do
  let s ← text i j
  if s.utf8ByteSize == s.length then return (interned s, j)
  let u := (← read).2
  let mut k := i
  let mut first := true
  for c in s.toList do
    if !(if first then u.isStart c || c == '_' || c.isAlpha else u.isCont c || c.isAlphanum || c == '_') then
      let p ← here k
      if !isPrintable c then fail s!"invalid non-printable character U+{hexU c.toNat}" p
      fail s!"invalid character '{c}' (U+{hexU c.toNat})" p
    first := false
    k := k + c.utf8Size
  return (interned (u.nfkc s), j)
/-- An identifier starting at `i`; its end. -/
def ident (i : Nat) : L (String × Nat) := do identTo i (← takeWhile isIdCont i)

/-- Digits with single underscores between them. -/
partial def digits (p : Char → Bool) (i : Nat) (kind : String := "decimal") : L Nat := do
  let j ← takeWhile p i
  if j > i && (← byte j) == '_' then
    let c ← byte (j + 1)
    if p c then return ← digits p (j + 1) kind
    if c.isDigit then failAt s!"invalid digit '{c}' in {kind} literal" (j + 1)
    failAt s!"invalid {kind} literal" j
  return j

def noUnd (s : String) : String := if hasChar s '_' then String.ofList (s.toList.filter (· != '_')) else s

/-- After a number: a letter directly behind it is an error unless it starts a keyword. -/
def verifyEnd (kind : String) (start j : Nat) : L Unit := do
  let c ← byte j
  if c == '_' || c.isDigit then failAt s!"invalid {kind} literal" (j - 1)
  if isIdStart c && c.toNat < 128 then
    let (w, _) ← ident j
    if ["and", "else", "for", "if", "in", "is", "not", "or"].any (·.isPrefixOf w) && kind != "" then
      modify fun s => { s with warns := s.warns.push ⟨s!"invalid {kind} literal", ⟨s.line, j - s.bol - 1, s.line, j - s.bol - 1⟩, 0⟩ }
    else failAt s!"invalid {kind} literal" (j - 1)
  else if c.toNat > 127 then discard <| ident j

def number (i : Nat) : L (Constant × Nat) := do
  let c0 ← byte i
  let c1 := (← byte (i + 1)).toLower
  if c0 == '0' && (c1 == 'x' || c1 == 'o' || c1 == 'b') then
    let (base, nm, p) : Nat × String × (Char → Bool) := match c1 with
      | 'x' => (16, "hexadecimal", fun c => c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f'))
      | 'o' => (8, "octal", fun c => '0' ≤ c && c ≤ '7')
      | _ => (2, "binary", fun c => c == '0' || c == '1')
    let a := if (← byte (i + 2)) == '_' then i + 3 else i + 2
    let j ← digits p a nm
    if (← byte j).isDigit && base != 16 then failAt s!"invalid digit '{← byte j}' in {nm} literal" j
    if j == a then failAt s!"invalid {nm} literal" (a - 1)
    verifyEnd nm i j
    return (.int ((← text a j).foldl (fun n c => if c == '_' then n else n * base + (digitVal c).getD 0) 0), j)
  let j ← digits Char.isDigit i
  let mut e := j
  let mut isF := false
  if (← byte e) == '.' then
    isF := true
    e ← digits Char.isDigit (e + 1)
    if (← byte e) == '_' then failAt "invalid decimal literal" (e - 1)
  if (← byte e).toLower == 'e' then
    let k := if (← byte (e + 1)) == '+' || (← byte (e + 1)) == '-' then e + 2 else e + 1
    if (← byte k).isDigit then
      isF := true
      e ← digits Char.isDigit k
    else if k == e + 2 then failAt "invalid decimal literal" (e + 1)
  let t := noUnd (← text i e)
  if (← byte e).toLower == 'j' then
    verifyEnd "imaginary" i (e + 1)
    return (.imaginary ((parseFloat? t).getD 0), e + 1)
  if isF then
    verifyEnd "decimal" i e
    return (.float_ ((parseFloat? t).getD 0), e)
  if t.length > 1 && t.startsWith "0" && t.any (· != '0') then
    fail "leading zeros in decimal integer literals are not permitted; use an 0o prefix for octal integers" (← spanTo (← here i) (← takeWhile (fun c => c == '0' || c == '_') i))
  verifyEnd "decimal" i e
  let most := (← read).2.digits
  if most > 0 && t.length > most then
    fail s!"Exceeds the limit ({most} digits) for integer string conversion: value has {t.length} digits; use sys.set_int_max_str_digits() to increase the limit - Consider hexadecimal for huge integer literals to avoid decimal conversion limits." (← here i)
  return (.int (t.foldl (fun n c => n * 10 + (c.toNat - 48)) 0), e)

def hexVal (cs : List Char) : Option Nat := cs.foldlM (fun n c => do let d ← digitVal c; if d < 16 then some (n * 16 + d) else none) 0
def surr (n : Nat) : Char := if 0xD800 ≤ n && n < 0xE000 then Char.ofNat (n - 0xD800 + 0xF1800) else Char.ofNat n

/-- Replace escapes in the text of a string literal. The result carries the first unknown escape. `pos` is
the byte, `far` what the positions in the messages have more: CPython first writes a character that is not ASCII in the ten of `\U000000e9`, and the backslash
before it in the six of `\u005c`, which is why it does not warn there. -/
partial def unesc (u : UniFns) (isBytes : Bool) (cs : List Char) (pos far : Nat) (out : String) (bad : Option (String × Nat)) : Except String (String × Option (String × Nat)) := do
  let num (n : Nat) (kind : String) (r : List Char) : Except String (String × Option (String × Nat)) := do
    let ds := r.take n
    let ok := (ds.takeWhile fun c => (digitVal c).any (· < 16)).length
    match (if ok == n then hexVal ds else none) with
    | some v =>
      if v > 0x10FFFF then throw s!"(unicode error) 'unicodeescape' codec can't decode bytes in position {pos + far}-{pos + far + 1 + ok}: illegal Unicode character"
      unesc u isBytes (r.drop n) (pos + 2 + n) far (out.push (surr v)) bad
    | none =>
      if isBytes then throw s!"(value error) invalid \\x escape at position {pos}"
      throw s!"(unicode error) 'unicodeescape' codec can't decode bytes in position {pos + far}-{pos + far + 1 + ok}: truncated {kind} escape"
  match cs with
  | [] => return (out, bad)
  | '\\' :: c :: r =>
    let lit (x : Char) := unesc u isBytes r (pos + 2) far (out.push x) bad
    match c with
    | '\n' => unesc u isBytes r (pos + 2) far out bad
    | 'n' => lit '\n' | 't' => lit '\t' | 'r' => lit '\r' | '\\' => lit '\\' | '\'' => lit '\'' | '"' => lit '"'
    | 'a' => lit '\x07' | 'b' => lit '\x08' | 'f' => lit '\x0c' | 'v' => lit '\x0b'
    | 'x' => num 2 "\\xXX" r
    | c =>
      if '0' ≤ c && c ≤ '7' then
        let ds := ((c :: r).take 3).takeWhile fun c => '0' ≤ c && c ≤ '7'
        let v := ds.foldl (fun n c => n * 8 + (c.toNat - 48)) 0
        unesc u isBytes ((c :: r).drop ds.length) (pos + 1 + ds.length) far (out.push (Char.ofNat (if isBytes then v % 256 else v))) (if v > 255 then bad.or (some (String.ofList ds, pos)) else bad)
      else if !isBytes && c == 'u' then num 4 "\\uXXXX" r
      else if !isBytes && c == 'U' then num 8 "\\UXXXXXXXX" r
      else if !isBytes && c == 'N' then
        match r with
        | '{' :: r' =>
          let (nm, rest) := r'.span (· != '}')
          if rest.isEmpty then throw s!"(unicode error) 'unicodeescape' codec can't decode bytes in position {pos + far}-{pos + far + 2 + nm.length}: malformed \\N character escape"
          if nm.isEmpty then throw s!"(unicode error) 'unicodeescape' codec can't decode bytes in position {pos + far}-{pos + far + 2}: malformed \\N character escape"
          if !u.names then throw "(unicode error) \\N escapes not supported (can't load unicodedata module)"
          match u.lookup (String.ofList nm) with
          | some s => unesc u isBytes (rest.drop 1) (pos + 4 + nm.length) far (out ++ s) bad
          | none => throw s!"(unicode error) 'unicodeescape' codec can't decode bytes in position {pos + far}-{pos + far + 3 + nm.length}: unknown Unicode character name"
        | _ => throw s!"(unicode error) 'unicodeescape' codec can't decode bytes in position {pos + far}-{pos + far + 1}: malformed \\N character escape"
      else if c.toNat > 127 then unesc u isBytes (c :: r) (pos + 1) (far + 5) (out.push '\\') bad
      else unesc u isBytes r (pos + 2) far ((out.push '\\').push c) (bad.or (some (c.toString, pos)))
  | c :: r => unesc u isBytes r (pos + c.utf8Size) (if c.toNat > 127 then far + 10 - c.utf8Size else far) (out.push c) bad

/-- Literal text with escapes and line endings processed; `p` is the literal's range. With the first wrong escape: how many lines after the start of the text,
the bytes before it in its line, and what is said of it. -/
def cookText (raw : String) (isRaw isBytes : Bool) (p : Sp) : L (String × Option (Nat × Nat × String)) := do
  let raw := if hasChar raw '\r' then (raw.replace "\r\n" "\n").replace "\r" "\n" else raw
  if isRaw || !hasChar raw '\\' then return (raw, none)
  match unesc (← read).2 isBytes raw.toList 0 0 "" none with
  | .ok (s, none) => return (s, none)
  | .ok (s, some (c, pos)) =>
    -- three digits, above `\377`; an 8 and a 9 are none of them
    let octal := c.length > 1
    let ls := ((String.fromUTF8? (raw.toUTF8.extract 0 pos)).getD "").splitOn "\n"
    return (s, some (ls.length - 1, (ls.getLast?.getD "").utf8ByteSize, s!"{if octal then "invalid octal escape sequence" else "invalid escape sequence"} '\\{c}'"))
  | .error m => fail m p
/-- Warn of a wrong escape, counted from `base` (`warn_invalid_escape_sequence`). -/
def warnEscape (base : Sp) : Nat × Nat × String → L Unit := fun (lines, c, msg) => do
  let (l, c) := (base.l + lines, c + if lines == 0 then base.c else 0)
  modify fun s => { s with warns := s.warns.push ⟨msg, ⟨l, c, l, c + 2⟩, 0⟩ }
def cook (raw : String) (isRaw isBytes : Bool) (p base : Sp) : L String := do
  let (s, bad) ← cookText raw isRaw isBytes p
  if let some b := bad then warnEscape base b
  return s

/-- Count a line break at byte `j`. -/
def newLine (j : Nat) : L Unit := modify fun s => { s with line := s.line + 1, bol := j + 1 }

mutual

/-- Body of a plain string from `i`; position after the closing quote. -/
partial def strBody (q : Char) (tri : Bool) (start : Sp) (i : Nat) : L (Nat × Nat) := do
  if i ≥ (← size) then
    -- the end of the input, rather than of the line, may be continued
    return ← try unterminated catch e => throw { e with at_ := eofErr }
  let c ← byte i
  if c == '\\' then
    if (← byte (i + 1)) == '\n' then newLine (i + 1)
    else if (← byte (i + 1)) == '\r' then
      if (← byte (i + 2)) == '\n' then newLine (i + 2); return ← strBody q tri start (i + 3)
      newLine (i + 1)
    strBody q tri start (i + 2)
  else if c == q then
    if !tri then return (i, i + 1)
    if (← byte (i + 1)) == q && (← byte (i + 2)) == q then return (i, i + 3)
    strBody q tri start (i + 1)
  else if c == '\n' || c == '\r' then
    if !tri then return ← unterminated
    if c == '\r' && (← byte (i + 1)) == '\n' then newLine (i + 1); strBody q tri start (i + 2)
    else newLine i; strBody q tri start (i + 1)
  else strBody q tri start (i + 1)
where
  unterminated : L (Nat × Nat) := do
    -- the quote may have been meant to end the enclosing f-string
    if (← get).fq == some (q, tri) then fail "f-string: expecting '}'" start
    fail s!"unterminated {if tri then "triple-quoted " else ""}string literal (detected at line {← eofLine})" start

/-- Something follows the `\\` at `i`. CPython counts the column from the line where the tokens began that the last line has a part of. -/
partial def badCont {α : Type} (i : Nat) : L α := do
  let s ← get
  -- the end of the text is no character to go past
  let i := if i + 1 ≥ (← size) then i else i + 1
  let p ← here i
  let back := (s.toks.toList.reverse.takeWhile (·.2.el == s.line)).foldl (fun n (_, q) => max n (q.el - q.l)) 0
  let mut p := p
  if back > 0 then
    let mut b := s.bol
    for _ in [0:back] do
      b := b - 1
      while b > 0 && (← byte (b - 1)) != '\n' do b := b - 1
    let mut e := s.bol
    while e < (← size) && (← byte e) != '\n' do e := e + 1
    p := { p with c := min (i - b) (e + 1 - s.bol) }
  fail "unexpected character after line continuation character" { p with ec := colZero }

/-- Number of the last line read, not counting an empty one at the end. -/
partial def eofLine : L Nat := do
  let s ← get
  return if s.bol ≥ (← size) && s.line > 1 then s.line - 1 else s.line

/-- Parts of an f-string (or of a format spec) from `i`; position of the terminator. -/
partial def fBody (q : Char) (tri raw spec : Bool) (depth : Nat) (start : Sp) (i : Nat) : L (Array FPart × Nat) := do
  let mut parts : Array FPart := #[]
  let mut j := i
  let mut a := i
  let mut p0 ← here i
  -- the text before a doubled brace is a token of its own
  let mut buf : Array String := #[]
  -- wrong escapes are told of at the end of the f-string, and there, whatever part they are in; in a format, where they are
  let outer := (← get).late
  modify ({ · with late := #[] })
  let flush (parts : Array FPart) (buf : Array String) (a j : Nat) (p0 : Sp) : L (Array FPart) := do
    let buf := buf.push (← text a j)
    if buf.all (·.isEmpty) then return parts
    let p ← spanTo p0 j
    let mut out := ""
    -- a wrong escape is told at the end of the f-string, unless something else is wrong before
    try
      for t in buf do
        let (t, bad) ← cookText t raw false p
        out := out ++ t
        if let some b := bad then if spec then warnEscape p0 b else modify fun s => { s with late := s.late.push b }
      return parts.push (.lit out p)
    catch e => if spec then throw e else return parts.push (.bad e)
  let good (parts : Array FPart) := parts.filter fun | .bad _ => false | _ => true
  -- (what `parts` has by then would be lost in the `catch` below)
  let ends (parts : Array FPart) (j : Nat) (x : L Unit) : L (Array FPart × Nat) := do
    try x; return (parts, j) catch e => return ((good parts).push (.bad e), j)
  try
    repeat do
      if j ≥ (← size) then
        -- the end of the input in a format: `fExpr` says which `{` is open
        if spec && !tri then return (← flush parts buf a j p0, j)
        return ← ends parts j do
          if tri then throw ⟨s!"unterminated triple-quoted f-string literal (detected at line {← eofLine})", start, eofErr⟩
          fail s!"unterminated f-string literal (detected at line {start.l})" start
      let c ← byte j
      if c == '\\' && !(raw && ((← byte (j + 1)) == '{' || (← byte (j + 1)) == '}')) then
        if (← byte (j + 1)) == '\n' then newLine (j + 1)
        if !raw && (← byte (j + 1)) == 'N' && (← byte (j + 2)) == '{' then
          j ← takeWhile (fun c => c != '}' && c != '\n' && c != q) (j + 3)
          if (← byte j) == '}' then j := j + 1
        else if !raw && ((← byte (j + 1)) == '{' || (← byte (j + 1)) == '}') then
          let p ← spanTo (← here (j + 1)) (j + 1)
          let c ← byte (j + 1)
          -- a doubled brace belongs to the text, which is checked as a whole
          if (← byte (j + 2)) != c then modify fun s => { s with warns := s.warns.push ⟨s!"invalid escape sequence '\\{c}'", p, 1⟩ }
          j := j + 1
        else j := j + 2
      else if c == q && (!tri || ((← byte (j + 1)) == q && (← byte (j + 2)) == q)) then
        if spec then
          let e : Err := ⟨"f-string: expecting '}', or format specs", ← spanTo (← here j) (if tri then j + 3 else j + 1), (← get).line⟩
          return ((← flush parts buf a j p0).push (.bad e), j)
        parts ← flush parts buf a j p0
        if let some e := parts.findSome? fun | .bad e => some e | _ => none then
          return ((good parts).push (.bad { e with p := ← spanTo (← here j) (if tri then j + 3 else j + 1) }), j)
        let quotes := if tri then 3 else 1
        let p ← here j
        for b in (← get).late do warnEscape { p with c := p.c + quotes } b
        modify ({ · with late := outer })
        return (parts, j)
      else if c == '\n' then
        if !tri then
          if spec then return (← flush parts buf a j p0, j)
          return ← ends parts j (do fail s!"unterminated f-string literal (detected at line {(← get).line})" start)
        newLine j
        j := j + 1
      else if c == '{' then
        if (← byte (j + 1)) == '{' && !spec then
          buf := buf.push (← text a (j + 1))
          j := j + 2
          a := j
        else
          parts ← flush parts buf a j p0
          buf := #[]
          if depth ≥ 3 && spec then return ← ends parts j (do fail "f-string: expressions nested too deeply" (← here (j - 1)))
          let (ps, k) ← fExpr q tri raw depth start j
          parts := parts ++ ps
          if let some (.bad e) := ps.back? then return ((good parts).push (.bad e), k)
          j := k
          a := j
          p0 ← here j
      else if c == '}' then
        if spec then return (← flush parts buf a j p0, j)
        if (← byte (j + 1)) == '}' then
          buf := buf.push (← text a (j + 1))
          j := j + 2
          a := j
        else return ← ends parts j (do fail "f-string: single '}' is not allowed" (← here j))
      else j := j + 1
  catch e => parts := (good parts).push (.bad e)
  return (parts, j)

/-- A replacement field whose `{` is at `i`. -/
partial def fExpr (q : Char) (tri raw : Bool) (depth : Nat) (start : Sp) (i : Nat) : L (Array FPart × Nat) := do
  let p0 ← here i
  let saved ← get
  -- tokenize the expression with a fresh token list, stopping at the end of the field
  modify fun s => { s with toks := #[], i := i + 1, parens := [('\x01', p0)], fq := some (q, tri) }
  let base := 1
  let mut err := none
  try
    repeat do
      let s ← get
      let j ← skipWs s.i tri
      modify ({ · with i := j })
      if j ≥ (← size) then
        let (c, p) := match (← get).parens with | [_] | [] => ('{', p0) | x :: _ => x
        throw ⟨s!"'{c}' was never closed", { p with ec := colZero }, ← eofLine⟩
      let c ← byte j
      if (← get).parens.length == base then
        if c == '}' || (c == '!' && (← byte (j + 1)) != '=') then break
        if c == ':' then break
        if c == '=' && (← byte (j + 1)) != '=' then
          -- `=` for debugging ends the expression
          break
      if c == '\n' && !tri then
        -- a comment hides the rest of the line
        if (← text i j).contains '#' then fail "'{' was never closed" { p0 with ec := colZero }
        fail s!"unterminated f-string literal (detected at line {start.l})" start
      token
  catch e => err := some e
  let st ← get
  let mut j := st.i
  let toks := st.toks
  let mut dbg := none
  let c ← byte j
  if let some e := err then
    if toks.isEmpty then throw e
    return (#[.expr (toks.push (.bad e, e.p)) none none none p0, .bad e], j)
  if toks.isEmpty then
    let w := if c == '!' then "'!'" else if c == ':' then "':'" else if c == '=' then "'='" else "'}'"
    -- said by the parser
    throw ⟨s!"f-string: valid expression required before {w}", ← spanTo (← here j) (j + 1), st.line⟩
  let mut dbgTo := j
  if c == '=' then
    j ← skipWs (j + 1) tri
    let t ← text (i + 1) j
    -- comments are left out
    dbg := some (if hasChar t '#' then "\n".intercalate ((t.splitOn "\n").map fun l => (l.takeWhile (· != '#')).toString) else t)
    dbgTo := j
  let dp ← spanTo ⟨p0.l, p0.c + 1, p0.el, p0.ec + 1⟩ dbgTo
  let toks := toks.push (.eof, ← spanTo (← here st.i) (st.i + 1))
  -- an error after the expression, met only if the expression is right
  let stop (e : Err) (j : Nat) (spec : Option (Array FPart × Sp) := none) : L (Array FPart × Nat) := do
    modify fun s => { s with toks := saved.toks, parens := saved.parens, fq := saved.fq }
    return (#[.expr toks none none spec (← spanTo p0 j), .bad e], j)
  -- the same at the next token
  let stopAt (m : String) (j : Nat) : L (Array FPart × Nat) := do
    modify fun s => { s with i := j, toks := #[] }
    let e ← try token; pure (⟨m, ((← get).toks[0]?.getD default).2, (← get).line⟩ : Err) catch e => pure e
    stop e j
  let unclosed (j : Nat) : L (Array FPart × Nat) := do
    stop ⟨"'{' was never closed", { p0 with ec := colZero }, ← eofLine⟩ j
  let isEnd (j : Nat) : L Bool := return (← byte j) == ':' || (← byte j) == '}'
  let mut conv := none
  -- a wrong conversion is told of once the `}` is there
  let mut wrong : Option Err := none
  if j ≥ (← size) then return ← unclosed j
  if (← byte j) == '!' then
    let k0 := j + 1
    let k ← skipWs k0 true
    if k ≥ (← size) then return ← unclosed k
    if ← isEnd k then return ← stop ⟨"f-string: missing conversion character", ← spanTo (← here k) (k + 1), (← get).line⟩ k
    if !isIdStart (← byte k) then return ← stopAt "f-string: invalid conversion character" k
    let e ← takeWhile isIdCont k
    let nm ← text k e
    if ((← byte e) == '"' || (← byte e) == '\'') && ["r", "u", "b", "f", "br", "rb", "fr", "rf"].contains nm.toLower || keywords.contains nm then
      return ← stopAt "f-string: invalid conversion character" k
    if k != k0 then return ← stop ⟨"f-string: conversion type must come right after the exclamanation mark", ← spanTo (← here j) e, (← get).line⟩ e
    if !(nm == "s" || nm == "r" || nm == "a") then
      wrong := some ⟨s!"f-string: invalid conversion character {if nm.contains '\'' then s!"\"{nm}\"" else s!"'{nm}'"}: expected 's', 'r', or 'a'", ← spanTo (← here k) e, (← get).line⟩
    let e' ← skipWs e true
    if e' ≥ (← size) then return ← unclosed e'
    if (← byte e') == q then return ← stopAt "" e'
    conv := nm.toList.head?
    j := e'
    if !(← isEnd j) then return ← stopAt "f-string: expecting ':' or '}'" j
  let mut spec := none
  if (← byte j) == ':' then
    let sp ← here (j)
    let (ps, k) ← fBody q tri raw true (depth + 1) start (j + 1)
    if let some (.bad e) := ps.back? then return ← stop e k (some (ps, p0))
    spec := some (ps, ← spanTo sp k)
    j ← skipWs k true
    if j ≥ (← size) then return ← unclosed j
  if (← byte j) != '}' then
    return ← stopAt (if dbg.isSome && conv.isNone && spec.isNone then "f-string: expecting '!', or ':', or '}'" else if spec.isSome then "f-string: expecting '}', or format specs"
      else if dbg.isSome || conv.isSome then "f-string: expecting '}'" else "f-string: expecting '=', or '!', or ':', or '}'") j
  if let some e := wrong then return ← stop e j spec
  modify fun s => { s with toks := saved.toks, i := j + 1, parens := saved.parens, fq := saved.fq }
  let p ← spanTo p0 (j + 1)
  -- `f'{x=}'` shows the repr unless a conversion or a format is given
  let conv' := if dbg.isSome && conv.isNone && spec.isNone then some 'r' else conv
  let out : Array FPart := match dbg with | some t => #[.lit t dp] | none => #[]
  return (out.push (.expr toks dbg conv' spec p), j + 1)

/-- The comment at `i`: its end, and the text of a `# type:` comment (`none` within for `ignore`). -/
partial def typeComment (i : Nat) : L (Nat × Option (Option String)) := do
  let j ← takeWhile (· != '\n') i
  if !(← get).comments then return (j, none)
  let blank (k : Nat) : L Nat := takeWhile (fun c => c == ' ' || c == '\t') k
  let k ← blank (i + 1)
  if (← text k (k + 5)) != "type:" then return (j, none)
  let k ← blank (k + 5)
  if (← text k (k + 6)) == "ignore" then
    let c ← byte (k + 6)
    if !(c.isAlphanum || c.toNat ≥ 128) then
      let tag ← text (k + 6) j
      modify fun s => { s with ignores := s.ignores.push (s.line, tag) }
      return (j, some none)
  return (j, some (some (← text k j)))

/-- Skip blanks, comments, continuation lines, and line breaks when `nl`. -/
partial def skipWs (i : Nat) (nl : Bool) : L Nat := do
  let c ← byte i
  if c == ' ' || c == '\t' || c == '\x0c' then skipWs (i + 1) nl
  else if c == '#' then
    let (j, t) ← typeComment i
    if let some (some t) := t then push (.tc t) (← spanTo (← here i) j)
    skipWs j nl
  else if c == '\r' && (← byte (i + 1)) == '\n' then skipWs (i + 1) nl
  else if c == '\n' && (nl || !(← get).parens.isEmpty) then newLine i; skipWs (i + 1) nl
  else if c == '\\' && i < (← size) then
    let k := if (← byte (i + 1)) == '\r' then i + 2 else i + 1
    if (← byte k) == '\n' then
      if k + 1 ≥ (← size) then eofAfter i
      newLine k
      skipWs (k + 1) nl
    else if k ≥ (← size) && (← get).nl then eofAfter i
    else badCont i
  else return i

/-- The input ends in the continuation line begun at `i`. -/
partial def eofAfter {α : Type} (i : Nat) : L α := do
  match (← get).parens with
  | (c, p) :: _ => fail s!"'{if c == '\x01' then '{' else c}' was never closed" { p with ec := colZero }
  | [] => fail "unexpected EOF while parsing" { (← here (i + 1)) with ec := colNone }

/-- String literal whose prefix starts at `i` and quote is at `j`. -/
partial def string (i j : Nat) : L Unit := do
  let pre := (← text i j).toLower
  let q ← byte j
  let start ← here i
  let tri := (← byte (j + 1)) == q && (← byte (j + 2)) == q
  let a := if tri then j + 3 else j + 1
  let raw := pre.contains 'r'
  if pre.contains 'f' then
    if (← get).fn ≥ 149 then fail "too many nested f-strings" (← here a)
    let saved ← get
    modify fun s => { s with fn := s.fn + 1 }
    let (parts, k) ← fBody q tri raw false 0 start a
    modify fun s => { s with fn := s.fn - 1 }
    let e := if tri then k + 3 else k + 1
    if let some (.bad err) := parts.back? then
      modify fun s => { s with toks := saved.toks }
      push (.fstr parts) (← spanTo start k)
      throw err
    push (.fstr parts) (← spanTo start e)
    modify ({ · with i := e })
  else
    let (b, e) ← if tri || (← byte a) != q then strBody q tri start a else pure (a, a + 1)
    let p ← spanTo start e
    let t ← text a b
    -- CPython counts the quotes only when the token begins with them
    let base : Sp := if pre.isEmpty then { start with c := start.c + (a - i) } else start
    if pre.contains 'b' then
      if t.utf8ByteSize != t.length then fail "bytes can only contain ASCII literal characters" p
      push (.bytes ⟨((← cook t raw true p base).foldl (fun (a : Array UInt8) c => a.push c.toNat.toUInt8) #[])⟩) p
    else push (.str (← cook t raw false p base) (pre == "u" && (← byte i) == 'u')) p
    modify ({ · with i := e })

/-- One token at the current position, blanks already skipped. -/
partial def token : L Unit := do
  let i := (← get).i
  let c ← byte i
  let start ← here i
  if isIdStart c then
    let j ← takeWhile isIdCont i
    let q ← byte j
    if (q == '\'' || q == '"') && j - i ≤ 2 then
      let pre := (← text i j).toLower
      if ["r", "u", "b", "f", "br", "rb", "fr", "rf"].contains pre then return ← string i j
    let (n, j) ← identTo i j
    push (if keywords.contains n then .op n else .name n) (← spanTo start j)
    modify ({ · with i := j })
  else if c.isDigit || (c == '.' && (← byte (i + 1)).isDigit) then
    let (n, j) ← number i
    push (.num n) (← spanTo start j)
    modify ({ · with i := j })
  else if c == '\'' || c == '"' then string i i
  else
    let c1 ← byte (i + 1)
    let c2 ← byte (i + 2)
    let n := if (c == '*' && c1 == '*' && c2 == '=') || (c == '/' && c1 == '/' && c2 == '=') || (c == '<' && c1 == '<' && c2 == '=')
        || (c == '>' && c1 == '>' && c2 == '=') || (c == '.' && c1 == '.' && c2 == '.') then 3
      else if (c1 == '=' && hasChar "+-*/%@&|^=<>!:" c) || (c == '*' && c1 == '*') || (c == '/' && c1 == '/') || (c == '<' && (c1 == '<' || c1 == '>'))
        || (c == '>' && c1 == '>') || (c == '-' && c1 == '>') then 2
      else if hasChar "+-*/%@&|^=<>~()[]{},:;." c then 1
      else if c == '!' then 1 else 0
    if n == 0 then
      if c == '\x00' then fail "source code cannot contain null bytes" start
      if c.toNat < 32 || c.toNat == 127 then fail s!"invalid non-printable character U+{hexU c.toNat}" start
      push (.op c.toString) (← spanTo start (i + 1))
      modify ({ · with i := i + 1 })
      return
    let t ← text i (i + n)
    let p ← spanTo start (i + n)
    if n == 1 then
      if c == '(' || c == '[' || c == '{' then
        if (← get).parens.length ≥ 200 then fail "too many nested parentheses" start
        modify fun s => { s with parens := (c, start) :: s.parens }
      else if c == ')' || c == ']' || c == '}' then
        match (← get).parens with
        | [] => fail s!"unmatched '{c}'" start
        | (o, op) :: r =>
          if o == '\x01' then fail s!"f-string: unmatched '{c}'" start
          if (o, c) != ('(', ')') && (o, c) != ('[', ']') && (o, c) != ('{', '}') then
            if op.l != start.l then fail s!"closing parenthesis '{c}' does not match opening parenthesis '{o}' on line {op.l}" start
            fail s!"closing parenthesis '{c}' does not match opening parenthesis '{o}'" start
          modify fun s => { s with parens := r }
    push (.op t) p
    modify ({ · with i := i + n })
end

/-- Indentation of the line starting at `i`: end of the blanks, columns with tabs to 8 and to 1. -/
partial def blanks (i col alt : Nat) (cont : Option (Nat × Nat) := none) : L (Nat × Nat × Nat) := do
  match ← byte i with
  | '\\' =>
    -- a continuation line inside the indentation: the first part counts
    let j ← skipOne i
    blanks j col alt (cont.or (if col > 0 then some (col, alt) else none))
  | ' ' => blanks (i + 1) (col + 1) (alt + 1) cont
  | '\t' => blanks (i + 1) ((col / 8 + 1) * 8) (alt + 1) cont
  | '\x0c' => blanks (i + 1) 0 0 cont
  | _ => return match cont with | some (c, a) => (i, c, a) | none => (i, col, alt)
where
  /-- Past the backslash and line break at `i`. -/
  skipOne (i : Nat) : L Nat := do
    let k := if (← byte (i + 1)) == '\r' then i + 2 else i + 1
    if (← byte k) == '\n' then
      if k + 1 ≥ (← size) then eofAfter i
      newLine k
      return k + 1
    if k ≥ (← size) && (← get).nl then eofAfter i
    badCont i

partial def lines : L Unit := do
  let i := (← get).i
  let n ← size
  -- start of a logical line
  let (j, col, alt) ← blanks i 0 0
  let c ← byte j
  let s ← get
  if j < n && (c == '#' || c == '\n' || c == '\r') && !(s.typed && i == j && c == '\n' && s.line > 1) then
    if s.typed && s.line == 1 then push .newline (← here j)
    let (k, t) ← if c == '#' then typeComment j else pure (← takeWhile (· != '\n') j, none)
    if let some (some t) := t then
      push (.tc t) (← spanTo (← here j) k)
      modify ({ · with i := k })
      rest
      lines
    else if k < n then newLine k; modify ({ · with i := k + 1 }); lines
    else modify ({ · with i := n }); lines
  else if j ≥ n then
    let s ← get
    -- the end of the input counts as the end of the last line
    let len ← lineLen (s.bol - 1)
    let p : Sp := if j > s.bol || s.line == 1 then ⟨s.line, j - s.bol, s.line, colNone⟩ else ⟨s.line - 1, len, s.line - 1, colNone⟩
    if s.typed && s.line == 1 && col > 0 then push .indent ⟨p.l, if p.c == 0 then colZero else p.c - 1, p.l, colNone⟩
    for _ in [1:s.indents.length] do push .dedent p
    push .eof p
  else
    let p ← here j
    -- INDENT and DEDENT have no range of their own
    let ip : Sp := ⟨p.l, if p.c == 0 then colZero else p.c - 1, p.l, colNone⟩
    let (cur, curAlt) := (← get).indents.head!
    let tabErr : L Unit := fail "TabError: inconsistent use of tabs and spaces in indentation" ⟨p.l, 0, p.l, colZero⟩
    if col == cur then
      if alt != curAlt then tabErr
    else if col > cur then
      if alt ≤ curAlt then tabErr
      if (← get).indents.length ≥ 100 then fail "IndentationError: too many levels of indentation" ⟨p.l, 0, p.l, colZero⟩
      modify fun s => { s with indents := (col, alt) :: s.indents }
      push .indent ip
    else
      let was := (← get).indents
      let left := was.dropWhile (·.1 > col)
      let (cur, curAlt) := left.head!
      -- an error comes before the first DEDENT
      if cur != col then fail "IndentationError: unindent does not match any outer indentation level" ⟨p.l, (← takeWhile (· != '\n') j) - (← get).bol, p.l, colNone⟩
      if curAlt != alt then tabErr
      modify fun s => { s with indents := left }
      for _ in [left.length:was.length] do push .dedent ip
    modify ({ · with i := j })
    rest
    lines
where
  /-- Length of the line ending at byte `e`. -/
  lineLen (e : Nat) : L Nat := do
    let b := (← read).1
    let mut n := 0
    for k in [1:e + 1] do
      if b.get! (e - k) == 10 then break
      n := n + 1
    return n
  rest : L Unit := do
    let i0 := (← get).i
    let j ← skipWs i0 false
    modify ({ · with i := j })
    let n ← size
    if j ≥ n then
      match (← get).parens with
      | (c, p) :: _ =>
        -- the end of the input is on its last line
        let s ← get
        throw ⟨s!"'{c}' was never closed", { p with ec := colZero }, if s.bol ≥ n && s.line > 1 then s.line - 1 else s.line⟩
      | [] => push .newline (← spanTo (← here j) (j + 1))
    else if (← byte j) == '\n' then
      -- the token takes in a comment before it
      let s ← get
      let i0 := max i0 s.bol
      let c := (← takeWhile (fun c => c == ' ' || c == '\t' || c == '\x0c') i0)
      let p ← here (if (← byte c) == '#' then c else j)
      push .newline { p with ec := j - s.bol + 1 }
      newLine j
      modify ({ · with i := j + 1 })
    else
      token
      rest

end Lex

/-- Before Python 3.7, `async` and `await` were only keywords in front of `def` and in the body of such functions. -/
def oldAsync (toks : Array Tok) : Array Tok := Id.run do
  let isOp (t : Option Tok) (o : String) : Bool := match t with | some (.op s, _) => s == o | _ => false
  let mut out := #[]
  -- depth of the blocks, and that of the enclosing `async def`
  let mut depth := 0
  let mut inside : Option Nat := none
  for h : i in [0:toks.size] do
    let t := toks[i]
    match t.1 with
    | .indent => depth := depth + 1
    | .dedent =>
      depth := depth - 1
      if inside == some depth then inside := none
    | _ => pure ()
    if (isOp t "async" || isOp t "await") && inside.isNone then
      if isOp t "async" && isOp toks[i + 1]? "def" then
        inside := some depth
        out := out.push t
      else out := out.push (match t.1 with | .op s => .name s | x => x, t.2)
    else out := out.push t
  return out

/-- Change the identifiers, those within f-strings too. -/
partial def renameM {m : Type → Type} [Monad m] [Inhabited (m (Array Tok))] [Inhabited (m FPart)] (f : String → m String) (toks : Array Tok) : m (Array Tok) :=
  toks.mapM fun (t, p) => do
    match t with
    | .name n => return (.name (← f n), p)
    | .fstr parts => return (.fstr (← parts.mapM part), p)
    | _ => return (t, p)
where
  part : FPart → m FPart
    | .expr toks dbg conv spec p => return .expr (← renameM f toks) dbg conv (← spec.mapM fun (ps, q) => return (← ps.mapM part, q)) p
    | x => return x

/-- Tokens of a source text, and the `# type: ignore` comments. An error becomes a final `bad` token, met only if parsing gets that far. -/
def tokenize (src : String) (u : UniFns) (nl : Bool := true) (comments typed : Bool := false) : Array Tok × Array Err × Array (Nat × String) :=
  let b := src.toUTF8
  let i := if b.size ≥ 3 && b.get! 0 == 0xEF && b.get! 1 == 0xBB && b.get! 2 == 0xBF then 3 else 0
  match (Lex.lines.run (b, u)).run { i, bol := i, nl, comments, typed } with
  | .ok _ s => (s.toks, s.warns, s.ignores)
  | .error e s => (s.toks.push (.bad e, e.p), s.warns, s.ignores)

end LeanPython.VM.Syn
