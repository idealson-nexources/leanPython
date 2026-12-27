/- `_tokenize`: port of CPython's `Parser/tokenizer.c` as it is used by `tokenize`, reading one line at a time. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Mod
import LeanPython.VM.Codec
set_option autoImplicit false

namespace LeanPython.VM.TokMod

structure Mode where
  fstr : Bool := false
  quote : Nat := 0
  qsize : Nat := 0
  raw : Bool := false
  start : Nat := 0
  lineStart : Nat := 0
  line : Nat := 0
  depth : Int := 0
  exprDepth : Int := -1
  debug : Bool := false
  spec : Bool := false
  deriving Inhabited

structure TS where
  readline : Value
  enc : Option String
  extra : Bool
  /-- Text read since the last token began; positions are offsets in it. -/
  buf : ByteArray := ByteArray.empty
  cur : Nat := 0
  start : Option Nat := none
  lineStart : Nat := 0
  multiStart : Nat := 0
  line : Nat := 0
  firstLine : Nat := 0
  eof : Bool := false
  atbol : Bool := true
  pendin : Int := 0
  indents : List (Nat × Nat) := [(0, 0)]
  /-- Open brackets: character and line. -/
  parens : List (Nat × Nat) := []
  commentNl : Bool := false
  implicitNl : Bool := false
  modes : Array Mode := #[{}]
  done : Bool := false
  /-- Text of the line of the last token, that line, and bytes minus characters up to the end of the token. -/
  lastText : Value := .none
  lastLine : Nat := 0
  diff : Int := 0
  deriving Inhabited

abbrev T := ReaderT (Cell TS) M

def ENDMARKER := 0
def NAME := 1
def NUMBER := 2
def STRING := 3
def NEWLINE := 4
def INDENT := 5
def DEDENT := 6
def OP := 55
def FSTART := 61
def FMIDDLE := 62
def FEND := 63
def COMMENT := 64
def NL := 65

def ops : Std.HashMap String Nat := Std.HashMap.ofList [("(", 7), (")", 8), ("[", 9), ("]", 10), (":", 11), (",", 12), (";", 13), ("+", 14), ("-", 15), ("*", 16),
  ("/", 17), ("|", 18), ("&", 19), ("<", 20), (">", 21), ("=", 22), (".", 23), ("%", 24), ("{", 25), ("}", 26), ("==", 27), ("!=", 28), ("<>", 28), ("<=", 29),
  (">=", 30), ("~", 31), ("^", 32), ("<<", 33), (">>", 34), ("**", 35), ("+=", 36), ("-=", 37), ("*=", 38), ("/=", 39), ("%=", 40), ("&=", 41), ("|=", 42),
  ("^=", 43), ("<<=", 44), (">>=", 45), ("**=", 46), ("//", 47), ("//=", 48), ("@", 49), ("@=", 50), ("->", 51), ("...", 52), (":=", 53), ("!", 54)]

@[inline] def st : T TS := do (← read).get
@[inline] def upd (f : TS → TS) : T Unit := do (← read).modify f

def utf (b : ByteArray) : String := (String.fromUTF8? b).getD ""
/-- Number of characters in a piece of UTF-8 text. -/
def chars (b : ByteArray) (i j : Nat) : Nat := Id.run do
  let mut n := 0
  for k in [i:min j b.size] do
    if b[k]! &&& 0xC0 != 0x80 then n := n + 1
  return n

def raiseAt {α : Type} (cls msg : String) (args : Array Value) : T α := do
  throw (← call (excT cls) #[mkText msg, .tuple args])

/-- `syntaxerror`: columns are 1-based characters, by default the current one. -/
def err {α : Type} (msg : String) (range : Option (Nat × Nat) := none) : T α := do
  let s ← st
  let c := chars s.buf s.lineStart s.cur
  let (a, b) := range.getD (c, c)
  let mut e := s.lineStart
  while e < s.buf.size && s.buf[e]! != 10 do e := e + 1
  raiseAt "SyntaxError" msg #[.lit "<string>", .int s.line, .int a, mkText (ofRaw (utf (s.buf.extract s.lineStart e))), .int s.line, .int b]

/-- Errors found by `_tokenizer_error`. -/
def tokErr {α : Type} (cls msg : String) : T α := do
  let s ← st
  let n := if s.buf.size > 0 && s.buf[s.buf.size - 1]! == 10 then s.buf.size - 1 else s.buf.size
  raiseAt cls msg #[.lit "<string>", .int s.line, .int (chars s.buf 0 s.buf.size), mkText (ofRaw (utf (s.buf.extract 0 n))), .none, .none]

def eofErr {α : Type} : T α := do
  let s ← st
  let e ← call (excT "SyntaxError") #[.lit "unexpected EOF in multi-line statement"]
  setattr e "filename" (.lit "<string>")
  setattr e "lineno" (.int s.line)
  setattr e "offset" (.int s.buf.size)
  setattr e "end_lineno" (.int s.line)
  setattr e "end_offset" .none
  throw e

def EOF : Nat := 256

/-- Read one more line; false at the end. -/
def underflow : T Bool := do
  let s ← st
  if s.eof then return false
  if s.start.isNone && s.modes.size == 1 then upd ({ · with buf := ByteArray.empty, cur := 0 })
  let raw ← match ← (call s.readline #[]).toBaseIO with
    | .ok v => pure v
    | .error e => if ← isExc e "StopIteration" then pure (.lit "") else throw e
  let text ← match s.enc, raw.prim with
    | none, .str t | none, .wide t => encUtf8 t "strict"
    | none, _ => typeError "readline() returned a non-string object"
    | some enc, .bytes _ => match (← callMeth raw "decode" #[mkText enc, .lit "replace"]).prim with | .str t | .wide t => encUtf8 t "strict" | _ => pure ByteArray.empty
    | some _, .str "" => pure ByteArray.empty
    | some _, _ => typeError "readline() returned a non-bytes object"
  if text.isEmpty then
    upd ({ · with eof := true })
    return false
  let nl := text[text.size - 1]! != 10
  upd fun s => { s with buf := (s.buf ++ text) ++ (if nl then ⟨#[10]⟩ else ByteArray.empty), implicitNl := nl, line := s.line + 1, lineStart := s.cur }
  if text.data.contains 0 then err "source code cannot contain null bytes"
  return true

partial def next : T Nat := do
  let s ← st
  if s.cur < s.buf.size then
    let c := s.buf[s.cur]!.toNat
    upd fun s => { s with cur := s.cur + 1 }
    return c
  if ← underflow then next else return EOF

def back (c : Nat) : T Unit := if c == EOF then pure () else upd fun s => { s with cur := s.cur - 1 }

@[inline] def isDig (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def isHex (c : Nat) : Bool := isDig c || (97 ≤ c && c ≤ 102) || (65 ≤ c && c ≤ 70)
@[inline] def idStart (c : Nat) : Bool := (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90) || c == 95 || (128 ≤ c && c < EOF)
@[inline] def idChar (c : Nat) : Bool := idStart c || isDig c
def ch (c : Nat) : Char := Char.ofNat c

/-- Type and text range of a token. -/
abbrev Tk := Nat × Option (Nat × Nat)

def tk (t : Nat) : T Tk := do
  let s ← st
  return (t, some (s.start.getD s.cur, s.cur))

partial def skip (p : Nat → Bool) : T Nat := do
  let c ← next
  if p c then skip p else return c

def continuation : T Unit := do
  let mut c ← next
  if c == 13 then c ← next
  if c != 10 then tokErr "SyntaxError" "unexpected character after line continuation character"
  c ← next
  if c == EOF then eofErr
  back c

def badIndent {α : Type} : T α := do
  upd fun s => { s with cur := s.buf.size }
  tokErr "TabError" "inconsistent use of tabs and spaces in indentation"

/-- After a number (only when tokenizing as the parser does). -/
def verifyEnd (c : Nat) (kind : String) : T Unit := do
  let s ← st
  if s.extra then return
  let rest := utf (s.buf.extract (s.cur - 1) (min s.buf.size (s.cur + 3)))
  if c < 128 && ["and", "else", "for", "if", "in", "is", "or", "not"].any (fun (w : String) => rest.startsWith w) then
    discard <| call (← getattr (← importModule "warnings") "warn_explicit") #[mkText s!"invalid {kind} literal", excT "SyntaxWarning", .lit "<string>", .int s.line]
  else if c < 128 && idChar c then
    back c
    err s!"invalid {kind} literal"

partial def decTail : T Nat := do
  let c ← skip isDig
  if c != 95 then return c
  let c ← next
  if !isDig c then
    back c
    err "invalid decimal literal"
  decTail

/-- Digits of a prefixed number; the character after them. -/
partial def radix (kind : String) (p : Nat → Bool) (c : Nat) : T Nat := do
  let c ← if c == 95 then next else pure c
  if !p c then
    if isDig c then err s!"invalid digit '{ch c}' in {kind} literal"
    back c
    err s!"invalid {kind} literal"
  let c ← skip p
  if c == 95 then return ← radix kind p c
  if isDig c then err s!"invalid digit '{ch c}' in {kind} literal"
  return c

/-- A number; `c` was read, `dot` when it follows the period. -/
partial def number (c0 : Nat) (dot : Bool) : T Tk := do
  let mut c := c0
  let fin (c : Nat) : T Tk := do back c; tk NUMBER
  if !dot then
    if c == 48 then
      c ← next
      let l := if c < 128 then (ch c).toLower else ' '
      if l == 'x' || l == 'o' || l == 'b' then
        let (kind, p) : String × (Nat → Bool) := if l == 'x' then ("hexadecimal", isHex) else if l == 'o' then ("octal", fun c => 48 ≤ c && c < 56) else ("binary", fun c => c == 48 || c == 49)
        c ← radix kind p (← next)
        verifyEnd c kind
        return ← fin c
      repeat do
        if c == 95 then
          c ← next
          if !isDig c then
            back c
            err "invalid decimal literal"
        if c != 48 then break
        c ← next
      let zeros := (← st).cur
      if isDig c then
        c ← decTail
        if !(c == 46 || c == 101 || c == 69 || c == 106 || c == 74) && !(← st).extra then
          back c
          let s ← st
          err "leading zeros in decimal integer literals are not permitted; use an 0o prefix for octal integers" (some (s.start.getD 0 + 1 - s.lineStart, zeros - s.lineStart))
    else c ← decTail
  let mut frac := dot
  if !dot && c == 46 then
    c ← next
    frac := true
  if frac && isDig c then c ← decTail
  if c == 101 || c == 69 then
    let e := c
    c ← next
    if c == 43 || c == 45 then
      c ← next
      if !isDig c then
        back c
        err "invalid decimal literal"
    else if !isDig c then
      back c
      verifyEnd e "decimal"
      return ← fin e
    c ← decTail
  if c == 106 || c == 74 then
    c ← next
    verifyEnd c "imaginary"
  else verifyEnd c "decimal"
  fin c

def verifyIdent : T Unit := do
  let s ← st
  if s.extra then return
  let a := s.start.getD 0
  let u ← Syn.uniFns.get
  let mut k := a
  let mut first := true
  for c in (utf (s.buf.extract a s.cur)).toList do
    k := k + c.utf8Size
    if !(if first then u.isStart c || c == '_' || c.isAlpha else u.isCont c || c.isAlphanum || c == '_') then
      upd ({ · with cur := k })
      let h := (hexPad c.toNat 4).toUpper
      err (if isPrintable c then s!"invalid character '{c}' (U+{h})" else s!"invalid non-printable character U+{h}")
    first := false

/-- Quotes at the start of a string whose first quote `c` was read: 1 or 3, or 0 for an empty string. -/
def quotes (c : Nat) : T Nat := do
  let d ← next
  if d != c then
    back d
    return 1
  let e ← next
  if e == c then return 3
  back e
  return 0

partial def strRest (q size : Nat) (seen : Nat) : T Unit := do
  if seen == size then return
  let c ← next
  if c == EOF || (size == 1 && c == 10) then
    let s ← st
    upd ({ · with cur := s.start.getD 0 + 1, lineStart := s.multiStart, line := s.firstLine })
    let m := s.modes.back!
    if s.modes.size > 1 && m.quote == q && m.qsize == size then err "f-string: expecting '}'"
    err s!"unterminated {if size == 3 then "triple-quoted " else ""}string literal (detected at line {s.line})"
  if c == q then return ← strRest q size (seen + 1)
  if c == 92 then
    if (← next) == 13 then discard next
  strRest q size 0

def setMode (i : Nat) (f : Mode → Mode) : T Unit := upd fun s => { s with modes := s.modes.modify i f }

/-- Leading whitespace of a line: whether it is blank. -/
partial def indentation : T Bool := do
  let mut col := 0
  let mut alt := 0
  let mut cont := 0
  let mut c := 0
  repeat do
    c ← next
    if c == 32 then
      col := col + 1
      alt := alt + 1
    else if c == 9 then
      col := (col / 8 + 1) * 8
      alt := alt + 1
    else if c == 12 then
      col := 0
      alt := 0
    else if c == 92 then
      if cont == 0 then cont := col
      continuation
    else break
  back c
  if c == 35 || c == 10 || c == 13 then return true
  if !(← st).parens.isEmpty then return false
  if cont != 0 then
    col := cont
    alt := cont
  let (top, topAlt) := (← st).indents.headD (0, 0)
  if col == top then
    if alt != topAlt then badIndent
  else if col > top then
    if (← st).indents.length ≥ 100 then
      upd fun s => { s with cur := s.buf.size }
      tokErr "IndentationError" "too many levels of indentation"
    if alt ≤ topAlt then badIndent
    upd fun s => { s with pendin := s.pendin + 1, indents := (col, alt) :: s.indents }
  else
    while (← st).indents.length > 1 && col < ((← st).indents.headD (0, 0)).1 do
      upd fun s => { s with pendin := s.pendin - 1, indents := s.indents.drop 1 }
    let (top, topAlt) := (← st).indents.headD (0, 0)
    if col != top then
      upd fun s => { s with cur := s.buf.size }
      tokErr "IndentationError" "unindent does not match any outer indentation level"
    if alt != topAlt then badIndent
  return false

def startFString (q mi : Nat) : T Tk := do
  upd fun s => { s with firstLine := s.line, multiStart := s.lineStart }
  let mut size := 1
  let d ← next
  if d == q then
    let e ← next
    if e == q then size := 3
    else
      back e
      back d
  else back d
  let _ := mi
  let s ← st
  if s.modes.size + 1 > 150 then err "too many nested f-strings"
  let a := s.start.getD 0
  let l := (ch s.buf[a]!.toNat).toLower
  let raw := l == 'r' || (ch s.buf[a + 1]!.toNat).toLower == 'r'
  upd fun s => { s with modes := s.modes.push { fstr := true, quote := q, qsize := size, raw, start := a, lineStart := s.lineStart, line := s.line } }
  tk FSTART

mutual

partial def normal (mi : Nat) : T Tk := do
  upd ({ · with start := none })
  let mut blank := false
  if (← st).atbol then
    upd ({ · with atbol := false })
    blank ← indentation
  let s ← st
  upd ({ · with start := some s.cur })
  if s.pendin < 0 then
    upd ({ · with pendin := s.pendin + 1 })
    return (DEDENT, if s.extra then some (s.cur, s.cur) else none)
  if s.pendin > 0 then
    upd ({ · with pendin := s.pendin - 1 })
    return (INDENT, if s.extra then some (0, s.cur) else none)
  again mi blank

partial def again (mi : Nat) (blank : Bool) : T Tk := do
  upd ({ · with start := none })
  let mut c ← skip fun c => c == 32 || c == 9 || c == 12
  upd fun s => { s with start := some (if c == EOF then s.cur else s.cur - 1) }
  if c == 35 then
    c ← skip fun c => c != EOF && c != 10 && c != 13
    if (← st).extra then
      back c
      upd ({ · with commentNl := blank })
      return ← tk COMMENT
  if c == EOF then
    if !(← st).parens.isEmpty then eofErr
    return (ENDMARKER, none)
  if idStart c then
    let mut b := false
    let mut r := false
    let mut u := false
    let mut f := false
    repeat do
      if !(b || u || f) && (c == 98 || c == 66) then b := true
      else if !(b || u || r || f) && (c == 117 || c == 85) then u := true
      else if !(r || u) && (c == 114 || c == 82) then r := true
      else if !(f || b || u) && (c == 102 || c == 70) then f := true
      else break
      c ← next
      if c == 34 || c == 39 then
        if f then return ← startFString c mi
        return ← string c
    let mut wide := false
    while idChar c do
      if c ≥ 128 then wide := true
      c ← next
    back c
    if wide then verifyIdent
    let s ← st
    let a := s.start.getD 0
    if s.cur - a == 5 && s.buf[a]! == 97 then
      let w := utf (s.buf.extract a s.cur)
      if w == "async" then return ← tk 57
      if w == "await" then return ← tk 56
    return ← tk NAME
  if c == 13 then c ← next
  if c == 10 then
    upd ({ · with atbol := true })
    let s ← st
    if blank || !s.parens.isEmpty then
      if s.extra then
        upd ({ · with commentNl := false })
        return ← tk NL
      return ← normal mi
    if s.commentNl && s.extra then
      upd ({ · with commentNl := false })
      return ← tk NL
    return (NEWLINE, some (s.start.getD 0, s.cur - 1))
  if c == 46 then
    c ← next
    if isDig c then return ← number c true
    if c == 46 then
      let d ← next
      if d == 46 then return ← tk 52
      back d
    back c
    return ← tk 23
  if isDig c then return ← number c false
  if c == 34 || c == 39 then return ← string c
  if c == 92 then
    continuation
    return ← again mi blank
  punct mi c

partial def string (c : Nat) : T Tk := do
  upd fun s => { s with firstLine := s.line, multiStart := s.lineStart }
  let n ← quotes c
  if n != 0 then strRest c n 0
  tk STRING

partial def punct (mi c : Nat) : T Tk := do
  let inF := (← st).modes.size > 1
  let m := (← st).modes[mi]?.getD {}
  if (c == 58 || c == 125 || c == 33 || c == 123) && inF && m.exprDepth ≥ 0 then
    let cursor := m.depth - (if c != 123 then 1 else 0)
    if c == 58 && cursor == m.exprDepth then
      setMode mi ({ · with fstr := true, spec := true })
      return ← tk 11
  if c < 128 then
    let c2 ← next
    if c2 < 128 then
      let two := String.ofList [ch c, ch c2]
      if let some t := ops.get? two then
        let c3 ← next
        if let some t3 := (if c3 < 128 then ops.get? (two.push (ch c3)) else none) then return ← tk t3
        back c3
        return ← tk t
    back c2
  if c == 40 || c == 91 || c == 123 then
    if (← st).parens.length ≥ 200 then err "too many nested parentheses"
    upd fun s => { s with parens := (c, s.line) :: s.parens }
    if inF then setMode mi fun m => { m with depth := m.depth + 1 }
  else if c == 41 || c == 93 || c == 125 then
    if inF && m.depth == 0 && c == 125 then err "f-string: single '}' is not allowed"
    let s ← st
    match s.parens with
    | [] => if !s.extra then err s!"unmatched '{ch c}'"
    | (o, l) :: r =>
      upd ({ · with parens := r })
      if !s.extra && !((o == 40 && c == 41) || (o == 91 && c == 93) || (o == 123 && c == 125)) then
        if inF && o == 123 && m.depth - 1 == m.exprDepth then err s!"f-string: unmatched '{ch c}'"
        err (s!"closing parenthesis '{ch c}' does not match opening parenthesis '{ch o}'" ++ (if l != s.line then s!" on line {l}" else ""))
    if inF then
      if m.depth - 1 < 0 then err s!"f-string: unmatched '{ch c}'"
      setMode mi fun m =>
        let m := { m with depth := m.depth - 1 }
        if c == 125 && m.depth == m.exprDepth then { m with exprDepth := m.exprDepth - 1, fstr := true, spec := false, debug := false } else m
  if c < 32 || c == 127 then err s!"invalid non-printable character U+{(hexPad c 4).toUpper}"
  if c == 61 && m.exprDepth ≥ 0 then setMode mi ({ · with debug := true })
  tk ((ops.get? (ch c).toString).getD OP)

partial def fstring (mi : Nat) : T Tk := do
  upd fun s => { s with start := some s.cur, firstLine := s.line }
  let m := (← st).modes[mi]!
  let c ← next
  if c == 123 then
    let p ← next
    back p
    back c
    if p != 123 then
      if m.exprDepth + 1 ≥ 3 then
        err "f-string: expressions nested too deeply"
      setMode mi fun m => { m with exprDepth := m.exprDepth + 1, fstr := false }
      return ← normal mi
  else back c
  -- closing quotes
  let mut n := 0
  repeat do
    if n == m.qsize then
      upd fun s => { s with modes := s.modes.pop }
      return ← tk FEND
    let q ← next
    if q != m.quote then
      back q
      break
    n := n + 1
  upd fun s => { s with multiStart := s.lineStart }
  middle mi false (if n > 0 then 0 else 0)

/-- Literal text of an f-string; `seen` quotes were just read. -/
partial def middle (mi : Nat) (esc : Bool) (seen : Nat) : T Tk := do
  let m := (← st).modes[mi]!
  if seen == m.qsize then
    upd fun s => { s with cur := s.cur - seen }
    return ← tk FMIDDLE
  let c ← next
  let spec := m.spec && m.exprDepth ≥ 0
  if c == EOF || (m.qsize == 1 && c == 10) then
    if spec && c == 10 then
      back c
      setMode mi ({ · with fstr := false, spec := false })
      return ← tk FMIDDLE
    let s ← st
    upd ({ · with cur := m.start + 1, lineStart := m.lineStart, line := m.line })
    err s!"unterminated {if m.qsize == 3 then "triple-quoted " else ""}f-string literal (detected at line {s.line})"
  if c == m.quote then return ← middle mi esc (seen + 1)
  if c == 123 then
    let p ← next
    if p != 123 || spec then
      back p
      back c
      if m.exprDepth + 1 ≥ 3 then err "f-string: expressions nested too deeply"
      setMode mi fun m => { m with exprDepth := m.exprDepth + 1, fstr := false, spec := false }
      return ← tk FMIDDLE
    let s ← st
    return (FMIDDLE, some (s.start.getD 0, s.cur - 1))
  if c == 125 then
    if esc then return ← tk FMIDDLE
    let p ← next
    if p == 125 && !spec && m.depth == 0 then
      let s ← st
      return (FMIDDLE, some (s.start.getD 0, s.cur - 1))
    back p
    back c
    setMode mi ({ · with fstr := false })
    return ← tk FMIDDLE
  if c == 92 then
    let mut p ← next
    if p == 13 then p ← next
    if p == 123 || p == 125 then
      back p
      return ← middle mi esc 0
    if !m.raw && p == 78 then
      p ← next
      if p == 123 then return ← middle mi true 0
      back p
  middle mi esc 0

end

/-- The next token as the tuple of `TokenizerIter`. -/
def token : T Value := do
  let mi := (← st).modes.size - 1
  let (ty, r) ← if (← st).modes[mi]!.fstr then fstring mi else normal mi
  let s ← st
  let str := match r with | some (a, b) => ofRaw (utf (s.buf.extract a b)) | none => ""
  let trailing := ty == ENDMARKER || (ty == DEDENT && s.eof)
  let isStr := ty == STRING || ty == FMIDDLE
  let ls := if isStr then s.multiStart else s.lineStart
  -- the line is read once, however many tokens it has
  let fresh := s.line != s.lastLine
  let line := if s.extra && trailing then .lit "" else if fresh then mkText (ofRaw (utf (s.buf.extract ls (if s.implicitNl then s.buf.size - 1 else s.buf.size)))) else s.lastText
  let mut diff := if fresh then 0 else s.diff
  let mut l := if isStr then s.firstLine else s.line
  let mut el := s.line
  let mut c : Int := -1
  let mut ec : Int := -1
  if let some (a, b) := r then
    if a ≥ ls then
      if fresh then
        c := chars s.buf ls a
        diff := (a - ls : Nat) - c
      else c := (a - ls : Nat) - diff
    if b ≥ s.lineStart then
      if l == el && a ≥ ls then
        ec := c + chars s.buf a b
        diff := diff + (b - a : Nat) - chars s.buf a b
      else
        ec := chars s.buf s.lineStart b
        diff := diff + (b - s.lineStart : Nat) - ec
  let (lastText, lastLine, diff') := (line, l, diff)
  upd ({ · with lastText, lastLine, diff := diff' })
  let mut ty := ty
  let mut str := str
  if s.extra then
    if trailing then
      l := l + 1
      el := l
      c := 0
      ec := 0
    if ty > DEDENT && ty < OP then ty := OP
    else if ty == 56 || ty == 57 then ty := NAME
    else if ty == NEWLINE then
      if !s.implicitNl then str := if s.buf[s.start.getD 0]! == 13 then "\r\n" else "\n"
      ec := ec + 1
    else if ty == NL && s.implicitNl then str := ""
  if ty == ENDMARKER then upd ({ · with done := true })
  return .tuple #[.int ty, mkText str, .tuple #[.int l, .int c], .tuple #[.int el, .int ec], line]

initialize do
  let t ← mkCls "_tokenize" "TokenizerIter" (final := true)
  regNew t "readline, /, *, encoding=None, extra_tokens=False" fun c a => do
    let enc ← match a[1]!.prim with
      | .str s | .wide s => pure (some s)
      | _ => pure none
    mkInst c ({ readline := a[0]!, enc, extra := ← if a[2]! matches .unbound then pure false else truthy a[2]! } : TS)
  reg t "__iter__" fun a _ => return a[0]!
  reg t "__next__" fun a _ => do
    let c ← payload TS a[0]!
    if (← c.get).done then stopIter .none
    token c
  defMod "_tokenize" (return [("TokenizerIter", t)])

end LeanPython.VM.TokMod
