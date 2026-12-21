import LeanPython.Lexer.Types
import LeanPython.Lexer.State
import LeanPython.Lexer.Char

set_option autoImplicit false

namespace LeanPython.Lexer

/-- String prefix flags. -/
structure StrPrefix where
  raw   : Bool := false
  bytes : Bool := false
  fstr  : Bool := false
  deriving Repr, BEq

private def mkSpan (start stop : SourcePos) : SourceSpan := { start, stop }

private def mkToken (kind : TokenKind) (start : SourcePos) : LexerM Token := do
  let stop ← LexerM.currentPos
  return { kind, span := mkSpan start stop }

/-- Read string prefix characters (r, b, f, u and combinations). Returns prefix and whether any prefix was consumed. -/
private partial def readStringPrefix (pfx : StrPrefix := {}) : LexerM StrPrefix := do
  match ← LexerM.peekChar with
  | some 'r' | some 'R' =>
    if !pfx.raw then LexerM.advance; readStringPrefix { pfx with raw := true }
    else return pfx
  | some 'b' | some 'B' =>
    if !pfx.bytes then LexerM.advance; readStringPrefix { pfx with bytes := true }
    else return pfx
  | some 'f' | some 'F' =>
    if !pfx.fstr then LexerM.advance; readStringPrefix { pfx with fstr := true }
    else return pfx
  | some 'u' | some 'U' =>
    LexerM.advance; readStringPrefix pfx
  | _ => return pfx

/-- Process a single escape sequence, returning the unescaped character. -/
private partial def processEscape (inBytes : Bool := false) : LexerM String := do
  match ← LexerM.nextChar with
  | some '\n' => return ""
  | some '\\' => return "\\"
  | some '\'' => return "'"
  | some '"'  => return "\""
  | some 'n'  => return "\n"
  | some 'r'  => return "\r"
  | some 't'  => return "\t"
  | some 'a'  => return "\x07"
  | some 'b'  => return "\x08"
  | some 'f'  => return "\x0C"
  | some 'v'  => return "\x0B"
  | some 'x' => hex 2
  | some c =>
    if c == 'u' && !inBytes then hex 4
    else if c == 'U' && !inBytes then hex 8
    else if c == 'N' && !inBytes then
      if (← LexerM.peekChar) != some '{' then return "\\N"
      LexerM.advance
      let mut name := ""
      repeat do
        match ← LexerM.nextChar with
        | some '}' => break
        | some c => name := name.push c
        | none => throw (LexError.unexpectedEOF (← LexerM.currentPos))
      match charNames.lookup name.toUpper with
      | some n => return (Char.ofNat n).toString
      | none => throw (LexError.invalidEscape 'N' (← LexerM.currentPos))
    else if '0' ≤ c && c ≤ '7' then
      let mut v := c.toNat - 48
      for _ in [0:2] do
        match ← LexerM.peekChar with
        | some d => if '0' ≤ d && d ≤ '7' then LexerM.advance; v := v * 8 + (d.toNat - 48) else break
        | none => break
      return (Char.ofNat v).toString
    -- Python keeps the backslash of an unknown escape
    else return "\\" ++ c.toString
  | none =>
    let pos ← LexerM.currentPos
    throw (LexError.unexpectedEOF pos)
where
  hex (n : Nat) : LexerM String := do
    let mut v := 0
    for _ in [0:n] do v := v * 16 + (← readHexDigit)
    return (Char.ofNat v).toString
  charNames : List (String × Nat) := [("BULLET", 0x2022), ("EM DASH", 0x2014), ("EN DASH", 0x2013),
    ("DEGREE SIGN", 0xB0), ("NO-BREAK SPACE", 0xA0), ("SNOWMAN", 0x2603), ("CHECK MARK", 0x2713),
    ("RIGHTWARDS ARROW", 0x2192), ("GREEK SMALL LETTER ALPHA", 0x3B1), ("GREEK SMALL LETTER PI", 0x3C0)]
  readHexDigit : LexerM Nat := do
    match ← LexerM.nextChar with
    | some c =>
      if c.isDigit then return c.toNat - '0'.toNat
      else if c.val ≥ 0x61 && c.val ≤ 0x66 then return c.toNat - 'a'.toNat + 10
      else if c.val ≥ 0x41 && c.val ≤ 0x46 then return c.toNat - 'A'.toNat + 10
      else
        let pos ← LexerM.currentPos
        throw (LexError.invalidEscape c pos)
    | none =>
      let pos ← LexerM.currentPos
      throw (LexError.unexpectedEOF pos)

/-- Read string contents until the closing quote, processing escapes. -/
private partial def readStringBody (quote : Char) (triple : Bool) (raw : Bool)
    (acc : String) : LexerM String := do
  match ← LexerM.peekChar with
  | none =>
    let pos ← LexerM.currentPos
    throw (LexError.unterminatedString pos)
  | some c =>
    if c == quote then
      if triple then
        -- Need three consecutive quotes to close
        match ← LexerM.peekAhead 1 with
        | some c2 =>
          if c2 == quote then
            match ← LexerM.peekAhead 2 with
            | some c3 =>
              if c3 == quote then
                LexerM.advance; LexerM.advance; LexerM.advance  -- consume closing quotes
                return acc
              else
                LexerM.advance
                readStringBody quote triple raw (acc.push c)
            | none =>
              LexerM.advance
              readStringBody quote triple raw (acc.push c)
          else
            LexerM.advance
            readStringBody quote triple raw (acc.push c)
        | none =>
          LexerM.advance
          readStringBody quote triple raw (acc.push c)
      else
        LexerM.advance  -- consume closing quote
        return acc
    else if c == '\\' && !raw then
      LexerM.advance  -- consume backslash
      let escaped ← processEscape
      readStringBody quote triple raw (acc ++ escaped)
    else if c == '\\' && raw then
      LexerM.advance
      -- In raw strings, backslash is literal but check for escaped quote
      match ← LexerM.peekChar with
      | some c2 =>
        if c2 == quote then
          -- Raw string: \' or \" keeps both the backslash and quote
          -- Actually in Python raw strings, \' still includes both chars
          -- but the string continues (the quote doesn't end it)
          LexerM.advance
          readStringBody quote triple raw ((acc.push '\\').push c2)
        else if c2 == '\\' then
          LexerM.advance
          readStringBody quote triple raw ((acc.push '\\').push c2)
        else
          readStringBody quote triple raw (acc.push '\\')
      | none =>
        readStringBody quote triple raw (acc.push '\\')
    else if c == '\n' && !triple then
      let pos ← LexerM.currentPos
      throw (LexError.unterminatedString pos)
    else
      LexerM.advance
      readStringBody quote triple raw (acc.push c)

/-- Read bytes string body, similar to readStringBody but produces ByteArray. -/
private partial def readBytesBody (quote : Char) (triple : Bool) (raw : Bool)
    (acc : ByteArray) : LexerM ByteArray := do
  match ← LexerM.peekChar with
  | none =>
    let pos ← LexerM.currentPos
    throw (LexError.unterminatedString pos)
  | some c =>
    if c == quote then
      if triple then
        match ← LexerM.peekAhead 1 with
        | some c2 =>
          if c2 == quote then
            match ← LexerM.peekAhead 2 with
            | some c3 =>
              if c3 == quote then
                LexerM.advance; LexerM.advance; LexerM.advance
                return acc
              else
                LexerM.advance
                readBytesBody quote triple raw (acc.push c.toUInt8)
            | none =>
              LexerM.advance
              readBytesBody quote triple raw (acc.push c.toUInt8)
          else
            LexerM.advance
            readBytesBody quote triple raw (acc.push c.toUInt8)
        | none =>
          LexerM.advance
          readBytesBody quote triple raw (acc.push c.toUInt8)
      else
        LexerM.advance
        return acc
    else if c == '\\' && !raw then
      LexerM.advance
      let escaped ← processEscape true
      readBytesBody quote triple raw (escaped.foldl (fun a c => a.push c.toUInt8) acc)
    else if c == '\\' && raw then
      LexerM.advance
      match ← LexerM.peekChar with
      | some c2 => LexerM.advance; readBytesBody quote triple raw ((acc.push 92).push c2.toUInt8)
      | none => readBytesBody quote triple raw (acc.push 92)
    else if c == '\n' && !triple then
      let pos ← LexerM.currentPos
      throw (LexError.unterminatedString pos)
    else
      LexerM.advance
      readBytesBody quote triple raw (acc.push c.toUInt8)

/-- Read a string literal inside an f-string expression (e.g. f"{'hello'}"). -/
private partial def readFStringInnerString (quote : Char) (acc : String) : LexerM String := do
  match ← LexerM.peekChar with
  | none =>
    let pos ← LexerM.currentPos
    throw (LexError.unterminatedString pos)
  | some c =>
    if c == quote then
      LexerM.advance
      return acc.push c
    else if c == '\\' then
      LexerM.advance
      match ← LexerM.peekChar with
      | some esc => LexerM.advance; readFStringInnerString quote ((acc.push '\\').push esc)
      | none => let pos ← LexerM.currentPos; throw (LexError.unterminatedString pos)
    else
      LexerM.advance
      readFStringInnerString quote (acc.push c)

/-- Split a trailing `=` (as in `f"{x=}"`) off an f-string expression. -/
private def splitDebug (src : String) : Option String :=
  match src.toList.reverse.dropWhile (·.isWhitespace) with
  | '=' :: r => match r with
    | c :: _ => if c == '=' || c == '!' || c == '<' || c == '>' then none else some (String.ofList r.reverse)
    | [] => none
  | _ => none

mutual

/-- Read the expression part of an f-string after `{`, through the closing `}`. -/
private partial def readFStringExpr (raw : Bool) (depth : Nat) (acc : String) : LexerM (Array FStringPart) := do
  match ← LexerM.peekChar with
  | none => throw (LexError.unterminatedString (← LexerM.currentPos))
  | some c =>
    if c == '\'' || c == '"' then
      LexerM.advance
      readFStringExpr raw depth (← readFStringInnerString c (acc.push c))
    else if c == '(' || c == '[' || c == '{' then
      LexerM.advance
      readFStringExpr raw (depth + 1) (acc.push c)
    else if depth > 0 then
      LexerM.advance
      readFStringExpr raw (if c == ')' || c == ']' || c == '}' then depth - 1 else depth) (acc.push c)
    else if c == '}' then
      LexerM.advance
      return finish none none
    else if c == ':' then
      LexerM.advance
      let spec ← readFStringSpec raw #[] ""
      return finish none (some spec)
    else if c == '!' && (← LexerM.peekAhead 1) != some '=' then
      LexerM.advance
      let conv ← LexerM.nextChar
      match ← LexerM.nextChar with
      | some '}' => return finish conv none
      | some ':' => return finish conv (some (← readFStringSpec raw #[] ""))
      | _ => throw (LexError.unexpectedChar '!' (← LexerM.currentPos))
    else
      LexerM.advance
      readFStringExpr raw depth (acc.push c)
where
  finish (conv : Option Char) (spec : Option (Array FStringPart)) : Array FStringPart :=
    match splitDebug acc with
    | some e => #[.literal acc, .expr e (if conv.isNone && spec.isNone then some 'r' else conv) spec]
    | none => #[.expr acc conv spec]

/-- Read a format spec, through the `}` closing the replacement field. -/
private partial def readFStringSpec (raw : Bool) (parts : Array FStringPart) (lit : String) :
    LexerM (Array FStringPart) := do
  let flush := if lit.isEmpty then parts else parts.push (.literal lit)
  match ← LexerM.nextChar with
  | none => throw (LexError.unterminatedString (← LexerM.currentPos))
  | some '}' => return flush
  | some '{' => readFStringSpec raw (flush ++ (← readFStringExpr raw 0 "")) ""
  | some c => readFStringSpec raw parts (lit.push c)

end

/-- Read the body of an f-string, producing an array of FStringParts.
    Handles literal text and `{expr}` / `{expr!r}` / `{expr:spec}` expressions. -/
private partial def readFStringBody (quote : Char) (triple : Bool) (raw : Bool)
    (parts : Array FStringPart) (litAcc : String) : LexerM (Array FStringPart) := do
  match ← LexerM.peekChar with
  | none =>
    let pos ← LexerM.currentPos
    throw (LexError.unterminatedString pos)
  | some c =>
    if c == quote then
      if triple then
        match ← LexerM.peekAhead 1 with
        | some c2 =>
          if c2 == quote then
            match ← LexerM.peekAhead 2 with
            | some c3 =>
              if c3 == quote then
                LexerM.advance; LexerM.advance; LexerM.advance
                let parts := if litAcc.isEmpty then parts else parts.push (.literal litAcc)
                return parts
              else
                LexerM.advance
                readFStringBody quote triple raw parts (litAcc.push c)
            | none =>
              LexerM.advance
              readFStringBody quote triple raw parts (litAcc.push c)
          else
            LexerM.advance
            readFStringBody quote triple raw parts (litAcc.push c)
        | none =>
          LexerM.advance
          readFStringBody quote triple raw parts (litAcc.push c)
      else
        LexerM.advance  -- consume closing quote
        let parts := if litAcc.isEmpty then parts else parts.push (.literal litAcc)
        return parts
    else if c == '{' then
      -- Check for {{ (escaped brace → literal {)
      match ← LexerM.peekAhead 1 with
      | some '{' =>
        LexerM.advance; LexerM.advance
        readFStringBody quote triple raw parts (litAcc.push '{')
      | _ =>
        LexerM.advance  -- consume {
        -- Flush any accumulated literal text
        let parts := if litAcc.isEmpty then parts else parts.push (.literal litAcc)
        -- Read expression
        let parts := parts ++ (← readFStringExpr raw 0 "")
        readFStringBody quote triple raw parts ""
    else if c == '}' then
      -- Check for }} (escaped brace → literal })
      match ← LexerM.peekAhead 1 with
      | some '}' =>
        LexerM.advance; LexerM.advance
        readFStringBody quote triple raw parts (litAcc.push '}')
      | _ =>
        LexerM.advance
        readFStringBody quote triple raw parts (litAcc.push '}')
    else if c == '\\' then
      LexerM.advance
      if raw then
        readFStringBody quote triple raw parts (litAcc.push c)
      else
        readFStringBody quote triple raw parts (litAcc ++ (← processEscape))
    else if c == '\n' && !triple then
      let pos ← LexerM.currentPos
      throw (LexError.unterminatedString pos)
    else
      LexerM.advance
      readFStringBody quote triple raw parts (litAcc.push c)

/-- Lex a string or bytes literal. Called when current position is at a string prefix
    character or quote character. -/
partial def lexString (start : SourcePos) : LexerM Token := do
  -- Read prefix
  let pfx ← readStringPrefix
  -- Read opening quote
  match ← LexerM.nextChar with
  | some q =>
    if q != '\'' && q != '"' then
      let pos ← LexerM.currentPos
      throw (LexError.unexpectedChar q pos)
    -- Check for triple quote
    let triple ← do
      match ← LexerM.peekChar with
      | some c =>
        if c == q then
          match ← LexerM.peekAhead 1 with
          | some c2 =>
            if c2 == q then
              LexerM.advance; LexerM.advance
              pure true
            else pure false
          | none => pure false
        else pure false
      | none => pure false
    -- F-strings: read body and produce fstringToken
    if pfx.fstr then
      let parts ← readFStringBody q triple pfx.raw #[] ""
      mkToken (.fstringToken parts) start
    -- Bytes strings
    else if pfx.bytes then
      let body ← readBytesBody q triple pfx.raw ByteArray.empty
      mkToken (.bytes body) start
    -- Regular strings
    else
      let body ← readStringBody q triple pfx.raw ""
      mkToken (.string body) start
  | none =>
    let pos ← LexerM.currentPos
    throw (LexError.unexpectedEOF pos)

end LeanPython.Lexer
