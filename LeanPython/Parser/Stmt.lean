import LeanPython.Parser.Expr
import LeanPython.AST.Types

set_option autoImplicit false

namespace LeanPython.Parser

open LeanPython.Lexer (SourceSpan Token TokenKind Keyword Operator Delimiter)
open LeanPython.AST (Expr Stmt Alias WithItem ExceptHandler FunctionDef ClassDef
                  Module BinOp Arguments Arg CallKeyword MatchPattern MatchCase)

mutual

/-- Attach decorators to a function or class def. -/
partial def attachDecorators (stmt : Stmt) (decorators : List Expr) : Stmt :=
  match stmt with
  | .functionDef (.mk n a b _ r s) => .functionDef (.mk n a b decorators r s)
  | .asyncFunctionDef (.mk n a b _ r s) => .asyncFunctionDef (.mk n a b decorators r s)
  | .classDef (.mk n bs kw b _ s) => .classDef (.mk n bs kw b decorators s)
  | other => other

/-- Parse function parameters between parentheses. -/
partial def parseFuncParams : ParserM Arguments := do
  discard (expectDelimiter .lpar)
  let a ← parseParams true (isDelimiter .rpar)
  discard (expectDelimiter .rpar)
  return a

/-- Parse optional PEP 695 type parameters into assignments creating them, e.g.
`[T: int, *Ts, **P]` becomes `T = __typeparam__("T")` and so on. -/
partial def parseTypeParams : ParserM (List String × List Stmt) := do
  if !(← isDelimiter .lsqb) then return ([], [])
  discard advance
  let mut names : List String := []
  let mut out : List Stmt := []
  while !(← isDelimiter .rsqb) do
    let start ← currentSpan
    let one ← isOperator .star
    let two ← isOperator .doubleStar
    let kind : Int := if one then 1 else if two then 2 else 0
    if kind > 0 then discard advance
    let (n, sp) ← parseName
    if ← isDelimiter .colon then
      discard advance
      discard parseExpression
    if ← isOperator .equal then
      discard advance
      discard parseExpression
    names := names ++ [n]
    out := out ++ [.assign [.name n sp] (.call (.name "__typeparam__" sp)
      [.constant (.string n) sp, .constant (.int kind) sp] [] sp) (← spanFrom start)]
    if ← isDelimiter .comma then discard advance else break
  discard (expectDelimiter .rsqb)
  return (names, out)

/-- Parse a dotted name like `a.b.c`. -/
partial def parseDottedName : ParserM String := do
  let (first, _) ← parseName
  let mut result := first
  while (← isDelimiter .dot) do
    discard advance
    let (next, _) ← parseName
    result := result ++ "." ++ next
  return result

/-- Parse `name [as alias]` for imports. -/
partial def parseImportAlias : ParserM Alias := do
  let start ← currentSpan
  let name ← parseDottedName
  let asName ← if ← isKeyword .as_ then do
                  discard advance
                  let (n, _) ← parseName
                  pure (some n)
                else pure none
  return { name := name, asName := asName, span := ← spanFrom start }

/-- Parse `name [as alias]` for `from ... import name`. -/
partial def parseFromImportAlias : ParserM Alias := do
  let start ← currentSpan
  let (name, _) ← parseName
  let asName ← if ← isKeyword .as_ then do
                  discard advance
                  let (n, _) ← parseName
                  pure (some n)
                else pure none
  return { name := name, asName := asName, span := ← spanFrom start }

-- ## Block parsing

/-- Parse an indented block: NEWLINE INDENT stmt+ DEDENT. -/
partial def parseBlock : ParserM (List Stmt) := do
  -- Check for inline body (e.g., `def foo(): pass` or `def foo(): ...`)
  match ← peekKind with
  | some .newline =>
    discard expectNewline
    discard expectIndent
    let stmts ← parseStatements
    discard expectDedent
    return stmts
  | _ =>
    -- Inline body: parse simple statements on the same line
    let stmts ← parseSimpleStmts
    return stmts

/-- Parse one or more statements (until DEDENT or ENDMARKER). -/
partial def parseStatements : ParserM (List Stmt) := do
  let mut stmts : List Stmt := []
  while true do
    match ← peekKind with
    | some .dedent | some .endmarker | none => break
    | some .newline => discard advance
    | _ =>
      let newStmts ← parseStmtLine
      stmts := stmts ++ newStmts
  return stmts

/-- Parse a single line of statements (simple_stmts or compound_stmt). -/
partial def parseStmtLine : ParserM (List Stmt) := do
  match ← peekKind with
  | some (.keyword .if_)       => return [← parseIf]
  | some (.keyword .while_)    => return [← parseWhile]
  | some (.keyword .for_)      => return [← parseFor]
  | some (.keyword .try_)      => return [← parseTry]
  | some (.keyword .with_)     => return [← parseWith]
  | some (.keyword .def_)      => parseFunctionDef false
  | some (.keyword .class_)    => parseClassDef false
  | some (.keyword .async)     => parseAsync
  | some (.operator .at)       => parseDecorated
  | some (.name "match") =>
    match ← attempt parseMatchHeader with
    | some (start, subject) => return [← parseMatchBody start subject]
    | none => parseSimpleStmts
  | some (.name "type") =>
    match ← attempt parseTypeAliasStmt with
    | some s => return s
    | none => parseSimpleStmts
  | _ => parseSimpleStmts

/-- Parse simple statements on one line, separated by `;`. -/
partial def parseSimpleStmts : ParserM (List Stmt) := do
  let first ← parseSimpleStmt
  let mut stmts := [first]
  while (← isDelimiter .semi) do
    discard advance
    if (← isNewline) || (← isEndmarker) then break
    stmts := stmts ++ [← parseSimpleStmt]
  if ← isNewline then discard advance
  else match ← peek with
    | none => pure ()
    | some t => match t.kind with
      | .endmarker | .dedent => pure ()
      | k => throw (.unexpectedToken k t.span.start "invalid syntax")
  return stmts

-- ## Simple statements

/-- Parse a single simple statement. -/
partial def parseSimpleStmt : ParserM Stmt := do
  let start ← currentSpan
  match ← peekKind with
  | some (.keyword .return_) => parseReturn
  | some (.keyword .pass_)   => discard advance; return .pass_ (← spanFrom start)
  | some (.keyword .break_)  => discard advance; return .break_ (← spanFrom start)
  | some (.keyword .continue_) => discard advance; return .continue_ (← spanFrom start)
  | some (.keyword .raise)   => parseRaise
  | some (.keyword .assert_) => parseAssert
  | some (.keyword .global)  => parseGlobal
  | some (.keyword .nonlocal) => parseNonlocal
  | some (.keyword .del)     => parseDel
  | some (.keyword .import_) => parseImport
  | some (.keyword .from_)   => parseFromImport
  | _ => parseExprOrAssign

/-- Parse `return [expr]`. -/
partial def parseReturn : ParserM Stmt := do
  let start ← currentSpan
  discard advance
  if (← isNewline) || (← isEndmarker) || (← isDelimiter .semi) then
    return .return_ none (← spanFrom start)
  let e ← parseExpressionList
  return .return_ (some e) (← spanFrom start)

/-- Parse `raise [expr [from expr]]`. -/
partial def parseRaise : ParserM Stmt := do
  let start ← currentSpan
  discard advance
  if (← isNewline) || (← isEndmarker) || (← isDelimiter .semi) then
    return .raise_ none none (← spanFrom start)
  let e ← parseExpression
  let cause ← if ← isKeyword .from_ then do
                 discard advance
                 some <$> parseExpression
               else pure none
  return .raise_ (some e) cause (← spanFrom start)

/-- Parse `assert expr [, msg]`. -/
partial def parseAssert : ParserM Stmt := do
  let start ← currentSpan
  discard advance
  let test ← parseExpression
  let msg ← if ← isDelimiter .comma then do
               discard advance
               some <$> parseExpression
             else pure none
  return .assert_ test msg (← spanFrom start)

/-- Parse `global name, name, ...`. -/
partial def parseGlobal : ParserM Stmt := do
  let start ← currentSpan
  discard advance
  let names ← sepBy1 (do let (n, _) ← parseName; return n) (discard (expectDelimiter .comma))
  return .global_ names (← spanFrom start)

/-- Parse `nonlocal name, name, ...`. -/
partial def parseNonlocal : ParserM Stmt := do
  let start ← currentSpan
  discard advance
  let names ← sepBy1 (do let (n, _) ← parseName; return n) (discard (expectDelimiter .comma))
  return .nonlocal_ names (← spanFrom start)

/-- Parse `del target, target, ...`. -/
partial def parseDel : ParserM Stmt := do
  let start ← currentSpan
  discard advance
  let targets ← sepBy1 parsePrimary (discard (expectDelimiter .comma))
  return .delete targets (← spanFrom start)

/-- Parse `import module [as alias], ...`. -/
partial def parseImport : ParserM Stmt := do
  let start ← currentSpan
  discard advance
  let aliases ← sepBy1 parseImportAlias (discard (expectDelimiter .comma))
  return .import_ aliases (← spanFrom start)

/-- Parse `from [.]* module import name [as alias], ...`. -/
partial def parseFromImport : ParserM Stmt := do
  let start ← currentSpan
  discard advance
  let mut level : Nat := 0
  while (← isDelimiter .dot) || (← isDelimiter .ellipsis) do
    match ← peekKind with
    | some (.delimiter .ellipsis) => discard advance; level := level + 3
    | some (.delimiter .dot) => discard advance; level := level + 1
    | _ => break
  let modName ← if ← isKeyword .import_ then pure none
                 else some <$> parseDottedName
  discard (expectKeyword .import_)
  if ← isOperator .star then
    discard advance
    let aliases := [{ name := "*", asName := none, span := ← spanFrom start : Alias }]
    let lvl := if level > 0 then some level else none
    return .importFrom modName aliases lvl (← spanFrom start)
  let hasParen ← if ← isDelimiter .lpar then do discard advance; pure true else pure false
  -- Parse comma-separated import aliases; trailing comma is allowed inside parens
  let first ← parseFromImportAlias
  let mut aliases := [first]
  while true do
    match ← attempt (discard (expectDelimiter .comma)) with
    | none => break
    | some _ =>
      -- After comma, try to parse another alias; if it fails (trailing comma), stop
      if hasParen then
        match ← attempt parseFromImportAlias with
        | some a => aliases := aliases ++ [a]
        | none => break
      else
        aliases := aliases ++ [← parseFromImportAlias]
  if hasParen then
    discard (expectDelimiter .rpar)
  let lvl := if level > 0 then some level else none
  return .importFrom modName aliases lvl (← spanFrom start)

/-- Parse expression statement, or assignment/augmented assignment. -/
partial def parseExprOrAssign : ParserM Stmt := do
  let start ← currentSpan
  let lhs ← parseExpressionList
  if let some op ← tryAugAssignOp then
    let rhs ← parseExpressionList
    return .augAssign lhs op rhs (← spanFrom start)
  if ← isDelimiter .colon then
    discard advance
    let ann ← parseExpression
    let val ← if ← isOperator .equal then do
                 discard advance
                 some <$> parseExpressionList
               else pure none
    return .annAssign lhs ann val true (← spanFrom start)
  let mut targets : List Expr := []
  let mut last := lhs
  while (← isOperator .equal) do
    discard advance
    targets := targets ++ [last]
    last ← parseExpressionList
  if targets.isEmpty then return .expr last (← spanFrom start)
  return .assign targets last (← spanFrom start)

-- ## Compound statements

/-- Parse `if expr: block [elif expr: block]* [else: block]`. -/
partial def parseIf : ParserM Stmt := do
  let start ← currentSpan
  discard (expectKeyword .if_)
  let test ← parseExpression
  discard (expectDelimiter .colon)
  let body ← parseBlock
  let mut orelse : List Stmt := []
  if ← isKeyword .elif then
    orelse := [← parseElif]
  else if ← isKeyword .else_ then
    discard advance
    discard (expectDelimiter .colon)
    orelse ← parseBlock
  return .if_ test body orelse (← spanFrom start)

/-- Parse `elif expr: block [elif ...]* [else: block]` as nested if. -/
partial def parseElif : ParserM Stmt := do
  let start ← currentSpan
  discard (expectKeyword .elif)
  let test ← parseExpression
  discard (expectDelimiter .colon)
  let body ← parseBlock
  let mut orelse : List Stmt := []
  if ← isKeyword .elif then
    orelse := [← parseElif]
  else if ← isKeyword .else_ then
    discard advance
    discard (expectDelimiter .colon)
    orelse ← parseBlock
  return .if_ test body orelse (← spanFrom start)

/-- Parse `while expr: block [else: block]`. -/
partial def parseWhile : ParserM Stmt := do
  let start ← currentSpan
  discard (expectKeyword .while_)
  let test ← parseExpression
  discard (expectDelimiter .colon)
  let body ← parseBlock
  let orelse ← if ← isKeyword .else_ then do
                  discard advance
                  discard (expectDelimiter .colon)
                  parseBlock
                else pure []
  return .while_ test body orelse (← spanFrom start)

/-- Parse `for target in expr: block [else: block]`. -/
partial def parseFor : ParserM Stmt := do
  let start ← currentSpan
  discard (expectKeyword .for_)
  let target ← parseTargetList
  discard (expectKeyword .in_)
  let iter ← parseExpressionList
  discard (expectDelimiter .colon)
  let body ← parseBlock
  let orelse ← if ← isKeyword .else_ then do
                  discard advance
                  discard (expectDelimiter .colon)
                  parseBlock
                else pure []
  return .for_ target iter body orelse (← spanFrom start)

/-- Parse `with item, item, ...: block`. -/
partial def parseWith : ParserM Stmt := do
  let start ← currentSpan
  discard (expectKeyword .with_)
  let items ← parseWithItems
  let body ← parseBlock
  return .with_ items body (← spanFrom start)

/-- Parse with items through the colon, allowing a parenthesized list. -/
partial def parseWithItems : ParserM (List WithItem) := do
  let paren ← attempt do
    discard (expectDelimiter .lpar)
    let mut items := [← parseWithItem]
    while (← isDelimiter .comma) do
      discard advance
      if ← isDelimiter .rpar then break
      items := items ++ [← parseWithItem]
    discard (expectDelimiter .rpar)
    discard (expectDelimiter .colon)
    return items
  if let some items := paren then return items
  let items ← sepBy1 parseWithItem (discard (expectDelimiter .comma))
  discard (expectDelimiter .colon)
  return items

/-- Parse a single with item: `expr [as target]`. -/
partial def parseWithItem : ParserM WithItem := do
  let ctx ← parseExpression
  let vars ← if ← isKeyword .as_ then do
                discard advance
                some <$> parseStarTarget
              else pure none
  return { contextExpr := ctx, optionalVars := vars }

/-- Parse `try: block except ...: block [else: block] [finally: block]`. -/
partial def parseTry : ParserM Stmt := do
  let start ← currentSpan
  discard (expectKeyword .try_)
  discard (expectDelimiter .colon)
  let body ← parseBlock
  let mut handlers : List ExceptHandler := []
  let st ← get
  let starred : Bool := match st.tokens[st.pos + 1]? with
    | some t => t.kind == .operator .star
    | none => false
  while (← isKeyword .except_) do
    handlers := handlers ++ [← parseExceptHandler]
  let orelse ← if ← isKeyword .else_ then do
                  discard advance
                  discard (expectDelimiter .colon)
                  parseBlock
                else pure []
  let finally_ ← if ← isKeyword .finally_ then do
                    discard advance
                    discard (expectDelimiter .colon)
                    parseBlock
                  else pure []
  if starred == true then return .tryStar_ body handlers orelse finally_ (← spanFrom start)
  return .try_ body handlers orelse finally_ (← spanFrom start)

/-- Parse `except [Type [as name]]: block`. -/
partial def parseExceptHandler : ParserM ExceptHandler := do
  let start ← currentSpan
  discard (expectKeyword .except_)
  if ← isDelimiter .colon then
    discard advance
    let body ← parseBlock
    return ExceptHandler.mk none none body (← spanFrom start)
  if ← isOperator .star then discard advance
  let excType ← parseExpression
  let name ← if ← isKeyword .as_ then do
                discard advance
                let (n, _) ← parseName
                pure (some n)
              else pure none
  discard (expectDelimiter .colon)
  let body ← parseBlock
  return ExceptHandler.mk (some excType) name body (← spanFrom start)

/-- Parse function definition: `def name(params) [-> type]: block`. -/
partial def parseFunctionDef (isAsync : Bool) : ParserM (List Stmt) := do
  let start ← currentSpan
  discard (expectKeyword .def_)
  let (name, _) ← parseName
  let (_, tps) ← parseTypeParams
  let args ← parseFuncParams
  let returns ← if ← isOperator .rarrow then do
                   discard advance
                   some <$> parseExpression
                 else pure none
  discard (expectDelimiter .colon)
  let body ← parseBlock
  let fd := FunctionDef.mk name args body [] returns (← spanFrom start)
  return tps ++ [if isAsync then .asyncFunctionDef fd else .functionDef fd]

/-- Parse class definition: `class Name[(bases)]: block`. -/
partial def parseClassDef (_isAsync : Bool) : ParserM (List Stmt) := do
  let start ← currentSpan
  discard (expectKeyword .class_)
  let (name, _) ← parseName
  let (tpNames, tps) ← parseTypeParams
  let mut bases : List Expr := []
  let mut keywords : List CallKeyword := []
  if ← isDelimiter .lpar then
    discard advance
    if !(← isDelimiter .rpar) then
      let (b, kw) ← parseArgList
      bases := b
      keywords := kw
    discard (expectDelimiter .rpar)
  discard (expectDelimiter .colon)
  let body ← parseBlock
  let sp ← spanFrom start
  if !tpNames.isEmpty then
    bases := bases ++ [.call (.name "__generic__" sp) (tpNames.map fun n => .name n sp) [] sp]
  return tps ++ [.classDef (ClassDef.mk name bases keywords body [] sp)]

/-- Parse `async def/for/with`. -/
partial def parseAsync : ParserM (List Stmt) := do
  discard (expectKeyword .async)
  match ← peekKind with
  | some (.keyword .def_) => parseFunctionDef true
  | some (.keyword .for_) =>
    let start ← currentSpan
    discard (expectKeyword .for_)
    let target ← parseTargetList
    discard (expectKeyword .in_)
    let iter ← parseExpressionList
    discard (expectDelimiter .colon)
    let body ← parseBlock
    let orelse ← if ← isKeyword .else_ then do
                    discard advance; discard (expectDelimiter .colon); parseBlock
                  else pure []
    return [.asyncFor target iter body orelse (← spanFrom start)]
  | some (.keyword .with_) =>
    let start ← currentSpan
    discard (expectKeyword .with_)
    let items ← parseWithItems
    let body ← parseBlock
    return [.asyncWith items body (← spanFrom start)]
  | _ =>
    let tok ← match ← peek with
      | some t => pure t
      | none   => throw (.unexpectedEOF "expected def/for/with after async")
    throw (.expectedToken "def/for/with after async" tok.kind tok.span.start)

/-- Parse `@decorator` before def/class. -/
partial def parseDecorated : ParserM (List Stmt) := do
  let mut decorators : List Expr := []
  while (← isOperator .at) do
    discard advance
    decorators := decorators ++ [← parseExpression]
    discard expectNewline
  match ← peekKind with
  | some (.keyword .def_) =>
    let stmt ← parseFunctionDef false
    return stmt.map (attachDecorators · decorators)
  | some (.keyword .class_) =>
    let stmt ← parseClassDef false
    return stmt.map (attachDecorators · decorators)
  | some (.keyword .async) =>
    discard advance
    let stmt ← parseFunctionDef true
    return stmt.map (attachDecorators · decorators)
  | _ =>
    let tok ← match ← peek with
      | some t => pure t
      | none   => throw (.unexpectedEOF "expected def or class after decorator")
    throw (.expectedToken "def or class" tok.kind tok.span.start)

-- ## Match/case (structural pattern matching)

/-- Parse a top-level case pattern, where a bare comma makes a sequence. -/
partial def parseCasePattern : ParserM MatchPattern := do
  let first ← parseMatchPattern
  if !(← isDelimiter .comma) then
    return match first with
      | .matchStar _ => .matchSequence [first]
      | p => p
  let mut items := [first]
  while (← isDelimiter .comma) do
    discard advance
    if (← isDelimiter .colon) || (← isKeyword .if_) then break
    items := items ++ [← parseMatchPattern]
  return .matchSequence items

/-- Parse `pattern | pattern ... [as name]`, or `*name`. -/
partial def parseMatchPattern : ParserM MatchPattern := do
  if ← isOperator .star then
    discard advance
    let (n, _) ← parseName
    return .matchStar (if n == "_" then none else some n)
  let first ← parseClosedPattern
  let mut alts := [first]
  while (← isOperator .vbar) do
    discard advance
    alts := alts ++ [← parseClosedPattern]
  let p := if alts.length == 1 then first else .matchOr alts
  if ← isKeyword .as_ then
    discard advance
    let (n, _) ← parseName
    return .matchCapture n (some p)
  return p

/-- Parse comma-separated patterns up to a closing delimiter, which is consumed.
Also tells whether a comma was seen. -/
partial def parsePatternSeq (close : Delimiter) : ParserM (List MatchPattern × Bool) := do
  let mut items : List MatchPattern := []
  let mut comma := false
  while !(← isDelimiter close) do
    items := items ++ [← parseMatchPattern]
    if ← isDelimiter .comma then discard advance; comma := true else break
  discard (expectDelimiter close)
  return (items, comma)

/-- Parse a pattern without `|` or `as`. -/
partial def parseClosedPattern : ParserM MatchPattern := do
  let start ← currentSpan
  match ← peekKind with
  | some (.name "_") => discard advance; return .matchWildcard
  | some (.name n) =>
    discard advance
    let mut expr := Expr.name n start
    let mut dotted := false
    while (← isDelimiter .dot) do
      discard advance
      dotted := true
      let (attr, _) ← parseName
      expr := Expr.attribute expr attr (← spanFrom start)
    if ← isDelimiter .lpar then
      discard advance
      let mut pos : List MatchPattern := []
      let mut kwNames : List String := []
      let mut kwPats : List MatchPattern := []
      while !(← isDelimiter .rpar) do
        let kw ← attempt do
          let (k, _) ← parseName
          discard (expectOperator .equal)
          return k
        let pat ← parseMatchPattern
        match kw with
        | some k => kwNames := kwNames ++ [k]; kwPats := kwPats ++ [pat]
        | none => pos := pos ++ [pat]
        if ← isDelimiter .comma then discard advance else break
      discard (expectDelimiter .rpar)
      return .matchClass expr pos kwNames kwPats
    return if dotted then .matchValue expr else .matchCapture n none
  | some (.delimiter .lsqb) =>
    discard advance
    return .matchSequence (← parsePatternSeq .rsqb).1
  | some (.delimiter .lpar) =>
    discard advance
    match ← parsePatternSeq .rpar with
    | ([p], false) => return p
    | (ps, _) => return .matchSequence ps
  | some (.delimiter .lbrace) =>
    discard advance
    let mut keys : List Expr := []
    let mut pats : List MatchPattern := []
    let mut rest : Option String := none
    while !(← isDelimiter .rbrace) do
      if ← isOperator .doubleStar then
        discard advance
        rest := some (← parseName).1
      else
        keys := keys ++ [← parseSum]
        discard (expectDelimiter .colon)
        pats := pats ++ [← parseMatchPattern]
      if ← isDelimiter .comma then discard advance else break
    discard (expectDelimiter .rbrace)
    return .matchMapping keys pats rest
  | _ => return .matchValue (← parseSum)

/-- Parse a single `case pattern [if guard]: block`. -/
partial def parseCaseClause : ParserM MatchCase := do
  let start ← currentSpan
  -- Expect the soft keyword `case`
  match ← peekKind with
  | some (.name "case") => discard advance
  | _ =>
    let tok ← match ← peek with
      | some t => pure t
      | none => throw (.unexpectedEOF "expected 'case'")
    throw (.expectedToken "'case'" tok.kind tok.span.start)
  let pat ← parseCasePattern
  let guard ← if ← isKeyword .if_ then do
                 discard advance
                 some <$> parseExpression
               else pure none
  discard (expectDelimiter .colon)
  let body ← parseBlock
  return MatchCase.mk pat guard body (← spanFrom start)

/-- Parse `type <name> = <expr>` (PEP 695 type alias, soft keyword). -/
partial def parseTypeAliasStmt : ParserM (List Stmt) := do
  let start ← currentSpan
  discard advance  -- consume soft keyword "type"
  let (name, _) ← parseName
  let (_, tps) ← parseTypeParams
  discard (expectOperator .equal)
  let value ← parseExpression
  return tps ++ [.typeAlias name value (← spanFrom start)]

/-- Parse `match subject: NEWLINE INDENT`; failure means `match` is an ordinary name. -/
partial def parseMatchHeader : ParserM (SourceSpan × Expr) := do
  let start ← currentSpan
  -- Consume the soft keyword `match` (already verified as .name "match" by caller)
  discard advance
  let subject ← parseExpressionList
  discard (expectDelimiter .colon)
  discard expectNewline
  discard expectIndent
  return (start, subject)

/-- Parse `case+ DEDENT`. -/
partial def parseMatchBody (start : SourceSpan) (subject : Expr) : ParserM Stmt := do
  let mut cases : List MatchCase := []
  while true do
    match ← peekKind with
    | some (.name "case") => cases := cases ++ [← parseCaseClause]
    | some .newline => discard advance
    | _ => break
  discard expectDedent
  return .match_ subject cases (← spanFrom start)

/-- Parse a module: statements until ENDMARKER. -/
partial def parseModule : ParserM Module := do
  let stmts ← parseStatements
  while (← isNewline) do discard advance
  return .module stmts

end -- mutual

end LeanPython.Parser
