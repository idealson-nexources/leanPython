/- Finds the message for a syntax error by running CPython's PEG grammar (`python.gram`,
   reduced to what error reporting needs) twice, the second time with its `invalid_` rules. -/
import LeanPython.VM.Parse
import Std.Data.HashMap
set_option autoImplicit false

namespace LeanPython.VM.Syn.Gram

inductive It where
  | op (s : String)
  | soft (s : String)
  | term (s : String)
  | rule (i : Nat)
  | grp (alts : Array (Array (Char × It) × String))
  | opt (i : It)
  | many (atLeast : Nat) (sep : Option It) (i : It)
  | look (pos : Bool) (i : It)
  | cut
  | force (txt : String) (i : It)
  deriving Inhabited
abbrev Alts := Array (Array (Char × It) × String)

structure Rules where
  names : Array String := #[]
  alts : Array Alts := #[]
  index : Std.HashMap String Nat := {}

-- ============================================================
-- Reading the grammar text
-- ============================================================

abbrev G := ReaderT (Std.HashMap String Nat) (StateM (List Char))

def ws : G Unit := modify (·.dropWhile Char.isWhitespace)
def peek : G Char := return (← get).headD '\x00'
def skip (n : Nat) : G Unit := modify (·.drop n)
def word (p : Char → Bool) : G String := do
  let (w, r) := (← get).span p
  set r
  return String.ofList w
def isWord (c : Char) : Bool := c.isAlphanum || c == '_'

mutual
partial def gAlts (stop : Char) : G Alts := do
  let mut out := #[]
  ws
  if (← peek) == '|' then skip 1
  repeat do
    out := out.push (← gAlt)
    ws
    if (← peek) == '|' then skip 1 else break
  if stop != '\x00' then skip 1
  return out
partial def gAlt : G (Array (Char × It) × String) := do
  let mut its := #[]
  repeat do
    ws
    let c ← peek
    if c == '|' || c == ')' || c == ']' || c == '\x00' then return (its, "")
    if c == '{' then
      skip 1
      let mut act := ""
      let mut q := false
      repeat do
        let c ← peek
        if c == '\x00' || (c == '}' && !q) then break
        skip 1
        if c == '\\' then act := act.push (← peek); skip 1
        else
          if c == '"' then q := !q
          act := act.push c
      skip 1
      return (its, act)
    -- a variable
    let s ← get
    let w ← word isWord
    let mut v := ' '
    if !w.isEmpty && (← peek) == '=' then skip 1; v := (if w.length == 1 then w.front else ' ') else set s
    its := its.push (v, ← gItem)
  return (its, "")
partial def gItem : G It := do
  let c ← peek
  if c == '!' then skip 1; ws; return .look false (← gItem)
  if c == '~' then skip 1; return .cut
  if c == '&' then
    skip 1
    if (← peek) == '&' then
      skip 1
      let i ← gItem
      return .force (match i with | .op s => s!"'{s}'" | _ => "") i
    ws
    return .look true (← gItem)
  let a ← gAtom
  let c ← peek
  if c == '?' then skip 1; return .opt a
  if c == '*' then skip 1; return .many 0 none a
  if c == '+' then skip 1; return .many 1 none a
  if c == '.' then
    skip 1
    let b ← gAtom
    skip 1
    return .many 1 (some a) b
  return a
partial def gAtom : G It := do
  let c ← peek
  if c == '\'' || c == '"' then
    skip 1
    let w ← word (· != c)
    skip 1
    return if c == '\'' then .op w else .soft w
  if c == '(' then skip 1; return .grp (← gAlts ')')
  if c == '[' then skip 1; return .opt (.grp (← gAlts ']'))
  let w ← word isWord
  if w.isEmpty then skip 1
  let ix ← read
  return match w with
  | "ASYNC" => .op "async"
  | "AWAIT" => .op "await"
  | _ => match ix[w]? with | some i => .rule i | none => .term w
end

def text : String := include_str "python.gram"

def readRules (t : String) : Rules := Id.run do
  let mut heads : Array (String × String) := #[]
  for l in t.splitOn "\n" do
    if l.isEmpty then continue
    if l.startsWith " " then
      let (n, b) := heads.back!
      heads := heads.pop.push (n, b ++ l)
    else
      let n := (l.takeWhile (· != ':')).toString
      heads := heads.push (n, (l.drop (n.length + 1)).toString)
  let index := heads.zipIdx.foldl (fun m ((n, _), i) => m.insert n i) ({} : Std.HashMap String Nat)
  return ⟨heads.map (·.1), heads.map fun (_, b) => ((gAlts '\x00').run index).run' b.toList, index⟩

initialize cache : IO.Ref (Option Rules) ← IO.mkRef none
def rules : BaseIO Rules := do
  match ← cache.get with
  | some r => return r
  | none =>
    let r := readRules text
    cache.set (some r)
    return r

-- ============================================================
-- Running it
-- ============================================================

/-- A match: constructor name (or empty), token range, parts. -/
inductive Node where
  | mk (kind : String) (a b : Nat) (kids : Array Node)
instance : Inhabited Node := ⟨.mk "" 0 0 #[]⟩
def Node.kind : Node → String | .mk k _ _ _ => k
def Node.a : Node → Nat | .mk _ a _ _ => a
def Node.b : Node → Nat | .mk _ _ b _ => b
def Node.kids : Node → Array Node | .mk _ _ _ k => k

structure Env where
  rules : Rules
  toks : Array Tok
  /-- Bracket depth after each token. -/
  levels : Array Nat
  second : Bool

structure St where
  mark : Nat := 0
  fill : Nat := 0
  depth : Nat := 0
  inv : Bool := false
  /-- The last f-string that the rules went into: the number of its token, plus one. -/
  into : Nat := 0
  /-- The strings that were taken by rules that tell of their escapes: not those of the second pass, except under `expression_without_invalid`. -/
  strs : List Sp := []
  /-- How deep CPython's parser would be, at most, if it ran again the rule that is running: what it keeps (`kept`) is not run twice. -/
  again : Nat := 0
  /-- For each rule and place: what was found, and how many functions run at once when CPython asks again. -/
  memo : Std.HashMap (Nat × Nat) (Option (Node × Nat) × Nat) := {}

/-- Why a run stopped: an error, or a failure inside an f-string at a position. -/
inductive Stop where
  | err (e : Err)
  | tokErr (e : Err)
  | inner (t : Tok)
abbrev R := ReaderT Env (EStateM Stop St)

/-- How deep the rules may call each other, as in CPython. -/
def most : Nat := 6000

def isUnclosed (e : Err) : Bool := e.msg.endsWith "was never closed"
/-- Tokenizer failures that are only reported when parsing reaches them. -/
def isQuiet (e : Err) : Bool := ["unexpected ", "IndentationError: ", "TabError: "].any (e.msg.startsWith ·)

/-- Token at the mark, counting it as read. -/
def cur : R Tok := do
  let s ← get
  let t := ((← read).toks[s.mark]?).getD (.eof, {})
  if s.mark ≥ s.fill then
    set { s with fill := s.mark + 1 }
    if let .bad e := t.1 then throw (.tokErr e)
  return t
def lastTok : R Tok := do
  let s ← get
  return ((← read).toks[s.fill - 1]?).getD (.eof, {})
def spOf (n : Node) : R Sp := do
  let t := (← read).toks
  return ((t[n.a]?.getD default).2).to ((t[n.b - 1]?.getD default).2)

def exprKinds : List (String × String) := [("Attribute", "attribute"), ("Subscript", "subscript"), ("Starred", "starred"), ("Name", "name"),
  ("List", "list"), ("Tuple", "tuple"), ("Lambda", "lambda"), ("Call", "function call"), ("BoolOp", "expression"), ("BinOp", "expression"),
  ("UnaryOp", "expression"), ("GeneratorExp", "generator expression"), ("Yield", "yield expression"), ("YieldFrom", "yield expression"),
  ("Await", "await expression"), ("ListComp", "list comprehension"), ("SetComp", "set comprehension"), ("DictComp", "dict comprehension"),
  ("Dict", "dict literal"), ("Set", "set display"), ("JoinedStr", "f-string expression"), ("Constant", "literal"), ("Compare", "comparison"),
  ("IfExp", "conditional expression"), ("NamedExpr", "named expression")]

/-- The node carrying the expression: unwrap nameless single-part nodes. -/
partial def core (n : Node) : Node := if n.kind == "" && n.kids.size == 1 then core n.kids[0]! else n
/-- Outermost expressions inside `n`. -/
partial def parts (n : Node) (top : Bool := true) : Array Node :=
  if !top && n.kind != "" then #[n] else n.kids.foldl (fun a k => a ++ parts k false) #[]

def exprName (n : Node) : R String := do
  let n := core n
  if n.kind == "Constant" then
    match ((← read).toks[n.a]!).1 with
    | .op "None" => return "None" | .op "True" => return "True" | .op "False" => return "False" | .op "..." => return "ellipsis"
    | _ => return "literal"
  return (exprKinds.lookup n.kind).getD "expression"

partial def invalidTarget (n : Node) (mode : String) : R (Option Node) := do
  let n := core n
  match n.kind with
  | "Name" | "Subscript" | "Attribute" => return none
  | "List" | "Tuple" =>
    for k in parts n do if let some r ← invalidTarget k mode then return some r
    return none
  | "Starred" => if mode == "DEL" then return some n else match (parts n)[0]? with | some k => invalidTarget k mode | none => return none
  | "Compare" =>
    if mode != "FOR" then return some n
    -- only a leading `in` can belong to the `for`
    let ks := parts n
    match ks[0]? with
    | some l =>
      let toks := (← read).toks
      let mut i := l.b
      while (toks[i]?.getD default).1 matches .op ")" do i := i + 1
      if (toks[i]?.getD default).1 matches .op "in" then invalidTarget l mode else return none
    | none => return none
  | _ => return some n

def tokText (t : Tk) : String := match t with | .name n => n | .op s => s | _ => ""

/-- Run the action of an `invalid_` alternative; may return without raising. -/
def raise (act : String) (vars : Array (Char × Node)) : R Unit := do
  let ps := act.splitOn "\""
  let head := (ps.headD "").splitOn " " |>.filter (· != "")
  let msg := ((act.drop ((ps.headD "").length + 1)).dropEnd 1).toString
  let var (i : Nat) : Node := match head[i]? with
    | some v => ((vars.reverse.find? fun (c, _) => v == c.toString).map (·.2)).getD default
    | none => default
  let a := var 1
  let b := var 2
  let bad (m : String) (p : Sp) : R Unit := throw (.err ⟨m, p, 0⟩)
  let last : R Sp := return (← lastTok).2
  match head.headD "" with
  | "range" =>
    let t := ((← read).toks[a.a]!).1
    let m := if msg.contains '%' then msg.replace "%s" (tokText t) else msg
    -- a comprehension ends at its last item, not at trailing blanks
    bad m ((← spOf a).to (← spOf b))
  | "loc" => bad (← if (msg.splitOn "%e").length > 1 then (do return msg.replace "%e" (← exprName a)) else pure msg) (← spOf a)
  | "from" =>
    let l ← last
    bad msg { (← spOf a) with el := l.el, ec := l.ec - 1 }
  | "bound" =>
    let l ← last
    bad s!"cannot use {if (core b).kind == "Tuple" then "constraints" else "bound"} with {msg}" { (← spOf a) with el := l.el, ec := l.ec - 1 }
  | "last" => bad msg (← last)
  | "next" => bad msg (← cur).2
  | "indent" => bad ("IndentationError: " ++ msg.replace "%l" (toString (← spOf a).l)) (← last)
  | "target" =>
    let a := core a
    if let some n ← invalidTarget a msg then
      let nm ← exprName n
      bad (if msg == "DEL" then s!"cannot delete {nm}" else s!"cannot assign to {nm}") (← spOf n)
    -- a valid target still fails the rule that called this one
  | "legacy" =>
    let n := tokText ((← read).toks[a.a]!).1
    if (core a).kind == "Name" && (n == "print" || n == "exec") then bad (msg.replace "%s" n) ((← spOf a).to (← spOf b))
  | "comma" =>
    let n := core a
    let t := tokText ((← read).toks[n.a]!).1
    if n.kind == "Name" && n.b == n.a + 1 && (t == "print" || t == "exec") then return
    if ((← read).levels[(← get).mark - 1]?).getD 0 == 0 then return
    bad msg ((← spOf a).to (← spOf b))
  | "genexp" =>
    let as := (parts (core a)).filter fun k => k.kind != "keyword" && k.kind != "kwunpack"
    if as.size ≤ 1 then return
    bad msg ((← spOf as.back!).to (← spOf b))
  | "argerr" =>
    let un := (parts (core a)).any (·.kind == "kwunpack")
    bad (if un then "positional argument follows keyword argument unpacking" else "positional argument follows keyword argument") (← last)
  | "kv" =>
    let p ← spOf a
    bad msg ⟨p.l, p.ec - 1, p.el, colZero⟩
  | _ => return

/-- One more function of CPython's parser is running. It has one for each rule, two for those of `leftRec`, one for a repetition, one more for what
follows the first item of a list with separators, and one for a group that is more than one item. -/
@[inline] def deeper {α : Type} (x : R α) : R α := do
  let d := (← get).depth
  if d ≥ most then throw (.err Parse.tooDeep)
  modify fun s => { s with depth := d + 1, again := max s.again (d + 1) }
  let r ← x
  modify fun s => { s with depth := d }
  return r

/-- Rules whose matches extend themselves on the left. -/
def leftRec : List String := ["bitwise_or", "bitwise_xor", "bitwise_and", "shift_expr", "sum", "term", "primary", "t_primary", "dotted_name", "attr"]

/-- The rules whose results CPython's parser keeps, with those of `leftRec`. All are kept here: those that it would run again count for `most`. -/
def kept : List String := ["simple_stmt", "block", "closed_pattern", "star_pattern", "type_param", "expression", "star_expression", "disjunction", "conjunction", "inversion", "factor", "await_primary", "strings", "arguments", "star_target", "target_with_star_atom", "del_target"]

mutual

partial def item (i : It) : R (Option Node) := do
  let m := (← get).mark
  let hit (k : String) : R (Option Node) := do
    modify fun s => { s with mark := m + 1 }
    return some (.mk k m (m + 1) #[])
  -- (`warn_invalid_escape_sequence`)
  let told : R Unit := do
    if !(← get).inv then if let some (_, p) := (← read).toks[m]? then modify fun s => { s with strs := p :: s.strs }
  match i with
  | .op s => match (← cur).1 with
    | .op t => if s == t then hit "" else return none
    | _ => return none
  | .soft s => match (← cur).1 with
    | .name t => if s == t then hit "Name" else return none
    | .op t => if s == t then hit "" else return none
    | _ => return none
  | .term s =>
    let t := (← cur).1
    match s, t with
    | "NAME", .name _ => hit "Name"
    | "NUMBER", .num _ | "STRING", .str .. | "STRING", .bytes _ => told; hit "Constant"
    | "FSTRING_START", .fstr ps => modify ({ · with into := m + 1 }); fcheck ps (← get).depth; told; hit "JoinedStr"
    | "TYPE_COMMENT", .tc _ | "NEWLINE", .newline | "INDENT", .indent | "DEDENT", .dedent | "ENDMARKER", .eof => hit ""
    | "SOFT_KEYWORD", .name n => if n == "match" || n == "case" || n == "_" || n == "type" then hit "" else return none
    | _, _ => return none
  | .rule i => rule i
  | .grp alts => if alts.size > 1 || alts.any (·.1.size > 1) then deeper (runAlts "" alts) else runAlts "" alts
  | .opt i => match ← item i with
    | some n => return some n
    | none =>
      modify fun s => { s with mark := m }
      return some (.mk "" m m #[])
  | .many lo sep x => deeper do
    let mut ns := #[]
    repeat do
      let m := (← get).mark
      if !ns.isEmpty then
        if let some s := sep then
          if (← deeper (item s)).isNone then
            modify fun s => { s with mark := m }
            break
      match ← (if sep.isSome && !ns.isEmpty then deeper (item x) else item x) with
      | some n =>
        ns := ns.push n
        if (← get).mark == m then break
      | none =>
        modify fun s => { s with mark := m }
        break
    if ns.size < lo then return none
    return some (.mk "" m (← get).mark ns)
  | .look pos i =>
    let r ← item i
    modify fun s => { s with mark := m }
    return if r.isSome == pos then some (.mk "" m m #[]) else none
  | .cut => return some (.mk "" m m #[])
  | .force txt i => match ← item i with
    | some n => return some n
    | none =>
      if txt.isEmpty then throw (.err ⟨"expected ('(')", (← lastTok).2, 0⟩)
      modify fun s => { s with mark := m }
      throw (.err ⟨s!"expected {txt}", (← cur).2, 0⟩)

partial def runAlts (rname : String) (alts : Alts) : R (Option Node) := do
  let m := (← get).mark
  for (its, act) in alts do
    modify fun s => { s with mark := m }
    -- alternatives consisting of an `invalid_` rule only run in the second pass; those that have something else besides run in both, as in the
    -- parser that pegen writes: a missing `:` in a dict is told by the first
    let mut vars : Array (Char × Node) := #[]
    let mut ok := true
    let mut committed := false
    for (v, i) in its do
      if its.size == 1 then if let .rule r := i then
        if !(← get).inv && (← read).rules.names[r]!.startsWith "invalid_" then ok := false; break
      if i matches .cut then committed := true
      match ← item i with
      | some n => vars := vars.push (v, n)
      | none => ok := false; break
    if ok then
      let e := (← get).mark
      if act.startsWith "=" then return some (.mk (kindOf (act.drop 1).toString (← read) m) m e (vars.map (·.2)))
      if act.startsWith "$" then
        let c := (act.drop 1).toString
        return ((vars.find? fun (v, _) => v.toString == c).map (·.2)).or (some default)
      if !act.isEmpty then
        raise act vars
        continue
      if rname == "strings" then
        let ts := (← read).toks.extract m e
        let isF := ts.any fun t => t.1 matches .fstr _
        if ts.any (fun t => t.1 matches .bytes _) && !ts.all fun t => t.1 matches .bytes _ then
          throw (.err ⟨"cannot mix bytes and nonbytes literals", (← lastTok).2, 0⟩)
        return some (.mk (if isF then "JoinedStr" else "Constant") m e #[])
      let real := vars.filter fun (_, n) => n.b > n.a || n.kind != ""
      if real.size == 1 then return some real[0]!.2
      return some (.mk "" m e (vars.map (·.2)))
    if committed then break
  modify fun s => { s with mark := m }
  return none
where
  kindOf (k : String) (_ : Env) (_ : Nat) : String := k

partial def rule (i : Nat) : R (Option Node) := do
  let m := (← get).mark
  let d := (← get).depth
  if d ≥ most then throw (.err Parse.tooDeep)
  let env ← read
  let nm := env.rules.names[i]!
  if let some (r, h) := (← get).memo[(i, m)]? then
    if d + h > most then throw (.err Parse.tooDeep)
    modify fun s => { s with again := max s.again (d + h) }
    match r with
    | some (n, e) => modify fun s => { s with mark := e }; return some n
    | none => return none
  let again := (← get).again
  modify fun s => { s with depth := d + 1, again := d + 1 }
  let inv := (← get).inv
  if nm == "expression_without_invalid" then modify ({ · with inv := false })
  let r ← if leftRec.contains nm then do
      -- grow the match from a failing seed
      let mut best : Option (Node × Nat) := none
      repeat do
        modify fun s => { s with memo := s.memo.insert (i, m) (best, 1), mark := m }
        match ← deeper (runAlts nm env.rules.alts[i]!) with
        | some n =>
          let e := (← get).mark
          if best.any fun (_, b) => e ≤ b then break
          best := some (n, e)
        | none => break
      if let some (_, e) := best then modify fun s => { s with mark := e }
      pure (best.map (·.1))
    else runAlts nm env.rules.alts[i]!
  let above := (← get).again
  let h := if kept.contains nm || leftRec.contains nm then 1 else above - d
  if nm != "name_or_attr" then modify fun s => { s with memo := s.memo.insert (i, m) (r.map (·, s.mark), h) }
  modify fun s => { s with depth := d, inv, again := max again (d + h) }
  return r

/-- Check the expressions inside an f-string. `d` functions are running; CPython has four more around an expression: the repetition, `fstring_middle`,
`fstring_replacement_field` and the group of what may be there. -/
partial def fcheck (ps : Array FPart) (d : Nat) : R Unit := do
  let env ← read
  for p in ps do
    if let .bad e := p then throw (if e.at_ ≥ 1000000000 || isUnclosed e then .tokErr e else .err e)
    if let .expr toks _ _ spec _ := p then
      let lv := (← get).inv
      let run : R (Option Node) := do
        match ← item (.rule (env.rules.index["yield_expr"]?.getD 0)) with
        | some n => return some n
        | none =>
          modify ({ · with mark := 0 })
          item (.rule (env.rules.index["star_expressions"]?.getD 0))
      let res := (run.run { env with toks, levels := toks.map fun _ => 1 }).run { inv := lv, depth := d + 4, again := d + 4 }
      let strs := match res with | .ok _ s | .error _ s => s.strs
      modify fun s => { s with strs := strs ++ s.strs }
      match res with
      | .error (.err e) _ => throw (.err { e with at_ := max 1 (max e.at_ e.p.el) })
      | .error e _ => throw e
      | .ok r s =>
        modify fun o => { o with again := max o.again s.again }
        let t := (toks[s.mark]?).getD (.eof, {})
        if r.isNone || !(t.1 matches .eof) then
          if !env.second then throw (.inner ((toks[s.fill - 1]?).getD t))
          -- the `:` of a lambda is taken for the start of the format
          let lam := (toks.zipIdx.toList.reverse.find? fun ((t, _), _) => t matches .op "lambda").map (·.2)
          if let some k := lam then
            -- `lambda` can start only a whole expression
            let whole := k == 0 || (toks[k - 1]!.1 matches .op ","  | .op "(" | .op "[" | .op "{" | .op "=" | .op ":" | .op ":=" | .op "else" | .op "yield")
            if whole && !(toks.extract k toks.size).any fun (t, _) => t matches .op ":" then
              throw (.err ⟨"f-string: lambda expressions are not allowed without parentheses", (toks[k]!.2).to (toks.back?.getD default).2, max 1 t.2.el⟩)
          if r.isNone then throw (.err ⟨"f-string: expecting a valid expression after '{'", (toks[0]?.getD t).2, max 1 t.2.el⟩)
          throw (.err ⟨"f-string: expecting '=', or '!', or ':', or '}'", t.2, max 1 t.2.el⟩)
      if let some (ps, _) := spec then fcheck ps (d + 4)

end

def levelsOf (toks : Array Tok) : Array Nat := Id.run do
  let mut d := 0
  let mut out := Array.mkEmpty toks.size
  for (t, _) in toks do
    match t with
    | .op "(" | .op "[" | .op "{" => d := d + 1
    | .op ")" | .op "]" | .op "}" => d := d - 1
    | _ => pure ()
    out := out.push d
  return out

/-- What `explain` answers with `deep` when there is no error. -/
def fits : Err := ⟨"", {}, 0⟩
/-- The error CPython reports for tokens that do not form a `start` (`file`, `eval`, `interactive`, `func_type`). `room`: how deep the stack allows
the rules to call each other. `typed`: the lines come from a prompt, and CPython does not read on after an error, to find one of the tokenizer that would be told instead. -/
def explain (r : Rules) (toks : Array Tok) (start : String) (incomplete : Bool) (room : Nat := most) (deep typed := false) (src : String := "") : Err × List Sp := Id.run do
  -- of an f-string that the rules did not go into, only the prefix and the quotes are a token
  let opened (p : Sp) : Sp :=
    let l := (((src.splitOn "\n")[p.l - 1]?.getD "").toUTF8.toList.drop p.c).map (Char.ofUInt8 ·)
    let k := (l.takeWhile (·.isAlpha)).length
    let q := l.drop k
    ⟨p.l, p.c, p.l, p.c + k + (match q with | a :: b :: c :: _ => if a == b && b == c then 3 else 1 | _ => 1)⟩
  let reached (s : St) : Nat :=
    let t := (toks[s.fill - 1]?).getD (.eof, {})
    if t.1 matches .fstr _ && s.into < s.fill then t.2.l else t.2.el
  let fin (e : Err) (s : St) : Err := if e.at_ != 0 then e else
    let p := if (e.msg.startsWith "expected" || e.msg.startsWith "IndentationError: expected") && toks.any (fun t => t.1 matches .fstr _ && t.2 == e.p) then opened e.p else e.p
    { e with p, at_ := reached s }
  let env : Env := { rules := r, toks, levels := levelsOf toks, second := false }
  let go : R (Option Node) := item (.rule (r.index[start]?.getD 0))
  -- (`_PyPegen_tokenize_full_source_to_check_for_errors`: an error of the tokenizer inside an f-string does not take the place of another)
  let inFstr := (toks[toks.size - 2]?).any fun (t, _) => match t with
    | .fstr ps => (ps.back?).any fun | .bad _ => true | _ => false
    | _ => false
  let tail : Option Err := match toks.back? with | some (.bad e, _) => if inFstr then none else some e | _ => none
  let atEof (t : Tok) : Bool := t.1 matches .dedent | .eof
  let atEnd (s : St) := s.fill ≥ toks.size || (atEof ((toks[s.fill - 1]?).getD (.eof, {})) && (toks.extract s.fill toks.size).all atEof)
  -- errors later in the file take over
  let late (e : Err) (line : Nat) (s : St) : Err := if e.at_ != 0 || typed then e else match tail with
    | none => e
    | some b => if isQuiet b then e else if isUnclosed b then (if line > b.p.l && !atEnd s then b else e) else if atEnd s then e else b
  let mut lastT : Tok := (.eof, {})
  let mut s1 : St := {}
  let depth := most - room
  let first := (go.run env).run { depth }
  let strs := match first with | .ok _ s | .error _ s => s.strs
  let mut s2 : St := {}
  match first with
  | .error (.tokErr e) s =>
    return (if incomplete && (e.at_ == Lex.eofErr || isUnclosed e || e.msg.startsWith "unexpected EOF") then fin ⟨"incomplete input", e.p, 0⟩ s else e, strs)
  | .error (.err e) s =>
    if incomplete && atEnd s then return (fin ⟨"incomplete input", ((toks[s.fill - 1]?).getD (.eof, {})).2, 0⟩ s, strs)
    return (fin (late e e.p.l s) s, strs)
  | .error (.inner t) s => lastT := t; s1 := s
  | .ok r s =>
    if deep && r.isSome then return (fits, strs)
    lastT := (toks[s.fill - 1]?).getD (.eof, {}); s1 := s
  if incomplete && atEnd s1 then return (fin ⟨"incomplete input", lastT.2, 0⟩ s1, strs)
  -- where CPython would ask for one more line, it now takes the end of the file
  let toks := if typed && incomplete && tail.any isUnclosed then toks.pop.push (.eof, (toks.back?.getD default).2) else toks
  let again := (go.run { env with toks, second := true }).run { inv := true, depth }
  let strs := (match again with | .ok _ s | .error _ s => s.strs) ++ strs
  match again with
  | .error (.tokErr e) _ => return (e, strs)
  | .error (.err e) s => return (fin (late e ((toks[s.fill - 1]?).getD (.eof, {})).2.l s) s, strs)
  | .error _ s | .ok _ s => s2 := s
  match lastT.1 with
  | .bad e => return (e, strs)
  | .indent => return (⟨"IndentationError: unexpected indent", lastT.2, 0⟩, strs)
  | .dedent => return (⟨"IndentationError: unexpected unindent", lastT.2, 0⟩, strs)
  | _ =>
    -- the text and the rest of the source are read from where the second pass came to
    let e : Err := ⟨"invalid syntax", match lastT.1 with
      | .fstr _ => opened lastT.2
      | .eof => { lastT.2 with c := colZero, ec := colZero }
      | _ => lastT.2, max (reached s1) (reached s2)⟩
    let line := max lastT.2.l ((toks[s2.fill - 1]?).getD (.eof, {})).2.l
    return (match if typed then none else tail with
    | some b => if isQuiet b then e else if isUnclosed b then (if line > b.p.l then b else e) else b
    | none => e, strs)

end Gram
end LeanPython.VM.Syn
