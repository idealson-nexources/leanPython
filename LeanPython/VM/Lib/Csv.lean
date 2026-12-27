/- `_csv`: a port of CPython's `_csv.c`. -/
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM.CsvMod

structure Dia where
  delim : Option Nat := some 44
  dbl : Bool := true
  /-- The characters are code points, as those that are read. -/
  esc : Option Nat := none
  term : String := "\r\n"
  quote : Option Nat := some 34
  /-- 0 minimal, 1 all, 2 non-numeric, 3 none, 4 strings, 5 not null. -/
  quoting : Int := 0
  skip : Bool := false
  strict : Bool := false
  deriving Inhabited

inductive S where | startRec | startField | escaped | inField | inQuoted | escQuoted | quoteQuoted | eat | afterEsc
  deriving BEq, Inhabited

structure Reader where
  it : Value
  dv : Value
  d : Dia
  line : Nat := 0
  deriving Inhabited

structure Writer where
  write : Value
  dv : Value
  d : Dia
  deriving Inhabited

initialize errorT : Value ← mkExcClass "Error" "_csv" (excT "Exception")
initialize dialectT : Value ← mkCls "_csv" "Dialect"
initialize readerT : Value ← mkCls "_csv" "reader" (final := true)
initialize writerT : Value ← mkCls "_csv" "writer" (final := true)
initialize limit : Cell Int ← mkCell 131072
initialize dialects : U ← mkU Dict.empty

def bad {α : Type} (m : String) : M α := do throw (← call errorT #[mkText m])

/-- State while a record is read. -/
structure P where
  st : S := .startRec
  field : String := ""
  len : Nat := 0
  num : Bool := false
  out : Array Value := #[]

def save (p : P) (st : S) : M P := do
  let v ← if p.num then call floatT #[mkText p.field] else pure (mkText p.field)
  return { p with st, field := "", len := 0, num := false, out := p.out.push v }
@[inline] def add (lim : Int) (p : P) (c : Nat) (st : S) : M P := do
  if p.len ≥ lim then bad s!"field larger than field limit ({lim})"
  return { p with st, field := if c < 128 then p.field.push (Char.ofNat c) else pushN p.field c, len := p.len + 1 }

/-- Is it this character? -/
@[inline] def isC (c d : Option Nat) : Bool := match c, d with | some a, some b => a == b | _, _ => false
/-- One character, or the end of the line. -/
def feed (d : Dia) (lim : Int) (p : P) (c : Option Nat) : M P := do
  let nl := match c with | some 10 | some 13 | none => true | _ => false
  let isQ := isC c d.quote
  let isE := isC c d.esc
  let isD := isC c d.delim
  let ended : S := if c.isNone then .startRec else .eat
  let start (p : P) : M P := do
    if nl then save p ended
    else if isQ && d.quoting != 3 then return { p with st := .inQuoted }
    else if isE then return { p with st := .escaped, num := p.num || d.quoting == 2 }
    else if c == some 32 && d.skip then return { p with st := .startField }
    else if isD then save p .startField
    else add lim { p with num := p.num || d.quoting == 2 } (c.getD 32) .inField
  let plain (p : P) : M P := do
    if nl then save p ended
    else if isE then return { p with st := .escaped }
    else if isD then save p .startField
    else add lim p (c.getD 32) .inField
  match p.st with
  | .startRec => if c.isNone then return p else if nl then return { p with st := .eat } else start p
  | .startField => start p
  | .escaped =>
    if c.isSome && nl then add lim p (c.getD 32) .afterEsc
    else add lim p (c.getD 10) .inField
  | .afterEsc => if c.isNone then return p else plain p
  | .inField => plain p
  | .inQuoted =>
    if c.isNone then return p
    else if isE then return { p with st := .escQuoted }
    else if isQ && d.quoting != 3 then return { p with st := if d.dbl then .quoteQuoted else .inField }
    else add lim p (c.getD 32) .inQuoted
  | .escQuoted => add lim p (c.getD 10) .inQuoted
  | .quoteQuoted =>
    if d.quoting != 3 && isQ then add lim p (c.getD 32) .inQuoted
    else if isD then save p .startField
    else if nl then save p ended
    else if !d.strict then add lim p (c.getD 32) .inField
    else bad s!"'{strN (d.delim.getD 0)}' expected after '{strN (d.quote.getD 0)}'"
  | .eat =>
    if c.isNone then return { p with st := .startRec }
    else if nl then return p
    else bad "new-line character seen in unquoted field - do you need to open the file with newline=''?"

partial def readRow (c : Cell Reader) : M (Option Value) := do
  let r ← c.get
  let lim ← limit.get
  let mut p : P := {}
  repeat do
    match ← next? r.it with
    | none =>
      if p.len != 0 || p.st == .inQuoted then
        if r.d.strict then bad "unexpected end of data"
        p ← save p .startRec
        break
      return none
    | some l =>
      let some s := l.prim.text? | bad s!"iterator should return strings, not {← typeName l} (the file should be opened in text mode)"
      c.modify fun r => { r with line := r.line + 1 }
      if hasSurr s then
        for c in points s do p ← feed r.d lim p (some c)
        p ← feed r.d lim p none
        if p.st == .startRec then break
        continue
      let mut i := s.startPos
      while h : i ≠ s.endPos do
        p ← feed r.d lim p (some (i.get h).toNat)
        i := i.next h
      p ← feed r.d lim p none
      if p.st == .startRec then break
  return some (← mkList p.out)

/-- Text of one field: whether it must be quoted, and with what inside. -/
def fieldText (d : Dia) (s : String) (quoted : Bool) : M String := do
  let mut q := quoted
  let mut out := ""
  -- most fields have nothing to change
  if d.term == "\r\n" && !hasSurr s && !s.any (fun (c : Char) => let c := c.toNat; c == 10 || c == 13 || some c == d.delim || some c == d.esc || some c == d.quote) then
    return if q then let k := strN (d.quote.getD 34); k ++ s ++ k else s
  let term := points d.term
  for c in points s do
    if some c == d.delim || some c == d.esc || some c == d.quote || c == 10 || c == 13 || term.contains c then
      let mut want := false
      if d.quoting == 3 then want := true
      else if some c == d.quote then
        if d.dbl then out := pushN out c else want := true
      else if some c == d.esc then want := true
      if d.quoting != 3 && !want then q := true
      if want then
        let some e := d.esc | bad "need to escape, but no escapechar set"
        out := pushN out e
    out := pushN out c
  return if q then let k := strN (d.quote.getD 34); k ++ out ++ k else out

def writeRow (w : Writer) (row : Value) : M Value := do
  let d := w.d
  let it ← try getIter row catch e => if ← isExc e "TypeError" then bad s!"iterable expected, not {← typeName row}" else throw e
  let mut out := ""
  let mut n := 0
  let mut null := false
  repeat do
    let some x ← next? it | break
    let quoted ← match d.quoting with
      | 2 => do
        let num ← match x with
          | .int _ | .float _ | .bool _ => pure true
          | _ => pure ((← special x "__index__").isSome || (← special x "__int__").isSome || (← special x "__float__").isSome)
        pure !num
      | 1 => pure true
      | 4 => pure (x.prim matches .str _ | .wide _)
      | 5 => pure !(x matches .none)
      | _ => pure false
    null := x matches .none
    let s ← match x.prim with | .str s | .wide s => pure s | .none => pure "" | _ => strV x
    let mut quoted := quoted
    if s.isEmpty && d.delim == some 32 && d.skip then
      if d.quoting == 3 || (null && d.quoting ≥ 4) then bad "empty field must be quoted if delimiter is a space and skipinitialspace is true"
      quoted := true
    let t ← fieldText d s quoted
    if n > 0 then out := out ++ strN (d.delim.getD 44)
    out := out ++ t
    n := n + 1
  if n > 0 && out.isEmpty then
    if d.quoting == 3 || (null && d.quoting ≥ 4) then bad "single empty field record must be quoted"
    out := let k := strN (d.quote.getD 34); k ++ k
  call w.write #[mkText (out ++ d.term)]

def lookup (name : Value) : M Value := do
  match ← dictGet? (← rdDict dialects) name with
  | some v => return v
  | none => bad "unknown dialect"

def newDialect (c : Value) (a : Array Value) : M Value := do
  let mut base := a[0]!
  if base.prim matches .str _ | .wide _ then base ← lookup base
  if !(base matches .unbound) then
    if (← isSubclassRaw (typeOf base) dialectT) && (a.extract 1 9).all (· matches .unbound) then return base
  let get (i : Nat) (n : String) : M Value := do
    if !(a[i]! matches .unbound) || (base matches .unbound) then return a[i]!
    return (← tryAttr base n).getD .unbound
  let delim ← get 1 "delimiter"
  let dbl ← get 2 "doublequote"
  let esc ← get 3 "escapechar"
  let term ← get 4 "lineterminator"
  let quote ← get 5 "quotechar"
  let quoting ← get 6 "quoting"
  let skip ← get 7 "skipinitialspace"
  let strict ← get 8 "strict"
  let one (n s : String) : M Nat := do
    match (points s).toList with | [c] => return c | _ => typeError s!"\"{n}\" must be a 1-character string"
  let chr (n : String) (v : Value) (d : Option Nat) (none? : Bool) : M (Option Nat) := do
    match v.prim with
    | .unbound => return d
    | .str s | .wide s => return some (← one n s)
    | .none => if none? then return none
    | _ => pure ()
    typeError s!"\"{n}\" must be string{if none? then " or None" else ""}, not {← typeName v}"
  let bool (v : Value) (d : Bool) : M Bool := if v matches .unbound then return d else truthy v
  let delim ← chr "delimiter" delim (some 44) false
  let dbl ← bool dbl true
  let esc ← chr "escapechar" esc none true
  let term ← match term.prim with
    | .unbound => pure (some "\r\n")
    | .none => pure none
    | .str s | .wide s => pure (some s)
    | _ => typeError "\"lineterminator\" must be a string"
  let qc ← chr "quotechar" quote (some 34) true
  let q ← match quoting with
    | .unbound => pure 0
    | .int n => pure n
    | _ => typeError "\"quoting\" must be an integer"
  let skip ← bool skip false
  let strict ← bool strict false
  if q < 0 || q > 5 then typeError "bad \"quoting\" value"
  let q := if (quote matches .none) && (quoting matches .unbound) then 3 else q
  if q != 3 && qc.isNone then typeError "quotechar must be set if quoting enabled"
  let some term := term | typeError "lineterminator must be set"
  mkInst c ({ delim, dbl, esc, term, quote := qc, quoting := q, skip, strict } : Dia)

def names : List String := ["dialect", "delimiter", "doublequote", "escapechar", "lineterminator", "quotechar", "quoting", "skipinitialspace", "strict"]

initialize do
  let dia (v : Value) : M Dia := do (← payload Dia v).get
  regNew dialectT (String.intercalate ", " (names.map (· ++ "=None"))) newDialect "function"
  let ch (c : Option Nat) : Value := match c with | some c => mkText (strN c) | none => .none
  regGet dialectT "delimiter" fun v => return ch (← dia v).delim
  regGet dialectT "escapechar" fun v => return ch (← dia v).esc
  regGet dialectT "quotechar" fun v => return ch (← dia v).quote
  regGet dialectT "lineterminator" fun v => return mkText (← dia v).term
  regGet dialectT "quoting" fun v => return .int (← dia v).quoting
  regGet dialectT "skipinitialspace" (fun v => return .bool (← dia v).skip) (member := true)
  regGet dialectT "doublequote" (fun v => return .bool (← dia v).dbl) (member := true)
  regGet dialectT "strict" (fun v => return .bool (← dia v).strict) (member := true)
  reg readerT "__iter__" fun a _ => return a[0]!
  reg readerT "__next__" fun a _ => do
    match ← readRow (← payload Reader a[0]!) with | some v => return v | none => stopIter .none
  regGet readerT "dialect" (fun v => return (← (← payload Reader v).get).dv) (member := true)
  regGet readerT "line_num" (fun v => return .int (← (← payload Reader v).get).line) (member := true)
  regGet writerT "dialect" (fun v => return (← (← payload Writer v).get).dv) (member := true)
  regS writerT "writerow" "row, /" fun v a => do writeRow (← (← payload Writer v).get) a[0]!
  regS writerT "writerows" "rows, /" fun v a => do
    let w ← (← payload Writer v).get
    forEach a[0]! fun r => do discard <| writeRow w r; return true
    return .none
  for (t, n) in [(readerT, "reader"), (writerT, "writer")] do
    regNoNew [t]
  let two (a : Array Value) : M Unit := do
    if a.isEmpty || a.size > 2 then typeError s!" expected at {if a.isEmpty then "least 1 argument" else "most 2 arguments"}, got {a.size}"
  let mk (a : Array Value) (kw : Kw) : M (Value × Dia) := do
    let v ← callKw dialectT (a.extract 1 2) kw
    return (v, ← dia v)
  cannotPickle dialectT
  defMod "_csv" do return [("Error", errorT), ("Dialect", dialectT), ("Reader", readerT), ("Writer", writerT), ("__version__", .lit "1.0"), ("_dialects", .dict dialects),
    ("QUOTE_MINIMAL", .int 0), ("QUOTE_ALL", .int 1), ("QUOTE_NONNUMERIC", .int 2), ("QUOTE_NONE", .int 3), ("QUOTE_STRINGS", .int 4), ("QUOTE_NOTNULL", .int 5),
    ("reader", ← fnV "reader" fun a kw => do
      two a
      let it ← getIter a[0]!
      let (dv, d) ← mk a kw
      mkInst readerT ({ it, dv, d } : Reader)),
    ("writer", ← fnV "writer" fun a kw => do
      two a
      let some write ← tryAttr a[0]! "write" | typeError "argument 1 must have a \"write\" method"
      if !(← isCallable write) then typeError "argument 1 must have a \"write\" method"
      let (dv, d) ← mk a kw
      mkInst writerT ({ write, dv, d } : Writer)),
    ("register_dialect", ← fnV "register_dialect" fun a kw => do
      two a
      if !(a[0]!.prim matches .str _ | .wide _) then typeError "dialect name must be a string"
      setitem (.dict dialects) a[0]! (← mk a kw).1
      return .none),
    ← fnS "_csv" "unregister_dialect" "name" fun a => do
      if (← dictGet? (← rdDict dialects) a[0]!).isNone then bad "unknown dialect"
      delitem (.dict dialects) a[0]!
      return .none,
    ← fnS "_csv" "get_dialect" "name" fun a => lookup a[0]!,
    ← fnS "_csv" "list_dialects" "" fun _ => do mkList (← rdDict dialects).keys,
    ← fnS "_csv" "field_size_limit" "new_limit=None, /" fun a => do
      let old ← limit.get
      match a[0]! with
      | .unbound => pure ()
      | .int n =>
        if n.natAbs ≥ 2 ^ 63 then raise "OverflowError" "Python int too large to convert to C long"
        limit.set n
      | _ => typeError "limit must be an integer"
      return .int old]

end LeanPython.VM.CsvMod
