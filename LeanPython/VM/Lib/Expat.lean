/- `pyexpat`, second half: the processors of expat (`xmlparse.c`) and the Python interface (`pyexpat.c`). -/
import LeanPython.VM.Lib.XmlTok
import LeanPython.VM.Memview
set_option autoImplicit false

namespace LeanPython.VM.Expat

-- ============================================================
-- State
-- ============================================================

structure Ent where
  name : String
  isParam : Bool := false
  isInternal : Bool := true
  text : Option ByteArray := none
  sysid : Option String := none
  pubid : Option String := none
  base : Option String := none
  notation_ : Option String := none
  open_ : Bool := false
  deriving Inhabited

structure DefAtt where
  name : String
  cdata : Bool
  value : Option String
  deriving Inhabited

structure ElemT where
  atts : Array DefAtt := #[]
  hasId : Bool := false
  deriving Inhabited

structure Dtd where
  general : Std.HashMap String (Cell Ent) := {}
  params : Std.HashMap String (Cell Ent) := {}
  elems : Std.HashMap String ElemT := {}
  keepProcessing : Bool := true
  hasParamRefs : Bool := false
  standalone : Bool := false
  paramRead : Bool := false
  /-- Value of the entity being declared. -/
  pool : ByteArray := .empty
  inElem : Bool := false
  /-- Open groups of the element declaration: type, items. -/
  model : Array (Nat × Array Value) := #[]
  /-- Deepest group. -/
  deep : Nat := 0
  deriving Inhabited

/-- Input counted to detect entities that expand to far more than the document. -/
structure Acct where
  direct : Nat := 0
  indirect : Nat := 0
  threshold : Nat := 8388608
  factor : Float := 100
  /-- The same limits for memory, which is only estimated. -/
  memThreshold : Nat := 67108864
  memFactor : Float := 100
  deriving Inhabited

inductive Enc where
  | utf8 | utf16le | utf16be | latin1 | ascii
  /-- Characters of the 256 bytes. -/
  | table (t : Array (Option Char))
  deriving Inhabited

def Enc.wide : Enc → Bool | .utf16le | .utf16be => true | _ => false

inductive Proc where
  | prologInit | prolog | content | epilog | cdata | ignore | entInit | entInit2 | entInit3 | entContent | parInit | par | valInit | val
  | internal | error
  deriving Inhabited, BEq

structure Tag where
  raw : String
  name : String
  binds : List String
  deriving Inhabited

/-- Entity being expanded, up to `pos`. -/
structure Opened where
  ent : Cell Ent
  pos : Nat := 0
  more : Bool := true
  level : Nat := 0
  between : Bool := false
  deriving Nonempty

abbrev Prefixes := Std.HashMap String (List (Option String))

structure P where
  hs : Array Value := Array.replicate 22 .none
  /-- Handler that gets the text nobody wants: `Default`, `DefaultHandlerExpand`, or none. -/
  dflt : Option Nat := none
  expand : Bool := true
  /-- The handler of character data was removed while it ran. -/
  noText : Bool := false
  intern : Value := .none
  textBuf : Bool := false
  bufSize : Nat := 8192
  acc : ByteArray := .empty
  ordered : Bool := false
  specified : Bool := false
  /-- What `namespace_prefixes` says, and what the parser does: that cannot change once it has begun. -/
  triplets : Bool := false
  useTriplets : Bool := false
  inCb : Bool := false
  ns : Bool := false
  sep : Option Char := none
  acct : Cell Acct
  root : Bool := true
  encName : Option String := none
  enc : Option Enc := none
  /-- A byte order mark starts the data. -/
  bom : Bool := false
  /-- The data ends with half a unit of UTF-16. -/
  half : Bool := false
  raw : ByteArray := .empty
  buf : ByteArray := .empty
  /-- Position `ptr` in the data as line, column, byte. -/
  ptr : Nat := 0
  line : Nat := 0
  col : Nat := 0
  idx : Nat := 0
  ev : Option Nat := none
  /-- Where `ev` goes when a handler raises: after what is being read, in the content and after it; 0 elsewhere. -/
  evEnd : Nat := 0
  /-- Exception found while no handler ran: the parser goes on without calls to the end of the data, and it is raised then. -/
  pending : Option Value := none
  /-- `XML_Parse` runs. -/
  busy : Bool := false
  /-- The buffer of expat: its size, and how much of it was read before what is left. -/
  room : Nat := 0
  past : Nat := 0
  evIdx : Int := -1
  proc : Proc := .prologInit
  started : Bool := false
  finished : Bool := false
  final : Bool := false
  err : Nat := 0
  reenter : Bool := false
  before : Nat := 0
  deferral : Bool := true
  base : Option String := none
  dtd : Cell Dtd
  isPE : Bool := false
  st : St := {}
  foreign : Bool := false
  peParsing : Nat := 0
  tags : Array Tag := #[]
  binds : Prefixes := {}
  opened : List Opened := []
  specCount : Nat := 0
  declEl : String := ""
  declAtt : String := ""
  declType : String := ""
  declCdata : Bool := false
  declId : Bool := false
  declEnt : Option (Cell Ent) := none
  docName : Option String := none
  docSys : Option String := none
  docPub : Option String := none
  hasSys : Bool := false
  notName : Option String := none
  notPub : Option String := none
  /-- Connector of each open group; apart, to be changed in place. -/
  groups : Cell (Array Char)
  deriving Nonempty

abbrev C := Cell P
/-- Parsing can stop with an error of expat. -/
abbrev X := ExceptT Nat M

initialize errorT : Value ← mkExcClass "ExpatError" "xml.parsers.expat" (excT "Exception")
initialize parserT : Value ← mkCls "pyexpat" "xmlparser" (final := true)

def handlerNames : Array String := #["StartElementHandler", "EndElementHandler", "ProcessingInstructionHandler", "CharacterDataHandler",
  "UnparsedEntityDeclHandler", "NotationDeclHandler", "StartNamespaceDeclHandler", "EndNamespaceDeclHandler", "CommentHandler",
  "StartCdataSectionHandler", "EndCdataSectionHandler", "DefaultHandler", "DefaultHandlerExpand", "NotStandaloneHandler",
  "ExternalEntityRefHandler", "StartDoctypeDeclHandler", "EndDoctypeDeclHandler", "EntityDeclHandler", "XmlDeclHandler",
  "ElementDeclHandler", "AttlistDeclHandler", "SkippedEntityHandler"]
def hStart := 0
def hEnd := 1
def hPi := 2
def hText := 3
def hUnparsed := 4
def hNotation := 5
def hStartNs := 6
def hEndNs := 7
def hComment := 8
def hStartCdata := 9
def hEndCdata := 10
def hNotStandalone := 13
def hExternal := 14
def hStartDoctype := 15
def hEndDoctype := 16
def hEntity := 17
def hXmlDecl := 18
def hElement := 19
def hAttlist := 20
def hSkipped := 21

def errors : Array (String × String) := #[("XML_ERROR_NONE", "(null)"), ("XML_ERROR_NO_MEMORY", "out of memory"), ("XML_ERROR_SYNTAX", "syntax error"),
  ("XML_ERROR_NO_ELEMENTS", "no element found"), ("XML_ERROR_INVALID_TOKEN", "not well-formed (invalid token)"),
  ("XML_ERROR_UNCLOSED_TOKEN", "unclosed token"), ("XML_ERROR_PARTIAL_CHAR", "partial character"), ("XML_ERROR_TAG_MISMATCH", "mismatched tag"),
  ("XML_ERROR_DUPLICATE_ATTRIBUTE", "duplicate attribute"), ("XML_ERROR_JUNK_AFTER_DOC_ELEMENT", "junk after document element"),
  ("XML_ERROR_PARAM_ENTITY_REF", "illegal parameter entity reference"), ("XML_ERROR_UNDEFINED_ENTITY", "undefined entity"),
  ("XML_ERROR_RECURSIVE_ENTITY_REF", "recursive entity reference"), ("XML_ERROR_ASYNC_ENTITY", "asynchronous entity"),
  ("XML_ERROR_BAD_CHAR_REF", "reference to invalid character number"), ("XML_ERROR_BINARY_ENTITY_REF", "reference to binary entity"),
  ("XML_ERROR_ATTRIBUTE_EXTERNAL_ENTITY_REF", "reference to external entity in attribute"),
  ("XML_ERROR_MISPLACED_XML_PI", "XML or text declaration not at start of entity"), ("XML_ERROR_UNKNOWN_ENCODING", "unknown encoding"),
  ("XML_ERROR_INCORRECT_ENCODING", "encoding specified in XML declaration is incorrect"), ("XML_ERROR_UNCLOSED_CDATA_SECTION", "unclosed CDATA section"),
  ("XML_ERROR_EXTERNAL_ENTITY_HANDLING", "error in processing external entity reference"), ("XML_ERROR_NOT_STANDALONE", "document is not standalone"),
  ("XML_ERROR_UNEXPECTED_STATE", "unexpected parser state - please send a bug report"),
  ("XML_ERROR_ENTITY_DECLARED_IN_PE", "entity declared in parameter entity"),
  ("XML_ERROR_FEATURE_REQUIRES_XML_DTD", "requested feature requires XML_DTD support in Expat"),
  ("XML_ERROR_CANT_CHANGE_FEATURE_ONCE_PARSING", "cannot change setting once parsing has begun"), ("XML_ERROR_UNBOUND_PREFIX", "unbound prefix"),
  ("XML_ERROR_UNDECLARING_PREFIX", "must not undeclare prefix"), ("XML_ERROR_INCOMPLETE_PE", "incomplete markup in parameter entity"),
  ("XML_ERROR_XML_DECL", "XML declaration not well-formed"), ("XML_ERROR_TEXT_DECL", "text declaration not well-formed"),
  ("XML_ERROR_PUBLICID", "illegal character(s) in public id"), ("XML_ERROR_SUSPENDED", "parser suspended"),
  ("XML_ERROR_NOT_SUSPENDED", "parser not suspended"), ("XML_ERROR_ABORTED", "parsing aborted"), ("XML_ERROR_FINISHED", "parsing finished"),
  ("XML_ERROR_SUSPEND_PE", "cannot suspend in external parameter entity"),
  ("XML_ERROR_RESERVED_PREFIX_XML", "reserved prefix (xml) must not be undeclared or bound to another namespace name"),
  ("XML_ERROR_RESERVED_PREFIX_XMLNS", "reserved prefix (xmlns) must not be declared or undeclared"),
  ("XML_ERROR_RESERVED_NAMESPACE_URI", "prefix must not be bound to one of the reserved namespace names"),
  ("XML_ERROR_INVALID_ARGUMENT", "invalid argument"),
  ("XML_ERROR_NO_BUFFER", "a successful prior call to function XML_GetBuffer is required"),
  ("XML_ERROR_AMPLIFICATION_LIMIT_BREACH", "limit on input amplification factor (from DTD and entities) breached")]
def code (n : String) : Nat := (errors.findIdx? (·.1 == "XML_ERROR_" ++ n)).getD 0
def eSyntax := 2
def eNoElements := 3
def eInvalid := 4
def eUnclosed := 5
def ePartialChar := 6
def eAsync := 13
def ePublicId := 32

def fail {α : Type} (n : Nat) : X α := ExceptT.mk (pure (.error n))
def attempt {α : Type} (x : X α) : X (Except Nat α) := ExceptT.lift x.run
def unset : Value → Bool | .none => true | _ => false

-- ============================================================
-- Encodings and positions
-- ============================================================

/-- Bytes of the source converted to UTF-8, and what is left of an unfinished character. What cannot be converted becomes a byte
that the tokenizer refuses. -/
def Enc.decode (e : Enc) (b : ByteArray) : ByteArray × ByteArray := Id.run do
  let invalid : UInt8 := 0xFF
  match e with
  | .utf8 => return (b, .empty)
  | .ascii => return (Id.run do
      let mut o := ByteArray.emptyWithCapacity b.size
      for c in b do o := o.push (if c < 0x80 then c else invalid)
      return o, .empty)
  | .latin1 => return (Id.run do
      let mut o := ByteArray.emptyWithCapacity b.size
      for c in b do o := if c < 0x80 then o.push c else (o.push ((0xC0 : UInt8) ||| (c >>> 6))).push ((0x80 : UInt8) ||| (c &&& 0x3F))
      return o, .empty)
  | .table t => return (Id.run do
      let mut o := ByteArray.emptyWithCapacity b.size
      for c in b do o := match t[c.toNat]?.getD none with
        | some ch => o ++ (String.singleton ch).toUTF8
        | none => o.push invalid
      return o, .empty)
  | .utf16le | .utf16be =>
    let be := e matches .utf16be
    let unit (i : Nat) : Nat := if be then b[i]!.toNat * 256 + b[i + 1]!.toNat else b[i + 1]!.toNat * 256 + b[i]!.toNat
    let mut o := ByteArray.emptyWithCapacity b.size
    let mut i := 0
    while i + 2 ≤ b.size do
      let u := unit i
      if u ≥ 0xD800 && u < 0xDC00 then
        if i + 4 > b.size then break
        let v := unit (i + 2)
        if v ≥ 0xDC00 && v < 0xE000 then
          o := o ++ (String.singleton (Char.ofNat (0x10000 + (u - 0xD800) * 1024 + (v - 0xDC00)))).toUTF8
          i := i + 4
        else
          o := o.push invalid
          i := i + 2
      else
        o := if u ≥ 0xDC00 && u < 0xE000 then o.push invalid else if u < 0x80 then o.push u.toUInt8 else o ++ (String.singleton (Char.ofNat u)).toUTF8
        i := i + 2
    return (o, b.extract i b.size)

/-- Line, column and byte after the characters between two positions. -/
partial def advance (wide : Bool) (single : Bool) (b : ByteArray) (p e : Nat) (l c i : Nat) : Nat × Nat × Nat :=
  if p ≥ e then (l, c, i) else
    let x := b[p]!
    let w := if wide then 2 else 1
    if x == 10 then advance wide single b (p + 1) e (l + 1) 0 (i + w)
    else if x == 13 then
      if p + 1 < b.size && b[p + 1]! == 10 then advance wide single b (p + 2) e (l + 1) 0 (i + 2 * w) else advance wide single b (p + 1) e (l + 1) 0 (i + w)
    else
      let n := if x < 0xC0 || x ≥ 0xF5 then 1 else if x < 0xE0 then 2 else if x < 0xF0 then 3 else 4
      advance wide single b (p + n) e l (c + 1) (i + (if wide then if n == 4 then 4 else 2 else if single then 1 else n))

def moveTo (c : C) (to : Nat) : BaseIO Unit := c.modify fun p =>
  if to ≤ p.ptr then p else
    let single := match p.enc with | some .utf8 | none => false | _ => true
    let (l, k, i) := advance ((p.enc.map Enc.wide).getD false) single p.buf p.ptr to p.line p.col p.idx
    { p with ptr := to, line := l, col := k, idx := i }

def sync (c : C) : BaseIO P := do
  if let some e := (← c.get).ev then moveTo c e
  c.get

def byteIndex (c : C) : BaseIO Int := do
  let p ← sync c
  match p.ev with
  | some e => if e == p.ptr then return p.idx else return p.evIdx
  | none => return p.evIdx

def throwErr {α : Type} (c : C) (n : Nat) (msg : Option String := none) : M α := do
  let p ← sync c
  let e ← call errorT #[.str (msg.getD s!"{errors[n]!.2}: line {p.line + 1}, column {p.col}")]
  setattr e "code" (.int n)
  setattr e "lineno" (.int (p.line + 1))
  setattr e "offset" (.int p.col)
  throw e

/-- Encoding of that name, among those the parser knows itself. -/
def knownEnc (n : String) : Option String :=
  let u := n.toUpper
  if ["ISO-8859-1", "US-ASCII", "UTF-8", "UTF-16", "UTF-16BE", "UTF-16LE"].contains u then some u else none
def encOf : String → Enc
  | "ISO-8859-1" => .latin1 | "US-ASCII" => .ascii | "UTF-16" | "UTF-16BE" => .utf16be | "UTF-16LE" => .utf16le | _ => .utf8

/-- Encoding known to Python. -/
def pyEnc (name : String) : X Enc := do
  let s ← decodeB (ByteArray.mk ((Array.range 256).map (·.toUInt8))) name "replace"
  let a := (String.chars! s)
  if a.size != 256 then valueError "multi-byte encodings are not supported"
  -- ASCII characters must stay where they are
  for i in [0:128] do
    let ch := a[i]!
    if ch.toNat != i && (i ≥ 32 || i == 9 || i == 10 || i == 13) && !["$", "@", "\\", "^", "`", "{", "}", "~"].contains (String.singleton (Char.ofNat i)) then
      fail (code "UNKNOWN_ENCODING")
  return .table (a.map fun ch => if ch.toNat == 0xFFFD || (ch.toNat ≥ surrBase && isSurr ch) then none else some ch)

/-- Encoding found from the first bytes; `none` if there are not enough. The flag tells that a byte order mark was found. -/
def detect (content : Bool) (enc : Option String) (b : ByteArray) (d : Enc) : Option (Enc × Bool) :=
  let is (n : String) := enc == some n
  if b.size < 2 then
    if is "UTF-16" || is "UTF-16LE" || is "UTF-16BE" then none
    else
      let c := b[0]!
      if (c ≥ 0xFE || c == 0xEF) && is "ISO-8859-1" && content then some (d, false)
      else if c ≥ 0xFE || c == 0xEF || c == 0 || c == 0x3C then none else some (d, false)
  else
    let (x, y) := (b[0]!, b[1]!)
    if x == 0xFE && y == 0xFF && !(is "ISO-8859-1" && content) then some (.utf16be, true)
    else if x == 0x3C && y == 0 && !((is "UTF-16BE" || is "UTF-16") && content) then some (.utf16le, false)
    else if x == 0xFF && y == 0xFE && !(is "ISO-8859-1" && content) then some (.utf16le, true)
    else if x == 0xEF && y == 0xBB && !(content && (is "ISO-8859-1" || is "UTF-16" || is "UTF-16LE" || is "UTF-16BE")) then
      if b.size == 2 then none else some (if b[2]! == 0xBF then .utf8 else d, b[2]! == 0xBF)
    else if x == 0 && !(content && is "UTF-16LE") then some (.utf16be, false)
    else if x != 0 && y == 0 && !content then some (.utf16le, false)
    else some (d, false)

/-- Converts what was received. -/
def convert (c : C) : BaseIO Unit := c.modify fun p =>
  match p.enc with
  | none => p
  | some e =>
    let (b, r) := e.decode p.raw
    let b := if p.final && !r.isEmpty then b.push 0xC2 else b
    { p with raw := r, half := r.size == 1, buf := if p.buf.isEmpty then b else p.buf ++ b }

-- ============================================================
-- Calls to the handlers
-- ============================================================

/-- Lines of `pyexpat.c` where the handlers are called, which tracebacks show. -/
def handlerLines : Array Nat := #[492, 546, 552, 357, 564, 702, 709, 714, 718, 722, 726, 730, 734, 739, 752, 762, 764, 581, 590, 658, 683, 691]

def callH (c : C) (i : Nat) (args : Array Value) : M Value := do
  let h := (← c.get).hs[i]!
  c.modify ({ · with inCb := true })
  try
    let r ← call h args
    c.modify ({ · with inCb := false })
    return r
  catch e =>
    c.modify fun p => { p with inCb := false, hs := Array.replicate 22 .none, dflt := none, finished := true, err := code "ABORTED", proc := .error, ev := p.ev.map (max · p.evEnd) }
    try (← addTrace.get) e (if i == 12 then "DefaultHandlerExpand" else (handlerNames[i]!.dropEnd 7).toString) "./Modules/pyexpat.c" handlerLines[i]! catch _ => pure ()
    throw e

/-- `flush_character_buffer`: the text is still there while the handler runs, which `buffer_used` shows. -/
def flush (c : C) : M Unit := do
  let p ← c.get
  if !p.textBuf || p.acc.isEmpty then return
  try if !unset p.hs[hText]! then discard <| callH c hText #[.str (str p.acc 0 p.acc.size)]
  finally c.modify ({ · with acc := .empty })

def interned (c : C) (s : String) : M Value := do
  let v := Value.str s
  match (← c.get).intern.prim with
  | .dict r => match ← dictGet? (← rdDict r) v with
    | some x => return x
    | none => dictSetR r v v; return v
  | _ => return v
def internedO (c : C) (s : Option String) : M Value := do match s with | some s => interned c s | none => return .none
def optS (s : Option String) : Value := match s with | some s => .str s | none => .none

def has (c : C) (i : Nat) : BaseIO Bool := return !unset (← c.get).hs[i]!
def fire (c : C) (i : Nat) (args : M (Array Value)) : M Value := do
  if (← c.get).pending.isSome then return .int 0
  flush c
  if ← has c i then
    let a ← try args catch e => c.modify ({ · with pending := some e, hs := Array.replicate 22 .none, dflt := none }); return .int 0
    callH c i a
  else return .int 1
/-- Handlers whose answer counts. -/
def ask (c : C) (i : Nat) (args : M (Array Value)) : M Bool := do
  let p ← c.get
  let r ← try fire c i args catch e =>
    c.modify ({ · with ev := p.ev, err := code (if i == hExternal then "EXTERNAL_ENTITY_HANDLING" else "NOT_STANDALONE") })
    throw e
  -- an answer that is no number is not a refusal
  try
    let n ← index r
    if n ≥ 2 ^ 63 || n < -(2 ^ 63) then raise "OverflowError" "Python int too large to convert to C long"
    return n != 0
  catch e => c.modify ({ · with pending := some e }); return true

/-- Documents that are not in UTF-8 are converted 1024 bytes at a time, which shows in the number of calls. -/
partial def pieces (c : C) (b : ByteArray) (s e : Nat) (f : Nat → Nat → M Unit) : M Unit := do
  let p ← c.get
  if e - s ≤ 1024 || !p.opened.isEmpty || (p.enc matches none | some .utf8 | some .ascii) then f s e
  else go s
where go (s : Nat) : M Unit := do
  let mut k := min e (s + 1024)
  while k < e && b[k]! &&& 0xC0 == 0x80 do k := k - 1
  f s k
  if k < e then go k

def dfltText (c : C) (b : ByteArray) (s e : Nat) : M Unit := do
  if (← c.get).dflt.isSome then pieces c b s e fun s e => do
    if let some i := (← c.get).dflt then discard <| fire c i do return #[.str (str b s e)]

/-- Character data; tells whether somebody takes it. -/
partial def textH (c : C) (b : ByteArray) (s e : Nat) (whole : Bool := false) : M Bool := do
  let p ← c.get
  if p.noText then return true
  if unset p.hs[hText]! then return false
  if p.pending.isSome then return true
  if !whole && e - s > 1024 then pieces c b s e fun s e => discard <| textH c b s e true; return true
  if !p.textBuf then discard <| callH c hText #[.str (str b s e)]
  else
    let n := e - s
    if p.acc.size + n > p.bufSize then flush c
    -- the handler may have changed everything
    if ← has c hText then
      if n > (← c.get).bufSize then discard <| callH c hText #[.str (str b s e)]
      else c.modify fun p => { p with acc := b.copySlice s p.acc p.acc.size n (exact := false) }
  return true
def textOr (c : C) (d : ByteArray) (b : ByteArray) (s e : Nat) : M Unit := do
  if !(← textH c d 0 d.size) then dfltText c b s e

def lines (s : String) : String := (s.replace "\r\n" "\n").replace "\r" "\n"
def newline : ByteArray := "\n".toUTF8

def reportPi (c : C) (b : ByteArray) (s e : Nat) (ns : Bool) : M Unit := do
  if !(← has c hPi) then dfltText c b s e; return
  let t := nameEnd ns b (s + 2)
  let mut d := t
  while d < e - 2 && isWs b[d]! do d := d + 1
  discard <| fire c hPi do return #[← interned c (str b (s + 2) t), .str (lines (str b d (e - 2)))]
def reportComment (c : C) (b : ByteArray) (s e : Nat) : M Unit := do
  if ← has c hComment then discard <| fire c hComment do return #[.str (lines (str b (s + 4) (e - 3)))]
  else dfltText c b s e

/-- Counts input: 0 not, 1 from the document, 2 from an entity. -/
def account (c : C) (t : Tok) (n : Nat) (kind : Nat) : X Unit := do
  if kind == 0 || n == 0 || (t matches .invalid | .partial_ | .partialChar | .none) then return
  let p ← c.get
  p.acct.modify fun a => if kind == 1 && p.root then { a with direct := a.direct + n } else { a with indirect := a.indirect + n }
  let a ← p.acct.get
  let mem := 4096 + 2 * a.direct
  if mem ≥ a.memThreshold && mem.toFloat / (max a.direct 1).toFloat > a.memFactor then fail (code "NO_MEMORY")
  if a.direct + a.indirect ≥ a.threshold then
    let f := if a.direct > 0 then (a.direct + a.indirect).toFloat / a.direct.toFloat else (22 + a.indirect).toFloat / 22
    if !(f ≤ a.factor) then fail (code "AMPLIFICATION_LIMIT_BREACH")

-- ============================================================
-- Values with references
-- ============================================================

def predefined : String → Option Char
  | "lt" => some '<' | "gt" => some '>' | "amp" => some '&' | "quot" => some '"' | "apos" => some '\'' | _ => none

def setEv (c : C) (main : Bool) (p : Nat) : BaseIO Unit := do if main then c.modify ({ · with ev := some p, evEnd := 0 })
/-- The same in the content, with the end of what is read there. -/
def setEvs (c : C) (main : Bool) (p n : Nat) : BaseIO Unit := do if main then c.modify ({ · with ev := some p, evEnd := n })

def closeEnt (e : Option (Cell Ent)) : BaseIO Unit := do if let some e := e then e.modify ({ · with open_ := false })

/-- Value of an attribute between two positions. Entities are read from a stack rather than by recursion. -/
partial def attValue (c : C) (b : ByteArray) (main : Bool) (s e : Nat) (cdata prolog : Bool) (kind : Nat) : X String := do
  let ns := (← c.get).ns
  let rec go (out : ByteArray) (x : Cx) (p : Nat) (main : Bool) (ent : Option (Cell Ent)) (rest : List (Cx × Nat × Bool × Option (Cell Ent))) : X ByteArray := do
    let r := attTok x p
    let n := if r.t == .trailingCr then p + 1 else r.n
    let kind := if ent.isSome then 2 else kind
    account c r.t (n - p) kind
    let lastSp := out.isEmpty || out[out.size - 1]! == 32
    match r.t with
    | .none =>
      closeEnt ent
      match rest with
      | [] => return out
      | (x, p, main, ent) :: rest => go out x p main ent rest
    | .invalid => setEv c main n; fail eInvalid
    | .charRef => match charRefNum x.b p n with
      | none => setEv c main p; fail (code "BAD_CHAR_REF")
      | some k => if !cdata && k == 32 && lastSp then go out x n main ent rest else go (out ++ (String.singleton (chrN k)).toUTF8) x n main ent rest
    | .dataChars => go (x.b.copySlice p out out.size (n - p) (exact := false)) x n main ent rest
    | .trailingCr | .valueS | .dataNewline => if !cdata && lastSp then go out x n main ent rest else go (out.push 32) x n main ent rest
    | .entityRef =>
      let name := str x.b (p + 1) (n - 1)
      if let some ch := predefined name then
        account c r.t 1 2
        return ← go (out.push ch.toNat.toUInt8) x n main ent rest
      let q ← c.get
      let d ← q.dtd.get
      let found := d.general[name]?
      let check := if prolog then q.st.documentEntity && (if d.standalone then q.opened.isEmpty else !d.hasParamRefs) else !d.hasParamRefs || d.standalone
      match found with
      | none => if check then fail (code "UNDEFINED_ENTITY") else go out x n main ent rest
      | some r =>
        let f ← r.get
        if check && !f.isInternal then fail (code "ENTITY_DECLARED_IN_PE")
        if f.open_ then setEv c main p; fail (code "RECURSIVE_ENTITY_REF")
        if f.notation_.isSome then setEv c main p; fail (code "BINARY_ENTITY_REF")
        match f.text with
        | none => setEv c main p; fail (code "ATTRIBUTE_EXTERNAL_ENTITY_REF")
        | some t =>
          r.modify ({ · with open_ := true })
          go out { b := t, e := t.size, ns } 0 false (some r) ((x, n, main, ent) :: rest)
    | _ => setEv c main p; fail eInvalid
  let out ← go .empty { b, e, ns } s main none []
  return str out 0 (if !cdata && !out.isEmpty && out[out.size - 1]! == 32 then out.size - 1 else out.size)

def skipRest (d : Cell Dtd) : BaseIO Unit := d.modify fun d => { d with keepProcessing := d.standalone }

/-- Value of an entity, added to the pool of the DTD. -/
partial def entValue (c : C) (b : ByteArray) (main : Bool) (s e : Nat) (kind : Nat) : X Unit := do
  let p0 ← c.get
  let d := p0.dtd
  let add (f : ByteArray → ByteArray) : BaseIO Unit := d.modify fun d => { d with pool := f d.pool }
  let rec go (x : Cx) (p : Nat) (main : Bool) (ent : Option (Cell Ent)) (rest : List (Cx × Nat × Bool × Option (Cell Ent))) : X Unit := do
    let r := valTok x p
    let n := if r.t == .trailingCr then p + 1 else r.n
    account c r.t (n - p) (if ent.isSome then 2 else kind)
    match r.t with
    | .none =>
      closeEnt ent
      match rest with
      | [] => return
      | (x, p, main, ent) :: rest => go x p main ent rest
    | .invalid => setEv c main n; fail eInvalid
    | .entityRef | .dataChars => add (fun o => x.b.copySlice p o o.size (n - p) (exact := false)); go x n main ent rest
    | .trailingCr | .dataNewline => add (·.push 10); go x n main ent rest
    | .charRef => match charRefNum x.b p n with
      | none => setEv c main p; fail (code "BAD_CHAR_REF")
      | some k => add (· ++ (String.singleton (chrN k)).toUTF8); go x n main ent rest
    | .paramEntityRef =>
      let q ← c.get
      if main && !q.isPE then
        -- not allowed inside declarations of the document itself
        setEv c true p
        fail (code "PARAM_ENTITY_REF")
      match (← d.get).params[str x.b (p + 1) (n - 1)]? with
      | none => skipRest d; go x n main ent rest
      | some r =>
        let f ← r.get
        if f.open_ || (match q.declEnt with | some z => z.ref.addr == r.ref.addr | none => false) then setEv c main p; fail (code "RECURSIVE_ENTITY_REF")
        if f.sysid.isSome then
          if ← has c hExternal then
            d.modify ({ · with paramRead := false })
            r.modify ({ · with open_ := true })
            let ok ← ask c hExternal do return #[.none, ← internedO c f.base, ← internedO c f.sysid, ← internedO c f.pubid]
            r.modify ({ · with open_ := false })
            if !ok then fail (code "EXTERNAL_ENTITY_HANDLING")
            if !(← d.get).paramRead then skipRest d
          else skipRest d
          go x n main ent rest
        else
          r.modify ({ · with open_ := true })
          let t := f.text.getD .empty
          go { b := t, e := t.size, ns := x.ns } 0 false (some r) ((x, n, main, ent) :: rest)
    | _ => setEv c main p; fail eInvalid
  let old := p0.st.inEntityValue
  c.modify fun p => { p with st := { p.st with inEntityValue := true } }
  match ← attempt (go { b, e, ns := p0.ns } s main none []) with
  | .ok _ => c.modify fun p => { p with st := { p.st with inEntityValue := old } }
  | .error n => c.modify fun p => { p with st := { p.st with inEntityValue := old } }; fail n

-- ============================================================
-- Namespaces and attributes
-- ============================================================

def xmlUri := "http://www.w3.org/XML/1998/namespace"
def xmlnsUri := "http://www.w3.org/2000/xmlns/"

/-- Binds a prefix (`""`: the default one). -/
def bind (c : C) (pre : String) (uri : String) (tell : Bool) : X Unit := do
  if uri.isEmpty && pre != "" then fail (code "UNDECLARING_PREFIX")
  if pre == "xmlns" then fail (code "RESERVED_PREFIX_XMLNS")
  let p ← c.get
  if let some s := p.sep then
    if uri.contains s && !(s.isAlphanum || "%-._~:/?#[]@!$&'()*+,;=".contains s) then fail eSyntax
  if pre == "xml" && uri != xmlUri then fail (code "RESERVED_PREFIX_XML")
  if pre != "xml" && uri == xmlUri then fail (code "RESERVED_NAMESPACE_URI")
  if uri == xmlnsUri then fail (code "RESERVED_NAMESPACE_URI")
  let v := if uri.isEmpty then none else some uri
  c.modify fun p => { p with binds := p.binds.insert pre (v :: p.binds.getD pre []) }
  if tell && (← has c hStartNs) then
    discard <| fire c hStartNs do return #[← internedO c (if pre.isEmpty then none else some pre), ← internedO c v]

def unbind (c : C) (l : List String) : M Unit := do
  for pre in l do
    if ← has c hEndNs then discard <| fire c hEndNs do return #[← internedO c (if pre.isEmpty then none else some pre)]
    c.modify fun p => { p with binds := p.binds.insert pre ((p.binds.getD pre []).drop 1) }

def splitName (s : String) : Option (String × String) :=
  let l := s.splitOn ":"
  match l with | [_] => none | a :: r => some (a, ":".intercalate r) | [] => none

/-- `uri SEP local`, with `SEP prefix` when prefixes are wanted. -/
def expand (p : P) (uri loc pre : String) : String :=
  let s := match p.sep with | some c => String.singleton c | none => ""
  if p.useTriplets && !pre.isEmpty && p.sep.isSome then uri ++ s ++ loc ++ s ++ pre else uri ++ s ++ loc

/-- Attributes of a start tag, with the defaults of the DTD; the expanded name of the element; the prefixes bound. On an error
the prefixes bound so far are in the first cell. -/
partial def startAtts (c : C) (b : ByteArray) (main : Bool) (s e : Nat) (name : String) (bound : Cell (List String)) : X (String × Array (String × String)) := do
  let p ← c.get
  let el := (← p.dtd.get).elems[name]?.getD {}
  let mut out : Array (String × String) := #[]
  let mut seen : Std.HashSet String := {}
  let mut prefixed := false
  let mut i := nameEnd p.ns b (s + 1)
  repeat
    while i < e && isWs b[i]! do i := i + 1
    if i ≥ e || b[i]! == 62 || b[i]! == 47 then break
    let a := i
    i := nameEnd p.ns b i
    let n := str b a i
    while b[i]! != 34 && b[i]! != 39 do i := i + 1
    let q := b[i]!
    let v0 := i + 1
    i := v0
    let mut plain := true
    while b[i]! != q do
      if b[i]! == 38 || (b[i]! < 32) then plain := false
      i := i + 1
    if seen.contains n then setEv c main a; fail (code "DUPLICATE_ATTRIBUTE")
    seen := seen.insert n
    let cdata := match el.atts.find? (·.name == n) with | some d => d.cdata | none => true
    let v ← if plain && cdata then pure (str b v0 i) else attValue c b main v0 i cdata false 0
    i := i + 1
    if p.ns && n == "xmlns" then bind c "" v true; bound.modify ("" :: ·)
    else if p.ns && n.startsWith "xmlns:" then let pre := (n.drop 6).toString; bind c pre v true; bound.modify (pre :: ·)
    else
      if p.ns && n.contains ':' then prefixed := true
      out := out.push (n, v)
  c.modify ({ · with specCount := out.size })
  for d in el.atts do
    if let some v := d.value then
      if !seen.contains d.name then
        seen := seen.insert d.name
        let n := d.name
        if p.ns && n == "xmlns" then bind c "" v true; bound.modify ("" :: ·)
        else if p.ns && n.startsWith "xmlns:" then let pre := (n.drop 6).toString; bind c pre v true; bound.modify (pre :: ·)
        else
          if p.ns && n.contains ':' then prefixed := true
          out := out.push (n, v)
  if !p.ns then return (name, out)
  let p ← c.get
  if prefixed then
    let mut full : Std.HashSet (String × String) := {}
    for (n, v) in out, k in [0 : out.size] do
      if let some (pre, loc) := splitName n then
        let some (some uri) := (p.binds.getD pre []).head? | fail (code "UNBOUND_PREFIX")
        if full.contains (uri, loc) then fail (code "DUPLICATE_ATTRIBUTE")
        full := full.insert (uri, loc)
        out := out.set! k (expand p uri loc pre, v)
  match splitName name with
  | some (pre, loc) =>
    let some (some uri) := (p.binds.getD pre []).head? | fail (code "UNBOUND_PREFIX")
    return (expand p uri loc pre, out)
  | none => match (p.binds.getD "" []).head? with
    | some (some uri) => return (expand p uri name "", out)
    | _ => return (name, out)

def startElement (c : C) (name : String) (atts : Array (String × String)) : M Unit := do
  discard <| fire c hStart do
    let p ← c.get
    let atts := if p.specified then atts.extract 0 p.specCount else atts
    if p.ordered then
      let mut l := #[]
      for (n, v) in atts do l := (l.push (← interned c n)).push (.str v)
      return #[← interned c name, ← mkList l]
    let mut d := Dict.empty
    for (n, v) in atts do d ← dictSet d (← interned c n) (.str v)
    return #[← interned c name, ← mkDict d]

-- ============================================================
-- Content
-- ============================================================

/-- Goes on with the entity that was just opened. -/
def openEntity (c : C) (e : Cell Ent) (between : Bool) : BaseIO Unit := do
  e.modify ({ · with open_ := true })
  c.modify fun p => { p with evEnd := 0, opened := { ent := e, level := p.tags.size, between } :: p.opened, proc := .internal, reenter := true }

def context (c : C) : BaseIO String := do
  let p ← c.get
  let mut out : Array String := #[]
  for (pre, l) in (p.binds.toArray.qsort (·.1 < ·.1)) do if let some (some u) := l.head? then out := out.push s!"{pre}={u}"
  for (n, e) in (← p.dtd.get).general do if (← e.get).open_ then out := out.push n
  return "\x0c".intercalate out.toList

/-- Position after a CDATA section, or `none` when it is not finished, with where to go on. -/
partial def doCdata (c : C) (x : Cx) (main : Bool) (s : Nat) (more : Bool) (kind : Nat) : X (Bool × Nat) := do
  let r := cdataTok x s
  setEvs c main s (if r.t matches .dataNewline | .dataChars then r.n else 0)
  account c r.t (r.n - s) kind
  match r.t with
  | .cdataClose =>
    if ← has c hEndCdata then discard <| fire c hEndCdata (return #[]) else dfltText c x.b s r.n
    setEv c main r.n
    return (true, r.n)
  | .dataNewline => textOr c newline x.b s r.n; doCdata c x main r.n more kind
  | .dataChars => if !(← textH c x.b s r.n) then dfltText c x.b s r.n
                  doCdata c x main r.n more kind
  | .invalid => setEv c main r.n; fail eInvalid
  | .partialChar => if more then return (false, s) else fail ePartialChar
  | _ => if more then return (false, s) else fail (code "UNCLOSED_CDATA_SECTION")

/-- White space, comments and processing instructions after the document. -/
partial def doEpilog (c : C) (s : Nat) : X Nat := do
  let p ← c.get
  let r := prologTok { b := p.buf, e := p.buf.size, ns := p.ns } s
  c.modify ({ · with proc := .epilog, ev := some s, evEnd := if r.open_ then 0 else r.n })
  account c r.t (r.n - s) 1
  match r.t with
  | .prologS => dfltText c p.buf s r.n; if r.open_ then return r.n else doEpilog c r.n
  | .none => return s
  | .pi => reportPi c p.buf s r.n p.ns; doEpilog c r.n
  | .comment => reportComment c p.buf s r.n; doEpilog c r.n
  | .invalid => c.modify ({ · with ev := some r.n }); fail eInvalid
  | .partial_ => if p.final then fail eUnclosed else return s
  | .partialChar => if p.final then fail ePartialChar else return s
  | _ => fail (code "JUNK_AFTER_DOC_ELEMENT")

partial def doContent (c : C) (level : Nat) (x : Cx) (main : Bool) (s : Nat) (more : Bool) (kind : Nat) : X Nat := do
  let r := contentTok x s
  let n := r.n
  setEvs c main s n
  account c r.t (if r.t matches .trailingRsqb | .trailingCr then if more then 0 else x.e - s else n - s) kind
  let next (_ : Unit) : X Nat := do if (← c.get).reenter then return n else doContent c level x main n more kind
  let done (e : Nat) : X Nat := do
    if level == 0 then fail eNoElements
    if (← c.get).tags.size + (← depth0 c) != level then fail eAsync
    return e
  let closed (_ : Unit) : X Nat := do
    if (← c.get).tags.size + (← depth0 c) == 0 then
      if main && !(← c.get).reenter then doEpilog c n
      else
        c.modify ({ · with proc := .epilog })
        return n
    else next ()
  match r.t with
  | .trailingCr => if more then return s else textOr c newline x.b s x.e; setEv c main x.e; done x.e
  | .none =>
    if more then return s
    if level > 0 then
      if (← c.get).tags.size + (← depth0 c) != level then fail eAsync
      return s
    fail eNoElements
  | .invalid => setEv c main n; fail eInvalid
  | .partial_ => if more then return s else fail eUnclosed
  | .partialChar => if more then return s else fail ePartialChar
  | .entityRef =>
    let name := str x.b (s + 1) (n - 1)
    if let some ch := predefined name then
      account c r.t 1 2
      textOr c (String.singleton ch).toUTF8 x.b s n
      return ← next ()
    let p ← c.get
    let d ← p.dtd.get
    match d.general[name]? with
    | none =>
      if !d.hasParamRefs || d.standalone then fail (code "UNDEFINED_ENTITY")
      if ← has c hSkipped then discard <| fire c hSkipped do return #[← interned c name, .int 0]
      else dfltText c x.b s n
      next ()
    | some r =>
      let f ← r.get
      if (!d.hasParamRefs || d.standalone) && !f.isInternal then fail (code "ENTITY_DECLARED_IN_PE")
      if f.open_ then fail (code "RECURSIVE_ENTITY_REF")
      if f.notation_.isSome then fail (code "BINARY_ENTITY_REF")
      if f.text.isSome then
        if !p.expand then
          if ← has c hSkipped then discard <| fire c hSkipped do return #[← interned c name, .int 0]
          else dfltText c x.b s n
        else openEntity c r false
      else if ← has c hExternal then
        r.modify ({ · with open_ := true })
        let ctx ← context c
        r.modify ({ · with open_ := false })
        if !(← ask c hExternal do return #[.str ctx, ← internedO c f.base, ← internedO c f.sysid, ← internedO c f.pubid]) then
          fail (code "EXTERNAL_ENTITY_HANDLING")
      else dfltText c x.b s n
      next ()
  | .startTag =>
    let raw := str x.b (s + 1) (nameEnd x.ns x.b (s + 1))
    let bound ← mkCell ([] : List String)
    let (name, atts) ← startAtts c x.b main s n raw bound
    c.modifyGet (fun p => ((), { p with tags := p.tags.push { raw, name, binds := [] } }))
    let bs ← bound.get
    if !bs.isEmpty then c.modify fun p => { p with tags := p.tags.pop.push { raw, name, binds := bs } }
    if ← has c hStart then startElement c name atts else dfltText c x.b s n
    next ()
  | .emptyTag =>
    let raw := str x.b (s + 1) (nameEnd x.ns x.b (s + 1))
    let bound ← mkCell ([] : List String)
    let (name, atts) ← match ← attempt (startAtts c x.b main s n raw bound) with
      | .ok r => pure r
      | .error n => unbind c (← bound.get); fail n
    let (h1, h2) := (← has c hStart, ← has c hEnd)
    if h1 then startElement c name atts
    if h2 then
      if h1 then setEv c main n
      discard <| fire c hEnd do return #[← interned c name]
    if !h1 && !h2 then dfltText c x.b s n
    unbind c (← bound.get)
    closed ()
  | .endTag =>
    let p ← c.get
    if p.tags.size + (← depth0 c) == level || p.tags.isEmpty then fail eAsync
    let t := p.tags.back!
    let raw := str x.b (s + 2) (nameEnd x.ns x.b (s + 2))
    if raw != t.raw then
      setEv c main (s + 2)
      fail 7
    c.modify fun p => { p with tags := p.tags.pop }
    if ← has c hEnd then discard <| fire c hEnd do return #[← interned c t.name] else dfltText c x.b s n
    unbind c t.binds
    closed ()
  | .charRef =>
    let some k := charRefNum x.b s n | fail (code "BAD_CHAR_REF")
    textOr c (String.singleton (chrN k)).toUTF8 x.b s n
    next ()
  | .xmlDecl => fail (code "MISPLACED_XML_PI")
  | .dataNewline => textOr c newline x.b s n; next ()
  | .cdataOpen =>
    if main then c.modify ({ · with evEnd := let q := cdataTok x n; if q.t matches .dataNewline | .dataChars then q.n else n })
    if ← has c hStartCdata then discard <| fire c hStartCdata (return #[]) else dfltText c x.b s n
    let (closed, n) ← doCdata c x main n more kind
    if closed then doContent c level x main n more kind
    else
      c.modify ({ · with proc := .cdata })
      return n
  | .trailingRsqb =>
    if more then return s
    if !(← textH c x.b s x.e) then dfltText c x.b s x.e
    if level == 0 then setEv c main x.e
    done x.e
  | .dataChars => if !(← textH c x.b s n) then dfltText c x.b s n
                  next ()
  | .pi => reportPi c x.b s n x.ns; next ()
  | .comment => reportComment c x.b s n; next ()
  | _ => dfltText c x.b s n; next ()
where
  /-- An external entity starts one level down. -/
  depth0 (c : C) : BaseIO Nat := return if (← c.get).root then 0 else 1

def content (c : C) (s : Nat) : X Nat := do
  let p ← c.get
  c.modify ({ · with proc := if p.root then .content else .entContent })
  doContent c (if p.root then 0 else 1) { b := p.buf, e := p.buf.size, ns := p.ns } true s (!p.final) (if p.root then 1 else 2)

-- ============================================================
-- XML declaration
-- ============================================================

structure Decl where
  version : Option String := none
  enc : Option (String × Nat) := none
  standalone : Int := -1

/-- Declaration between two positions, or where it is wrong. -/
partial def parseDecl (b : ByteArray) (text : Bool) (s e : Nat) : Except Nat Decl := do
  let e := e - 2
  let ws (p : Nat) : Bool := p < e && isWs b[p]!
  let rec skip (p : Nat) : Nat := if ws p then skip (p + 1) else p
  -- `none` at the end, or name, start and end of the value
  let attr (p : Nat) : Except Nat (Option (Nat × Nat × Nat × Nat) × Nat) := do
    if p == e then return (none, p)
    if !ws p then throw p
    let p := skip p
    if p == e then return (none, p)
    let mut q := p
    while q < e && b[q]! != 61 && !isWs b[q]! do
      if b[q]! ≥ 0x80 then throw q
      q := q + 1
    if q ≥ e then throw q
    let nEnd := q
    q := skip q
    if q ≥ e || b[q]! != 61 then throw q
    if q == p then throw q
    q := skip (q + 1)
    if q ≥ e || !(b[q]! == 34 || b[q]! == 39) then throw q
    let o := b[q]!
    let v := q + 1
    q := v
    while q < e && b[q]! != o do
      let ch := b[q]!
      if !(isAl ch || isDig ch || ch == 46 || ch == 45 || ch == 95) then throw q
      q := q + 1
    if q ≥ e then throw q
    return (some (p, nEnd, v, q), q + 1)
  let mut d : Decl := {}
  let (r, p) ← attr (s + 5)
  let some r := r | throw p
  let mut cur := r
  let mut p := p
  let (n0, n1, v0, v1) := cur
  if same b n0 n1 "version" then
    d := { d with version := some (str b v0 v1) }
    if v0 == v1 then throw v0
    if !(v1 - v0 ≥ 3 && b[v0]! == 49 && b[v0 + 1]! == 46 && (List.range (v1 - v0 - 2)).all fun i => isDig b[v0 + 2 + i]!) then throw v0
    let (r, q) ← attr p
    p := q
    match r with
    | none => if text then throw p else return d
    | some r => cur := r
  else if !text then throw n0
  let (n0, n1, v0, v1) := cur
  if same b n0 n1 "encoding" then
    if !isAl b[v0]! then throw v0
    d := { d with enc := some (str b v0 v1, v0) }
    let (r, q) ← attr p
    p := q
    match r with
    | none => return d
    | some r => cur := r
  let (n0, n1, v0, v1) := cur
  if !same b n0 n1 "standalone" || text then throw n0
  if same b v0 v1 "yes" then d := { d with standalone := 1 }
  else if same b v0 v1 "no" then d := { d with standalone := 0 }
  else throw v0
  let q := skip p
  if q != e then throw q
  return d

def xmlDecl (c : C) (text : Bool) (s n : Nat) : X Unit := do
  account c .xmlDecl (n - s) 1
  let p ← c.get
  match parseDecl p.buf text s n with
  | .error at' => c.modify ({ · with ev := some at' }); fail (code (if text then "TEXT_DECL" else "XML_DECL"))
  | .ok d =>
    if !text && d.standalone == 1 then
      p.dtd.modify ({ · with standalone := true })
      if p.peParsing == 1 then c.modify ({ · with peParsing := 0 })
    if ← has c hXmlDecl then discard <| fire c hXmlDecl do return #[optS d.version, optS (d.enc.map (·.1)), .int d.standalone]
    else dfltText c p.buf s n
    if p.encName.isNone then
      if let some (name, at') := d.enc then
        let wide := (p.enc.map Enc.wide).getD false
        let wrong : X Unit := do c.modify ({ · with ev := some at' }); fail (code "INCORRECT_ENCODING")
        let known := knownEnc name
        let new : Option Enc ← match known with
          | some "UTF-16" => if wide then pure none else do wrong; pure none
          | some k =>
            let new := encOf k
            if new.wide != wide || (wide && ((p.enc.getD .utf8) matches .utf16be) != (new matches .utf16be)) then wrong
            pure (some new)
          | none => match ← attempt (pyEnc name) with
            | .ok e => if wide then wrong
                       pure (some e)
            | .error e => c.modify ({ · with ev := some at' }); fail e
        if let some new := new then if !wide then
          -- so far the text was taken for UTF-8, which left it unchanged
          moveTo c n
          c.modify fun p => { p with enc := some new, raw := p.buf.extract n p.buf.size, buf := p.buf.extract 0 n }
          convert c

-- ============================================================
-- Prolog
-- ============================================================

def publicId? (b : ByteArray) (s e : Nat) : Option Nat := Id.run do
  for i in [s + 1 : e - 1] do
    let ch := b[i]!
    if !(isAl ch || isDig ch || ch == 32 || ch == 10 || ch == 13 || "-'()+,./:=?;!*#@$_%".toUTF8.toList.contains ch) then return some i
  return none
/-- Runs of white space become one space. -/
def normPublic (s : String) : String := " ".intercalate ((s.split fun c => c == ' ' || c == '\n' || c == '\r').toStringList.filter (!·.isEmpty))

def getEnt (m : Std.HashMap String (Cell Ent)) (n : String) (isParam : Bool) : BaseIO (Cell Ent × Std.HashMap String (Cell Ent)) := do
  match m[n]? with
  | some e => return (e, m)
  | none =>
    let e ← mkCell ({ name := n, isParam } : Ent)
    return (e, m.insert n e)
/-- The external subset is an entity named `#`. -/
def extSubset (c : C) : BaseIO (Cell Ent) := do
  let d := (← c.get).dtd
  let (e, m) ← getEnt (← d.get).params "#" true
  d.modify ({ · with params := m })
  return e

def notStandalone (c : C) : X Unit := do
  if !(← (← c.get).dtd.get).standalone && (← has c hNotStandalone) then
    if !(← ask c hNotStandalone (return #[])) then fail (code "NOT_STANDALONE")

/-- Reads the external subset; tells whether something was read. -/
def readSubset (c : C) (setBase : Bool) : X Bool := do
  let p ← c.get
  if p.peParsing == 0 || !(← has c hExternal) then return true
  let e ← extSubset c
  if setBase then e.modify ({ · with base := p.base })
  p.dtd.modify ({ · with paramRead := false })
  let f ← e.get
  if !(← ask c hExternal do return #[.none, ← internedO c f.base, ← internedO c f.sysid, ← internedO c f.pubid]) then fail (code "EXTERNAL_ENTITY_HANDLING")
  if (← p.dtd.get).paramRead then notStandalone c; return true
  return false

def defineAttr (c : C) (value : Option String) (isId : Bool) : BaseIO Unit := do
  let p ← c.get
  p.dtd.modify fun d =>
    let el := d.elems[p.declEl]?.getD {}
    if (value.isSome || isId) && el.atts.any (·.name == p.declAtt) then d else
      let el := { el with atts := el.atts.push { name := p.declAtt, cdata := p.declCdata, value }, hasId := el.hasId || isId }
      { d with elems := d.elems.insert p.declEl el }

def fireAttlist (c : C) (value : Option String) (req : Bool) : M Unit := do
  let p ← c.get
  let ty := if p.declType.startsWith "(" || p.declType.startsWith "NO" then p.declType ++ ")" else p.declType
  discard <| fire c hAttlist do return #[← interned c p.declEl, ← interned c p.declAtt, .str ty, optS value, .int (if req then 1 else 0)]

/-- Rest of an `IGNORE` section: position after it if it is finished, else where to go on. -/
def doIgnore (c : C) (x : Cx) (main : Bool) (s : Nat) (more : Bool) : X (Bool × Nat) := do
  setEv c main s
  let r := ignoreTok x s
  match r.t with
  | .ignoreSect => dfltText c x.b s r.n; return (true, r.n)
  | .invalid => setEv c main r.n; fail eInvalid
  | .partialChar => if more then return (false, s) else fail ePartialChar
  | _ => if more then return (false, s) else fail eSyntax

/-- Token of a prolog, or the mark before the document. -/
def nextTok (c : C) (x : Cx) (main : Bool) (s : Nat) : BaseIO R := do
  if main && s == 0 && (← c.get).bom then return { t := .bom, n := 3 }
  return prologTok x s

mutual
partial def doProlog (c : C) (x : Cx) (main : Bool) (s : Nat) (r : R) (more closing : Bool) (kind : Nat) : X Nat := do
  setEv c main s
  let p ← c.get
  let mut r := r
  if (r.t matches .invalid | .partial_ | .partialChar | .none) || r.open_ then
    if more && r.t != .invalid then return s
    match r.t with
    | .invalid => setEv c main r.n; fail eInvalid
    | .partial_ => fail eUnclosed
    | .partialChar => fail ePartialChar
    | .prologS => pure ()
    | .none =>
      if !main && !((p.opened.head?.map (·.between)).getD false) then return s
      if p.isPE || !main then
        if (role p.st .none x.b x.e x.e).1 == .error then fail (code "INCOMPLETE_PE")
        return s
      fail eNoElements
    | _ => r := { r with n := x.e }
  let b := x.b
  let n := r.n
  let t := r.t
  let (ro, st) := role p.st t b s n
  c.modify ({ · with st })
  if !(ro matches .instanceStart | .xmlDecl | .textDecl) then account c t (n - s) kind
  let dtd := p.dtd
  let keep := (← dtd.get).keepProcessing
  let hAtt := keep && !unset p.hs[hAttlist]!
  let hEnt := !unset p.hs[hEntity]!
  let hEl := !unset p.hs[hElement]!
  let tok := str b s n
  let inner := str b (s + 1) (n - 1)
  let mut quiet := false
  let mut x := x
  let mut n := n
  match ro with
  | .xmlDecl | .textDecl =>
    xmlDecl c (ro == .textDecl) s n
    let p ← c.get
    x := { x with b := p.buf, e := p.buf.size }
    quiet := true
  | .doctypeName =>
    c.modify ({ · with docPub := none, docSys := none, hasSys := false })
    if ← has c hStartDoctype then c.modify ({ · with docName := some tok }); quiet := true
  | .doctypeInternalSubset => if ← has c hStartDoctype then
      discard <| fire c hStartDoctype do return #[← internedO c p.docName, ← internedO c p.docSys, ← internedO c p.docPub, .int 1]
      c.modify ({ · with docName := none })
      quiet := true
  | .doctypePublicId | .entityPublicId =>
    if ro == .doctypePublicId then
      c.modify ({ · with foreign := false })
      let e ← extSubset c
      c.modify ({ · with declEnt := some e })
      dtd.modify ({ · with hasParamRefs := true })
    if let some k := publicId? b s n then setEv c main k; fail ePublicId
    let id := normPublic inner
    if ro == .doctypePublicId && (← has c hStartDoctype) then c.modify ({ · with docPub := some id }); quiet := true
    if keep then if let some e := (← c.get).declEnt then
      e.modify ({ · with pubid := some id })
      if hEnt && ro == .entityPublicId then quiet := true
  | .doctypeClose =>
    if !closing then fail eInvalid
    if p.docName.isSome && (← has c hStartDoctype) then
      discard <| fire c hStartDoctype do return #[← internedO c p.docName, ← internedO c p.docSys, ← internedO c p.docPub, .int 0]
      quiet := true
    if p.hasSys || p.foreign then
      let had := (← dtd.get).hasParamRefs
      dtd.modify ({ · with hasParamRefs := true })
      let read ← readSubset c p.foreign
      if !read && !p.hasSys then dtd.modify ({ · with hasParamRefs := had })
      c.modify ({ · with foreign := false })
    if ← has c hEndDoctype then discard <| fire c hEndDoctype (return #[]); quiet := true
  | .instanceStart =>
    -- last chance to read the DTD given by the application
    if p.foreign then
      let had := (← dtd.get).hasParamRefs
      dtd.modify ({ · with hasParamRefs := true })
      if !(← readSubset c true) then dtd.modify ({ · with hasParamRefs := had })
    return ← content c s
  | .attlistElementName =>
    c.modify ({ · with declEl := tok })
    quiet := hAtt
  | .attributeName =>
    c.modify ({ · with declAtt := tok, declCdata := false, declType := "", declId := false })
    quiet := hAtt
  | .attributeType i =>
    c.modify ({ · with declType := attTypes[i]!, declCdata := i == 0, declId := i == 1 })
    quiet := hAtt
  | .attributeEnumValue | .attributeNotationValue => if hAtt then
      let pre := if !p.declType.isEmpty then "|" else if ro == .attributeNotationValue then "NOTATION(" else "("
      c.modify ({ · with declType := p.declType ++ pre ++ tok })
      quiet := true
  | .impliedAttributeValue | .requiredAttributeValue => if keep then
      defineAttr c none p.declId
      if hAtt && !p.declType.isEmpty then fireAttlist c none (ro == .requiredAttributeValue); quiet := true
  | .defaultAttributeValue | .fixedAttributeValue => if keep then
      let v ← attValue c b main (s + 1) (n - 1) p.declCdata true 0
      defineAttr c (some v) false
      if hAtt && !p.declType.isEmpty then fireAttlist c (some v) (ro == .fixedAttributeValue); quiet := true
  | .entityValue => if keep then
      let old := (← dtd.get).pool
      dtd.modify ({ · with pool := .empty })
      let res ← attempt (entValue c b main (s + 1) (n - 1) 0)
      let v := (← dtd.get).pool
      dtd.modify ({ · with pool := old })
      if let some e := p.declEnt then
        e.modify ({ · with text := some v })
        if hEnt then
          let f ← e.get
          discard <| fire c hEntity do return #[← interned c f.name, .int (if f.isParam then 1 else 0), .str (str v 0 v.size), ← internedO c p.base, .none, .none, .none]
          quiet := true
      if let .error e := res then fail e
  | .doctypeSystemId | .entitySystemId =>
    if ro == .doctypeSystemId then
      c.modify ({ · with foreign := false, hasSys := true })
      dtd.modify ({ · with hasParamRefs := true })
      if ← has c hStartDoctype then c.modify ({ · with docSys := some inner }); quiet := true
      if p.peParsing == 0 then notStandalone c
      if p.declEnt.isNone then
        let e ← extSubset c
        e.modify ({ · with pubid := none })
        c.modify ({ · with declEnt := some e })
    if keep then if let some e := (← c.get).declEnt then
      e.modify ({ · with sysid := some inner, base := p.base })
      if hEnt && ro == .entitySystemId then quiet := true
  | .entityComplete => if keep && hEnt then if let some e := p.declEnt then
      let f ← e.get
      discard <| fire c hEntity do return #[← interned c f.name, .int (if f.isParam then 1 else 0), .none, ← internedO c f.base, ← internedO c f.sysid, ← internedO c f.pubid, .none]
      quiet := true
  | .entityNotationName => if keep then if let some e := p.declEnt then
      e.modify ({ · with notation_ := some tok })
      let f ← e.get
      if ← has c hUnparsed then
        discard <| fire c hUnparsed do return #[← interned c f.name, ← internedO c f.base, ← internedO c f.sysid, ← internedO c f.pubid, ← interned c tok]
        quiet := true
      else if hEnt then
        discard <| fire c hEntity do return #[← interned c f.name, .int 0, .none, ← internedO c f.base, ← internedO c f.sysid, ← internedO c f.pubid, ← interned c tok]
        quiet := true
  | .generalEntityName | .paramEntityName =>
    c.modify ({ · with declEnt := none })
    let par := ro == .paramEntityName
    if keep && (par || (predefined tok).isNone) then
      let d ← dtd.get
      if !(if par then d.params else d.general).contains tok then
        let e ← mkCell ({ name := tok, isParam := par, isInternal := p.root && p.opened.isEmpty } : Ent)
        dtd.modify fun d => if par then { d with params := d.params.insert tok e } else { d with general := d.general.insert tok e }
        c.modify ({ · with declEnt := some e })
        quiet := hEnt
  | .notationName =>
    c.modify ({ · with notPub := none, notName := none })
    if ← has c hNotation then c.modify ({ · with notName := some tok }); quiet := true
  | .notationPublicId =>
    if let some k := publicId? b s n then setEv c main k; fail ePublicId
    if p.notName.isSome then c.modify ({ · with notPub := some (normPublic inner) }); quiet := true
  | .notationSystemId | .notationNoSystemId =>
    let sys := if ro == .notationSystemId then some inner else none
    if p.notName.isSome && (sys.isSome || p.notPub.isSome) && (← has c hNotation) then
      discard <| fire c hNotation do return #[← internedO c p.notName, ← internedO c p.base, ← internedO c sys, ← internedO c p.notPub]
      quiet := true
  | .error => match t with
    | .paramEntityRef => fail (code "PARAM_ENTITY_REF")
    | .xmlDecl => fail (code "MISPLACED_XML_PI")
    | _ => fail eSyntax
  | .ignoreSect =>
    dfltText c b s n
    quiet := true
    let (done, k) ← doIgnore c x main n more
    if !done then
      c.modify ({ · with proc := .ignore })
      return k
    n := k
  | .groupOpen =>
    let l := st.level
    p.groups.modify fun g => if l < g.size then g.set! l ' ' else (g ++ Array.replicate (l - g.size) ' ').push ' '
    if (← dtd.get).inElem then
      dtd.modify fun d => { d with model := d.model.push (6, #[]), deep := max d.deep l }
      quiet := hEl
  | .groupSequence =>
    if (← p.groups.get)[st.level]! == '|' then fail eSyntax
    p.groups.modify (·.set! st.level ',')
    if (← dtd.get).inElem then quiet := hEl
  | .groupChoice =>
    if (← p.groups.get)[st.level]! == ',' then fail eSyntax
    let d ← dtd.get
    if d.inElem && (← p.groups.get)[st.level]! == ' ' && (match d.model.back? with | some (ty, _) => ty != 3 | none => false) then
      dtd.modify fun d => match d.model.back? with | some (_, l) => { d with model := d.model.pop.push (5, l) } | none => d
      quiet := hEl
    p.groups.modify (·.set! st.level '|')
  | .paramEntityRef | .innerParamEntityRef =>
    dtd.modify ({ · with hasParamRefs := true })
    let mut read := false
    if p.peParsing == 0 then skipRest dtd
    else
      let d ← dtd.get
      let found := d.params[inner]?
      let mut stop := false
      if st.documentEntity && (if d.standalone then p.opened.isEmpty else !d.hasParamRefs) then
        match found with
        | none => fail (code "UNDEFINED_ENTITY")
        | some e => if !(← e.get).isInternal then fail (code "ENTITY_DECLARED_IN_PE")
      else if found.isNone then
        skipRest dtd
        if ro == .paramEntityRef && (← has c hSkipped) then discard <| fire c hSkipped do return #[← interned c inner, .int 1]; quiet := true
        stop := true
      if !stop then if let some e := found then
        let f ← e.get
        if f.open_ then fail (code "RECURSIVE_ENTITY_REF")
        if f.text.isSome then
          openEntity c e (ro == .paramEntityRef)
          quiet := true
          stop := true
        else if ← has c hExternal then
          dtd.modify ({ · with paramRead := false })
          e.modify ({ · with open_ := true })
          let ok ← ask c hExternal do return #[.none, ← internedO c f.base, ← internedO c f.sysid, ← internedO c f.pubid]
          e.modify ({ · with open_ := false })
          if !ok then fail (code "EXTERNAL_ENTITY_HANDLING")
          quiet := true
          if !(← dtd.get).paramRead then skipRest dtd; stop := true
        else
          skipRest dtd
          stop := true
      read := !stop
    if read || p.peParsing == 0 then notStandalone c
  | .elementName => if hEl then
      c.modify ({ · with declEl := tok })
      dtd.modify ({ · with model := #[], inElem := true })
      quiet := true
  | .contentAny | .contentEmpty => if (← dtd.get).inElem then
      if hEl then
        discard <| fire c hElement do return #[← interned c p.declEl, .tuple #[.int (if ro == .contentAny then 2 else 1), .int 0, .none, .tuple #[]]]
        quiet := true
      dtd.modify ({ · with inElem := false })
  | .contentPcdata => if (← dtd.get).inElem then
      dtd.modify fun d => { d with model := match d.model.back? with | some (_, l) => d.model.pop.push (3, l) | none => d.model }
      quiet := hEl
  | .contentElement q => if (← dtd.get).inElem then
      let name := str b s (if q == 0 then n else n - 1)
      let v := Value.tuple #[.int 4, .int q, .str name, .tuple #[]]
      dtd.modify fun d => { d with model := match d.model.back? with | some (ty, l) => d.model.pop.push (ty, l.push v) | none => d.model }
      quiet := hEl
  | .groupClose q => if (← dtd.get).inElem then
      quiet := hEl
      let whole ← dtd.modifyGet fun d =>
        let v := match d.model.back? with | some (ty, l) => Value.tuple #[.int ty, .int q, .none, .tuple l] | none => .none
        let m := d.model.pop
        match m.back? with
        | some (ty, l) => (none, { d with model := m.pop.push (ty, l.push v) })
        | none => (some (v, d.deep), { d with inElem := false, model := #[], deep := 0 })
      if let some (v, deep) := whole then if hEl then discard <| fire c hElement do
        if deep > 10000 then raise "RecursionError" "maximum recursion depth exceeded in conv_content_model"
        return #[← interned c p.declEl, v]
  | .pi => reportPi c b s n x.ns; quiet := true
  | .comment => reportComment c b s n; quiet := true
  | .none => if t == .bom then quiet := true
  | .doctypeNone => quiet ← has c hStartDoctype
  | .entityNone => quiet := keep && hEnt
  | .notationNone => quiet ← has c hNotation
  | .attlistNone => quiet := hAtt
  | .elementNone => quiet := hEl
  if !quiet then dfltText c b s n
  if (← c.get).reenter then return n
  doProlog c x main n (← nextTok c x main n) more closing kind
end

-- ============================================================
-- Processors
-- ============================================================

/-- Decides the encoding; `false` when more data is needed. -/
def initEnc (c : C) (isContent : Bool) : X Bool := do
  let p ← c.get
  if p.enc.isSome then return true
  let known := p.encName.bind knownEnc
  let d ← match p.encName, known with
    | none, _ => pure Enc.utf8
    | some _, some k => pure (encOf k)
    | some n, none => pyEnc n
  if p.raw.isEmpty then return false
  match detect isContent known p.raw d with
  | some (enc, bom) => c.modify ({ · with enc := some enc, bom })
  | none => if !p.final then return false else c.modify ({ · with enc := some .utf8 }); convert c; fail eUnclosed
  convert c
  return true

def prologStart (c : C) (s : Nat) : X Nat := do
  let p ← c.get
  let x : Cx := { b := p.buf, e := p.buf.size, ns := p.ns }
  doProlog c x true s (← nextTok c x true s) (!p.final) true 1

/-- A parameter entity read inside the value of an entity. -/
partial def valueEntity (c : C) (s : Nat) (first : Bool) : X Nat := do
  let p ← c.get
  let more := !p.final
  let rec go (s q : Nat) (first : Bool) : X Nat := do
    let p ← c.get
    let x : Cx := { b := p.buf, e := p.buf.size, ns := p.ns }
    if first then c.modify ({ · with ev := some q })
    let r ← nextTok c x true q
    if (r.t matches .invalid | .partial_ | .partialChar | .none) || r.open_ then
      if more && r.t != .invalid then return s
      match r.t with
      | .invalid => fail eInvalid
      | .partial_ => fail eUnclosed
      | .partialChar => fail ePartialChar
      | _ => entValue c x.b true s x.e 1; return x.e
    if first && r.t == .xmlDecl then
      xmlDecl c false q r.n
      c.modify ({ · with proc := .val })
      return ← go r.n r.n false
    if r.t == .instanceStart then fail eSyntax
    go (if r.t == .bom then r.n else s) r.n first
  go s s first

/-- One step of the parser from a position; gives the position reached. -/
def step (c : C) (s : Nat) : X Nat := do
  let p ← c.get
  let x : Cx := { b := p.buf, e := p.buf.size, ns := p.ns }
  let more := !p.final
  match p.proc with
  | .error => fail p.err
  | .prologInit =>
    if ← initEnc c false then c.modify ({ · with proc := .prolog }); prologStart c s
    else if p.final then c.modify ({ · with ev := some 0 }); fail eNoElements else return s
  | .prolog => prologStart c s
  | .content | .entContent => content c s
  | .epilog => doEpilog c s
  | .cdata =>
    let (done, n) ← doCdata c x true s more 1
    if done then content c n else return n
  | .ignore =>
    let (done, n) ← doIgnore c x true s more
    if done then c.modify ({ · with proc := .prolog }); prologStart c n else return n
  | .entInit | .entInit2 | .entInit3 =>
    let mut s := s
    if p.proc == .entInit then
      if !(← initEnc c true) then
        if !p.final then return s
        c.modify ({ · with enc := some .utf8 })
      c.modify ({ · with proc := .entInit2 })
    let p ← c.get
    let x := { x with b := p.buf, e := p.buf.size }
    let tail (r : R) : X Bool := do
      if r.t == .partial_ then if more then return true else fail eUnclosed
      if r.t == .partialChar then if more then return true else fail ePartialChar
      return false
    if (← c.get).proc == .entInit2 then
      let r := if s == 0 && p.bom then { t := .bom, n := 3 } else contentTok x s
      if r.t == .bom then
        if r.n == x.e && more then return s
        s := r.n
      else
        if !more then c.modify ({ · with ev := some s })
        if ← tail r then return s
      c.modify ({ · with proc := .entInit3 })
    c.modify ({ · with ev := some s })
    let r := contentTok x s
    if ← tail r then return s
    if r.t == .xmlDecl then
      xmlDecl c true s r.n
      s := r.n
    c.modify ({ · with proc := .entContent })
    content c s
  | .parInit =>
    if !(← initEnc c false) then
      if !p.final then return s
      c.modify ({ · with enc := some .utf8 })
    p.dtd.modify ({ · with paramRead := true })
    if p.st.inEntityValue then c.modify ({ · with proc := .valInit }); valueEntity c s true
    else c.modify ({ · with proc := .par }); par c s
  | .par => par c s
  | .valInit => valueEntity c s true
  | .val => valueEntity c s false
  | .internal =>
    let some o := p.opened.head? | fail (code "UNEXPECTED_STATE")
    let e ← o.ent.get
    let upd (f : Opened → Opened) : BaseIO Unit := c.modify fun p => { p with opened := go f o p.opened }
    if o.more then
      let t := e.text.getD .empty
      let x : Cx := { b := t, e := t.size, ns := p.ns }
      let n ← if e.isParam then doProlog c x false o.pos (prologTok x o.pos) false false 2 else
        doContent c (o.level + if p.root then 0 else 1) x false o.pos false 2
      if n < t.size && (← c.get).reenter then upd ({ · with pos := n }); return s
      upd ({ · with more := false })
      if !e.isParam && o.level != (← c.get).tags.size then fail eAsync
      c.modify ({ · with reenter := true })
      return s
    closeEnt (some o.ent)
    c.modify fun p => { p with opened := p.opened.drop 1 }
    if (← c.get).opened.isEmpty then
      c.modify ({ · with proc := if e.isParam then .prolog else if p.root then .content else .entContent })
    c.modify ({ · with reenter := true })
    return s
where
  /-- Entities opened meanwhile are in front of this one. -/
  go (f : Opened → Opened) (o : Opened) : List Opened → List Opened
    | [] => []
    | a :: r => if a.ent.ref.addr == o.ent.ref.addr then f a :: r else a :: go f o r
  par (c : C) (s : Nat) : X Nat := do
    let p ← c.get
    let x : Cx := { b := p.buf, e := p.buf.size, ns := p.ns }
    let r ← nextTok c x true s
    if (r.t matches .partial_ | .partialChar | .none) || r.open_ then if !p.final then return s
    let s' := if r.t == .bom then r.n else s
    let r := if r.t == .bom then prologTok x s' else r
    c.modify ({ · with proc := .prolog })
    doProlog c x true s' r (!p.final) true 1

partial def run (c : C) (s : Nat) : X Nat := do
  let n ← step c s
  if (← c.get).reenter then
    c.modify ({ · with reenter := false })
    run c n
  else return n

/-- Nothing more is read once the document is finished. -/
def mayRead (c : C) : M Unit := do
  if (← c.get).finished then
    c.modify ({ · with err := code "FINISHED" })
    throwErr c (code "FINISHED")

/-- `XML_GetBuffer`: is there room for `n` bytes, or is what is left moved, in this buffer or in a new one? Then the place of the last event is lost. -/
def getBuffer (c : C) (n : Nat) : BaseIO Bool := do
  let p ← c.get
  let held := p.buf.size + p.raw.size
  if p.room != 0 && p.past + held + n ≤ p.room then return false
  let past := min p.past 1024
  let need := past + held + n
  let mut room := p.room
  if need > room then
    room := if room ≤ p.past then 1024 else room - p.past
    room := 2 * room
    while room < need do room := 2 * room
  c.modify ({ · with room, past, ev := none, evIdx := -1 })
  return true

/-- `XML_Parse`; `room`: how many bytes the caller asked room for. -/
def feed (c : C) (data : ByteArray) (final : Bool) (room : Nat := data.size) : M Unit := do
  if (← c.get).busy then throwErr c 0
  mayRead c
  let moved ← getBuffer c room
  -- after an error the place of the error is counted again, from the start of the data that is left
  if !moved && (← c.get).proc == .error then
    let i := (← sync c).idx
    c.modify ({ · with ptr := 0 })
    discard <| sync c
    c.modify ({ · with idx := i })
  let p ← c.get
  if !p.started && p.root && p.ns then c.modify fun p => { p with binds := p.binds.insert "xml" [some xmlUri] }
  c.modify fun p => { p with started := true, final, raw := if p.raw.isEmpty then data else p.raw ++ data }
  convert c
  let p ← c.get
  let have_ := p.buf.size + p.raw.size
  if p.deferral && !final && have_ < 2 * p.before then return
  let pending : M Unit := do if let some e ← c.modifyGet fun p => (p.pending, { p with pending := none }) then throw e
  c.modify ({ · with busy := true })
  match ← try (run c 0).run finally c.modify ({ · with busy := false }) with
  | .error n =>
    let n := if n == ePartialChar && (← c.get).half then eUnclosed else n
    c.modify ({ · with err := n, proc := .error })
    pending
    throwErr c n
  | .ok n =>
    c.modify ({ · with err := 0, before := if n == 0 then have_ else 0 })
    if n > 0 then
      let i ← byteIndex c
      moveTo c n
      c.modify fun p => { p with evIdx := i, ev := none, buf := p.buf.extract n p.buf.size, ptr := 0, bom := false, past := p.past + n }
    if final then c.modify ({ · with finished := true })
    pending

-- ============================================================
-- Python interface
-- ============================================================

def me (v : Value) : M C := payload P v

def subParser (c : C) (ctx : Option String) (enc : Option String) : M C := do
  let p ← c.get
  let dtd ← match ctx with
    | none => pure p.dtd
    | some _ =>
      let d ← p.dtd.get
      let copy (m : Std.HashMap String (Cell Ent)) : BaseIO (Std.HashMap String (Cell Ent)) := do
        let mut o := {}
        for (k, e) in m do o := o.insert k (← mkCell { (← e.get) with open_ := false })
        return o
      mkCell { d with general := ← copy d.general, params := ← copy d.params, inElem := false, model := #[], pool := .empty }
  let q : P := { hs := p.hs, dflt := p.dflt, expand := p.expand, intern := p.intern, textBuf := p.textBuf, bufSize := p.bufSize, ordered := p.ordered
                 specified := p.specified, triplets := p.triplets, useTriplets := p.useTriplets, ns := p.ns, sep := p.sep, acct := p.acct, root := false, encName := enc, dtd, groups := ← mkCell #[]
                 deferral := p.deferral, peParsing := p.peParsing, isPE := ctx.isNone, declEl := p.declEl
                 proc := if ctx.isSome then .entInit else .parInit
                 st := { h := if ctx.isSome then .prolog0 else .externalSubset0, documentEntity := ctx.isSome, inEntityValue := p.st.inEntityValue } }
  let r ← mkCell q
  if ctx.isNone then r.modify ({ · with binds := p.binds })
  if let some s := ctx then
    for part in s.splitOn "\x0c" do
      match part.splitOn "=" with
      | [n] => if let some e := (← dtd.get).general[n]? then e.modify ({ · with open_ := true })
      | pre :: rest => match ← (bind r pre ("=".intercalate rest) false).run with
        | .ok _ => pure ()
        | .error _ => throw (← mkExc (excT "MemoryError") #[])
      | [] => pure ()
  return r

def strOpt (what : String) (v : Value) : M (Option String) := do
  match v.prim with
  | .unbound | .none => return none
  | .str s =>
    if s.contains '\x00' then valueError "embedded null character"
    return some s
  | _ => typeError s!"{what} must be str or None, not {← typeName v}"

initialize
  let cant {α : Type} : M α := raise "RuntimeError" "Cannot delete attribute"
  for (n, i) in handlerNames.toList.zipIdx do
    regGet parserT n (fun v => return (← (← me v).get).hs[i]!) (some fun v x => do
      let c ← me v
      if x matches .unbound then cant
      if i == hText then flush c
      c.modify fun p => { p with hs := p.hs.set! i x }
      if i == hText then c.modify fun p => { p with noText := unset x && p.inCb }
      if i == 11 || i == 12 then c.modify fun p => { p with dflt := if unset x then none else some i, expand := i == 12 })
  let getN (n : String) (f : C → BaseIO Int) : BaseIO Unit := regGet parserT n fun v => return .int (← f (← me v))
  getN "ErrorCode" fun c => return (← c.get).err
  for p in ["Error", "Current"] do
    getN (p ++ "LineNumber") fun c => return (← sync c).line + 1
    getN (p ++ "ColumnNumber") fun c => return (← sync c).col
    getN (p ++ "ByteIndex") byteIndex
  regGet parserT "intern" (fun v => return (← (← me v).get).intern) (member := true)
  regGet parserT "buffer_text" (fun v => return .bool (← (← me v).get).textBuf) (some fun v x => do
    if x matches .unbound then cant
    let c ← me v
    if ← truthy x then c.modify ({ · with textBuf := true })
    else flush c; c.modify ({ · with textBuf := false }))
  regGet parserT "buffer_size" (fun v => return .int (← (← me v).get).bufSize) (some fun v x => do
    if x matches .unbound then cant
    let c ← me v
    let .int n := (match x.prim with | .bool b => Value.int (if b then 1 else 0) | y => y) | typeError "buffer_size must be an integer"
    if n ≥ 2 ^ 63 || n < -(2 ^ 63) then raise "OverflowError" "Python int too large to convert to C long"
    if n ≤ 0 then valueError "buffer_size must be greater than zero"
    if n != (← c.get).bufSize then
      if n > 0x7FFFFFFF then valueError "buffer_size must not be greater than 2147483647"
      flush c
      c.modify ({ · with bufSize := n.toNat, textBuf := true }))
  regGet parserT "buffer_used" fun v => return .int (← (← me v).get).acc.size
  let flag (n : String) (get : P → Bool) (set : Bool → P → P) : BaseIO Unit :=
    regGet parserT n (fun v => return .bool (get (← (← me v).get))) (some fun v x => do
      if x matches .unbound then cant
      let b ← truthy x
      (← me v).modify (set b))
  flag "ordered_attributes" (·.ordered) fun b p => { p with ordered := b }
  flag "specified_attributes" (·.specified) fun b p => { p with specified := b }
  flag "namespace_prefixes" (·.triplets) fun b p => { p with triplets := b, useTriplets := if p.started && !p.finished then p.useTriplets else b }
  regS parserT "Parse" "data, isfinal=False, /" fun v a => do
    let c ← me v
    let final ← optBool a[1]! false
    let all (b : ByteArray) : M Unit := do
      let mut b := b
      while b.size > 1048576 do
        feed c (b.extract 0 1048576) false
        b := b.extract 1048576 b.size
      feed c b final
    match a[0]!.prim with
    | .str s =>
      let b ← encodeS s "utf-8" "strict"
      if !(← c.get).started then c.modify ({ · with encName := some "utf-8" })
      all b
    | _ => withBytes a[0]! all
    flush c
    return .int 1
  regS parserT "ParseFile" "file, /" fun v a => do
    let c ← me v
    let some rd ← tryAttr a[0]! "read" | typeError "argument must have 'read' attribute"
    repeat
      mayRead c
      let r ← call rd #[.int 2048]
      let b ← match r.prim with
        | .bytes b => pure b
        | .bytearray _ => pure ((← bytesOf? r).getD .empty)
        | _ => typeError s!"read() did not return a bytes object (type={← typeName r})"
      if b.size > 2048 then valueError s!"read() returned too much data: 2048 bytes requested, {b.size} returned"
      feed c b b.isEmpty 2048
      if b.isEmpty then break
    flush c
    return .int 1
  regS parserT "SetBase" "base, /" fun v a => do
    match a[0]!.prim with
    | .str s =>
      if s.contains '\x00' then valueError "embedded null character"
      (← me v).modify ({ · with base := some s })
    | _ => typeError s!"SetBase() argument must be str, not {← typeName a[0]!}"
    return .none
  regS parserT "GetBase" "" fun v _ => return optS (← (← me v).get).base
  regS parserT "GetInputContext" "" fun v _ => do
    let p ← (← me v).get
    if !p.inCb then return .none
    let some e := p.ev | return .none
    match p.enc with
    | some .utf8 | none => return .bytes (p.buf.extract e p.buf.size)
    | _ => raise "NotImplementedError" "GetInputContext() of a document that is not in UTF-8"
  regS parserT "ExternalEntityParserCreate" "context, encoding=, /" fun v a => do
    let ctx ← strOpt "ExternalEntityParserCreate() argument 1" a[0]!
    let enc ← if a[1]! matches .none then typeError "ExternalEntityParserCreate() argument 2 must be str, not None" else strOpt "ExternalEntityParserCreate() argument 2" a[1]!
    let c ← subParser (← me v) ctx enc
    return ← newObj parserT (.opq c.ref)
  regS parserT "SetParamEntityParsing" "flag, /" fun v a => do
    let n ← cInt a[0]!
    let c ← me v
    if (← c.get).started then return .int 0
    c.modify ({ · with peParsing := if n < 0 || n > 2 then 2 else n.toNat })
    return .int 1
  regS parserT "UseForeignDTD" "flag=True, /" fun v a => do
    let f ← optBool a[0]! true
    let c ← me v
    if (← c.get).started then throwErr c (code "CANT_CHANGE_FEATURE_ONCE_PARSING")
    c.modify ({ · with foreign := f })
    return .none
  for (n, laughs) in [("BillionLaughsAttackProtection", true), ("AllocTracker", false)] do
    regS parserT s!"Set{n}ActivationThreshold" "threshold, /" fun v a => do
      let t ← index a[0]!
      if t < 0 then raise "ValueError" "value must be positive"
      if t ≥ 2 ^ 64 then raise "OverflowError" "Python int too large to convert to C unsigned long long"
      let c ← me v
      let p ← c.get
      if !p.root then throwErr c (code "INVALID_ARGUMENT") (some "parser must be a root parser")
      p.acct.modify fun a => if laughs then { a with threshold := t.toNat } else { a with memThreshold := t.toNat }
      return .none
    regS parserT s!"Set{n}MaximumAmplification" "max_factor, /" fun v a => do
      let f ← toFloat a[0]!
      let c ← me v
      let p ← c.get
      if !(f ≥ 1) then throwErr c (code "INVALID_ARGUMENT") (some "'max_factor' must be at least 1.0")
      if !p.root then throwErr c (code "INVALID_ARGUMENT") (some "parser must be a root parser")
      p.acct.modify fun a => if laughs then { a with factor := f } else { a with memFactor := f }
      return .none
  regS parserT "SetReparseDeferralEnabled" "enabled, /" fun v a => do
    let b ← truthy a[0]!
    (← me v).modify ({ · with deferral := b })
    return .none
  regS parserT "GetReparseDeferralEnabled" "" fun v _ => return .bool (← (← me v).get).deferral
  regStatic parserT "__new__" fun _ _ => typeError "cannot create 'pyexpat.xmlparser' instances"
  let sub (n : String) (l : List (String × Value)) : BaseIO Value := do
    return .module (← mkU (Dict.ofStrs ([("__name__", .str n), ("__doc__", .str (if n.endsWith "errors" then "Constants used to describe error conditions." else "Constants used to interpret content model information.")),
      ("__package__", .none), ("__loader__", .none), ("__spec__", .none)] ++ l)))
  defMod "pyexpat" do
    let mut codes := Dict.empty
    let mut messages := Dict.empty
    let mut l : List (String × Value) := []
    for ((n, m), i) in errors.toList.zipIdx do
      if i > 0 then
        codes := codes.setStr m (.int i)
        messages := messages.push (hashInt i) (.int i) (.str m)
        l := (n, .str m) :: l
    let errs ← sub "pyexpat.errors" (l.reverse ++ [("codes", ← mkDict codes), ("messages", ← mkDict messages)])
    let model ← sub "pyexpat.model" [("XML_CTYPE_EMPTY", .int 1), ("XML_CTYPE_ANY", .int 2), ("XML_CTYPE_MIXED", .int 3), ("XML_CTYPE_NAME", .int 4),
      ("XML_CTYPE_CHOICE", .int 5), ("XML_CTYPE_SEQ", .int 6), ("XML_CQUANT_NONE", .int 0), ("XML_CQUANT_OPT", .int 1), ("XML_CQUANT_REP", .int 2),
      ("XML_CQUANT_PLUS", .int 3)]
    let feats := [("sizeof(XML_Char)", 1), ("sizeof(XML_LChar)", 1), ("XML_DTD", 0), ("XML_CONTEXT_BYTES", 1024), ("XML_NS", 0), ("XML_BLAP_MAX_AMP", 100),
      ("XML_BLAP_ACT_THRES", 8388608), ("XML_GE", 0), ("XML_AT_MAX_AMP", 100), ("XML_AT_ACT_THRES", 67108864)]
    return [("errors", errs), ("model", model), ("error", errorT), ("ExpatError", errorT), ("XMLParserType", parserT), ("EXPAT_VERSION", .str "expat_2.9.0"),
      ("version_info", .tuple #[.int 2, .int 9, .int 0]), ("native_encoding", .str "UTF-8"),
      ("features", ← mkList (feats.toArray.map fun (n, k) => .tuple #[.str n, .int k])),
      ("XML_PARAM_ENTITY_PARSING_NEVER", .int 0), ("XML_PARAM_ENTITY_PARSING_UNLESS_STANDALONE", .int 1), ("XML_PARAM_ENTITY_PARSING_ALWAYS", .int 2),
      ← fnS "pyexpat" "ParserCreate" "encoding=None, namespace_separator=None, intern=" fun a => do
        let enc ← strOpt "ParserCreate() argument 'encoding'" a[0]!
        let sep ← match a[1]!.prim with
          | .str s =>
            if s.contains '\x00' then valueError "embedded null character"
            pure (some s)
          | .unbound | .none => pure none
          | _ => typeError s!"ParserCreate() argument 'namespace_separator' must be str or None, not {← typeName a[1]!}"
        if let some s := sep then if s.utf8ByteSize > 1 then valueError "namespace_separator must be at most one character, omitted, or None"
        let intern ← match a[2]! with
          | .unbound => mkDict Dict.empty
          | .none => pure .none
          | v => if v.prim matches .dict _ then pure v else typeError "intern must be a dictionary"
        let p : P := { encName := enc, ns := sep.isSome, sep := sep.bind (·.toList.head?), intern, acct := ← mkCell {}, dtd := ← mkCell {}, groups := ← mkCell #[] }
        mkInst parserT p,
      ← fnS "pyexpat" "ErrorString" "code, /" fun a => do
        let n ← index a[0]!
        return if n > 0 && n < errors.size then .str errors[n.toNat]!.2 else .none]

end LeanPython.VM.Expat
