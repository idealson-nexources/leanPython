/- `_json`: reader and writer behind the `json` package. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM.JsonMod

def bad {α : Type} (m : String) (doc : Value) (i : Nat) : M α := do
  throw (← call (← getattr (← importModule "json.decoder") "JSONDecodeError") #[.str m, doc, .int i])
def stop {α : Type} (i : Nat) : M α := do throw (← mkExc (excT "StopIteration") #[.int i])

/-- Characters of the last text read: decoders come back to the same text for its other values. -/
initialize lastText : Cell (String × Array Char) ← mkCell ("", #[])
def charsOf (s : String) : BaseIO (Array Char) := do
  let (t, a) ← lastText.get
  if t == s then return a
  let a := (String.chars! s)
  lastText.set (s, a)
  return a

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none

/-- The string whose opening quote is at `start - 1`: its value and the index after the closing quote. -/
partial def scanStr (doc : Value) (s : Array Char) (start : Nat) (strict : Bool) : M (String × Nat) := do
  let begin_ := start - 1
  let hex (i j : Nat) : M Nat := do
    let mut n := 0
    for k in [i:j] do
      let some d := hexVal s[k]! | bad "Invalid \\uXXXX escape" doc (j - 5)
      n := n * 16 + d
    return n
  let mut out := ""
  let mut i := start
  repeat
    let some c := s[i]? | bad "Unterminated string starting at" doc begin_
    if c == '"' then return (out, i + 1)
    if c != '\\' then
      if c.toNat < 32 && strict then bad "Invalid control character at" doc i
      out := out.push c
      i := i + 1
      continue
    let some e := s[i + 1]? | bad "Unterminated string starting at" doc begin_
    if e != 'u' then
      let r := match e with
        | '"' => '"' | '\\' => '\\' | '/' => '/' | 'b' => Char.ofNat 8 | 'f' => Char.ofNat 12 | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | _ => Char.ofNat 0
      if r.toNat == 0 then bad "Invalid \\escape" doc i
      out := out.push r
      i := i + 2
      continue
    if i + 6 ≥ s.size then bad "Invalid \\uXXXX escape" doc (i + 1)
    let n ← hex (i + 2) (i + 6)
    i := i + 6
    if 0xD800 ≤ n && n < 0xDC00 && i + 6 < s.size && s[i]! == '\\' && s[i + 1]! == 'u' then
      let m ← hex (i + 2) (i + 6)
      if 0xDC00 ≤ m && m < 0xE000 then
        out := out.push (Char.ofNat (0x10000 + (n - 0xD800) * 1024 + (m - 0xDC00)))
        i := i + 6
        continue
    out := out.push (chrN n)
  return (out, i)

structure Scanner where
  strict : Bool
  obj : Value
  pairs : Value
  flt : Value
  int : Value
  const : Value
  deriving Inhabited

def ws (s : Array Char) (i : Nat) : Nat := Id.run do
  let mut i := i
  while (match s[i]? with | some c => c == ' ' || c == '\n' || c == '\t' || c == '\r' | none => false) do i := i + 1
  return i

partial def scan (h : Scanner) (doc : Value) (s : Array Char) (i : Nat) : M (Value × Nat) := do
  let some c := s[i]? | stop i
  let word (w : String) : Bool := (List.range w.length).zip w.toList |>.all fun (k, c) => s[i + k]? == some c
  match c with
  | '"' => let (t, j) ← scanStr doc s (i + 1) h.strict; return (.str t, j)
  | '{' => return ← recurse " while decoding a JSON object from a unicode string" (object h doc s (i + 1))
  | '[' => return ← recurse " while decoding a JSON array from a unicode string" (array h doc s (i + 1))
  | 'n' => if word "null" then return (.none, i + 4)
  | 't' => if word "true" then return (.bool true, i + 4)
  | 'f' => if word "false" then return (.bool false, i + 5)
  | 'N' => if word "NaN" then return (← call h.const #[.str "NaN"], i + 3)
  | 'I' => if word "Infinity" then return (← call h.const #[.str "Infinity"], i + 8)
  | '-' => if word "-Infinity" then return (← call h.const #[.str "-Infinity"], i + 9)
  | _ => pure ()
  number h s i
where
  digits (s : Array Char) (i : Nat) : Nat := Id.run do
    let mut i := i
    while (match s[i]? with | some c => c.isDigit | none => false) do i := i + 1
    return i
  number (h : Scanner) (s : Array Char) (start : Nat) : M (Value × Nat) := do
    let a := if s[start]! == '-' then start + 1 else start
    let j := digits s a
    if j == a then stop start
    let j := if s[a]! == '0' then a + 1 else j
    let f := if s[j]? == some '.' then (let k := digits s (j + 1); if k > j + 1 then k else j) else j
    let e := match s[f]? with
      | some 'e' | some 'E' =>
        let k := match s[f + 1]? with | some '+' | some '-' => f + 2 | _ => f + 1
        let l := digits s k
        if l > k then l else f
      | _ => f
    let t (_ : Unit) := (s.extract start e).foldl (·.push ·) ""
    if e == j then
      if isCls h.int intT && e - start < 600 then
        let neg := a != start
        let n := s.foldl (fun (n : Nat) (c : Char) => n * 10 + (c.toNat - 48)) 0 a e
        return (.int (if neg then -(n : Int) else n), e)
      return (← call h.int #[.str (t ())], e)
    if isCls h.flt floatT then return (.float ((parseFloat? (t ())).getD 0), e)
    return (← call h.flt #[.str (t ())], e)
  array (h : Scanner) (doc : Value) (s : Array Char) (i : Nat) : M (Value × Nat) := do
    let mut i := ws s i
    let mut out := #[]
    if s[i]? == some ']' then return (← mkList out, i + 1)
    repeat
      let (v, j) ← scan h doc s i
      out := out.push v
      i := ws s j
      if s[i]? == some ']' then break
      if s[i]? != some ',' then bad "Expecting ',' delimiter" doc i
      i := ws s (i + 1)
    return (← mkList out, i + 1)
  object (h : Scanner) (doc : Value) (s : Array Char) (i : Nat) : M (Value × Nat) := do
    let mut i := ws s i
    let hasPairs := !(h.pairs matches .none)
    let mut d := Dict.empty
    let mut ps := #[]
    if s[i]? != some '}' then
      repeat
        if s[i]? != some '"' then bad "Expecting property name enclosed in double quotes" doc i
        let (k, j) ← scanStr doc s (i + 1) h.strict
        i := ws s j
        if s[i]? != some ':' then bad "Expecting ':' delimiter" doc i
        i := ws s (i + 1)
        let (v, j) ← scan h doc s i
        if hasPairs then ps := ps.push (.tuple #[.str k, v]) else d := d.setStr k v
        i := ws s j
        if s[i]? == some '}' then break
        if s[i]? != some ',' then bad "Expecting ',' delimiter" doc i
        i := ws s (i + 1)
    if hasPairs then return (← call h.pairs #[← mkList ps], i + 1)
    let v ← newDict d
    return (← if h.obj matches .none then pure v else call h.obj #[v], i + 1)

def quote (s : String) (ascii : Bool) (out : String := "") : String :=
  if plainText s (if ascii then 126 else 255) then (out.push '"' ++ s).push '"' else
  let u (a : String) (n : Nat) : String := a ++ "\\u" ++ hexPad n 4
  (s.foldl (fun a c => match c with
    | '"' => a ++ "\\\"" | '\\' => a ++ "\\\\" | '\n' => a ++ "\\n" | '\r' => a ++ "\\r" | '\t' => a ++ "\\t"
    | c =>
      let n := ordC c
      if n == 8 then a ++ "\\b" else if n == 12 then a ++ "\\f"
      else if n < 32 || (ascii && n > 126 && n < 0x10000) then u a n
      else if ascii && n ≥ 0x10000 then u (u a (0xD800 + (n - 0x10000) / 1024)) (0xDC00 + (n - 0x10000) % 1024)
      else a.push c) (out.push '"')).push '"'

structure Encoder where
  markers : Value
  dflt : Value
  encoder : Value
  indent : Value
  keySep : String
  itemSep : String
  sort : Bool
  skip : Bool
  allowNan : Bool
  /-- `some ascii` when `encoder` is one of the functions of this module. -/
  fast : Option Bool
  deriving Inhabited

partial def encode (e : Encoder) (out : Cell String) (v : Value) : M Unit := do
  let w (s : String) : BaseIO Unit := out.modify (· ++ s)
  match v.prim with
  | .none => w "null"
  | .bool b => w (if b then "true" else "false")
  | .str s => str v s
  | .int n => if n.natAbs < 1000000000000000000 then w (toString n) else w (← reprV (.int n))
  | .float f => w (← flt f)
  | .list l => recurse " while encoding a JSON object" do seq (rdList l)
  | .tuple l => recurse " while encoding a JSON object" (seq (pure l))
  | .dict d => recurse " while encoding a JSON object" do
    if (← rdDict d).items.isEmpty && !(v matches .obj ..) then return ← w "{}"
    marked v do
      let items ← if e.sort || v matches .obj .. then do
          let items ← toArr (← callMeth v "items" #[])
          let items ← if e.sort then sortV items .none false else pure items
          some <$> items.mapM fun x => do match x.prim with
            | .tuple #[a, b] => return (a, b)
            | _ => valueError "items must return 2-tuples"
        else pure none
      if items.any (·.isEmpty) then w "{}" else
      let mut first := true
      w "{"
      match items with
      | some items => for (k, x) in items do if ← entry k x first then first := false
      | none =>
        -- `default` may change the dict
        let mut i := 0
        repeat
          let some t := (← rdDict d).entries[i]? | break
          i := i + 1
          if !(t.k matches .unbound) then if ← entry t.k t.v first then first := false
      w "}"
  | _ => marked v do
    let r ← call e.dflt #[v]
    recurse " while encoding a JSON object" (encode e out r)
where
  /-- One key with its value; false for a key that is left out. -/
  entry (k x : Value) (first : Bool) : M Bool := do
    let ks ← match k.prim with
      | .str s => pure (some (k, s))
      | .float f => do let s ← flt f; pure (some (.str s, s))
      | .bool b => let s := if b then "true" else "false"; pure (some (.str s, s))
      | .none => pure (some (.str "null", "null"))
      | .int n => do let s ← reprV (.int n); pure (some (.str s, s))
      | _ => if e.skip then pure none else typeError s!"keys must be str, int, float, bool or None, not {← typeName k}"
    let some (kv, s) := ks | return false
    if !first then out.modify (· ++ e.itemSep)
    str kv s
    out.modify (· ++ e.keySep)
    encode e out x
    return true
  str (v : Value) (s : String) : M Unit := do
    match e.fast with
    | some a => out.modify (quote s a ·)
    | none => match (← call e.encoder #[v]).prim with
      | .str r => out.modify (· ++ r)
      | r => typeError s!"encoder() must return a string, not {← typeName r}"
  flt (f : Float) : M String := do
    if f.isFinite then return floatRepr f
    if !e.allowNan then valueError s!"Out of range float values are not JSON compliant: {floatRepr f}"
    return if f.isNaN then "NaN" else if f > 0 then "Infinity" else "-Infinity"
  marked (v : Value) (act : M Unit) : M Unit := do
    if e.markers matches .none then act else
    let k := Value.int (idOf v)
    if ← contains e.markers k then valueError "Circular reference detected"
    setitem e.markers k v
    act
    delitem e.markers k
  seq (items : BaseIO (Array Value)) : M Unit := do
    if (← items).isEmpty then return ← out.modify (· ++ "[]")
    marked v do
      out.modify (· ++ "[")
      -- `default` may change the list
      let mut i := 0
      repeat
        let some x := (← items)[i]? | break
        if i != 0 then out.modify (· ++ e.itemSep)
        encode e out x
        i := i + 1
      out.modify (· ++ "]")

initialize scannerT : Value ← mkCls "_json" "Scanner"
initialize encoderT : Value ← mkCls "_json" "Encoder"

initialize do
  let enc (n : String) (ascii : Bool) := fnS "_json" n "s, /" fun a => do
    let .str s := a[0]!.prim | typeError s!"first argument must be a string, not {← typeName a[0]!}"
    return .str (quote s ascii)
  let (_, basic) ← enc "encode_basestring" false
  let (_, ascii) ← enc "encode_basestring_ascii" true
  regNew scannerT "context" fun c a => do
    let g (n : String) := getattr a[0]! n
    let st ← truthy (← g "strict")
    mkInst c ({ strict := st, obj := ← g "object_hook", pairs := ← g "object_pairs_hook", flt := ← g "parse_float", int := ← g "parse_int",
                const := ← g "parse_constant" } : Scanner)
  let member (t : Value) (n : String) (f : Value → M Value) : BaseIO Unit := regGet t n f none true
  let sc (v : Value) : M Scanner := do (← payload Scanner v).get
  member scannerT "strict" fun v => return .bool (← sc v).strict
  member scannerT "object_hook" fun v => return (← sc v).obj
  member scannerT "object_pairs_hook" fun v => return (← sc v).pairs
  member scannerT "parse_float" fun v => return (← sc v).flt
  member scannerT "parse_int" fun v => return (← sc v).int
  member scannerT "parse_constant" fun v => return (← sc v).const
  regS scannerT "__call__" "string, idx" fun self a => do
    let .str s := a[0]!.prim | typeError s!"first argument must be a string, not {← typeName a[0]!}"
    let i ← ssize a[1]!
    if i < 0 then valueError "idx cannot be negative"
    let (v, j) ← scan (← sc self) a[0]! (← charsOf s) i.toNat
    return .tuple #[v, .int j]
  regNew encoderT "markers, default, encoder, indent, key_separator, item_separator, sort_keys, skipkeys, allow_nan" fun c a => do
    let str (i : Nat) : M String := do
      let .str s := a[i]!.prim | typeError s!"make_encoder() argument {i + 1} must be str, not {← typeName a[i]!}"
      return s
    if !(a[0]!.prim matches .none | .dict _) then typeError s!"make_encoder() argument 1 must be dict or None, not {← typeName a[0]!}"
    let ks ← str 4
    mkInst c ({ markers := a[0]!, dflt := a[1]!, encoder := a[2]!, indent := a[3]!, keySep := ks, itemSep := ← str 5, sort := ← truthy a[6]!, skip := ← truthy a[7]!
                allowNan := ← truthy a[8]!, fast := if a[2]!.is basic then some false else if a[2]!.is ascii then some true else none } : Encoder)
  let en (v : Value) : M Encoder := do (← payload Encoder v).get
  member encoderT "markers" fun v => return (← en v).markers
  member encoderT "default" fun v => return (← en v).dflt
  member encoderT "encoder" fun v => return (← en v).encoder
  member encoderT "indent" fun v => return (← en v).indent
  member encoderT "key_separator" fun v => return .str (← en v).keySep
  member encoderT "item_separator" fun v => return .str (← en v).itemSep
  member encoderT "sort_keys" fun v => return .bool (← en v).sort
  member encoderT "skipkeys" fun v => return .bool (← en v).skip
  regS encoderT "__call__" "obj, _current_indent_level" fun self a => do
    let out ← mkCell ""
    encode (← en self) out a[0]!
    return .tuple #[.str (← out.get)]
  defMod "_json" do return [("make_scanner", scannerT), ("make_encoder", encoderT), ("encode_basestring", basic), ("encode_basestring_ascii", ascii),
    ← fnS "_json" "scanstring" "string, end, strict=True, /" fun a => do
      let i ← ssize a[1]!
      let .str s := a[0]!.prim | typeError s!"first argument must be a string, not {← typeName a[0]!}"
      let cs ← charsOf s
      if i < 0 || i > cs.size then valueError "end is out of bounds"
      let strict ← if a[2]! matches .unbound then pure true else truthy a[2]!
      let (r, j) ← scanStr a[0]! cs i.toNat strict
      return .tuple #[.str r, .int j]]

end LeanPython.VM.JsonMod
