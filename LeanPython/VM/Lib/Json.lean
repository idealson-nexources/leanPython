/- `_json`: reader and writer behind the `json` package. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Mod
import Std.Data.HashMap
set_option autoImplicit false

namespace LeanPython.VM.JsonMod

-- The reader goes through the UTF-8 bytes of the text: all that JSON is made of is ASCII, and a string is mostly one piece of the text.
-- Python counts in characters: places are changed at the two ends of a call, and for an error.

/-- Bytes of a text. -/
@[inline] private def len (b : @& String) : USize := b.utf8ByteSize.toUSize
private theorem below {b : String} {i : USize} (h : i < len b) : i.toNat < b.utf8ByteSize :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (Nat.mod_le ..)
private theorem nearer {b : String} {i : USize} (h : i < len b) : b.utf8ByteSize - (i + 1).toNat < b.utf8ByteSize - i.toNat := by
  have h1 := below h
  have h2 : (i + 1).toNat = i.toNat + 1 := by
    have h3 := USize.lt_iff_toNat_lt.mp h
    have h4 := (len b).toNat_lt_two_pow_numBits
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega
/-- The byte at an offset. -/
@[inline] private def byte (b : @& String) (i : USize) (h : i < len b) : UInt8 := b.getUTF8Byte ⟨i.toNat⟩ (below h)
/-- The first offset from `i` on whose byte is not one of `p`, or the end. -/
@[specialize] private def past (p : UInt8 → Bool) (b : @& String) (i : USize) : USize :=
  if h : i < len b then if p (byte b i h) then past p b (i + 1) else i else i
termination_by b.utf8ByteSize - i.toNat
decreasing_by exact nearer h
/-- First offset from `i` on that is not a space of JSON, or the end. -/
@[noinline] private def spaceEnd (b : @& String) (i : USize) : USize := past (fun c => c == 32 || c == 10 || c == 9 || c == 13) b i
@[noinline] private def digitsEnd (b : @& String) (i : USize) : USize := past (fun c => c - 48 < 10) b i
/-- First offset from `i` on of a quote, a backslash or a control character, or the end. -/
@[noinline] private def runEnd (b : @& String) (i : USize) : USize := past (fun c => c != 34 && c != 92 && c ≥ 32) b i
/-- Value of at most 18 digits, which end before `e`, after others of the value `r`. -/
private def value (b : @& String) (i e : USize) (r : UInt64) : UInt64 :=
  if h : i < len b then if i < e then value b (i + 1) e (r * 10 + (byte b i h - 48).toUInt64) else r else r
termination_by b.utf8ByteSize - i.toNat
decreasing_by exact nearer h
/-- The text between two offsets, cut between characters. -/
@[noinline] private def cut (s : @& String) (lo hi : USize) : String := String.Pos.Raw.extract s ⟨lo.toNat⟩ ⟨hi.toNat⟩

/-- Character at the offset `j`, which a value that began at the character `i`, of offset `b`, ends before. -/
def charAfter (s : String) (i : Nat) (b j : USize) : Nat := if isAsciiS s then j.toNat else i + (if hasEsc s then lenP (cut s b j) else (charsIn s b j).toNat)

/-- A text that is read, as Python knows it too. -/
structure Doc where
  val : Value
  s : String
  /-- Offset behind the last value read. -/
  pos : Cell Nat
  /-- The keys met: equal ones are one object, in one call. With each, how many there were in `row` once it was there. -/
  keys : Cell (Std.HashMap String (Nm × Nat))
  /-- Those written without an escape, in the order in which they came: objects mostly have the same keys in the same order, so the next one is tried first,
  on the bytes of the document, and neither copied nor looked for. -/
  row : Cell (Array Nm)
  /-- The place in `row` of the key that is tried next. It decides what is tried, never what is answered. -/
  turn : Cell Nat

@[inline] def Doc.size (d : @& Doc) : USize := len d.s
/-- The byte at an offset; 0 at the end, as for a NUL. -/
@[inline] def Doc.at (d : @& Doc) (i : USize) : UInt8 := if h : i < len d.s then byte d.s i h else 0
@[inline] def Doc.done (d : @& Doc) (i : USize) : BaseIO Unit := d.pos.set i.toNat
@[inline] def Doc.next (d : @& Doc) : BaseIO USize := return (← d.pos.get).toUSize
def Doc.char (d : Doc) (i : USize) : Nat := charAfter d.s 0 0 i
@[noinline] def bad {α : Type} (m : String) (d : Doc) (i : USize) (less : Nat := 0) : M α := do
  throw (← call (← getattr (← importModule "json.decoder") "JSONDecodeError") #[mkText m, d.val, .int ((d.char i : Int) - less)])
@[noinline] def stop {α : Type} (d : Doc) (i : USize) : M α := do throw (← mkExc (excT "StopIteration") #[.int (d.char i)])

def hexVal (c : UInt8) : Nat :=
  if 48 ≤ c && c ≤ 57 then c.toNat - 48 else if 97 ≤ c && c ≤ 102 then c.toNat - 87 else if 65 ≤ c && c ≤ 70 then c.toNat - 55 else 16

/-- The string whose opening quote is before `start`. -/
partial def scanStr (d : Doc) (start : USize) (strict : Bool) : M String := do
  let i := runEnd d.s start
  if i - start > 0x40000 then sizeOk (i - start).toNat 3
  if d.at i == 34 then
    d.done (i + 1)
    return cut d.s start i
  go i (cut d.s start i)
where
  hex (i : USize) : M Nat := do
    let v (k : USize) := hexVal (d.at (i + k))
    -- an end before the fourth digit is a NUL: no digit
    let (a, b) := (v 0, if v 0 < 16 then v 1 else 16)
    let c := if b < 16 then v 2 else 16
    let e := if c < 16 then v 3 else 16
    if e == 16 then bad "Invalid \\uXXXX escape" d (i - 1)
    return a * 4096 + b * 256 + c * 16 + e
  /-- What is left from `i` on, where a run ends, after `out`. -/
  go (i : USize) (out : String) : M String := do
    if i ≥ d.size then bad "Unterminated string starting at" d start 1
    let c := d.at i
    if c == 34 then
      d.done (i + 1)
      return out
    if c != 92 then
      if strict then bad "Invalid control character at" d i
      return ← more (i + 1) (out.push (Char.ofNat c.toNat))
    if i + 1 ≥ d.size then bad "Unterminated string starting at" d start 1
    let e := d.at (i + 1)
    if e != 117 then
      let r : Nat := if e == 34 || e == 92 || e == 47 then e.toNat else if e == 98 then 8 else if e == 102 then 12 else if e == 110 then 10 else if e == 114 then 13 else if e == 116 then 9 else 0
      if r == 0 then bad "Invalid \\escape" d i
      return ← more (i + 2) (out.push (Char.ofNat r))
    if i + 6 ≥ d.size then bad "Invalid \\uXXXX escape" d (i + 1)
    let n ← hex (i + 2)
    let i := i + 6
    if 0xD800 ≤ n && n < 0xDC00 && i + 6 < d.size && d.at i == 92 && d.at (i + 1) == 117 then
      let m ← hex (i + 2)
      if 0xDC00 ≤ m && m < 0xE000 then return ← more (i + 6) (pushN out (0x10000 + (n - 0xD800) * 1024 + (m - 0xDC00)))
    more i (pushN out n)
  more (i : USize) (out : String) : M String := do
    let j := runEnd d.s i
    go j (if i < j then out ++ cut d.s i j else out)

structure Scanner where
  strict : Bool
  obj : Value
  pairs : Value
  flt : Value
  int : Value
  const : Value
  deriving Inhabited

/-- Is the rest of a word there, after its first letter? -/
def isWord (d : @& Doc) (i : USize) : List UInt8 → Bool
  | [] => true
  | c :: w => d.at (i + 1) == c && isWord d (i + 1) w

/-- The value at `i`; `pos` says where it ends. -/
partial def scan (h : Scanner) (d : Doc) (i : USize) : M Value := do
  if i ≥ d.size then stop d i
  let c := d.at i
  if c == 34 then return mkText (← scanStr d (i + 1) h.strict)
  if c == 123 then return ← recurse " while decoding a JSON object from a unicode string" (object (spaceEnd d.s (i + 1)))
  if c == 91 then return ← recurse " while decoding a JSON array from a unicode string" (array (spaceEnd d.s (i + 1)))
  if c == 110 then if isWord d i [117, 108, 108] then d.done (i + 4); return .none
  if c == 116 then if isWord d i [114, 117, 101] then d.done (i + 4); return .bool true
  if c == 102 then if isWord d i [97, 108, 115, 101] then d.done (i + 5); return .bool false
  if c == 78 then if isWord d i [97, 78] then d.done (i + 3); return ← call h.const #[.lit "NaN"]
  if c == 73 then if isWord d i [110, 102, 105, 110, 105, 116, 121] then d.done (i + 8); return ← call h.const #[.lit "Infinity"]
  if c == 45 then if isWord d i [73, 110, 102, 105, 110, 105, 116, 121] then d.done (i + 9); return ← call h.const #[.lit "-Infinity"]
  number i
where
  number (start : USize) : M Value := do
    let a := if d.at start == 45 then start + 1 else start
    let j := digitsEnd d.s a
    if j == a then stop d start
    let j := if d.at a == 48 then a + 1 else j
    let f := if d.at j == 46 then (let k := digitsEnd d.s (j + 1); if k > j + 1 then k else j) else j
    let e := if d.at f == 101 || d.at f == 69 then
        let k := if d.at (f + 1) == 43 || d.at (f + 1) == 45 then f + 2 else f + 1
        let l := digitsEnd d.s k
        if l > k then l else f
      else f
    d.done e
    if e == j then
      if isCls h.int intT then
        if e - a ≤ 18 then
          let n := (value d.s a e 0).toNat
          return .int (if a != start then -(n : Int) else n)
        if e - a < 600 then if let some n := plainNat? (cut d.s a e) then return .int (if a != start then -(n : Int) else n)
      return ← call h.int #[mkText (cut d.s start e)]
    let t := cut d.s start e
    if isCls h.flt floatT then return .float ((parseFloat? t).getD 0)
    call h.flt #[mkText t]
  array (i : USize) : M Value := do
    if i < d.size && d.at i == 93 then
      d.done (i + 1)
      return ← mkList #[]
    items i #[]
  items (i : USize) (out : Array Value) : M Value := do
    let out := out.push (← scan h d i)
    let i := spaceEnd d.s (← d.next)
    if d.at i == 44 then items (spaceEnd d.s (i + 1)) out else
    if d.at i != 93 then bad "Expecting ',' delimiter" d i
    d.done (i + 1)
    mkList out
  object (i : USize) : M Value := do
    if !(h.pairs matches .none) then
      let ps ← if d.at i == 125 then d.done (i + 1); pure #[] else pairs i #[]
      -- the hook may read other texts, not this one
      return ← call h.pairs #[← mkList ps]
    let r ← if d.at i == 125 then d.done (i + 1); pure Dict.empty else first i
    let v ← newDict r
    if h.obj matches .none then return v
    call h.obj #[v]
  /-- The key at `i`; `pos` is then at its value. -/
  key (i : USize) : M Nm := do
    if d.at i != 34 then bad "Expecting property name enclosed in double quotes" d i
    let t ← d.turn.get
    let row ← d.row.get
    let t := if t < row.size then t else 0
    if let some n := row[t]? then
      let e := i + 1 + n.s.utf8ByteSize.toUSize
      if textBegins d.s n.s (i + 1) d.size then if d.at e == 34 then
        d.turn.set (t + 1)
        colon (e + 1)
        return n
    let k ← scanStr d (i + 1) h.strict
    let e ← d.next
    colon e
    if let some (n, t) := (← d.keys.get)[k]? then
      d.turn.set t
      return n
    let n := Nm.plain k
    -- an escape is longer than what it stands for
    if k.utf8ByteSize.toUSize == e - i - 2 then d.row.modify (·.push n)
    let t := (← d.row.get).size
    d.keys.modify (·.insert k (n, t))
    d.turn.set t
    return n
  /-- After a key. -/
  colon (i : USize) : M Unit := do
    let i := spaceEnd d.s i
    if d.at i != 58 then bad "Expecting ':' delimiter" d i
    d.done (spaceEnd d.s (i + 1))
  /-- After a value: where the next key is, or 0 after the end of the object. -/
  comma : M USize := do
    let i := spaceEnd d.s (← d.next)
    if d.at i == 44 then return spaceEnd d.s (i + 1)
    if d.at i != 125 then bad "Expecting ',' delimiter" d i
    d.done (i + 1)
    return 0
  -- the objects of a list often have the same keys
  first (i : USize) : M Dict := do
    let k ← key i
    let r ← entriesOf k (← Dict.begin k.h 0)
    r.finish k.h 0
    return r
  entries (i : USize) (r : Dict) : M Dict := do entriesOf (← key i) r
  entriesOf (k : Nm) (r : Dict) : M Dict := do
    let v ← scan h d (← d.next)
    let r ← r.putStr k v
    let i ← comma
    if i == 0 then return r else entries i r
  pairs (i : USize) (ps : Array Value) : M (Array Value) := do
    let k ← key i
    let v ← scan h d (← d.next)
    let ps := ps.push (.tuple #[mkText k.s, v])
    let i ← comma
    if i == 0 then return ps else pairs i ps

def quote (s : String) (ascii : Bool) (out : String := "") : String :=
  if plainText s (if ascii then 126 else 255) then (out.push '"' ++ s).push '"' else
  let u (a : String) (n : Nat) : String := a ++ "\\u" ++ hexPad n 4
  -- `put`: the character as it is
  let step (a : String) (n : Nat) (put : String → String) : String := match n with
    | 34 => a ++ "\\\"" | 92 => a ++ "\\\\" | 10 => a ++ "\\n" | 13 => a ++ "\\r" | 9 => a ++ "\\t"
    | n =>
      if n == 8 then a ++ "\\b" else if n == 12 then a ++ "\\f"
      else if n < 32 || (ascii && n > 126 && n < 0x10000) then u a n
      else if ascii && n ≥ 0x10000 then u (u a (0xD800 + (n - 0x10000) / 1024)) (0xDC00 + (n - 0x10000) % 1024)
      else put a
  (foldPC s (fun a n => step a n (pushN · n)) (fun a c => step a (ordC c) (·.push c))
    (fun a c h => by simp only [show (pushN · (ordC c)) = (·.push c) from funext fun a => pushN_ordC a c h]) (out.push '"')).push '"'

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

/-- `out` with the text of `v` after it. The text goes from one step to the next, which adds to it in place: nobody else has it. -/
partial def encode (e : Encoder) (v : Value) (out : String) : M String := do
  if out.utf8ByteSize > 0x40000 then textRoom out 0x100
  match v.prim with
  | .none => return out ++ "null"
  | .bool b => return out ++ (if b then "true" else "false")
  | .str s | .wide s => str v s out
  | .int n => if n.natAbs < 1000000000000000000 then return out ++ toString n else return out ++ (← reprV (.int n))
  | .float f => return out ++ (← flt f)
  | .list l => recurse " while encoding a JSON object" do
    -- a subclass gives its items by its `__iter__`, once
    if v matches .obj .. then do let xs ← fastArr v; seq (pure xs) out else seq (rdList l) out
  | .tuple l => recurse " while encoding a JSON object" do
    let xs ← if v matches .obj .. then fastArr v else pure l
    seq (pure xs) out
  | .dict d => recurse " while encoding a JSON object" do
    if (← rdDict d).live == 0 then return out ++ "{}"
    marked v do
      let items ← if e.sort || v matches .obj .. then do
          let items ← toArr (← callMeth v "items" #[])
          let items ← if e.sort then sortV items .none false else pure items
          some <$> items.mapM fun x => do match x.prim with
            | .tuple #[a, b] => return (a, b)
            | _ => valueError "items must return 2-tuples"
        else pure none
      match items with
      | some items => return (← pairs items 0 true (out.push '{')).push '}'
      | none => return (← live d 0 true (out.push '{')).push '}'
  | _ => marked v do
    let r ← call e.dflt #[v]
    recurse " while encoding a JSON object" (encode e r out)
where
  pairs (items : Array (Value × Value)) (i : Nat) (first : Bool) (out : String) : M String := do
    if h : i < items.size then
      match ← keyText items[i].1 with
      | none => pairs items (i + 1) first out
      | some (k, s) => pairs items (i + 1) false (← entry k s items[i].2 first out)
    else return out
  -- `default` may change the dict
  live (d : U) (i : Nat) (first : Bool) (out : String) : M String := do
    let x ← rdDict d
    if i ≥ x.size then return out
    let v := x.valAt i.toUSize
    if v matches .unbound then live d (i + 1) first out else
    match x.keyAt i.toUSize with
    | k@(.str s) | k@(.wide s) => live d (i + 1) false (← entry k s v first out)
    | k => match ← keyText k with
      | none => live d (i + 1) first out
      | some (k, s) => live d (i + 1) false (← entry k s v first out)
  /-- The text that stands for a key, `none` for a key that is left out. -/
  keyText (k : Value) : M (Option (Value × String)) := do
    match k.prim with
    | .str s | .wide s => return some (k, s)
    | .float f => do let s ← flt f; return some (mkText s, s)
    | .bool b => let s := if b then "true" else "false"; return some (mkText s, s)
    | .none => return some (.lit "null", "null")
    | .int n => do let s ← reprV (.int n); return some (mkText s, s)
    | _ => if e.skip then return none else typeError s!"keys must be str, int, float, bool or None, not {← typeName k}"
  /-- One key, whose text is `s`, with its value. -/
  entry (k : Value) (s : String) (x : Value) (first : Bool) (out : String) : M String := do
    let out ← str k s (if first then out else out ++ e.itemSep)
    encode e x (out ++ e.keySep)
  str (v : Value) (s : String) (out : String) : M String := do
    match e.fast with
    | some a =>
      if out.utf8ByteSize + s.utf8ByteSize > 0x40000 then textRoom out (if s.utf8ByteSize > 0x40000 then 3 * s.utf8ByteSize else 6 * s.utf8ByteSize + 64)
      return quote s a out
    | none => match (← call e.encoder #[v]).prim with
      | .str r | .wide r => return out ++ r
      | r => typeError s!"encoder() must return a string, not {← typeName r}"
  flt (f : Float) : M String := do
    if f.isFinite then return floatRepr f
    if !e.allowNan then valueError s!"Out of range float values are not JSON compliant: {floatRepr f}"
    return if f.isNaN then "NaN" else if f > 0 then "Infinity" else "-Infinity"
  marked (v : Value) (act : M String) : M String := do
    if e.markers matches .none then act else
    let k := Value.int (← idOf v)
    if ← contains e.markers k then valueError "Circular reference detected"
    setitem e.markers k v
    let out ← act
    delitem e.markers k
    return out
  seq (items : BaseIO (Array Value)) (out : String) : M String := do
    if (← items).isEmpty then return out ++ "[]"
    marked v do return (← elems items 0 (out.push '[')).push ']'
  -- `default` may change the list
  elems (items : BaseIO (Array Value)) (i : Nat) (out : String) : M String := do
    let some x := (← items)[i]? | return out
    elems items (i + 1) (← encode e x (if i == 0 then out else out ++ e.itemSep))

initialize scannerT : Value ← mkCls "_json" "Scanner"
initialize encoderT : Value ← mkCls "_json" "Encoder"

initialize do
  let enc (n : String) (ascii : Bool) := fnS "_json" n "s, /" fun a => do
    let some s := a[0]!.prim.text? | typeError s!"first argument must be a string, not {← typeName a[0]!}"
    textOk s 3
    return mkText (quote s ascii)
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
  regS scannerT "__call__" "string, idx" (called := "scan_once") fun self a => do
    let some s := a[0]!.prim.text? | typeError s!"first argument must be a string, not {← typeName a[0]!}"
    let i ← ssize a[1]!
    if i < 0 then valueError "idx cannot be negative"
    -- not in the text: `StopIteration` has the number that was asked for
    if i.toNat ≥ lenP s then throw (← mkExc (excT "StopIteration") #[.int i])
    let d : Doc := ⟨a[0]!, s, ← mkCell 0, ← mkCell {}, ← mkCell #[], ← mkCell 0⟩
    let b ← offsetP s i.toNat
    let v ← scan (← sc self) d b
    return .tuple #[v, .int (charAfter s i.toNat b (← d.next))]
  regNew encoderT "markers, default, encoder, indent, key_separator, item_separator, sort_keys, skipkeys, allow_nan" fun c a => do
    let str (i : Nat) : M String := do
      let some s := a[i]!.prim.text? | typeError s!"make_encoder() argument {i + 1} must be str, not {← typeName a[i]!}"
      return s
    if !(a[0]!.prim matches .none | .dict _) then typeError s!"make_encoder() argument 1 must be dict or None, not {← typeName a[0]!}"
    let ks ← str 4
    mkInst c ({ markers := a[0]!, dflt := a[1]!, encoder := a[2]!, indent := a[3]!, keySep := ks, itemSep := ← str 5, sort := ← truthy a[6]!, skip := ← truthy a[7]!
                allowNan := ← truthy a[8]!, fast := ← (do if ← a[2]!.is basic then return some false else if ← a[2]!.is ascii then return some true else return none : BaseIO (Option Bool)) } : Encoder)
  let en (v : Value) : M Encoder := do (← payload Encoder v).get
  member encoderT "markers" fun v => return (← en v).markers
  member encoderT "default" fun v => return (← en v).dflt
  member encoderT "encoder" fun v => return (← en v).encoder
  member encoderT "indent" fun v => return (← en v).indent
  member encoderT "key_separator" fun v => return mkText (← en v).keySep
  member encoderT "item_separator" fun v => return mkText (← en v).itemSep
  member encoderT "sort_keys" fun v => return .bool (← en v).sort
  member encoderT "skipkeys" fun v => return .bool (← en v).skip
  regS encoderT "__call__" "obj, _current_indent_level" (called := "_iterencode") fun self a => do
    return .tuple #[mkText (← encode (← en self) a[0]! "")]
  defMod "_json" do return [("make_scanner", scannerT), ("make_encoder", encoderT), ("encode_basestring", basic), ("encode_basestring_ascii", ascii),
    ← fnS "_json" "scanstring" "string, end, strict=True, /" fun a => do
      let i ← ssize a[1]!
      let some s := a[0]!.prim.text? | typeError s!"first argument must be a string, not {← typeName a[0]!}"
      if i < 0 || i > lenP s then valueError "end is out of bounds"
      let strict ← if a[2]! matches .unbound then pure true else truthy a[2]!
      let d : Doc := ⟨a[0]!, s, ← mkCell 0, ← mkCell {}, ← mkCell #[], ← mkCell 0⟩
      let b ← offsetP s i.toNat
      let r ← scanStr d b strict
      return .tuple #[mkText r, .int (charAfter s i.toNat b (← d.next))]]

end LeanPython.VM.JsonMod
