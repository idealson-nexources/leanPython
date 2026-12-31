/- Text encodings with their error handlers. -/
import LeanPython.VM.Ops
import LeanPython.VM.Tokens
set_option autoImplicit false

namespace LeanPython.VM

/-- Handlers registered with `codecs.register_error`. -/
initialize errHandlers : Cell (Std.HashMap String Value) ← mkCell {}
/-- The handlers that were there at the start. -/
initialize stdHandlerFns : Cell (Std.HashMap String Value) ← mkCell {}
/-- The standard error handler that a value is. -/
def stdHandlerOf (f : Value) : BaseIO (Option String) := do
  match f with
  | .bi n 0 _ =>
    let some g := (← stdHandlerFns.get)[n]? | return none
    return if ← g.is f then some (n.dropEnd 7).toString else none
  | _ => return none
/-- Codecs without a native implementation: encode or decode, object, encoding, errors. -/
initialize codecHook : Cell (Bool → Value → String → String → M Value) ← mkCell fun _ _ e _ => raise "LookupError" s!"unknown encoding: {e}"
/-- Encodings looked up through the registry even though they are native (after `codecs.unregister` or for warnings). -/
def stdHandlers : List String := ["strict", "ignore", "replace", "xmlcharrefreplace", "backslashreplace", "namereplace", "surrogatepass", "surrogateescape"]

/-- Lower-case name with punctuation other than dots turned into single underscores. -/
def normEncName (e : String) : String := if e == "utf-8" then "utf_8" else if e == "utf8" then e else Id.run do
  let mut out := ""
  let mut punct := false
  for c in e.toList do
    if c.isAlphanum || c == '.' then
      if punct && !out.isEmpty then out := out.push '_'
      if c.toNat < 128 then out := out.push c.toLower
      punct := false
    else punct := true
  return out

def escCode (n : Nat) : String :=
  if n < 256 then "\\x" ++ hexPad n 2 else if n < 65536 then "\\u" ++ hexPad n 4 else "\\U" ++ hexPad n 8

inductive EKind where | enc | dec | trans
deriving BEq
def EKind.exc : EKind → String | .enc => "UnicodeEncodeError" | .dec => "UnicodeDecodeError" | .trans => "UnicodeTranslateError"

def codecErr {α : Type} (k : EKind) (enc : String) (obj : Value) (s e : Nat) (why : String) : M α := do
  throw (← call (excT k.exc) (if k == .trans then #[obj, .int s, .int e, mkText why] else #[mkText enc, obj, .int s, .int e, mkText why]))

def utf8Name (enc : String) : Nat × Bool :=
  -- bytes per surrogate for `surrogatepass` (0: not supported) and big-endian order
  match normEncName enc with
  | "utf_8" | "utf8" | "cp65001" => (3, false)
  | "utf_16" | "utf16" | "utf_16_le" | "utf_16le" => (2, false)
  | "utf_16_be" | "utf_16be" => (2, true)
  | "utf_32" | "utf32" | "utf_32_le" | "utf_32le" => (4, false)
  | "utf_32_be" | "utf_32be" => (4, true)
  | _ => (0, false)

/-- Built-in error handler: replacement (text or bytes) and position to go on from; `none` when it raises.
`whole`: `surrogateescape` takes all the characters to encode or none; a codec that knows it by itself (`own` below) takes those at the start. -/
def stdHandler (h : String) (k : EKind) (enc : String) (cs : Array Nat) (b : ByteArray) (s e : Nat) (whole : Bool := true) : BaseIO (Option (Value × Nat)) := do
  let part := if k == .dec then #[] else cs.extract s e
  match h with
  | "ignore" => return some (.lit "", e)
  | "replace" => return some (match k with
      | .enc => mkText (String.ofList (List.replicate (e - s) '?'))
      | .dec => .lit "\uFFFD"
      | .trans => mkText (String.ofList (List.replicate (e - s) '\uFFFD')), e)
  | "xmlcharrefreplace" =>
    if k != .enc then return none
    return some (mkText (part.foldl (fun a c => a ++ s!"&#{c};") ""), e)
  | "backslashreplace" =>
    if k == .dec then return some (mkText ((b.extract s e).data.foldl (fun a x => a ++ "\\x" ++ hexPad x.toNat 2) ""), e)
    return some (mkText (part.foldl (fun a c => a ++ escCode c) ""), e)
  | "namereplace" =>
    if k != .enc then return none
    let fns ← Syn.uniFns.get
    return some (mkText (part.foldl (fun a c => a ++ match (if c < 0xD800 || c ≥ 0xE000 then fns.charName (Char.ofNat c) else none) with | some n => "\\N{" ++ n ++ "}" | none => escCode c) ""), e)
  | "surrogatepass" =>
    let (w, be) := utf8Name enc
    if w == 0 then return none
    if k == .enc then
      let mut out := ByteArray.empty
      for c in part do
        if c < 0xD800 || c ≥ 0xE000 then return none
        let n := c
        out := out ++ (match w with
          | 3 => ⟨#[(0xE0 ||| (n >>> 12)).toUInt8, (0x80 ||| ((n >>> 6) &&& 63)).toUInt8, (0x80 ||| (n &&& 63)).toUInt8]⟩
          | 2 => if be then ⟨#[(n >>> 8).toUInt8, (n % 256).toUInt8]⟩ else ⟨#[(n % 256).toUInt8, (n >>> 8).toUInt8]⟩
          | _ => if be then ⟨#[0, 0, (n >>> 8).toUInt8, (n % 256).toUInt8]⟩ else ⟨#[(n % 256).toUInt8, (n >>> 8).toUInt8, 0, 0]⟩ : ByteArray)
      return some (.bytes out, e)
    if k == .dec then
      if s + w > b.size then return none
      let g (i : Nat) := (b.get! (s + i)).toNat
      let n := match w with
        | 3 => if g 0 &&& 0xF0 == 0xE0 && g 1 &&& 0xC0 == 0x80 && g 2 &&& 0xC0 == 0x80 then ((g 0 &&& 15) <<< 12) + ((g 1 &&& 63) <<< 6) + (g 2 &&& 63) else 0
        | 2 => if be then g 0 * 256 + g 1 else g 1 * 256 + g 0
        | _ => if be then ((g 0 * 256 + g 1) * 256 + g 2) * 256 + g 3 else ((g 3 * 256 + g 2) * 256 + g 1) * 256 + g 0
      if n < 0xD800 || n > 0xDFFF then return none
      return some (mkText (strN n), s + w)
    return none
  | "surrogateescape" =>
    if k == .enc then
      let kept := part.takeWhile fun c => 0xDC80 ≤ c && c ≤ 0xDCFF
      if kept.isEmpty || whole && kept.size < part.size then return none
      let part := kept
      return some (.bytes ⟨part.map fun c => (c - 0xDC00).toUInt8⟩, s + part.size)
    if k == .dec then
      let mut out := ""
      let mut i := s
      while i < e && i < s + 4 && (b.get! i).toNat ≥ 128 do
        out := out.push (chrN (0xDC00 + (b.get! i).toNat))
        i := i + 1
      return if i == s then none else some (mkText out, i)
    return none
  | _ => return none

def lookupHandler (h : String) : M Value := do
  match (← errHandlers.get)[h]? with
  | some f => return f
  | none => raise "LookupError" s!"unknown error handler name '{h}'"

/-- What one call of a codec keeps about its errors: the handler, looked for at the first of them only, and the exception, one for all of them. -/
structure ErrState where
  handler : Value := .unbound
  exc : Value := .unbound

/-- Ask the handler `f` about an error: the exception of the call, and the answer. -/
def askErr (st : Cell ErrState) (f : Value) (k : EKind) (enc : String) (src : Value) (s e : Nat) (why : String) : M (Value × Value) := do
  let x := (← st.get).exc
  let x ← if x matches .unbound then do
      let x ← call (excT k.exc) (if k == .trans then #[src, .int s, .int e, mkText why] else #[mkText enc, src, .int s, .int e, mkText why])
      st.modify ({ · with exc := x })
      pure x
    else do
      for (n, v) in [("start", Value.int s), ("end", .int e), ("reason", mkText why)] do setExcField x n v
      pure x
  return (x, ← call f #[x])

/-- What a handler of the library that refuses an error leaves: the error, or that it does not know this kind. -/
def refused {α : Type} (k : EKind) (h enc : String) (src : Value) (s e : Nat) (why : String) : M α := do
  if k != .enc && (h == "xmlcharrefreplace" || h == "namereplace") then
    typeError s!"don't know how to handle Unicode{if k == .dec then "Decode" else "Translate"}Error in error callback"
  codecErr k enc src s e why
/-- Apply an error handler. The object of a decoding error may be replaced by the handler. `own`: the handlers that the codec knows by itself, whatever the
program registered under their names; for what they do not answer, the registered one is asked. -/
def handleErr (st : Cell ErrState) (h : String) (k : EKind) (enc : String) (cs : Array Nat) (src : Value) (b : ByteArray) (s e : Nat) (why : String)
    (own : List String := []) : M (Value × Nat × ByteArray) := do
  if own.contains h then
    if h == "strict" then codecErr k enc src s e why
    if let some (v, p) ← stdHandler h k enc cs b s e (whole := false) then return (v, p, b)
  let mut f := (← st.get).handler
  if f matches .unbound then
    -- at the start of the interpreter nothing is registered yet
    if (← errHandlers.get).isEmpty && stdHandlers.contains h then
      match ← stdHandler h k enc cs b s e with
      | some (v, p) => return (v, p, b)
      | none => refused k h enc src s e why
    f ← lookupHandler h
    st.modify ({ · with handler := f })
  if let some h ← stdHandlerOf f then
    match ← stdHandler h k enc cs b s e with
    | some (v, p) => return (v, p, b)
    | none => refused k h enc src s e why
  let (x, r) ← askErr st f k enc src s e why
  let what := match k with | .enc => "encoding" | .dec => "decoding" | .trans => "translating"
  let bad {α : Type} : M α := typeError s!"{what} error handler must return ({if k == .enc then "str/bytes" else "str"}, int) tuple"
  let .tuple #[rep, pos] := r.prim | bad
  if !rep.prim.isText && !(k == .enc && rep.prim matches .bytes _) then bad
  let .int p := pos.prim | bad
  let b ← if k == .dec then do
      match (← excField x "object").prim with
      | .bytes b => pure b
      | _ => typeError "exception attribute object must be bytes"
    else pure b
  let n := if k == .dec then b.size else cs.size
  let q := if p < 0 then p + n else p
  if q < 0 || q > n then indexError s!"position {p} from error handler out of bounds"
  return (rep.prim, q.toNat, b)

-- ============================================================
-- Encoders
-- ============================================================

/-- `points`, in an array that has room for all of them from the start: one that grows leaves behind it twice what it holds at the end. -/
def pointsAt (s : String) : Array Nat := (s.foldl pointStep (Array.emptyWithCapacity s.length, false)).1
theorem pointsAt_eq (s : String) : pointsAt s = points s := rfl

/-- Encode character by character; runs of failing characters go to the error handler together when `runs`;
`repl` encodes the characters that a handler returns, when `f` only knows those of the text. -/
partial def encodeWith (s : String) (enc errors why : String) (f : Nat → Option ByteArray) (runs : Bool := true) (start : ByteArray := .empty) (unit : Nat := 1)
    (repl : Option (Nat → M (Option ByteArray)) := none) (own : List String := []) : M ByteArray := do
  textOk s 12
  let cs := pointsAt s
  let st ← mkCell ({} : ErrState)
  let mut out := start
  let mut i := 0
  -- where room is asked for again: until then no more than four bytes for each character
  let mut asked := 0
  while Nat.blt i cs.size do
    if Nat.ble asked i then bytesRoom out 0x40000; asked := i + 0x10000
    match f cs[i]! with
    | some b => out := out ++ b; i := i + 1
    | none =>
      let mut j := i + 1
      if runs then while Nat.blt j cs.size && (f cs[j]!).isNone do j := j + 1
      let (rep, p, _) ← handleErr st errors .enc enc cs (mkText s) .empty i j why own
      match rep with
      | .bytes b =>
        if b.size % unit != 0 then codecErr .enc enc (mkText s) i j why
        bytesRoom out b.size
        out := out ++ b
      | .str r | .wide r =>
        textOk r 12
        for c in pointsAt r do
          -- the Unicode encodings take ASCII only
          match ← (match repl with | some g => g c | none => pure (if enc.startsWith "utf-" && c > 127 then none else f c)) with
          | some b => out := out ++ b
          | none => codecErr .enc enc (mkText s) i j why
      | _ => pure ()
      i := p
  return out

def encUtf8 (s errors : String) : M ByteArray := do
  if !(hasSurr s) then return s.toUTF8
  encodeWith s "utf-8" errors "surrogates not allowed" (fun c => if isSurrN c then none else some (String.singleton (Char.ofNat c)).toUTF8)
    (own := ["replace", "ignore", "surrogatepass", "backslashreplace", "xmlcharrefreplace", "surrogateescape"])

def encNarrow (s errors : String) (ascii : Bool) : M ByteArray := do
  if s.utf8ByteSize == s.length then return s.toUTF8
  let lim := if ascii then 128 else 256
  if s.all (fun (c : Char) => decide (c.toNat < lim)) then return s.foldl (fun b c => b.push c.toNat.toUInt8) (.emptyWithCapacity s.length)
  encodeWith s (if ascii then "ascii" else "latin-1") errors s!"ordinal not in range({lim})" (fun c => if c < lim then some ⟨#[c.toUInt8]⟩ else none)
    (own := ["strict", "replace", "ignore", "backslashreplace", "xmlcharrefreplace", "surrogateescape"])

def unit16 (be : Bool) (n : Nat) : ByteArray := if be then ⟨#[(n / 256).toUInt8, (n % 256).toUInt8]⟩ else ⟨#[(n % 256).toUInt8, (n / 256).toUInt8]⟩
def unit32 (be : Bool) (n : Nat) : ByteArray := if be then unit16 be (n / 65536) ++ unit16 be (n % 65536) else unit16 be (n % 65536) ++ unit16 be (n / 65536)

@[extern c inline "({ const unsigned char* p_ = (const unsigned char*)lean_string_cstr(#1); size_t n_ = lean_string_size(#1) - 1, k_ = 0, i_; int be_ = #2, w_ = #3, m_ = #4; \
  for (i_ = 0; i_ < n_; i_++) k_ += w_ ? 2 * ((p_[i_] & 0xC0) != 0x80) : ((p_[i_] & 0xC0) != 0x80) + (p_[i_] >= 0xF0); \
  size_t z_ = 2 * k_ + (m_ ? 2 + 2 * w_ : 0); lean_object* r_ = lean_alloc_sarray(1, z_, z_); uint8_t* o_ = lean_sarray_cptr(r_); uint16_t v_; \
  if (m_) { if (w_ && be_) { *o_++ = 0; *o_++ = 0; } *o_++ = be_ ? 0xFE : 0xFF; *o_++ = be_ ? 0xFF : 0xFE; if (w_ && !be_) { *o_++ = 0; *o_++ = 0; } } \
  for (i_ = 0; i_ < n_;) { if (!w_) for (uint64_t q_; i_ + 8 <= n_ && (__builtin_memcpy(&q_, p_ + i_, 8), !(q_ & 0x8080808080808080ull)); i_ += 8, o_ += 16) for (int j_ = 0; j_ < 8; j_++) { v_ = be_ ? p_[i_ + j_] << 8 : p_[i_ + j_]; __builtin_memcpy(o_ + 2 * j_, &v_, 2); } \
  if (i_ >= n_) break; uint32_t c_ = p_[i_++]; if (c_ >= 0x80) { int e_ = c_ >= 0xF0 ? 3 : c_ >= 0xE0 ? 2 : 1; c_ &= 0x3F >> e_; while (e_-- && i_ < n_) c_ = c_ << 6 | (p_[i_++] & 0x3F); } \
  uint16_t h_ = c_ >> 16, l_ = (uint16_t)c_; int two_ = w_; if (!w_ && h_) { l_ = 0xDC00 | (c_ & 0x3FF); h_ = 0xD7C0 + (c_ >> 10); two_ = 1; } \
  if (two_ && w_ && !be_) { uint16_t t_ = h_; h_ = l_; l_ = t_; } \
  if (two_) { v_ = be_ ? __builtin_bswap16(h_) : h_; __builtin_memcpy(o_, &v_, 2); o_ += 2; } v_ = be_ ? __builtin_bswap16(l_) : l_; __builtin_memcpy(o_, &v_, 2); o_ += 2; } r_; })"]
private opaque encWidePrim (s : @& String) (be wide mark : Bool) : ByteArray
/-- UTF-16 or UTF-32 text of `s`, which holds no surrogate, after a byte order mark if asked for. -/
@[noinline] def encWide (s : @& String) (be wide mark : Bool) : ByteArray := encWidePrim s be wide mark

@[extern c inline "({ const uint8_t* p_ = lean_sarray_cptr(#1) + #4; size_t n_ = lean_sarray_size(#1) - #4, i_ = 0, k_ = 0, l_ = 0; int be_ = #2, w_ = #3; lean_object* r_ = lean_box(0); int ok_ = n_ == 0; \
  char* o_ = (n_ & (w_ ? 3 : 1)) ? 0 : (char*)malloc(2 * n_ + 1); \
  if (o_) { while (i_ < n_) { if (!w_) for (uint64_t q_; i_ + 16 < n_; i_ += 8) { __builtin_memcpy(&q_, p_ + i_, 8); if (q_ & (be_ ? 0x80FF80FF80FF80FFull : 0xFF80FF80FF80FF80ull)) break; for (int j_ = 0; j_ < 4; j_++) o_[k_++] = p_[i_ + 2 * j_ + be_]; l_ += 4; } \
  uint32_t a_ = be_ ? p_[i_] << 8 | p_[i_ + 1] : p_[i_ + 1] << 8 | p_[i_], c_ = a_; i_ += 2; \
  if (w_) { uint32_t b_ = be_ ? p_[i_] << 8 | p_[i_ + 1] : p_[i_ + 1] << 8 | p_[i_]; i_ += 2; c_ = be_ ? a_ << 16 | b_ : b_ << 16 | a_; if (c_ > 0x10FFFF || (c_ >= 0xD800 && c_ < 0xE000)) break; } \
  else if (a_ >= 0xD800 && a_ < 0xE000) { if (a_ >= 0xDC00 || i_ >= n_) { i_ = 0; break; } uint32_t b_ = be_ ? p_[i_] << 8 | p_[i_ + 1] : p_[i_ + 1] << 8 | p_[i_]; if (b_ < 0xDC00 || b_ > 0xDFFF) { i_ = 0; break; } i_ += 2; c_ = 0x10000 + ((a_ - 0xD800) << 10) + (b_ - 0xDC00); } \
  if (c_ < 0x80) o_[k_++] = c_; else if (c_ < 0x800) { o_[k_++] = 0xC0 | c_ >> 6; o_[k_++] = 0x80 | (c_ & 63); } \
  else if (c_ < 0x10000) { o_[k_++] = 0xE0 | c_ >> 12; o_[k_++] = 0x80 | (c_ >> 6 & 63); o_[k_++] = 0x80 | (c_ & 63); } \
  else { o_[k_++] = 0xF0 | c_ >> 18; o_[k_++] = 0x80 | (c_ >> 12 & 63); o_[k_++] = 0x80 | (c_ >> 6 & 63); o_[k_++] = 0x80 | (c_ & 63); } \
  l_++; if (i_ == n_) ok_ = 1; } \
  if (o_ && ok_) { r_ = lean_alloc_ctor(1, 1, 0); lean_ctor_set(r_, 0, lean_mk_string_unchecked(o_, k_, l_)); } free(o_); } r_; })"]
private opaque decWidePrim (b : @& ByteArray) (be wide : Bool) (i : USize) : Option String
/-- The text of UTF-16 or UTF-32 bytes from `i`, if they have no error. -/
@[noinline] private def decWideAt (b : @& ByteArray) (be wide : Bool) (i : USize) : Option String := decWidePrim b be wide i
def decWide (b : ByteArray) (be wide : Bool) (i : Nat) : Option String := if i ≤ b.size then decWideAt b be wide i.toUSize else none

/-- Byte order: -1 little, 1 big, 0 native with a mark. -/
def encUtf16 (s errors : String) (order : Int) (name : String) : M ByteArray :=
  let be := order > 0
  if !(hasSurr s) then do textOk s 2; return encWide s be false (order == 0) else
  encodeWith s name errors "surrogates not allowed" (fun c =>
    if isSurrN c then none else
    let n := c
    if n < 0x10000 then some (unit16 be n) else some (unit16 be (0xD800 + (n - 0x10000) / 1024) ++ unit16 be (0xDC00 + (n - 0x10000) % 1024)))
    (runs := false) (start := if order == 0 then ⟨#[0xFF, 0xFE]⟩ else .empty) (unit := 2)
def encUtf32 (s errors : String) (order : Int) (name : String) : M ByteArray :=
  if !(hasSurr s) then do textOk s 4; return encWide s (order > 0) true (order == 0) else
  encodeWith s name errors "surrogates not allowed" (fun c => if isSurrN c then none else some (unit32 (order > 0) c))
    (runs := false) (start := if order == 0 then ⟨#[0xFF, 0xFE, 0, 0]⟩ else .empty) (unit := 4)

def encEscape (s : String) (raw : Bool) : ByteArray :=
  foldP s (fun b n =>
    let c := Char.ofNat n
    if raw then
      if n < 256 then b.push n.toUInt8 else b ++ (escCode n).toUTF8
    else if c == '\\' then b ++ "\\\\".toUTF8 else if c == '\n' then b ++ "\\n".toUTF8 else if c == '\t' then b ++ "\\t".toUTF8 else if c == '\r' then b ++ "\\r".toUTF8
    else if n ≥ 32 && n < 127 then b.push n.toUInt8 else b ++ (escCode n).toUTF8) .empty

def b64chars : ByteArray := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8

def encUtf7 (s : String) : ByteArray := Id.run do
  let direct (n : Nat) : Bool := n < 128 && ((Char.ofNat n).isAlphanum || "'(),-./:? \t\n\r!\"#$%&*;<=>@[]^_`{|}".any (·.toNat == n))
  let mut out := ByteArray.empty
  let mut inB := false
  let mut bits := 0
  let mut nb := 0
  for n in points s do
    if direct n && !(inB == false && n == 43) then
      if inB then
        if nb > 0 then out := out.push b64chars[(bits <<< (6 - nb)) % 64]!
        bits := 0; nb := 0; inB := false
        if (Char.ofNat n).isAlphanum || n == 47 || n == 43 || n == 45 then out := out.push 45
      out := out.push n.toUInt8
    else
      if !inB then
        if n == 43 then out := (out.push 43).push 45; continue
        out := out.push 43
        inB := true
      let us := if n ≥ 0x10000 then [0xD800 + (n - 0x10000) / 1024, 0xDC00 + (n - 0x10000) % 1024] else [n]
      for u in us do
        bits := (bits <<< 16) ||| u
        nb := nb + 16
        while nb ≥ 6 do
          out := out.push b64chars[(bits >>> (nb - 6)) % 64]!
          nb := nb - 6
          bits := bits % (1 <<< nb)
  if inB then
    if nb > 0 then out := out.push b64chars[(bits <<< (6 - nb)) % 64]!
    out := out.push 45
  return out

-- ============================================================
-- Decoders
-- ============================================================

/-- What a decoder finds at a position. -/
inductive DStep where
  /-- Number of bytes used and text. -/
  | ok (n : Nat) (s : String)
  /-- Number of offending bytes and reason. -/
  | bad (n : Nat) (why : String)
  /-- The input ends too early: number of bytes and reason when it is final. -/
  | short (n : Nat) (why : String)

/-- Decode step by step: the text and the number of bytes used; `seen` is told of the valid pieces. -/
partial def decodeWith (b0 : ByteArray) (enc errors : String) (final : Bool) (f : ByteArray → Nat → DStep) (start : Nat := 0)
    (seen : Option (ByteArray → Nat → BaseIO Unit) := none) (own : List String := []) : M (String × Nat) := do
  let st ← mkCell ({} : ErrState)
  let mut b := b0
  let mut out := ""
  let mut i := start
  let mut asked := 0
  while Nat.blt i b.size do
    if Nat.ble asked i then textRoom out 0x40000; asked := i + 0x10000
    match f b i with
    | .ok n s =>
      if let some g := seen then g b i
      out := out ++ s
      i := i + n
    | .short n why =>
      if !final then break
      let (r, p, b') ← handleErr st errors .dec enc #[] (.bytes b) b i (i + n) why own
      if let some r := r.text? then
        textRoom out r.utf8ByteSize
        out := out ++ r
      b := b'
      i := p
    | .bad n why =>
      let (r, p, b') ← handleErr st errors .dec enc #[] (.bytes b) b i (i + n) why own
      if let some r := r.text? then
        textRoom out r.utf8ByteSize
        out := out ++ r
      b := b'
      i := p
  return (out, i)

def stepUtf8 (b : ByteArray) (i : Nat) : DStep :=
  let x := (b.get! i).toNat
  if x < 0x80 then .ok 1 (String.singleton (Char.ofNat x)) else
  if x < 0xC2 || x > 0xF4 then .bad 1 "invalid start byte" else
  let need := if x < 0xE0 then 1 else if x < 0xF0 then 2 else 3
  -- number of valid continuation bytes; the first one has a narrower range
  let valid := (List.range need).takeWhile fun k =>
    match b[i + 1 + k]? with
    | none => false
    | some y =>
      let y := y.toNat
      if k == 0 then
        (if x == 0xE0 then 0xA0 else if x == 0xF0 then 0x90 else 0x80) ≤ y && y ≤ (if x == 0xED then 0x9F else if x == 0xF4 then 0x8F else 0xBF)
      else 0x80 ≤ y && y ≤ 0xBF
  let k := valid.length
  -- the first half of a surrogate may still be completed, for `surrogatepass`
  if x == 0xED && i + 2 == b.size && 0xA0 ≤ b.get! (i + 1) && b.get! (i + 1) ≤ 0xBF then .short 1 "invalid continuation byte" else
  if k == need then .ok (need + 1) (ofRaw ((String.fromUTF8? (b.extract i (i + need + 1))).getD "\uFFFD"))
  else if i + 1 + k ≥ b.size then .short (k + 1) "unexpected end of data"
  else .bad (k + 1) "invalid continuation byte"

def decUtf8 (b : ByteArray) (errors : String) (final : Bool := true) : M (String × Nat) := do
  if let some s := utf8? b then return (ofRaw s, b.size)
  -- the longest valid beginning is taken at once
  decodeWith b "utf-8" errors final stepUtf8 (own := ["ignore", "replace", "surrogateescape"])

def latin1' (b : ByteArray) : String := latin1 b
def decAscii (b : ByteArray) (errors : String) : M String := do
  if allClass b asciiTable then return (utf8? b).getD ""
  return (← decodeWith b "ascii" errors true (own := ["replace", "surrogateescape", "ignore"]) fun b i =>
    if (b.get! i) < 128 then .ok 1 (String.singleton (Char.ofNat (b.get! i).toNat)) else .bad 1 "ordinal not in range(128)").1

/-- UTF-16: text, bytes used and byte order found. -/
def decUtf16 (b : ByteArray) (errors : String) (order : Int) (final : Bool) : M (String × Nat × Int) := do
  let (order, start) := if order == 0 && b.size ≥ 2 then
      if b.get! 0 == 0xFF && b.get! 1 == 0xFE then (-1, 2) else if b.get! 0 == 0xFE && b.get! 1 == 0xFF then (1, 2) else ((0 : Int), 0)
    else (order, 0)
  let be := order > 0
  if b.size > 0x40000 then sizeOk b.size 3
  if let some s := decWide b be false start then return (ofRaw s, b.size, order)
  let name := if be then "utf-16-be" else "utf-16-le"
  let u (b : ByteArray) (i : Nat) := let x := (b.get! i).toNat; let y := (b.get! (i + 1)).toNat; if be then x * 256 + y else y * 256 + x
  let (s, n) ← decodeWith b name errors final (start := start) fun b i =>
    if i + 1 ≥ b.size then .short 1 "truncated data" else
    let n := u b i
    if n < 0xD800 || n > 0xDFFF then .ok 2 (String.singleton (Char.ofNat n))
    else if n ≥ 0xDC00 then .bad 2 "illegal encoding"
    else if i + 3 ≥ b.size then .short (b.size - i) "unexpected end of data"
    else
      let m := u b (i + 2)
      if m < 0xDC00 || m > 0xDFFF then .bad 2 "illegal UTF-16 surrogate" else .ok 4 (strN (0x10000 + (n - 0xD800) * 1024 + (m - 0xDC00)))
  return (s, n, order)
def decUtf32 (b : ByteArray) (errors : String) (order : Int) (final : Bool) : M (String × Nat × Int) := do
  let (order, start) := if order == 0 && b.size ≥ 4 then
      if b.extract 0 4 == ⟨#[0xFF, 0xFE, 0, 0]⟩ then (-1, 4) else if b.extract 0 4 == ⟨#[0, 0, 0xFE, 0xFF]⟩ then (1, 4) else ((0 : Int), 0)
    else (order, 0)
  let be := order > 0
  if let some s := decWide b be true start then return (ofRaw s, b.size, order)
  let name := if be then "utf-32-be" else "utf-32-le"
  let (s, n) ← decodeWith b name errors final (start := start) fun b i =>
    if i + 3 ≥ b.size then .short (b.size - i) "truncated data" else
    let g (k : Nat) := (b.get! (i + k)).toNat
    let n := if be then ((g 0 * 256 + g 1) * 256 + g 2) * 256 + g 3 else ((g 3 * 256 + g 2) * 256 + g 1) * 256 + g 0
    if 0xD800 ≤ n && n < 0xE000 then .bad 4 "code point in surrogate code point range(0xd800, 0xe000)"
    else if n > 0x10FFFF then .bad 4 "code point not in range(0x110000)" else .ok 4 (strN n)
  return (s, n, order)

def hexDigitVal (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48) else if 97 ≤ n && n ≤ 102 then some (n - 87) else if 65 ≤ n && n ≤ 70 then some (n - 55) else none

/-- First invalid escape of a text: what follows the backslash (a character, or three octal digits), and where that begins, unless an error handler
had put another object in the place of the text. -/
abbrev BadEscape := String × Option Nat
def BadEscape.message (e : BadEscape) : String := if e.1.length > 1 then s!"invalid octal escape sequence '\\{e.1}'" else s!"invalid escape sequence '\\{e.1}'"

/-- `unicode_escape`; also returns the first invalid escape, for the warning. -/
def decEscape (b0 : ByteArray) (errors : String) (final : Bool) (raw : Bool) : M (String × Nat × Option BadEscape) := do
  let inv ← mkCell (none : Option BadEscape)
  let fns ← Syn.uniFns.get
  let enc := if raw then "rawunicodeescape" else "unicodeescape"
  let hex (b : ByteArray) (i k : Nat) (what : String) : DStep := Id.run do
    let mut n := 0
    let mut j := 0
    while j < k do
      match b[i + 2 + j]? with
      | none => return .short (2 + j) s!"truncated {what} escape"
      | some c => match hexDigitVal c with
        | some d => n := n * 16 + d
        | none => return .bad (2 + j) s!"truncated {what} escape"
      j := j + 1
    if n > 0x10FFFF then return .bad (2 + k) (if raw then "\\Uxxxxxxxx out of range" else "illegal Unicode character")
    return .ok (2 + k) (strN n)
  let step (b : ByteArray) (i : Nat) : DStep :=
    let c := b.get! i
    if c != 92 then .ok 1 (String.singleton (Char.ofNat c.toNat)) else
    match b[i + 1]? with
    | none => if raw then (if final then .ok 1 "\\" else .short 1 "") else .short 1 "\\ at end of string"
    | some d =>
      let d := Char.ofNat d.toNat
      if raw then
        if d == 'u' then hex b i 4 "\\uXXXX" else if d == 'U' then hex b i 8 "\\UXXXXXXXX" else .ok 2 ("\\".push d)
      else match d with
      | '\n' => .ok 2 "" | '\\' => .ok 2 "\\" | '\'' => .ok 2 "'" | '"' => .ok 2 "\"" | 'b' => .ok 2 "\x08" | 'f' => .ok 2 "\x0c"
      | 't' => .ok 2 "\t" | 'n' => .ok 2 "\n" | 'r' => .ok 2 "\r" | 'v' => .ok 2 "\x0b" | 'a' => .ok 2 "\x07"
      | 'x' => hex b i 2 "\\xXX" | 'u' => hex b i 4 "\\uXXXX" | 'U' => hex b i 8 "\\UXXXXXXXX"
      | 'N' =>
        if b[i + 2]? != some 123 then (if i + 2 ≥ b.size then DStep.short (b.size - i) "malformed \\N character escape" else .bad 2 "malformed \\N character escape") else
        match (b.extract (i + 3) b.size).data.idxOf? 125 with
        | none => .short (b.size - i) "malformed \\N character escape"
        | some 0 => .bad 3 "malformed \\N character escape"
        | some k => match fns.lookup (latin1' (b.extract (i + 3) (i + 3 + k))) with
          | some s => .ok (k + 4) s
          | none => .bad (k + 4) "unknown Unicode character name"
      | _ =>
        if '0' ≤ d && d ≤ '7' then
          let ds := ((b.extract (i + 1) (i + 4)).toList.takeWhile fun x => 48 ≤ x && x ≤ 55)
          .ok (1 + ds.length) (strN (ds.foldl (fun a x => a * 8 + (x.toNat - 48)) 0))
        else .ok 2 ("\\".push d)
  -- first unknown escape
  let unknown (b : ByteArray) (i : Nat) : BaseIO Unit := do
    if b.get! i != 92 || (← inv.get).isSome then return
    let d := Char.ofNat (b[i + 1]?.getD 0).toNat
    let at_ := if b == b0 then some (i + 1) else none
    if !("\n\\'\"bftnrvaxuUN01234567".any (· == d)) then inv.set (some (String.singleton d, at_))
    else if '4' ≤ d && d ≤ '7' then
      let ds := ((b.extract (i + 1) (i + 4)).toList.takeWhile fun x => 48 ≤ x && x ≤ 55)
      if ds.length == 3 then inv.set (some (String.ofList (ds.map fun x => Char.ofNat x.toNat), at_))
  let (s, n) ← decodeWith b0 enc errors final step (seen := if raw then none else some unknown)
  return (s, if final then b0.size else n, ← inv.get)

/-- Escapes of bytes literals; `none` when the text ends with a backslash. -/
def bytesUnescape (b : ByteArray) (errors : String) : M (ByteArray × Option BadEscape) := do
  let mut out := ByteArray.empty
  let mut inv := none
  let mut i := 0
  while i < b.size do
    let c := b.get! i
    if c != 92 then out := out.push c; i := i + 1; continue
    let some d := b[i + 1]? | valueError "Trailing \\ in string"
    let dc := Char.ofNat d.toNat
    let one (x : Nat) : UInt8 := x.toUInt8
    match dc with
    | '\n' => i := i + 2
    | '\\' | '\'' | '"' => out := out.push d; i := i + 2
    | 'b' => out := out.push 8; i := i + 2
    | 'f' => out := out.push 12; i := i + 2
    | 't' => out := out.push 9; i := i + 2
    | 'n' => out := out.push 10; i := i + 2
    | 'r' => out := out.push 13; i := i + 2
    | 'v' => out := out.push 11; i := i + 2
    | 'a' => out := out.push 7; i := i + 2
    | 'x' =>
      match (b[i + 2]?).bind hexDigitVal, (b[i + 3]?).bind hexDigitVal with
      | some x, some y => out := out.push (one (x * 16 + y)); i := i + 4
      | x, _ =>
        match errors with
        | "strict" => valueError s!"invalid \\x escape at position {i}"
        | "replace" => out := out.push 63
        | "ignore" => pure ()
        | e => valueError s!"decoding error; unknown error handling code: {e}"
        i := i + (if x.isSome then 3 else 2)
    | _ =>
      if '0' ≤ dc && dc ≤ '7' then
        let ds := ((b.extract (i + 1) (i + 4)).toList.takeWhile fun x => 48 ≤ x && x ≤ 55)
        let v := ds.foldl (fun a x => a * 8 + (x.toNat - 48)) 0
        if v > 255 && inv.isNone then inv := some (String.ofList (ds.map fun x => Char.ofNat x.toNat), some (i + 1))
        out := out.push (one v)
        i := i + 1 + ds.length
      else
        if inv.isNone then inv := some (String.singleton dc, some (i + 1))
        out := (out.push 92).push d
        i := i + 2
  return (out, inv)

partial def decUtf7 (b0 : ByteArray) (errors : String) (final : Bool) : M (String × Nat) := do
  let mut b := b0
  let mut out := ""
  let mut i := 0
  let mut inB := false
  let mut bits := 0
  let mut nb := 0
  let mut surr := 0
  let mut start := 0
  let mut startOut := 0
  let val (c : UInt8) : Option Nat := (b64chars.data.idxOf? c)
  let st ← mkCell ({} : ErrState)
  repeat
    let mut err : Option (Nat × Nat × String) := none
    while Nat.blt i b.size && err.isNone do
      let c := b.get! i
      if inB then
        match val c with
        | some v =>
          bits := (bits <<< 6) ||| v
          nb := nb + 6
          i := i + 1
          if nb ≥ 16 then
            let u := bits >>> (nb - 16)
            nb := nb - 16
            bits := bits % (1 <<< nb)
            if surr != 0 then
              if 0xDC00 ≤ u && u < 0xE000 then
                out := pushN out (0x10000 + (surr - 0xD800) * 1024 + (u - 0xDC00))
                surr := 0
                continue
              else
                out := out.push (chrN surr)
                surr := 0
            if 0xD800 ≤ u && u < 0xDC00 then surr := u else out := out.push (chrN u)
        | none =>
          inB := false
          if nb ≥ 6 then
            i := i + 1
            err := some (start, i, "partial character in base-64 shift sequence")
          else if nb > 0 && bits != 0 then
            i := i + 1
            err := some (start, i, "non-zero padding bits in base-64 shift sequence")
          else
            if surr != 0 && c != 43 && c.toNat < 128 then out := out.push (chrN surr)
            surr := 0
            if c == 45 then i := i + 1
      else if c == 43 then
        start := i
        i := i + 1
        if b[i]? == some 45 then i := i + 1; out := out.push '+'
        else if (b[i]?).any fun x => (val x).isNone then
          i := i + 1
          err := some (start, i, "ill-formed sequence")
        else
          inB := true
          bits := 0; nb := 0; surr := 0
          startOut := out.utf8ByteSize
      else if c.toNat < 128 then
        i := i + 1
        out := out.push (Char.ofNat c.toNat)
      else
        i := i + 1
        err := some (i - 1, i, "unexpected special character")
    if err.isNone && inB && final then
      inB := false
      if surr != 0 || nb ≥ 6 || (nb > 0 && bits != 0) then err := some (start, b.size, "unterminated shift sequence")
    match err with
    | none => break
    | some (s, e, why) =>
      let (r, p, b') ← handleErr st errors .dec "utf7" #[] (.bytes b) b s e why
      if let some r := r.text? then
        textRoom out r.utf8ByteSize
        out := out ++ r
      b := b'
      i := p
      surr := 0; nb := 0; bits := 0
  if inB && !final then
    return (String.Pos.Raw.extract out 0 ⟨startOut⟩, start)
  return (out, i)

-- ============================================================
-- By name
-- ============================================================

/-- Checks made in development mode (`-X dev`): the codec, then the error handler, must exist. -/
initialize devCheck : Cell (Option (String → String → M Unit)) ← mkCell none

/-- The name of an encoding or of an error handler goes to C as UTF-8 text without zeros. -/
def checkName (n : String) : M Unit := do
  if n.any (fun (c : Char) => c.toNat == 0) then valueError "embedded null character"
  if hasSurr n then discard <| encUtf8 n "strict"

def encodeS (s : String) (enc errors : String) : M ByteArray := do
  sizeOk s.utf8ByteSize
  if enc != "utf-8" then checkName enc
  if errors != "strict" then checkName errors
  if let some f ← devCheck.get then f enc errors
  match normEncName enc with
  | "utf_8" | "utf8" => encUtf8 s errors
  | "ascii" | "us_ascii" => encNarrow s errors true
  | "latin_1" | "latin1" | "iso_8859_1" | "iso8859_1" => encNarrow s errors false
  | "utf_16" | "utf16" => encUtf16 s errors 0 "utf-16"
  | "utf_32" | "utf32" => encUtf32 s errors 0 "utf-32"
  | _ =>
    match ← (← codecHook.get) true (mkText s) enc errors with
    | .bytes b => return b
    | .bytearray r =>
      issue "RuntimeWarning" s!"encoder {enc} returned bytearray instead of bytes; use codecs.encode() to encode to arbitrary types"
      cellBytes r
    | v => typeError s!"'{enc}' encoder returned '{← typeName v}' instead of 'bytes'; use codecs.encode() to encode to arbitrary types"

def decodeB (b : ByteArray) (enc errors : String) : M String := do
  sizeOk b.size
  if enc != "utf-8" then checkName enc
  if errors != "strict" then checkName errors
  if let some f ← devCheck.get then f enc errors
  -- where there is nothing to decode, no codec is looked for
  if b.size == 0 then return ""
  match normEncName enc with
  | "utf_8" | "utf8" => return (← decUtf8 b errors).1
  | "ascii" | "us_ascii" => decAscii b errors
  | "latin_1" | "latin1" | "iso_8859_1" | "iso8859_1" => return latin1' b
  | "utf_16" | "utf16" => return (← decUtf16 b errors 0 true).1
  | "utf_32" | "utf32" => return (← decUtf32 b errors 0 true).1
  | _ =>
    match ← (← codecHook.get) false (.bytes b) enc errors with
    | .str s => return s  -- one form: the other is below
    | v => match v.prim with
      | .str s | .wide s => return s
      | _ => typeError s!"'{enc}' decoder returned '{← typeName v}' instead of 'str'; use codecs.decode() to decode to arbitrary types"

end LeanPython.VM
