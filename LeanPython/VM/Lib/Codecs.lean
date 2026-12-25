/- `_codecs` and `unicodedata`. -/
import LeanPython.VM.Memview
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM

/-- Search functions and the results found, by normalized name. -/
initialize codecSearch : Cell (Array Value) ← mkCell #[]
initialize codecCache : Cell (Std.HashMap String Value) ← mkCell {}
initialize codecReady : Cell Bool ← mkCell false

def lookupCodec (enc : String) : M Value := do
  checkName enc
  let key := (enc.map fun c => if c == ' ' then '-' else c).toLower
  let key := normEncLoose key
  if let some v := (← codecCache.get)[key]? then return v
  if !(← codecReady.get) then
    codecReady.set true
    discard <| importModule "encodings"
  let mut found := Value.none
  for f in ← codecSearch.get do
    let r ← call f #[.str key]
    if r matches .none then continue
    match r.prim with
    | .tuple t => if t.size != 4 then typeError "codec search functions must return 4-tuples"
    | _ => typeError "codec search functions must return 4-tuples"
    found := r
    break
  if found matches .none then raise "LookupError" s!"unknown encoding: {enc}"
  codecCache.modify (·.insert key found)
  return found
where
  /-- Lower case, spaces and hyphens as underscores. -/
  normEncLoose (s : String) : String := normEncName s |> fun n => if n.isEmpty then s else n

def codecPart (v : Value) (i : Nat) : Value := match v.prim with | .tuple t => t[i]?.getD .none | _ => .none

/-- Call the encoder or decoder of a registered codec. -/
def runCodec (enc : Bool) (obj : Value) (name errors : String) (textOnly : Bool) : M Value := do
  let c ← lookupCodec name
  if textOnly then
    if let some t ← tryAttr c "_is_text_encoding" then
      if !(← truthy t) then
        raise "LookupError" s!"'{name}' is not a text encoding; use codecs.{if enc then "encode" else "decode"}() to handle arbitrary codecs"
  let f := codecPart c (if enc then 0 else 1)
  let r ← try call f (if errors == "strict" then #[obj] else #[obj, .str errors])
    catch e =>
      -- tell which codec failed
      if ← isExc e "Exception" then
        discard <| callMeth e "add_note" #[.str s!"{if enc then "encoding" else "decoding"} with '{name}' codec failed"]
      throw e
  match r.prim with
  | .tuple #[x, _] => return x
  | _ => typeError s!"{if enc then "encoder" else "decoder"} must return a tuple (object, integer)"

/-- What CPython verifies about each conversion in development mode. -/
def checkNames (enc errors : String) : M Unit := do
  if !["utf-8", "utf8", "ascii"].contains enc then discard <| lookupCodec enc
  if !["strict", "ignore", "replace", "surrogateescape", "surrogatepass"].contains errors then discard <| lookupHandler errors

/-- Class of what `charmap_build` returns when the table allows it. -/
initialize encMapT : Value ← do
  let t ← mkCls "builtins" "EncodingMap" (final := true)
  if let .cls r := t then modCls r ({ · with noNew := true })
  return t
/-- What an `EncodingMap` holds: the byte for each character, and the size that its three tables have in CPython. -/
structure EncMap where
  bytes : Std.HashMap Nat Nat
  size : Nat
instance : Inhabited EncMap := ⟨{}, 0⟩

/-- `PyUnicode_BuildEncodingMap`: a dict if the first character is not a null one, or if one is out of the first plane. -/
def charmapBuild (s : String) : M Value := do
  let cs := (s.toList.take 256).map fun c => ordC c
  if cs.isEmpty then typeError "bad argument type for built-in operation"
  if cs.head! != 0 || cs.tail.any fun c => c == 0 || c > 0xFFFF then
    let r ← mkU Dict.empty
    for (c, i) in cs.zipIdx do dictSetR r (.int c) (.int i)
    return .dict r
  let used := (cs.zipIdx.drop 1).filter (·.1 != 0xFFFE)
  let parts (bits : Nat) : Nat := (used.foldl (init := ({} : Std.HashSet Nat)) fun t (c, _) => t.insert (c >>> bits)).size
  let m : EncMap := { bytes := used.foldl (init := ({} : Std.HashMap Nat Nat).insert 0 0) fun t (c, i) => t.insert c i, size := 63 + 16 * parts 11 + 128 * parts 7 }
  mkObj encMapT (.opq (← mkU m))

def charmapEnc (s errors : String) (map : Value) : M Value := do
  let fast ← match map with
    | .obj c _ (.opq u) => if c.is encMapT then pure (some (← (u.ref EncMap).get).bytes) else pure none
    | _ => pure none
  let one (c : Char) : M (Option ByteArray) := do
    if let some t := fast then return t[ordC c]?.map fun n => ⟨#[n.toUInt8]⟩
    let r ← try getitem map (.int (ordC c))
      catch e => if ← isExc e "LookupError" then return none else throw e
    match r.prim with
    | .none => return none
    | .int n => if n < 0 || n > 255 then typeError "character mapping must be in range(256)" else return some ⟨#[n.toNat.toUInt8]⟩
    | .bytes b => return some b
    | _ => typeError s!"character mapping must return integer, bytes or None, not {← typeName r}"
  let cs := (String.chars! s)
  let mut memo : Std.HashMap Char (Option ByteArray) := {}
  for c in cs do if !memo.contains c then memo := memo.insert c (← one c)
  let tab := memo
  let known (c : Char) : Option ByteArray := (tab[c]?).join
  return .tuple #[.bytes (← encodeWith s "charmap" errors "character maps to <undefined>" known (repl := some one)), .int cs.size]

/-- The last decoding table given as a string, taken apart. -/
initialize lastTable : Cell (String × Array (Option String)) ← mkCell ("", #[])

partial def charmapDec (b : ByteArray) (errors : String) (map : Value) : M Value := do
  let finish (t : Array (Option String)) : M Value := do
    let (s, _) ← decodeWith b "charmap" errors true fun b i =>
      match t[(b.get! i).toNat]?.join with | some s => .ok 1 s | none => .bad 1 "character maps to <undefined>"
    return .tuple #[.str s, .int b.size]
  if let .str m := map then
    let (m', t) ← lastTable.get
    if m == m' then return ← finish t
    let t := (m.toList.take 256).toArray.map fun c => if c == '\uFFFE' then none else some (String.singleton c)
    lastTable.set (m, t)
    return ← finish t
  let mut tab : Array (Option String) := Array.replicate 256 none
  let mut seen := Array.replicate 256 false
  for x in b.data do
    let i := x.toNat
    if seen[i]! then continue
    seen := seen.set! i true
    let r ← match ← (try some <$> getitem map (.int i) catch e => if ← isExc e "LookupError" then pure none else throw e) with
      | none => pure none
      | some r => match r.prim with
        | .none => pure none
        | .int n => if n < 0 || n > 0x10FFFF then typeError "character mapping must be in range(0x110000)" else pure (some (String.singleton (chrN n.toNat)))
        | .str s => pure (some s)
        | _ => typeError s!"character mapping must return integer, None or str"
    tab := tab.set! i (if r == some "\uFFFE" then none else r)
  finish tab

def initCodecs : BaseIO Unit := do
  regS encMapT "size" "" fun v _ => do
    let .obj _ _ (.opq u) := v | return .none
    return .int (← (u.ref EncMap).get).size
  codecHook.set fun enc v name errors => runCodec enc v name errors true
  defMod "_codecs" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_codecs" n sig g
    let errs (v : Value) : M String := do match v with | .unbound | .none => return "strict" | v => strArg v "errors"
    let bytes (v : Value) : M ByteArray := do
      match v.prim with
      | .str s => return s.toUTF8
      | _ => match ← bytesOf? v with | some b => return b | none => typeError s!"a bytes-like object is required, not '{← typeName v}'"
    let bytesOnly (v : Value) : M ByteArray := do
      match ← bytesOf? v with | some b => return b | none => typeError s!"a bytes-like object is required, not '{← typeName v}'"
    let str (v : Value) (n : String) : M String := do match v.prim with | .str s => return s | _ => typeError s!"{n}() argument 1 must be str, not {← typeName v}"
    let enc (n : String) (g : String → String → M ByteArray) := f n "str, errors=, /" fun a => do
      let s ← str a[0]! n
      return .tuple #[.bytes (← g s (← errs a[1]!)), .int s.length]
    let encO (n : String) (g : String → String → Int → M ByteArray) := f n "str, errors=, byteorder=, /" fun a => do
      let s ← str a[0]! n
      return .tuple #[.bytes (← g s (← errs a[1]!) (← optInt a[2]! 0)), .int s.length]
    let dec (n : String) (g : ByteArray → String → Bool → M (String × Nat)) := f n "data, errors=, final=, /" fun a => do
      withBytes a[0]! fun b => do
        let (s, k) ← g b (← errs a[1]!) (← optBool a[2]! false)
        return .tuple #[.str s, .int k]
    let decOrd (n : String) (g : ByteArray → String → Bool → M (String × Nat × Int)) := dec n fun b e fin => do let (s, k, _) ← g b e fin; return (s, k)
    let ex (n : String) (g : ByteArray → String → Int → Bool → M (String × Nat × Int)) := f n "data, errors=, byteorder=, final=, /" fun a => do
      withBytes a[0]! fun b => do
        let (s, k, o) ← g b (← errs a[1]!) (← optInt a[2]! 0) (← optBool a[3]! false)
        return .tuple #[.str s, .int k, .int o]
    let warnEsc (inv : Option String) (what : String) : M Unit := do
      if let some s := inv then
        issue "DeprecationWarning" (if s.length > 1 then s!"invalid octal escape sequence '\\{s}'" else s!"invalid escape sequence '\\{s}'") |> fun x => (let _ := what; x)
    for h in stdHandlers do
      let v := (← fnV (h ++ "_errors") fun a _ => do
        let some x := a[0]? | typeError s!"_codecs.{h}_errors() takes exactly one argument (0 given)"
        let kind ← if ← isExc x "UnicodeEncodeError" then pure (some EKind.enc) else if ← isExc x "UnicodeDecodeError" then pure (some EKind.dec)
          else if ← isExc x "UnicodeTranslateError" then pure (some EKind.trans) else pure none
        if h == "strict" then
          if ← isExc x "BaseException" then throw x else typeError "codec must pass exception instance"
        let some k := kind | typeError s!"don't know how to handle {← typeName x} in error callback"
        let o ← excField x "object"
        if k == .trans && h.startsWith "surrogate" then typeError s!"don't know how to handle {← typeName x} in error callback"
        let (cs, b) ← match k, o.prim with
          | .dec, .bytes b => pure (#[], b)
          | .dec, _ => typeError "object attribute must be bytes"
          | _, .str s => pure ((String.chars! s), ByteArray.empty)
          | _, _ => typeError "object attribute must be unicode"
        let n := if k == .dec then b.size else cs.size
        let s0 ← index (← excField x "start")
        let e0 ← index (← excField x "end")
        let s := (min (max s0 0) ((n : Int) - 1)).toNat
        let e := (min (max e0 1) n).toNat
        let encName ← if k == .trans then pure "" else strV (← excField x "encoding")
        match ← stdHandler h k encName cs b s (max s e) with
        | some (r, p) => return .tuple #[r, .int p]
        | none => if ["ignore", "replace", "xmlcharrefreplace", "namereplace"].contains h then typeError s!"don't know how to handle {← typeName x} in error callback" else throw x)
      -- marked, to recognise handlers that were not replaced
      stdHandlerFns.modify (·.insert (h ++ "_errors") v)
      errHandlers.modify (·.insert h v)
    return [
      ← f "register" "search_function, /" fun a => do
        if !(← isCallable a[0]!) then typeError "argument must be callable"
        codecSearch.modify (·.push a[0]!); return .none,
      ← f "unregister" "search_function, /" fun a => do
        let l ← codecSearch.get
        match l.findIdx? (·.is a[0]!) with
        | some i => codecSearch.set (l.eraseIdxIfInBounds i); codecCache.set {}
        | none => pure ()
        return .none,
      ← f "lookup" "encoding, /" fun a => do
        match a[0]!.prim with | .str s => discard <| encUtf8 s "strict"; lookupCodec s | _ => typeError s!"lookup() argument must be str, not {← typeName a[0]!}",
      ← f "encode" "obj, encoding=, errors=" fun a => do
        runCodec true a[0]! (← strArg (dUnb a[1]! (.str "utf-8")) "encode() argument 'encoding'") (← strArg (dUnb a[2]! (.str "strict")) "encode() argument 'errors'") false,
      ← f "decode" "obj, encoding=, errors=" fun a => do
        runCodec false a[0]! (← strArg (dUnb a[1]! (.str "utf-8")) "decode() argument 'encoding'") (← strArg (dUnb a[2]! (.str "strict")) "decode() argument 'errors'") false,
      ← f "register_error" "errors, handler, /" fun a => do
        let n ← match a[0]!.prim with | .str s => pure s | _ => typeError s!"register_error() argument 1 must be str, not {← typeName a[0]!}"
        if !(← isCallable a[1]!) then typeError "handler must be callable"
        errHandlers.modify (·.insert n a[1]!); return .none,
      ← f "lookup_error" "name, /" fun a => do
        match a[0]!.prim with | .str s => discard <| encUtf8 s "strict"; lookupHandler s | _ => typeError s!"lookup_error() argument must be str, not {← typeName a[0]!}",
      ← enc "utf_8_encode" encUtf8, ← enc "utf_7_encode" fun s _ => return encUtf7 s,
      ← enc "ascii_encode" fun s e => encNarrow s e true, ← enc "latin_1_encode" fun s e => encNarrow s e false,
      ← encO "utf_16_encode" fun s e o => encUtf16 s e o (if o == 0 then "utf-16" else if o < 0 then "utf-16-le" else "utf-16-be"),
      ← enc "utf_16_le_encode" fun s e => encUtf16 s e (-1) "utf-16-le", ← enc "utf_16_be_encode" fun s e => encUtf16 s e 1 "utf-16-be",
      ← encO "utf_32_encode" fun s e o => encUtf32 s e o (if o == 0 then "utf-32" else if o < 0 then "utf-32-le" else "utf-32-be"),
      ← enc "utf_32_le_encode" fun s e => encUtf32 s e (-1) "utf-32-le", ← enc "utf_32_be_encode" fun s e => encUtf32 s e 1 "utf-32-be",
      ← enc "unicode_escape_encode" fun s _ => return encEscape s false, ← enc "raw_unicode_escape_encode" fun s _ => return encEscape s true,
      ← dec "utf_8_decode" (fun b e fin => decUtf8 b e fin), ← dec "utf_7_decode" decUtf7,
      ← f "ascii_decode" "data, errors=, /" fun a => do let b ← bytesOnly a[0]!; return .tuple #[.str (← decAscii b (← errs a[1]!)), .int b.size],
      ← f "latin_1_decode" "data, errors=, /" fun a => do let b ← bytesOnly a[0]!; return .tuple #[.str (latin1' b), .int b.size],
      ← decOrd "utf_16_decode" fun b e fin => decUtf16 b e 0 fin, ← decOrd "utf_16_le_decode" fun b e fin => decUtf16 b e (-1) fin,
      ← decOrd "utf_16_be_decode" fun b e fin => decUtf16 b e 1 fin, ← ex "utf_16_ex_decode" fun b e o fin => decUtf16 b e o fin,
      ← decOrd "utf_32_decode" fun b e fin => decUtf32 b e 0 fin, ← decOrd "utf_32_le_decode" fun b e fin => decUtf32 b e (-1) fin,
      ← decOrd "utf_32_be_decode" fun b e fin => decUtf32 b e 1 fin, ← ex "utf_32_ex_decode" fun b e o fin => decUtf32 b e o fin,
      ← f "unicode_escape_decode" "data, errors=, final=, /" fun a => do
        let (s, n, inv) ← decEscape (← bytes a[0]!) (← errs a[1]!) (← optBool a[2]! true) false
        warnEsc inv ""
        return .tuple #[.str s, .int n],
      ← f "raw_unicode_escape_decode" "data, errors=, final=, /" fun a => do
        let (s, n, _) ← decEscape (← bytes a[0]!) (← errs a[1]!) (← optBool a[2]! true) true
        return .tuple #[.str s, .int n],
      ← f "escape_decode" "data, errors=, /" fun a => do
        let b ← bytes a[0]!
        let (r, inv) ← bytesUnescape b (← errs a[1]!)
        warnEsc inv ""
        return .tuple #[.bytes r, .int b.size],
      ← f "escape_encode" "data, errors=, /" fun a => do
        let .bytes b := a[0]!.prim | typeError s!"escape_encode() argument 1 must be bytes, not {← typeName a[0]!}"
        let r := b.data.foldl (fun (o : ByteArray) x =>
          if x == 39 || x == 92 then (o.push 92).push x else if x == 9 then o ++ "\\t".toUTF8 else if x == 10 then o ++ "\\n".toUTF8 else if x == 13 then o ++ "\\r".toUTF8
          else if x < 32 || x ≥ 127 then o ++ ("\\x" ++ hexPad x.toNat 2).toUTF8 else o.push x) .empty
        return .tuple #[.bytes r, .int b.size],
      ← f "charmap_encode" "str, errors=, mapping=, /" fun a => do
        let s ← str a[0]! "charmap_encode"
        if a[2]! matches .unbound | .none then return .tuple #[.bytes (← encNarrow s (← errs a[1]!) false), .int s.length]
        charmapEnc s (← errs a[1]!) a[2]!,
      ← f "charmap_decode" "data, errors=, mapping=, /" fun a => do
        let b ← bytesOnly a[0]!
        if a[2]! matches .unbound | .none then return .tuple #[.str (latin1' b), .int b.size]
        charmapDec b (← errs a[1]!) a[2]!,
      ← f "charmap_build" "map, /" fun a => do
        charmapBuild (← strArg a[0]! "charmap_build() argument"),
      ← f "readbuffer_encode" "data, errors=, /" fun a => do let b ← bytes a[0]!; return .tuple #[.bytes b, .int b.size]]

-- ============================================================
-- unicodedata
-- ============================================================

initialize ucdT : Value ← mkCls "unicodedata" "UCD" (final := true)

def initUnicodedata : BaseIO Unit := do
  regStatic ucdT "__new__" fun _ _ => typeError "cannot create 'unicodedata.UCD' instances"
  let old (t : String) : Thunk Uni.Ranges := Uni.table t
  let oCat := old "category32"
  let oBidi := old "bidi32"
  let oWidth := old "width32"
  let oMirr := old "mirrored32"
  let oDec := old "decimal32"
  let oNum := old "numeric32"
  let oDecomp := old "decomp32"
  let chr (fn : String) (v : Value) (first : Bool) : M Nat := do
    let what := if first then "argument 1" else "argument"
    match v.prim with
    | .str s => match s.toList with
      | [c] => return ordC c
      | l => typeError s!"{fn}() {what} must be a unicode character, not str" |> fun x => (let _ := l; x)
    | _ => typeError s!"{fn}() {what} must be a unicode character, not {← typeName v}"
  let pick (is32 : Bool) (o : Thunk Uni.Ranges) (n : Nat) (d : String) : String :=
    if !is32 then d else match o.get.get? n with | some "-" => "" | some s => s | none => d
  let isOld (n : Nat) : Bool := pick true oCat n (Uni.category n) != "Cn" || Uni.category n == "Cn"
  let frac (s : String) : Value := match s.splitOn "/" with
    | [a, b] => .float ((a.toInt?.getD 0 |> Float.ofInt) / (b.toInt?.getD 1 |> Float.ofInt))
    | _ => match s.toInt? with
      | some n => .float (Float.ofInt n)
      | none => .float (match s.splitOn "." with | [a, _] => Float.ofInt (a.toInt?.getD 0) | _ => 0)
  let normName (f : String) : M (Bool × Bool) := do match f with
    | "NFC" => return (false, true) | "NFKC" => return (true, true) | "NFD" => return (false, false) | "NFKD" => return (true, false)
    | _ => valueError "invalid normalization form"
  let fns (is32 : Bool) : List (String × String × (Array Value → M Value)) := [
    ("category", "chr, /", fun a => do let n ← chr "category" a[0]! false; return .str (pick is32 oCat n (Uni.category n))),
    ("bidirectional", "chr, /", fun a => do let n ← chr "bidirectional" a[0]! false; return .str (pick is32 oBidi n ((Uni.tBidi.get.get? n).getD ""))),
    ("combining", "chr, /", fun a => do let n ← chr "combining" a[0]! false; return .int (if is32 && !isOld n then 0 else Uni.combining n)),
    ("mirrored", "chr, /", fun a => do let n ← chr "mirrored" a[0]! false; return .int (if pick is32 oMirr n (if Uni.tMirrored.get.has n then "1" else "0") == "1" then 1 else 0)),
    ("east_asian_width", "chr, /", fun a => do let n ← chr "east_asian_width" a[0]! false; return .str (pick is32 oWidth n ((Uni.tWidth.get.get? n).getD "N"))),
    ("decomposition", "chr, /", fun a => do
      let n ← chr "decomposition" a[0]! false
      return .str ((pick is32 oDecomp n ((Uni.tDecomp.get.get? n).getD "")).replace "," " ")),
    ("decimal", "chr, default=, /", fun a => do
      let n ← chr "decimal" a[0]! true
      match (pick is32 oDec n ((Uni.tDecimal.get.get? n).getD "-1")).toInt? with
      | some k => if k ≥ 0 then return .int k
      | none => pure ()
      if a[1]! matches .unbound then valueError "not a decimal" else return a[1]!),
    ("digit", "chr, default=, /", fun a => do
      let n ← chr "digit" a[0]! true
      match (Uni.tDigit.get.get? n).bind (·.toNat?) with
      | some k => return .int k
      | none => if a[1]! matches .unbound then valueError "not a digit" else return a[1]!),
    ("numeric", "chr, default=, /", fun a => do
      let n ← chr "numeric" a[0]! true
      match pick is32 oNum n ((Uni.tNumeric.get.get? n).getD "") with
      | "" | "-1" | "-1.0" => if a[1]! matches .unbound then valueError "not a numeric character" else return a[1]!
      | s => return frac s),
    ("name", "chr, default=, /", fun a => do
      let n ← chr "name" a[0]! true
      match if is32 && !isOld n then none else Uni.charName n with
      | some s => return .str s
      | none => if a[1]! matches .unbound then valueError "no such name" else return a[1]!),
    ("lookup", "name, /", fun a => do
      let s ← match a[0]!.prim with | .str s => pure s | _ => typeError s!"lookup() argument must be str, not {← typeName a[0]!}"
      if s.length > 256 then keyError (.str "name too long")
      match (Uni.lookup s (!is32) (!is32)).filter fun r => !is32 || isOld (r.toList.headD ' ').toNat with
      | some r => return .str r
      | none => keyError (.str s!"undefined character name '{s}'")),
    ("normalize", "form, unistr, /", fun a => do
      let (k, c) ← normName (← strArg a[0]! "normalize() argument 1")
      let s ← strArg a[1]! "normalize() argument 2"
      if isAsciiS s then return .str s
      return .str (String.ofList ((Uni.normalize k c ((String.chars! s).map (·.toNat))).toList.map Char.ofNat))),
    ("is_normalized", "form, unistr, /", fun a => do
      let (k, c) ← normName (← strArg a[0]! "is_normalized() argument 1")
      let s ← strArg a[1]! "is_normalized() argument 2"
      if isAsciiS s then return .bool true
      let cs := (String.chars! s).map (·.toNat)
      return .bool (Uni.normalize k c cs == cs))]
  for (n, sig, f) in fns true do regS ucdT n sig fun _ a => f a
  regGet ucdT "unidata_version" (fun _ => return .str "3.2.0") none true
  defMod "unicodedata" do
    let l ← (fns false).mapM fun (n, sig, f) => fnS "unicodedata" n sig f
    return l ++ [("UCD", ucdT), ("unidata_version", .str "15.0.0"), ("ucd_3_2_0", ← mkInst ucdT ()),
      ("_ucnhash_CAPI", ← mkObj objectT .unbound)]

initialize initCodecs
initialize initUnicodedata

end LeanPython.VM
