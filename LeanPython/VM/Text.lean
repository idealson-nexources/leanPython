/- `str` and `bytes` methods, `%` formatting and `str.format`. -/
import LeanPython.VM.Ops
set_option autoImplicit false

namespace LeanPython.VM

/-- Register a method taking between `lo` and `hi` arguments besides `self`; keywords in
`names` are moved to their position. `self` is passed as its builtin value. -/
def regN (c : Value) (name : String) (lo hi : Nat) (f : Array Value → M Value) (names : List String := []) : BaseIO Unit :=
  reg c name fun a kw => do
    if a.isEmpty then typeError s!"unbound method {name}() needs an argument"
    let mut a := a.modify 0 Value.prim
    let given := a.size - 1
    for (k, v) in kw do
      match names.idxOf? k with
      | some i =>
        while a.size ≤ i + 1 do a := a.push .unbound
        a := a.set! (i + 1) v
      | none => typeError (if names.isEmpty then s!"{name}() takes no keyword arguments" else s!"{name}() got an unexpected keyword argument '{k}'")
    if a.size - 1 < lo || given > hi then
      if lo == hi then
        typeError (if lo == 0 then s!"{name}() takes no arguments ({given} given)" else if lo == 1 then s!"{name}() takes exactly one argument ({given} given)" else s!"{name} expected {lo} arguments, got {given}")
      else typeError s!"{name} expected at {if given > hi then s!"most {hi}" else s!"least {lo}"} argument{if (if given > hi then hi else lo) == 1 then "" else "s"}, got {given}"
    f a

/-- Optional argument: absent, unset or the default. -/
def opt (a : Array Value) (i : Nat) (d : Value := .none) : Value :=
  match a[i]? with | none | some .unbound => d | some v => v

def strArg (v : Value) (what : String) : M String := do
  match v.prim with
  | .str s => return s
  | _ => typeError s!"{what} must be str, not {← typeName v}"

/-- Clamp optional `start`/`end` arguments as slices do. -/
def span (a : Array Value) (i n : Nat) : M (Nat × Nat) := do
  let (s, _, _) ← sliceSpan (opt a i) .none .none n
  let (_, _, e) ← sliceSpan .none (opt a (i + 1)) .none n
  return (s.toNat, e)

def subStr (s : String) (lo hi : Nat) : String := if lo == 0 && hi ≥ s.length then s else strSlice s (lo, 1, hi - lo)

partial def rfindBytes (s p : ByteArray) (i : Nat) : Option Nat :=
  if i + p.size ≤ s.size && findBytes.go s p i 0 then some i else if i == 0 then none else rfindBytes s p (i - 1)

/-- Character index of `p` in `s[lo:hi]`. -/
def strFind (s p : String) (lo hi : Nat) (right : Bool) : Option Nat :=
  if lo > hi then none else
  let t := subStr s lo hi
  let tb := t.toUTF8
  let r := if right then rfindBytes tb p.toUTF8 (tb.size - p.utf8ByteSize) else findBytes tb p.toUTF8 0
  r.bind fun off => if p.utf8ByteSize > tb.size then none else
    some (lo + if isAsciiS t then off else (String.Pos.Raw.extract t 0 ⟨off⟩).length)

partial def countSub (s p : ByteArray) (i acc : Nat) : Nat :=
  match findBytes s p i with
  | some k => countSub s p (k + p.size) (acc + 1)
  | none => acc

/-- Paired-case letters outside ASCII: Latin-1, Latin Extended-A, Greek, Cyrillic. -/
def upperC (c : Char) : String :=
  let n := c.toNat
  if n < 128 then c.toUpper.toString else
  if n == 0xDF then "SS" else if n == 0xFF then "Ÿ" else if n == 0xB5 then "Μ" else
  let m := if (0xE0 ≤ n && n ≤ 0xFE && n != 0xF7) || (0x3B1 ≤ n && n ≤ 0x3C9 && n != 0x3C2) || (0x430 ≤ n && n ≤ 0x44F) then n - 32
    else if n == 0x3C2 then 0x3A3
    else if 0x450 ≤ n && n ≤ 0x45F then n - 80
    else if (0x100 ≤ n && n ≤ 0x137 && n != 0x131) || (0x14A ≤ n && n ≤ 0x177) || (0x460 ≤ n && n ≤ 0x4FF) then (if n % 2 == 1 then n - 1 else n)
    else if (0x139 ≤ n && n ≤ 0x148) || (0x179 ≤ n && n ≤ 0x17E) then (if n % 2 == 0 then n - 1 else n)
    else n
  (Char.ofNat m).toString
def lowerC (c : Char) : Char :=
  let n := c.toNat
  if n < 128 then c.toLower else
  Char.ofNat <| if (0xC0 ≤ n && n ≤ 0xDE && n != 0xD7) || (0x391 ≤ n && n ≤ 0x3A9) || (0x410 ≤ n && n ≤ 0x42F) then n + 32
    else if 0x400 ≤ n && n ≤ 0x40F then n + 80
    else if n == 0x178 then 0xFF
    else if (0x100 ≤ n && n ≤ 0x137 && n != 0x130) || (0x14A ≤ n && n ≤ 0x177) || (0x460 ≤ n && n ≤ 0x4FF) then (if n % 2 == 0 then n + 1 else n)
    else if (0x139 ≤ n && n ≤ 0x148) || (0x179 ≤ n && n ≤ 0x17E) then (if n % 2 == 1 then n + 1 else n)
    else n
def isLowerC (c : Char) : Bool := if c.toNat < 128 then c.isLower else upperC c != c.toString
def isUpperC (c : Char) : Bool := if c.toNat < 128 then c.isUpper else lowerC c != c
def isAlphaC (c : Char) : Bool :=
  let n := c.toNat
  if n < 128 then c.isAlpha else
  n == 0xAA || n == 0xB5 || n == 0xBA || (0xC0 ≤ n && n < 0x2B0 && n != 0xD7 && n != 0xF7) || (0x370 ≤ n && n < 0x2000 && n != 0x37E && n != 0x387)
  || (0x2C00 ≤ n && n < 0x2E00) || (0x3041 ≤ n && n < 0xD7A4) || (0xF900 ≤ n && n < 0xFE00) || (0x10000 ≤ n && n < 0x1F000) || n ≥ 0x20000
def isIdentS (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: r => (isAlphaC c || c == '_') && r.all fun c => isAlphaC c || c == '_' || c.isDigit

def upperS (s : String) : String := if isAsciiS s then s.toUpper else s.foldl (fun a c => a ++ upperC c) ""
def lowerS (s : String) : String := if isAsciiS s then s.toLower else s.map lowerC

def titleS (s : String) : String := (s.foldl (fun (a, prev) c =>
  (if isAlphaC c then (if prev then a.push (lowerC c) else a ++ upperC c) else a.push c, isAlphaC c)) ("", false)).1

/-- Whitespace split with at most `m` cuts, from the left. -/
partial def splitWs (l : List Char) (m : Option Nat) : List String :=
  let l := l.dropWhile isSpace
  if l.isEmpty then [] else
  match m with
  | some 0 => [String.ofList l]
  | _ =>
    let (w, r) := l.span (!isSpace ·)
    String.ofList w :: splitWs r (m.map (· - 1))

def splitSep (s sep : String) (m : Option Nat) (right : Bool) : List String :=
  let ps := s.splitOn sep
  match m with
  | none => ps
  | some m =>
    if ps.length ≤ m + 1 then ps
    else if right then let k := ps.length - m; sep.intercalate (ps.take k) :: ps.drop k
    else ps.take m ++ [sep.intercalate (ps.drop m)]

def isLineEnd (c : Char) : Bool := [10, 11, 12, 13, 0x1c, 0x1d, 0x1e, 0x85, 0x2028, 0x2029].contains c.toNat

partial def splitLines (l : List Char) (keep : Bool) (cur : List Char) : List String :=
  let emit (e : List Char) (r : List Char) := String.ofList ((if keep then e.reverse ++ cur else cur).reverse) :: splitLines r keep []
  match l with
  | [] => if cur.isEmpty then [] else [String.ofList cur.reverse]
  | '\r' :: '\n' :: r => emit ['\r', '\n'] r
  | c :: r => if isLineEnd c then emit [c] r else splitLines r keep (c :: cur)

def replaceS (s old new : String) (count : Int) : String :=
  if old.isEmpty then
    let l := s.toList
    let n := if count < 0 then l.length + 1 else count.toNat
    let (out, k) := l.foldl (fun (a, k) c => if k < n then ((a ++ new).push c, k + 1) else (a.push c, k)) ("", 0)
    if k < n then out ++ new else out
  else new.intercalate (splitSepN s old count)
where
  splitSepN (s old : String) (count : Int) : List String :=
    let ps := s.splitOn old
    if count < 0 || ps.length ≤ count.toNat + 1 then ps else ps.take count.toNat ++ [old.intercalate (ps.drop count.toNat)]

def padStr (s : String) (w : Nat) (fill : Char) (mode : Char) : String :=
  let n := w - s.length
  match mode with
  | '<' => s ++ rep fill n
  | '>' => rep fill n ++ s
  | _ => let l := n / 2 + (n &&& w &&& 1); rep fill l ++ s ++ rep fill (n - l)

-- ============================================================
-- Encodings
-- ============================================================

def latin1 (b : ByteArray) : String := b.data.foldl (fun s x => s.push (Char.ofNat x.toNat)) ""
def unLatin1 (s : String) : ByteArray := s.foldl (fun b c => b.push c.toNat.toUInt8) .empty
def normEnc (e : String) : String := (e.toLower.replace "_" "-").replace "latin1" "latin-1"

def unicodeErr {α : Type} (kind enc : String) (obj : Value) (s e : Nat) (why msg : String) : M α := do
  let x ← mkExc (excT kind) #[.str enc, obj, .int s, .int e, .str why]
  if let .obj _ d _ := x then modDict d fun d => (((((d.setStr "encoding" (.str enc)).setStr "object" obj).setStr "start" (.int s)).setStr "end" (.int e)).setStr "reason" (.str why)).setStr "__msg__" (.str msg)
  throw x

def encodeS (s : String) (enc errors : String) : M ByteArray := do
  match normEnc enc with
  | "utf-8" | "utf8" => return s.toUTF8
  | "ascii" | "us-ascii" => narrow 128 "ascii"
  | "latin-1" | "iso-8859-1" => narrow 256 "latin-1"
  | "utf-16-le" | "utf-16-be" | "utf-16" => do
    let be := normEnc enc == "utf-16-be"
    let unit (b : ByteArray) (n : Nat) := if be then (b.push (n / 256).toUInt8).push (n % 256).toUInt8 else (b.push (n % 256).toUInt8).push (n / 256).toUInt8
    let start := if normEnc enc == "utf-16" then ByteArray.mk #[0xFF, 0xFE] else .empty
    return s.foldl (fun b c => let n := c.toNat
      if n < 0x10000 then unit b n else unit (unit b (0xD800 + (n - 0x10000) / 1024)) (0xDC00 + (n - 0x10000) % 1024)) start
  | "unicode-escape" | "raw-unicode-escape" =>
    return s.foldl (fun b c =>
      if c == '\\' then b ++ "\\\\".toUTF8 else if c == '\'' || c == '"' then b.push c.toNat.toUInt8
      else b ++ (((strRepr c.toString true).drop 1).dropEnd 1).toString.toUTF8) .empty
  | _ => raise "LookupError" s!"unknown encoding: {enc}"
where
  narrow (lim : Nat) (nm : String) : M ByteArray := do
    let mut b := ByteArray.empty
    let mut i := 0
    for c in s.toList do
      if c.toNat < lim then b := b.push c.toNat.toUInt8
      else match errors with
        | "ignore" => pure ()
        | "replace" => b := b.push 63
        | "backslashreplace" => b := b ++ (((strRepr c.toString true).drop 1).dropEnd 1).toString.toUTF8
        | _ => unicodeErr "UnicodeEncodeError" nm (.str s) i (i + 1) s!"ordinal not in range({lim})" (s!"'{nm}' codec can't encode character " ++
            s!"{strRepr c.toString true} in position {i}: ordinal not in range({lim})")
      i := i + 1
    return b

/-- Length of the valid UTF-8 sequence at `i`, or the reason it is invalid. -/
def utf8At (b : ByteArray) (i : Nat) : Except String (Nat × Char) :=
  let x := (b.get! i).toNat
  let cont (k : Nat) := if i + k < b.size && (b.get! (i + k)).toNat / 64 == 2 then some ((b.get! (i + k)).toNat % 64) else none
  let bad := if i + 1 ≥ b.size then Except.error "unexpected end of data" else .error "invalid continuation byte"
  if x < 0x80 then .ok (1, Char.ofNat x)
  else if x < 0xC2 || x > 0xF4 then .error "invalid start byte"
  else if x < 0xE0 then match cont 1 with | some a => .ok (2, Char.ofNat ((x % 32) * 64 + a)) | none => bad
  else if x < 0xF0 then match cont 1, cont 2 with
    | some a, some c =>
      let n := (x % 16) * 4096 + a * 64 + c
      if n < 0x800 || (0xD800 ≤ n && n < 0xE000) then .error "invalid continuation byte" else .ok (3, Char.ofNat n)
    | _, _ => if i + 2 ≥ b.size && (i + 1 ≥ b.size || (cont 1).isSome) then .error "unexpected end of data" else .error "invalid continuation byte"
  else match cont 1, cont 2, cont 3 with
    | some a, some c, some d =>
      let n := (x % 8) * 262144 + a * 4096 + c * 64 + d
      if n < 0x10000 || n > 0x10FFFF then .error "invalid continuation byte" else .ok (4, Char.ofNat n)
    | _, _, _ => if i + 3 ≥ b.size then .error "unexpected end of data" else .error "invalid continuation byte"

/-- Interpret backslash escapes. -/
partial def unescape (cs : List Char) (out : String) : String :=
  let num (n base : Nat) (cs : List Char) : String :=
    let ds := (cs.take n).takeWhile fun c => (digitVal c).any (· < base)
    unescape (cs.drop ds.length) (out.push (Char.ofNat (ds.foldl (fun a c => a * base + (digitVal c).getD 0) 0)))
  match cs with
  | [] => out
  | '\\' :: c :: r => match c with
    | 'n' => unescape r (out.push '\n') | 't' => unescape r (out.push '\t') | 'r' => unescape r (out.push '\r')
    | 'a' => unescape r (out.push '\x07') | 'b' => unescape r (out.push '\x08') | 'f' => unescape r (out.push '\x0c')
    | 'v' => unescape r (out.push '\x0b') | '\\' => unescape r (out.push '\\') | '\'' => unescape r (out.push '\'')
    | '"' => unescape r (out.push '"') | '\n' => unescape r out
    | 'x' => num 2 16 r | 'u' => num 4 16 r | 'U' => num 8 16 r
    | c => if '0' ≤ c && c ≤ '7' then num 3 8 (c :: r) else unescape r ((out.push '\\').push c)
  | c :: r => unescape r (out.push c)
where
  digitVal (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48) else
      let l := c.toLower
      if 'a' ≤ l && l ≤ 'f' then some (l.toNat - 87) else none

def decodeB (b : ByteArray) (enc errors : String) : M String := do
  match normEnc enc with
  | "utf-8" | "utf8" | "utf-8-sig" =>
    let b := if normEnc enc == "utf-8-sig" && b.size ≥ 3 && b.extract 0 3 == ⟨#[0xEF, 0xBB, 0xBF]⟩ then b.extract 3 b.size else b
    if let some s := String.fromUTF8? b then return s
    let mut s := ""
    let mut i := 0
    while i < b.size do
      match utf8At b i with
      | .ok (n, c) => s := s.push c; i := i + n
      | .error why => s := s ++ (← bad "utf-8" i why); i := i + 1
    return s
  | "ascii" | "us-ascii" =>
    let mut s := ""
    for h : i in [0:b.size] do
      if b[i] < 128 then s := s.push (Char.ofNat b[i].toNat) else s := s ++ (← bad "ascii" i "ordinal not in range(128)")
    return s
  | "latin-1" | "iso-8859-1" => return latin1 b
  | "utf-16-le" | "utf-16-be" | "utf-16" => do
    let be := normEnc enc == "utf-16-be"
    let u (i : Nat) := let x := (b.get! i).toNat; let y := (b.get! (i + 1)).toNat; if be then x * 256 + y else y * 256 + x
    let mut s := ""
    let mut i := if normEnc enc == "utf-16" && b.size ≥ 2 && b.get! 0 == 0xFF then 2 else 0
    while i + 1 < b.size do
      let n := u i
      if 0xD800 ≤ n && n < 0xDC00 && i + 3 < b.size then s := s.push (Char.ofNat (0x10000 + (n - 0xD800) * 1024 + (u (i + 2) - 0xDC00))); i := i + 4
      else s := s.push (Char.ofNat n); i := i + 2
    return s
  | "unicode-escape" => return unescape (latin1 b).toList ""
  | _ => raise "LookupError" s!"unknown encoding: {enc}"
where
  bad (nm : String) (i : Nat) (why : String) : M String := do
    match errors with
    | "ignore" => return ""
    | "replace" => return "\uFFFD"
    | "backslashreplace" => return "\\x" ++ hexPad (b.get! i).toNat 2
    | _ => unicodeErr "UnicodeDecodeError" nm (.bytes b) i (i + 1) why (
        s!"'{nm}' codec can't decode byte 0x{hexPad (b.get! i).toNat 2} in position {i}: {why}")

-- ============================================================
-- Formatting
-- ============================================================

def asciiV (v : Value) : M String := do
  let s ← reprV v
  return s.foldl (fun a c => if c.toNat < 127 then a.push c else a ++ (((strRepr c.toString true).drop 1).dropEnd 1).toString) ""

/-- `fmt % args` on text; `bytes` formatting goes through Latin-1. -/
partial def percent (fmt : String) (args : Value) (bytesMode : Bool) : M String := do
  let tup := match args with | .tuple a => some a | _ => none
  let out ← IO.mkRef ""
  let pos ← IO.mkRef 0
  let nextArg : M Value := do
    let i ← pos.modifyGet fun i => (i, i + 1)
    match tup with
    | some a => match a[i]? with
      | some v => return v
      | none => typeError "not enough arguments for format string"
    | none => if i == 0 then return args else typeError "not enough arguments for format string"
  let rec go (l : List Char) (mapped : Bool) : M Bool := do
    match l with
    | [] => return mapped
    | c :: r =>
      if c != '%' then out.modify (·.push c); return ← go r mapped
      if r.head? == some '%' then out.modify (·.push '%'); return ← go r.tail! mapped
      let (key, r) := match r with
        | '(' :: r => let (k, r) := r.span (· != ')'); (some (String.ofList k), r.drop 1)
        | r => (none, r)
      let (flags, r) := r.span ("#0- +".toList.contains ·)
      let num (r : List Char) : M (Option Int × List Char) := do
        match r with
        | '*' :: r => return (some (← index (← nextArg)), r)
        | r => let (d, r') := r.span Char.isDigit
               return ((String.ofList d).toNat?.map fun (n : Nat) => (n : Int), r')
      let (w, r) ← num r
      let (p, r) ← match r with
        | '.' :: r => do let (p, r) ← num r; pure (some (p.getD 0).toNat, r)
        | r => pure (none, r)
      let r := r.dropWhile ("hlL".toList.contains ·)
      let ty :: r := r | valueError "incomplete format"
      let v ← match key with
        | some k => getitem args (if bytesMode then .bytes (unLatin1 k) else .str k)
        | none => nextArg
      let left := flags.contains '-' || w.any (· < 0)
      let w := (w.getD 0).natAbs
      let sign := if flags.contains '+' then '+' else if flags.contains ' ' then ' ' else '-'
      let zero := flags.contains '0' && !left
      let sp : Spec := { fill := if zero then '0' else ' ', align := some (if left then '<' else if zero then '=' else '>'), sign, alt := flags.contains '#', width := w }
      let text (s : String) := padStr (match p with | some p => subStr s 0 p | none => s) w ' ' (if left then '<' else '>')
      let s ← match ty with
        | 's' | 'b' => do
          if !bytesMode then pure (text (← strV v)) else
          match ← bytesOf? v with
          | some b => pure (text (latin1 b))
          | none => match ← special v "__bytes__" with
            | some f => pure (text (latin1 ((← bytesOf? (← call f #[v])).getD .empty)))
            | none => typeError s!"%b requires a bytes-like object, or an object that implements __bytes__, not '{← typeName v}'"
        | 'r' => pure (text (← reprV v))
        | 'a' => pure (text (← asciiV v))
        | 'c' => match v.prim with
          | .int n => pure (text (Char.ofNat n.toNat).toString)
          | .str s => pure (text s)
          | v => match ← bytesOf? v with
            | some b => pure (text (latin1 b))
            | none => typeError "%c requires int or char"
        | 'd' | 'i' | 'u' | 'x' | 'X' | 'o' => do
          let n ← match v.prim with
            | .int n => pure n
            | .bool b => pure (if b then 1 else 0)
            | .float f => if ty == 'x' || ty == 'X' || ty == 'o' then typeError s!"%{ty} format: an integer is required, not float" else floatToInt f
            | _ => match ← index? v with
              | some n => pure n
              | none => typeError s!"%{ty} format: a real number is required, not {← typeName v}"
          let ty := if ty == 'i' || ty == 'u' then 'd' else ty
          match p with
          | some p =>
            let body := if ty == 'd' then toString n.natAbs else let s := natBase n.natAbs (if ty == 'o' then 8 else 16); if ty == 'X' then s.toUpper else s
            let body := rep '0' (p - body.length) ++ body
            pure (padStr ((if n < 0 then "-" else if sign == '-' then "" else sign.toString) ++ body) w ' ' (if left then '<' else '>'))
          | none => liftE (fmtInt { sp with ty := some ty } n)
        | 'f' | 'F' | 'e' | 'E' | 'g' | 'G' => do
          let f ← match toFloat? v with
            | some f => pure f
            | none => match ← special v "__float__" with
              | some _ => toFloat v
              | none => typeError s!"must be real number, not {← typeName v}"
          liftE (fmtFloat { sp with prec := p, ty := some ty } f)
        | c => valueError s!"unsupported format character '{c}' (0x{natBase c.toNat 16}) at index {fmt.length - r.length - 1}"
      out.modify (· ++ s)
      go r (mapped || key.isSome)
  let mapped ← go fmt.toList false
  let used ← pos.get
  if !mapped then
    match tup with
    | some a => if used < a.size then typeError "not all arguments converted during string formatting"
    | none => if used == 0 && !(args matches .dict _) then
        match args with
        | .obj .. | .list _ => if (← special args "__getitem__").isNone || (args matches .obj _ _ (.str _)) then typeError "not all arguments converted during string formatting"
        | _ => typeError "not all arguments converted during string formatting"
  out.get
where
  floatToInt (f : Float) : M Int := do
    if f.isNaN then valueError "cannot convert float NaN to integer"
    if f.isInf then raise "OverflowError" "cannot convert float infinity to integer"
    let (neg, m, e) := floatParts f
    let n : Int := if e ≥ 0 then m <<< e.toNat else m >>> (-e).toNat
    return if neg then -n else n

/-- `str.format`; `get` resolves a field name's first component. -/
partial def strFormat (fmt : String) (args : Array Value) (get : String → M Value) : M String := do
  let auto ← IO.mkRef (some 0)
  go auto fmt.toList ""
where
  field (auto : IO.Ref (Option Nat)) (name : List Char) : M Value := do
    let (head, rest) := name.span fun c => c != '.' && c != '['
    let v ← if head.isEmpty then do
        match ← auto.get with
        | none => valueError "cannot switch from manual field specification to automatic field numbering"
        | some i => auto.set (some (i + 1)); at_ i
      else match (String.ofList head).toNat? with
        | some i => do
          if (← auto.get).any (· > 0) then valueError "cannot switch from automatic field numbering to manual field specification"
          auto.set none
          at_ i
        | none => get (String.ofList head)
    walk v rest
  at_ (i : Nat) : M Value := do
    match args[i]? with
    | some v => return v
    | none => indexError s!"Replacement index {i} out of range for positional args tuple"
  walk (v : Value) (l : List Char) : M Value := do
    match l with
    | '.' :: r =>
      let (n, r) := r.span fun c => c != '.' && c != '['
      walk (← getattr v (String.ofList n)) r
    | '[' :: r =>
      let (n, r) := r.span (· != ']')
      let n := String.ofList n
      walk (← getitem v (match n.toNat? with | some i => .int i | none => .str n)) (r.drop 1)
    | _ => return v
  /-- Text up to the matching close brace. -/
  body (l : List Char) (lvl : Nat) (acc : List Char) : M (List Char × List Char) := do
    match l with
    | [] => valueError "expected '}' before end of string"
    | '{' :: r => body r (lvl + 1) ('{' :: acc)
    | '}' :: r => if lvl == 0 then return (acc.reverse, r) else body r (lvl - 1) ('}' :: acc)
    | c :: r => body r lvl (c :: acc)
  go (auto : IO.Ref (Option Nat)) (l : List Char) (acc : String) : M String := do
    match l with
    | [] => return acc
    | '{' :: '{' :: r => go auto r (acc.push '{')
    | '}' :: '}' :: r => go auto r (acc.push '}')
    | '}' :: _ => valueError "Single '}' encountered in format string"
    | ['{'] => valueError "Single '{' encountered in format string"
    | '{' :: r =>
      let (b, r) ← body r 0 []
      let (name, rest) := splitField b [] false
      let v ← field auto name
      let (conv, spec) := match rest with
        | '!' :: c :: ':' :: s => (some c, s)
        | ['!', c] => (some c, [])
        | ':' :: s => (none, s)
        | _ => (none, [])
      let v ← match conv with
        | none => pure v
        | some 'r' => return ← go auto r (acc ++ (← formatV (.str (← reprV v)) (← go auto spec "")))
        | some 's' => pure (.str (← strV v))
        | some 'a' => pure (.str (← asciiV v))
        | some c => valueError s!"Unknown conversion specifier '{c}'"
      let spec ← if spec.contains '{' then go auto spec "" else pure (String.ofList spec)
      go auto r (acc ++ (← formatV v spec))
    | c :: r => go auto r (acc.push c)
  splitField (l acc : List Char) (inBr : Bool) : List Char × List Char :=
    match l with
    | [] => (acc.reverse, [])
    | c :: r =>
      if inBr then splitField r (c :: acc) (c != ']')
      else if c == '!' || c == ':' then (acc.reverse, l) else splitField r (c :: acc) (c == '[')

-- ============================================================
-- str methods
-- ============================================================

def strs (l : List String) : BaseIO Value := mkList (l.map Value.str).toArray
def selfS (a : Array Value) : M String := strArg a[0]! "self"
def optNat (v : Value) : M (Option Nat) := do
  match v with
  | .none | .unbound => return none
  | v => let n ← index v; return if n < 0 then none else some n.toNat

def initStr : BaseIO Unit := do
  let conv (n : String) (f : String → String) := regN strT n 0 0 fun a => return .str (f (← selfS a))
  conv "upper" upperS
  conv "lower" lowerS
  conv "casefold" fun s => (lowerS s).replace "ß" "ss"
  conv "title" titleS
  conv "capitalize" fun s => match s.toList with | [] => "" | c :: r => titleS c.toString ++ lowerS (String.ofList r)
  conv "swapcase" fun s => s.foldl (fun a c => if isLowerC c then a ++ upperC c else a.push (lowerC c)) ""
  let test (n : String) (p : Char → Bool) := regN strT n 0 0 fun a => do let s ← selfS a; return .bool (!s.isEmpty && s.all p)
  let isDig (c : Char) : Bool := c.isDigit || (0x660 ≤ c.toNat && c.toNat ≤ 0x669) || (0xFF10 ≤ c.toNat && c.toNat ≤ 0xFF19)
  let sup (c : Char) : Bool := [0xB2, 0xB3, 0xB9].contains c.toNat || (0x2070 ≤ c.toNat && c.toNat ≤ 0x2089)
  test "isalpha" isAlphaC
  test "isdecimal" isDig
  test "isdigit" fun c => isDig c || sup c
  test "isnumeric" fun c => isDig c || sup c || (0xBC ≤ c.toNat && c.toNat ≤ 0xBE) || (0x2150 ≤ c.toNat && c.toNat < 0x2190)
  test "isalnum" fun c => isAlphaC c || isDig c || sup c
  test "isspace" isSpace
  regN strT "isascii" 0 0 fun a => return .bool ((← selfS a).toList.all fun c => c.toNat < 128)
  regN strT "isprintable" 0 0 fun a => return .bool ((← selfS a).all isPrintable)
  regN strT "isidentifier" 0 0 fun a => return .bool (isIdentS (← selfS a))
  regN strT "islower" 0 0 fun a => do let s ← selfS a; return .bool (s.any isLowerC && !s.any isUpperC)
  regN strT "isupper" 0 0 fun a => do let s ← selfS a; return .bool (s.any isUpperC && !s.any isLowerC)
  regN strT "istitle" 0 0 fun a => do let s ← selfS a; return .bool (s.any isAlphaC && titleS s == s)
  for (n, right) in [("find", false), ("rfind", true), ("index", false), ("rindex", true)] do
    regN strT n 1 3 fun a => do
      let s ← selfS a
      let p ← strArg a[1]! s!"{n}() argument 1"
      let (lo, hi) ← span a 2 s.length
      match strFind s p lo hi right with
      | some i => return .int i
      | none => if n == "find" || n == "rfind" then return .int (-1) else valueError "substring not found"
  regN strT "count" 1 3 fun a => do
    let s ← selfS a
    let p ← strArg a[1]! "count() argument 1"
    let (lo, hi) ← span a 2 s.length
    if p.isEmpty then return .int (if lo ≤ hi then hi - lo + 1 else 0)
    return .int (countSub (subStr s lo hi).toUTF8 p.toUTF8 0 0)
  for (n, pre) in [("startswith", true), ("endswith", false)] do
    regN strT n 1 3 fun a => do
      let s ← selfS a
      let (lo, hi) ← span a 2 s.length
      let s := if a.size > 2 then (if lo > hi then none else some (subStr s lo hi)) else some s
      let test (p : Value) : M Bool := do
        match p.prim with
        | .str p => return s.any fun s => if pre then p.isPrefixOf s else s.endsWith p
        | _ => typeError s!"{n} first arg must be str or a tuple of str, not {← typeName p}"
      match a[1]! with
      | .tuple ps => return .bool (← ps.anyM test)
      | p => return .bool (← test p)
  for (n, right) in [("split", false), ("rsplit", true)] do
    regN strT n 0 2 (names := ["sep", "maxsplit"]) fun a => do
      let s ← selfS a
      let m ← optNat (opt a 2)
      match opt a 1 with
      | .none =>
        if right && m.isSome then
          strs ((splitWs s.toList.reverse m).reverse.map fun w => String.ofList w.toList.reverse)
        else strs (splitWs s.toList m)
      | sep => do
        let sep ← strArg sep "sep"
        if sep.isEmpty then valueError "empty separator"
        strs (splitSep s sep m right)
  regN strT "splitlines" 0 1 (names := ["keepends"]) fun a => do strs (splitLines (← selfS a).toList (← truthy (opt a 1)) [])
  for (n, right) in [("partition", false), ("rpartition", true)] do
    regN strT n 1 1 fun a => do
      let s ← selfS a
      let p ← strArg a[1]! "sep"
      if p.isEmpty then valueError "empty separator"
      match splitSep s p (some 1) right with
      | [x, y] => return .tuple #[.str x, .str p, .str y]
      | _ => return .tuple (if right then #[.str "", .str "", .str s] else #[.str s, .str "", .str ""])
  for (n, l, rr) in [("strip", true, true), ("lstrip", true, false), ("rstrip", false, true)] do
    regN strT n 0 1 fun a => do
      let s ← selfS a
      let p : Char → Bool ← match opt a 1 with
        | .none => pure isSpace
        | c => do let cs := (← strArg c s!"{n} arg").toList; pure fun c => cs.contains c
      let s := if l then (s.dropWhile p).toString else s
      return .str (if rr then (s.dropEndWhile p).toString else s)
  regN strT "replace" 2 3 (names := ["", "", "count"]) fun a => do
    return .str (replaceS (← selfS a) (← strArg a[1]! "replace() argument 1") (← strArg a[2]! "replace() argument 2") (← index (opt a 3 (.int (-1)))))
  regN strT "join" 1 1 fun a => do
    let s ← selfS a
    let xs ← toArr a[1]!
    let mut out := ""
    for h : i in [0:xs.size] do
      if i > 0 then out := out ++ s
      match xs[i].prim with
      | .str t => out := out ++ t
      | v => typeError s!"sequence item {i}: expected str instance, {← typeName v} found"
    return .str out
  for (n, m) in [("ljust", '<'), ("rjust", '>'), ("center", '^')] do
    regN strT n 1 2 fun a => do
      let f ← strArg (opt a 2 (.str " ")) "fill character"
      if f.length != 1 then typeError "The fill character must be exactly one character long"
      return .str (padStr (← selfS a) (← index a[1]!).toNat f.toList.head! m)
  regN strT "zfill" 1 1 fun a => do
    let s ← selfS a
    let n := (← index a[1]!).toNat - s.length
    return .str (if s.startsWith "-" || s.startsWith "+" then (s.take 1).toString ++ rep '0' n ++ (s.drop 1).toString else rep '0' n ++ s)
  regN strT "removeprefix" 1 1 fun a => do
    let s ← selfS a
    let p ← strArg a[1]! "removeprefix() argument"
    return .str (if p.isPrefixOf s then (s.drop p.length).toString else s)
  regN strT "removesuffix" 1 1 fun a => do
    let s ← selfS a
    let p ← strArg a[1]! "removesuffix() argument"
    return .str (if s.endsWith p then (s.dropEnd p.length).toString else s)
  regN strT "expandtabs" 0 1 (names := ["tabsize"]) fun a => do
    let n := (← index (opt a 1 (.int 8))).toNat
    return .str ((← selfS a).foldl (fun (s, c) ch =>
      if ch == '\t' then let k := if n == 0 then 0 else n - c % n; (s ++ rep ' ' k, c + k)
      else (s.push ch, if ch == '\n' || ch == '\r' then 0 else c + 1)) ("", 0)).1
  regN strT "encode" 0 2 (names := ["encoding", "errors"]) fun a => do
    return .bytes (← encodeS (← selfS a) (← strArg (opt a 1 (.str "utf-8")) "encoding") (← strArg (opt a 2 (.str "strict")) "errors"))
  regN strT "translate" 1 1 fun a => do
    let mut out := ""
    for c in (← selfS a).toList do
      let v ← try getitem a[1]! (.int c.toNat) catch e => if ← isExc e "LookupError" then pure (.str c.toString) else throw e
      match v with
      | .none => pure ()
      | .int n => out := out.push (Char.ofNat n.toNat)
      | v => out := out ++ (← strArg v "character mapping")
    return .str out
  regStatic strT "maketrans" fun a _ => do
    let mut d := Dict.empty
    match a with
    | #[m] =>
      let items ← match m with
        | .dict r => (·.items) <$> rdDict r
        | _ => typeError "if you give only one argument to maketrans it must be a dict"
      for (k, v) in items do
        let k := match k with | .str s => Value.int s.toList.head!.toNat | k => k
        d ← dictSet d k v
    | _ =>
      let x ← strArg a[0]! "maketrans() argument"
      let y ← strArg a[1]! "maketrans() argument"
      if x.length != y.length then valueError "the first two maketrans arguments must have equal length"
      for (p, q) in x.toList.zip y.toList do d ← dictSet d (.int p.toNat) (.int q.toNat)
      for c in (← strArg (opt a 2 (.str "")) "maketrans() argument").toList do d ← dictSet d (.int c.toNat) .none
    mkDict d
  reg strT "format" fun a kw => do
    return .str (← strFormat (← selfS (a.map Value.prim)) (a.extract 1 a.size) fun n => match kw.find n with
      | some v => return v
      | none => keyError (.str n))
  regN strT "format_map" 1 1 fun a => do
    return .str (← strFormat (← selfS a) #[] fun n => getitem a[1]! (.str n))

-- ============================================================
-- bytes / bytearray methods
-- ============================================================

partial def fromLatin (ba : Bool) (v : Value) : M Value := do
  match v with
  | .str s => if ba then return .bytearray (← mkU (unLatin1 s)) else return .bytes (unLatin1 s)
  | .tuple a => return .tuple (← a.mapM (fromLatin ba))
  | .list r => mkList (← (← rdList r).mapM (fromLatin ba))
  | v => return v

partial def toLatin (v : Value) : M Value := do
  match v with
  | .tuple a => return .tuple (← a.mapM toLatin)
  | .str _ => typeError "a bytes-like object is required, not 'str'"
  | v => match ← bytesOf? v with
    | some b => return .str (latin1 b)
    | none => return v

def hexStr (b : ByteArray) : String := b.data.foldl (fun s x => (s.push (digitChar (x.toNat / 16))).push (digitChar (x.toNat % 16))) ""
def unhex (s : String) : M ByteArray := do
  let rec go : List Char → ByteArray → Option ByteArray
    | [], b => some b
    | c :: r, b => if isSpace c then go r b else match r with
      | d :: r => do
        let x ← digitVal c
        let y ← digitVal d
        if x < 16 && y < 16 then go r (b.push (x * 16 + y).toUInt8) else none
      | [] => none
  match go s.toList .empty with
  | some b => return b
  | none =>
    let l := s.toList
    let i := (l.findIdx? fun c => !isSpace c && !((digitVal c).any (· < 16))).getD l.length
    valueError s!"non-hexadecimal number found in fromhex() arg at position {i}"

def selfB (a : Array Value) : M ByteArray := do
  match ← bytesOf? a[0]! with
  | some b => return b
  | none => typeError s!"a bytes-like object is required, not '{← typeName a[0]!}'"

def initBytes : BaseIO Unit := do
  let .cls st := strT | return
  let sns ← rdDict (← rdCls st).ns
  for (c, ba) in [(bytesT, false), (bytearrayT, true)] do
    -- share the text implementation through Latin-1
    for n in ["upper", "lower", "title", "capitalize", "swapcase", "isalpha", "isdigit", "isalnum", "isspace", "islower", "isupper",
        "istitle", "isascii", "find", "rfind", "index", "rindex", "count", "startswith", "endswith", "split", "rsplit", "splitlines", "partition",
        "rpartition", "strip", "lstrip", "rstrip", "replace", "ljust", "rjust", "center", "zfill", "removeprefix",
        "removesuffix", "expandtabs"] do
      if let some f := sns.getStr? n then
        let intArg := ["find", "rfind", "index", "rindex", "count"].contains n
        reg c n fun a kw => do
          let mut xs := #[Value.str (latin1 (← selfB a))]
          for h : i in [1:a.size] do
            let x ← match a[i], i == 1 && intArg with
              | .int x, true => pure (.str (Char.ofNat x.toNat).toString)
              | v, _ => toLatin v
            xs := xs.push x
          fromLatin ba (← callKw f xs (← kw.mapM fun (k, v) => return (k, ← toLatin v)))
    let wrap (b : ByteArray) : M Value := do if ba then return .bytearray (← mkU b) else return .bytes b
    regN c "join" 1 1 fun a => do
      let s ← selfB a
      let xs ← toArr a[1]!
      let mut out := ByteArray.empty
      for h : i in [0:xs.size] do
        if i > 0 && s.size > 0 then out := out ++ s
        match ← bytesOf? xs[i] with
        | some b => out := out ++ b
        | none => typeError s!"sequence item {i}: expected a bytes-like object, {← typeName xs[i]} found"
      wrap out
    regN c "decode" 0 2 (names := ["encoding", "errors"]) fun a => do
      return .str (← decodeB (← selfB a) (← strArg (opt a 1 (.str "utf-8")) "encoding") (← strArg (opt a 2 (.str "strict")) "errors"))
    regClass c "fromhex" fun a _ => do
      let b ← wrap (← unhex (← strArg a[1]! "fromhex() argument"))
      if isCls a[0]! c then return b else call a[0]! #[b]
    regN c "translate" 1 2 (names := ["", "delete"]) fun a => do
      let t ← bytesOf? a[1]!
      let del := (← bytesOf? (opt a 2)).getD .empty
      wrap ⟨((← selfB a).data.filter fun x => !del.data.contains x).map fun x => match t with | some t => t.get! x.toNat | none => x⟩
    regStatic c "maketrans" fun a _ => do
      let x := (← bytesOf? a[0]!).getD .empty
      let y := (← bytesOf? a[1]!).getD .empty
      let t : Array UInt8 := (Array.range 256).map (·.toUInt8)
      return .bytes ⟨(x.data.zip y.data).foldl (fun t (p, q) => t.set! p.toNat q) t⟩
  for c in [bytesT, bytearrayT, mviewT] do
    regN c "hex" 0 2 (names := ["sep", "bytes_per_sep"]) fun a => do
      let b ← selfB a
      match opt a 1 with
      | .none => return .str (hexStr b)
      | sep => do
        let sep ← match ← bytesOf? sep with | some b => pure (latin1 b) | none => strArg sep "sep"
        let k := (← index (opt a 2 (.int 1)))
        let n := k.natAbs
        let hs := b.data.map fun x => hexPad x.toNat 2
        let first := if k > 0 && b.size % n != 0 then b.size % n else n
        let mut out := ""
        for h : i in [0:hs.size] do
          if i > 0 && (i + n - first) % n == 0 then out := out ++ sep
          out := out ++ hs[i]
        return .str out
  -- mutation
  let ref (v : Value) : IO.Ref ByteArray := match v with | .bytearray r => r.ref ByteArray | _ => builtinsD.ref ByteArray
  regN bytearrayT "append" 1 1 fun a => do let b ← byteOf a[1]!; (ref a[0]!).modify (·.push b); return .none
  regN bytearrayT "extend" 1 1 fun a => do
    let xs := (← bytesOf? a[1]!).getD ⟨← (← toArr a[1]!).mapM byteOf⟩
    (ref a[0]!).modify (· ++ xs)
    return .none
  regN bytearrayT "clear" 0 0 fun a => do (ref a[0]!).set .empty; return .none
  regN bytearrayT "copy" 0 0 fun a => return .bytearray (← mkU (← selfB a))
  regN bytearrayT "reverse" 0 0 fun a => do (ref a[0]!).modify fun b => ⟨b.data.reverse⟩; return .none
  regN bytearrayT "pop" 0 1 fun a => do
    let b ← selfB a
    if b.size == 0 then indexError "pop from empty bytearray"
    let i ← normIdx (← index (opt a 1 (.int (-1)))) b.size "pop"
    (ref a[0]!).set (b.extract 0 i ++ b.extract (i + 1) b.size)
    return .int (b.get! i).toNat
  regN bytearrayT "insert" 2 2 fun a => do
    let b ← selfB a
    let (i, _) ← span #[a[1]!] 0 b.size
    (ref a[0]!).set ((b.extract 0 i).push (← byteOf a[2]!) ++ b.extract i b.size)
    return .none
  regN bytearrayT "remove" 1 1 fun a => do
    let b ← selfB a
    let x ← byteOf a[1]!
    match b.data.findIdx? (· == x) with
    | some i => (ref a[0]!).set (b.extract 0 i ++ b.extract (i + 1) b.size); return .none
    | none => valueError "value not found in bytearray"
  regN mviewT "tobytes" 0 0 fun a => return .bytes (← selfB a)
  regN mviewT "tolist" 0 0 fun a => do mkList ((← selfB a).data.map fun x => .int x.toNat)
  regN mviewT "release" 0 0 fun _ => return .none
  regN mviewT "cast" 1 2 fun a => return a[0]!
  regN mviewT "__enter__" 0 0 fun a => return a[0]!
  regN mviewT "__exit__" 0 3 fun _ => return .none
  regGet mviewT "nbytes" fun v => do return .int (← selfB #[v]).size
  regGet mviewT "readonly" fun v => return .bool (v matches .mview (.bytes _))
  regGet mviewT "obj" fun v => match v with | .mview v => return v | _ => return .none

end LeanPython.VM
