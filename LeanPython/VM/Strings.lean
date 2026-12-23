/- Methods of `str`, `bytes` and `bytearray` with the argument checks of CPython; they replace the simpler ones of `Text`. -/
import LeanPython.VM.Mod
import LeanPython.VM.Memview
set_option autoImplicit false

namespace LeanPython.VM.Strings

-- ============================================================
-- Splitting, on bytes (text is split in its UTF-8 form)
-- ============================================================

/-- Pieces between occurrences of `p`, at most `max` cuts, from the left or from the right. -/
partial def cuts (s p : ByteArray) (max : Option Nat) (right : Bool) : Array ByteArray :=
  if right then (fromRight s.size max #[]).reverse else fromLeft 0 max #[]
where
  fromLeft (i : Nat) (m : Option Nat) (acc : Array ByteArray) : Array ByteArray :=
    if m == some 0 then acc.push (s.extract i s.size) else
    match findBytes s p i with
    | some k => fromLeft (k + p.size) (m.map (· - 1)) (acc.push (s.extract i k))
    | none => acc.push (s.extract i s.size)
  fromRight (e : Nat) (m : Option Nat) (acc : Array ByteArray) : Array ByteArray :=
    if m == some 0 || e < p.size then acc.push (s.extract 0 e) else
    match findLast e with
    | some k => fromRight k (m.map (· - 1)) (acc.push (s.extract (k + p.size) e))
    | none => acc.push (s.extract 0 e)
  findLast (e : Nat) : Option Nat := if p.size > 16 then rfindBytes (s.extract 0 e) p (e - p.size) else back (e - p.size)
  back (i : Nat) : Option Nat := if findBytes.go s p i 0 then some i else if i == 0 then none else back (i - 1)

def isW (x : UInt8) : Bool := x == 32 || (9 ≤ x && x ≤ 13)
/-- Pieces between runs of white space. -/
partial def words (s : ByteArray) (max : Option Nat) (right : Bool) : Array ByteArray :=
  if right then (goR s.size max #[]).reverse else goL 0 max #[]
where
  skipL (p : UInt8 → Bool) (i : Nat) : Nat := if i < s.size && p (s.get! i) then skipL p (i + 1) else i
  skipR (p : UInt8 → Bool) (e : Nat) : Nat := if e > 0 && p (s.get! (e - 1)) then skipR p (e - 1) else e
  goL (i : Nat) (m : Option Nat) (acc : Array ByteArray) : Array ByteArray :=
    let i := skipL isW i
    if i ≥ s.size then acc else
    if m == some 0 then acc.push (s.extract i s.size) else
    let j := skipL (!isW ·) i
    goL j (m.map (· - 1)) (acc.push (s.extract i j))
  goR (e : Nat) (m : Option Nat) (acc : Array ByteArray) : Array ByteArray :=
    let e := skipR isW e
    if e == 0 then acc else
    if m == some 0 then acc.push (s.extract 0 e) else
    let j := skipR (!isW ·) e
    goR j (m.map (· - 1)) (acc.push (s.extract j e))

partial def linesB (s : ByteArray) (keep : Bool) (i start : Nat) (acc : Array ByteArray) : Array ByteArray :=
  if i ≥ s.size then if start < s.size then acc.push (s.extract start s.size) else acc else
  let c := s.get! i
  if c == 10 || c == 13 then
    let e := if c == 13 && i + 1 < s.size && s.get! (i + 1) == 10 then i + 2 else i + 1
    linesB s keep e e (acc.push (s.extract start (if keep then e else i)))
  else linesB s keep (i + 1) start acc

def joinB (sep : ByteArray) (xs : Array ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for h : i in [0:xs.size] do
    if i > 0 then out := out ++ sep
    out := out ++ xs[i]
  return out
def replaceB (s old new : ByteArray) (count : Int) : ByteArray := Id.run do
  let max := if count < 0 then none else some count.toNat
  if old.size > 0 then
    if old.size > s.size then return s
    return joinB new (cuts s old max false)
  let mut out := ByteArray.empty
  let mut k := 0
  for x in s.data do
    if max.all (k < ·) then
      out := out ++ new
      k := k + 1
    out := out.push x
  return if max.all (k < ·) then out ++ new else out

/-- `start` and `end` clamped as slices do; `none` for "nothing can be found", when `start` is past the end. -/
def range (a : Array Value) (i n : Nat) : M (Option (Nat × Nat)) := do
  let get (v : Value) (d : Int) : M Int := do
    if v matches .unbound || v matches .none then return d
    match ← index? v with
    | some k => return k
    | none => typeError "slice indices must be integers or None or have an __index__ method"
  let lo ← get a[i]! 0
  let hi ← get a[i + 1]! n
  let lo := if lo < 0 then max 0 (lo + n) else lo
  let hi := if hi < 0 then max 0 (hi + n) else min hi n
  return if lo > hi then none else some (lo.toNat, hi.toNat)
def countOpt (v : Value) : M (Option Nat) := do
  if v matches .unbound then return none
  let n ← ssize v
  return if n < 0 then none else some n.toNat

-- ============================================================
-- str
-- ============================================================

def ofUtf (b : ByteArray) : Value := .str (String.fromUTF8! b)
def needStr (v : Value) (msg : String := "must be str") : M String := do
  match v.prim with
  | .str s => return s
  | _ => typeError s!"{msg}, not {← typeName v}"
def self (v : Value) : String := match v.prim with | .str s => s | _ => ""

def fillChar (v : Value) : M Char := do
  if v matches .unbound then return ' '
  match v.prim with
  | .str s => if h : s.toList.length = 1 then return s.toList[0] else typeError "The fill character must be exactly one character long"
  | _ => typeError s!"The fill character must be a unicode character, not {← typeName v}"

def plainAscii (s : String) : Bool := s.toUTF8.data.all fun x => x < 128 && (x < 0x1c || x ≥ 0x20)

def initStr : BaseIO Unit := do
  let m (n sig : String) (f : String → Array Value → M Value) := regS strT n sig fun v a => f (self v) a
  for (n, right) in [("find", false), ("rfind", true), ("index", false), ("rindex", true)] do
    m n "sub, start=, end=, /" fun s a => do
      let p ← needStr a[0]!
      let r ← range a 1 s.length
      match r.bind fun (lo, hi) => strFind s p lo hi right with
      | some i => return .int i
      | none => if n == "find" || n == "rfind" then return .int (-1) else valueError "substring not found"
  m "count" "sub, start=, end=, /" fun s a => do
    let p ← needStr a[0]!
    let some (lo, hi) ← range a 1 s.length | return .int 0
    if p.isEmpty then return .int (hi - lo + 1)
    return .int (countSub (subStr s lo hi).toUTF8 p.toUTF8 0 0)
  for (n, pre) in [("startswith", true), ("endswith", false)] do
    m n "prefix, start=, end=, /" fun s a => do
      let r ← range a 1 s.length
      let part := r.map fun (lo, hi) => subStr s lo hi
      let test (p : String) : Bool := part.any fun s => if pre then p.isPrefixOf s else s.endsWith p
      match a[0]!.prim with
      | .str p => return .bool (test p)
      | .tuple ps =>
        for p in ps do
          let .str t := p.prim | typeError s!"tuple for {n} must only contain str, not {← typeName p}"
          if test t then return .bool true
        return .bool false
      | _ => typeError s!"{n} first arg must be str or a tuple of str, not {← typeName a[0]!}"
  for (n, right) in [("split", false), ("rsplit", true)] do
    m n "sep=, maxsplit=" fun s a => do
      let k ← countOpt a[1]!
      let v := a[0]!.prim
      if v matches .unbound || v matches .none then
        if k.isNone then if let some a := asciiWords s then return ← mkList a
        -- the separators 0x1c to 0x1f are white space in text only
        if plainAscii s then return ← mkList ((words s.toUTF8 k right).map ofUtf)
        if right && k.isSome then return ← strs ((splitWs s.toList.reverse k).reverse.map fun w => String.ofList w.toList.reverse)
        return ← strs (splitWs s.toList k)
      let .str p := v | typeError s!"must be str or None, not {← typeName a[0]!}"
      if p.isEmpty then valueError "empty separator"
      if k.isNone && !right && p.utf8ByteSize ≤ 16 then return ← mkList (splitAll s p)
      mkList ((cuts s.toUTF8 p.toUTF8 k right).map ofUtf)
  m "splitlines" "keepends=" fun s a => do strs (splitLines s.toList (← optBool a[0]! false) [])
  for (n, right) in [("partition", false), ("rpartition", true)] do
    m n "sep, /" fun s a => do
      let p ← needStr a[0]!
      if p.isEmpty then valueError "empty separator"
      match (cuts s.toUTF8 p.toUTF8 (some 1) right) with
      | #[x, y] => return .tuple #[ofUtf x, .str p, ofUtf y]
      | _ => return .tuple (if right then #[.str "", .str "", .str s] else #[.str s, .str "", .str ""])
  for (n, l, r) in [("strip", true, true), ("lstrip", true, false), ("rstrip", false, true)] do
    m n "chars=, /" fun s a => do
      let set : Option String ← match a[0]!.prim with
        | .unbound | .none => pure none
        | .str c => pure (some c)
        | _ => typeError s!"{n} arg must be None or str"
      let p (c : Char) : Bool := match set with | none => isSpace c | some s => s.contains c
      let s := if l then (s.dropWhile p).toString else s
      return .str (if r then (s.dropEndWhile p).toString else s)
  m "replace" "old, new, count=, /" fun s a => do
    let old ← needStr a[0]! "replace() argument 1 must be str"
    let new ← needStr a[1]! "replace() argument 2 must be str"
    let k ← if a[2]! matches .unbound then pure (-1) else ssize a[2]!
    if old.isEmpty then return .str (replaceS s old new k)
    return ofUtf (replaceB s.toUTF8 old.toUTF8 new.toUTF8 k)
  regS strT "join" "iterable, /" fun v a => do
    let s := self v
    if !(← iterable a[0]!) then typeError "can only join an iterable"
    let xs ← toArr a[0]!
    if h : xs.size = 1 then if let .str _ := xs[0] then return xs[0]
    let mut out := ""
    for h : i in [0:xs.size] do
      if i > 0 then out := out ++ s
      match xs[i] with
      | .str t => out := out ++ t
      | v => match v.prim with
        | .str t => out := out ++ t
        | _ => typeError s!"sequence item {i}: expected str instance, {← typeName v} found"
    return .str out
  for (n, k) in [("ljust", '<'), ("rjust", '>'), ("center", '^')] do
    m n "width, fillchar=, /" fun s a => do
      let w ← ssize a[0]!
      let f ← fillChar a[1]!
      sizeOk w.toNat
      return .str (padStr s w.toNat f k)
  m "zfill" "width, /" fun s a => do
    let n := (← ssize a[0]!).toNat - s.length
    sizeOk n
    return .str (if s.startsWith "-" || s.startsWith "+" then (s.take 1).toString ++ rep '0' n ++ (s.drop 1).toString else rep '0' n ++ s)
  m "removeprefix" "prefix, /" fun s a => do
    let p ← needStr a[0]! "removeprefix() argument must be str"
    return .str (if p.isPrefixOf s then (s.drop p.length).toString else s)
  m "removesuffix" "suffix, /" fun s a => do
    let p ← needStr a[0]! "removesuffix() argument must be str"
    return .str (if s.endsWith p then (s.dropEnd p.length).toString else s)
  m "expandtabs" "tabsize=" fun s a => do
    let n := (← if a[0]! matches .unbound then pure 8 else cInt a[0]!).toNat
    let (size, _) := s.foldl (fun (k, c) ch => if ch == '\t' then if n == 0 then (k, c) else (k + (n - c % n), c + (n - c % n)) else (k + 1, if ch == '\n' || ch == '\r' then 0 else c + 1)) (0, 0)
    if size > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "new string is too long"
    sizeOk size
    return .str (s.foldl (fun (s, c) ch =>
      if ch == '\t' then let k := if n == 0 then 0 else n - c % n; (s ++ rep ' ' k, c + k)
      else (s.push ch, if ch == '\n' || ch == '\r' then 0 else c + 1)) ("", 0)).1
  m "encode" "encoding=, errors=" fun s a => do
    let get (v : Value) (d what : String) : M String := do if v matches .unbound then return d else needStr v s!"encode() argument '{what}' must be str"
    return .bytes (← encodeS s (← get a[0]! "utf-8" "encoding") (← get a[1]! "strict" "errors"))
  m "translate" "table, /" fun s a => do
    let mut out := ""
    for c in s.toList do
      let v ← try getitem a[0]! (.int (ordC c)) catch e => if ← isExc e "LookupError" then pure .unbound else throw e
      match v.prim with
      | .unbound => out := out.push c
      | .none => pure ()
      | .int n =>
        if n < 0 || n > 0x10FFFF then valueError "character mapping must be in range(0x110000)"
        out := out.push (chrN n.toNat)
      | .bool b => out := out.push (if b then '\x01' else '\x00')
      | .str t => out := out ++ t
      | _ => typeError "character mapping must return integer, None or str"
    return .str out
  regSStatic strT "maketrans" "x, y=, z=, /" fun a => do
    let mut d := Dict.empty
    if a[1]! matches .unbound then
      let .dict r := a[0]!.prim | typeError "if you give only one argument to maketrans it must be a dict"
      for (k, v) in (← rdDict r).items do
        let k ← match k.prim with
          | .str s => match s.toList with
            | [c] => pure (Value.int (ordC c))
            | _ => valueError "string keys in translate table must be of length 1"
          | .int _ | .bool _ => pure k
          | _ => typeError "keys in translate table must be strings or integers"
        d ← dictSet d k v
      return ← mkDict d
    let .str x := a[0]!.prim | typeError "first maketrans argument must be a string if there is a second argument"
    let y ← needStr a[1]! "maketrans() argument 2 must be str"
    let z ← if a[2]! matches .unbound then pure "" else needStr a[2]! "maketrans() argument 3 must be str"
    if x.length != y.length then valueError "the first two maketrans arguments must have equal length"
    for (p, q) in x.toList.zip y.toList do d ← dictSet d (.int (ordC p)) (.int (ordC q))
    for c in z.toList do d ← dictSet d (.int (ordC c)) .none
    mkDict d

-- ============================================================
-- bytes and bytearray
-- ============================================================

def isUp (x : UInt8) : Bool := 65 ≤ x && x ≤ 90
def isLo (x : UInt8) : Bool := 97 ≤ x && x ≤ 122
def isDi (x : UInt8) : Bool := 48 ≤ x && x ≤ 57
def up (x : UInt8) : UInt8 := if isLo x then x - 32 else x
def lo (x : UInt8) : UInt8 := if isUp x then x + 32 else x
def titleB (b : ByteArray) : ByteArray :=
  (b.data.foldl (fun (o, prev) x => if isUp x || isLo x then (o.push (if prev then lo x else up x), true) else (o.push x, false)) (ByteArray.emptyWithCapacity b.size, false)).1

def bytesOf (v : Value) : M ByteArray := do
  match ← bufOf? v 0 with
  | some m => m.bytes
  | none => typeError s!"a bytes-like object is required, not '{← typeName v}'"
/-- What to look for: an integer or bytes. -/
def needle (v : Value) : M ByteArray := do
  match v.prim with
  | .int _ | .bool _ => return ⟨#[← byteOf v]⟩
  | _ => match ← bufOf? v 0 with
    | some m => m.bytes
    | none => match ← index? v with
      | some _ => return ⟨#[← byteOf v]⟩
      | none => typeError s!"argument should be integer or bytes-like object, not '{← typeName v}'"

def padB (s : ByteArray) (w : Nat) (fill : UInt8) (mode : Char) : ByteArray :=
  let n := w - s.size
  let rep (k : Nat) : ByteArray := ⟨Array.replicate k fill⟩
  match mode with
  | '<' => s ++ rep n
  | '>' => rep n ++ s
  | _ => let l := n / 2 + (n &&& w &&& 1); rep l ++ s ++ rep (n - l)

def initBytes : BaseIO Unit := do
  for (c, ba) in [(bytesT, false), (bytearrayT, true)] do
    let cn := if ba then "bytearray" else "bytes"
    let get (v : Value) : M ByteArray := do
      match v.prim with
      | .bytes b => return b
      | .bytearray r => (r.ref ByteArray).get
      | _ => typeError s!"descriptor requires a '{cn}' object but received a '{← typeName v}'"
    let wrap (b : ByteArray) : BaseIO Value := do if ba then return .bytearray (← mkU b) else return .bytes b
    let m (n sig : String) (f : ByteArray → Array Value → M Value) := regS c n sig fun v a => do f (← get v) a
    let conv (n : String) (f : ByteArray → ByteArray) := m n "" fun b _ => do wrap (f b)
    conv "upper" fun b => ⟨b.data.map up⟩
    conv "lower" fun b => ⟨b.data.map lo⟩
    conv "swapcase" fun b => ⟨b.data.map fun x => if isUp x then lo x else up x⟩
    conv "title" titleB
    conv "capitalize" fun b => ⟨b.data.mapIdx fun i x => if i == 0 then up x else lo x⟩
    let test (n : String) (p : UInt8 → Bool) := m n "" fun b _ => return .bool (b.size > 0 && b.data.all p)
    test "isalpha" fun x => isUp x || isLo x
    test "isdigit" isDi
    test "isalnum" fun x => isUp x || isLo x || isDi x
    test "isspace" isW
    m "isascii" "" fun b _ => return .bool (b.data.all (· < 128))
    m "islower" "" fun b _ => return .bool (b.data.any isLo && !b.data.any isUp)
    m "isupper" "" fun b _ => return .bool (b.data.any isUp && !b.data.any isLo)
    m "istitle" "" fun b _ => do
      let (ok, some_, _) := b.data.foldl (fun (ok, any, prev) x =>
        if isUp x then (ok && !prev, true, true) else if isLo x then (ok && prev, true, true) else (ok, any, false)) (true, false, false)
      return .bool (ok && some_)
    for (n, right) in [("find", false), ("rfind", true), ("index", false), ("rindex", true)] do
      m n "sub, start=, end=, /" fun s a => do
        let r ← range a 1 s.size
        let p ← needle a[0]!
        let i := r.bind fun (lo, hi) =>
          if hi - lo < p.size then none else
          let t := if lo == 0 && hi == s.size then s else s.extract lo hi
          (if right then rfindBytes t p (t.size - p.size) else findBytes t p 0).map (lo + ·)
        match i with
        | some i => return .int i
        | none => if n == "find" || n == "rfind" then return .int (-1) else valueError "subsection not found"
    m "count" "sub, start=, end=, /" fun s a => do
      let r ← range a 1 s.size
      let p ← needle a[0]!
      let some (lo, hi) := r | return .int 0
      if p.size == 0 then return .int (hi - lo + 1)
      return .int (countSub (s.extract lo hi) p 0 0)
    for (n, pre) in [("startswith", true), ("endswith", false)] do
      m n "prefix, start=, end=, /" fun s a => do
        let r ← range a 1 s.size
        let test (p : ByteArray) : Bool := r.any fun (lo, hi) =>
          p.size ≤ hi - lo && findBytes.go s p (if pre then lo else hi - p.size) 0
        match a[0]!.prim with
        | .tuple ps =>
          for p in ps do if test (← bytesOf p) then return .bool true
          return .bool false
        | _ => match ← bufOf? a[0]! 0 with
          | some p => return .bool (test (← p.bytes))
          | none => typeError s!"{n} first arg must be bytes or a tuple of bytes, not {← typeName a[0]!}"
    let list (xs : Array ByteArray) : M Value := do mkList (← xs.mapM fun b => wrap b)
    for (n, right) in [("split", false), ("rsplit", true)] do
      m n "sep=, maxsplit=" fun s a => do
        let k ← countOpt a[1]!
        if a[0]! matches .unbound || a[0]! matches .none then return ← list (words s k right)
        let p ← bytesOf a[0]!
        if p.size == 0 then valueError "empty separator"
        list (cuts s p k right)
    m "splitlines" "keepends=" fun s a => do list (linesB s (← optBool a[0]! false) 0 0 #[])
    for (n, right) in [("partition", false), ("rpartition", true)] do
      m n "sep, /" fun s a => do
        let p ← bytesOf a[0]!
        if p.size == 0 then valueError "empty separator"
        match cuts s p (some 1) right with
        | #[x, y] => do
          let q ← if ba then wrap p else pure a[0]!
          return .tuple #[← wrap x, q, ← wrap y]
        | _ => do
          let e := ByteArray.empty
          return .tuple (← (if right then #[e, e, s] else #[s, e, e]).mapM fun b => wrap b)
    for (n, l, r) in [("strip", true, true), ("lstrip", true, false), ("rstrip", false, true)] do
      m n "bytes=, /" fun s a => do
        let set : Option ByteArray ← if a[0]! matches .unbound || a[0]! matches .none then pure none else some <$> bytesOf a[0]!
        let p (x : UInt8) : Bool := match set with | none => isW x | some s => s.data.contains x
        let i := if l then (s.data.findIdx? (!p ·)).getD s.size else 0
        let e := if r then s.size - (s.data.reverse.findIdx? (!p ·)).getD s.size else s.size
        wrap (s.extract i e)
    m "replace" "old, new, count=, /" fun s a => do
      let old ← bytesOf a[0]!
      let new ← bytesOf a[1]!
      let k ← if a[2]! matches .unbound then pure (-1) else ssize a[2]!
      wrap (replaceB s old new k)
    regS c "join" "iterable_of_bytes, /" fun v a => do
      let s ← get v
      if !(← iterable a[0]!) then typeError "can only join an iterable"
      -- the separator may not be resized by the iterator
      let hold ← bufOf? v
      let xs ← toArr a[0]!
      let _ := hold
      let mut out := ByteArray.empty
      for h : i in [0:xs.size] do
        if i > 0 && s.size > 0 then out := out ++ s
        match ← bytesPlain? xs[i] with
        | some b => out := out ++ b
        | none => typeError s!"sequence item {i}: expected a bytes-like object, {← typeName xs[i]} found"
      if hold.any (·.released) then return .none
      wrap out
    for (n, k) in [("ljust", '<'), ("rjust", '>'), ("center", '^')] do
      m n "width, fillbyte=, /" fun s a => do
        let w ← ssize a[0]!
        let f ← match a[1]!.prim with
          | .unbound => pure 32
          | .bytes b => if b.size == 1 then pure (b.get! 0) else typeError s!"{n}(): argument 2 must be a byte string of length 1, not a bytes object of length {b.size}"
          | .bytearray r => do
            let b ← (r.ref ByteArray).get
            if b.size == 1 then pure (b.get! 0) else typeError s!"{n}(): argument 2 must be a byte string of length 1, not a bytearray object of length {b.size}"
          | _ => typeError s!"{n}() argument 2 must be a byte string of length 1, not {← typeName a[1]!}"
        sizeOk w.toNat
        wrap (padB s w.toNat f k)
    m "zfill" "width, /" fun s a => do
      let n := (← ssize a[0]!).toNat - s.size
      sizeOk n
      let zeros : ByteArray := ⟨Array.replicate n 48⟩
      wrap (if s.size > 0 && (s.get! 0 == 43 || s.get! 0 == 45) then s.extract 0 1 ++ zeros ++ s.extract 1 s.size else zeros ++ s)
    m "removeprefix" "prefix, /" fun s a => do
      let p ← bytesOf a[0]!
      wrap (if p.size ≤ s.size && findBytes.go s p 0 0 then s.extract p.size s.size else s)
    m "removesuffix" "suffix, /" fun s a => do
      let p ← bytesOf a[0]!
      wrap (if p.size ≤ s.size && findBytes.go s p (s.size - p.size) 0 then s.extract 0 (s.size - p.size) else s)
    m "expandtabs" "tabsize=" fun s a => do
      let n := (← if a[0]! matches .unbound then pure 8 else cInt a[0]!).toNat
      let (size, _) := s.data.foldl (fun (k, c) ch => if ch == 9 then if n == 0 then (k, c) else (k + (n - c % n), c + (n - c % n)) else (k + 1, if ch == 10 || ch == 13 then 0 else c + 1)) (0, 0)
      if size > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "result too long"
      sizeOk size
      wrap (s.data.foldl (fun (s, c) ch =>
        if ch == 9 then let k := if n == 0 then 0 else n - c % n; (s ++ ⟨Array.replicate k 32⟩, c + k)
        else (s.push ch, if ch == 10 || ch == 13 then 0 else c + 1)) (ByteArray.empty, 0)).1
    m "decode" "encoding=, errors=" fun s a => do
      let arg (v : Value) (d what : String) : M String := do if v matches .unbound then return d else needStr v s!"decode() argument '{what}' must be str"
      return .str (← decodeB s (← arg a[0]! "utf-8" "encoding") (← arg a[1]! "strict" "errors"))
    m "translate" "table, /, delete=" fun s a => do
      let t ← if a[0]! matches .none then pure none else do
        let t ← bytesOf a[0]!
        if t.size != 256 then valueError "translation table must be 256 characters long"
        pure (some t)
      let del ← if a[1]! matches .unbound then pure ByteArray.empty else bytesOf a[1]!
      let kept := if del.size == 0 then s.data else s.data.filter fun x => !del.data.contains x
      wrap ⟨match t with | some t => kept.map fun x => t.get! x.toNat | none => kept⟩
    regSStatic c "maketrans" "frm, to, /" fun a => do
      let x ← bytesOf a[0]!
      let y ← bytesOf a[1]!
      if x.size != y.size then valueError "maketrans arguments must have same length"
      let t : Array UInt8 := (Array.range 256).map (·.toUInt8)
      return .bytes ⟨(x.data.zip y.data).foldl (fun t (p, q) => t.set! p.toNat q) t⟩
    regSClass c "fromhex" "string, /" fun cls a => do
      let .str s := a[0]!.prim | typeError s!"fromhex() argument must be str, not {← typeName a[0]!}"
      let b ← wrap (← unhex s)
      if isCls cls c then return b else call cls #[b]
  -- changes in place
  let ref (v : Value) : M (Cell ByteArray) := do
    match v.prim with
    | .bytearray r => return r.ref ByteArray
    | _ => typeError s!"descriptor requires a 'bytearray' object but received a '{← typeName v}'"
  let free (v : Value) : M Unit := do if let .bytearray r := v.prim then noExports r
  let m (n sig : String) (f : Value → Cell ByteArray → Array Value → M Value) := regS bytearrayT n sig fun v a => do f v (← ref v) a
  m "append" "item, /" fun v r a => do
    let b ← byteOf a[0]!
    free v
    r.modify (·.push b)
    return .none
  m "extend" "iterable_of_ints, /" fun v r a => do
    let xs ← match ← bufOf? a[0]! with
      | some b =>
        if !b.cContig then typeError s!"can't set bytearray slice from {← typeName a[0]!}"
        b.bytes
      | none => do
        if !(← iterable a[0]!) then typeError s!"can't extend bytearray with {← typeName a[0]!}"
        if a[0]!.prim matches .str _ then typeError s!"expected iterable of integers; got: '{← typeName a[0]!}'"
        if (← lengthHint a[0]! 32) > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "cannot fit 'int' into an index-sized integer"
        pure ⟨← (← toArr a[0]!).mapM byteOf⟩
    if xs.size > 0 then
      free v
      r.modify (· ++ xs)
    return .none
  m "__alloc__" "" fun _ r _ => do let n := (← r.get).size; return .int (if n == 0 then 0 else n + 1)
  m "clear" "" fun v r _ => do
    free v
    r.set .empty
    return .none
  m "copy" "" fun _ r _ => do return .bytearray (← mkU (← r.get))
  m "reverse" "" fun _ r _ => do
    r.modify fun b => ⟨b.data.reverse⟩
    return .none
  m "pop" "index=, /" fun v r a => do
    let i ← if a[0]! matches .unbound then pure (-1) else ssize a[0]!
    let b ← r.get
    if b.size == 0 then indexError "pop from empty bytearray"
    let i := if i < 0 then i + b.size else i
    if i < 0 || i ≥ b.size then indexError "pop index out of range"
    free v
    let i := i.toNat
    r.set (b.extract 0 i ++ b.extract (i + 1) b.size)
    return .int (b.get! i).toNat
  m "insert" "index, item, /" fun v r a => do
    let i ← ssize a[0]!
    let x ← byteOf a[1]!
    free v
    let b ← r.get
    let i := (if i < 0 then max 0 (i + b.size) else min i b.size).toNat
    r.set ((b.extract 0 i).push x ++ b.extract i b.size)
    return .none
  m "remove" "value, /" fun v r a => do
    let x ← byteOf a[0]!
    let b ← r.get
    match b.data.findIdx? (· == x) with
    | none => valueError "value not found in bytearray"
    | some i =>
      free v
      r.set (b.extract 0 i ++ b.extract (i + 1) b.size)
      return .none
  for c in [bytesT, bytearrayT] do
    regS c "__rmod__" "value, /" fun _ _ => return .notImpl
    regS c "hex" "sep=, bytes_per_sep=" fun v a => do
      let b ← match v.prim with
        | .mview _ => do (← needBuf v).bytes
        | _ => bytesOf v
      let k ← if a[1]! matches .unbound then pure 1 else cInt a[1]!
      if a[0]! matches .unbound then return .str (hexStr b)
      let sep ← match a[0]!.prim with
        | .str s => do
          if s.length != 1 then valueError "sep must be length 1."
          if s.front.toNat > 127 then valueError "sep must be ASCII."
          pure s
        | .bytes s => do
          if s.size != 1 then valueError "sep must be length 1."
          if s.get! 0 > 127 then valueError "sep must be ASCII."
          pure (latin1 s)
        | _ => typeError "sep must be str or bytes."
      if k == 0 then return .str (hexStr b)
      let n := k.natAbs
      let first := if k > 0 && b.size % n != 0 then b.size % n else n
      let mut out := ""
      for h : i in [0:b.size] do
        if i > 0 && (i + n - first) % n == 0 then out := out ++ sep
        out := out ++ hexPad (b.get! i).toNat 2
      return .str out

initialize
  initStr
  initBytes

end LeanPython.VM.Strings
