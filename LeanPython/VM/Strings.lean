/- Methods of `str`, `bytes` and `bytearray` with the argument checks of CPython; they replace the simpler ones of `Text`. -/
import LeanPython.VM.Mod
import LeanPython.VM.Memview
set_option autoImplicit false

namespace LeanPython.VM.Strings

-- ============================================================
-- Splitting, on bytes (text is split in its UTF-8 form)
-- ============================================================

/-- `ob_alloc` of a bytearray: the room that its bytes have, or one more than they are (the zero that C wants after them) while something else has them too. -/
@[extern c inline "({ lean_object* v_ = ((lean_ref_object*)#1)->m_value; size_t n_ = lean_sarray_size(v_), c_ = lean_to_sarray(v_)->m_capacity; n_ == 0 && c_ == 0 ? 0 : lean_is_exclusive(v_) && c_ > n_ ? c_ : n_ ? n_ + 1 : 0; })"]
private opaque roomPrim (r : USize) : BaseIO USize
@[noinline] def allocOf (v : @& Value) : BaseIO Nat := do match v.prim with
  | .bytearray r => return (← roomPrim r.raw).toNat
  | _ => return 0

/-- `b`, not empty, without its last byte: in place if nothing else has it, unless more than half of its room would then be free (`PyByteArray_Resize`). -/
-- writes: the size of bytes that nothing else has
@[extern c inline "({ lean_object* b_ = #1; size_t n_ = lean_sarray_size(b_) - 1; if (!lean_is_exclusive(b_) || n_ < lean_to_sarray(b_)->m_capacity / 2) { \
  lean_object* r_ = lean_alloc_sarray(1, n_, n_ + 1); __builtin_memcpy(lean_sarray_cptr(r_), lean_sarray_cptr(b_), n_); lean_dec(b_); b_ = r_; } else lean_sarray_set_size(b_, n_); b_; })"]
private opaque dropBytePrim (b : ByteArray) : ByteArray
@[noinline] def dropByte (b : ByteArray) : ByteArray := dropBytePrim b

/-- `s` from `i` to `j`: the same array when that is all of it, for then CPython gives back the same object. -/
def cut (s : ByteArray) (i j : Nat) : ByteArray := if i == 0 && j == s.size then s else s.extract i j

/-- Pieces between occurrences of `p`, at most `max` cuts, from the left or from the right. -/
partial def cuts (s p : ByteArray) (max : Option Nat) (right : Bool) : Array ByteArray :=
  if right then (fromRight s.size max #[]).reverse else fromLeft 0 max #[]
where
  fromLeft (i : Nat) (m : Option Nat) (acc : Array ByteArray) : Array ByteArray :=
    if m == some 0 then acc.push (cut s i s.size) else
    match findBytes s p i with
    | some k => fromLeft (k + p.size) (m.map (· - 1)) (acc.push (cut s i k))
    | none => acc.push (cut s i s.size)
  fromRight (e : Nat) (m : Option Nat) (acc : Array ByteArray) : Array ByteArray :=
    if m == some 0 || e < p.size then acc.push (cut s 0 e) else
    match findLast e with
    | some k => fromRight k (m.map (· - 1)) (acc.push (cut s (k + p.size) e))
    | none => acc.push (cut s 0 e)
  findLast (e : Nat) : Option Nat := if p.size > 16 then rfindBytes (s.extract 0 e) p (e - p.size) else lastAt s p (e - p.size)

def isW (x : UInt8) : Bool := x == 32 || (9 ≤ x && x ≤ 13)
def wSet : ByteArray := byteSet isW
/-- Pieces between runs of white space. -/
partial def words (s : ByteArray) (max : Option Nat) (right : Bool) : Array ByteArray :=
  if right then (goR s.size max #[]).reverse else goL 0 max #[]
where
  goL (i : Nat) (m : Option Nat) (acc : Array ByteArray) : Array ByteArray :=
    let i := skipClass s wSet i
    if i ≥ s.size then acc else
    if m == some 0 then acc.push (s.extract i s.size) else
    let j := skipClass s wSet i 0
    goL j (m.map (· - 1)) (acc.push (cut s i j))
  goR (e : Nat) (m : Option Nat) (acc : Array ByteArray) : Array ByteArray :=
    let e := backClass s wSet e
    if e == 0 then acc else
    if m == some 0 then acc.push (s.extract 0 e) else
    let j := backClass s wSet e 0
    goR j (m.map (· - 1)) (acc.push (cut s j e))

def lineSet : ByteArray := byteSet fun x => x == 10 || x == 13
partial def linesB (s : ByteArray) (keep : Bool) (i start : Nat) (acc : Array ByteArray) : Array ByteArray :=
  if i ≥ s.size then if start < s.size then acc.push (cut s start s.size) else acc else
  let i := skipClass s lineSet i 0
  if i ≥ s.size then acc.push (cut s start s.size) else
  let c := s.get! i
  if c == 10 || c == 13 then
    let e := if c == 13 && i + 1 < s.size && s.get! (i + 1) == 10 then i + 2 else i + 1
    linesB s keep e e (acc.push (cut s start (if keep then e else i)))
  else linesB s keep (i + 1) start acc

/-- Size of what `joinB` gives. -/
def joinedSize (sep : ByteArray) (xs : Array ByteArray) : Nat := xs.foldl (fun n b => n + b.size) (sep.size * (xs.size - 1))
def joinB (sep : ByteArray) (xs : Array ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (joinedSize sep xs)
  for h : i in [0:xs.size] do
    if i > 0 then out := out ++ sep
    out := out ++ xs[i]
  return out
/-- `s` with at most `max` occurrences of `old`, which is not empty, replaced: they are counted, then the result is filled. -/
@[extern c inline "({ \n%:ifdef __APPLE__\nextern size_t lp_memmem(size_t, size_t, size_t, size_t);\n%:define LP_MEMMEM(a, b, c, d) ((void*)lp_memmem((size_t)(a), b, (size_t)(c), d))\n%:else\nextern void* memmem(const void*, size_t, const void*, size_t);\n%:define LP_MEMMEM memmem\n%:endif\n const uint8_t* s_ = lean_sarray_cptr(#1); const uint8_t* e_ = s_ + lean_sarray_size(#1); \
  const uint8_t* o_ = lean_sarray_cptr(#2); size_t ol_ = lean_sarray_size(#2), nl_ = lean_sarray_size(#3), k_ = 0; const uint8_t* p_ = s_; const uint8_t* q_; lean_object* r_; \
  while (k_ < #4 && (q_ = (const uint8_t*)(ol_ == 1 ? __builtin_memchr(p_, *o_, e_ - p_) : LP_MEMMEM(p_, e_ - p_, o_, ol_)))) { k_++; p_ = q_ + ol_; } \
  if (!k_) { r_ = (lean_object*)#1; lean_inc(r_); } else { size_t z_ = (e_ - s_) - k_ * ol_ + k_ * nl_; r_ = lean_alloc_sarray(1, z_, z_); uint8_t* w_ = lean_sarray_cptr(r_); p_ = s_; \
    for (; k_; k_--) { q_ = (const uint8_t*)(ol_ == 1 ? __builtin_memchr(p_, *o_, e_ - p_) : LP_MEMMEM(p_, e_ - p_, o_, ol_)); __builtin_memcpy(w_, p_, q_ - p_); w_ += q_ - p_; \
      __builtin_memcpy(w_, lean_sarray_cptr(#3), nl_); w_ += nl_; p_ = q_ + ol_; } \
    __builtin_memcpy(w_, p_, e_ - p_); } r_; })"]
private opaque replaceAllPrim (s old new : @& ByteArray) (max : USize) : ByteArray
@[noinline] def replaceAll (s old new : @& ByteArray) (max : USize) : ByteArray := replaceAllPrim s old new max

def replaceB (s old new : ByteArray) (count : Int) : ByteArray := Id.run do
  if count == 0 || old.size == 0 && new.size == 0 then return s
  let max := if count < 0 then none else some count.toNat
  if old.size > 0 then return replaceAll s old new (match max with | some k => (min k s.size).toUSize | none => s.size.toUSize)
  let mut out := ByteArray.empty
  let mut k := 0
  for x in s.data do
    if max.all (k < ·) then
      out := out ++ new
      k := k + 1
    out := out.push x
  return if max.all (k < ·) then out ++ new else out

-- What makes many pieces, or something much larger than what it is given, asks for room first: the runtime would end the program. Small things
-- come out of what is kept aside (see `keepAside`).
/-- Is there room for `s` in pieces: between the `p`, or the runs of bytes of the class `t`, at most `k` times? -/
def piecesOk (s : ByteArray) (p : Option ByteArray) (t : ByteArray) (runs : Bool := true) (k : Option Nat := none) : M Unit := do
  if s.size > 0x40000 then
    let n := match p with | some p => if p.size == 0 then 0 else countSub s p 0 1 | none => countClass s t runs
    -- an object, its bytes and its place in a list that grows
    sizeOk ((match k with | some k => min n (k + 1) | none => n) * 80 + s.size)
/-- Is there room for `s` with `old` replaced by `new`, and for `copies` of it? -/
def replaceOk (s old new : ByteArray) (count : Int) (copies : Nat) : M Unit := do
  let most := if old.size == 0 then s.size + 1 else s.size / old.size
  if s.size + most * new.size > 0x400000 then
    let n := if old.size == 0 then most else countSub s old 0 0
    sizeOk (s.size + (if count < 0 then n else min n count.toNat) * new.size) copies

/-- `start` and `end`, which stand at `i` and may be left out. -/
def bounds (a : Array Value) (i : Nat) : M (Option Int × Option Int) := do
  let get (v : Value) : M (Option Int) := do
    if v matches .unbound || v matches .none then return none
    match ← index? v with
    | some k => return some k
    | none => typeError "slice indices must be integers or None or have an __index__ method"
  let lo ← get a[i]!
  return (lo, ← get a[i + 1]!)
/-- They are clamped as slices do; `none` for "nothing can be found", when `start` is past the end. -/
def clamp (r : Option Int × Option Int) (n : Nat) : Option (Nat × Nat) :=
  let (lo, hi) := (r.1.getD 0, r.2.getD n)
  let lo := if lo < 0 then max 0 (lo + n) else lo
  let hi := if hi < 0 then max 0 (hi + n) else min hi n
  if lo > hi then none else some (lo.toNat, hi.toNat)
def range (a : Array Value) (i n : Nat) : M (Option (Nat × Nat)) := do return clamp (← bounds a i) n
def countOpt (v : Value) : M (Option Nat) := do
  if v matches .unbound then return none
  let n ← ssize v
  return if n < 0 then none else some n.toNat

-- ============================================================
-- str
-- ============================================================

/-- A piece of a text, cut between characters. -/
def ofUtf (b : ByteArray) : Value := mkText (textAt b 0 b.size)
/-- The pieces of `s`: if there is one, which is all of it, that is `s` itself. -/
def pieces (s : String) (a : Array Value) : BaseIO Value :=
  mkList (match a with | #[.str t] | #[.wide t] => if t.utf8ByteSize == s.utf8ByteSize then #[mkText s] else a | _ => a)
def needStr (v : Value) (msg : String := "must be str") : M String := do
  match v.prim with
  | .str s | .wide s => return s
  | _ => typeError s!"{msg}, not {← typeName v}"
def self (v : Value) : String := match v.prim with | .str s | .wide s => s | _ => ""

def fillChar (v : Value) : M Char := do
  if v matches .unbound then return ' '
  match v.prim with
  | .str s | .wide s => if h : s.toList.length = 1 then return s.toList[0] else typeError "The fill character must be exactly one character long"
  | _ => typeError s!"The fill character must be a unicode character, not {← typeName v}"

def plainSet : ByteArray := byteSet fun x => x < 128 && (x < 0x1c || x ≥ 0x20)
def plainAscii (s : String) : Bool := allClass s.toUTF8 plainSet
/-- White space of ASCII text. -/
def endSet : ByteArray := byteSet fun x => (10 ≤ x && x ≤ 13) || (28 ≤ x && x ≤ 30)
def spaceSet : ByteArray := byteSet fun x => x == 32 || (9 ≤ x && x ≤ 13) || (28 ≤ x && x ≤ 31)
/-- Lines of a text; `i`: where to look for the end of the one that begins at `start`. -/
partial def linesS (s : ByteArray) (keep : Bool) (i start : Nat) (acc : Array Value) : Array Value :=
  let i := skipClass s ends i 0
  if i ≥ s.size then if start < s.size then acc.push (mkText (textAt s start s.size)) else acc else
  let c := s.get! i
  -- the last byte of an end of line
  let e := if c == 13 then (if i + 1 < s.size && s.get! (i + 1) == 10 then i + 2 else i + 1)
    else if c == 0xC2 then (if s.get! (i + 1) == 0x85 then i + 2 else 0)
    else if c == 0xE2 then (if s.get! (i + 1) == 0x80 && (s.get! (i + 2) == 0xA8 || s.get! (i + 2) == 0xA9) then i + 3 else 0)
    else i + 1
  if e == 0 then linesS s keep (i + 1) start acc
  else linesS s keep e e (acc.push (mkText (textAt s start (if keep then e else i))))
where ends : ByteArray := byteSet fun x => (10 ≤ x && x ≤ 13) || (28 ≤ x && x ≤ 30) || x == 0xC2 || x == 0xE2

/-- Does `s`, between two offsets, begin with `p` (`pre`), or end with it? A function of its own: written in place it would be a closure, made at each call. -/
@[noinline] private def edge (pre : Bool) (s p : @& String) (lo hi : USize) : Bool := if pre then textBegins s p lo hi else textEnds s p lo hi
/-- A method of `str`: `f` gets the text and the other arguments. -/
@[inline] private def m (n sig : String) (f : String → Array Value → M Value) : BaseIO Unit :=
  let g (v : Value) (a : Array Value) : M Value := f (self v) a
  if pointwise.contains n then regS strT n sig g else
  regS strT n sig fun v a => if v.prim.isWide || anyWide a then swapped (#[v] ++ a) fun a => g a[0]! (a.extract 1 a.size) else g v a
/-- `strip`, `lstrip`, `rstrip` (`n`; at the left `l`, at the right `r`) of the text `s`. -/
@[inline] def stripText (n : String) (l r : Bool) (s : String) (a : Array Value) : M Value := do
  let set : Option String ← match a[0]!.prim with
    | .unbound | .none => pure none
    | .str c | .wide c => pure (some c)
    | _ => typeError s!"{n} arg must be None or str"
  if isAsciiS s && set.all isAsciiS then
    let b := s.toUTF8
    let t := match set with | none => spaceSet | some c => usedBytes c.toUTF8
    let i := if l then skipClass b t 0 else 0
    let e := if r then max i (backClass b t b.size) else b.size
    return mkText (if i == 0 && e == b.size then s else textAt b i e)
  let p (c : Char) : Bool := match set with | none => isSpace c | some s => s.contains c
  let t := if l then (s.dropWhile p).toString else s
  let t := if r then (t.dropEndWhile p).toString else t
  return mkText (if t.utf8ByteSize == s.utf8ByteSize then s else t)
/-- What is registered for them. No white space is a mark, nor a character that follows one: without `chars`, a text with a mark is read as it is written. -/
def stripFn (n : String) (l r : Bool) (v : Value) (a : Array Value) : M Value :=
  if anyWide a || (v.prim.isWide && !(a[0]! matches .unbound | .none)) then swapped (#[v] ++ a) fun a => stripText n l r (self a[0]!) (a.extract 1 a.size) else stripText n l r (self v) a
def initStr : BaseIO Unit := do
  for (n, right) in [("find", false), ("rfind", true), ("index", false), ("rindex", true)] do
    m n "sub, start=, end=, /" fun s a => do
      let p ← needStr a[0]!
      let r ← range a 1 s.length
      match ← (match r with | some (lo, hi) => strFind s p lo hi right | none => pure none) with
      | some i => return .int i
      | none => if n == "find" || n == "rfind" then return .int (-1) else valueError "substring not found"
  m "count" "sub, start=, end=, /" fun s a => do
    let p ← needStr a[0]!
    let some (lo, hi) ← range a 1 s.length | return .int 0
    if p.isEmpty then return .int (hi - lo + 1)
    return .int (← countIn s p lo hi).1
  for (n, pre) in [("startswith", true), ("endswith", false)] do
    m n "prefix, start=, end=, /" fun s a => do
      let mut from_ : USize := 0
      let mut to_ := s.utf8ByteSize.toUSize
      if !((a[1]! matches .unbound) && (a[2]! matches .unbound)) then
        let (lo, hi) := (← range a 1 s.length).getD (1, 0)
        let a ← spanFrom s lo hi
        from_ := a.1
        to_ := (← spanTo s lo hi a).1
      match a[0]!.prim with
      | .str p | .wide p => return .bool (edge pre s p from_ to_)
      | .tuple ps =>
        for p in ps do
          let some t := p.prim.text? | typeError s!"tuple for {n} must only contain str, not {← typeName p}"
          if edge pre s t from_ to_ then return .bool true
        return .bool false
      | _ => typeError s!"{n} first arg must be str or a tuple of str, not {← typeName a[0]!}"
  for (n, right) in [("split", false), ("rsplit", true)] do
    m n "sep=, maxsplit=" fun s a => do
      let k ← countOpt a[1]!
      let v := a[0]!.prim
      if s.utf8ByteSize > 0x40000 then
        sizeOk s.utf8ByteSize
        piecesOk s.toUTF8 (match v with | .str p | .wide p => some p.toUTF8 | _ => none) spaceSet (k := k)
      if v matches .unbound || v matches .none then
        if k.isNone then if let some a := asciiWords s then return ← pieces s a
        -- the separators 0x1c to 0x1f are white space in text only
        if plainAscii s then return ← pieces s ((words s.toUTF8 k right).map ofUtf)
        if right && k.isSome then return ← pieces s ((splitWs s.toList.reverse k).reverse.map fun w => mkText (String.ofList w.toList.reverse)).toArray
        return ← pieces s ((splitWs s.toList k).map mkText).toArray
      let some p := v.text? | typeError s!"must be str or None, not {← typeName a[0]!}"
      if p.isEmpty then valueError "empty separator"
      if !right then return ← pieces s (strSplit s p (k.getD (s.length + 1)))
      pieces s ((cuts s.toUTF8 p.toUTF8 k right).map ofUtf)
  m "splitlines" "keepends=" fun s a => do
    let keep ← optBool a[0]! false
    sizeOk s.utf8ByteSize
    piecesOk s.toUTF8 none endSet (runs := false)
    pieces s (linesS s.toUTF8 keep 0 0 #[])
  for (n, right) in [("partition", false), ("rpartition", true)] do
    m n "sep, /" fun s a => do
      let p ← needStr a[0]!
      if p.isEmpty then valueError "empty separator"
      textOk s 3
      match (cuts s.toUTF8 p.toUTF8 (some 1) right) with
      | #[x, y] => return .tuple #[ofUtf x, mkText p, ofUtf y]
      | _ => return .tuple (if right then #[.lit "", .lit "", mkText s] else #[mkText s, .lit "", .lit ""])
  for (n, l, r) in [("strip", true, true), ("lstrip", true, false), ("rstrip", false, true)] do regS strT n "chars=, /" (stripFn n l r)
  m "replace" "old, new, count=, /" fun s a => do
    let old ← needStr a[0]! "replace() argument 1 must be str"
    let new ← needStr a[1]! "replace() argument 2 must be str"
    let k ← if a[2]! matches .unbound then pure (-1) else ssize a[2]!
    if s.utf8ByteSize > 0x400000 then sizeOk s.utf8ByteSize
    -- nothing to replace: the text itself
    if k == 0 || s.isEmpty && !old.isEmpty || (old.isEmpty && new.isEmpty) || (← sameStr old new).1 then return mkText s
    if old.isEmpty then
      replaceOk s.toUTF8 .empty new.toUTF8 k 3
      if s.utf8ByteSize > 0x40000 then sizeOk s.length 32
      return mkText (replaceS s old new k)
    let (b, old, new) := (s.toUTF8, old.toUTF8, new.toUTF8)
    replaceOk b old new k 3
    let r := replaceB b old new k
    return if (← sameBytes r b).1 then mkText s else ofUtf r
  regS strT "join" "iterable, /" fun v a => do
    let s := self v
    let xs ← fastOr a[0]! (return "can only join an iterable")
    if h : xs.size = 1 then if xs[0].isText then return xs[0]
    let mut out := ""
    if s.utf8ByteSize > 0x20000 then sizeOk (s.utf8ByteSize * (xs.size - 1)) 3
    for h : i in [0:xs.size] do
      -- room is asked for once for the separator and the text, and for nothing small
      if i > 0 then out := out ++ s
      match xs[i] with
      | .str t | .wide t =>
        if out.utf8ByteSize > 0x20000 || t.utf8ByteSize > 0x20000 then textRoom out (t.utf8ByteSize + s.utf8ByteSize)
        out := out ++ t
      | v => match v.prim with
        | .str t | .wide t =>
          if out.utf8ByteSize > 0x20000 || t.utf8ByteSize > 0x20000 then textRoom out (t.utf8ByteSize + s.utf8ByteSize)
          out := out ++ t
        | _ => typeError s!"sequence item {i}: expected str instance, {← typeName v} found"
    return mkText out
  for (n, k) in [("ljust", '<'), ("rjust", '>'), ("center", '^')] do
    m n "width, fillchar=, /" fun s a => do
      let w ← ssize a[0]!
      let f ← fillChar a[1]!
      sizeOk w.toNat 5
      return mkText (padStr s w.toNat f k)
  m "zfill" "width, /" fun s a => do
    let n := (← ssize a[0]!).toNat - s.length
    sizeOk n 5
    if n == 0 then return mkText s
    return mkText (if s.startsWith "-" || s.startsWith "+" then (s.take 1).toString ++ rep '0' n ++ (s.drop 1).toString else rep '0' n ++ s)
  m "removeprefix" "prefix, /" fun s a => do
    let p ← needStr a[0]! "removeprefix() argument must be str"
    textOk s 1
    return mkText (if !p.isEmpty && p.isPrefixOf s then (s.drop p.length).toString else s)
  m "removesuffix" "suffix, /" fun s a => do
    let p ← needStr a[0]! "removesuffix() argument must be str"
    textOk s 1
    return mkText (if !p.isEmpty && s.endsWith p then (s.dropEnd p.length).toString else s)
  m "expandtabs" "tabsize=" fun s a => do
    let n := (← if a[0]! matches .unbound then pure 8 else cInt a[0]!).toNat
    if !hasChar s '\t' then return mkText s
    let (size, _) := s.foldl (fun (k, c) ch => if ch == '\t' then if n == 0 then (k, c) else (k + (n - c % n), c + (n - c % n)) else (k + 1, if ch == '\n' || ch == '\r' then 0 else c + 1)) (0, 0)
    if size > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "new string is too long"
    sizeOk size 3
    return mkText (s.foldl (fun (s, c) ch =>
      if ch == '\t' then let k := if n == 0 then 0 else n - c % n; (s ++ rep ' ' k, c + k)
      else (s.push ch, if ch == '\n' || ch == '\r' then 0 else c + 1)) ("", 0)).1
  m "encode" "encoding=, errors=" fun s a => do
    let get (v : Value) (d what : String) : M String := do if v matches .unbound then return d else needStr v s!"encode() argument '{what}' must be str"
    if a[0]! matches .unbound then if a[1]! matches .unbound then if !hasSurr s then
      sizeOk s.utf8ByteSize
      return .bytes s.toUTF8
    return .bytes (← encodeS s (← get a[0]! "utf-8" "encoding") (← get a[1]! "strict" "errors"))
  m "translate" "table, /" fun s a => do
    -- a dictionary that sends ASCII to ASCII, as `fast_translate` finds out
    if let .dict _ := a[0]! then if s.utf8ByteSize > 64 && isAsciiS s then
      textOk s 2
      let b := s.toUTF8
      let used := usedBytes b
      let mut t := ByteArray.emptyWithCapacity 256
      for i in [0:256] do
        if used.get! i == 0 then t := t.push i.toUInt8 else
        let v ← try getitem a[0]! (.int i) catch e => if ← isExc e "LookupError" then pure .unbound else throw e
        match v.prim with
        | .unbound => t := t.push i.toUInt8
        | .int n => if 0 ≤ n && n < 128 then t := t.push n.toNat.toUInt8 else break
        | .str x | .wide x => if x.utf8ByteSize == 1 then t := t.push (x.toUTF8.get! 0) else break
        | _ => break
      if t.size == 256 then return mkText (mapText s t)
    let mut out := ""
    let mut k := 0
    if s.utf8ByteSize > 0x40000 then sizeOk s.length 32
    for c in points s do
      if k &&& 0xFFFF == 0xFFFF then sizeOk (3 * out.utf8ByteSize)
      k := k + 1
      let v ← try getitem a[0]! (.int c) catch e => if ← isExc e "LookupError" then pure .unbound else throw e
      match v.prim with
      | .unbound => out := pushN out c
      | .none => pure ()
      | .int n =>
        if n < 0 || n > 0x10FFFF then valueError "character mapping must be in range(0x110000)"
        out := pushN out n.toNat
      | .bool b => out := out.push (if b then '\x01' else '\x00')
      | .str t | .wide t => out := out ++ t
      | _ => typeError "character mapping must return integer, None or str"
    return mkText out
  regSStatic strT "maketrans" "x, y=, z=, /" fun a => do
    let mut d := Dict.empty
    if a[1]! matches .unbound then
      let .dict r := a[0]! | typeError "if you give only one argument to maketrans it must be a dict"
      for (k, v) in (← rdDict r).items do
        let k ← match k.prim with
          | .str s | .wide s => match (points s).toList with
            | [c] => pure (Value.int c)
            | _ => valueError "string keys in translate table must be of length 1"
          | .int _ | .bool _ => pure k
          | _ => typeError "keys in translate table must be strings or integers"
        d ← dictSet d k v
      return ← mkDict d
    let some x := a[0]!.prim.text? | typeError "first maketrans argument must be a string if there is a second argument"
    let y ← needStr a[1]! "maketrans() argument 2 must be str"
    let z ← if a[2]! matches .unbound then pure "" else needStr a[2]! "maketrans() argument 3 must be str"
    if lenP x != lenP y then valueError "the first two maketrans arguments must have equal length"
    for (p, q) in (points x).zip (points y) do d ← dictSet d (.int p) (.int q)
    for c in points z do d ← dictSet d (.int c) .none
    mkDict d

-- ============================================================
-- bytes and bytearray
-- ============================================================

def isUp (x : UInt8) : Bool := 65 ≤ x && x ≤ 90
def isLo (x : UInt8) : Bool := 97 ≤ x && x ≤ 122
def isDi (x : UInt8) : Bool := 48 ≤ x && x ≤ 57
def up (x : UInt8) : UInt8 := if isLo x then x - 32 else x
def lo (x : UInt8) : UInt8 := if isUp x then x + 32 else x
def upT : ByteArray := byteTable up
def loT : ByteArray := byteTable lo
def swT : ByteArray := byteTable fun x => if isUp x then lo x else up x
def upSet : ByteArray := byteSet isUp
def loSet : ByteArray := byteSet isLo
def titleB (b : ByteArray) : ByteArray :=
  (b.foldl (fun (o, prev) x => if isUp x || isLo x then (o.push (if prev then lo x else up x), true) else (o.push x, false)) (ByteArray.emptyWithCapacity b.size, false)).1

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
  let rep (k : Nat) : ByteArray := repByte k fill
  if n == 0 then s else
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
    let m (n sig : String) (f : ByteArray → Array Value → M Value) := regS c n sig fun v a => do anew v (← f (← get v) a)
    -- the bytes are read by `f`, once it has converted its arguments: `__index__` and `__buffer__` may change a `bytearray`. For `find`, `index`, `count`,
    -- `startswith` and their like CPython notes the address and the size before: after a change of size it reads memory that it gave back.
    let late (n sig : String) (f : M ByteArray → Array Value → M Value) := regS c n sig fun v a => do anew v (← f (get v) a)
    let conv (n : String) (f : ByteArray → ByteArray) := m n "" fun b _ => do sizeOk b.size 6; wrap (f b)
    conv "upper" (mapBytes · upT)
    conv "lower" (mapBytes · loT)
    conv "swapcase" (mapBytes · swT)
    conv "title" titleB
    conv "capitalize" fun b => mapBytes (b.extract 0 1) upT ++ mapBytes (b.extract 1 b.size) loT
    let test (n : String) (p : UInt8 → Bool) := do
      let t := byteSet p
      m n "" fun b _ => return .bool (b.size > 0 && allClass b t)
    test "isalpha" fun x => isUp x || isLo x
    test "isdigit" isDi
    test "isalnum" fun x => isUp x || isLo x || isDi x
    test "isspace" isW
    m "isascii" "" fun b _ => return .bool (allClass b asciiTable)
    m "islower" "" fun b _ => return .bool (anyClass b loSet && !anyClass b upSet)
    m "isupper" "" fun b _ => return .bool (anyClass b upSet && !anyClass b loSet)
    m "istitle" "" fun b _ => do
      let (ok, some_, _) := b.data.foldl (fun (ok, any, prev) x =>
        if isUp x then (ok && !prev, true, true) else if isLo x then (ok && prev, true, true) else (ok, any, false)) (true, false, false)
      return .bool (ok && some_)
    for (n, right) in [("find", false), ("rfind", true), ("index", false), ("rindex", true)] do
      late n "sub, start=, end=, /" fun s a => do
        let r ← bounds a 1
        let p ← needle a[0]!
        let s ← s
        let i := (clamp r s.size).bind fun (lo, hi) =>
          if hi - lo < p.size then none else
          let t := if lo == 0 && hi == s.size then s else s.extract lo hi
          (if right then rfindBytes t p (t.size - p.size) else findBytes t p 0).map (lo + ·)
        match i with
        | some i => return .int i
        | none => if n == "find" || n == "rfind" then return .int (-1) else valueError "subsection not found"
    late "count" "sub, start=, end=, /" fun s a => do
      let r ← bounds a 1
      let p ← needle a[0]!
      let s ← s
      let some (lo, hi) := clamp r s.size | return .int 0
      if p.size == 0 then return .int (hi - lo + 1)
      return .int (countSub (s.extract lo hi) p 0 0)
    for (n, pre) in [("startswith", true), ("endswith", false)] do
      late n "prefix, start=, end=, /" fun s a => do
        let r ← bounds a 1
        let test (p : ByteArray) : M Bool := do
          let s ← s
          return (clamp r s.size).any fun (lo, hi) => p.size ≤ hi - lo && stands s p (if pre then lo else hi - p.size)
        match a[0]!.prim with
        | .tuple ps =>
          for p in ps do if ← test (← bytesOf p) then return .bool true
          return .bool false
        | _ => match ← bufOf? a[0]! 0 with
          | some p => return .bool (← test (← p.bytes))
          | none => typeError s!"{n} first arg must be bytes or a tuple of bytes, not {← typeName a[0]!}"
    let list (v : Value) (xs : Array ByteArray) : M Value := do mkList (← xs.mapM fun b => do anew v (← wrap b))
    for (n, right) in [("split", false), ("rsplit", true)] do
      regS c n "sep=, maxsplit=" fun v a => do
        let k ← countOpt a[1]!
        if a[0]! matches .unbound || a[0]! matches .none then
          let s ← get v
          piecesOk s none wSet (k := k)
          return ← list v (words s k right)
        let p ← bytesOf a[0]!
        let s ← get v
        if p.size == 0 then valueError "empty separator"
        piecesOk s (some p) .empty (k := k)
        list v (cuts s p k right)
    regS c "splitlines" "keepends=" fun v a => do
      let keep ← optBool a[0]! false
      let s ← get v
      piecesOk s none lineSet (runs := false)
      list v (linesB s keep 0 0 #[])
    for (n, right) in [("partition", false), ("rpartition", true)] do
      regS c n "sep, /" fun v a => do
        let p ← bytesOf a[0]!
        let s ← get v
        if p.size == 0 then valueError "empty separator"
        match cuts s p (some 1) right with
        | #[x, y] => do
          let q ← if ba then wrap p else pure a[0]!
          return .tuple #[← wrap x, q, ← wrap y]
        | _ => do
          -- here an object of a subclass is given back too
          let all ← if let .bytearray r := v.prim then wrap (← cellBytes r) else pure v
          let (x, y) := (← wrap .empty, ← wrap .empty)
          return .tuple (if right then #[x, y, all] else #[all, x, y])
    for (n, l, r) in [("strip", true, true), ("lstrip", true, false), ("rstrip", false, true)] do
      late n "bytes=, /" fun s a => do
        let set : Option ByteArray ← if a[0]! matches .unbound || a[0]! matches .none then pure none else some <$> bytesOf a[0]!
        let t := match set with | none => wSet | some c => usedBytes c
        let s ← s
        let i := if l then skipClass s t 0 else 0
        let e := if r then max i (backClass s t s.size) else s.size
        sizeOk (e - i)
        wrap (cut s i e)
    late "replace" "old, new, count=, /" fun s a => do
      let old ← bytesOf a[0]!
      let new ← bytesOf a[1]!
      let k ← if a[2]! matches .unbound then pure (-1) else ssize a[2]!
      let s ← s
      replaceOk s old new k (if old.size == 0 then 3 else 1)
      wrap (replaceB s old new k)
    regS c "join" "iterable_of_bytes, /" fun v a => do
      -- the separator may not be resized by the iterator or by the items, but it may be changed
      let hold ← bufOf? v
      let xs ← fastOr a[0]! (return "can only join an iterable")
      if let (false, #[x@(.bytes _)]) := (ba, xs) then return x
      sizeOk xs.size 8
      let mut parts := Array.mkEmpty xs.size
      for h : i in [0:xs.size] do
        match ← bytesPlain? xs[i] with
        | some b =>
          parts := parts.push b
          -- an item that is no `bytes` is copied
          memoryLeft
        | none => typeError s!"sequence item {i}: expected a bytes-like object, {← typeName xs[i]} found"
      let s ← get v
      sizeOk (joinedSize s parts)
      let out := joinB s parts
      if hold.any (·.released) then return .none
      wrap out
    for (n, k) in [("ljust", '<'), ("rjust", '>'), ("center", '^')] do
      late n "width, fillbyte=, /" fun s a => do
        let w ← ssize a[0]!
        let f ← match a[1]!.prim with
          | .unbound => pure 32
          | .bytes b => if b.size == 1 then pure (b.get! 0) else typeError s!"{n}(): argument 2 must be a byte string of length 1, not a bytes object of length {b.size}"
          | .bytearray r => do
            let b ← (r.ref ByteArray).get
            if b.size == 1 then pure (b.get! 0) else typeError s!"{n}(): argument 2 must be a byte string of length 1, not a bytearray object of length {b.size}"
          | _ => typeError s!"{n}() argument 2 must be a byte string of length 1, not {← typeName a[1]!}"
        sizeOk w.toNat 5
        wrap (padB (← s) w.toNat f k)
    late "zfill" "width, /" fun s a => do
      let w ← ssize a[0]!
      let s ← s
      let n := w.toNat - s.size
      sizeOk n 5
      if n == 0 then return ← wrap s
      let zeros : ByteArray := repByte n 48
      wrap (if s.size > 0 && (s.get! 0 == 43 || s.get! 0 == 45) then s.extract 0 1 ++ zeros ++ s.extract 1 s.size else zeros ++ s)
    late "removeprefix" "prefix, /" fun s a => do
      let p ← bytesOf a[0]!
      let s ← s
      wrap (if stands s p 0 then cut s p.size s.size else s)
    late "removesuffix" "suffix, /" fun s a => do
      let p ← bytesOf a[0]!
      let s ← s
      wrap (if p.size ≤ s.size && stands s p (s.size - p.size) then cut s 0 (s.size - p.size) else s)
    late "expandtabs" "tabsize=" fun s a => do
      let n := (← if a[0]! matches .unbound then pure 8 else cInt a[0]!).toNat
      let s ← s
      let (size, _) := s.foldl (fun (k, c) ch => if ch == 9 then if n == 0 then (k, c) else (k + (n - c % n), c + (n - c % n)) else (k + 1, if ch == 10 || ch == 13 then 0 else c + 1)) (0, 0)
      if size > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "result too long"
      sizeOk size 3
      wrap (s.foldl (fun (s, c) ch =>
        if ch == 9 then let k := if n == 0 then 0 else n - c % n; (s ++ repByte k 32, c + k)
        else (s.push ch, if ch == 10 || ch == 13 then 0 else c + 1)) (ByteArray.empty, 0)).1
    regS c "decode" "encoding=, errors=" fun v a => do
      let arg (v : Value) (d what : String) : M String := do if v matches .unbound then return d else needStr v s!"decode() argument '{what}' must be str"
      let (enc, errs) := (← arg a[0]! "utf-8" "encoding", ← arg a[1]! "strict" "errors")
      if let .bytearray r := v.prim then
        -- in use while an error handler runs
        let token ← exportOf r
        let s ← decodeB (← cellBytes r) enc errs
        Gc.hold token
        return mkText s
      return mkText (← decodeB (← get v) enc errs)
    late "translate" "table, /, delete=" fun s a => do
      let t ← if a[0]! matches .none then pure none else do
        let t ← bytesOf a[0]!
        if t.size != 256 then valueError "translation table must be 256 characters long"
        pure (some t)
      let del ← if a[1]! matches .unbound then pure ByteArray.empty else bytesOf a[1]!
      let s ← s
      sizeOk s.size 2
      let kept := if del.size == 0 then s else let d := usedBytes del; s.foldl (fun o x => if d.get! x.toNat == 1 then o else o.push x) (ByteArray.emptyWithCapacity s.size)
      let r := match t with | some t => mapBytes kept t | none => kept
      wrap (if r == s then s else r)
    regSStatic c "maketrans" "frm, to, /" fun a => do
      let x ← bytesOf a[0]!
      let y ← bytesOf a[1]!
      if x.size != y.size then valueError "maketrans arguments must have same length"
      let t : Array UInt8 := (Array.range 256).map (·.toUInt8)
      return .bytes ⟨(x.data.zip y.data).foldl (fun t (p, q) => t.set! p.toNat q) t⟩
    regSClass c "fromhex" "string, /" fun cls a => do
      let some s := a[0]!.prim.text? | typeError s!"fromhex() argument must be str, not {← typeName a[0]!}"
      let b ← wrap (← unhex s)
      if isCls cls c then return b else call cls #[b]
  -- changes in place
  let ref (v : Value) : M (Cell ByteArray) := do
    match v.prim with
    | .bytearray r => return r.ref ByteArray
    | _ => typeError s!"descriptor requires a 'bytearray' object but received a '{← typeName v}'"
  let free (v : Value) : M Unit := do if let .bytearray r := v.prim then noExports r
  let m (n sig : String) (f : Value → Cell ByteArray → Array Value → M Value) := regS bytearrayT n sig fun v a => do f v (← ref v) a
  m "__iadd__" "value, /" fun v r a => do
    let some x ← bytesPlain? a[0]! | typeError s!"can't concat {← typeName a[0]!} to {← typeName v}"
    if x.size != 0 then free v; cellRoom r.ref x.size
    r.modify (· ++ x)
    return v
  m "__imul__" "value, /" fun v r a => do
    let n ← asSsize a[0]!
    let size := (← r.get).size
    sizeOk (size * n.toNat)
    if size * n.toNat == size then return v
    free v
    r.modify (repBytes · n)
    return v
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
        let it ← iterOr a[0]! (return s!"can't extend bytearray with {← typeName a[0]!}")
        if a[0]! matches .range .. then if (← lengthHint a[0]! 32) > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "cannot fit 'int' into an index-sized integer"
        discard <| askLength a[0]!
        let xs ← drain it
        sizeOk xs.size 10
        pure ⟨← xs.mapM byteOf⟩
    if xs.size > 0 then
      cellRoom r.ref xs.size
      free v
      r.modify (· ++ xs)
    return .none
  m "__alloc__" "" fun v _ _ => return .int (← allocOf v)
  m "clear" "" fun v r _ => do
    free v
    r.set .empty
    return .none
  m "copy" "" fun v _ _ => do return .bytearray (← mkU (← bytesOf v.prim))
  m "reverse" "" fun _ r _ => do
    let b ← r.get
    putAll r (pickBytes b (b.size - 1) (-1) b.size)
    return .none
  m "pop" "index=, /" fun v r a => do
    let i ← if a[0]! matches .unbound then pure (-1) else ssize a[0]!
    let b ← r.get
    if b.size == 0 then indexError "pop from empty bytearray"
    let i := if i < 0 then i + b.size else i
    if i < 0 || i ≥ b.size then indexError "pop index out of range"
    free v
    let i := i.toNat
    let x := b.get! i
    if i + 1 == b.size then r.modify dropByte else r.set (b.extract 0 i ++ b.extract (i + 1) b.size)
    return .int x.toNat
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
  for c in [bytesT, bytearrayT, mviewT] do
    regS c "hex" "sep=, bytes_per_sep=" fun v a => do
      let k ← if a[1]! matches .unbound then pure 1 else cInt a[1]!
      let b ← match v.prim with
        | .mview _ => pure ((← bytesAny? v).getD .empty)
        | _ => bytesOf v
      sizeOk b.size (if a[0]! matches .unbound then 2 else 12)
      if a[0]! matches .unbound then return mkText (hexStr b)
      if (← pyLen a[0]!) != 1 then valueError "sep must be length 1."
      let sep ← match a[0]!.prim with
        | .str s | .wide s => do
          if s.length != 1 then valueError "sep must be length 1."
          if s.front.toNat > 127 then valueError "sep must be ASCII."
          pure s
        | .bytes s => do
          if s.size != 1 then valueError "sep must be length 1."
          if s.get! 0 > 127 then valueError "sep must be ASCII."
          pure (latin1 s)
        | _ => typeError "sep must be str or bytes."
      if k == 0 then return mkText (hexStr b)
      let n := k.natAbs
      let first := if k > 0 && b.size % n != 0 then b.size % n else n
      let mut out := ""
      for h : i in [0:b.size] do
        if i > 0 && (i + n - first) % n == 0 then out := out ++ sep
        out := out ++ hexPad (b.get! i).toNat 2
      return mkText out

initialize
  initStr
  initBytes

end LeanPython.VM.Strings
