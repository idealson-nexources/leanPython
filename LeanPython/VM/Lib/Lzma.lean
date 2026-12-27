/- `_lzma`: the containers and the classes. -/
import LeanPython.VM.Mod
import LeanPython.VM.Memview
import LeanPython.VM.Lzma
import LeanPython.VM.Hash
set_option autoImplicit false

namespace LeanPython.VM.LzmaMod
open Lzma

initialize errorT : Value ← mkExcClass "LZMAError" "_lzma" (excT "Exception")
def lzErr {α : Type} (msg : String) : M α := do throw (← call errorT #[mkText msg])

inductive Err where | format | options | data | memory | internal deriving BEq, Inhabited
def Err.msg : Err → String
  | .format => "Input format not supported by decoder"
  | .options => "Invalid or unsupported options"
  | .data => "Corrupt input data"
  | .memory => "Memory usage limit exceeded"
  | .internal => "Internal error"

-- ============================================================
-- Checks
-- ============================================================

def crc64Tab : Array UInt64 := (Array.range 256).map fun (n : Nat) =>
  (List.range 8).foldl (fun (c : UInt64) _ => if c &&& 1 != 0 then (c >>> 1) ^^^ 0xC96C5795D7870F42 else c >>> 1) (UInt64.ofNat n)
structure Check where
  id : Nat
  c32 : UInt32 := 0
  c64 : UInt64 := 0xFFFFFFFFFFFFFFFF
  /-- Everything, for SHA-256. -/
  sha : Hash.Ctx := (Hash.init? "sha256").getD default
  deriving Inhabited
def checkSize (id : Nat) : Nat := #[0, 4, 4, 4, 8, 8, 8, 16, 16, 16, 32, 32, 32, 64, 64, 64][id]!
def Check.add (c : Check) (b : ByteArray) : Check :=
  match c.id with
  | 1 => { c with c32 := Zlib.crc32 b c.c32 }
  | 4 => { c with c64 := b.foldl (fun (x : UInt64) y => crc64Tab[((x ^^^ y.toUInt64) &&& 0xFF).toNat]! ^^^ (x >>> 8)) c.c64 }
  | 10 => { c with sha := c.sha.update b }
  | _ => c
def le (n v : Nat) : ByteArray := ⟨(Array.range n).map fun i => (v >>> (8 * i)).toUInt8⟩
/-- The value, or nothing for a check that is not known. -/
def Check.value (c : Check) : Option ByteArray :=
  match c.id with
  | 0 => some .empty
  | 1 => some (le 4 c.c32.toNat)
  | 4 => some (le 8 (c.c64 ^^^ 0xFFFFFFFFFFFFFFFF).toNat)
  | 10 => some c.sha.digest
  | _ => none

partial def vli (v : Nat) (b : ByteArray := .empty) : ByteArray := if v < 128 then b.push v.toUInt8 else vli (v / 128) (b.push (v % 128 + 128).toUInt8)
/-- `none` if the input ends, an error if the number is not well formed. -/
partial def getVli (b : ByteArray) (pos stop : Nat) (k acc : Nat := 0) : Except Bool (Nat × Nat) :=
  if pos ≥ stop then .error true else
    let x := b[pos]!.toNat
    let acc := acc + ((x &&& 127) <<< (7 * k))
    if x == 0 && k > 0 then .error false
    else if x < 128 then .ok (acc, pos + 1)
    else if k ≥ 8 then .error false else getVli b (pos + 1) stop (k + 1) acc

-- ============================================================
-- Filter chains
-- ============================================================

inductive Spec where
  | one (o : Opts)
  | two (o : Opts)
  | delta (dist : Nat)
  | branch (k : Kind) (start : Nat)
  deriving Inhabited

def branchIds : List (Nat × Kind × Nat) := [(4, .x86, 1), (5, .powerpc, 4), (6, .ia64, 16), (7, .arm, 4), (8, .armthumb, 2), (9, .sparc, 4)]
def lzma1 : Nat := 0x4000000000000001

/-- A chain that ends with LZMA, checked: the filters before it, and its options. -/
def chainOf (l : Array Spec) (encode one two : Bool) : Option (Array Filter × Opts × Bool) := do
  let mut fs := #[]
  for i in [0 : l.size] do
    match l[i]! with
    | .one o => if i + 1 == l.size && one then return (fs, ← ok o, false) else none
    | .two o => if i + 1 == l.size && two then return (fs, ← ok o, true) else none
    | .delta d => if d < 1 || d > 256 then none else fs := fs.push { kind := .delta, dist := d, encode }
    | .branch k s =>
      let align := ((branchIds.find? (·.2.1 == k)).map (·.2.2)).getD 1
      if s % align != 0 then none else fs := fs.push { kind := k, now := s.toUInt32, encode }
  none
where ok (o : Opts) : Option Opts :=
  if o.lc + o.lp > 4 || o.pb > 4 then none
  else if encode && (o.nice < 2 || o.nice > 273 || o.mode < 1 || o.mode > 2 || !([3, 4, 0x12, 0x13, 0x14].contains o.mf)
    || o.dict < 4096 || o.dict > 0x60000000) then none
  else some o

def u64 (v : Value) : M Nat := do
  let n ← index v
  if n < 0 then raise "OverflowError" "can't convert negative int to unsigned"
  if n ≥ 2 ^ 64 then raise "OverflowError" "int too big to convert"
  return n.toNat
def u32 (v : Value) (ty : String := "uint32_t") : M Nat := do
  let n ← u64 v
  if n ≥ 2 ^ 32 then raise "OverflowError" s!"Value too large for {ty} type"
  return n

def parseSpec (spec : Value) : M (Nat × Spec) := do
  if !(spec matches .dict ..) then
    let some _ ← special spec "__getitem__" | bad
  let item (k : String) : M (Option Value) := do
    try return some (← getitem spec (mkText k)) catch e => if ← isExc e "KeyError" then return none else throw e
  let some id ← item "id" | valueError "Filter specifier must have an \"id\" entry"
  let id ← u64 id
  let only (names : List String) (what : String) : M Unit := do
    for k in ← toArr (← callMeth spec "keys" #[]) do
      match k with
      | .str s | .wide s => if !names.contains s then wrong what
      | _ => wrong what
  if id == lzma1 || id == 0x21 then
    let p ← match ← item "preset" with | some v => u32 v | none => pure 6
    let some o := preset p | lzErr s!"Invalid compression preset: {p}"
    only ["id", "preset", "dict_size", "lc", "lp", "pb", "mode", "nice_len", "mf", "depth"] "LZMA"
    let get (k : String) (d : Nat) (ty : String := "uint32_t") : M Nat := do
      match ← item k with
      | some v => try u32 v ty catch _ => wrong "LZMA"
      | none => return d
    let o : Opts := { dict := ← get "dict_size" o.dict, lc := ← get "lc" o.lc, lp := ← get "lp" o.lp, pb := ← get "pb" o.pb, mode := ← get "mode" o.mode "lzma_mode"
                      nice := ← get "nice_len" o.nice, mf := ← get "mf" o.mf "lzma_match_finder", depth := ← get "depth" o.depth }
    return (id, if id == 0x21 then .two o else .one o)
  else if id == 3 then
    only ["id", "dist"] "delta"
    return (id, .delta (← match ← item "dist" with | some v => (do try u32 v catch _ => wrong "delta") | none => pure 1))
  else if let some (_, k, _) := branchIds.find? (·.1 == id) then
    only ["id", "start_offset"] "BCJ"
    return (id, .branch k (← match ← item "start_offset" with | some v => (do try u32 v catch _ => wrong "BCJ") | none => pure 0))
  else valueError s!"Invalid filter ID: {id}"
where
  bad {α : Type} : M α := typeError "Filter specifier must be a dict or dict-like object"
  wrong {α : Type} (what : String) : M α := valueError s!"Invalid filter specifier for {what} filter"

def parseChain (v : Value) : M (Array Spec) := do
  if ← isInstance v dictT then typeError s!"{← typeName v} is not a sequence"
  let n ← pyLen v
  if n > 4 then valueError "Too many filters - liblzma supports a maximum of 4"
  let mut r := #[]
  for i in [0:n] do r := r.push (← parseSpec (← getitem v (.int i))).2
  return r

def dictByte (n : Nat) : Nat := ((List.range 41).find? fun b => dictOf b ≥ n).getD 40

/-- Identifier and properties, as in a block header. -/
def props (s : Spec) : Option (Nat × ByteArray) :=
  match s with
  | .one o => if o.lc + o.lp > 4 || o.pb > 4 then none else some (lzma1, (ByteArray.empty.push o.propsByte) ++ le 4 o.dict)
  | .two o => some (0x21, ByteArray.empty.push (dictByte (max o.dict 4096)).toUInt8)
  | .delta d => if d < 1 || d > 256 then none else some (3, ByteArray.empty.push (d - 1).toUInt8)
  | .branch k s => some (((branchIds.find? (·.2.1 == k)).map (·.1)).getD 0, if s == 0 then .empty else le 4 s)
def leNat (b : ByteArray) (p n : Nat) : Nat := (List.range n).foldl (fun a i => a + (b[p + i]!.toNat <<< (8 * i))) 0
def ofProps (id : Nat) (b : ByteArray) : Option Spec := do
  if id == lzma1 then
    if b.size != 5 then none
    let o ← ({} : Opts).setProps b[0]!.toNat
    return .one { o with dict := leNat b 1 4 }
  else if id == 0x21 then if b.size != 1 || b[0]! > 40 then none else return .two { dict := dictOf b[0]!.toNat }
  else if id == 3 then if b.size != 1 then none else return .delta (b[0]!.toNat + 1)
  else
    let (_, k, _) ← branchIds.find? (·.1 == id)
    if b.size == 0 then return .branch k 0 else if b.size != 4 then none else return .branch k (leNat b 0 4)

-- ============================================================
-- Decompressor
-- ============================================================

inductive Ph where
  | auto | xz | alone | block | data | blockEnd | index | footer | raw | done
  deriving Inhabited, BEq

structure D where
  ph : Ph
  buf : ByteArray := .empty
  pos : Nat := 0
  /-- Bytes of input dropped from `buf`. -/
  gone : Nat := 0
  strict : Bool := false
  limit : Nat := 2 ^ 64 - 1
  lz : Lz := default
  filters : Array Filter := #[]
  flushed : Bool := false
  check : Check := { id := 0 }
  shown : Nat := 16
  /-- Block: size of the header, start of the data (from the start of the input), sizes given, size so far. -/
  header : Nat := 0
  from_ : Nat := 0
  comp : Option Nat := none
  unc : Option Nat := none
  size : Nat := 0
  records : Array (Nat × Nat) := #[]
  indexStart : Nat := 0
  ready : ByteArray := .empty
  readyPos : Nat := 0
  eof : Bool := false
  needsInput : Bool := true
  unused : ByteArray := .empty
  broken : Bool := false
  deriving Inhabited

inductive Next where | go | input | room | done | err (e : Err)
  deriving Inhabited

def pad4 (n : Nat) : Nat := (4 - n % 4) % 4

def D.step (d : D) (want : Nat) : D × Next := Id.run do
  let b := d.buf
  let p := d.pos
  let here := d.gone + p
  let get (n : Nat) : Bool := p + n ≤ b.size
  match d.ph with
  | .done => return (d, .done)
  | .auto => if b.size ≤ p then return (d, .input) else return ({ d with ph := if b[p]! == 0xFD then .xz else .alone, strict := true }, .go)
  | .xz =>
    let magic := #[0xFD, 0x37, 0x7A, 0x58, 0x5A, 0]
    for i in [0 : min 6 (b.size - p)] do if b[p + i]!.toNat != magic[i]! then return (d, .err .format)
    if !get 12 then return (d, .input)
    if leNat b (p + 8) 4 != (Zlib.crc32 (b.extract (p + 6) (p + 8)) 0).toNat then return (d, .err .data)
    if b[p + 6]! != 0 || b[p + 7]! > 15 then return (d, .err .options)
    let id := b[p + 7]!.toNat
    return ({ d with pos := p + 12, ph := .block, check := { id }, shown := id }, .go)
  | .alone =>
    if !get 13 then
      if get 1 && (Opts.setProps {} b[p]!.toNat).isNone then return (d, .err .format)
      return (d, .input)
    let some o := Opts.setProps {} b[p]!.toNat | return (d, .err .format)
    let dict := leNat b (p + 1) 4
    let size := leNat b (p + 5) 8
    let known := size != 2 ^ 64 - 1
    if d.strict then
      let k := Nat.log2 (max dict 1)
      if dict != 0xFFFFFFFF && dict != 1 <<< k && (k == 0 || dict != 3 <<< (k - 1)) then return (d, .err .format)
      if known && size ≥ 2 ^ 38 then return (d, .err .format)
    if dict + 65536 > d.limit then return (d, .err .memory)
    let o := { o with dict }
    return ({ d with pos := p + 13, ph := .raw, shown := 0, lz := ({ o, most := if known then some size else none } : Lz).fresh }, .go)
  | .block =>
    if !get 1 then return (d, .input)
    if b[p]! == 0 then return ({ d with ph := .index, indexStart := here }, .go)
    let n := (b[p]!.toNat + 1) * 4
    if !get n then return (d, .input)
    if leNat b (p + n - 4) 4 != (Zlib.crc32 (b.extract p (p + n - 4)) 0).toNat then return (d, .err .data)
    let stop := p + n - 4
    let fl := b[p + 1]!
    if fl &&& 0x3C != 0 then return (d, .err .options)
    let mut q := p + 2
    let mut comp := none
    let mut unc := none
    if fl &&& 0x40 != 0 then
      let .ok (v, q') := getVli b q stop | return (d, .err .data)
      if v == 0 then return (d, .err .data)
      comp := some v
      q := q'
    if fl &&& 0x80 != 0 then
      let .ok (v, q') := getVli b q stop | return (d, .err .data)
      unc := some v
      q := q'
    let mut specs := #[]
    for _ in [0 : (fl &&& 3).toNat + 1] do
      let .ok (id, q1) := getVli b q stop | return (d, .err .data)
      if id ≥ 2 ^ 62 then return (d, .err .data)
      let .ok (k, q2) := getVli b q1 stop | return (d, .err .data)
      if q2 + k > stop then return (d, .err .data)
      let some s := ofProps id (b.extract q2 (q2 + k)) | return (d, .err .options)
      specs := specs.push s
      q := q2 + k
    for i in [q:stop] do if b[i]! != 0 then return (d, .err .options)
    let some (fs, o, _) := chainOf specs false false true | return (d, .err .options)
    if o.dict + 65536 > d.limit then return (d, .err .memory)
    return ({ d with pos := p + n, ph := .data, header := n, from_ := here + n, comp, unc, size := 0, filters := fs.reverse, flushed := false
                     lz := { two := true, o := o, phase := .control }, check := { id := d.check.id } }, .go)
  | .raw | .data =>
    let raw := d.ph == .raw
    let lz := d.lz
    let d := { d with lz := default }
    let past := lz.start
    let _ := past
    let old := lz.phase
    let _ := old
    let (lz, pos, st) := lz.run b p want
    let (new, lz) := lz.take
    let last := st == .finished
    let fs := d.filters
    let (new, fs) := if fs.isEmpty then (new, fs) else filterAll fs new last
    let ready := if d.readyPos == d.ready.size then new else d.ready.extract d.readyPos d.ready.size ++ new
    let d := { d with lz, pos, filters := fs, ready, readyPos := 0, size := d.size + new.size, check := if raw then d.check else d.check.add new }
    let used := d.gone + pos - d.from_
    if !raw && ((d.comp.any (used > ·)) || d.unc.any (d.size > ·)) then return (d, .err .data)
    match st with
    | .bad => return (d, .err .data)
    | .input => return (d, .input)
    | .room => return (d, .room)
    | .finished =>
      if raw then return ({ d with ph := .done }, .go)
      if d.comp.any (· != used) || d.unc.any (· != d.size) then return (d, .err .data)
      return ({ d with ph := .blockEnd, comp := some used }, .go)
  | .blockEnd =>
    let used := d.comp.getD 0
    let z := pad4 used
    let k := checkSize d.check.id
    if !get (z + k) then return (d, .input)
    for i in [0:z] do if b[p + i]! != 0 then return (d, .err .data)
    if let some v := d.check.value then if v != b.extract (p + z) (p + z + k) then return (d, .err .data)
    return ({ d with pos := p + z + k, ph := .block, records := d.records.push (d.header + used + k, d.size) }, .go)
  | .index =>
    let bad (atEnd : Bool) : D × Next := if atEnd then (d, .input) else (d, .err .data)
    match getVli b (p + 1) b.size with
    | .error e => return bad e
    | .ok (n, q) =>
      if n != d.records.size then return (d, .err .data)
      let mut q := q
      for r in d.records do
        match getVli b q b.size with
        | .error e => return bad e
        | .ok (x, q1) => match getVli b q1 b.size with
          | .error e => return bad e
          | .ok (y, q2) =>
            if (x, y) != r then return (d, .err .data)
            q := q2
      let z := pad4 (q - p)
      if q + z + 4 > b.size then return (d, .input)
      for i in [0:z] do if b[q + i]! != 0 then return (d, .err .data)
      if leNat b (q + z) 4 != (Zlib.crc32 (b.extract p (q + z)) 0).toNat then return (d, .err .data)
      return ({ d with pos := q + z + 4, ph := .footer, from_ := q + z + 4 - p }, .go)
  | .footer =>
    if !get 12 then return (d, .input)
    if b[p + 10]! != 0x59 || b[p + 11]! != 0x5A then return (d, .err .data)
    if leNat b p 4 != (Zlib.crc32 (b.extract (p + 4) (p + 10)) 0).toNat then return (d, .err .data)
    if b[p + 8]! != 0 || b[p + 9]!.toNat != d.check.id || (leNat b (p + 4) 4 + 1) * 4 != d.from_ then return (d, .err .data)
    return ({ d with pos := p + 12, ph := .done }, .done)

/-- Until `want` bytes are ready, or the input or the stream ends. -/
partial def D.go (d : D) (want : Nat) : D × Next :=
  let n := d.ready.size - d.readyPos
  if n ≥ want && !(d.ph == .done) then (d, .room) else
    match d.step (want - n) with
    | (d, .go) => d.go want
    -- enough for the coder, though a filter may have kept some of it
    | (d, .room) => d.go want
    | r => r

-- ============================================================
-- Compressor
-- ============================================================

structure C where
  fmt : Nat
  e : Enc
  two : Two := {}
  specs : Array Spec := #[]
  filters : Array Filter := #[]
  check : Check := { id := 0 }
  started : Bool := false
  inBlock : Bool := false
  header : Nat := 0
  comp : Nat := 0
  unc : Nat := 0
  flushed : Bool := false
  deriving Inhabited

def aloneDict (d : Nat) : Nat :=
  let x := d - 1
  let x := x ||| (x >>> 2)
  let x := x ||| (x >>> 3)
  let x := x ||| (x >>> 4)
  let x := x ||| (x >>> 8)
  let x := x ||| (x >>> 16)
  min (x + 1) 0xFFFFFFFF

def streamFlags (c : C) : ByteArray := ⟨#[0, c.check.id.toUInt8]⟩

/-- Compresses what was given, all of it if `last`. -/
def C.run (c : C) (data : ByteArray) (last : Bool) : C × ByteArray := Id.run do
  let mut c := c
  let mut out := ByteArray.empty
  if !c.started then
    c := { c with started := true }
    if c.fmt == 1 then
      let f := streamFlags c
      out := ⟨#[0xFD, 0x37, 0x7A, 0x58, 0x5A, 0]⟩ ++ f ++ le 4 (Zlib.crc32 f 0).toNat
    else if c.fmt == 2 then
      out := (ByteArray.empty.push c.e.o.propsByte) ++ le 4 (aloneDict c.e.o.dict) ++ ⟨Array.replicate 8 0xFF⟩
  if c.fmt == 1 && !data.isEmpty && !c.inBlock then
    let mut h := ByteArray.empty.push (c.specs.size - 1).toUInt8
    for s in c.specs do
      let (id, p) := (props s).getD (0, .empty)
      h := h ++ vli id ++ vli p.size ++ p
    let size := (h.size + 1 + 4 + 3) / 4 * 4
    h := (ByteArray.empty.push (size / 4 - 1).toUInt8) ++ h
    h := h ++ ⟨Array.replicate (size - 4 - h.size) 0⟩
    out := out ++ h ++ le 4 (Zlib.crc32 h 0).toNat
    c := { c with inBlock := true, header := size }
  let fs := c.filters
  let check := if c.fmt == 1 then c.check.add data else c.check
  let n := data.size
  let (data, fs) := if fs.isEmpty then (data, fs) else filterAll fs data last
  let e := c.e
  c := { c with e := default, filters := fs, check, unc := c.unc + n }
  let e := e.feed data
  if c.two.dict && !(c.specs.back? matches some (.two _)) then
    let (e, o) := stream e last
    return ({ c with e }, out ++ o)
  if c.fmt == 1 && !c.inBlock then
    if last then out := out ++ index c else c := { c with e }
    return (c, out)
  let e := if last || e.left ≥ 0x200000 + look then e.tables else e
  let (e, two, body) := chunks e c.two .empty last
  let body := if last then body.push 0 else body
  out := out ++ body
  c := { c with e, two, comp := c.comp + body.size }
  if last && c.fmt == 1 then
    out := out ++ ⟨Array.replicate (pad4 c.comp) 0⟩ ++ (c.check.value.getD .empty) ++ index c
  return (c, out)
where index (c : C) : ByteArray :=
  let i := if c.inBlock then (ByteArray.empty.push 0 |>.push 1) ++ vli (c.header + c.comp + checkSize c.check.id) ++ vli c.unc else ByteArray.empty.push 0 |>.push 0
  let i := i ++ ⟨Array.replicate (pad4 i.size) 0⟩
  let i := i ++ le 4 (Zlib.crc32 i 0).toNat
  let f := le 4 (i.size / 4 - 1) ++ streamFlags c
  i ++ le 4 (Zlib.crc32 f 0).toNat ++ f ++ ⟨#[0x59, 0x5A]⟩

initialize do
  let cT ← mkCls "_lzma" "LZMACompressor" (final := true)
  let dT ← mkCls "_lzma" "LZMADecompressor" (final := true)
  let buf (v : Value) : M ByteArray := do (← needBuf v).bytes
  let optC (v : Value) (d : Int) : M Int := if v matches .unbound then return d else cInt v
  regNew cT "format=1, check=-1, preset=None, filters=None" fun cls a => do
    let fmt ← optC a[0]! 1
    let check ← optC a[1]! (-1)
    let absent (v : Value) : Bool := v matches .unbound || v matches .none
    if fmt != 1 && check != -1 && check != 0 then valueError "Integrity checks are only supported by FORMAT_XZ"
    if !absent a[2]! && !absent a[3]! then valueError "Cannot specify both preset and filter chain"
    let p ← if absent a[2]! then pure 6 else u32 a[2]!
    let easy (two : Bool) : M (Array Spec) := do
      match preset p with
      | some o => return #[if two then .two o else .one o]
      | none => if two then lzErr Err.options.msg else lzErr s!"Invalid compression preset: {p}"
    let make (fmt : Nat) (specs : Array Spec) (id : Nat) : M Value := do
      if specs.isEmpty then lzErr Err.internal.msg
      let some (fs, o, _) := chainOf specs true (fmt != 1) (fmt != 2) | lzErr Err.options.msg
      mkInst cls ({ fmt, specs, filters := fs, e := { o := { o with nice := max o.nice (o.mf % 16) }, re := { probs := o.probs } }, check := { id } } : C)
    match fmt with
    | 1 =>
      let specs ← if absent a[3]! then easy true else parseChain a[3]!
      let id := if check == -1 then 4 else check
      if id < 0 || id > 15 then lzErr "Internal error"
      if !([0, 1, 4, 10].contains id) then lzErr "Unsupported integrity check"
      make 1 specs id.toNat
    | 2 =>
      let specs ← if absent a[3]! then easy false else parseChain a[3]!
      if !(specs matches #[.one _]) then valueError "Invalid filter chain for FORMAT_ALONE - must be a single LZMA1 filter"
      make 2 specs 0
    | 3 =>
      if absent a[3]! then valueError "Must specify filters for FORMAT_RAW"
      make 3 (← parseChain a[3]!) 0
    | _ => valueError s!"Invalid container format: {fmt}"
  let run (c : Cell C) (b : ByteArray) (last : Bool) : BaseIO Value := do
    let (s, out) := (← c.modifyGet fun s => (s, default)).run b last
    c.set { s with flushed := last }
    return .bytes out
  regS cT "compress" "data, /" fun v a => do
    let b ← buf a[0]!
    let c ← payload C v
    if (← c.get).flushed then valueError "Compressor has been flushed"
    run c b false
  regS cT "flush" "" fun v _ => do
    let c ← payload C v
    if (← c.get).flushed then valueError "Repeated call to flush()"
    run c .empty true
  regNew dT "format=0, memlimit=None, filters=None" fun cls a => do
    let fmt ← optC a[0]! 0
    let absent (v : Value) : Bool := v matches .unbound || v matches .none
    if !absent a[1]! && fmt == 3 then valueError "Cannot specify memory limit with FORMAT_RAW"
    let limit ← if absent a[1]! then pure (2 ^ 64 - 1) else u64 a[1]!
    if fmt == 3 && absent a[2]! then valueError "Must specify filters for FORMAT_RAW"
    if fmt != 3 && !absent a[2]! then valueError "Cannot specify filters except with FORMAT_RAW"
    let d : D ← match fmt with
      | 0 => pure { ph := .auto, limit }
      | 1 => pure { ph := .xz, limit }
      | 2 => pure { ph := .alone, limit, shown := 0 }
      | 3 => do
        let specs ← parseChain a[2]!
        if specs.isEmpty then lzErr Err.internal.msg
        let some (fs, o, two) := chainOf specs false true true | lzErr Err.options.msg
        pure { ph := .raw, shown := 0, filters := fs.reverse, lz := if two then { two := true, o, phase := .control } else ({ o } : Lz).fresh }
      | _ => valueError s!"Invalid container format: {fmt}"
    mkInst cls d
  regS dT "decompress" "data, max_length=-1" fun v a => do
    let b ← buf a[0]!
    let max ← if a[1]! matches .unbound then pure (-1) else ssize a[1]!
    let c ← payload D v
    if (← c.get).eof then raise "EOFError" "Already at end of stream"
    if (← c.get).broken then lzErr Err.internal.msg
    let d ← c.modifyGet fun s => (s, default)
    let k := d.pos
    let d := { d with buf := if d.buf.isEmpty then b else (if k == 0 then d.buf else d.buf.extract k d.buf.size) ++ b, pos := 0, gone := d.gone + k
                      lz := { d.lz with cend := d.lz.cend - k } }
    let want := if max < 0 then 2 ^ 62 else max.toNat
    let (d, st) := d.go want
    if let .err e := st then
      c.set { ph := .done, broken := true, needsInput := false }
      lzErr e.msg
    let have_ := d.ready.size - d.readyPos
    let n := min have_ want
    let out := if n == d.ready.size then d.ready else d.ready.extract d.readyPos (d.readyPos + n)
    let d := if n == have_ then { d with ready := .empty, readyPos := 0 } else { d with readyPos := d.readyPos + n }
    if st matches .done && n == have_ then c.set { d with eof := true, needsInput := false, unused := d.buf.extract d.pos d.buf.size, buf := .empty, pos := 0, lz := default }
    else c.set { d with needsInput := n < want }
    return .bytes out
  regGet dT "check" (fun v => return .int (← (← payload D v).get).shown) (member := true)
  regGet dT "unused_data" (fun v => return .bytes (← (← payload D v).get).unused) (member := true)
  regGet dT "eof" (fun v => return .bool (← (← payload D v).get).eof) (member := true)
  regGet dT "needs_input" (fun v => return .bool (← (← payload D v).get).needsInput) (member := true)
  let ints : List (String × Nat) := [("FORMAT_AUTO", 0), ("FORMAT_XZ", 1), ("FORMAT_ALONE", 2), ("FORMAT_RAW", 3), ("CHECK_NONE", 0), ("CHECK_CRC32", 1),
    ("CHECK_CRC64", 4), ("CHECK_SHA256", 10), ("CHECK_ID_MAX", 15), ("CHECK_UNKNOWN", 16), ("FILTER_LZMA1", lzma1), ("FILTER_LZMA2", 0x21),
    ("FILTER_DELTA", 3), ("FILTER_X86", 4), ("FILTER_IA64", 6), ("FILTER_ARM", 7), ("FILTER_ARMTHUMB", 8), ("FILTER_SPARC", 9), ("FILTER_POWERPC", 5),
    ("MF_HC3", 3), ("MF_HC4", 4), ("MF_BT2", 0x12), ("MF_BT3", 0x13), ("MF_BT4", 0x14), ("MODE_FAST", 1), ("MODE_NORMAL", 2), ("PRESET_DEFAULT", 6),
    ("PRESET_EXTREME", 2147483648)]
  defMod "_lzma" do return ints.map (fun (n, v) => (n, Value.int v)) ++ [("LZMAError", errorT), ("LZMACompressor", cT), ("LZMADecompressor", dT),
    ← fnS "_lzma" "is_check_supported" "check_id, /" fun a => do return .bool ([0, 1, 4, 10].contains (← cInt a[0]!)),
    ← fnS "_lzma" "_encode_filter_properties" "filter, /" fun a => do
      match props (← parseSpec a[0]!).2 with
      | some (_, b) => return .bytes b
      | none => lzErr Err.internal.msg,
    ← fnS "_lzma" "_decode_filter_properties" "filter_id, encoded_props, /" fun a => do
      let id ← u64 a[0]!
      let b ← buf a[1]!
      let some s := ofProps id b | lzErr Err.options.msg
      let f : List (String × Nat) := match s with
        | .one o => [("lc", o.lc), ("lp", o.lp), ("pb", o.pb), ("dict_size", o.dict)]
        | .two o => [("dict_size", o.dict)]
        | .delta d => [("dist", d)]
        | .branch _ s => if s == 0 then [] else [("start_offset", s)]
      mkDict (Dict.ofStrs ((("id", Value.int id) :: f.map fun (n, v) => (n, Value.int v))))]

end LeanPython.VM.LzmaMod
