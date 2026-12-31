/- `_pickle`: pickling and unpickling, after CPython's `_pickle.c`, and `PickleBuffer`. -/
import LeanPython.VM.Mod
import LeanPython.VM.Buffer
import LeanPython.VM.Memview
import LeanPython.VM.Codec
import LeanPython.VM.Lib.Sys
set_option autoImplicit false

namespace LeanPython.VM.PickleMod

/-- What the module takes from others when it is imported. -/
structure Env where
  pickling : Value := .none
  unpickling : Value := .none
  base : Value := .none
  dispatch : Value := .none
  extReg : Value := .none
  extCache : Value := .none
  invReg : Value := .none
  names23 : Value := .none
  imports23 : Value := .none
  names32 : Value := .none
  imports32 : Value := .none
  encode : Value := .none
  getattr : Value := .none
  partial_ : Value := .none
  deriving Nonempty
initialize envC : Cell Env ← mkCell {}

def pErr {α : Type} (m : String) : M α := do throw (← call (← envC.get).pickling #[mkText m])
def uErr {α : Type} (m : String) : M α := do throw (← call (← envC.get).unpickling #[mkText m])

-- ============================================================
-- PickleBuffer
-- ============================================================

initialize bufT : Value ← mkCls "pickle" "PickleBuffer" (weak := true) (final := true)
/-- The object exporting the buffer; `unbound` once released. -/
structure PBuf where
  obj : Value
  view : Option MView
  deriving Nonempty
def pbuf (v : Value) : M (Value × MView) := do
  match ← (← payload PBuf v).get with
  | { obj, view := some m } => return (obj, m)
  | _ => valueError "operation forbidden on released PickleBuffer object"
/-- The same memory as plain bytes. -/
def rawView (m : MView) : MView := { m with format := "B", item := 1, shape := #[m.nbytes], strides := #[1], hash := none, guard := none }

-- ============================================================
-- Pickler
-- ============================================================

initialize picklerT : Value ← mkCls "_pickle" "Pickler"
initialize unpicklerT : Value ← mkCls "_pickle" "Unpickler"
initialize pMemoT : Value ← mkCls "_pickle" "PicklerMemoProxy"
initialize uMemoT : Value ← mkCls "_pickle" "UnpicklerMemoProxy"

/-- `unbound` stands for what is absent. -/
structure Pk where
  out : Cell ByteArray
  /-- Start of the current frame. -/
  frame : Cell (Option Nat)
  framing : Cell Bool
  memo : Cell (Std.HashMap Nat (Nat × Value))
  /-- `persistent_id`, and whether it takes the pickler as first argument. -/
  pers : Cell (Value × Bool)
  table : Cell Value
  override : Cell Value
  write : Cell Value
  callback : Cell Value
  proto : Cell Nat
  bin : Cell Int
  fast : Cell Int
  fix : Cell Bool
  nesting : Cell Int
  fastMemo : Cell (Std.HashSet Nat)
  /-- Was `__init__` called? -/
  ready : Cell Bool
  /-- For `__sizeof__`: the most that the memo held, whose table in CPython never gets smaller, and whether there is a buffer, which goes with the
  end of a `dump`. -/
  most : Cell Nat
  buffer : Cell Bool
instance : Nonempty Pk := by constructor; constructor <;> exact Classical.choice inferInstance

def newPk : BaseIO Pk := do
  return {
    out := ← mkCell .empty
    frame := ← mkCell none
    framing := ← mkCell false
    memo := ← mkCell {}
    pers := ← mkCell (.unbound, false)
    table := ← mkCell .unbound
    override := ← mkCell .unbound
    write := ← mkCell .unbound
    callback := ← mkCell .unbound
    proto := ← mkCell 0
    bin := ← mkCell 0
    fast := ← mkCell 0
    fix := ← mkCell false
    nesting := ← mkCell 0
    fastMemo := ← mkCell {}
    ready := ← mkCell false
    most := ← mkCell 0
    buffer := ← mkCell false }

/-- `PyMemoTable_Clear` -/
def forget (p : Pk) : BaseIO Unit := do
  let n := (← p.memo.get).size
  p.most.modify (max n)
  p.memo.set {}
/-- Places in the table of a memo that held `n` objects (`PyMemoTable_Set`): four times as many as objects when two thirds are taken, twice beyond 50,000. -/
partial def memoRoom (n : Nat) (room : Nat := 8) : Nat :=
  let u := (2 * room + 2) / 3
  if n < u then room else memoRoom n (up ((if u > 50000 then 2 else 4) * u) 8)
where up (least k : Nat) : Nat := if k < least then up least (2 * k) else k

/-- A pickler at work: the object and its settings. -/
structure Job where
  p : Pk
  self : Value
  proto : Nat
  bin : Bool

def le (v n : Nat) : ByteArray := writeNat v n

def startFrame (p : Pk) : BaseIO Unit := do
  if ← p.framing.get then if (← p.frame.get).isNone then
    p.frame.set (some (← p.out.get).size)
    p.out.modify (· ++ ⟨#[0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE]⟩)
@[inline] def emit1 (p : Pk) (b : UInt8) : BaseIO Unit := do
  startFrame p
  p.out.modify (·.push b)
def emit (p : Pk) (b : ByteArray) : BaseIO Unit := do
  startFrame p
  p.out.modify (· ++ b)
def emitS (p : Pk) (s : String) : BaseIO Unit := emit p s.toUTF8

def commit (p : Pk) : BaseIO Unit := do
  if !(← p.framing.get) then return
  let some st ← p.frame.get | return
  let n := (← p.out.get).size - st - 9
  if n ≥ 4 then
    let h := le n 8
    p.out.modify fun b => Id.run do
      let mut b := b.set! st 0x95
      for i in [0:8] do b := b.set! (st + 1 + i) (h.get! i)
      return b
  else p.out.modify fun b => b.extract 0 st ++ b.extract (st + 9) b.size
  p.frame.set none
def flush (p : Pk) : M Unit := do
  commit p
  let b ← p.out.get
  p.out.set .empty
  discard <| call (← p.write.get) #[.bytes b]
def boundary (p : Pk) : M Unit := do
  if !(← p.framing.get) then return
  let some st ← p.frame.get | return
  if (← p.out.get).size - st - 9 ≥ 65536 then
    commit p
    if !((← p.write.get) matches .unbound) then flush p
/-- Large data stay out of the frames, and go straight to the file. -/
def emitData (p : Pk) (header data : ByteArray) (payload : Option Value) : M Unit := do
  if data.size < 65536 then
    emit p header
    p.out.modify (· ++ data)
    return
  let framing ← p.framing.get
  commit p
  p.framing.set false
  emit p header
  let w ← p.write.get
  if w matches .unbound then emit p data else
    flush p
    discard <| call w #[payload.getD (.bytes data)]
  p.framing.set framing

def memoGet (j : Job) (i : Nat) : M Unit := do
  if !j.bin then emitS j.p s!"g{i}\n"
  else if i < 256 then emit j.p ⟨#[0x68, i.toUInt8]⟩
  else if i < 0x100000000 then emit j.p (⟨#[0x6A]⟩ ++ le i 4)
  else pErr "memo id too large for LONG_BINGET"
def memoPut (j : Job) (v : Value) : M Unit := do
  if (← j.p.fast.get) != 0 then return
  let i := (← j.p.memo.get).size
  j.p.memo.modify (·.insert (← idOf v) (i, v))
  if j.proto ≥ 4 then emit1 j.p 0x94
  else if !j.bin then emitS j.p s!"p{i}\n"
  else if i < 256 then emit j.p ⟨#[0x71, i.toUInt8]⟩
  else if i < 0x100000000 then emit j.p (⟨#[0x72]⟩ ++ le i 4)
  else pErr "memo id too large for LONG_BINPUT"
def memoized? (p : Pk) (v : Value) : BaseIO (Option Nat) := return ((← p.memo.get)[(← idOf v)]?).map (·.1)

def dottedPath (obj : Value) (name : String) : M (Array String) := do
  let l := (name.splitOn ".").toArray
  if l.contains "<locals>" then
    if obj matches .unbound then raise "AttributeError" s!"Can't get local object {← reprV (mkText name)}"
    raise "AttributeError" s!"Can't get local attribute {← reprV (mkText name)} on {← reprV obj}"
  return l
/-- Attribute reached by several names, and the object holding it. -/
def deepAttr (obj : Value) (names : Array String) : M (Option (Value × Value)) := do
  let mut parent := obj
  let mut obj := obj
  for n in names do
    parent := obj
    match ← tryAttr obj n with
    | some x => obj := x
    | none => return none
  return some (obj, parent)

def whichModule (v : Value) (path : Array String) : M Value := do
  match ← tryAttr v "__module__" with
  | some .none | none => pure ()
  | some m => return m
  for e in (← rdDict sysModules).entries do
    if e.k matches .unbound then continue
    if e.v matches .none then continue
    if let .str "__main__" := e.k then continue
    if let some (x, _) ← deepAttr e.v path then if (← x.is v) then return e.k
  return .lit "__main__"

/-- Entry of a dict taken from another module. -/
def look (d k : Value) : M (Option Value) := do
  let .dict r := d | return none
  dictGetR r k
def compat (table : String) (x : Value) : M (Value × Value) := do
  let .tuple #[a, b] := x.prim | raise "RuntimeError" s!"_compat_pickle.{table} values should be 2-tuples, not {← typeName x}"
  if (a.prim matches .str _ | .wide _) && (b.prim matches .str _ | .wide _) then return (a, b)
  raise "RuntimeError" s!"_compat_pickle.{table} values should be pairs of str, not ({← typeName a}, {← typeName b})"
def compatName (table : String) (x : Value) : M Value := do
  if x.prim matches .str _ | .wide _ then return x
  raise "RuntimeError" s!"_compat_pickle.{table} values should be strings, not {← typeName x}"

def import! (name : Value) : M Value := do
  let some n := name.prim.text? | typeError "module name must be a string"
  importModule n

/-- `raw-unicode-escape`, with what would break a line escaped too. -/
def rawEscape (s : String) : ByteArray :=
  foldP s (fun b n =>
    let hex (n w : Nat) : String := let h := String.ofList (Nat.toDigits 16 n); rep '0' (w - h.length) ++ h
    if n ≥ 0x10000 then b ++ s!"\\U{hex n 8}".toUTF8
    else if n ≥ 256 || n == 92 || n == 0 || n == 10 || n == 13 || n == 26 then b ++ s!"\\u{hex n 4}".toUTF8
    else b.push n.toUInt8) .empty

def fastEnter (j : Job) (v : Value) : M Unit := do
  if (← j.p.fast.get) == 0 then return
  j.p.nesting.modify (· + 1)
  if (← j.p.nesting.get) ≥ 50 then
    let k ← idOf v
    if (← j.p.fastMemo.get).contains k then
      j.p.nesting.set (-1)
      valueError s!"fast mode: can't pickle cyclic objects including object type {← typeName v} at {← addrText v}"
    j.p.fastMemo.modify (·.insert k)
def fastLeave (j : Job) (v : Value) : M Unit := do
  if (← j.p.fast.get) == 0 then return
  if (← j.p.nesting.get) ≥ 50 then j.p.fastMemo.modify (·.erase (← idOf v))
  j.p.nesting.modify (· - 1)

def saveInt (j : Job) (n : Int) : M Unit := do
  let p := j.p
  if -0x80000000 ≤ n && n ≤ 0x7FFFFFFF then
    if !j.bin then return ← emitS p s!"I{n}\n"
    if n < 0 || n ≥ 0x10000 then return ← emit p (⟨#[0x4A]⟩ ++ le (twos n 4) 4)
    if n ≥ 256 then return ← emit p (⟨#[0x4D]⟩ ++ le n.toNat 2)
    return ← emit p ⟨#[0x4B, n.toNat.toUInt8]⟩
  if j.proto < 2 then return ← emitS p s!"L{← reprV (.int n)}L\n"
  let k := (Nat.log2 n.natAbs + 1) / 8 + 1
  let b := le (twos n k) k
  let b := if n < 0 && k > 1 && b.get! (k - 1) == 0xFF && b.get! (k - 2) ≥ 0x80 then b.extract 0 (k - 1) else b
  if b.size < 256 then emit p ⟨#[0x8A, b.size.toUInt8]⟩ else emit p (⟨#[0x8B]⟩ ++ le b.size 4)
  emit p b

def saveBytes (j : Job) (v : Value) (b : ByteArray) (payload : Option Value) : M Unit := do
  let n := b.size
  if n > 0x40000 then sizeOk (3 * (n + (← j.p.out.get).size))
  let h ← if n < 256 then pure ⟨#[0x43, n.toUInt8]⟩ else if n < 0x100000000 then pure (⟨#[0x42]⟩ ++ le n 4)
    else if j.proto ≥ 4 then pure (⟨#[0x8E]⟩ ++ le n 8)
    else raise "OverflowError" "serializing a bytes object larger than 4 GiB requires pickle protocol 4 or higher"
  emitData j.p h b payload
  memoPut j v

def isClsV (v : Value) : Bool := v matches .cls _
def isIterV (v : Value) : M Bool := do
  if v matches .iter .. | .gen .. then return true
  return (← special v "__next__").isSome

/-- What a pickler writes to, out of its cells while usual objects are saved. -/
structure Out where
  out : ByteArray
  memo : Std.HashMap Nat (Nat × Value)
  /-- Start of the current frame. -/
  frame : Nat
  /-- Is there something that `plain` does not handle: no frames, no memo, persistent objects? -/
  other : Bool

@[extern c inline "({ lean_object* o_ = #1; size_t n_ = lean_string_size(#2) - 1, m_ = lean_sarray_size(o_); if (lean_is_exclusive(o_) && lean_sarray_capacity(o_) >= m_ + n_) { __builtin_memcpy(lean_sarray_cptr(o_) + m_, lean_string_cstr(#2), n_); lean_sarray_set_size(o_, m_ + n_); } else { lean_inc(#2); lean_object* t_ = lean_string_to_utf8(#2); o_ = lean_byte_array_copy_slice(t_, lean_box(0), o_, lean_box(m_), lean_box(n_), 0); lean_dec(t_); } o_; })"]
private opaque appendText (b : ByteArray) (s : @& String) : ByteArray

namespace Out
def take (p : Pk) : BaseIO Out := do
  let other := !(← p.framing.get) || (← p.fast.get) != 0 || !((← p.pers.get).1 matches .unbound)
  if other then return { out := .empty, memo := {}, frame := 0, other }
  startFrame p
  return { out := ← p.out.modifyGet ((·, .empty)), memo := ← p.memo.modifyGet ((·, {})), frame := (← p.frame.get).getD 0, other }
def back (w : Out) (p : Pk) : BaseIO Unit := do
  if w.other then return
  p.out.set w.out
  p.memo.set w.memo
@[inline] def push (w : Out) (b : UInt8) : Out := { w with out := w.out.push b }
@[inline] def push4 (w : Out) (n : UInt32) : Out :=
  { w with out := (((w.out.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8 }
/-- Most significant byte first. -/
def push8 (w : Out) (n : UInt64) : Out :=
  { w with out := (((((((w.out.push (n >>> 56).toUInt8).push (n >>> 48).toUInt8).push (n >>> 40).toUInt8).push (n >>> 32).toUInt8).push
    (n >>> 24).toUInt8).push (n >>> 16).toUInt8).push (n >>> 8).toUInt8).push n.toUInt8 }
@[inline] def text (w : Out) (s : String) : Out := { w with out := appendText w.out s }
/-- Remember `v`, whose identity is `k`. -/
def keep (w : Out) (k : Nat) (v : Value) : Out := { w with out := w.out.push 0x94, memo := let i := w.memo.size; w.memo.insert k (i, v) }
end Out

mutual

partial def save (j : Job) (v : Value) (persSave : Bool := false) : M Unit := do
  let w ← Out.take j.p
  if w.other then
    w.back j.p
    saveAny j v persSave
  else (← plain j v w).back j.p

/-- `save` for the usual objects, with protocol 4 or 5; the others are left to `saveAny`. -/
partial def plain (j : Job) (v : Value) (w : Out) : M Out := do
  if w.other || w.out.size ≥ w.frame + 65545 then other w else
  match v with
  | .none => return w.push 0x4E
  | .bool b => return w.push (if b then 0x88 else 0x89)
  | .int n =>
    if n < 0 || n > 0x7FFFFFFF then other w
    else
      let n := n.toNat.toUInt32
      if n < 256 then return (w.push 0x4B).push n.toUInt8
      if n < 65536 then return ((w.push 0x4D).push n.toUInt8).push (n >>> 8).toUInt8
      return (w.push 0x4A).push4 n
  | .float f => return (w.push 0x47).push8 (rawBits f)
  | .str s | .wide s =>
    let k ← idOf v
    match w.memo[k]? with
    | some (i, _) => old i w
    | none =>
      let n := s.utf8ByteSize
      if n ≥ 256 || hasSurr s then other w else
      let w := (w.push 0x8C).push n.toUInt8
      return (w.text s).keep k v
  | .tuple a =>
    if a.isEmpty then return w.push 0x29
    let k ← idOf v
    match w.memo[k]? with
    | some (i, _) => old i w
    | none =>
      if (← cDepth.get) ≥ cLimit then other w else
      recurse "" do
        let small := a.size ≤ 3
        let mut w := if small then w else w.push 0x28
        for x in a do w ← plain j x w
        match w.memo[k]? with
        | some (i, _) =>
          w := if small then a.foldl (fun w _ => w.push 0x30) w else w.push 0x31
          old i w
        | none =>
          w := w.push (if small then (0x84 + a.size).toUInt8 else 0x74)
          if !w.other then return w.keep k v
          w.back j.p
          memoPut j v
          Out.take j.p
  | .list r =>
    let k ← idOf v
    match w.memo[k]? with
    | some (i, _) => old i w
    | none =>
      -- one for the object, one for what it holds (`save`, `save_list`, `save_dict`)
      if (← cDepth.get) + 2 > cLimit then other w else
      recurse (units := 2) "" do
        let w := (w.push 0x5D).keep k v
        match (← rdList r).size with
        | 0 => return w
        | 1 => return (← plain j (← rdList r)[0]! w).push 0x61
        | _ => plainList j r 0 0 (w.push 0x28)
  | .dict r =>
    let k ← idOf v
    match w.memo[k]? with
    | some (i, _) => old i w
    | none =>
      -- one for the object, one for what it holds (`save`, `save_list`, `save_dict`)
      if (← cDepth.get) + 2 > cLimit then other w else
      recurse (units := 2) "" do
        let w := (w.push 0x7D).keep k v
        match (← rdDict r).live with
        | 0 => return w
        | 1 => match nextEntry (← rdDict r) 0 with
          | some (_, e) => return (← plain j e.v (← plain j e.k w)).push 0x73
          | none => return w
        | n => plainDict j r n 0 0 (w.push 0x28)
  | _ => other w
where
  other (w : Out) : M Out := do
    w.back j.p
    saveAny j v
    Out.take j.p
  old (i : Nat) (w : Out) : M Out := do
    if i < 256 then return (w.push 0x68).push i.toUInt8
    if i < 0x100000000 then return (w.push 0x6A).push4 i.toUInt32
    w.back j.p
    pErr "memo id too large for LONG_BINGET"

/-- The items of a list from `i` on; `k`: how many are in this group. -/
partial def plainList (j : Job) (r : U) (i k : Nat) (w : Out) : M Out := do
  match (← rdList r)[i]? with
  | none => return w.push 0x65
  | some x =>
    let w ← plain j x w
    if k < 999 then plainList j r (i + 1) (k + 1) w
    else if i + 1 ≥ (← rdList r).size then return w.push 0x65
    else plainList j r (i + 1) 0 ((w.push 0x65).push 0x28)

/-- The items of a dict of `n`, from the entry `i` on. -/
partial def plainDict (j : Job) (r : U) (n i k : Nat) (w : Out) : M Out := do
  let d ← rdDict r
  let q := d.skip i
  if q ≥ d.size then same (w.push 0x75)
  else
    let v := d.valAt q.toUSize
    let w ← plain j v (← plain j (d.keyAt q.toUSize) w)
    if k < 999 then plainDict j r n (q + 1) (k + 1) w
    else plainDict j r n (q + 1) 0 ((← same (w.push 0x75)).push 0x28)
where
  same (w : Out) : M Out := do
    if (← rdDict r).live == n then return w
    w.back j.p
    raise "RuntimeError" "dictionary changed size during iteration"

partial def saveAny (j : Job) (v : Value) (persSave : Bool := false) : M Unit := do
  let p := j.p
  boundary p
  if !persSave then
    let (f, me) ← p.pers.get
    if !(f matches .unbound) then
      let pid ← if me then call f #[j.self, v] else call f #[v]
      if !(pid matches .none) then
        if j.bin then
          save j pid true
          emit1 p 0x51
        else
          let s ← strV pid
          if s.any (fun (c : Char) => c.toNat ≥ 128) then pErr "persistent IDs in protocol 0 must be ASCII strings"
          emitS p s!"P{s}\n"
        return
  match v with
  | .none => return ← emit1 p 0x4E
  | .bool b => return ← if j.proto ≥ 2 then emit1 p (if b then 0x88 else 0x89) else emitS p (if b then "I01\n" else "I00\n")
  | .int n => return ← saveInt j n
  | .float f =>
    if j.bin then return ← emit p (⟨#[0x47]⟩ ++ writeNat (rawBits f).toNat 8 true)
    return ← emitS p s!"F{← reprV v}\n"
  | _ => pure ()
  if let some i ← memoized? p v then return ← memoGet j i
  match v with
  | .bytes b =>
    if j.proto ≥ 3 then return ← saveBytes j v b (some v)
    let e ← envC.get
    return ← saveReduce j (.tuple (if b.isEmpty then #[bytesT, .tuple #[]] else #[e.encode, .tuple #[mkText (latin1' b), .lit "latin1"]])) v
  | .str s | .wide s =>
    if !j.bin then
      emit1 p 0x56
      p.out.modify (· ++ rawEscape s)
      p.out.modify (·.push 10)
    else
      if s.utf8ByteSize > 0x40000 then sizeOk (3 * (s.utf8ByteSize + (← p.out.get).size))
      let b ← if hasSurr s then encUtf8 s "surrogatepass" else pure s.toUTF8
      let n := b.size
      let h ← if n < 256 && j.proto ≥ 4 then pure ⟨#[0x8C, n.toUInt8]⟩ else if n < 0x100000000 then pure (⟨#[0x58]⟩ ++ le n 4)
        else if j.proto ≥ 4 then pure (⟨#[0x8D]⟩ ++ le n 8)
        else raise "OverflowError" "serializing a string larger than 4 GiB requires pickle protocol 4 or higher"
      emitData p h b none
    return ← memoPut j v
  | .list _ | .dict _ => recurse (units := 2) " while pickling an object" (saveObj j v)
  | _ => recurse " while pickling an object" (saveObj j v)

partial def saveObj (j : Job) (v : Value) : M Unit := do
  let p := j.p
  match v with
  | .dict r =>
    fastEnter j v
    if j.bin then emit1 p 0x7D else emitS p "(d"
    memoPut j v
    if (← rdDict r).live != 0 then
      if j.proto > 0 then saveDict j r else batchDict j (← getIter (← callMeth v "items" #[]))
    return ← fastLeave j v
  | .set r =>
    if j.proto < 4 then return ← saveReduce j (.tuple #[setT, .tuple #[← mkList ((← rdSet r).live.map (·.k))]]) v
    emit1 p 0x8F
    memoPut j v
    let n := (← rdSet r).used
    if n == 0 then return
    let mut i := 0
    let mut full := true
    while full do
      let mut k := 0
      full := false
      emit1 p 0x28
      repeat
        let some (q, x) := nextElem (← rdSet r) i | break
        i := q + 1
        save j x
        k := k + 1
        if k == 1000 then
          full := true
          break
      emit1 p 0x90
      if (← rdSet r).used != n then raise "RuntimeError" "set changed size during iteration"
    return
  | .fset r =>
    fastEnter j v
    if j.proto < 4 then
      saveReduce j (.tuple #[fsetT, .tuple #[← mkList ((← rdSet r).live.map (·.k))]]) v
      return ← fastLeave j v
    emit1 p 0x28
    for x in (← rdSet r).live do save j x.k
    match ← memoized? p v with
    | some i =>
      emit1 p 0x31
      memoGet j i
    | none =>
      emit1 p 0x91
      memoPut j v
    return ← fastLeave j v
  | .list r =>
    fastEnter j v
    if j.bin then emit1 p 0x5D else emitS p "(l"
    memoPut j v
    let n := (← rdList r).size
    if n != 0 then
      if j.proto == 0 then batchList j (← getIter v)
      else if n == 1 then
        save j (← rdList r)[0]!
        emit1 p 0x61
      else
        let mut i := 0
        repeat
          let mut k := 0
          emit1 p 0x28
          while k < 1000 do
            let some x := (← rdList r)[i]? | break
            save j x
            i := i + 1
            k := k + 1
          emit1 p 0x65
          if i ≥ (← rdList r).size then break
    return ← fastLeave j v
  | .tuple a =>
    if a.isEmpty then return ← if j.proto > 0 then emit1 p 0x29 else emitS p "(t"
    let small := a.size ≤ 3 && j.proto ≥ 2
    if !small then emit1 p 0x28
    for x in a do save j x
    match ← memoized? p v with
    | some i =>
      -- the tuple was reached again through its elements
      if small then for _ in a do emit1 p 0x30
      else if j.bin then emit1 p 0x31
      else for _ in [0:a.size + 1] do emit1 p 0x30
      memoGet j i
    | none =>
      emit1 p (if small then (0x84 + a.size).toUInt8 else 0x74)
      memoPut j v
    return
  | .bytearray r =>
    let b ← cellBytes r
    if j.proto < 5 then return ← saveReduce j (.tuple #[bytearrayT, .tuple (if b.isEmpty then #[] else #[.bytes b])]) v
    emitData p (⟨#[0x96]⟩ ++ le b.size 8) b (some v)
    return ← memoPut j v
  | _ => pure ()
  let t ← typeOfM v
  if isCls t bufT then return ← saveBuffer j v
  let mut red := Value.notImpl
  let ov ← p.override.get
  if !(ov matches .unbound) then red ← call ov #[v]
  if red matches .notImpl then
    if isCls t typeT then
      let one (x : Value) : M Unit := saveReduce j (.tuple #[typeT, .tuple #[x]]) v
      if isCls v (typeOf .none) then return ← one .none
      if isCls v (typeOf .ellipsis) then return ← one .ellipsis
      if isCls v (typeOf .notImpl) then return ← one .notImpl
      return ← saveGlobal j v .unbound
    if v matches .func _ then return ← saveGlobal j v .unbound
    let f ← match ← p.table.get with
      | .unbound => look (← envC.get).dispatch t
      | d => try some <$> getitem d t catch e => if ← isExc e "KeyError" then pure none else throw e
    match f with
    | some f => red ← call f #[v]
    | none =>
      if ← isSubclassRaw t typeT then return ← saveGlobal j v .unbound
      match ← tryAttr v "__reduce_ex__" with
      | some f => red ← call f #[.int j.proto]
      | none => match ← tryAttr v "__reduce__" with
        | some f => red ← call f #[]
        | none => pErr s!"can't pickle '{← typeName v}' object: {← reprV v}"
  if red.prim matches .str _ | .wide _ then return ← saveGlobal j v red
  if !(red.prim matches .tuple _) then pErr "__reduce__ must return a string or tuple"
  saveReduce j red.prim v

partial def saveDict (j : Job) (r : U) : M Unit := do
  let p := j.p
  let n := (← rdDict r).live
  if n == 1 then
    let some (_, e) := nextEntry (← rdDict r) 0 | return
    save j e.k
    save j e.v
    return ← emit1 p 0x73
  let mut i := 0
  let mut full := true
  while full do
    let mut k := 0
    full := false
    emit1 p 0x28
    repeat
      let some (q, e) := nextEntry (← rdDict r) i | break
      i := q + 1
      save j e.k
      save j e.v
      k := k + 1
      if k == 1000 then
        full := true
        break
    emit1 p 0x75
    if (← rdDict r).live != n then raise "RuntimeError" "dictionary changed size during iteration"

/-- Items of an iterator in groups; `one` saves an item. -/
partial def batch (j : Job) (it : Value) (one : Value → M Unit) (single many : UInt8) : M Unit := do
  let p := j.p
  if j.proto == 0 then
    repeat
      let some x ← next? it | break
      one x
      emit1 p single
    return
  repeat
    let some first ← next? it | break
    let some x ← next? it | do
      one first
      emit1 p single
      break
    emit1 p 0x28
    one first
    let mut x := x
    let mut n := 1
    repeat
      one x
      n := n + 1
      if n == 1000 then break
      let some y ← next? it | break
      x := y
    emit1 p many
    if n != 1000 then break
partial def batchList (j : Job) (it : Value) : M Unit := batch j it (save j) 0x61 0x65
partial def batchDict (j : Job) (it : Value) : M Unit :=
  batch j it (fun x => do
    let .tuple #[k, v] := x.prim | typeError "dict items iterator must return 2-tuples"
    save j k
    save j v) 0x73 0x75

partial def saveBuffer (j : Job) (v : Value) : M Unit := do
  if j.proto < 5 then pErr "PickleBuffer can only be pickled with protocol >= 5"
  let (_, m) ← pbuf v
  if !m.cContig && !m.fContig && m.nbytes != 0 then pErr "PickleBuffer can not be pickled when pointing to a non-contiguous buffer"
  let cb ← j.p.callback.get
  let inBand ← if cb matches .unbound then pure true else do truthy (← call cb #[v])
  if inBand then
    let b ← (rawView m).bytes
    if m.ro then saveBytes j v b none
    else
      emitData j.p (⟨#[0x96]⟩ ++ le b.size 8) b none
      memoPut j v
  else
    emit1 j.p 0x97
    if m.ro then emit1 j.p 0x98

partial def saveGlobal (j : Job) (v name : Value) : M Unit := do
  let p := j.p
  let e ← envC.get
  let gname ← match name with
    | .unbound => match ← tryAttr v "__qualname__" with
      | some n => pure n
      | none => getattr v "__name__"
    | n => pure n
  let some gs := gname.prim.text? | typeError s!"must be str, not {← typeName gname}"
  let path ← dottedPath .unbound gs
  let mname ← whichModule v path
  let m ← try import! mname catch _ => pErr s!"Can't pickle {← reprV v}: import of module {← reprV mname} failed"
  let some (x, parent) ← deepAttr m path | pErr s!"Can't pickle {← reprV v}: attribute lookup {gs} on {← strV mname} failed"
  if !(← x.is v) then pErr s!"Can't pickle {← reprV v}: it's not the same object as {← strV mname}.{gs}"
  if j.proto ≥ 2 then
    if let some c ← look e.extReg (.tuple #[mname, gname]) then
      let c ← index c
      if c < -(2 ^ 63) || c ≥ 2 ^ 63 then raise "OverflowError" "Python int too large to convert to C long"
      if c ≤ 0 || c > 0x7FFFFFFF then raise "RuntimeError" s!"extension code {c} is out of range"
      let c := c.toNat
      return ← emit p (if c ≤ 0xFF then ⟨#[0x82, c.toUInt8]⟩ else if c ≤ 0xFFFF then ⟨#[0x83]⟩ ++ le c 2 else ⟨#[0x84]⟩ ++ le c 4)
  let flat := (← parent.is m)
  let gs := if flat then path.back! else gs
  if j.proto ≥ 4 then
    save j mname
    save j (mkText gs)
    emit1 p 0x93
  else
    let path := if flat then #[] else path
    let gs := if path.size > 1 then path[0]! else gs
    for _ in [1:path.size] do
      save j e.getattr
      if j.proto < 2 then emit1 p 0x28
    let mut mname := mname
    let mut gname := mkText gs
    if j.proto < 3 && (← p.fix.get) then
      match ← look e.names32 (.tuple #[mname, gname]) with
      | some x =>
        let (a, b) ← compat "REVERSE_NAME_MAPPING" x
        mname := a
        gname := b
      | none => if let some x ← look e.imports32 mname then mname ← compatName "REVERSE_IMPORT_MAPPING" x
    let enc (what : String) (x : Value) : M ByteArray := do
      let some s := x.prim.text? | typeError s!"must be str, not {← typeName x}"
      if (points s).any (fun c => isSurrN c || (j.proto < 3 && c ≥ 128)) then pErr s!"can't pickle {what} identifier '{s}' using pickle protocol {j.proto}"
      return (rawOf s).toUTF8
    let a ← enc "module" mname
    let b ← enc "global" gname
    emit p (((⟨#[0x63]⟩ ++ a).push 10 ++ b).push 10)
    for i in [1:path.size] do
      save j (mkText path[i]!)
      emit1 p (if j.proto < 2 then 0x74 else 0x86)
      emit1 p 0x52
  memoPut j v

partial def saveReduce (j : Job) (red v : Value) : M Unit := do
  let p := j.p
  let .tuple a := red | pErr "__reduce__ must return a string or tuple"
  if a.size < 2 || a.size > 6 then pErr "tuple returned by __reduce__ must contain 2 through 6 elements"
  let f := a[0]!
  if !(← isCallable f) then pErr "first item of the tuple returned by __reduce__ must be callable"
  let .tuple args := a[1]!.prim | pErr "second item of the tuple returned by __reduce__ must be a tuple"
  let get (i : Nat) : Value := a[i]?.getD .none
  let state := get 2
  let items := get 3
  if !(items matches .none) then if !(← isIterV items) then pErr s!"fourth element of the tuple returned by __reduce__ must be an iterator, not {← typeName items}"
  let pairs := get 4
  if !(pairs matches .none) then if !(← isIterV pairs) then pErr s!"fifth element of the tuple returned by __reduce__ must be an iterator, not {← typeName pairs}"
  let setter := get 5
  if !(setter matches .none) then if !(← isCallable setter) then pErr s!"sixth element of the tuple returned by __reduce__ must be a function, not {← typeName setter}"
  let name ← if j.proto < 2 then pure "" else match ← tryAttr f "__name__" with
    | some (.str s) | some (.wide s) => pure s
    | _ => pure ""
  if name == "__newobj_ex__" then
    if args.size != 3 then pErr s!"length of the NEWOBJ_EX argument tuple must be exactly 3, not {args.size}"
    let (c, xs, kw) := (args[0]!, args[1]!, args[2]!)
    if !isClsV c then pErr s!"first item from NEWOBJ_EX argument tuple must be a class, not {← typeName c}"
    let .tuple xa := xs.prim | pErr s!"second item from NEWOBJ_EX argument tuple must be a tuple, not {← typeName xs}"
    let .dict kr := kw.prim | pErr s!"third item from NEWOBJ_EX argument tuple must be a dict, not {← typeName kw}"
    if j.proto ≥ 4 then
      save j c
      save j xs
      save j kw
      emit1 p 0x92
    else
      let mut named : Kw := #[]
      for (k, x) in (← rdDict kr).items do if let some k := k.prim.text? then named := named.push (k, x)
      save j (← callKw (← envC.get).partial_ (#[← getattr c "__new__", c] ++ xa) named)
      save j (.tuple #[])
      emit1 p 0x52
  else if name == "__newobj__" then
    let some c := args[0]? | pErr "__newobj__ arglist is empty"
    if !isClsV c then pErr "args[0] from __newobj__ args is not a type"
    let oc ← match ← tryAttr v "__class__" with | some c => pure c | none => typeOfM v
    if !(← oc.is c) then pErr "args[0] from __newobj__ args has the wrong class"
    save j c
    save j (.tuple (args.extract 1 args.size))
    emit1 p 0x81
  else
    save j f
    save j a[1]!
    emit1 p 0x52
  match ← memoized? p v with
  | some i =>
    emit1 p 0x30
    memoGet j i
  | none => memoPut j v
  if !(items matches .none) then batchList j items
  if !(pairs matches .none) then batchDict j pairs
  if !(state matches .none) then
    if setter matches .none then
      save j state
      emit1 p 0x62
    else
      save j setter
      save j v
      save j state
      emit p ⟨#[0x86, 0x52, 0x30]⟩

end

def setProto (p : Pk) (proto : Value) (fix : Bool) : M Unit := do
  let n ← match proto with
    | .none | .unbound => pure (4 : Int)
    | v => index v
  if n > 5 then valueError "pickle protocol must be <= 5"
  let n := if n < 0 then 5 else n.toNat
  p.proto.set n
  p.bin.set (if n > 0 then 1 else 0)
  p.fix.set (fix && n < 3)
def setFile (p : Pk) (file : Value) : M Unit := do
  let some w ← tryAttr file "write" | typeError "file must have a 'write' attribute"
  p.write.set w
def setCallback (p : Pk) (cb : Value) : M Unit := do
  if cb matches .none | .unbound then p.callback.set .unbound else
    if (← p.proto.get) < 5 then valueError "buffer_callback needs protocol >= 5"
    p.callback.set cb

def dump (p : Pk) (self v : Value) : M Unit := do
  if !(self matches .unbound) then p.override.set ((← tryAttr self "reducer_override").getD .unbound)
  let proto ← p.proto.get
  p.buffer.set true
  try
    if proto ≥ 2 then
      emit p ⟨#[0x80, proto.toUInt8]⟩
      if proto ≥ 4 then p.framing.set true
    save { p, self, proto, bin := (← p.bin.get) != 0 } v
    emit1 p 0x2E
    commit p
    p.buffer.set false
  finally
    p.framing.set false
    p.frame.set none
    p.override.set .unbound

-- ============================================================
-- Unpickler
-- ============================================================

structure Memo where
  arr : Array Value := #[]
  /-- Entries far from the others. -/
  far : Std.HashMap Nat Value := {}
  used : Nat := 0
  deriving Inhabited
def Memo.get? (m : Memo) (i : Nat) : Option Value :=
  match m.arr[i]? with
  | some .unbound => none
  | some v => some v
  | none => m.far[i]?
def Memo.put (m : Memo) (i : Nat) (v : Value) : Memo :=
  if i == m.arr.size && m.far.isEmpty then { m with arr := m.arr.push v, used := m.used + 1 }
  else
    let used := if (m.get? i).isSome then m.used else m.used + 1
    if h : i < m.arr.size then { m with arr := m.arr.set i v, used }
    else { m with far := m.far.insert i v, used }

structure Up where
  stack : Cell (Array Value)
  marks : Cell (Array Nat)
  fence : Cell Nat
  memo : Cell Memo
  pers : Cell (Value × Bool)
  buf : Cell ByteArray
  pos : Cell Nat
  /-- End of what was taken from the file; the rest of the buffer was only peeked at. -/
  taken : Cell Nat
  read : Cell Value
  readinto : Cell Value
  readline : Cell Value
  peek : Cell Value
  buffers : Cell Value
  encoding : Cell String
  errors : Cell String
  proto : Cell Nat
  fix : Cell Bool
  ready : Cell Bool
  /-- For `__sizeof__`: places that CPython has for the memo and for the marks, which never get fewer, and bytes of the last line read. -/
  room : Cell Nat
  deep : Cell Nat
  lined : Cell Nat
instance : Nonempty Up := by constructor; constructor <;> exact Classical.choice inferInstance

def newUp : BaseIO Up := do
  return {
    stack := ← mkCell #[]
    marks := ← mkCell #[]
    fence := ← mkCell 0
    memo := ← mkCell {}
    pers := ← mkCell (.unbound, false)
    buf := ← mkCell .empty
    pos := ← mkCell 0
    taken := ← mkCell 0
    read := ← mkCell .unbound
    readinto := ← mkCell .unbound
    readline := ← mkCell .unbound
    peek := ← mkCell .unbound
    buffers := ← mkCell .unbound
    encoding := ← mkCell "ASCII"
    errors := ← mkCell "strict"
    proto := ← mkCell 0
    fix := ← mkCell true
    ready := ← mkCell false
    room := ← mkCell 32
    deep := ← mkCell 0
    lined := ← mkCell 0 }

/-- `_Unpickler_MemoPut`: is there a place `i` in the memo? -/
def roomFor (u : Up) (i : Nat) : BaseIO Unit := do
  if i ≥ (← u.room.get) then u.room.set (max 1 (2 * i))
/-- `load_mark`: a mark comes after `n` others. -/
@[inline] def markAt (deep : Cell Nat) (n : Nat) : BaseIO Unit := do
  if n ≥ (← deep.get) then deep.set (2 * n + 20)

def cut {α : Type} : M α := uErr "pickle data was truncated"
def input (u : Up) (v : Value) : M Nat := do
  let some b ← bytesOf? v | typeError s!"a bytes-like object is required, not '{← typeName v}'"
  u.buf.set b
  u.pos.set 0
  u.taken.set b.size
  return b.size
/-- Take from the file what was peeked at and used. -/
def settle (u : Up) : M Unit := do
  let pos ← u.pos.get
  let t ← u.taken.get
  if pos ≤ t then return
  discard <| call (← u.read.get) #[.int (pos - t : Nat)]
  u.taken.set pos
/-- Move over `n` bytes; the result is where they start in the buffer. -/
def take (u : Up) (n : Nat) : M Nat := do
  let pos ← u.pos.get
  if pos + n ≤ (← u.buf.get).size then
    u.pos.set (pos + n)
    return pos
  if pos + n > 9223372036854775807 then uErr "read would overflow (invalid bytecode)"
  let rd ← u.read.get
  if rd matches .unbound then cut
  settle u
  if n < 131072 then
    let pk ← u.peek.get
    if !(pk matches .unbound) then
      match ← (try some <$> call pk #[.int 131072] catch e => if ← isExc e "NotImplementedError" then pure none else throw e) with
      | none => u.peek.set .unbound
      | some d =>
        let k ← input u d
        u.taken.set 0
        if n ≤ k then
          u.pos.set n
          return 0
  let k ← input u (← call rd #[.int n])
  if k < n then cut
  u.pos.set n
  return 0
def bytes (u : Up) (n : Nat) : M ByteArray := do
  let i ← take u n
  return (← u.buf.get).extract i (i + n)
def nat (u : Up) (n : Nat) : M Nat := do
  let i ← take u n
  return readNat (← u.buf.get) i n
partial def newline (b : ByteArray) (i : Nat) : Option Nat := if h : i < b.size then if b[i] == 10 then some i else newline b (i + 1) else none
/-- A line without its end, which is counted in the minimum length. -/
def line (u : Up) (least : Nat := 2) : M ByteArray := do
  let pos ← u.pos.get
  let l ← match newline (← u.buf.get) pos with
    | some i =>
      u.pos.set (i + 1)
      pure ((← u.buf.get).extract pos i)
    | none =>
      if (← u.read.get) matches .unbound then cut
      settle u
      let k ← input u (← call (← u.readline.get) #[])
      if k == 0 || (← u.buf.get).get! (k - 1) != 10 then cut
      u.pos.set k
      pure ((← u.buf.get).extract 0 (k - 1))
  u.lined.set (l.size + 2)
  if l.size + 1 < least then cut
  return l
/-- Large data, without a detour by the buffer when the file has `readinto`. -/
def readInto (u : Up) (n : Nat) : M ByteArray := do
  let pos ← u.pos.get
  let b ← u.buf.get
  let k := min n (b.size - pos)
  let head := b.extract pos (pos + k)
  u.pos.set (pos + k)
  if k == n then return head
  let rd ← u.read.get
  if rd matches .unbound then cut
  settle u
  let n := n - k
  let ri ← u.readinto.get
  if ri matches .unbound then
    let d ← call rd #[.int n]
    let .bytes d := d.prim | valueError s!"read() returned non-bytes object ({← reprV (← typeOfM d)})"
    if d.size < n then cut
    return head ++ d.extract 0 n
  if n > 0x4000000000 then outOfMemory
  let r ← mkU (⟨Array.replicate n 0⟩ : ByteArray)
  let got ← index (← call ri #[.mview (← mkU (← viewOn (.bytearray r) r))])
  if got < 0 then valueError "readinto() returned negative size"
  if got < n then cut
  return head ++ (← (r.ref ByteArray).get)
def tooLong (what : String) (n : Nat) : M Unit := do
  if n > 9223372036854775807 then raise "OverflowError" s!"{what} exceeds system's maximum size of 9223372036854775807 bytes"
  if n > 9223372036854775774 then raise "OverflowError" "byte string is too large"
  if n > 0x400000000000 then outOfMemory

def underflow {α : Type} (u : Up) : M α := do
  uErr (if (← u.marks.get).isEmpty then "unpickling stack underflow" else "unexpected MARK found")
@[inline] def push (u : Up) (v : Value) : BaseIO Unit := u.stack.modify (·.push v)
def pop (u : Up) : M Value := do
  let a ← u.stack.get
  if a.size ≤ (← u.fence.get) then underflow u
  let v := a.back!
  u.stack.modify Array.pop
  return v
def top (u : Up) : M Value := do
  let a ← u.stack.get
  if a.size ≤ (← u.fence.get) then underflow u
  return a.back!
def marker (u : Up) : M Nat := do
  let m ← u.marks.get
  let some i := m.back? | uErr "could not find MARK"
  u.marks.modify Array.pop
  u.fence.set ((← u.marks.get).back?.getD 0)
  return i
/-- Take the items from the position `i` on. -/
def popFrom (u : Up) (i : Nat) : M (Array Value) := do
  let a ← u.stack.get
  let r := a.extract i a.size
  u.stack.modify (·.shrink i)
  return r

def ascii (b : ByteArray) : M String := decAscii b "strict"
def natIndex (b : ByteArray) : M Int := do
  let s := latin1' b
  match parseInt? s 10 with
  | some n => return n
  | none => valueError s!"invalid literal for int() with base 10: {← reprV (mkText s)}"

/-- `strtol(s, 0)`, which reads a leading zero as octal, then Python's integers. -/
def loadInt (b : ByteArray) : M Value := do
  let s := latin1' b
  let n? := do
    let l := s.toList.dropWhile isSpace
    let (neg, l) := match l with | '-' :: r => (true, r) | '+' :: r => (false, r) | _ => (false, l)
    match l with
    | '0' :: r@(c :: _) =>
      if !c.isDigit || !r.all (fun c => '0' ≤ c && c ≤ '7') then parseInt? s 0 else
        let n : Nat := r.foldl (fun n c => n * 8 + (c.toNat - 48)) 0
        some (if neg then -(n : Int) else n)
    | _ => parseInt? s 0
  match n? with
  | some n => return if b.size == 2 && (n == 0 || n == 1) then .bool (n == 1) else .int n
  | none => valueError "could not convert string to int"

def getAttribute (obj : Value) (name : String) (dotted : Bool) : M Value := do
  let r ← if dotted then (Option.map (·.1)) <$> (do deepAttr obj (← dottedPath obj name)) else tryAttr obj name
  match r with
  | some x => return x
  | none => raise "AttributeError" s!"Can't get attribute {← reprV (mkText name)} on {← reprV obj}"
def findClass (u : Up) (mname gname : Value) : M Value := do
  audit "pickle.find_class" #[mname, gname]
  let e ← envC.get
  let mut m := mname
  let mut g := gname
  if (← u.proto.get) < 3 && (← u.fix.get) then
    match ← look e.names23 (.tuple #[m, g]) with
    | some x =>
      let (a, b) ← compat "NAME_MAPPING" x
      m := a
      g := b
    | none => if let some x ← look e.imports23 m then m ← compatName "IMPORT_MAPPING" x
  let some gs := g.prim.text? | typeError s!"attribute name must be string, not '{← typeName g}'"
  getAttribute (← import! m) gs ((← u.proto.get) ≥ 4)

/-- The `find_class` in use, unless it is the built-in one. -/
def finder (self : Value) : M (Option Value) := do
  if self matches .unbound then return none
  if isCls (typeOf self) unpicklerT then return none
  some <$> getattr self "find_class"
def instantiate (c : Value) (args : Array Value) : M Value := do
  if args.isEmpty && isClsV c then if (← tryAttr c "__getinitargs__").isNone then return ← callMeth c "__new__" #[c]
  call c args
def setItems (u : Up) (i : Nat) : M Unit := do
  let n := (← u.stack.get).size
  if i > n || i ≤ (← u.fence.get) then underflow u
  if i == n then return
  if (n - i) % 2 != 0 then uErr "odd number of items for SETITEMS"
  let xs ← popFrom u i
  let d := (← u.stack.get).back!
  if let .dict r := d then return ← dictFill r xs
  for k in [0:xs.size / 2] do setitem d xs[2 * k]! xs[2 * k + 1]!
def append (u : Up) (i : Nat) : M Unit := do
  let n := (← u.stack.get).size
  if i > n || i ≤ (← u.fence.get) then underflow u
  if i == n then return
  let xs ← popFrom u i
  match (← u.stack.get).back! with
  | .list r => (r.ref (Array Value)).modify (· ++ xs)
  | l => match ← tryAttr l "extend" with
    | some f => discard <| call f #[← mkList xs]
    | none =>
      let f ← getattr l "append"
      for x in xs do discard <| call f #[x]
def build (u : Up) : M Unit := do
  if (← u.stack.get).size < 2 + (← u.fence.get) then underflow u
  let state ← pop u
  let inst := (← u.stack.get).back!
  if let some f ← tryAttr inst "__setstate__" then
    discard <| call f #[state]
    return
  let (state, slots) := match state.prim with | .tuple #[a, b] => (a, b) | _ => (state, Value.unbound)
  if !(state matches .none) then
    let .dict r := state.prim | uErr "state is not a dictionary"
    let d ← getattr inst "__dict__"
    -- the names of attributes are interned
    for (k, v) in (← rdDict r).items do setitem d (match k with | .str n | .wide n => mkText (interned n) | _ => k) v
  if !(slots matches .unbound) then
    let .dict r := slots.prim | uErr "slot state is not a dictionary"
    for (k, v) in (← rdDict r).items do
      let some n := k.prim.text? | typeError s!"attribute name must be string, not '{← typeName k}'"
      setattr inst n v
def newobj (u : Up) (ex : Bool) : M Unit := do
  let kw ← if ex then pop u else pure Value.unbound
  let args ← pop u
  let c ← pop u
  let op := if ex then "NEWOBJ_EX" else "NEWOBJ"
  if !isClsV c then uErr s!"{op} class argument must be a type, not {← typeName c}"
  let .tuple a := args.prim | uErr s!"{op} args argument must be a tuple, not {← typeName args}"
  let mut named : Kw := #[]
  if ex then
    let .dict r := kw.prim | uErr s!"{op} kwargs argument must be a dict, not {← typeName kw}"
    for (k, v) in (← rdDict r).items do
      named := named.push (← argName k, v)
  push u (← callNamed (← getattr c "__new__") (#[c] ++ a) named)
def persistent (u : Up) (self pid : Value) : M Unit := do
  let (f, me) ← u.pers.get
  push u (← if me then call f #[self, pid] else call f #[pid])
def hasPers (u : Up) : M Unit := do
  if (← u.pers.get).1 matches .unbound then
    uErr "A load persistent id instruction was encountered, but no persistent_load function was specified."

/-- `n` bytes from `i`, if they are ASCII. -/
@[extern c inline "({ const uint8_t* s_ = lean_sarray_cptr(#1) + #2; size_t n_ = #3, i_ = 0; while (i_ < n_ && s_[i_] < 0x80) i_++; lean_object* o_ = lean_box(0); if (i_ == n_) { o_ = lean_alloc_ctor(1, 1, 0); lean_ctor_set(o_, 0, lean_mk_string_unchecked((const char*)s_, n_, n_)); } o_; })"]
private opaque asciiPrim (b : @& ByteArray) (i n : USize) : Option String

/-- Where the usual instructions were left, all others being for `load`. -/
structure Usual where
  pos : Nat
  stack : Array Value
  marks : Array Nat
  fence : Nat
  memo : Array Value

/-- Carry out usual instructions on usual objects, as many as there are in a row. Stops before an instruction that is not one, that lacks
something, or that could run Python code. -/
partial def usual (deep : @& Cell Nat) (b : @& ByteArray) (pos : Nat) (st : Array Value) (marks : Array Nat) (fence : Nat) (memo : Array Value) : M Usual := do
  -- enough for each fixed operand
  if b.size < pos + 10 then return ⟨pos, st, marks, fence, memo⟩
  let at_ (i : Nat) : Nat := (b.get! (pos + i)).toNat
  match b.get! pos with
  | 0x4B => usual deep b (pos + 2) (st.push (.int (at_ 1))) marks fence memo
  | 0x4D => usual deep b (pos + 3) (st.push (.int (at_ 1 + 256 * at_ 2 : Nat))) marks fence memo
  | 0x4A =>
    let n := at_ 1 + 256 * at_ 2 + 65536 * at_ 3 + 16777216 * at_ 4
    usual deep b (pos + 5) (st.push (.int (if n < 0x80000000 then n else (n : Int) - 0x100000000))) marks fence memo
  | 0x47 => usual deep b (pos + 9) (st.push (.float (ofRawBits (readNat b (pos + 1) 8 true).toUInt64))) marks fence memo
  | 0x8C =>
    let n := at_ 1
    if b.size < pos + 2 + n then return ⟨pos, st, marks, fence, memo⟩
    match asciiPrim b (pos + 2).toUSize n.toUSize with
    | some s => usual deep b (pos + 2 + n) (st.push (mkText s)) marks fence memo
    | none => return ⟨pos, st, marks, fence, memo⟩
  | 0x58 =>
    let n := at_ 1 + 256 * at_ 2 + 65536 * at_ 3 + 16777216 * at_ 4
    if b.size < pos + 5 + n then return ⟨pos, st, marks, fence, memo⟩
    match asciiPrim b (pos + 5).toUSize n.toUSize with
    | some s => usual deep b (pos + 5 + n) (st.push (mkText s)) marks fence memo
    | none => return ⟨pos, st, marks, fence, memo⟩
  | 0x71 =>
    if st.size ≤ fence || at_ 1 != memo.size then return ⟨pos, st, marks, fence, memo⟩
    let v := st.back!
    usual deep b (pos + 2) st marks fence (memo.push v)
  | 0x72 =>
    if st.size ≤ fence || at_ 1 + 256 * at_ 2 + 65536 * at_ 3 + 16777216 * at_ 4 != memo.size then return ⟨pos, st, marks, fence, memo⟩
    let v := st.back!
    usual deep b (pos + 5) st marks fence (memo.push v)
  | 0x4E => usual deep b (pos + 1) (st.push .none) marks fence memo
  | 0x88 => usual deep b (pos + 1) (st.push (.bool true)) marks fence memo
  | 0x89 => usual deep b (pos + 1) (st.push (.bool false)) marks fence memo
  | 0x94 =>
    if st.size ≤ fence then return ⟨pos, st, marks, fence, memo⟩
    let v := st.back!
    usual deep b (pos + 1) st marks fence (memo.push v)
  | 0x68 => match memo.getD (at_ 1) .unbound with
    | .unbound => return ⟨pos, st, marks, fence, memo⟩
    | v => usual deep b (pos + 2) (st.push v) marks fence memo
  | 0x6A => match memo.getD (at_ 1 + 256 * at_ 2 + 65536 * at_ 3 + 16777216 * at_ 4) .unbound with
    | .unbound => return ⟨pos, st, marks, fence, memo⟩
    | v => usual deep b (pos + 5) (st.push v) marks fence memo
  | 0x29 => usual deep b (pos + 1) (st.push (.tuple #[])) marks fence memo
  | 0x85 => if st.size < fence + 1 then return ⟨pos, st, marks, fence, memo⟩ else usual deep b (pos + 1) (tup 1 st) marks fence memo
  | 0x86 => if st.size < fence + 2 then return ⟨pos, st, marks, fence, memo⟩ else usual deep b (pos + 1) (tup 2 st) marks fence memo
  | 0x87 => if st.size < fence + 3 then return ⟨pos, st, marks, fence, memo⟩ else usual deep b (pos + 1) (tup 3 st) marks fence memo
  | 0x5D => usual deep b (pos + 1) (st.push (← mkList #[])) marks fence memo
  | 0x7D => usual deep b (pos + 1) (st.push (.dict (← mkU Dict.empty))) marks fence memo
  | 0x28 => let n := st.size; markAt deep marks.size; usual deep b (pos + 1) st (marks.push n) n memo
  | 0x74 => match marks.back? with
    | some i =>
      if i > st.size then return ⟨pos, st, marks, fence, memo⟩
      let marks := marks.pop
      let t := st.extract i st.size
      usual deep b (pos + 1) ((st.shrink i).push (.tuple t)) marks (marks.back?.getD 0) memo
    | none => return ⟨pos, st, marks, fence, memo⟩
  | 0x61 =>
    if st.size ≤ fence + 1 then return ⟨pos, st, marks, fence, memo⟩
    match st[st.size - 2]! with
    | .list r =>
      let v := st.back!
      (r.ref (Array Value)).modify (·.push v)
      usual deep b (pos + 1) st.pop marks fence memo
    | _ => return ⟨pos, st, marks, fence, memo⟩
  | 0x65 => match below, st[below - 1]?.getD .unbound with
    | 0, _ => return ⟨pos, st, marks, fence, memo⟩
    | i, .list r =>
      let marks := marks.pop
      let xs := st.extract i st.size
      (r.ref (Array Value)).modify fun a => if a.isEmpty then xs else a ++ xs
      usual deep b (pos + 1) (st.shrink i) marks (marks.back?.getD 0) memo
    | _, _ => return ⟨pos, st, marks, fence, memo⟩
  | 0x73 =>
    if st.size ≤ fence + 2 then return ⟨pos, st, marks, fence, memo⟩
    match st[st.size - 3]! with
    | .dict r => if ← fill r (st.size - 2) st then usual deep b (pos + 1) (st.shrink (st.size - 2)) marks fence memo else return ⟨pos, st, marks, fence, memo⟩
    | _ => return ⟨pos, st, marks, fence, memo⟩
  | 0x75 => match below, st[below - 1]?.getD .unbound with
    | 0, _ => return ⟨pos, st, marks, fence, memo⟩
    | i, .dict r =>
      if ← fill r i st then
        let marks := marks.pop
        usual deep b (pos + 1) (st.shrink i) marks (marks.back?.getD 0) memo
      else return ⟨pos, st, marks, fence, memo⟩
    | _, _ => return ⟨pos, st, marks, fence, memo⟩
  | 0x95 =>
    -- the data of a frame must be there
    let n := readNat b (pos + 1) 8
    if b.size < pos + 9 + n then return ⟨pos, st, marks, fence, memo⟩ else usual deep b (pos + 9) st marks fence memo
  | _ => return ⟨pos, st, marks, fence, memo⟩
where
  /-- The last mark, if it has something under it since the mark before; 0 otherwise. -/
  below : Nat := match marks.back? with
    | some i => if i ≤ st.size && i > (if marks.size < 2 then 0 else marks[marks.size - 2]!) then i else 0
    | none => 0
  -- the last `n` as a tuple. `usual` calls only itself, and at the end of its cases: a loop, whatever the number of instructions
  tup (n : Nat) (st : Array Value) : Array Value :=
    let k := st.size - n
    let t := st.extract k st.size
    (st.shrink k).push (.tuple t)
  /-- Keys and values from `i` on, into an empty dict; false if a key is neither a text nor an integer. -/
  fill (r : U) (i : Nat) (st : @& Array Value) : M Bool := do
    if (st.size - i) % 2 != 0 || (← rdDict r).live != 0 then return false
    for k in [0:(st.size - i) / 2] do if !(st[i + 2 * k]! matches .str _ | .wide _ | .int _) then return false
    dictFill r st i.toUSize
    return true

/-- `usual` from where the unpickler is, unless its memo has holes. -/
def quick (u : Up) : M Unit := do
  let m ← u.memo.get
  if !m.far.isEmpty || m.used != m.arr.size then return
  let b ← u.buf.get
  let pos ← u.pos.get
  if b.size < pos + 10 then return
  let memo ← u.memo.modifyGet fun m => (m.arr, {})
  let st ← u.stack.modifyGet fun a => (a, #[])
  let marks ← u.marks.modifyGet fun a => (a, #[])
  let ⟨pos, st, marks, fence, memo⟩ ← usual u.deep b pos st marks (← u.fence.get) memo
  u.pos.set pos
  u.stack.set st
  u.marks.set marks
  u.fence.set fence
  let used := memo.size
  repeat if used > (← u.room.get) then roomFor u (← u.room.get) else break
  u.memo.set { arr := memo, used }

def load (u : Up) (self : Value) : M Value := do
  u.stack.set #[]
  u.marks.set #[]
  u.fence.set 0
  u.proto.set 0
  let find ← finder self
  let cls (m g : Value) : M Value := match find with | some f => call f #[m, g] | none => findClass u m g
  let decode (b : ByteArray) : M Value := do
    let e ← u.encoding.get
    if e == "bytes" then return .bytes b else return mkText (← decodeB b e (← u.errors.get))
  let binstr (k : Nat) : M Unit := do
    let n ← nat u k
    push u (← decode (← bytes u n))
  let binuni (k : Nat) : M Unit := do
    let n ← nat u k
    if n > 9223372036854775807 then raise "OverflowError" "BINUNICODE exceeds system's maximum size of 9223372036854775807 bytes"
    push u (mkText (← decUtf8 (← bytes u n) "surrogatepass").1)
  let binbytes (k : Nat) : M Unit := do
    let n ← nat u k
    tooLong "BINBYTES" n
    push u (.bytes (← readInto u n))
  let long (k : Nat) : M Unit := do
    let n ← nat u k
    if k == 4 && n ≥ 0x80000000 then uErr "LONG pickle has negative byte count"
    let b ← bytes u n
    push u (.int (if n == 0 then 0 else readInt b 0 n))
  let tup (n : Nat) : M Unit := do
    let k := (← u.stack.get).size
    if k < n || k - n < (← u.fence.get) then underflow u
    push u (.tuple (← popFrom u (k - n)))
  let get (i : Int) : M Unit := do
    let m ← u.memo.get
    match if i < 0 then none else m.get? i.toNat with
    | some v => push u v
    | none => uErr s!"Memo value not found at index {i}"
  let put (i : Int) (v : Value) : M Unit := do
    if i < 0 then valueError "negative PUT argument"
    if i > 9223372036854775807 then raise "OverflowError" "Python int too large to convert to C ssize_t"
    if i > 0x1000000000000 then outOfMemory
    roomFor u i.toNat
    u.memo.modify (·.put i.toNat v)
  let ext (k : Nat) : M Unit := do
    let e ← envC.get
    let c := readInt ((← bytes u k) ++ (if k < 4 then ⟨#[0, 0]⟩ else .empty)) 0 (if k < 4 then k + 2 else 4)
    if c ≤ 0 then uErr "EXT specifies code <= 0"
    if let some x ← look e.extCache (.int c) then return ← push u x
    let some pr ← look e.invReg (.int c) | valueError s!"unregistered extension code {c}"
    let bad {α : Type} : M α := valueError s!"_inverted_registry[{c}] isn't a 2-tuple of strings"
    let .tuple #[m, g] := pr.prim | bad
    if !((m.prim matches .str _ | .wide _) && (g.prim matches .str _ | .wide _)) then bad
    let x ← cls m g
    if let .dict r := e.extCache then dictSetR r (.int c) x
    push u x
  repeat
    quick u
    let i ← try take u 1 catch e => if ← isInstance e (← envC.get).unpickling then raise "EOFError" "Ran out of input" else throw e
    let op := (← u.buf.get).get! i
    match op with
    | 0x4E => push u .none
    | 0x4A => push u (.int (readInt (← bytes u 4) 0 4))
    | 0x4B => push u (.int (← nat u 1))
    | 0x4D => push u (.int (← nat u 2))
    | 0x49 => push u (← loadInt (← line u))
    | 0x4C =>
      let l ← line u
      let long := l.size > 0 && l.get! (l.size - 1) == 0x4C
      -- the letter becomes the end of the text
      if long then u.lined.set l.size
      let l := if long then l.extract 0 (l.size - 1) else l
      let s := latin1' l
      match parseInt? s 0 with
      | some n => push u (.int n)
      | none => valueError s!"invalid literal for int() with base 0: {← reprV (mkText s)}"
    | 0x8A => long 1
    | 0x8B => long 4
    | 0x46 =>
      let s := latin1' (← line u)
      match if s.any (fun c => c == '_' || isSpace c) then none else parseFloat? s with
      | some f =>
        if f.isInf && s.any Char.isDigit then raise "OverflowError" s!"value too large to convert to float: '{s}\n'"
        push u (.float f)
      | none => valueError "could not convert string to float"
    | 0x47 => push u (.float (ofRawBits (readNat (← bytes u 8) 0 8 true).toUInt64))
    | 0x43 => binbytes 1
    | 0x42 => binbytes 4
    | 0x8E => binbytes 8
    | 0x96 =>
      let n ← nat u 8
      tooLong "BYTEARRAY8" n
      push u (.bytearray (← mkU (← readInto u n)))
    | 0x97 =>
      let b ← u.buffers.get
      if b matches .unbound then uErr "pickle stream refers to out-of-band data but no *buffers* argument was given"
      let some x ← next? b | uErr "not enough out-of-band buffers"
      push u x
    | 0x98 =>
      let v ← top u
      let some m ← bufOf? v | typeError s!"memoryview: a bytes-like object is required, not '{← typeName v}'"
      if !m.ro then
        discard <| pop u
        push u (.mview (← mkU { m with ro := true, hash := none, guard := none }))
    | 0x53 =>
      let l ← line u 0
      let q := if l.size > 0 then l.get! 0 else 0
      if l.size < 2 || q != l.get! (l.size - 1) || (q != 39 && q != 34) then uErr "the STRING opcode argument must be quoted"
      let (b, warn) ← bytesUnescape (l.extract 1 (l.size - 1)) "strict"
      if let some w := warn then issue "DeprecationWarning" w.message 1
      push u (← decode b)
    | 0x55 => binstr 1
    | 0x54 => binstr 4
    | 0x56 =>
      let l ← line u 1
      push u (mkText (← decEscape l "strict" true true).1)
    | 0x8C => binuni 1
    | 0x58 => binuni 4
    | 0x8D => binuni 8
    | 0x29 => push u (.tuple #[])
    | 0x85 => tup 1
    | 0x86 => tup 2
    | 0x87 => tup 3
    | 0x74 => let i ← marker u; push u (.tuple (← popFrom u i))
    | 0x5D => push u (← mkList #[])
    | 0x6C => let i ← marker u; push u (← mkList (← popFrom u i))
    | 0x7D => push u (← newDict Dict.empty)
    | 0x64 =>
      let i ← marker u
      let xs ← popFrom u i
      if xs.size % 2 != 0 then uErr "odd number of items for DICT"
      let r ← mkU Dict.empty
      dictFill r xs
      push u (.dict r)
    | 0x8F => push u (← call setT #[])
    | 0x90 =>
      let i ← marker u
      let n := (← u.stack.get).size
      if i > n || i ≤ (← u.fence.get) then underflow u
      if i != n then
        let xs ← popFrom u i
        let s := (← u.stack.get).back!
        if s.prim matches .set _ then discard <| call (← getattr setT "update") #[s, .tuple xs]
        else
          let f ← getattr s "add"
          for x in xs do discard <| call f #[x]
    | 0x91 => let i ← marker u; push u (← call fsetT #[.tuple (← popFrom u i)])
    | 0x6F =>
      let i ← marker u
      if (← u.stack.get).size < i + 1 then underflow u
      let args ← popFrom u (i + 1)
      push u (← instantiate (← pop u) args)
    | 0x69 =>
      let i ← marker u
      let m ← ascii (← line u)
      let g ← ascii (← line u)
      let c ← cls (mkText m) (mkText g)
      push u (← instantiate c (← popFrom u i))
    | 0x81 => newobj u false
    | 0x92 => newobj u true
    | 0x63 =>
      let m := (← decUtf8 (← line u) "strict").1
      let g := (← decUtf8 (← line u) "strict").1
      push u (← cls (mkText m) (mkText g))
    | 0x93 =>
      let g ← pop u
      let m ← pop u
      if !((m matches .str _ | .wide _) && (g matches .str _ | .wide _)) then uErr "STACK_GLOBAL requires str"
      push u (← cls m g)
    | 0x50 =>
      hasPers u
      let l ← line u 1
      if l.data.any (· ≥ 128) then uErr "persistent IDs in protocol 0 must be ASCII strings"
      persistent u self (mkText (latin1' l))
    | 0x51 =>
      hasPers u
      persistent u self (← pop u)
    | 0x30 =>
      let n := (← u.stack.get).size
      if (← u.marks.get).back? == some n then discard <| marker u else discard <| pop u
    | 0x31 => let i ← marker u; u.stack.modify (·.shrink i)
    | 0x32 => push u (← top u)
    | 0x67 => get (← natIndex (← line u))
    | 0x68 => get (← nat u 1)
    | 0x6A => get (← nat u 4)
    | 0x82 => ext 1
    | 0x83 => ext 2
    | 0x84 => ext 4
    | 0x70 =>
      let l ← line u
      let v ← top u
      put (← natIndex l) v
    | 0x71 => let i ← nat u 1; put i (← top u)
    | 0x72 => let i ← nat u 4; put i (← top u)
    | 0x94 => let v ← top u; roomFor u (← u.memo.get).used; u.memo.modify fun m => m.put m.used v
    | 0x61 =>
      let n := (← u.stack.get).size
      if n ≤ (← u.fence.get) + 1 then underflow u
      append u (n - 1)
    | 0x65 => let i ← marker u; append u i
    | 0x73 =>
      let n := (← u.stack.get).size
      if n < 2 then underflow u
      setItems u (n - 2)
    | 0x75 => let i ← marker u; setItems u i
    | 0x62 => build u
    | 0x28 =>
      let n := (← u.stack.get).size
      markAt u.deep (← u.marks.get).size
      u.marks.modify (·.push n)
      u.fence.set n
    | 0x52 =>
      let args ← pop u
      let f ← pop u
      let .tuple a := args.prim | typeError "argument list must be a tuple"
      push u (← call f a)
    | 0x80 =>
      let i ← nat u 1
      if i > 5 then valueError s!"unsupported pickle protocol: {i}"
      u.proto.set i
    | 0x95 =>
      let n ← nat u 8
      if n > 9223372036854775807 then raise "OverflowError" "FRAME length exceeds system's maximum of 9223372036854775807 bytes"
      u.pos.set (← take u n)
    | 0x88 => push u (.bool true)
    | 0x89 => push u (.bool false)
    | 0x2E => break
    | c =>
      let n := c.toNat
      let h := String.ofList (Nat.toDigits 16 n)
      uErr s!"invalid load key, '{if 0x20 ≤ n && n ≤ 0x7E && n != 39 && n != 92 then String.singleton (Char.ofNat n) else "\\x" ++ rep '0' (2 - h.length) ++ h}'."
  if !((← u.read.get) matches .unbound) then settle u
  pop u

def openFile (u : Up) (file : Value) : M Unit := do
  let get (n : String) : M Value := do return (← tryAttr file n).getD .unbound
  let pk ← get "peek"
  let ri ← get "readinto"
  let rd ← get "read"
  let rl ← get "readline"
  if (rd matches .unbound) || (rl matches .unbound) then typeError "file must have 'read' and 'readline' attributes"
  u.peek.set pk
  u.readinto.set ri
  u.read.set rd
  u.readline.set rl
/-- Arguments `fix_imports`, `encoding`, `errors` and `buffers`. -/
def options (u : Up) (a : Array Value) : M Unit := do
  u.fix.set (← truthy (dUnb a[0]! (.bool true)))
  let str (v : Value) (n dflt : String) : M String := do
    match v with
    | .unbound => return dflt
    | _ =>
      let some s := v.prim.text? | typeError s!"argument '{n}' must be str, not {← typeName v}"
      return s
  u.encoding.set (← str a[1]! "encoding" "ASCII")
  u.errors.set (← str a[2]! "errors" "strict")
  u.buffers.set (← match a[3]! with | .none | .unbound => pure Value.unbound | b => getIter b)

/-- A method found on the object itself is kept without it. -/
def methodRef (self : Value) (name : String) : M (Value × Bool) := do
  match ← tryAttr self name with
  | none => return (.unbound, false)
  | some m@(.meth s f _) => return if (← s.is self) then (f, true) else (m, false)
  | some f => return (f, false)

initialize do
  -- PickleBuffer
  regNew bufT "object, /" fun cls a => do
    let v := a[0]!
    let some m ← bufOf? v | typeError s!"a bytes-like object is required, not '{← typeName v}'"
    mkInst cls ({ obj := v, view := some m } : PBuf)
  regS bufT "raw" "" fun v _ => do
    let (_, m) ← pbuf v
    if !m.cContig && !m.fContig && m.nbytes != 0 then raise "BufferError" "cannot extract raw buffer from non-contiguous buffer"
    return .mview (← mkU (rawView m))
  regS bufT "release" "" fun v _ => do
    (← payload PBuf v).set { obj := .unbound, view := none }
    return .none
  regBuffer bufT true (fun v => do
    let (o, _) ← pbuf v
    match ← bufOf? o with
    | some m => return m
    | none => typeError s!"a bytes-like object is required, not '{← typeName o}'")
  -- Pickler
  let t := picklerT
  let pk (v : Value) : M Pk := do (← payload Pk v).get
  let up (v : Value) : M Up := do (← payload Up v).get
  regStatic t "__new__" fun a _ => do mkInst a[0]! (← newPk)
  regS t "__init__" "file, protocol=, fix_imports=, buffer_callback=" fun v a => do
    let p ← pk v
    if ← p.ready.get then
      p.most.set 0
      p.memo.set {}
      p.write.set .unbound
      p.pers.set (.unbound, false)
      p.table.set .unbound
      p.callback.set .unbound
    p.ready.set false
    setProto p a[1]! (← truthy (dUnb a[2]! (.bool true)))
    setFile p a[0]!
    setCallback p a[3]!
    p.out.set .empty
    p.buffer.set true
    p.fast.set 0
    p.nesting.set 0
    p.fastMemo.set {}
    p.pers.set (← methodRef v "persistent_id")
    p.table.set ((← tryAttr v "dispatch_table").getD .unbound)
    p.ready.set true
    return .none
  regS t "dump" "obj, /" fun v a => do
    let p ← pk v
    if (← p.write.get) matches .unbound then pErr s!"Pickler.__init__() was not called by {← typeName v}.__init__()"
    p.out.set .empty
    dump p v a[0]!
    flush p
    return .none
  regS t "clear_memo" "" fun v _ => do forget (← pk v); return .none
  let int (n : String) (c : Pk → Cell Int) : BaseIO Unit :=
    regGet t n (fun v => do return .int (← (c (← pk v)).get)) (some fun v x => do
      if x matches .unbound then typeError "can't delete numeric/char attribute"
      (c (← pk v)).set (← index x)) (member := true)
  int "bin" (·.bin)
  int "fast" (·.fast)
  regGet t "dispatch_table" (fun v => do
    match ← (← pk v).table.get with
    | .unbound => raise "AttributeError" s!"'{← typeName v}' object has no attribute 'dispatch_table'"
    | d => return d) (some fun v x => do
      let c := (← pk v).table
      if (x matches .unbound) && ((← c.get) matches .unbound) then raise "AttributeError" "dispatch_table"
      c.set x) (member := true)
  let noDel (x : Value) : M Unit := do if x matches .unbound then typeError "attribute deletion is not supported"
  let ref (t : Value) (n : String) (what : String) (c : Value → M (Cell (Value × Bool))) : BaseIO Unit :=
    regGet t n (fun v => do
      match ← (← c v).get with
      | (.unbound, _) => raise "AttributeError" n
      | (f, true) => return .meth v f
      | (f, false) => return f) (some fun v x => do
        noDel x
        if !(← isCallable x) then typeError s!"{n} must be a callable taking {what} argument"
        (← c v).set (x, false))
  ref t "persistent_id" "one" fun v => do return (← pk v).pers
  regGet t "memo" (fun v => do mkInst pMemoT (← mkCell v)) (some fun v x => do
    noDel x
    let p ← pk v
    if isCls (typeOf x) pMemoT then
      let q ← pk (← (← (← payload (Cell Value) x).get).get)
      p.most.set (← q.most.get)
      p.memo.set (← q.memo.get)
    else
      let .dict r := x.prim | typeError s!"'memo' attribute must be a PicklerMemoProxy object or dict, not {← typeName x}"
      let mut m : Std.HashMap Nat (Nat × Value) := {}
      for (_, y) in (← rdDict r).items do
        let .tuple #[i, o] := y.prim | typeError "'memo' values must be 2-item tuples"
        m := m.insert (← idOf o) ((← ssize i).toNat, o)
      p.most.set 0
      p.memo.set m)
  regS t "__sizeof__" "" fun v _ => do
    let p ← pk v
    let memo := memoRoom (max (← p.most.get) (← p.memo.get).size)
    let buffer ← if ← p.buffer.get then pure (33 + max 4096 (← p.out.get).size) else pure 0
    return .int ((← sizesOf (typeOf v)).1 + 32 + 16 * memo + buffer : Nat)
  -- views of the memos
  let owner (v : Value) : M Value := do (← (← payload (Cell Value) v).get).get
  let copyP (v : Value) : M Value := do
    let r ← mkU Dict.empty
    for (k, (i, o)) in ((← (← pk (← owner v)).memo.get).toArray.qsort fun a b => a.2.1 < b.2.1) do dictSetR r (.int k) (.tuple #[.int i, o])
    return .dict r
  let copyU (v : Value) : M Value := do
    let r ← mkU Dict.empty
    let m ← (← up (← owner v)).memo.get
    for h : i in [0:m.arr.size] do if !(m.arr[i] matches .unbound) then dictSetR r (.int i) m.arr[i]
    for (k, x) in m.far.toArray.qsort (fun a b => a.1 < b.1) do dictSetR r (.int k) x
    return .dict r
  regS pMemoT "clear" "" fun v _ => do forget (← pk (← owner v)); return .none
  regS uMemoT "clear" "" fun v _ => do (← up (← owner v)).memo.set {}; return .none
  for (t, f) in [(pMemoT, copyP), (uMemoT, copyU)] do
    regS t "copy" "" fun v _ => f v
    regS t "__reduce__" "" fun v _ => do return .tuple #[dictT, .tuple #[← f v]]
    regV t "__hash__" .none
  -- Unpickler
  let t := unpicklerT
  regStatic t "__new__" fun a _ => do mkInst a[0]! (← newUp)
  regS t "__init__" "file, *, fix_imports=, encoding=, errors=, buffers=" fun v a => do
    let u ← up v
    u.buf.set .empty
    u.pos.set 0
    u.taken.set 0
    u.room.set 32
    u.memo.set {}
    u.pers.set (.unbound, false)
    u.read.set .unbound
    openFile u a[0]!
    options u (a.extract 1 5)
    u.pers.set (← methodRef v "persistent_load")
    u.proto.set 0
    u.ready.set true
    return .none
  regS t "load" "" fun v _ => do
    let u ← up v
    if (← u.read.get) matches .unbound then uErr s!"Unpickler.__init__() was not called by {← typeName v}.__init__()"
    load u v
  regS t "__sizeof__" "" fun v _ => do
    let u ← up v
    return .int ((← sizesOf (typeOf v)).1 + 8 * (← u.room.get) + 8 * (← u.deep.get) + (← u.lined.get) + (← u.encoding.get).utf8ByteSize + (← u.errors.get).utf8ByteSize + 2 : Nat)
  regS t "find_class" "module_name, global_name, /" fun v a => do findClass (← up v) a[0]! a[1]!
  ref t "persistent_load" "one" fun v => do return (← up v).pers
  regGet t "memo" (fun v => do mkInst uMemoT (← mkCell v)) (some fun v x => do
    noDel x
    let u ← up v
    if isCls (typeOf x) uMemoT then
      let q ← up (← (← (← payload (Cell Value) x).get).get)
      u.room.set (← q.room.get)
      u.memo.set (← q.memo.get)
    else
      let .dict r := x.prim | typeError s!"'memo' attribute must be an UnpicklerMemoProxy object or dict, not {← typeName x}"
      let mut m : Memo := {}
      for (k, y) in (← rdDict r).items do
        if !(k.prim matches .int _ | .bool _) then typeError "memo key must be integers"
        let i ← ssize k
        if i < 0 then valueError "memo key must be positive integers."
        m := m.put i.toNat y
      u.room.set (← rdDict r).live
      u.memo.set m)
  defMod "_pickle" do
    let compatM ← importModule "_compat_pickle"
    let copyreg ← importModule "copyreg"
    if (← envC.get).pickling matches .none then
      let mk (name : String) (base : Value) : M Value := do call typeT #[mkText name, .tuple #[base], .dict (← mkU (Dict.ofStrs [("__module__", Value.lit "_pickle")]))]
      let base ← mk "PickleError" (excT "Exception")
      let pickling ← mk "PicklingError" base
      let unpickling ← mk "UnpicklingError" base
      envC.modify ({ · with base, pickling, unpickling })
    let dict (m : Value) (mod n : String) : M Value := do
      let d ← getattr m n
      if !(d matches .dict _) then raise "RuntimeError" s!"{mod}.{n} should be a dict, not {← typeName d}"
      return d
    let e ← envC.get
    envC.set { e with
      dispatch := ← dict copyreg "copyreg" "dispatch_table"
      extReg := ← dict copyreg "copyreg" "_extension_registry"
      extCache := ← dict copyreg "copyreg" "_extension_cache"
      invReg := ← dict copyreg "copyreg" "_inverted_registry"
      names23 := ← dict compatM "_compat_pickle" "NAME_MAPPING"
      imports23 := ← dict compatM "_compat_pickle" "IMPORT_MAPPING"
      names32 := ← dict compatM "_compat_pickle" "REVERSE_NAME_MAPPING"
      imports32 := ← dict compatM "_compat_pickle" "REVERSE_IMPORT_MAPPING"
      encode := ← getattr (← importModule "codecs") "encode"
      getattr := ← getattr (.module builtinsD) "getattr"
      partial_ := ← getattr (← importModule "functools") "partial" }
    let f := fnS "_pickle"
    let l ← mkCell #[
      ← f "dump" "obj, file, protocol=, *, fix_imports=, buffer_callback=" fun a => do
        let p ← newPk
        setProto p a[2]! (← truthy (dUnb a[3]! (.bool true)))
        setFile p a[1]!
        setCallback p a[4]!
        dump p .unbound a[0]!
        flush p
        return .none,
      ← f "dumps" "obj, protocol=, *, fix_imports=, buffer_callback=" fun a => do
        let p ← newPk
        setProto p a[1]! (← truthy (dUnb a[2]! (.bool true)))
        setCallback p a[3]!
        dump p .unbound a[0]!
        return .bytes (← p.out.get),
      ← f "load" "file, *, fix_imports=, encoding=, errors=, buffers=" fun a => do
        let u ← newUp
        openFile u a[0]!
        options u (a.extract 1 5)
        load u .unbound,
      ← f "loads" "data, /, *, fix_imports=, encoding=, errors=, buffers=" fun a => do
        let u ← newUp
        discard <| input u a[0]!
        options u (a.extract 1 5)
        load u .unbound]
    return (← l.get).toList ++ [("PickleBuffer", bufT), ("Pickler", picklerT), ("Unpickler", unpicklerT), ("PickleError", e.base), ("PicklingError", e.pickling),
      ("UnpicklingError", e.unpickling), ("__doc__", .lit "Optimized C implementation for the Python pickle module.")]

end LeanPython.VM.PickleMod
