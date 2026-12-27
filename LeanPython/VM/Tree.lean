/- Compiled code as bytes: what starts the library without compiling it again. `encode` writes a code object with
its source, `decode` reads it; the body of a function is only read when it is called for the first time.
Kept in files of a cache directory, for the library and for the modules that have a `.pyc` file: those are CPython's
format, which takes five times longer to read. -/
import PythonLib.Embed
import LeanPython.VM.Compile
set_option autoImplicit false

namespace LeanPython.VM.Tree
open LeanPython.AST (BinOp CmpOp UnaryOp)

/-- Hash of the files that decide what the bytes mean: other versions do not read them. -/
def version : UInt64 := UInt64.ofNat (files_hash% "Code.lean" "Compile.lean" "Fast.lean" "Parse.lean" "Points.lean" "Symtab.lean" "Syntax.lean" "Tokens.lean" "Tree.lean" "Unparse.lean")

-- ============================================================
-- Writing
-- ============================================================

/-- Fails on what cannot be written: bytecode, unknown constants. -/
abbrev Put := EIO Unit Unit

structure W where
  out : Cell ByteArray
  strs : Cell (Std.HashMap String Nat × Array String)
  /-- Constants by their bytes. -/
  vals : Cell (Std.HashMap ByteArray Nat × Array ByteArray)
  /-- Code objects by address. -/
  codes : Cell (Std.HashMap USize Nat × Array ByteArray)
  /-- The code objects that the body being written refers to, by their numbers. -/
  kids : Cell (Array Nat)

@[inline] def W.byte (w : W) (b : UInt8) : Put := w.out.modify (·.push b)
partial def varint (o : ByteArray) (n : Nat) : ByteArray := if n < 128 then o.push n.toUInt8 else varint (o.push (n % 128 + 128).toUInt8) (n / 128)
def putNat (w : W) (n : Nat) : Put := w.out.modify (varint · n)
/-- A packed source range (see `packPos`). -/
def putPos (w : W) (p : Nat) : Put := do
  let (l, _, c, ec) := unpackPos p
  putNat w l; putNat w ((p >>> 32) % 1048576); putNat w c; putNat w ec
def putStr (w : W) (s : String) : Put := do
  let (m, xs) ← w.strs.get
  match m[s]? with
  | some i => putNat w i
  | none =>
    w.strs.set default
    w.strs.set (m.insert s xs.size, xs.push s)
    putNat w xs.size
def putNm (w : W) (n : Nm) : Put := putStr w n.s
def putBool (w : W) (b : Bool) : Put := w.byte (if b then 1 else 0)
def putChar (w : W) (c : Char) : Put := putNat w c.toNat
@[specialize] def putArray {α : Type} (f : W → α → Put) (w : W) (xs : Array α) : Put := do putNat w xs.size; for x in xs do f w x
@[specialize] def putOption {α : Type} (f : W → α → Put) (w : W) (x : Option α) : Put := do match x with | none => w.byte 0 | some x => w.byte 1; f w x
@[specialize] def putPair {α β : Type} (f : W → α → Put) (g : W → β → Put) (w : W) (x : α × β) : Put := do f w x.1; g w x.2

/-- The bytes that `x` writes, by themselves. -/
def W.apart (w : W) (x : Put) : EIO Unit ByteArray := do
  let old ← w.out.get
  w.out.set .empty
  x
  let b ← w.out.get
  w.out.set old
  return b
partial def putVal (w : W) (v : Value) : Put := do
  let b ← w.apart (body v)
  let (m, xs) ← w.vals.get
  match m[b]? with
  | some i => putNat w i
  | none =>
    w.vals.set default
    w.vals.set (m.insert b xs.size, xs.push b)
    putNat w xs.size
where
  body (v : Value) : Put := do
    match v with
    | .none => w.byte 0
    | .bool b => w.byte 1; putBool w b
    | .int n => w.byte (if n < 0 then 3 else 2); putNat w n.natAbs
    | .float f => w.byte 4; putNat w (rawBits f).toNat
    | .complex a b => w.byte 5; putNat w (rawBits a).toNat; putNat w (rawBits b).toNat
    | .str s | .wide s => w.byte 6; putStr w s
    | .bytes b => w.byte 7; putNat w b.size; w.out.modify (· ++ b)
    | .ellipsis => w.byte 8
    | .tuple xs => w.byte 9; putArray putVal w xs
    | .fset u => w.byte 10; putArray putVal w (constItems (← (u.ref PSet).get))
    | .cls u =>
      -- an exception that a construct handles by itself
      let n := (← (u.ref ClassData).get).name
      let same := match excT n with | .cls w => w.addr == u.addr | _ => false
      if !same then throw ()
      w.byte 11; putStr w n
    | .unbound => w.byte 12
    | _ => throw ()

def putBinOp (w : W) (x : BinOp) : Put := w.byte (match x with | .add => 0 | .sub => 1 | .mult => 2 | .matMult => 3 | .div => 4 | .mod => 5 | .pow => 6 | .lShift => 7 | .rShift => 8 | .bitOr => 9 | .bitXor => 10 | .bitAnd => 11 | .floorDiv => 12)
def putCmpOp (w : W) (x : CmpOp) : Put := w.byte (match x with | .eq => 0 | .notEq => 1 | .lt => 2 | .ltE => 3 | .gt => 4 | .gtE => 5 | .is_ => 6 | .isNot => 7 | .in_ => 8 | .notIn => 9)
def putUnaryOp (w : W) (x : UnaryOp) : Put := w.byte (match x with | .invert => 0 | .not_ => 1 | .uAdd => 2 | .uSub => 3)
def putIntr (w : W) (x : Intr) : Put := w.byte (match x with | .typeVar => 0 | .paramSpec => 1 | .typeVarTuple => 2 | .typeAlias => 3 | .setParams => 4 | .genericBase => 5 | .iter => 6 | .aiter => 7 | .anext => 8 | .aenter => 9 | .aexit => 10 | .excInfo => 11 | .display => 12)

mutual
partial def putE (w : W) : E → Put
  | .const v => do w.byte 0; putVal w v
  | .loc i name p => do w.byte 1; putNat w i; putStr w name; putPos w p
  | .take i => do w.byte 2; putNat w i
  | .glob n p => do w.byte 3; putNm w n; putPos w p
  | .name n slot p => do w.byte 4; putNm w n; (putOption putNat) w slot; putPos w p
  | .tuple es => do w.byte 5; (putArray putE) w es
  | .list es => do w.byte 6; (putArray putE) w es
  | .set p es => do w.byte 7; putPos w p; (putArray putE) w es
  | .dict p ps => do w.byte 8; putPos w p; (putArray (putPair (putOption putE) putE)) w ps
  | .bin p op a b => do w.byte 9; putPos w p; putBinOp w op; putE w a; putE w b
  | .un p op a => do w.byte 10; putPos w p; putUnaryOp w op; putE w a
  | .and_ p a b => do w.byte 11; putPos w p; putE w a; putE w b
  | .or_ p a b => do w.byte 12; putPos w p; putE w a; putE w b
  | .cmp p a rest => do w.byte 13; putPos w p; putE w a; (putArray (putPair putCmpOp putE)) w rest
  | .call p f args => do w.byte 14; putPos w p; putE w f; (putArray putE) w args
  | .callX p f args kw => do w.byte 15; putPos w p; putE w f; (putArray putE) w args; (putArray (putPair (putOption putStr) putE)) w kw
  | .meth p at_ o n args => do w.byte 16; putPos w p; putPos w at_; putE w o; putNm w n; (putArray putE) w args
  | .attr p o n => do w.byte 17; putPos w p; putE w o; putNm w n
  | .sub p o i => do w.byte 18; putPos w p; putE w o; putE w i
  | .slice a b c => do w.byte 19; putE w a; putE w b; putE w c
  | .ite c a b => do w.byte 20; putE w c; putE w a; putE w b
  | .star p e => do w.byte 21; putPos w p; putE w e
  | .comp p kind fresh gens elt val => do w.byte 22; putPos w p; putNat w kind; (putArray putNat) w fresh; (putArray putG) w gens; putE w elt; putE w val
  | .fstr ps => do w.byte 23; (putArray putE) w ps
  | .fmt p e conv spec => do w.byte 24; putPos w p; putE w e; (putOption putChar) w conv; (putOption putE) w spec
  | .walrus t e => do w.byte 25; putT w t; putE w e
  | .line p back e => do w.byte 26; putPos w p; putPos w back; putE w e
  | .super0 p cls self => do w.byte 27; putPos w p; (putOption putNat) w cls; (putOption putNat) w self
  | .fn code defaults kwDefaults ann => do w.byte 28; putKid w code; (putArray putE) w defaults; (putArray (putOption putE)) w kwDefaults; (putOption putE) w ann
  | .cls code p bases kw => do w.byte 29; putKid w code; putPos w p; (putArray putE) w bases; (putArray (putPair (putOption putStr) putE)) w kw
  | .annDict items => do w.byte 30; (putArray (putPair putStr putE)) w items
  | .intr p op args => do w.byte 31; putPos w p; putIntr w op; (putArray putE) w args
partial def putG (w : W) : G → Put
  | .mk p t it ifs => do putPos w p; putT w t; putE w it; (putArray putE) w ifs
partial def putT (w : W) : T → Put
  | .loc i => do w.byte 0; putNat w i
  | .glob n => do w.byte 1; putNm w n
  | .name n => do w.byte 2; putNm w n
  | .attr p o n => do w.byte 3; putPos w p; putE w o; putNm w n
  | .sub p o i => do w.byte 4; putPos w p; putE w o; putE w i
  | .seq p ts star => do w.byte 5; putPos w p; (putArray putT) w ts; (putOption putNat) w star
  | .drop => do w.byte 6
  | .at_ p t => do w.byte 7; putPos w p; putT w t
partial def putP (w : W) : P → Put
  | .val p e => do w.byte 0; putPos w p; putE w e
  | .cls p c pos names pats => do w.byte 1; putPos w p; putE w c; (putArray putP) w pos; (putArray putStr) w names; (putArray putP) w pats
  | .wild => do w.byte 2
  | .cap t p => do w.byte 3; putT w t; (putOption putP) w p
  | .or ps => do w.byte 4; (putArray putP) w ps
  | .seq p ps => do w.byte 5; putPos w p; (putArray putP) w ps
  | .star t => do w.byte 6; (putOption putT) w t
  | .map p keys pats rest => do w.byte 7; putPos w p; (putArray putE) w keys; (putArray putP) w pats; (putOption putT) w rest
partial def putS (w : W) : S → Put
  | .expr e => do w.byte 0; putE w e
  | .assign ts e => do w.byte 1; (putArray putT) w ts; putE w e
  | .aug t op e _ => do w.byte 2; putT w t; putBinOp w op; putE w e
  | .ret e => do w.byte 3; putE w e
  | .ite c a b => do w.byte 4; putE w c; putBlock w a; putBlock w b
  | .loop c body orelse => do w.byte 5; putE w c; putBlock w body; putBlock w orelse
  | .for_ p t it body orelse => do w.byte 6; putPos w p; putT w t; putE w it; putBlock w body; putBlock w orelse
  | .with_ p ctx t body => do w.byte 7; putPos w p; putE w ctx; (putOption putT) w t; putBlock w body
  | .try_ body hs orelse fin star => do w.byte 8; putBlock w body; (putArray putH) w hs; putBlock w orelse; putBlock w fin; putBool w star
  | .raise e cause => do w.byte 9; (putOption putE) w e; (putOption putE) w cause
  | .assert e msg => do w.byte 10; putE w e; (putOption putE) w msg
  | .del ts => do w.byte 11; (putArray putT) w ts
  | .import_ n full t => do w.byte 12; putStr w n; putBool w full; putT w t
  | .importFrom m level names => do w.byte 13; putStr w m; putNat w level; (putArray (putPair putStr putT)) w names
  | .importStar m level => do w.byte 14; putStr w m; putNat w level
  | .match_ e cases => do w.byte 15; putE w e; (putArray putC) w cases
  | .pass => do w.byte 16
  | .setupAnn => do w.byte 17
  | .brk => do w.byte 18
  | .cont => do w.byte 19
  | .yield_ t e => do w.byte 20; putT w t; putE w e
  | .yieldFrom t e await => do w.byte 21; putT w t; putE w e; putBool w await
  | .run _ => throw ()
partial def putH (w : W) : H → Put
  | .mk p type name body => do putPos w p; (putOption putE) w type; (putOption putT) w name; putBlock w body
partial def putC (w : W) : C → Put
  | .mk pos p guard body => do putNat w pos; putP w p; (putOption putE) w guard; putBlock w body
partial def putBlock (w : W) : Block → Put
  | .mk ss pos susp => do putArray putS w ss; putArray putPos w pos; putBool w susp
/-- A code object in a body: its place among those of that body, which keeps no other when it is read. -/
partial def putKid (w : W) (c : Code) : Put := do
  let n ← codeNo w c
  let ks ← w.kids.get
  match ks.findIdx? (· == n) with
  | some i => putNat w i
  | none => w.kids.set (ks.push n); putNat w ks.size
partial def putCode (w : W) (c : Code) : Put := do putNat w (← codeNo w c)
/-- The number of a code object, written now if it was not yet. -/
partial def codeNo (w : W) (c : Code) : EIO Unit Nat := do
  let .obj _ a _ := c.self | throw ()
  if let some i := (← w.codes.get).1[a.addr]? then return i
  let i := c.info
  if i.raw.isSome || i.coded then throw ()
  let old ← w.kids.get
  w.kids.set #[]
  let b ← w.apart (putBlock w c.body)
  let kids ← w.kids.get
  w.kids.set old
  let b ← w.apart do
    putStr w i.name; putStr w i.qual; putNat w i.line; putArray putStr w i.params
    putNat w i.nposonly; putNat w i.npos; putNat w i.nkw; putBool w i.hasVar; putBool w i.hasKw
    putArray putStr w i.names; putArray putStr w i.slotNames; putArray putNat w i.cells; putArray (putPair putNat putNat) w i.caps
    w.byte (match i.kind with | .plain => 0 | .gen => 1 | .coro => 2 | .agen => 3)
    putOption putStr w i.doc; putBool w i.useNs; putNat w i.flags; putBool w i.hasClass; putNat w i.endLine
    putNat w i.no; putNat w i.ste; putBool w i.inlines
    putNat w i.consts.size
    for v in i.consts do
      match v with
      | .obj _ _ (.opq u) =>
        w.byte 1
        let k ← (u.ref Code).get
        putCode w (.mk k.info k.body_ v)
      | v => w.byte 0; putVal w v
    putArray putNat w kids
    putNat w b.size
    w.out.modify (· ++ b)
  let (m, xs) ← w.codes.get
  w.codes.set default
  w.codes.set (m.insert a.addr xs.size, xs.push b)
  return xs.size
end

/-- Magic, version, what the source must be like, hash of what follows; then source, options, strings, constants, code objects. -/
def encode (c : Code) (withSource : Bool) (stamp : UInt64) (named : Bool := true) : BaseIO (Option ByteArray) := do
  let some o := c.info.origin | return none
  if o.tree.isSome then return none
  let w : W := { out := ← mkCell .empty, strs := ← mkCell default, vals := ← mkCell default, codes := ← mkCell default, kids := ← mkCell #[] }
  match ← (putCode w c).toBaseIO with
  | .error _ => return none
  | .ok _ =>
    let mut b : ByteArray := .empty
    let str (b : ByteArray) (s : String) : ByteArray := varint b s.utf8ByteSize ++ s.toUTF8
    -- the source, packed if it is long: whoever has it too is spared the packing
    let p := o.source.bytes
    b := varint b p.size ++ p
    b := str b (if withSource && p.isEmpty then o.src else "")
    b := str b (if named then c.info.file else "")
    for n in [o.mode, o.optimize, if o.topAwait then 1 else 0, if o.annotations then 1 else 0, (if o.barry then 1 else 0) + o.old] do b := varint b n
    let ss := (← w.strs.get).2
    b := varint b ss.size
    for s in ss do b := str b s
    let vs := (← w.vals.get).2
    b := varint b vs.size
    for v in vs do b := b ++ v
    let cs := (← w.codes.get).2
    b := varint b cs.size
    for c in cs do b := b ++ c
    let mut h : ByteArray := "LeanPyT1".toUTF8
    for n in [version, stamp, hash b] do for i in [0:8] do h := h.push (n >>> (8 * i).toUInt64).toUInt8
    return some (h ++ b)

-- ============================================================
-- Reading
-- ============================================================

structure R where
  b : ByteArray
  pos : Cell Nat
  nms : Array Nm := #[]
  vals : Array Value := #[]
  /-- All that were read, for a constant; for a body, those that it refers to. -/
  codes : Array Code := #[]

@[inline] def R.byte (r : R) : BaseIO UInt8 := do
  let p ← r.pos.get
  r.pos.set (p + 1)
  return r.b.get! p
partial def getNat (r : R) : BaseIO Nat := do
  let p ← r.pos.get
  let c := r.b.get! p
  if c < 128 then r.pos.set (p + 1); return c.toNat
  go (p + 1) (c &&& 127).toUInt64 7
where
  go (p : Nat) (a : UInt64) (s : UInt64) : BaseIO Nat := do
    let c := r.b.get! p
    if s > 49 then return ← big p a.toNat s.toNat
    let a := a ||| ((c &&& 127).toUInt64 <<< s)
    if c < 128 then r.pos.set (p + 1); return a.toNat else go (p + 1) a (s + 7)
  big (p : Nat) (a s : Nat) : BaseIO Nat := do
    let c := r.b.get! p
    let a := a + ((c &&& 127).toNat <<< s)
    if c < 128 then r.pos.set (p + 1); return a else big (p + 1) a (s + 7)
def getPos (r : R) : BaseIO Nat := do
  let l ← getNat r
  let d ← getNat r
  let c ← getNat r
  let e ← getNat r
  if l < 2048 then return ((l.toUInt64 <<< 52) ||| (d.toUInt64 <<< 32) ||| (c.toUInt64 <<< 16) ||| e.toUInt64).toNat
  return ((l * 1048576 + d) * 65536 + c) * 65536 + e
@[extern c inline "({ size_t n_ = lean_sarray_size(#1), o_ = lean_is_scalar(#2) ? lean_unbox(#2) : n_, k_ = lean_is_scalar(#3) ? lean_unbox(#3) : 0; \
  if (o_ > n_) o_ = n_; if (k_ > n_ - o_) k_ = n_ - o_; \
  unsigned char const* p_ = lean_sarray_cptr(#1) + o_; unsigned char a_ = 0; for (size_t i_ = 0; i_ < k_; i_++) a_ |= p_[i_]; \
  a_ < 128 ? lean_mk_string_unchecked((char const*)p_, k_, k_) : lean_mk_string_from_bytes((char const*)p_, k_); })"]
opaque textAt (b : @& ByteArray) (at_ n : @& Nat) : String
/-- A text with its length before it. -/
def getText (r : R) : BaseIO String := do
  let n ← getNat r
  let p ← r.pos.get
  r.pos.set (p + n)
  return textAt r.b p n
/-- Bytes for a value, with room for the zero that C reads at the end: `ctypes` would make a copy, which is another object. -/
def cutBytes (b : ByteArray) (p n : Nat) : ByteArray := b.copySlice p (.emptyWithCapacity (n + 1)) 0 n
def getStr (r : R) : BaseIO String := do return r.nms[← getNat r]!.s
def getNm (r : R) : BaseIO Nm := do return r.nms[← getNat r]!
def getBool (r : R) : BaseIO Bool := do return (← r.byte) == 1
def getChar (r : R) : BaseIO Char := do return Char.ofNat (← getNat r)
def getVal (r : R) : BaseIO Value := do return r.vals[← getNat r]!
@[specialize] def getArray {α : Type} (f : R → BaseIO α) (r : R) : BaseIO (Array α) := do
  let n ← getNat r
  -- the one empty array, no block for each
  if n == 0 then return #[]
  let mut out := Array.mkEmpty n
  for _ in [0:n] do out := out.push (← f r)
  return out
@[specialize] def getOption {α : Type} (f : R → BaseIO α) (r : R) : BaseIO (Option α) := do if (← r.byte) == 0 then return none else return some (← f r)
@[specialize] def getPair {α β : Type} (f : R → BaseIO α) (g : R → BaseIO β) (r : R) : BaseIO (α × β) := do
  let a ← f r
  return (a, ← g r)
def getBinOp (r : R) : BaseIO BinOp := do return match ← r.byte with | 0 => .add | 1 => .sub | 2 => .mult | 3 => .matMult | 4 => .div | 5 => .mod | 6 => .pow | 7 => .lShift | 8 => .rShift | 9 => .bitOr | 10 => .bitXor | 11 => .bitAnd | 12 => .floorDiv | _ => default
def getCmpOp (r : R) : BaseIO CmpOp := do return match ← r.byte with | 0 => .eq | 1 => .notEq | 2 => .lt | 3 => .ltE | 4 => .gt | 5 => .gtE | 6 => .is_ | 7 => .isNot | 8 => .in_ | 9 => .notIn | _ => default
def getUnaryOp (r : R) : BaseIO UnaryOp := do return match ← r.byte with | 0 => .invert | 1 => .not_ | 2 => .uAdd | 3 => .uSub | _ => default
def getIntr (r : R) : BaseIO Intr := do return match ← r.byte with | 0 => .typeVar | 1 => .paramSpec | 2 => .typeVarTuple | 3 => .typeAlias | 4 => .setParams | 5 => .genericBase | 6 => .iter | 7 => .aiter | 8 => .anext | 9 => .aenter | 10 => .aexit | 11 => .excInfo | 12 => .display | _ => default
instance : Inhabited G := ⟨.mk 0 default default #[]⟩
instance : Inhabited H := ⟨.mk 0 none none default⟩
instance : Inhabited C := ⟨.mk 0 default none default⟩
def getCode (r : R) : BaseIO Code := do return r.codes[← getNat r]!

mutual
partial def getE (r : R) : BaseIO E := do
  match ← r.byte with
  | 0 => return .const (← getVal r)
  | 1 => return .loc (← getNat r) (← getStr r) (← getPos r)
  | 2 => return .take (← getNat r)
  | 3 => return .glob (← getNm r) (← getPos r)
  | 4 => return .name (← getNm r) (← (getOption getNat) r) (← getPos r)
  | 5 => return .tuple (← (getArray getE) r)
  | 6 => return .list (← (getArray getE) r)
  | 7 => return .set (← getPos r) (← (getArray getE) r)
  | 8 => return .dict (← getPos r) (← (getArray (getPair (getOption getE) getE)) r)
  | 9 => return .bin (← getPos r) (← getBinOp r) (← getE r) (← getE r)
  | 10 => return .un (← getPos r) (← getUnaryOp r) (← getE r)
  | 11 => return .and_ (← getPos r) (← getE r) (← getE r)
  | 12 => return .or_ (← getPos r) (← getE r) (← getE r)
  | 13 => return .cmp (← getPos r) (← getE r) (← (getArray (getPair getCmpOp getE)) r)
  | 14 => return .call (← getPos r) (← getE r) (← (getArray getE) r)
  | 15 => return .callX (← getPos r) (← getE r) (← (getArray getE) r) (← (getArray (getPair (getOption getStr) getE)) r)
  | 16 => return .meth (← getPos r) (← getPos r) (← getE r) (← getNm r) (← (getArray getE) r)
  | 17 => return .attr (← getPos r) (← getE r) (← getNm r)
  | 18 => return .sub (← getPos r) (← getE r) (← getE r)
  | 19 => return .slice (← getE r) (← getE r) (← getE r)
  | 20 => return .ite (← getE r) (← getE r) (← getE r)
  | 21 => return .star (← getPos r) (← getE r)
  | 22 => return .comp (← getPos r) (← getNat r) (← (getArray getNat) r) (← (getArray getG) r) (← getE r) (← getE r)
  | 23 => return .fstr (← (getArray getE) r)
  | 24 => return .fmt (← getPos r) (← getE r) (← (getOption getChar) r) (← (getOption getE) r)
  | 25 => return .walrus (← getT r) (← getE r)
  | 26 => return .line (← getPos r) (← getPos r) (← getE r)
  | 27 => return .super0 (← getPos r) (← (getOption getNat) r) (← (getOption getNat) r)
  | 28 => return .fn (← getCode r) (← (getArray getE) r) (← (getArray (getOption getE)) r) (← (getOption getE) r)
  | 29 => return .cls (← getCode r) (← getPos r) (← (getArray getE) r) (← (getArray (getPair (getOption getStr) getE)) r)
  | 30 => return .annDict (← (getArray (getPair getStr getE)) r)
  | 31 => return .intr (← getPos r) (← getIntr r) (← (getArray getE) r)
  | _ => return default
partial def getG (r : R) : BaseIO G := do return .mk (← getPos r) (← getT r) (← getE r) (← (getArray getE) r)
partial def getT (r : R) : BaseIO T := do
  match ← r.byte with
  | 0 => return .loc (← getNat r)
  | 1 => return .glob (← getNm r)
  | 2 => return .name (← getNm r)
  | 3 => return .attr (← getPos r) (← getE r) (← getNm r)
  | 4 => return .sub (← getPos r) (← getE r) (← getE r)
  | 5 => return .seq (← getPos r) (← (getArray getT) r) (← (getOption getNat) r)
  | 6 => return .drop
  | 7 => return .at_ (← getPos r) (← getT r)
  | _ => return default
partial def getP (r : R) : BaseIO P := do
  match ← r.byte with
  | 0 => return .val (← getPos r) (← getE r)
  | 1 => return .cls (← getPos r) (← getE r) (← (getArray getP) r) (← (getArray getStr) r) (← (getArray getP) r)
  | 2 => return .wild
  | 3 => return .cap (← getT r) (← (getOption getP) r)
  | 4 => return .or (← (getArray getP) r)
  | 5 => return .seq (← getPos r) (← (getArray getP) r)
  | 6 => return .star (← (getOption getT) r)
  | 7 => return .map (← getPos r) (← (getArray getE) r) (← (getArray getP) r) (← (getOption getT) r)
  | _ => return default
partial def getS (r : R) : BaseIO S := do
  match ← r.byte with
  | 0 => return .expr (← getE r)
  | 1 => return .assign (← (getArray getT) r) (← getE r)
  | 2 => do let t ← getT r; return .aug t (← getBinOp r) (← getE r) (S.backOf t)
  | 3 => return .ret (← getE r)
  | 4 => return .ite (← getE r) (← getBlock r) (← getBlock r)
  | 5 => return .loop (← getE r) (← getBlock r) (← getBlock r)
  | 6 => return .for_ (← getPos r) (← getT r) (← getE r) (← getBlock r) (← getBlock r)
  | 7 => return .with_ (← getPos r) (← getE r) (← (getOption getT) r) (← getBlock r)
  | 8 => return .try_ (← getBlock r) (← (getArray getH) r) (← getBlock r) (← getBlock r) (← getBool r)
  | 9 => return .raise (← (getOption getE) r) (← (getOption getE) r)
  | 10 => return .assert (← getE r) (← (getOption getE) r)
  | 11 => return .del (← (getArray getT) r)
  | 12 => return .import_ (← getStr r) (← getBool r) (← getT r)
  | 13 => return .importFrom (← getStr r) (← getNat r) (← (getArray (getPair getStr getT)) r)
  | 14 => return .importStar (← getStr r) (← getNat r)
  | 15 => return .match_ (← getE r) (← (getArray getC) r)
  | 16 => return .pass
  | 17 => return .setupAnn
  | 18 => return .brk
  | 19 => return .cont
  | 20 => return .yield_ (← getT r) (← getE r)
  | 21 => return .yieldFrom (← getT r) (← getE r) (← getBool r)
  | _ => return default
partial def getH (r : R) : BaseIO H := do return .mk (← getPos r) (← (getOption getE) r) (← (getOption getT) r) (← getBlock r)
partial def getC (r : R) : BaseIO C := do return .mk (← getNat r) (← getP r) (← (getOption getE) r) (← getBlock r)
partial def getBlock (r : R) : BaseIO Block := do return .mk (← getArray getS r) (← getArray getPos r) (← getBool r)
end

def constant (r : R) : M Value := do
  match ← r.byte with
  | 0 => return .none
  | 1 => return .bool (← getBool r)
  | 2 => return .int (← getNat r)
  | 3 => return .int (-(← getNat r : Int))
  | 4 => return .float (ofRawBits (← getNat r).toUInt64)
  | 5 => return .complex (ofRawBits (← getNat r).toUInt64) (ofRawBits (← getNat r).toUInt64)
  | 6 => return mkText (← getStr r)
  | 7 =>
    let n ← getNat r
    let p ← r.pos.get
    r.pos.set (p + n)
    return .bytes (cutBytes r.b p n)
  | 8 => return .ellipsis
  | 9 => return .tuple (← getArray getVal r)
  | 11 => return excT (← getStr r)
  | 12 => return .unbound
  | _ =>
    return .fset (← mkU (← constSet (← getArray getVal r)))

def codeAt (r : R) (file : String) (origin : Option Origin) : BaseIO Code := do
  let name ← getStr r
  let qual ← getStr r
  let line ← getNat r
  let params ← getArray getStr r
  let nposonly ← getNat r
  let npos ← getNat r
  let nkw ← getNat r
  let hasVar ← getBool r
  let hasKw ← getBool r
  let names ← getArray getStr r
  let slotNames ← getArray getStr r
  let params := if params == slotNames then slotNames else params
  let cells ← getArray getNat r
  let caps ← getArray (getPair getNat getNat) r
  let kind := match ← r.byte with | 0 => CodeKind.plain | 1 => .gen | 2 => .coro | _ => .agen
  let doc ← getOption getStr r
  let useNs ← getBool r
  let flags ← getNat r
  let hasClass ← getBool r
  let endLine ← getNat r
  let no ← getNat r
  let ste ← getNat r
  let inlines ← getBool r
  let consts ← getArray (fun r => do if (← r.byte) == 1 then return (← getCode r).self else getVal r) r
  let kids ← getArray getCode r
  let n ← getNat r
  let p ← r.pos.get
  r.pos.set (p + n)
  -- not the list of the whole module: each body would keep a copy of it, made again for each code
  let own : R := { r with codes := kids }
  let body : Thunk Block := .mk fun _ => unsafe unsafeBaseIO do getBlock { own with pos := ← mkCell p }
  Compile.mkCodeT { name, qual, file, line, params, nposonly, npos, nkw, hasVar, hasKw, names, consts, slotNames, cells, caps, kind, doc, useNs, flags, hasClass
                    endLine, origin, no, ste, inlines } body

/-- The code object of `file` in the bytes, if this version wrote them for that `stamp`; `src` is its source if they hold none.
Those that are not `named` serve every file with this source. -/
def decode (b : ByteArray) (src : Option String) (file : String) (stamp : UInt64) (named : Bool := true) : M (Option Code) := do
  if b.size < 32 || b.extract 0 8 != "LeanPyT1".toUTF8 then return none
  let word (p : Nat) : UInt64 := Id.run do
    let mut h : UInt64 := 0
    for i in [0:8] do h := h ||| ((b.get! (p + i)).toUInt64 <<< (8 * i).toUInt64)
    return h
  if word 8 != version || word 16 != stamp then return none
  let b := b.extract 32 b.size
  if hash b != word 24 then return none
  let r : R := { b, pos := ← mkCell 0 }
  let n ← getNat r
  let p ← r.pos.get
  if p + n > b.size then return none
  let long := b.extract p (p + n)
  r.pos.set (p + n)
  let own ← getText r
  if (← getText r) != (if named then file else "") then return none
  let mode ← getNat r
  let optimize ← getNat r
  let topAwait := (← getNat r) == 1
  let annotations := (← getNat r) == 1
  let last ← getNat r
  let barry := last % 2 == 1
  let origin := some { source := if long.isEmpty then .plain (src.getD own) else .packed long, mode, optimize, topAwait, annotations, barry, old := last - last % 2 }
  -- the names of all modules are the same objects; two modules have each their own of another text
  let mut r := { r with nms := ← getArray (fun r => do let s ← getText r; return if nameChars s then Nm.of s else { s, h := hashStr s }) r }
  let n ← getNat r
  r := { r with vals := Array.mkEmpty n }
  for _ in [0:n] do
    let v ← constant r
    r := { r with vals := r.vals.push v }
  -- the bodies that are not read yet keep the bytes: without the texts and constants, two fifths of them
  r := { r with b := r.b.extract (← r.pos.get) r.b.size, pos := ← mkCell 0 }
  for _ in [0:← getNat r] do
    let c ← codeAt r file origin
    r := { r with codes := r.codes.push c }
  return r.codes.back?

-- ============================================================
-- The cache of the library
-- ============================================================

/-- Directory of the cache: unknown yet, none, or its name. `LEANPYTHON_CACHE` names it (empty: no cache). -/
initialize cacheDir : Cell (Option (Option String)) ← mkCell none
def getCacheDir : BaseIO (Option String) := do
  if let some d ← cacheDir.get then return d
  let var (n : String) : BaseIO String := return (← IO.getEnv n).getD ""
  let base ← match ← IO.getEnv "LEANPYTHON_CACHE" with
    | some d => pure d
    | none =>
      let x ← var "XDG_CACHE_HOME"
      if x.startsWith "/" then pure (x ++ "/leanpython") else
        let h ← var "HOME"
        let there ← if h.startsWith "/" then System.FilePath.isDir h else pure false
        -- a home that does not exist is not ours to make
        pure (if there then h ++ "/.cache/leanpython" else "")
  let d := if base.isEmpty then none else some s!"{base}/{version.toNat}"
  cacheDir.set (some d)
  return d

/-- Bytes that the directory may hold; beyond, the oldest files go until three quarters are left. -/
def sizeLimit : Nat := 256 * 1024 * 1024

/-- Whether the directory can be written, looked at once: it is made, or freed from what is too old, on this occasion. -/
initialize writable : Cell (Option Bool) ← mkCell none
def canStore (dir : String) : BaseIO Bool := do
  if let some b ← writable.get then return b
  let act : IO Unit := do
    let some up := (System.FilePath.mk dir).parent | return
    if !(← System.FilePath.isDir dir) then
      IO.FS.createDirAll dir
      for d in [up, System.FilePath.mk dir] do IO.setAccessRights d { user := { read := true, write := true, execution := true } }
      -- those of versions that nobody has added to for two weeks
      let now := (← System.FilePath.metadata dir).modified.sec
      for e in ← up.readDir do
        if e.fileName.all Char.isDigit && (← e.path.metadata).modified.sec + 1209600 < now then IO.FS.removeDirAll e.path
    -- a trial, which also tells the rights
    let t := s!"{dir}/try.{← IO.Process.getPID}"
    IO.FS.writeFile t ""
    IO.FS.removeFile t
    let mut all : Array (Int × Nat × System.FilePath) := #[]
    for e in ← System.FilePath.readDir dir do
      -- another process may take one away meanwhile
      if let .ok m ← e.path.metadata.toBaseIO then all := all.push (m.modified.sec, m.byteSize.toNat, e.path)
    let mut total := all.foldl (fun n x => n + x.2.1) 0
    if total > sizeLimit then
      for (_, n, p) in all.qsort (fun a b => decide (a.1 < b.1)) do
        if total ≤ sizeLimit / 4 * 3 then break
        discard (IO.FS.removeFile p).toBaseIO
        total := total - n
  let ok := (← act.toBaseIO) matches .ok _
  writable.set (some ok)
  return ok

/-- Keep the bytes under a name of their own, then give them theirs: other processes never see a part of them. Without
a result if the disk or the rights do not allow it. -/
def store (dir name : String) (b : ByteArray) : BaseIO Unit := do
  if !(← canStore dir) then return
  let tmp := s!"{dir}/{name}.{← IO.Process.getPID}"
  if (← (IO.FS.writeBinFile tmp b *> IO.FS.rename tmp s!"{dir}/{name}").toBaseIO) matches .error _ then
    discard (IO.FS.removeFile tmp).toBaseIO

/-- Code that was just compiled, read from the bytes that were made of it: as at the next start, a body has no tree before its first call. -/
def again (c : Code) (b : ByteArray) (src file : String) (stamp : UInt64) (named : Bool := true) : M Code := return (← decode b (some src) file stamp named).getD c

/-- The code of a module of the library, compiled by `make` if the cache has none. -/
def cached (src file : String) (optimize : Nat) (write : M Bool) (make : M Code) : M Code := do
  let some dir ← getCacheDir | make
  let name := s!"{(mixHash (hash src) (mixHash (hash file) (hash optimize))).toNat}"
  if let .ok b ← (IO.FS.readBinFile s!"{dir}/{name}").toBaseIO then
    if let some c ← decode b (some src) file 0 then return c
  let c ← make
  if ← write then if let some b ← encode c false 0 then
    store dir name b
    return ← again c b src file 0
  return c

/-- Name for what is made of a source wherever its file is: the files of a package are the same in every environment. -/
def shareName (src : String) (optimize : Nat) (kind : String) : String := s!"{(mixHash (mixHash (hash src) (hash src.utf8ByteSize)) (mixHash (hash kind) (hash optimize))).toNat}"
/-- The code of a source, if any file with these contents was compiled before. -/
def shared (src file : String) (optimize : Nat) : M (Option Code) := do
  let some dir ← getCacheDir | return none
  let .ok b ← (IO.FS.readBinFile s!"{dir}/{shareName src optimize "tree"}").toBaseIO | return none
  decode b (some src) file src.utf8ByteSize.toUInt64 (named := false)
def isShared (src : String) (optimize : Nat) : M Bool := do
  let some dir ← getCacheDir | return false
  io (System.FilePath.pathExists s!"{dir}/{shareName src optimize "tree"}")
/-- Write code that was just compiled for `shared`; gives what that would read. -/
def share (c : Code) (src file : String) (optimize : Nat) : M Code := do
  let some dir ← getCacheDir | return c
  if !(← canStore dir) then return c
  let stamp := src.utf8ByteSize.toUInt64
  let some b ← encode c false stamp (named := false) | return c
  store dir (shareName src optimize "tree") b
  again c b src file stamp (named := false)

/-- Something else made of a source, for `version`. -/
def getShared (src : String) (optimize : Nat) (kind : String) (version : UInt64) : M (Option ByteArray) := do
  let some dir ← getCacheDir | return none
  let .ok b ← (IO.FS.readBinFile s!"{dir}/{shareName src optimize kind}").toBaseIO | return none
  let n := b.size - 16
  if b.size < 16 || natAt b n (n + 8) false != version.toNat then return none
  let r := b.extract 0 n
  return if natAt b (n + 8) (n + 16) false != (hash r).toNat then none else some r
def putShared (src : String) (optimize : Nat) (kind : String) (version : UInt64) (b : ByteArray) : M Unit := do
  let some dir ← getCacheDir | return
  store dir (shareName src optimize kind) (VM.putNat (hash b).toNat 8 false (VM.putNat version.toNat 8 false b))

/-- Name for the tree of a source file: the next version of the source takes its place. -/
def nameOf (file : String) (optimize : Nat) : String := s!"{(mixHash (hash file) (hash (optimize + 100))).toNat}"
/-- The tree of a source file, if it was made with the `.pyc` file that has the key `head` (`pycKey`). -/
def find (file : String) (optimize : Nat) (head : ByteArray) : M (Option Code) := do
  let some dir ← getCacheDir | return none
  let .ok b ← (IO.FS.readBinFile s!"{dir}/{nameOf file optimize}").toBaseIO | return none
  decode b none file (hash head)
def keep (c : Code) (head : ByteArray) : M Unit := do
  let some dir ← getCacheDir | return
  if !(← canStore dir) then return
  -- a relative name may be that of several files
  if !c.info.file.startsWith "/" then return
  let some o := c.info.origin | return
  if let some b ← encode c true (hash head) then store dir (nameOf c.info.file o.optimize) b

private def word64 (n : UInt64) : ByteArray := VM.putNat n.toNat 8 false .empty
/-- Beginning of what we write after the data of a `.pyc` file. -/
def pycMark : ByteArray := "LeanPy".toUTF8
/-- Hash of a source and of what `-O` changes in it: files that are the same at several levels stay so (`compileall --hardlink-dupes`). -/
def pycSource (src : String) (optimize : Nat) : UInt64 :=
  let has (s : String) := (src.splitOn s).length > 1
  let level := if optimize ≥ 2 && (has "\"" || has "'") then 2 else if optimize ≥ 1 && (has "assert" || has "__debug__") then 1 else 0
  mixHash (mixHash (hash src) (hash src.utf8ByteSize)) (hash level)
/-- What tells the tree that goes with a `.pyc` file: its first 16 bytes and a hash of all. -/
def pycKey (data : ByteArray) : ByteArray := data.extract 0 16 ++ word64 (hash data)

/-- What we write after the data of a `.pyc` file, where `marshal` does not look: it tells whether the data are still what we wrote, and
of what source they are (0 if the code is not that of a plain source file). -/
def pycEnd (data : ByteArray) (origin : Option Origin) : ByteArray :=
  let src : UInt64 := match origin with
    | some o => if o.mode == 0 && !o.topAwait && !o.annotations && !o.barry && o.old == 0 && o.tree.isNone then pycSource o.src o.optimize else 0
    | none => 0
  pycMark ++ word64 (hash data) ++ word64 src
/-- A `.pyc` file without the end that we write. -/
def pycData (b : ByteArray) : ByteArray := b.extract 0 (b.size - 22)
/-- Is this `.pyc` file as we wrote it? -/
def pycOwn (b : ByteArray) : Bool := b.size ≥ 38 && b.extract (b.size - 22) (b.size - 8) == pycMark ++ word64 (hash (pycData b))
def pycOf (b : ByteArray) (src : String) (optimize : Nat) : Bool := b.extract (b.size - 8) b.size == word64 (pycSource src optimize)

end LeanPython.VM.Tree
