/- Specialized instructions, after Python/specialize.c of CPython 3.12: each instruction with a cache counts down, then takes the form
that suits the operands it meets, and gives it up when they change. What runs is the general operation in every case: a cache is
there to be shown (`_co_code_adaptive`, `dis.dis(f, adaptive=True)`), and cannot change a result.

Only observed code does this (`Compile.observes` tells which): its bytecode is run, where other code runs its tree. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Ffi
import LeanPython.VM.Bytecode.Op
set_option autoImplicit false

namespace LeanPython.VM.Bytecode.Spec

/-- What the cache of an instruction holds. -/
structure Site where
  /-- Value in the upper 12 bits, backoff in the lower 4. -/
  counter : Nat
  /-- Opcode of the form taken; 0 for the general one. -/
  form : Nat := 0
  /-- Version of the type, or of the keys of a module. -/
  tv : Nat := 0
  /-- Version of the keys or of the function. -/
  kv : Nat := 0
  idx : Nat := 0
  /-- Address of the object found. -/
  obj : Nat := 0
  /-- What `kv` and `tv` stand for: sizes of the dicts looked at. For `STORE_ATTR`, the class that last got the attribute here. -/
  a : Nat := 0
  b : Nat := 0
  deriving Inhabited

-- `adaptive_counter_bits`
def warmup : Nat := 1 <<< 4 ||| 1
def cooldown : Nat := 52 <<< 4
def backoff (c : Nat) : Nat :=
  let b := min ((c &&& 15) + 1) 12
  ((1 <<< b) - 1) <<< 4 ||| b
def start : Site := { counter := warmup }

-- ============================================================
-- Versions
-- ============================================================

/-- `tp_version_tag`, given if there is none; 0 if it cannot be. Set by `Capi/Watch.lean`. -/
initialize typeTag : Cell (Value → BaseIO Nat) ← mkCell fun _ => pure 0

initialize lastKeys : Cell Nat ← mkCell 1
initialize keyTags : Cell (Std.HashMap UInt64 Nat) ← mkCell {}
/-- `dk_version`: the same number for the same names in the same order; 0 with a key that is no string. -/
def keysTag (d : Dict) : BaseIO Nat := do
  let mut h : UInt64 := 7
  for e in d.entries do
    match e.k with
    | .str _ | .unbound => h := mixHash h (if e.k matches .unbound then 1 else e.h)
    | _ => return 0
  if let some n := (← keyTags.get)[h]? then return n
  let n := (← lastKeys.get) + 1
  lastKeys.set n
  -- a number that is forgotten is not given again
  if (← keyTags.get).size ≥ 65536 then keyTags.set {}
  keyTags.modify (·.insert h n)
  return n
/-- Changes with the keys of a dict. -/
def sizes (d : Dict) : Nat := d.entries.size <<< 32 ||| d.live

/-- `co_version`, which a function takes from its code object. -/
def codeTag (c : Code) : BaseIO Nat := do
  let .obj _ a _ := c.self | return 0
  if let some (.int n) := (← rdDict a).getStr? "$version" then return n.toNat
  let n ← nextFuncTag
  modDict a (·.setStr "$version" (.int n))
  return n
/-- `func_version` -/
def funcTag (f : FuncData) : BaseIO Nat := if f.version != 0 then return f.version else codeTag f.code

-- ============================================================
-- Objects
-- ============================================================

def flagsText : String := include_str "method_flags.txt"
initialize flagsOfNames : Thunk (Std.HashMap String Char) ← pure (Thunk.mk fun _ => Id.run do
  let mut m := {}
  for l in flagsText.splitOn "\n" do
    match l.splitOn " " with
    | w :: ks => for k in ks do m := m.insert k w.front
    | [] => pure ()
  return m)
/-- How a native function takes its arguments (`ml_flags`): letters of `tools/method_flags.py`, `V` for the other ways. `self`: the object of a bound method. -/
def wayOf (n : String) (f : U) (self : Option Value) : BaseIO Char := do
  let w ← anyWay n f self
  return if "NOFK".contains w then w else 'V'
where anyWay (n : String) (f : U) (self : Option Value) : BaseIO Char := do
  let d ← rdFn f
  if d.cdef != 0 then
    return match (← Ffi.peek32 (d.cdef + 16)) &&& 0x28F with | 4 => 'N' | 8 => 'O' | 0x80 => 'F' | 0x82 => 'K' | _ => 'V'
  let key ← match d.owner, self with
    | .cls _, _ => return (flagsOfNames.get[(← docKey d.owner) ++ "." ++ n]?).getD 'V'
    | .str m, _ => pure (m ++ "." ++ n)
    | _, some s => if s matches .module _ | .none then pure ("builtins." ++ n) else pure ((← docKey (typeOf s)) ++ "." ++ n)
    | _, none => pure ("builtins." ++ n)
  return (flagsOfNames.get[key]?).getD 'V'

def nameOf (c : Value) : BaseIO String := do match c with | .cls r => return (← rdCls r).name | _ => return ""
/-- `Py_TPFLAGS_IMMUTABLETYPE` -/
def fixed (c : Value) : BaseIO Bool := do match c with | .cls r => let d ← rdCls r; return d.builtin && !d.openT | _ => return false

/-- `function_kind`, for a function with `n` parameters. -/
def simpleFn (c : CodeInfo) (n : Nat) : Bool := !c.hasVar && !c.hasKw && c.nkw == 0 && c.flags &&& 1 != 0 && c.npos == n

inductive Found where
  | overriding | method | property | slot (i : Nat) | otherSlot | nonOverriding | classMethod | plain | changeable | absent | dunderClass | overridden | getattribute

/-- `analyze_descriptor`: what the class `t` says of the attribute `n`. -/
def analyze (t : Value) (n : Nm) (store : Bool) : BaseIO (Found × Value) := do
  let .cls r := t | return (.overridden, .none)
  let cd ← rdCls r
  let layout ← if cd.builtin then pure cd.name else nameOf cd.layout
  let mut hasGetattr := false
  if store then
    if cd.hasSetattr || ["type", "_local", "weakproxy", "weakcallableproxy", "ProxyType", "CallableProxyType"].contains layout then return (.overridden, .none)
  else
    let ga ← mroStr r (hashStr "__getattribute__") "__getattribute__"
    hasGetattr := !((← mroStr r (hashStr "__getattr__") "__getattr__") matches .unbound)
    match ga with
    | .func _ => return (if hasGetattr then .overridden else .getattribute, ga)
    | .unbound => pure ()
    -- the general function, which classes of ours have under their own names; the others are told below
    | .bi _ _ f =>
      let .cls o := (← rdFn f).owner | return (.overridden, .none)
      if !(← rdCls o).builtin then return (.overridden, .none)
    | _ => return (.overridden, .none)
    if ["type", "super", "method", "module", "_local", "weakproxy", "weakcallableproxy", "ProxyType", "CallableProxyType", "GenericAlias"].contains layout then
      return (.overridden, .none)
  let d ← mroStr r n.h n.s
  if d matches .unbound then return (.absent, d)
  let dc ← typeOfM d
  if !(← fixed dc) then return (.changeable, d)
  match d.prim with
  | .desc true u =>
    -- those of `__slots__` have a number
    let s ← (u.ref DescData).get
    match s.owner with
    | .cls o => if !(← rdCls o).builtin && s.cdef == 0 then return (.slot (← slotNo o n.s), d)
    | _ => pure ()
    return (.otherSlot, d)
  | .desc false _ =>
    if n.s == "__class__" then if (← d.is (← mroStr (match objectT with | .cls o => o | _ => r) n.h n.s)) then return (.dunderClass, d)
    return (if store then .overriding else .nonOverriding, d)
  | .prop _ => return (if hasGetattr then .overridden else .property, d)
  | .classm _ => return (.classMethod, d)
  | .staticm _ => return (.nonOverriding, d)
  | .func _ => return (.method, d)
  | .bi _ 1 _ | .bi _ 2 _ => return (.method, d)
  | .bi _ 3 _ => return (.classMethod, d)
  | .bi .. => return (.plain, d)
  | .meth _ (.func _) _ => return (.nonOverriding, d)
  | _ => return (if (← nameOf dc) == "_lru_cache_wrapper" then .method else .plain, d)
where
  /-- Place of a slot among those of its class. -/
  slotNo (o : U) (n : String) : BaseIO Nat := do
    let cd ← rdCls o
    let own := (← rdDict cd.ns).items.filterMap fun (k, v) => if v.prim matches .desc true _ then some k else none
    return cd.nslots - own.size + (own.findIdx? fun k => match k.prim with | .str s => s == n | _ => false).getD 0

/-- Where the attributes of an instance are: `Py_TPFLAGS_MANAGED_DICT` with the values in the object or in a dict, a dict made when needed, nowhere. -/
inductive Attrs where
  | values (d : Dict) | dict (d : Dict) | lazy (empty : Bool) | no

def attrsOf (o : Value) : BaseIO Attrs := do
  let c := typeOf o
  let .cls r := c | return .no
  let cd ← rdCls r
  if !cd.hasDict then return .no
  -- a class written in C, `object` aside, that gives its instances a dict
  let own ← cd.mro.anyM fun c => do match c with | .cls b => let d ← rdCls b; return (d.builtin || d.native) && d.hasDict && (!isCls c objectT) | _ => return false
  match o with
  | .obj _ a _ =>
    let d ← rdDict a
    if cd.builtin || cd.native || own then return .lazy (d.fwd.isNone && d.live == 0)
    -- a dict set by the program, or more names than are shared (`SHARED_KEYS_MAX_SIZE`)
    if let some f := d.fwd then return .dict (← rdDict f)
    if d.entries.size > 30 then return .dict d
    return .values d
  | .func f => return .lazy ((← rdDict (← funcDict f)).live == 0)
  | _ => return .lazy true

@[inline] def at_ (d : Dict) (n : Nm) : Option Nat := d.findStr n.h n.s

-- ============================================================
-- Forms
-- ============================================================

/-- `_Py_Specialize_LoadAttr`; `call`: the attribute is looked up to be called. -/
def loadAttr (o : Value) (n : Nm) (call : Bool) (s : Site) : BaseIO (Option Site) := do
  match o with
  | .module m =>
    let d ← rdDict m
    if (at_ d (.of "__getattr__")).isSome then return none
    let some i := at_ d n | return none
    let v ← keysTag d
    if v == 0 || i > 0xFFFF then return none
    return some { s with form := 76, tv := v, idx := i, obj := 0, a := sizes d }
  | .cls r =>
    -- `specialize_class_load_attr`
    if !(isCls (← typeOfM o) typeT) then return none
    if let .cls t := typeT then if !((← mroStr t n.h n.s) matches .unbound) then return none
    let (k, d) ← analyze (.cls r) n false
    let v ← (← typeTag.get) o
    if v == 0 then return none
    match k with
    | .method | .plain => return some { s with form := 70, tv := v, kv := 0, obj := ← idOf d }
    | _ => return none
  | _ =>
    let t := typeOf o
    let (k, d) ← analyze t n false
    let v ← (← typeTag.get) t
    if v == 0 then return none
    match k with
    | .method =>
      if !call then return none
      match ← attrsOf o with
      | .values a =>
        if (at_ a n).isSome then return none
        let kv ← keysTag a
        if kv == 0 then return none
        return some { s with form := 82, tv := v, kv, obj := ← idOf d }
      | .dict _ | .lazy false => return none
      | .lazy true => return some { s with form := 80, tv := v, obj := ← idOf d }
      | .no => return some { s with form := 81, tv := v, obj := ← idOf d }
    | .property =>
      let some (g, w) ← getter d 1 | return none
      return some { s with form := 77, tv := v, kv := w, obj := ← idOf g }
    | .slot i => return some { s with form := 78, tv := v, idx := i, obj := 0 }
    | .dunderClass => return some { s with form := 78, tv := v, idx := 8, obj := 0 }
    | .getattribute =>
      let some w ← fn d 2 | return none
      return some { s with form := 72, tv := v, kv := w, obj := ← idOf d }
    | .absent =>
      match ← attrsOf o with
      | .values a => return (at_ a n).map fun i => { s with form := 73, tv := v, idx := i, obj := 0 }
      | .dict a => return (at_ a n).map fun i => { s with form := 79, tv := v, idx := i, obj := 0 }
      | _ => return none
    | _ => return none
where
  fn (f : Value) (n : Nat) : BaseIO (Option Nat) := do
    let .func r := f | return none
    let fd ← rdFunc r
    if !simpleFn fd.code.info n then return none
    let v ← funcTag fd
    return if v == 0 then none else some v
  getter (p : Value) (n : Nat) : BaseIO (Option (Value × Nat)) := do
    let .prop r := p.prim | return none
    let g := (← (r.ref PropData).get).get
    return (← fn g n).map (g, ·)

/-- Does the form of `s` still hold for this object? -/
def loadAttrHolds (o : Value) (n : Nm) (s : Site) : BaseIO Bool := do
  if s.form == 76 then
    let .module m := o | return false
    return sizes (← rdDict m) == s.a
  let t ← match o with
    | .cls _ => if s.form == 70 then pure o else typeOfM o
    | _ => pure (typeOf o)
  if s.form == 70 && !(o matches .cls _) then return false
  if (← (← typeTag.get) t) != s.tv then return false
  match s.form with
  | 70 | 81 => return true
  | 73 => match ← attrsOf o with | .values a => return (at_ a n).isSome | _ => return false
  | 79 => match ← attrsOf o with | .dict a => return (at_ a n).isSome | _ => return false
  | 78 =>
    if n.s == "__class__" then return true
    match o with
    | .obj _ a _ => return !((← rdDict a).slots[s.idx]?.getD .unbound matches .unbound)
    | _ => return false
  | 80 => match ← attrsOf o with | .lazy e => return e | _ => return false
  | 82 => match ← attrsOf o with | .values a => return (at_ a n).isNone | _ => return false
  | 77 | 72 =>
    let .cls r := t | return false
    let d ← if s.form == 72 then mroStr r (hashStr "__getattribute__") "__getattribute__" else
      match (← mroStr r n.h n.s).prim with | .prop p => pure (← (p.ref PropData).get).get | _ => pure .none
    let .func f := d | return false
    return (← funcTag (← rdFunc f)) == s.kv
  | _ => return false

/-- `_Py_Specialize_StoreAttr` -/
def storeAttr (o : Value) (n : Nm) (s : Site) : BaseIO (Option Site) := do
  if o matches .module _ then return none
  let t ← typeOfM o
  let (k, _) ← analyze t n true
  let v ← (← typeTag.get) t
  if v == 0 then return none
  match k with
  | .slot i => return some { s with form := 148, tv := v, idx := i }
  | .absent =>
    match ← attrsOf o with
    -- a new name is known to the class if this instruction gave it to another instance
    | .values a => match at_ a n with
      | some i => return some { s with form := 113, tv := v, idx := i }
      | none => return if s.a == t.addr.toNat && a.entries.size < 30 then some { s with form := 113, tv := v, idx := a.entries.size } else none
    | .dict a => return (at_ a n).map fun i => { s with form := 153, tv := v, idx := i }
    | _ => return none
  | _ => return none
def storeAttrHolds (o : Value) (n : Nm) (s : Site) : BaseIO Bool := do
  if (← (← typeTag.get) (← typeOfM o)) != s.tv then return false
  match s.form with
  | 148 => return true
  | 113 => return ((← attrsOf o) matches .values _)
  | _ => match ← attrsOf o with | .dict a => return (at_ a n).isSome | _ => return false

/-- `_Py_Specialize_LoadGlobal` -/
def loadGlobal (globals builtins : U) (n : Nm) (s : Site) : BaseIO (Option Site) := do
  let g ← rdDict globals
  let v ← keysTag g
  if v == 0 || v > 0xFFFF then return none
  match at_ g n with
  | some i => return if i > 0xFFFF then none else some { s with form := 112, idx := i, kv := v, a := sizes g }
  | none =>
    let b ← rdDict builtins
    let some i := at_ b n | return none
    let w ← keysTag b
    if w == 0 || w > 0xFFFF || i > 0xFFFF then return none
    return some { s with form := 111, idx := i, kv := v, tv := w, a := sizes g, b := sizes b }
def loadGlobalHolds (globals builtins : U) (s : Site) : BaseIO Bool := do
  if sizes (← rdDict globals) != s.a then return false
  if s.form == 112 then return true
  return sizes (← rdDict builtins) == s.b

@[inline] def small (n : Int) : Bool := 0 ≤ n && n < 1073741824

/-- `_Py_Specialize_BinarySubscr`: the form and the version of `__getitem__`. -/
def subscr (c k : Value) : BaseIO (Nat × Nat) := do
  match c, k with
  | .list _, .int n => return (if small n then 21 else 0, 0)
  | .tuple _, .int n => return (if small n then 22 else 0, 0)
  | .dict _, _ => return (19, 0)
  | .obj (.cls r) _ _, _ =>
    let .func f ← mroStr r (hashStr "__getitem__") "__getitem__" | return (0, 0)
    let fd ← rdFunc f
    if !simpleFn fd.code.info 2 then return (0, 0)
    return (20, ← funcTag fd)
  | _, _ => return (0, 0)

/-- `_Py_Specialize_StoreSubscr` -/
def storeSubscr (c k : Value) : BaseIO Nat := do
  match c, k with
  | .list l, .int n => return if small n && n.toNat < (← rdList l).size then 160 else 0
  | .dict _, _ => return 159
  | _, _ => return 0

/-- `_Py_Specialize_BinaryOp`; `into`: the result goes to the variable that holds the left operand. -/
def binaryOp (arg : Nat) (a b : Value) (into : BaseIO Bool) : BaseIO Nat := do
  match arg % 13, a, b with
  | 0, .str _, .str _ => return if ← into then 10 else 8
  | 0, .int _, .int _ => return 7
  | 0, .float _, .float _ => return 6
  | 5, .int _, .int _ => return 14
  | 5, .float _, .float _ => return 13
  | 10, .int _, .int _ => return 18
  | 10, .float _, .float _ => return 16
  | _, _, _ => return 0

/-- `_Py_Specialize_CompareOp` -/
def compare (arg : Nat) (a b : Value) : Nat :=
  match a, b with
  | .float _, .float _ => 57
  | .int x, .int y => if x.natAbs < 1073741824 then if y.natAbs < 1073741824 then 58 else 0 else 0
  | .str _, .str _ => if arg / 16 == 2 || arg / 16 == 3 then 59 else 0
  | _, _ => 0

/-- `_Py_Specialize_UnpackSequence` -/
def unpackSeq (v : Value) (n : Nat) : BaseIO Nat := do
  match v with
  | .tuple a => return if a.size != n then 0 else if n == 2 then 167 else 166
  | .list l => return if (← rdList l).size == n then 161 else 0
  | _ => return 0

/-- `_Py_Specialize_ForIter` -/
def forIter (v : Value) : Nat :=
  match v with
  | .iter "list_iterator" _ => 62
  | .iter "tuple_iterator" _ => 63
  | .iter "range_iterator" _ => 64
  | .gen 0 _ => 65
  | _ => 0

/-- Built-in types that make their instances through `tp_vectorcall`. -/
def quickTypes : List String := ["type", "super", "tuple", "enumerate", "reversed", "dict", "range", "list", "set", "frozenset", "float", "bool", "filter", "map"]

/-- `_Py_Specialize_Call`: the form and the version of the function. `n`: arguments, with the object of a method called by its name (`self`);
`popped`: nobody wants the result. -/
def callForm (f : Value) (self : Bool) (n : Nat) (kw popped : Bool) : BaseIO (Nat × Nat) := do
  match f with
  | .bi name 0 u => native name u none
  | .meth s (.bi name 0 u) _ | .meth s (.bi name 1 u) _ | .meth s (.bi name 3 u) _ => native name u (some s)
  | .func r => function r n false
  | .meth _ (.func r) _ => function r (n + 1) true
  | .cls r =>
    let cd ← rdCls r
    if !cd.builtin || cd.openT then return (0, 0)
    if n == 1 && !kw && !self && cd.module == "builtins" then
      if cd.name == "str" then return (47, 0)
      if cd.name == "type" then return (56, 0)
      if cd.name == "tuple" then return (48, 0)
    return (if cd.module == "builtins" && quickTypes.contains cd.name then 29 else 0, 0)
  | .bi name 1 u =>
    if kw then return (0, 0)
    match ← wayOf name u none with
    | 'N' => return (if n == 1 then 45 else 0, 0)
    | 'O' =>
      if n != 2 then return (0, 0)
      let list ← match (← rdFn u).owner with | o@(.cls _) => pure ((isCls o listT)) | _ => pure false
      return (if list && name == "append" && self && popped then 43 else 46, 0)
    | 'F' => return (44, 0)
    | 'K' => return (38, 0)
    | _ => return (0, 0)
  | _ => return (0, 0)
where
  native (name : String) (u : U) (s : Option Value) : BaseIO (Nat × Nat) := do
    match ← wayOf name u s with
    | 'O' => if kw || n != 1 then return (0, 0) else return (if name == "len" && s.isNone then 42 else 40, 0)
    | 'F' => if kw then return (0, 0) else return (if name == "isinstance" && n == 2 && s.isNone then 41 else 39, 0)
    | 'K' => return (34, 0)
    | _ => return (0, 0)
  function (r : U) (n : Nat) (bound : Bool) : BaseIO (Nat × Nat) := do
    let fd ← rdFunc r
    let i := fd.code.info
    if kw || !simpleFn i i.npos || n > i.npos || n + fd.defaults.size < i.npos then return (0, 0)
    if n < i.npos && bound then return (0, 0)
    return (if n < i.npos then 24 else if bound then 28 else 23, ← funcTag fd)

/-- Forms whose guard lets through what another form was made for. -/
def covers (form other : Nat) : Bool :=
  form == other || (form == 8 && other == 10) || (form == 39 && other == 41) || (form == 40 && other == 42) || (form == 46 && other == 43) ||
  (form == 29 && (other == 48 || other == 56))

-- ============================================================
-- Counters
-- ============================================================

/-- One pass through an instruction: `holds` is the guard of its form, `choose` looks for one. -/
@[specialize] def pass (sites : Cell (Array Site)) (i : Nat) (holds : Site → BaseIO Bool) (choose : Site → BaseIO (Option Site)) : BaseIO Unit := do
  let s := (← sites.get)[i]!
  if s.form != 0 then if ← holds s then return
  let less (s : Site) : BaseIO Unit := sites.modify (·.set! i { s with counter := s.counter - 16 })
  if s.counter >>> 4 != 0 then less s
  else match ← choose s with
    | some s =>
      let s := { s with counter := cooldown }
      if ← holds s then sites.modify (·.set! i s) else less s
    | none => less { s with form := 0, counter := backoff s.counter }

/-- `pass` for forms that depend on the operands alone. -/
@[specialize] def simple (sites : Cell (Array Site)) (i : Nat) (f : BaseIO (Nat × Nat)) : BaseIO Unit := do
  let (form, v) ← f
  pass sites i (fun s => return covers s.form form && s.kv == v) fun s => return if form == 0 then none else some { s with form, kv := v }

-- ============================================================
-- Bytes
-- ============================================================

/-- `_PyCode_Quicken`: counters, and pairs of instructions that CPython runs at once. -/
def quicken (code : ByteArray) : ByteArray := Id.run do
  let mut out := code
  let mut last := 0
  let mut i := 0
  while 2 * i + 1 < code.size do
    let op := (code.get! (2 * i)).toNat
    let n := caches op
    if n > 0 && 2 * i + 3 < code.size then
      out := (out.set! (2 * i + 2) warmup.toUInt8).set! (2 * i + 3) 0
    else
      let pair := match last, op with
        | 100, 124 => 84 | 124, 100 => 86 | 124, 124 => 88 | 125, 124 => 154 | 125, 125 => 158 | _, _ => 0
      if pair != 0 then out := out.set! (2 * i - 2) pair.toUInt8
    last := op
    i := i + 1 + n
  return out

/-- The bytecode `code` with the forms and caches of its instructions. -/
def shown (code : ByteArray) (sites : Array Site) : ByteArray := Id.run do
  let mut out := quicken code
  let mut i := 0
  while 2 * i + 1 < code.size do
    let op := (code.get! (2 * i)).toNat
    let n := caches op
    if n > 0 && 2 * (i + n) + 1 < code.size then
      let s := sites[i]!
      if s.form != 0 then out := out.set! (2 * i) s.form.toUInt8
      let put (out : ByteArray) (k x : Nat) : ByteArray := (out.set! (2 * (i + k)) x.toUInt8).set! (2 * (i + k) + 1) (x >>> 8).toUInt8
      let put2 (out : ByteArray) (k x : Nat) : ByteArray := put (put out k x) (k + 1) (x >>> 16)
      out := put out 1 s.counter
      if op == Op.LOAD_GLOBAL then out := put (put (put out 2 s.idx) 3 s.kv) 4 s.tv
      else if op == Op.CALL then out := put2 out 2 s.kv
      else if op == Op.STORE_ATTR then out := put (put2 out 2 s.tv) 4 s.idx
      else if op == Op.LOAD_ATTR then
        out := put2 out 2 s.tv
        if s.obj == 0 then out := put out 4 s.idx
        else out := put2 (put2 (put2 out 4 s.kv) 6 s.obj) 8 (s.obj >>> 32)
    i := i + 1 + n
  return out

end LeanPython.VM.Bytecode.Spec
