/- Operators, protocols (iteration, containers, hashing, comparison) and text conversion. -/
import LeanPython.VM.Obj
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

/-- Run a recursive native operation, limited like Python calls. -/
def recurse {α : Type} (what : String) (x : M α) : M α := do
  let d ← depth.get
  if d ≥ (← recLimit.get) then raise "RecursionError" s!"maximum recursion depth exceeded{what}"
  depth.set (d + 1)
  try
    let r ← x
    depth.set d
    return r
  catch e =>
    depth.set d
    throw e

/-- Lone surrogates have no Lean `Char`; they are held at private code points. -/
def surrBase : Nat := 0xF1800
def ordC (c : Char) : Nat := let n := c.toNat; if surrBase ≤ n && n < surrBase + 0x800 then n - surrBase + 0xD800 else n
def chrN (n : Nat) : Char := if 0xD800 ≤ n && n < 0xE000 then Char.ofNat (n - 0xD800 + surrBase) else Char.ofNat n
def isSurr (c : Char) : Bool := surrBase ≤ c.toNat && c.toNat < surrBase + 0x800

-- ============================================================
-- Truth, integers
-- ============================================================

partial def lenOpt (v : Value) : M (Option Nat) := do
  match v with
  | .str s => return some s.length
  | .bytes b => return some b.size
  | .tuple a => return some a.size
  | .list r => return some (← rdList r).size
  | .dict r | .dview _ r => return some (← rdDict r).live
  | .set r | .fset r => return some (← rdSet r).used
  | .bytearray r => return some (← (r.ref ByteArray).get).size
  | .mview (.bytes b) => return some b.size
  | .mview (.bytearray r) => return some (← (r.ref ByteArray).get).size
  | .mproxy v => lenOpt v
  | .range a b s => return some (if s > 0 then ((b - a + s - 1) / s).toNat else ((a - b - s - 1) / (-s)).toNat)
  | _ => match ← special v "__len__" with
    | some f => match (← call f #[v]).prim with
      | .int n => lenInt n
      | .bool b => return some (if b then 1 else 0)
      | r => match ← special r "__index__" with
        | some f => match (← call f #[r]).prim with
          | .int n => lenInt n
          | _ => typeError "__index__ returned non-int"
        | none => typeError s!"'{← typeName r}' object cannot be interpreted as an integer"
    | none => return none

where
  lenInt (n : Int) : M (Option Nat) := do
    if n < 0 then valueError "__len__() should return >= 0"
    if n > 9223372036854775807 then raise "OverflowError" "cannot fit 'int' into an index-sized integer"
    return some n.toNat

def pyLen (v : Value) : M Nat := do
  match ← lenOpt v with
  | some n => return n
  | none => typeError s!"object of type '{← typeName v}' has no len()"

def truthy (v : Value) : M Bool := do
  match v with
  | .bool b => return b
  | .none => return false
  | .int n => return n != 0
  | .float f => return f != 0
  | .complex a b => return a != 0 || b != 0
  | .str s => return !s.isEmpty
  | .cls _ => match ← special v "__bool__" with
    | some f => truthy' (← call f #[v])
    | none => return true
  | .obj .. => match ← special v "__bool__" with
    | some f => truthy' (← call f #[v])
    | none => return (← lenOpt v) != some 0
  | .func _ | .bi .. | .meth .. | .module _ | .gen .. | .iter .. | .super .. | .slice .. | .ellipsis | .desc .. | .cell _ => return true
  | .notImpl => return true
  | _ => return (← lenOpt v) != some 0
where
  truthy' : Value → M Bool
    | .bool b => return b
    | r => do typeError s!"__bool__ should return bool, returned {← typeName r}"

/-- `operator.index`. -/
def index? (v : Value) : M (Option Int) := do
  match v.prim with
  | .int n => return some n
  | .bool b => return some (if b then 1 else 0)
  | _ => match ← special v "__index__" with
    | some f => match (← call f #[v]).prim with
      | .int n => return some n
      | .bool b => return some (if b then 1 else 0)
      | r => typeError s!"__index__ returned non-int (type {← typeName r})"
    | none => return none
def index (v : Value) : M Int := do
  match ← index? v with
  | some n => return n
  | none => typeError s!"'{← typeName v}' object cannot be interpreted as an integer"

def toFloat? (v : Value) : Option Float :=
  match v.prim with
  | .float f => some f
  | .int n => some (intToFloat n)
  | .bool b => some (if b then 1 else 0)
  | _ => none
def toFloat (v : Value) : M Float := do
  match toFloat? v with
  | some f => if f.isInf && (v.prim matches .int _) then raise "OverflowError" "int too large to convert to float" else return f
  | none => match ← special v "__float__" with
    | some f => match (← call f #[v]).prim with
      | .float x => return x
      | r => typeError s!"{← typeName v}.__float__ returned non-float (type {← typeName r})"
    | none => match ← index? v with
      | some n => return intToFloat n
      | none => typeError s!"must be real number, not {← typeName v}"

-- ============================================================
-- Arithmetic
-- ============================================================

/-- Two's-complement bitwise operation on integers of any sign. -/
def bitop (f : Nat → Nat → Nat) (g : Bool → Bool → Bool) (a b : Int) : Int :=
  match a, b with
  | .ofNat x, .ofNat y => .ofNat (f x y)
  | _, _ =>
    let w := max (Nat.log2 a.natAbs) (Nat.log2 b.natAbs) + 2
    let m : Int := (1 <<< w : Nat)
    let r := f (a % m).toNat (b % m).toNat
    if g (a < 0) (b < 0) then (r : Int) - m else r
def iand := bitop Nat.land (· && ·)
def ior := bitop Nat.lor (· || ·)
def ixor := bitop Nat.xor (· != ·)

/-- Exact C `fmod` adjusted to Python's sign convention. -/
def fmodPy (a b : Float) : Float :=
  if a.isNaN || b.isNaN || a.isInf then 0.0 / 0.0
  else if b.isInf then (if a == 0 || (a < 0) == (b < 0) then a else b)
  else
    let (_, ma, ea) := floatParts a
    let (_, mb, eb) := floatParts b
    let e := min ea eb
    let x := ma <<< (ea - e).toNat
    let y := mb <<< (eb - e).toNat
    let r := x % y
    let r : Int := if r == 0 then 0 else if (a < 0) == (b < 0) then r else (y : Int) - r
    let v := if e ≥ 0 then ratToFloat false (r.toNat <<< e.toNat) 1 else ratToFloat false r.toNat (1 <<< (-e).toNat)
    if b < 0 then -v else v

def ffloorDiv (a b : Float) : Float :=
  if a.isInf || b.isInf || a.isNaN || b.isNaN then (a / b).floor else ((a - fmodPy a b) / b).round

partial def cpow (a b : Float × Float) : Float × Float :=
  if b == (0, 0) then (1, 0) else if a == (0, 0) then (0, 0) else
  let mul (x y : Float × Float) := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  if b.2 == 0 && b.1 == b.1.floor && b.1.abs ≤ 100 then
    let r := (List.range b.1.abs.toUInt64.toNat).foldl (fun r _ => mul r a) (1, 0)
    if b.1 ≥ 0 then r else let d := r.1 * r.1 + r.2 * r.2; (r.1 / d, -r.2 / d)
  else
    let lr := (a.1 * a.1 + a.2 * a.2).sqrt.log
    let th := Float.atan2 a.2 a.1
    let m := (b.1 * lr - b.2 * th).exp
    let an := b.2 * lr + b.1 * th
    (m * an.cos, m * an.sin)

def zeroDiv {α : Type} (m : String) : M α := raise "ZeroDivisionError" m

def intOp (op : BinOp) (a b : Int) : M (Option Value) := do
  match op with
  | .add => return some (.int (a + b))
  | .sub => return some (.int (a - b))
  | .mult => return some (.int (a * b))
  | .floorDiv => if b == 0 then zeroDiv "integer division or modulo by zero" else return some (.int (a.fdiv b))
  | .mod => if b == 0 then zeroDiv "integer modulo by zero" else return some (.int (a.fmod b))
  | .div =>
    if b == 0 then zeroDiv "division by zero"
    let f := ratToFloat ((a < 0) != (b < 0) && a != 0) a.natAbs b.natAbs
    if f.isInf then raise "OverflowError" "integer division result too large for a float"
    return some (.float f)
  | .pow =>
    if b ≥ 0 then return some (.int (a ^ b.toNat))
    if a == 0 then zeroDiv "0.0 cannot be raised to a negative power"
    if (intToFloat a).isInf then raise "OverflowError" "int too large to convert to float"
    return some (.float (Float.pow (intToFloat a) (intToFloat b)))
  | .lShift => if b < 0 then valueError "negative shift count" else match a with
    | .ofNat x => return some (.int (.ofNat (x <<< b.toNat)))
    | _ => return some (.int (a * (1 <<< b.toNat : Nat)))
  | .rShift => if b < 0 then valueError "negative shift count" else match a with
    | .ofNat x => return some (.int (.ofNat (x >>> b.toNat)))
    | _ => return some (.int (a.fdiv (1 <<< b.toNat : Nat)))
  | .bitOr => return some (.int (ior a b))
  | .bitAnd => return some (.int (iand a b))
  | .bitXor => return some (.int (ixor a b))
  | .matMult => return none

def floatOp (op : BinOp) (a b : Float) : M (Option Value) := do
  let r (f : Float) : M (Option Value) := return some (.float f)
  match op with
  | .add => r (a + b)
  | .sub => r (a - b)
  | .mult => r (a * b)
  | .div => if b == 0 then zeroDiv "float division by zero" else r (a / b)
  | .floorDiv => if b == 0 then zeroDiv "float floor division by zero" else r (ffloorDiv a b)
  | .mod => if b == 0 then zeroDiv "float modulo" else r (fmodPy a b)
  | .pow =>
    if a == 0 && b < 0 then zeroDiv "0.0 cannot be raised to a negative power"
    if a < 0 && b != b.floor && !b.isInf then
      let (x, y) := cpow (a, 0) (b, 0)
      return some (.complex x y)
    let v := Float.pow a b
    if v.isInf && !a.isInf && !b.isInf then throw (← mkExc (excT "OverflowError") #[.int 34, .str "Numerical result out of range"])
    r v
  | _ => return none

def rangeLen (a b s : Int) : Nat :=
  if s > 0 then ((b - a + s - 1) / s).toNat else ((a - b - s - 1) / (-s)).toNat

def repArr {α : Type} (a : Array α) (n : Int) : Array α := Id.run do
  let mut acc := Array.mkEmpty (a.size * n.toNat)
  for _ in [0:n.toNat] do acc := acc ++ a
  return acc

def bytesOf? (v : Value) : BaseIO (Option ByteArray) := do
  match v.prim with
  | .bytes b => return some b
  | .bytearray r => return some (← (r.ref ByteArray).get)
  | .mview (.bytes b) => return some b
  | .mview (.bytearray r) => return some (← (r.ref ByteArray).get)
  | _ => return none

def isNum : Value → Bool | .int _ | .float _ | .bool _ => true | _ => false
def isBool : Value → Bool | .bool _ => true | _ => false
def intOf : Value → Int | .int n => n | .bool b => (if b then 1 else 0) | _ => 0

/-- Operators on plain builtin values other than sets and `|` on dicts and types. -/
def primOp (op : BinOp) (a b : Value) : M (Option Value) := do
  match a, b with
  | .int x, .int y => intOp op x y
  | .float x, .float y => floatOp op x y
  | .str x, .str y => if op == .add then return some (.str (x ++ y)) else return none
  | .tuple x, .tuple y => if op == .add then return some (.tuple (x ++ y)) else return none
  | .list x, .list y => if op == .add then return some (← mkList ((← rdList x) ++ (← rdList y))) else return none
  | _, _ => other
where
  other : M (Option Value) := do
    if isNum a && isNum b then
      match a, b with
      | .bool x, .bool y => match op with
        | .bitAnd => return some (.bool (x && y))
        | .bitOr => return some (.bool (x || y))
        | .bitXor => return some (.bool (x != y))
        | _ => return ← intOp op (intOf a) (intOf b)
      | .float _, _ | _, .float _ => return ← floatOp op (← toFloat a) (← toFloat b)
      | _, _ => return ← intOp op (intOf a) (intOf b)
    if op == .mult then
      if let .int n := (match a with | .int _ => a | _ => b) then
        let k ← match a, b with
          | .str s, _ | _, .str s => pure s.utf8ByteSize
          | .tuple s, _ | _, .tuple s => pure (s.size * 8)
          | .list s, _ | _, .list s => pure ((← rdList s).size * 8)
          | _, _ => match ← bytesOf? a, ← bytesOf? b with | some x, _ | _, some x => pure x.size | _, _ => pure 0
        if k * n.toNat > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "cannot fit 'int' into an index-sized integer"
        if k * n.toNat > 0x1000000000 then throw (← mkExc (excT "MemoryError") #[])
    match op, a, b with
    | .mult, .int n, .str s | .mult, .str s, .int n =>
      return some (.str (if s.length == 1 then rep (s.toList.head!) n.toNat else Nat.fold n.toNat (fun _ _ acc => acc ++ s) ""))
    | .mult, .int n, .tuple s | .mult, .tuple s, .int n => return some (.tuple (repArr s n))
    | .mult, .int n, .list s | .mult, .list s, .int n =>
      let s ← rdList s
      return some (← mkList (if s.size == 1 then Array.replicate n.toNat s[0]! else repArr s n))
    | _, _, _ => pure ()
    if (a matches .complex ..) || (b matches .complex ..) then
      let c : Value → Option (Float × Float)
        | .complex x y => some (x, y)
        | v => (toFloat? v).map (·, 0)
      if let (some (x, y), some (u, v)) := (c a, c b) then
        match op with
        | .add => return some (.complex (x + u) (y + v))
        | .sub => return some (.complex (x - u) (y - v))
        | .mult => return some (.complex (x * u - y * v) (x * v + y * u))
        | .div =>
          let d := u * u + v * v
          if d == 0 then zeroDiv "complex division by zero"
          return some (.complex ((x * u + y * v) / d) ((y * u - x * v) / d))
        | .pow => let (p, q) := cpow (x, y) (u, v); return some (.complex p q)
        | _ => return none
    match ← bytesOf? a, ← bytesOf? b, op with
    | some x, some y, .add => wrapB (x ++ y)
    | some x, none, .mult => if isNum b then wrapB ⟨repArr x.data (intOf b)⟩ else return none
    | none, some y, .mult => if isNum a then wrapB ⟨repArr y.data (intOf a)⟩ else return none
    | _, _, _ => return none
  wrapB (r : ByteArray) : M (Option Value) := do
    if (a matches .bytearray _) || (b matches .bytearray _ && !(a matches .bytes _)) then
      return some (.bytearray (← mkU r))
    return some (.bytes r)

/-- Extra operators needing hashing or user calls (sets, dict merge, `%` on strings, unions). -/
initialize binHook : Cell (BinOp → Value → Value → M (Option Value)) ← mkCell fun _ _ _ => pure none

def opNames : BinOp → String × String × String × String
  | .add => ("__add__", "__radd__", "__iadd__", "+")
  | .sub => ("__sub__", "__rsub__", "__isub__", "-")
  | .mult => ("__mul__", "__rmul__", "__imul__", "*")
  | .matMult => ("__matmul__", "__rmatmul__", "__imatmul__", "@")
  | .div => ("__truediv__", "__rtruediv__", "__itruediv__", "/")
  | .mod => ("__mod__", "__rmod__", "__imod__", "%")
  | .pow => ("__pow__", "__rpow__", "__ipow__", "** or pow()")
  | .lShift => ("__lshift__", "__rlshift__", "__ilshift__", "<<")
  | .rShift => ("__rshift__", "__rrshift__", "__irshift__", ">>")
  | .bitOr => ("__or__", "__ror__", "__ior__", "|")
  | .bitXor => ("__xor__", "__rxor__", "__ixor__", "^")
  | .bitAnd => ("__and__", "__rand__", "__iand__", "&")
  | .floorDiv => ("__floordiv__", "__rfloordiv__", "__ifloordiv__", "//")

def builtinOp (op : BinOp) (a b : Value) : M (Option Value) := do
  match ← primOp op a b with
  | some v => return some v
  | none => (← binHook.get) op a b

def isSeqV (v : Value) : Bool :=
  match v.prim with | .str _ | .bytes _ | .bytearray _ | .tuple _ | .list _ => true | _ => false

/-- Failure of a binary operator. -/
def badOp {α : Type} (op : BinOp) (a b : Value) (inplace : Bool) : M α := do
  let (_, _, _, sym) := opNames op
  let isStr (v : Value) := match v.prim with | .str _ => true | _ => false
  match op, a.prim with
  | .add, .str _ => typeError s!"can only concatenate str (not \"{← typeName b}\") to str"
  | .add, .list _ => typeError s!"can only concatenate list (not \"{← typeName b}\") to list"
  | .add, .tuple _ => typeError s!"can only concatenate tuple (not \"{← typeName b}\") to tuple"
  | .add, .bytes _ | .add, .bytearray _ => typeError s!"can't concat {← typeName b} to {← typeName a}"
  | .mult, _ =>
    if isSeqV a then typeError s!"can't multiply sequence by non-int of type '{← typeName b}'"
    if isSeqV b then typeError s!"can't multiply sequence by non-int of type '{← typeName a}'"
  | _, _ => pure ()
  let _ := isStr
  let sym := if inplace then (if op == .pow then "**=" else sym ++ "=") else sym
  typeError s!"unsupported operand type(s) for {sym}: '{← typeName a}' and '{← typeName b}'"

def binop (op : BinOp) (a b : Value) (inplace : Bool := false) : M Value := do
  let user : Value → Bool | .obj .. | .cls _ | .mproxy _ => true | _ => false
  if !user a && !user b then
    if let some v ← builtinOp op a b then return v
  else
    let (n, rn, _, _) := opNames op
    let ta ← typeOfM a
    let tb ← typeOfM b
    let tryOp (x y : Value) (name : String) (rev : Bool) : M (Option Value) := do
      if user x then match ← special x name with
        | some f => match ← call f #[x, y] with
          | .notImpl => return none
          | r => return some r
        | none => return none
      else if rev then builtinOp op a.prim b else builtinOp op a b.prim
    let same := isCls ta tb
    let rfirst ← if same then pure false else do
      if !(← isSubclassRaw tb ta) then pure false else
      match ← lookupMro ta rn, ← lookupMro tb rn with
        | some x, some y => pure !(x.is y)
        | none, some _ => pure true
        | _, _ => pure false
    if rfirst then if let some r ← tryOp b a rn true then return r
    if let some r ← tryOp a b n false then return r
    if !rfirst && !same && user b then if let some r ← tryOp b a rn true then return r
    if let some v ← (← binHook.get) op a b then return v
  if op == .mult then
    -- repetition accepts any object with `__index__`
    if isSeqV a && !(b.prim matches .int _) then if let some n ← index? b then return ← done (← builtinOp op a.prim (.int n)) a b
    if isSeqV b && !(a.prim matches .int _) then if let some n ← index? a then return ← done (← builtinOp op (.int n) b.prim) a b
  badOp op a b inplace
where
  done (r : Option Value) (a b : Value) : M Value := do
    match r with | some r => return r | none => badOp op a b inplace

def unop (op : UnaryOp) (v : Value) : M Value := do
  match op, v with
  | .not_, v => return .bool !(← truthy v)
  | .uSub, .int n => return .int (-n)
  | .uSub, .float f => return .float (-f)
  | .uSub, .complex a b => return .complex (-a) (-b)
  | .uAdd, .int _ | .uAdd, .float _ | .uAdd, .complex .. => return v
  | .invert, .int n => return .int (-n - 1)
  | .uSub, .bool b => return .int (if b then -1 else 0)
  | .uAdd, .bool b => return .int (if b then 1 else 0)
  | .invert, .bool b => return .int (if b then -2 else -1)
  | _, _ =>
    let (n, sym) := match op with
      | .uSub => ("__neg__", "-") | .uAdd => ("__pos__", "+") | _ => ("__invert__", "~")
    match ← special v n with
    | some f => call f #[v]
    | none => typeError s!"bad operand type for unary {sym}: '{← typeName v}'"

-- ============================================================
-- Iteration
-- ============================================================

def mkIter (kind : String) (it : Iter) : BaseIO Value := return .iter kind (← mkU it)

partial def iterOpt (v : Value) : M (Option Value) := do
  match v with
  | .list r => return some (← mkIter "list_iterator" (.list r 0))
  | .tuple a => return some (← mkIter "tuple_iterator" (.arr a 0))
  | .str s => return some (← mkIter (if s.length == s.utf8ByteSize then "str_ascii_iterator" else "str_iterator") (.str s 0))
  | .range a b s => return some (← mkIter "range_iterator" (.range a s (rangeLen a b s)))
  | .dict r => return some (← mkIter "dict_keyiterator" (.dict 0 r 0 (← rdDict r).live))
  | .dview k r => return some (← mkIter (if k == 0 then "dict_keyiterator" else if k == 1 then "dict_valueiterator" else "dict_itemiterator") (.dict k r 0 (← rdDict r).live))
  | .set r | .fset r => return some (← mkIter "set_iterator" (.set r 0 (← rdSet r).used))
  | .bytes b => return some (← mkIter "bytes_iterator" (.arr (b.data.map fun x => .int x.toNat) 0))
  | .bytearray _ | .mview (.bytearray _) => return some (← mkIter "bytearray_iterator" (.getitem v 0))
  | .iter .. | .gen 0 _ => return some v
  | .mproxy v => iterOpt v
  | _ => match ← special v "__iter__" with
    | some f =>
      let i ← call f #[v]
      if i matches .iter .. | .gen 0 _ then return some i
      if (← lookupMro (← typeOfM i) "__next__").isNone then typeError s!"iter() returned non-iterator of type '{← typeName i}'"
      return some i
    | none =>
      if ← isNoneSlot v "__iter__" then return none
      match ← special v "__getitem__" with
      | some _ => if v matches .cls _ then return none else return some (← mkIter "iterator" (.getitem v 0))
      | none => return none

def getIter (v : Value) : M Value := do
  match ← iterOpt v with
  | some i => return i
  | none => typeError s!"'{← typeName v}' object is not iterable"

/-- Resume an awaitable: `inl` when it suspends with a value, `inr` with its result. -/
initialize agenHook : Cell (Value → Except Value Value → M (Value ⊕ Value)) ← mkCell fun _ _ => pure (.inr .none)
initialize getitemHook : Cell (Value → Value → M Value) ← mkCell fun _ _ => pure .none
initialize eqHook : Cell (Value → Value → M Bool) ← mkCell fun _ _ => pure false

def nextEntry (d : Dict) (i : Nat) : Option (Nat × Entry) :=
  if h : i < d.entries.size then
    match d.entries[i].k with
    | .unbound => nextEntry d (i + 1)
    | _ => some (i, d.entries[i])
  else none
termination_by d.entries.size - i

def nextElem (s : PSet) (i : Nat) : Option (Nat × Value) :=
  if h : i < s.tab.size then
    match s.tab[i].k with
    | .unbound | .dummy => nextElem s (i + 1)
    | k => some (i, k)
  else none
termination_by s.tab.size - i

/-- Next item, or `none` at the end. -/
partial def next? (it : Value) : M (Option Value) := do
  match it with
  | .iter _ r =>
    let c := r.ref Iter
    match ← c.get with
    | .done => return none
    | .arr a i => if h : i < a.size then c.set (.arr a (i + 1)); return some a[i] else c.set .done; return none
    | .list l i =>
      let a ← rdList l
      if h : i < a.size then c.set (.list l (i + 1)); return some a[i] else c.set .done; return none
    | .revList l i =>
      let a ← rdList l
      if i > 0 && i ≤ a.size then c.set (.revList l (i - 1)); return a[i - 1]? else c.set .done; return none
    | .str s p =>
      if p.byteIdx < s.utf8ByteSize then
        c.set (.str s (p.next s))
        return some (.str (p.get s).toString)
      else c.set .done; return none
    | .range x st n =>
      match n with
      | 0 => return none
      | n + 1 => c.set (.range (x + st) st n); return some (.int x)
    | .dict k d i live =>
      let dd ← rdDict d
      if dd.live != live then raise "RuntimeError" "dictionary changed size during iteration"
      match nextEntry dd i with
      | none => c.set .done; return none
      | some (i, e) =>
        c.set (.dict k d (i + 1) live)
        return some (if k == 0 then e.k else if k == 1 then e.v else .tuple #[e.k, e.v])
    | .set s i used =>
      let ss ← rdSet s
      if ss.used != used then raise "RuntimeError" "Set changed size during iteration"
      match nextElem ss i with
      | none => c.set .done; return none
      | some (i, k) => c.set (.set s (i + 1) used); return some k
    | .map f its =>
      let mut args := #[]
      for i in its do
        match ← next? i with
        | some v => args := args.push v
        | none => return none
      return some (← call f args)
    | .filter f i =>
      repeat do
        let some v ← next? i | return none
        if ← (if f matches .none then truthy v else do truthy (← call f #[v])) then return some v
      return none
    | .zip its strict =>
      if its.isEmpty then return none
      let mut args := #[]
      for h : k in [0:its.size] do
        match ← next? its[k] with
        | some v => args := args.push v
        | none =>
          if strict then
            if k > 0 then valueError s!"zip() argument {k + 1} is shorter than argument{if k == 1 then "" else "s"} {if k == 1 then "1" else s!"1-{k}"}"
            for j in [1:its.size] do
              if (← next? its[j]!).isSome then
                valueError s!"zip() argument {j + 1} is longer than argument{if j == 1 then "" else "s"} {if j == 1 then "1" else s!"1-{j}"}"
          return none
      return some (.tuple args)
    | .enum i n =>
      let some v ← next? i | return none
      c.set (.enum i (n + 1))
      return some (.tuple #[.int n, v])
    | .getitem o i =>
      try
        let v ← (← getitemHook.get) o (.int i)
        c.set (.getitem o (i + 1))
        return some v
      catch e =>
        if (← isExc e "IndexError") || (← isExc e "StopIteration") then c.set .done; return none
        throw e
    | .call f s =>
      let v ← call f #[]
      if ← (← eqHook.get) v s then c.set .done; return none
      return some v
    | .fn f _ => f
    | .coro g => match g with
      | .gen _ r => (← genHook.get) r (.ok .none)
      | _ => return none
    | .agen .. => match ← (← agenHook.get) it (.ok .none) with
      | .inl y => return some y
      | .inr r => throw (← mkExc (excT "StopIteration") #[r])
  | .gen _ r => (← genHook.get) r (.ok .none)
  | _ => match ← special it "__next__" with
    | some f =>
      try return some (← call f #[it])
      catch e => if ← isExc e "StopIteration" then return none else throw e
    | none => typeError s!"'{← typeName it}' object is not an iterator"

/-- Call `f` on every item until it returns false. -/
@[specialize] partial def forEach (v : Value) (f : Value → M Bool) : M Unit := do
  match v with
  | .tuple a => for x in a do if !(← f x) then return
  | _ =>
    let it ← getIter v
    repeat do
      let some x ← next? it | return
      if !(← f x) then return

/-- All items of an iterable. -/
def toArr (v : Value) : M (Array Value) := do
  match v with
  | .tuple a => return a
  | .list r => rdList r
  | .dict r => return (← rdDict r).keys
  | .dview k r => do
    let d ← rdDict r
    return if k == 0 then d.keys else if k == 1 then d.values else d.items.map fun (k, v) => .tuple #[k, v]
  | .set r | .fset r => return (← rdSet r).elems
  | .range a b s => return (Array.range (rangeLen a b s)).map fun (i : Nat) => .int (a + s * (i : Int))
  | _ =>
    let it ← getIter v
    let mut out := #[]
    repeat do
      match ← next? it with
      | some x => out := out.push x
      | none => break
    return out

-- ============================================================
-- Equality, ordering, hashing
-- ============================================================

def cmpNames : CmpOp → String × String × String
  | .eq => ("__eq__", "__eq__", "==")
  | .notEq => ("__ne__", "__ne__", "!=")
  | .lt => ("__lt__", "__gt__", "<")
  | .ltE => ("__le__", "__ge__", "<=")
  | .gt => ("__gt__", "__lt__", ">")
  | .gtE => ("__ge__", "__le__", ">=")
  | _ => ("", "", "")

def ordBool (op : CmpOp) (lt eq : Bool) : Bool :=
  match op with
  | .eq => eq | .notEq => !eq | .lt => lt | .ltE => lt || eq | .gt => !lt && !eq | .gtE => !lt | _ => false

/-- Compare an integer with a finite float exactly. -/
def cmpIntFloat (n : Int) (f : Float) : Ordering :=
  let (neg, m, e) := floatParts f
  let m : Int := if neg then -(m : Int) else m
  if e ≥ 0 then compare n (m * (1 <<< e.toNat : Nat)) else compare (n * (1 <<< (-e).toNat : Nat)) m

def bytesLt (a b : ByteArray) : Bool := a.data.toList < b.data.toList

mutual

/-- Comparison of plain builtin values; `none` if undefined for these types. -/
partial def primCmp (op : CmpOp) (a b : Value) : M (Option Bool) := do
  let isEq := op == .eq || op == .notEq
  match a, b with
  | .int x, .int y => return some (ordBool op (x < y) (x == y))
  | .str x, .str y => return some (ordBool op (x < y) (x == y))
  | .float x, .float y => return some (flt x y)
  | .none, .none => if isEq then return some (op == .eq) else return none
  | .tuple x, .tuple y => some <$> recurse " in comparison" (seqCmp op x y)
  | .list x, .list y => if isEq && x.addr == y.addr then return some (op == .eq) else some <$> recurse " in comparison" (seqCmp op (← rdList x) (← rdList y))
  | .dict x, .dict y => if isEq then return some ((← recurse " in comparison" (dictEq x y)) == (op == .eq)) else return none
  | .set x, .set y | .fset x, .fset y | .set x, .fset y | .fset x, .set y => do
    let sx ← rdSet x
    let sy ← rdSet y
    match op with
    | .eq | .notEq => return some ((sx.used == sy.used && (← subset sx sy)) == (op == .eq))
    | .ltE => return some (sx.used ≤ sy.used && (← subset sx sy))
    | .lt => return some (sx.used < sy.used && (← subset sx sy))
    | .gtE => return some (sy.used ≤ sx.used && (← subset sy sx))
    | .gt => return some (sy.used < sx.used && (← subset sy sx))
    | _ => return none
  | .range a b s, .range c d t =>
    let n := rangeLen a b s
    let m := rangeLen c d t
    if isEq then return some ((n == m && (n == 0 || (a == c && (n == 1 || s == t)))) == (op == .eq)) else return none
  | .complex x y, _ => cplx x y b
  | _, .complex x y => cplx x y a
  | .slice a b c, .slice d e f => primCmp op (.tuple #[a, b, c]) (.tuple #[d, e, f])
  | .dview _ _, _ | _, .dview _ _ =>
    let k : Value → M (Option Value) := fun v => do match v with
      | .dview 1 _ => return none
      | .dview _ _ | .set _ | .fset _ => return some (.set (← mkU (← setOf (← toArr v))))
      | _ => return none
    match ← k a, ← k b with
    | some x, some y => primCmp op x y
    | _, _ => idCmp isEq
  | _, _ =>
    if isNum a && isNum b then
      match a, b with
      | .float f, _ => return some (mixed (intOf b) f true)
      | _, .float f => return some (mixed (intOf a) f false)
      | _, _ => return some (ordBool op (intOf a < intOf b) (intOf a == intOf b))
    match ← bytesOf? a, ← bytesOf? b with
    | some x, some y => return some (ordBool op (bytesLt x y) (x == y))
    | _, _ => idCmp isEq
where
  idCmp (isEq : Bool) : M (Option Bool) := do
    if isEq && a.is b then return some (op == .eq) else return none
  flt (x y : Float) : Bool :=
    match op with
    | .eq => x == y | .notEq => x != y | .lt => x < y | .ltE => x ≤ y | .gt => x > y | .gtE => x ≥ y | _ => false
  mixed (n : Int) (f : Float) (swap : Bool) : Bool :=
    if f.isNaN || f.isInf then (if swap then flt f 0 else flt 0 f) else
    let o := cmpIntFloat n f
    let o := if swap then o.swap else o
    ordBool op (o == .lt) (o == .eq)
  cplx (x y : Float) (o : Value) : M (Option Bool) := do
    if !(op == .eq || op == .notEq) then return none
    let e := match o with
      | .complex u v => x == u && y == v
      | o => match toFloat? o with | some f => y == 0 && x == f | none => false
    return some (e == (op == .eq))

partial def subset (a b : PSet) : M Bool := do
  for e in a.live do
    if !(← b.locate e.h e.k eqv).1 then return false
  return true

partial def dictEq (x y : U) : M Bool := do
  if x.addr == y.addr then return true
  let a ← rdDict x
  let b ← rdDict y
  if a.live != b.live then return false
  for e in a.entries do
    match e.k with
    | .unbound => pure ()
    | k => match ← b.get? e.h k eqv with
      | none => return false
      | some v => if !(← eqv e.v v) then return false
  return true

partial def seqCmp (op : CmpOp) (a b : Array Value) : M Bool := do
  if op == .eq || op == .notEq then
    if a.size != b.size then return op == .notEq
    for h : i in [0:a.size] do
      if !(← eqv a[i] b[i]!) then return op == .notEq
    return op == .eq
  for i in [0:min a.size b.size] do
    if !(← eqv a[i]! b[i]!) then return ← truthy (← richcmp op a[i]! b[i]!)
  return ordBool op (a.size < b.size) (a.size == b.size)

/-- Rich comparison returning whatever the operands' methods return. -/
partial def richcmp (op : CmpOp) (a b : Value) : M Value := do
  let user : Value → Bool | .obj .. | .cls _ | .mproxy _ => true | _ => false
  if !user a && !user b then
    if let some r ← primCmp op a b then return .bool r
  else
    let (n, rn, _) := cmpNames op
    let tryOp (x y : Value) (name : String) : M (Option Value) := do
      if user x then match ← special x name with
        | some f => match ← call f #[x, y] with
          | .notImpl => return none
          | r => return some r
        | none => return none
      else if y.prim matches .obj .. then return none
      else return (← primCmp op a.prim b.prim).map .bool
    let ta ← typeOfM a
    let tb ← typeOfM b
    let rfirst ← if isCls ta tb then pure false else isSubclassRaw tb ta
    if rfirst then if let some r ← tryOp b a rn then return r
    if let some r ← tryOp a b n then return r
    if !rfirst then if let some r ← tryOp b a rn then return r
  match op with
  | .eq => return .bool (a.is b)
  | .notEq => return .bool !(a.is b)
  | _ => typeError s!"'{(cmpNames op).2.2}' not supported between instances of '{← typeName a}' and '{← typeName b}'"

/-- `a is b or a == b`, as containers compare. -/
partial def eqv (a b : Value) : M Bool := do
  match keyEqFast a b with
  | some r => return r
  | none =>
    if a.handle?.isSome && a.is b then return true
    truthy (← richcmp .eq a b)

partial def hashV (v : Value) : M UInt64 := do
  match v with
  | .str s => return hashStr s
  | .int n => return hashInt n
  | .bool b => return if b then 1 else 0
  | .none => return 0xFCA86420
  | .float f => return hashFloat f
  | .complex a b => return hashFloat a + 1000003 * hashFloat b
  | .bytes b => return hash b
  | .tuple a => return hashTupleOf (← a.mapM hashV)
  | .fset r =>
    let mut h : UInt64 := 1927868237
    for e in (← rdSet r).live do h := h ^^^ ((e.h ^^^ (89869747 : UInt64) ^^^ (e.h <<< (16 : UInt64))) * (3644798167 : UInt64))
    return h * 69069 + 907133923
  | .range a b s =>
    let n := rangeLen a b s
    hashV (.tuple #[.int n, if n == 0 then .none else .int a, if n ≤ 1 then .none else .int s])
  | .obj .. | .cls _ => match ← lookupMro (← typeOfM v) "__hash__" with
    | some .none | none => typeError s!"unhashable type: '{← typeName v}'"
    | some f => match (← call (← match f with | .func _ | .bi _ 1 _ | .bi _ 2 _ => pure f | _ => return ← viaBind f) #[v]).prim with
      | .int n => return ofInt n
      | .bool b => return if b then 1 else 0
      | _ => typeError "__hash__ method should return an integer"
  | .meth s f => return (← match s.handle? with | some r => pure (r.addr.toUInt64 >>> 4) | none => hashV s) * 31 + (← hashV f)
  | .mview _ => return hash ((← bytesOf? v).getD .empty)
  | .list _ | .dict _ | .set _ | .bytearray _ | .slice .. | .dview .. => typeError s!"unhashable type: '{← typeName v}'"
  | .ellipsis => return 7
  | .notImpl => return 11
  | .mproxy v => hashV v
  | _ => ident
where
  /-- A hash returned by `__hash__`: kept if it fits in 64 bits. -/
  ofInt (n : Int) : UInt64 :=
    if -9223372036854775808 ≤ n && n ≤ 9223372036854775807 then (if n == -1 then intToU64 (-2) else intToU64 n) else hashInt n
  viaBind (f : Value) : M UInt64 := do
    match (← call (← bind f v (← typeOfM v)) #[]).prim with
    | .int n => return ofInt n
    | _ => typeError "__hash__ method should return an integer"
  ident : M UInt64 := do
    match v.handle? with
    | some r => return (r.addr.toUInt64 >>> 4)
    | none => typeError s!"unhashable type: '{← typeName v}'"

partial def setOf (a : Array Value) : M PSet := do
  let mut s := PSet.empty
  for x in a do s ← setAdd s x
  return s

partial def setAdd (s : PSet) (x : Value) : M PSet := do
  let h ← hashV x
  let (found, i) ← s.locate h x eqv
  return if found then s else s.insertAt i h x

end

def setHas (s : PSet) (x : Value) : M Bool := do return (← s.locate (← hashV x) x eqv).1
def setDel (s : PSet) (x : Value) : M (Option PSet) := do
  let (found, i) ← s.locate (← hashV x) x eqv
  return if found then some (s.eraseAt i) else none
/-- Merge entries whose hashes are known. -/
def setMerge (s : PSet) (es : Array SEntry) : M PSet := do
  let mut s := s.reserve es.size
  for e in es do
    let (found, i) ← s.locate e.h e.k eqv
    if !found then s := s.insertAt i e.h e.k
  return s

def dictGet? (d : Dict) (k : Value) : M (Option Value) := do
  match k with
  | .str s => return d.getStr? s
  | _ => d.get? (← hashV k) k eqv
def dictSet (d : Dict) (k v : Value) : M Dict := do
  match k with
  | .str s => return d.setStr s v
  | _ =>
    let h ← hashV k
    match ← d.find h k eqv with
    | some i => return d.setAt i v
    | none => return d.push h k v
/-- Set through the reference, keeping the dict unshared. -/
def dictSetR (r : U) (k v : Value) : M Unit := do
  match k with
  | .str s => modDict r (·.setStr s v)
  | _ =>
    let h ← hashV k
    match ← (← rdDict r).find h k eqv with
    | some i => modDict r (·.setAt i v)
    | none => modDict r (·.push h k v)
def dictDel (r : U) (k : Value) : M (Option Value) := do
  let h ← hashV k
  let d ← rdDict r
  match ← d.find h k eqv with
  | some i =>
    let v := d.entries[i]!.v
    modDict r (·.eraseAt i)
    return some v
  | none => return none

-- ============================================================
-- Text
-- ============================================================

/-- Limit on the length of decimal integers in text, 0 for none. -/
initialize maxDigits : Cell Nat ← mkCell 4300
/-- `repr` of modules. -/
initialize modReprHook : Cell Value ← mkCell .none

def withReprGuard (v : Value) (rec_ : String) (x : M String) : M String := do
  match v.handle? with
  | none => x
  | some u =>
    let a := u.addr
    if (← reprStack.get).contains a then return rec_
    reprStack.modify (·.push a)
    try
      let r ← x
      reprStack.modify (·.pop)
      return r
    catch e =>
      reprStack.modify (·.pop)
      throw e

/-- `id()`: an address, or a number derived from the value of immutable objects without one. -/
partial def idOf (v : Value) : Nat :=
  match v.handle? with
  | some u => u.addr.toNat
  | none => match v with
    | .tuple a => if a.isEmpty then 0x7F0000001000 else (arrAddr a).toNat
    | .none => 0x7F0000000010 | .bool b => if b then 0x7F0000000020 else 0x7F0000000030
    | .ellipsis => 0x7F0000000040 | .notImpl => 0x7F0000000050
    | .int n => 0x600000000000 + 32 * (hashInt n).toNat % 0x100000000000
    | .str s => 0x500000000000 + 16 * (hashStr s).toNat % 0x100000000000
    | .float f => 0x400000000000 + 16 * f.toBits.toNat % 0x100000000000
    | .bytes b => 0x300000000000 + 16 * (hash b).toNat % 0x100000000000
    | .meth a b => (idOf a * 31 + idOf b) % 0x7FFFFFFFFFFF
    | .mview v | .mproxy v => idOf v + 8
    | .slice a b c => (idOf a * 961 + idOf b * 31 + idOf c) % 0x7FFFFFFFFFFF
    | .super a b => (idOf a * 37 + idOf b) % 0x7FFFFFFFFFFF
    | .complex a b => 0x200000000000 + (a.toBits.toNat * 31 + b.toBits.toNat) % 0x100000000000
    | .range a b c => 0x100000000000 + (a.natAbs * 961 + b.natAbs * 31 + c.natAbs) % 0x100000000000
    | _ => 0

def addrText (v : Value) : String := "0x" ++ hexPad (idOf v) 12

def qualName (c : Value) : BaseIO String := do
  let .cls r := c | return "?"
  let cd ← rdCls r
  let d ← rdDict cd.ns
  let q := match d.getStr? "__qualname__" with | some (.str q) => q | _ => cd.name
  return match d.getStr? "__module__" with
  | some (.str m) => if m == "builtins" then q else m ++ "." ++ q
  | _ => q

mutual
partial def reprV (v : Value) : M String := do
  match v with
  | .str s => return strRepr s
  | .int n => intText n
  | .none => return "None"
  | .bool b => return if b then "True" else "False"
  | .float f => return floatRepr f
  | .complex a b => return complexRepr a b
  | .bytes b => return bytesRepr b
  | .bytearray r => return s!"bytearray({bytesRepr (← (r.ref ByteArray).get)})"
  | .ellipsis => return "Ellipsis"
  | .notImpl => return "NotImplemented"
  | .tuple a => recurse " while getting the repr of an object" do
    let es ← a.mapM reprV
    return if es.size == 1 then s!"({es[0]!},)" else "(" ++ ", ".intercalate es.toList ++ ")"
  | .list r => withReprGuard v "[...]" <| recurse " while getting the repr of an object" do
    let mut out := #[]
    let mut i := 0
    -- items may change while their `__repr__` runs
    while i < (← rdList r).size do
      out := out.push (← reprV (← rdList r)[i]!)
      i := i + 1
    return "[" ++ ", ".intercalate out.toList ++ "]"
  | .dict r => withReprGuard v "{...}" <| recurse " while getting the repr of an object" do
    let es ← (← rdDict r).items.mapM fun (k, v) => return s!"{← reprV k}: {← reprV v}"
    return "{" ++ ", ".intercalate es.toList ++ "}"
  | .set r => withReprGuard v "set(...)" do
    let es ← (← rdSet r).elems.mapM reprV
    return if es.isEmpty then "set()" else "{" ++ ", ".intercalate es.toList ++ "}"
  | .fset r => withReprGuard v "frozenset(...)" do
    let es ← (← rdSet r).elems.mapM reprV
    return if es.isEmpty then "frozenset()" else "frozenset({" ++ ", ".intercalate es.toList ++ "})"
  | .dview k r => do
    let n := if k == 0 then "dict_keys" else if k == 1 then "dict_values" else "dict_items"
    -- shares the guard of its dict through the inner list
    let u ← (withReprGuard (.dict r) "..." do
      let es ← (← toArr v).mapM reprV
      return s!"{n}([{", ".intercalate es.toList}])")
    return u
  | .slice a b c => return s!"slice({← reprV a}, {← reprV b}, {← reprV c})"
  | .range a b s => return if s == 1 then s!"range({a}, {b})" else s!"range({a}, {b}, {s})"
  | .cls _ => match ← special v "__repr__" with
    | some f@(.func _) => strOf (← call f #[v])
    | _ => return s!"<class '{← qualName v}'>"
  | .obj .. => match ← special v "__repr__" with
    | some f => strOf (← call f #[v])
    | none => return "<object>"
  | .func r => return s!"<function {(← rdFunc r).qual} at {addrText v}>"
  | .bi n k r => do
    let nf ← rdFn r
    if k == 1 || k == 3 then return s!"<method '{n}' of '{← clsName nf.owner}' objects>"
    if k == 2 then return s!"<slot wrapper '{n}' of '{← clsName nf.owner}' objects>"
    if nf.owner matches .cls _ then return s!"<built-in method {n} of type object at {addrText nf.owner}>"
    return s!"<built-in function {n}>"
  | .meth s f =>
    match f with
    | .bi n k _ =>
      let t ← typeName s
      return if k == 2 then s!"<method-wrapper '{n}' of {t} object at {addrText s}>" else s!"<built-in method {n} of {t} object at {addrText s}>"
    | _ =>
      let q ← match ← getattr? f "__qualname__" with | some (.str q) => pure q | _ => match ← getattr? f "__name__" with | some (.str q) => pure q | _ => pure "?"
      return s!"<bound method {q} of {← reprV s}>"
  | .module _ => strOf (← call (← modReprHook.get) #[v])
  | .gen k r => return s!"<{if k == 0 then "generator" else if k == 1 then "coroutine" else "async_generator"} object {(← (r.ref GenState).get).qual} at {addrText v}>"
  | .super c s => do
    let cr ← reprV c
    if s matches .none then return s!"<super: {cr}, NULL>"
    let own ← if s matches .cls _ then isSubclassRaw s c else pure false
    let t ← if own then pure s else typeOfM s
    return s!"<super: {cr}, <{← clsName t} object>>"
  | .mview _ => return s!"<memory at {addrText v}>"
  | .mproxy v => return s!"mappingproxy({← reprV v})"
  | .desc m r => do
    let d ← (r.ref DescData).get
    return s!"<{if m then "member" else "attribute"} '{d.name}' of '{← clsName d.owner}' objects>"
  | .cell r => match ← (r.ref Value).get with
    | .unbound => return s!"<cell at {addrText v}: empty>"
    | x => return s!"<cell at {addrText v}: {← typeName x} object at {addrText x}>"
  | _ => return s!"<{← typeName v} object at {addrText v}>"
where
  strOf (r : Value) : M String := do
    match r.prim with
    | .str s => return s
    | _ => typeError s!"__repr__ returned non-string (type {← typeName r})"
/-- Decimal text of an integer, refused beyond the configured number of digits. -/
partial def intText (n : Int) : M String := do
  let lim ← maxDigits.get
  if lim > 0 && n.natAbs.log2 > 2128 then
    let t := toString n
    if (if n < 0 then t.length - 1 else t.length) > lim then
      valueError s!"Exceeds the limit ({lim} digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"
    return t
  return toString n
end

def strV (v : Value) : M String := do
  match v with
  | .str s => return s
  | .int n => intText n
  | .obj .. | .cls _ => match ← special v "__str__" with
    | some f => match (← call f #[v]).prim with
      | .str s => return s
      | r => typeError s!"__str__ returned non-string (type {← typeName r})"
    | none => reprV v
  | _ => reprV v

def liftE {α : Type} (x : Except String α) : M α :=
  match x with
  | .ok a => return a
  | .error m => valueError m

def formatV (v : Value) (spec : String) : M String := do
  if v matches .obj .. | .cls _ then
    if let some f ← special v "__format__" then
      match (← call f #[v, .str spec]).prim with
      | .str s => return s
      | r => typeError s!"__format__ must return a str, not {← typeName r}"
  if spec.isEmpty then return ← strV v
  if (v matches .complex ..) then return ← fmtComplex v spec
  if !(v matches .str _ | .int _ | .bool _ | .float _) then typeError s!"unsupported format string passed to {← typeName v}.__format__"
  let sp ← match parseSpec spec with
    | some s => pure s
    | none => valueError s!"Invalid format specifier '{spec}' for object of type '{← typeName v}'"
  match v with
  | .str s => liftE (fmtStr sp s)
  | .int n => liftE (fmtInt sp n)
  | .bool b => if sp.ty.isNone then liftE (fmtStr sp (if b then "True" else "False")) else liftE (fmtInt sp (if b then 1 else 0))
  | .float f => liftE (fmtFloat sp f)
  | _ => typeError s!"unsupported format string passed to {← typeName v}.__format__"
where
  fmtComplex (v : Value) (spec : String) : M String := do
    let .complex a b := v | return ""
    let some sp := parseSpec spec | valueError s!"Invalid format specifier '{spec}' for object of type 'complex'"
    if sp.fill == '0' && sp.align == some '=' then valueError "Zero padding is not allowed in complex format specifier"
    if sp.align == some '=' then valueError "'=' alignment flag is not allowed in complex format specifier"
    let one := { sp with width := 0, align := none, fill := ' ' }
    let skipRe := sp.ty.isNone && a == 0 && !(1.0 / a < 0)
    let ps := if sp.ty.isNone && sp.prec.isNone then { one with ty := some 'r' } else if sp.ty.isNone then { one with ty := some 'g' } else one
    let num (sp : Spec) (f : Float) : M String := do
      if sp.ty == some 'r' then
        let t := floatRepr f.abs
        let t := if t.endsWith ".0" then (t.dropEnd 2).toString else t
        return (if isNegF f then "-" else if sp.sign == '+' then "+" else if sp.sign == ' ' then " " else "") ++ t
      else liftE (fmtFloat sp f)
    let im ← num (if skipRe then ps else { ps with sign := '+' }) b
    let re ← if skipRe then pure "" else num ps a
    let body := re ++ im ++ "j"
    let body := if sp.ty.isNone && !skipRe then s!"({body})" else body
    let pad := sp.width - body.length
    let f := fun n => rep sp.fill n
    return match sp.align with
    | some '<' => body ++ f pad
    | some '^' => f (pad / 2) ++ body ++ f (pad - pad / 2)
    | _ => f pad ++ body

-- ============================================================
-- Subscripts
-- ============================================================

/-- Start, step and item count of a slice over `n` items. -/
def sliceSpan (a b c : Value) (n : Nat) : M (Int × Int × Nat) := do
  let opt (v : Value) : M (Option Int) := do
    if v matches .none then return none
    match ← index? v with
    | some i => return some i
    | none => typeError "slice indices must be integers or None or have an __index__ method"
  let step := (← opt c).getD 1
  if step == 0 then valueError "slice step cannot be zero"
  let n : Int := n
  let (lo, hi) := if step > 0 then (0, n) else (-1, n - 1)
  let clamp (x : Int) : Int := let x := if x < 0 then x + n else x; max lo (min hi x)
  let s := ((← opt a).map clamp).getD (if step > 0 then lo else hi)
  let e := ((← opt b).map clamp).getD (if step > 0 then hi else lo)
  return (s, step, rangeLen s e step)

def pick {α : Type} [Inhabited α] (a : Array α) (sp : Int × Int × Nat) : Array α :=
  let (s, st, n) := sp
  if st == 1 then a.extract s.toNat (s.toNat + n)
  else (Array.range n).map fun (i : Nat) => a[(s + st * (i : Int)).toNat]!

/-- Normalised index or IndexError. -/
def normIdx (i : Int) (n : Nat) (what : String) : M Nat := do
  let j := if i < 0 then i + n else i
  if j < 0 || j ≥ n then indexError s!"{what} index out of range"
  return j.toNat

def isAsciiS (s : String) : Bool := s.length == s.utf8ByteSize

/-- Characters of the last long non-ASCII string that was indexed. -/
initialize lastChars : Cell (String × Array Char) ← mkCell ("", #[])
unsafe def sameStrImpl (a b : String) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b
@[implemented_by sameStrImpl] def sameStr (a b : String) : Bool := a == b

def charsOf (s : String) : BaseIO (Array Char) := do
  let (t, a) ← lastChars.get
  if sameStr s t then return a
  let a := s.foldl (·.push ·) (Array.mkEmpty s.length)
  if a.size > 16 then lastChars.set (s, a)
  return a

def strAt (s : String) (i : Nat) : BaseIO Char := do
  if isAsciiS s then return String.Pos.Raw.get s ⟨i⟩ else return (← charsOf s)[i]!

def strSlice (s : String) (sp : Int × Int × Nat) : String :=
  let (st, step, n) := sp
  if step == 1 && isAsciiS s then String.Pos.Raw.extract s ⟨st.toNat⟩ ⟨st.toNat + n⟩
  else (pick (s.foldl (·.push ·) (Array.mkEmpty s.length)) sp).foldl String.push ""

def needIdx (v : Value) (what : String) : M Int := do
  match v with
  | .int n => return n
  | _ => match ← index? v with
    | some n => return n
    | none => typeError s!"{what} indices must be integers{if what == "range" then "" else " or slices"}, not {← typeName v}"

/-- `cls[item]` for classes without `__class_getitem__`. -/
initialize aliasHook : Cell (Value → Value → M Value) ← mkCell fun a _ => pure a

partial def getitem (o i : Value) : M Value := do
  match o with
  | .list r =>
    let a ← rdList r
    match i with
    | .slice x y z => mkList (pick a (← sliceSpan x y z a.size))
    | _ => return a[← normIdx (← needIdx i "list") a.size "list"]!
  | .tuple a => match i with
    | .slice x y z => return .tuple (pick a (← sliceSpan x y z a.size))
    | _ => return a[← normIdx (← needIdx i "tuple") a.size "tuple"]!
  | .dict r => match ← dictGet? (← rdDict r) i with
    | some v => return v
    | none => keyError i
  | .str s => match i with
    | .slice x y z => return .str (strSlice s (← sliceSpan x y z s.length))
    | _ => return .str (← strAt s (← normIdx (← needIdx i "string") s.length "string")).toString
  | .bytes b => bytesItem b (fun r => return .bytes r)
  | .bytearray r => bytesItem (← (r.ref ByteArray).get) (fun r => return .bytearray (← mkU r))
  | .mview _ => bytesItem ((← bytesOf? o).getD .empty) (fun r => return .mview (.bytes r))
  | .range a b s =>
    let n := rangeLen a b s
    match i with
    | .slice x y z =>
      let (st, step, m) ← sliceSpan x y z n
      return .range (a + s * st) (a + s * (st + step * m)) (s * step)
    | _ => return .int (a + s * (← normIdx (← needIdx i "range") n "range object"))
  | .mproxy v => getitem v i
  | .cls r =>
    if let some g ← special o "__getitem__" then return ← call g #[o, i]
    if isCls o typeT then return ← (← aliasHook.get) o i
    match ← tryAttr o "__class_getitem__" with
    | some f => call f #[i]
    | none => typeError s!"type '{(← rdCls r).name}' is not subscriptable"
  | _ => match ← special o "__getitem__" with
    | some f => call f #[o, i]
    | none => typeError s!"'{← typeName o}' object is not subscriptable"
where
  bytesItem (b : ByteArray) (wrap : ByteArray → M Value) : M Value := do
    match i with
    | .slice x y z =>
      let (s, st, n) ← sliceSpan x y z b.size
      wrap (if st == 1 then b.extract s.toNat (s.toNat + n) else ⟨pick b.data (s, st, n)⟩)
    | _ => return .int (b.get! (← normIdx (← needIdx i "byte") b.size "index")).toNat

/-- Replace the span of a slice. -/
def spliceArr {α : Type} [Inhabited α] (a : Array α) (sp : Int × Int × Nat) (xs : Array α) : M (Array α) := do
  let (s, st, n) := sp
  if st == 1 then return a.extract 0 s.toNat ++ xs ++ a.extract (s.toNat + n) a.size
  if xs.size != n then valueError s!"attempt to assign sequence of size {xs.size} to extended slice of size {n}"
  let mut a := a
  for i in [0:n] do a := a.set! (s + st * i).toNat xs[i]!
  return a

def byteOf (v : Value) : M UInt8 := do
  let n ← index v
  if n < 0 || n > 255 then valueError "byte must be in range(0, 256)"
  return n.toNat.toUInt8

def setitem (o i v : Value) : M Unit := do
  match o with
  | .list r => match i with
    | .slice x y z =>
      let xs ← toArr v
      let a ← rdList r
      let a' ← spliceArr a (← sliceSpan x y z a.size) xs
      (r.ref (Array Value)).set a'
    | _ =>
      let k ← normIdx (← needIdx i "list") (← rdList r).size "list assignment"
      (r.ref (Array Value)).modify (·.set! k v)
  | .dict r => dictSetR r i v
  | .bytearray r => match i with
    | .slice x y z =>
      let xs := (← bytesOf? v).getD ⟨← (← toArr v).mapM byteOf⟩
      let a ← (r.ref ByteArray).get
      (r.ref ByteArray).set ⟨← spliceArr a.data (← sliceSpan x y z a.size) xs.data⟩
    | _ =>
      let k ← normIdx (← needIdx i "bytearray") (← (r.ref ByteArray).get).size "bytearray"
      let b ← byteOf v
      (r.ref ByteArray).modify (·.set! k b)
  | .mview m@(.bytearray _) => setitemM m
  | _ => match ← special o "__setitem__" with
    | some f => discard <| call f #[o, i, v]
    | none => typeError s!"'{← typeName o}' object does not support item assignment"
where
  setitemM (m : Value) : M Unit := do
    match m with
    | .bytearray r =>
      let a ← (r.ref ByteArray).get
      match i with
      | .slice x y z =>
        let xs := (← bytesOf? v).getD .empty
        (r.ref ByteArray).set ⟨← spliceArr a.data (← sliceSpan x y z a.size) xs.data⟩
      | _ => do
        let k ← normIdx (← needIdx i "memoryview") a.size "memoryview"
        let b ← byteOf v
        (r.ref ByteArray).modify (·.set! k b)
    | _ => pure ()

def delitem (o i : Value) : M Unit := do
  match o with
  | .list r =>
    let a ← rdList r
    match i with
    | .slice x y z =>
      let (s, st, n) ← sliceSpan x y z a.size
      -- `__index__` may have changed the list
      let a ← rdList r
      let n := min n (rangeLen s (if st > 0 then a.size else -1) st)
      if st == 1 then (r.ref (Array Value)).set (← spliceArr a (s, st, n) #[])
      else
        let mut dead := Array.replicate a.size false
        for k in [0:n] do dead := dead.set! (s + st * (k : Int)).toNat true
        (r.ref (Array Value)).set ((a.zip dead).filterMap fun (x, d) => if d then none else some x)
    | _ =>
      let k ← normIdx (← needIdx i "list") a.size "list assignment"
      (r.ref (Array Value)).modify fun a => if k + 1 == a.size then a.pop else a.eraseIdxIfInBounds k
  | .dict r => if (← dictDel r i).isNone then keyError i
  | .bytearray r =>
    let a ← (r.ref ByteArray).get
    let sp ← match i with
      | .slice x y z => sliceSpan x y z a.size
      | _ => return ← do
        let k ← normIdx (← needIdx i "bytearray") a.size "bytearray"
        (r.ref ByteArray).set (a.extract 0 k ++ a.extract (k + 1) a.size)
    (r.ref ByteArray).set ⟨← spliceArr a.data sp #[]⟩
  | _ => match ← special o "__delitem__" with
    | some f => discard <| call f #[o, i]
    | none => typeError s!"'{← typeName o}' object doesn't support item deletion"

/-- Byte offset of the first occurrence of `p` in `s` at or after offset `i`. -/
partial def findBytes (s p : ByteArray) (i : Nat) : Option Nat :=
  if i + p.size > s.size then none
  else if go i 0 then some i else findBytes s p (i + 1)
where
  go (i k : Nat) : Bool := if k ≥ p.size then true else if s.get! (i + k) == p.get! k then go i (k + 1) else false

partial def contains (o x : Value) : M Bool := do
  match o with
  | .mproxy v => contains v x
  | .list _ | .tuple _ => do
    for y in ← toArr o do if ← eqv y x then return true
    return false
  | .dict r | .dview 0 r => return (← dictGet? (← rdDict r) x).isSome
  | .dview 2 r => match x.prim with
    | .tuple #[k, v] => match ← dictGet? (← rdDict r) k with
      | some w => eqv w v
      | none => return false
    | _ => return false
  | .set r | .fset r => match x.prim with
    | .set y => setHas (← rdSet r) (.fset y)
    | _ => setHas (← rdSet r) x
  | .str s => match x.prim with
    | .str p => return (findBytes s.toUTF8 p.toUTF8 0).isSome
    | _ => typeError s!"'in <string>' requires string as left operand, not {← typeName x}"
  | .range a b s => match x.prim with
    | .int n => return (if s > 0 then a ≤ n && n < b else b < n && n ≤ a) && (n - a) % s == 0
    | _ => iterHas
  | .bytes _ | .bytearray _ | .mview _ =>
    let b := (← bytesOf? o).getD .empty
    match x.prim with
    | .int n =>
      if n < 0 || n > 255 then valueError "byte must be in range(0, 256)"
      return b.data.contains n.toNat.toUInt8
    | _ => match ← bytesOf? x with
      | some p => return (findBytes b p 0).isSome
      | none => typeError s!"a bytes-like object is required, not '{← typeName x}'"
  | _ => match ← special o "__contains__" with
    | some f => truthy (← call f #[o, x])
    | none => if ← isNoneSlot o "__contains__" then typeError s!"'{← typeName o}' object is not a container" else iterHas
where
  iterHas : M Bool := do
    match ← iterOpt o with
    | none => typeError s!"argument of type '{← typeName o}' is not iterable"
    | some it =>
      repeat do
        let some y ← next? it | return false
        if ← eqv y x then return true
      return false

/-- One link of a comparison chain. -/
def compareOp (op : CmpOp) (a b : Value) : M Value := do
  match op with
  | .is_ => return .bool (a.is b)
  | .isNot => return .bool !(a.is b)
  | .in_ => return .bool (← contains b a)
  | .notIn => return .bool !(← contains b a)
  | _ => match a, b with
    | .int x, .int y => return .bool (ordBool op (x < y) (x == y))
    | _, _ => richcmp op a b

-- ============================================================
-- Type tests
-- ============================================================

partial def isSubclass (a c : Value) : M Bool := do
  match c with
  | .tuple cs => cs.anyM (isSubclass a ·)
  | .cls _ =>
    match ← special c "__subclasscheck__" with
    | some f => truthy (← call f #[c, a])
    | none => isSubclassRaw a c
  | _ => match ← special c "__subclasscheck__" with
    | some f => truthy (← call f #[c, a])
    | none => typeError "issubclass() arg 2 must be a class, a tuple of classes, or a union"

def instByClass (v c : Value) : M Bool := do
  let t ← typeOfM v
  let .cls tr := t | return false
  if (← rdCls tr).builtin then return false
  match ← lookupMro t "__class__" with
  | some (.desc ..) => if !(← rdCls tr).hasGetattribute then return false
  | _ => pure ()
  match ← tryAttr v "__class__" with
  | some k@(.cls _) => isSubclassRaw k c
  | _ => return false

partial def isInstance (v c : Value) : M Bool := do
  match c with
  | .tuple cs => cs.anyM (isInstance v ·)
  | .cls r =>
    if isCls (typeOf v) c then return true
    if (← rdCls r).mcls matches .unbound then
      if ← isSubclassRaw (← typeOfM v) c then return true
      -- proxies and mocks claim another class through a `__class__` property
      instByClass v c
    else match ← special c "__instancecheck__" with
      | some f => truthy (← call f #[c, v])
      | none => isSubclassRaw (← typeOfM v) c
  | _ => match ← special c "__instancecheck__" with
    | some f => truthy (← call f #[c, v])
    | none => typeError "isinstance() arg 2 must be a type, a tuple of types, or a union"

/-- `type.__instancecheck__`. -/
partial def typeInstCheck (v c : Value) : M Bool := do
  if ← isSubclassRaw (← typeOfM v) c then return true
  instByClass v c

/-- Stable merge sort. -/
partial def msort (lt : Value → Value → M Bool) (a : Array Value) : M (Array Value) := do
  if a.size ≤ 8 then
    let mut out := #[]
    for x in a do
      let mut k := out.size
      while k > 0 do
        if ← lt x out[k - 1]! then k := k - 1 else break
      out := out.insertIdx! k x
    return out
  let m := a.size / 2
  let x ← msort lt (a.extract 0 m)
  let y ← msort lt (a.extract m a.size)
  let mut out := Array.mkEmpty a.size
  let mut i := 0
  let mut j := 0
  while i < x.size && j < y.size do
    if ← lt y[j]! x[i]! then out := out.push y[j]!; j := j + 1
    else out := out.push x[i]!; i := i + 1
  return out ++ x.extract i x.size ++ y.extract j y.size

def sortV (a : Array Value) (key : Value) (reverse : Bool) : M (Array Value) := do
  let lt (x y : Value) : M Bool := do
    match x, y with
    | .int a, .int b => return a < b
    | .str a, .str b => return a < b
    | _, _ => truthy (← richcmp .lt x y)
  -- reversing before and after keeps equal items in their original order
  let a := if reverse then a.reverse else a
  let r ← if key matches .none then msort lt a else do
    let ks ← a.mapM fun x => return Value.tuple #[← call key #[x], x]
    let p : Value → Nat → Value := fun v i => match v with | .tuple t => t[i]! | v => v
    return ← fin ((← msort (fun x y => lt (p x 0) (p y 0)) ks).map (p · 1))
  fin r
where fin (r : Array Value) : M (Array Value) := return if reverse then r.reverse else r

initialize
  getitemHook.set getitem
  eqHook.set eqv

end LeanPython.VM
