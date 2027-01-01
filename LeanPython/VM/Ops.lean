/- Operators, protocols (iteration, containers, hashing, comparison) and text conversion. -/
import LeanPython.VM.Obj
import LeanPython.VM.Buffer
import LeanPython.VM.Timsort
import LeanPython.VM.Recur
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

/-- Run a native operation that may contain itself, where CPython calls `Py_EnterRecursiveCall`: once, or `units` times for what one operation of ours
does in several of its own. The stack of the thread may end before. -/
def recurse {α : Type} (what : String) (x : M α) (units : Nat := 1) : M α := do
  let d ← cDepth.get
  if (← stackLow) || d + units > cLimit then raise "RecursionError" s!"maximum recursion depth exceeded{what}"
  cDepth.set (d + units)
  try
    let r ← x
    cDepth.set d
    return r
  catch e =>
    cDepth.set d
    throw e

-- ============================================================
-- Truth, integers
-- ============================================================

def lenOpt (v : @& Value) : M (Option Nat) := do
  match v with
  | .str s => return some s.length
  | .wide s => return some (points s).size
  | .bytes b => return some b.size
  | .tuple a => return some a.size
  | .list r => return some (← rdList r).size
  | .dict r | .dview _ r => return some (← rdDict r).live
  | .set r | .fset r => return some (← rdSet r).used
  | .bytearray r => return some (← (r.ref ByteArray).get).size
  | .mview r => match (← (r.ref MView).get) with
    | m => if m.released then released else match m.shape[0]? with
      | some n => return some n
      | none => typeError "0-dim memory has no length"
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
termination_by v
where
  lenInt (n : Int) : M (Option Nat) := do
    if n < 0 then valueError "__len__() should return >= 0"
    if n > 9223372036854775807 then raise "OverflowError" "cannot fit 'int' into an index-sized integer"
    return some n.toNat

def pyLen (v : @& Value) : M Nat := do
  match ← lenOpt v with
  | some n => return n
  | none => typeError s!"object of type '{← typeName v}' has no len()"

def truthy (v : @& Value) : M Bool := do
  match v with
  | .bool b => return b
  | .none => return false
  | .int n => return n != 0
  | .float f => return f != 0
  | .complex a b => return a != 0 || b != 0
  | .str s => return !s.isEmpty  -- one form: the other is not empty
  | .cls _ => match ← special v "__bool__" with
    | some f => truthy' (← call f #[v])
    | none => return true
  | .obj _ _ p =>
    if let .owned g _ := p then if ← g.hasBlock then if let some b ← (← nativeTruth.get) v then return b
    match ← special v "__bool__" with
    | some f => truthy' (← call f #[v])
    | none =>
      if ← isNoneSlot v "__bool__" then typeError "'NoneType' object is not callable"
      return (← lenOpt v) != some 0
  | .func _ | .bi .. | .meth .. | .module _ | .gen .. | .iter .. | .super .. | .slice .. | .ellipsis | .desc .. | .cell _ => return true
  | .notImpl =>
    issue "DeprecationWarning" "NotImplemented should not be used in a boolean context"
    return true
  | _ => return (← lenOpt v) != some 0
where
  truthy' : Value → M Bool
    | .bool b => return b
    | r => do typeError s!"__bool__ should return bool, returned {← typeName r}"

/-- `operator.index`. -/
def index? (v : @& Value) : M (Option Int) := do
  match v.prim with
  | .int n => return some n
  | .bool b => return some (if b then 1 else 0)
  | _ => match ← special v "__index__" with
    | some f =>
      let r ← call f #[v]
      let old : M Unit := issue "DeprecationWarning" s!"__index__ returned non-int (type {← typeName r}).  The ability to return an instance of a strict subclass of int is deprecated, and may not be supported in a future version of Python."
      match r.prim with
      | .int n => do
        if r matches .obj .. then old
        return some n
      | .bool b => old; return some (if b then 1 else 0)
      | _ => typeError s!"__index__ returned non-int (type {← typeName r})"
    | none => return none
def index (v : @& Value) : M Int := do
  match ← index? v with
  | some n => return n
  | none => typeError s!"'{← typeName v}' object cannot be interpreted as an integer"

def toFloat? (v : Value) : Option Float :=
  match v.prim with
  | .float f => some f
  | .int n => some (intToFloat n)
  | .bool b => some (if b then 1 else 0)
  | _ => none
partial def toFloat (v : @& Value) : M Float := do
  -- what a subclass of `float` holds is taken as it is, one of `int` is asked
  match if v matches .obj _ _ (.int _) then none else toFloat? v with
  | some f => if f.isInf && (v.prim matches .int _) then raise "OverflowError" "int too large to convert to float" else return f
  | none => match ← special v "__float__" with
    | some f =>
      let r ← call f #[v]
      match r.prim with
      | .float x =>
        if r matches .obj .. then
          issue "DeprecationWarning" s!"{← typeName v}.__float__ returned non-float (type {← typeName r}).  The ability to return an instance of a strict subclass of float is deprecated, and may not be supported in a future version of Python."
        return x
      | _ => typeError s!"{← typeName v}.__float__ returned non-float (type {← typeName r})"
    | none => match ← index? v with
      | some n => toFloat (.int n)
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
    let m : Int := (shlN 1 w : Nat)
    let r := f (a % m).toNat (b % m).toNat
    if g (a < 0) (b < 0) then (r : Int) - m else r
def iand := bitop Nat.land (· && ·)
def ior := bitop Nat.lor (· || ·)
def ixor := bitop Nat.xor (· != ·)

def copysignF (a b : Float) : Float := if isNegF a == isNegF b then a else -a
def hypotF (a b : Float) : Float :=
  if a.isInf || b.isInf then 1.0 / 0.0 else
  let a := a.abs
  let b := b.abs
  let m := max a b
  if m == 0 || m.isNaN then a + b else
  if m < 1e150 && m > 1e-150 then (a * a + b * b).sqrt else m * ((a / m) * (a / m) + (b / m) * (b / m)).sqrt

/-- C's `fmod`, exactly; the sign is that of `a`. -/
def fmodC (a b : Float) : Float :=
  if a.isNaN || b.isNaN || a.isInf || b == 0 then nanF
  else if b.isInf || a.abs < b.abs then a
  else
    let (_, ma, ea) := floatParts a
    let (_, mb, eb) := floatParts b
    let e := min ea eb
    let r := (ma <<< (ea - e).toNat) % (mb <<< (eb - e).toNat)
    copysignF (if e ≥ 0 then ratToFloat false (r <<< e.toNat) 1 else ratToFloat false r (1 <<< (-e).toNat)) a

def fdivmod (a b : Float) : Float × Float :=
  let m := fmodC a b
  let d := (a - m) / b
  let (m, d) := if m != 0 then (if (b < 0) != (m < 0) then (m + b, d - 1) else (m, d)) else (copysignF 0 b, d)
  let q := if d != 0 then (let f := d.floor; if d - f > 0.5 then f + 1 else f) else copysignF 0 (a / b)
  (q, m)
def fmodPy (a b : Float) : Float := (fdivmod a b).2
def ffloorDiv (a b : Float) : Float := (fdivmod a b).1

/-- Quotient of complex numbers; `none` for a zero divisor. -/
def cdiv (a b : Float × Float) : Option (Float × Float) :=
  if b.1.abs ≥ b.2.abs then
    if b.1 == 0 then none else
    let r := b.2 / b.1
    let d := b.1 + b.2 * r
    some ((a.1 + a.2 * r) / d, (a.2 - a.1 * r) / d)
  else if b.2.abs ≥ b.1.abs then
    let r := b.1 / b.2
    let d := b.1 * r + b.2
    some ((a.1 * r + a.2) / d, (a.2 * r - a.1) / d)
  else some (nanF, nanF)
def cmul (x y : Float × Float) : Float × Float := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Power of complex numbers; `none` for a zero base with a negative or complex exponent. -/
def cpow (a b : Float × Float) : Option (Float × Float) :=
  if b.2 == 0 && b.1 == b.1.floor && b.1.abs ≤ 100 then Id.run do
    let n := b.1.abs.toUInt64.toNat
    let mut r := (1.0, 0.0)
    let mut p := a
    let mut mask := 1
    while mask > 0 && n ≥ mask do
      if n &&& mask != 0 then r := cmul r p
      mask := mask * 2
      p := cmul p p
    return if b.1 > 0 then some r else if b.1 == 0 then some (1, 0) else cdiv (1, 0) r
  else if a.1 == 0 && a.2 == 0 then (if b.2 != 0 || b.1 < 0 then none else some (0, 0))
  else
    let v := hypotF a.1 a.2
    let l := v.pow b.1
    let at_ := Float.atan2 a.2 a.1
    let ph := at_ * b.1
    let (l, ph) := if b.2 != 0 then (l * (-at_ * b.2).exp, ph + b.2 * v.log) else (l, ph)
    some (l * ph.cos, l * ph.sin)

def zeroDiv {α : Type} (m : String) : M α := raise "ZeroDivisionError" m

/-- `a << b` for a `b` so large that the result has no place: CPython counts the digits of 30 bits that it would take, then asks for them. -/
@[noinline] def hugeShift (a b : Int) : M (Option Value) := do
  if (a.natAbs.log2 / 30 + 2 : Int) + b / 30 > 2305843009213693945 then raise "OverflowError" "too many digits in integer"
  outOfMemory

def intOp (op : BinOp) (a b : Int) : M (Option Value) := do
  match op with
  | .add => return some (.int (a + b))
  | .sub => return some (.int (a - b))
  | .mult => return some (.int (a * b))
  | .floorDiv => if b == 0 then zeroDiv "integer division or modulo by zero" else return some (.int (a.fdiv b))
  | .mod => if b == 0 then zeroDiv "integer modulo by zero" else return some (.int (a.fmod b))
  | .div =>
    if b == 0 then zeroDiv "division by zero"
    let f := ratToFloat ((a < 0) != (b < 0)) a.natAbs b.natAbs
    if f.isInf then raise "OverflowError" "integer division result too large for a float"
    return some (.float f)
  | .pow =>
    if b ≥ 0 then
      if a.natAbs ≤ 1 then return some (.int (if a == -1 then (if b % 2 == 0 then 1 else -1) else if b == 0 then 1 else a))
      let bits := (a.natAbs.log2 + 1) * b.toNat
      -- no number of GMP has more
      if bits > 0x1FFFFFFFC0 then outOfMemory
      sizeOk (bits / 8)
      return some (.int (if b ≤ 0xFFFFFFFF then a ^ b.toNat else let p : Int := powN a.natAbs b.toNat; if a < 0 && b % 2 == 1 then -p else p))
    if a == 0 then zeroDiv "0.0 cannot be raised to a negative power"
    if (intToFloat a).isInf then raise "OverflowError" "int too large to convert to float"
    return some (.float (Float.pow (intToFloat a) (intToFloat b)))
  | .lShift => if b < 0 then valueError "negative shift count" else if a == 0 then return some (.int 0) else if b > 0x400000000 then hugeShift a b else do sizeOk (5 * b.toNat / 8); match a with
    | .ofNat x => return some (.int (.ofNat (if b ≤ 0xFFFFFFFF then x <<< b.toNat else shlN x b.toNat)))
    | _ => return some (.int (a * (shlN 1 b.toNat : Nat)))
  | .rShift => if b < 0 then valueError "negative shift count" else if b > a.natAbs.log2 then return some (.int (if a < 0 then -1 else 0)) else match a with
    | .ofNat x => return some (.int (.ofNat (if b ≤ 0xFFFFFFFF then x >>> b.toNat else shrN x b.toNat)))
    | _ => return some (.int (a.fdiv (shlN 1 b.toNat : Nat)))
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
    let odd := b.abs.isFinite && fmodC b.abs 2 == 1
    if b == 0 then r 1
    else if a.isNaN then r a
    else if b.isNaN then r (if a == 1 then 1 else b)
    else if b.isInf then
      let x := a.abs
      r (if x == 1 then 1 else if (b > 0) == (x > 1) then b.abs else 0)
    else if a.isInf then
      if b > 0 then r (if odd then a else a.abs) else r (if odd then copysignF 0 a else 0)
    else if a == 0 then
      if b < 0 then zeroDiv "0.0 cannot be raised to a negative power"
      r (if odd then a else 0)
    else if a < 0 && b != b.floor then
      let some (x, y) := cpow (a, 0) (b, 0) | zeroDiv "0.0 to a negative or complex power"
      return some (.complex x y)
    else
      let neg := a < 0 && odd
      let v := Float.pow a.abs b
      let v := if neg then -v else v
      if v.isInf then throw (← mkExc (excT "OverflowError") #[.int 34, .lit "Numerical result out of range"])
      r v
  | _ => return none

def rangeLen (a b s : Int) : Nat :=
  if s > 0 then ((b - a + s - 1) / s).toNat else ((a - b - s - 1) / (-s)).toNat

def repArr {α : Type} (a : Array α) (n : Int) : Array α := Id.run do
  if a.isEmpty then return a
  let mut acc := Array.mkEmpty (a.size * n.toNat)
  for _ in [0:n.toNat] do acc := acc ++ a
  return acc

def isNum : Value → Bool | .int _ | .float _ | .bool _ => true | _ => false
def isBool : Value → Bool | .bool _ => true | _ => false
def intOf : Value → Int | .int n => n | .bool b => (if b then 1 else 0) | _ => 0

/-- `x % y` gives `x` itself, as CPython's does when it sees by its digits that it is the smaller one (`long_rem`). -/
def modGives (x y : Int) : Bool :=
  let (a, b) := (x.natAbs, y.natAbs)
  let (m, n) := (a.log2 / 30, b.log2 / 30)
  a != 0 && (x < 0) == (y < 0) && n > 0 && (m < n || m == n && a >>> (30 * m) < b >>> (30 * n))

/-- Operators on plain builtin values other than sets and `|` on dicts and types. -/
def primOp (op : BinOp) (a b : Value) : M (Option Value) := do
  match a, b with
  | .int x, .int y => match op with
    | .mod => if y.natAbs > 0x3FFFFFFF && modGives x y then return some a else intOp .mod x y
    | op => intOp op x y
  | .float x, .float y => floatOp op x y
  | .text ⟨x, hx⟩, .text ⟨y, hy⟩ =>  -- one form: the other goes the general way
    if op == .add then
      -- the other one if one is empty, as CPython gives it
      if y.isEmpty then return some a
      if x.isEmpty then return some b
      textRoom x y.utf8ByteSize; return some (.str (x ++ y) (h := hx.append hy))
    else return none
  | .tuple x, .tuple y => if op == .add then sizeOk (x.size + y.size) 24; return some (.tuple (if x.isEmpty then y else x ++ y)) else return none
  | .list x, .list y => if op == .add then let (x, y) := (← rdList x, ← rdList y); sizeOk (x.size + y.size) 24; return some (← mkList (x ++ y)) else return none
  | .wide x, .str y | .str x, .wide y | .wide x, .wide y =>
    if op == .add then
      if y.isEmpty then return some a
      if x.isEmpty then return some b
      textRoom x y.utf8ByteSize; return some (.wide (x ++ y))
    else return none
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
        -- number of items, bytes used by each, error when there are too many
        let (k, w, long) ← match a, b with
          | .str s, _ | _, .str s | .wide s, _ | _, .wide s =>
            -- the bytes, once the characters are not too many
            if s.length * n.toNat > 0x7FFFFFFFFFFFFFFF then pure (s.length, 1, "repeated string is too long") else pure (s.utf8ByteSize, 1, "")
          | .tuple s, _ | _, .tuple s => pure (s.size, 8, "")
          | .list s, _ | _, .list s => pure ((← rdList s).size, 8, "")
          | .bytes s, _ | _, .bytes s => pure (s.size, 1, "repeated bytes are too long")
          | .complex .., _ | _, .complex .. => pure (0, 1, "")
          | .bytearray s, _ | _, .bytearray s => pure ((← (s.ref ByteArray).get).size, 1, "")
          | _, _ => return none
        if n > 0x7FFFFFFFFFFFFFFF || n < -0x8000000000000000 then raise "OverflowError" "cannot fit 'int' into an index-sized integer"
        if k * n.toNat > 0x7FFFFFFFFFFFFFFF && !long.isEmpty then raise "OverflowError" long
        sizeOk (k * n.toNat) w
    match op, a, b with
    | .mult, .int n, .str s | .mult, .str s, .int n =>  -- one form: the other is below
      return some (mkText (if n == 1 || s.isEmpty then s else repText s n.toNat))
    | .mult, .int n, .wide s | .mult, .wide s, .int n => return some (if n == 1 then .wide s else if n ≤ 0 then .lit "" else .wide (repText s n.toNat))
    | .mult, .int n, .tuple s | .mult, .tuple s, .int n => return some (if n == 1 then (if a matches .tuple _ then a else b) else .tuple (repArr s n))
    | .mult, .int n, .list s | .mult, .list s, .int n =>
      let s ← rdList s
      return some (← mkList (if s.size == 1 then Array.replicate n.toNat s[0]! else repArr s n))
    | _, _, _ => pure ()
    if (a matches .complex ..) || (b matches .complex ..) then
      let c : Value → Option (Float × Float)
        | .complex x y => some (x, y)
        | v => (toFloat? v).map (·, 0)
      for v in [a, b] do if let .int _ := v then discard <| toFloat v
      if let (some (x, y), some (u, v)) := (c a, c b) then
        match op with
        | .add => return some (.complex (x + u) (y + v))
        | .sub => return some (.complex (x - u) (y - v))
        | .mult => let (p, q) := cmul (x, y) (u, v); return some (.complex p q)
        | .div => match cdiv (x, y) (u, v) with
          | some (p, q) => return some (.complex p q)
          | none => zeroDiv "complex division by zero"
        | .pow => match cpow (x, y) (u, v) with
          | some (p, q) =>
            if p.isInf || q.isInf then raise "OverflowError" "complex exponentiation"
            return some (.complex p q)
          | none => zeroDiv "0.0 to a negative or complex power"
        | _ => return none
    -- another object with a buffer (numpy's arrays) is asked first for its operators: see `binop`
    let isInt : Value → Bool := fun | .int _ | .bool _ => true | _ => false
    if !(match op with | .add => isBytes a && isBytes b | .mult => isBytes a && isInt b || isInt a && isBytes b | _ => false) then return none
    match ← bytesPlain? a, ← bytesPlain? b, op with
    | some x, some y, .add => sizeOk (x.size + y.size); if a matches .bytes _ then return some (addBytes a b x y) else if isBytes a then wrapB (catBytes x y) else return none
    | some x, none, .mult =>
      if !(isBytes a && b matches .int _ | .bool _) then return none
      if a matches .bytes _ && intOf b == 1 then return some a else wrapB (repBytes x (intOf b))
    | none, some y, .mult =>
      if !(isBytes b && a matches .int _ | .bool _) then return none
      if b matches .bytes _ && intOf a == 1 then return some b else wrapB (repBytes y (intOf a))
    | _, _, _ => return none
  -- other objects with a buffer have operators of their own
  isBytes (v : Value) : Bool := v.prim matches .bytes _ | .bytearray _
  wrapB (r : ByteArray) : M (Option Value) := do
    if (a matches .bytearray _) || (b matches .bytearray _ && !(a matches .bytes _)) then
      return some (.bytearray (← mkU r))
    return some (.bytes r)

/-- Extra operators needing hashing or user calls (sets, dict merge, `%` on strings, unions). -/
initialize binHook : Cell (BinOp → Value → Value → M (Option Value)) ← mkCell fun _ _ _ => pure none

/-- `sq_concat`, or `sq_inplace_concat` with `true`, of an object made by C that has one. -/
initialize concatHook : Cell (Bool → Value → Value → M (Option Value)) ← mkCell fun _ _ _ => pure none
/-- `PySequence_Check`. -/
initialize seqCheck : Cell (Value → M Bool) ← mkCell fun _ => pure false

def opNames : BinOp → Nm × Nm × Nm × String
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
  match v.prim with | .str _ | .wide _ | .bytes _ | .bytearray _ | .tuple _ | .list _ => true | _ => false

/-- Is it a method of a built-in sequence, whose `+` and `*` are not operations of numbers? -/
def seqMethod (f : Value) : M Bool := do
  let r ← match f with | .bi _ _ r => pure r | .meth _ (.bi _ _ r) _ => pure r | _ => return false
  let .cls c := (← rdFn r).owner | return false
  let d ← rdCls c
  return d.builtin && !d.native && ["list", "tuple", "str", "bytes", "bytearray", "deque", "array"].contains d.name

/-- Do `x`, which asks another object for its buffer: the size of the bytearray `v` cannot change meanwhile. -/
def inUse {α : Type} (v : Value) (x : M α) : M α := do
  let t ← match v with | .bytearray r => some <$> exportOf r | _ => pure none
  let r ← x
  Gc.hold t
  return r

/-- Failure of a binary operator. -/
def badOp {α : Type} (op : BinOp) (a b : Value) (inplace : Bool) : M α := do
  let (_, _, _, sym) := opNames op
  let isStr (v : Value) := match v.prim with | .str _ | .wide _ => true | _ => false
  match op, a.prim with
  | .add, .str _ | .add, .wide _ => typeError s!"can only concatenate str (not \"{← typeName b}\") to str"
  | .add, .list _ => typeError s!"can only concatenate list (not \"{← typeName b}\") to list"
  | .add, .tuple _ => typeError s!"can only concatenate tuple (not \"{← typeName b}\") to tuple"
  | .add, .bytes _ | .add, .bytearray _ => typeError s!"can't concat {← typeName b} to {← typeName a}"
  | .mult, _ =>
    if isSeqV a then typeError s!"can't multiply sequence by non-int of type '{← typeName b}'"
    if isSeqV b then typeError s!"can't multiply sequence by non-int of type '{← typeName a}'"
  | _, _ => pure ()
  let _ := isStr
  if op == .rShift && !inplace then
    if let .bi "print" _ _ := a then
      typeError s!"unsupported operand type(s) for >>: '{← typeName a}' and '{← typeName b}'. Did you mean \"print(<message>, file=<output_stream>)\"?"
  let sym := if inplace then (if op == .pow then "**=" else sym ++ "=") else sym
  typeError s!"unsupported operand type(s) for {sym}: '{← typeName a}' and '{← typeName b}'"

/-- `a + b` for bytes and an object with a buffer that holds `y`. -/
def addBuffer (a b : Value) (y : ByteArray) : M (Option Value) :=
  match a.prim with | .bytes x => return some (addBytes a b x y) | p => builtinOp .add p (.bytes y)

/-- The result of an operation of numbers in place of which the class of `v` has none. -/
private def numDone? (v : Value) (r : Option Value) : M (Option Value) := match r with | some r => some <$> anew v r | none => return none
/-- What the method `name` of `x` answers for `y`; the operation is `a op b`, and `rev` says that `x` is `b`. The operands are borrowed (see `cmpTry`). -/
def binTry (op : BinOp) (a b x y : @& Value) (name : Nm) (rev : Bool) : M (Option Value) := do
  if x matches .obj .. | .cls _ | .mproxy _ then match ← special x name with
    | some f =>
      -- the operators of numbers come first, those of sequences after them
      if op == .mult || op == .add then if ← seqMethod f then
        -- unless the class redefines one of the two methods in Python, which fills the slot of numbers
        let other ← lookupMro (← typeOfM x) (if rev then (opNames op).1 else (opNames op).2.1)
        if other matches none | some (.bi ..) | some (.meth ..) then return none
      match ← call f #[x, y] with
      | .notImpl => return none
      | r => return some r
    | none => return none
  else if rev then numDone? a (← builtinOp op a.prim b)
  -- integers and floats leave wider numbers to the other operand, whose class may redefine the operator
  else match a, b.prim with
    | .int _, .float _ | .int _, .complex .. | .bool _, .float _ | .bool _, .complex .. | .float _, .complex .. => return none
    | _, bp =>
      if op == .mult && isSeqV b && !isSeqV a then return none
      -- a dict may ask the class of the other one for its items
      numDone? b (← builtinOp op a (if op == .mod || (op == .bitOr && bp matches .dict _) then b else bp))

def binop (op : BinOp) (a b : @& Value) (inplace : Bool := false) : M Value := do
  -- two objects of the same class: only the method of the first is asked
  let mut asked := false
  if let .obj (.cls c) _ _ := a then if let .obj (.cls c') _ _ := b then if c.addr == c'.addr then
    let n := (opNames op).1
    let f ← mroStr c n.h n.s
    if ← match f with | .func _ => pure true | .bi _ 1 _ => (if op == .mult || op == .add then (!·) <$> seqMethod f else pure true) | _ => pure false then
      let r ← call f #[a, b]
      if !(r matches .notImpl) then return r
      asked := true
  let user : Value → Bool | .obj .. | .cls _ | .mproxy _ => true | _ => false
  if !user a && !user b then
    if let some v ← builtinOp op a b then return v
  else
    let (n, rn, _, _) := opNames op
    let ta ← typeOfM a
    let tb ← typeOfM b
    let same := isCls ta tb
    let rfirst ← if same then pure false else do
      if !(← isSubclassRaw tb ta) then pure false else
      match ← lookupMro ta rn, ← lookupMro tb rn with
        | some x, some y => pure !((← x.is y))
        | none, some _ => pure true
        | _, _ => pure false
    if rfirst then if let some r ← binTry op a b b a rn true then return r
    if !asked then if let some r ← binTry op a b a b n false then return r
    if !rfirst && !same && user b then if let some r ← binTry op a b b a rn true then return r
    -- the number on the right may know a subclass of another number on the left
    if !rfirst && !same && user a && b matches .int _ | .float _ | .complex .. | .bool _ then
      if let some r ← numDone? a (← builtinOp op a.prim b) then return r
    if let some v ← (← binHook.get) op a b then return v
  if op == .add && user a then if let some f ← special a "__add__" then if ← seqMethod f then return ← call f #[a, b]
  if op == .mult && user a then if let some f ← special a "__mul__" then if ← seqMethod f then
    if (← index? b).isNone then typeError s!"can't multiply sequence by non-int of type '{← typeName b}'"
    return ← call f #[a, b]
  if op == .mult && user b then if let some f ← special b "__rmul__" then if !isSeqV a then if ← seqMethod f then
    if (← index? a).isNone then typeError s!"can't multiply sequence by non-int of type '{← typeName a}'"
    return ← call f #[b, a]
  if op == .mult then
    -- repetition accepts any object with `__index__`
    if isSeqV a && !(b matches .int _) then if let some n ← index? b then return ← done (← builtinOp op a.prim (.int n)) a b
    if isSeqV b && !(a matches .int _) && !(inplace && a matches .obj ..) then if let some n ← index? a then return ← done (← builtinOp op (.int n) b.prim) a b
  if op == .add then
    if a.prim matches .bytes _ | .bytearray _ then
      if !(b matches .str _ | .wide _ | .int _) then if let some x ← inUse a.prim (bytesPlain? b) then return ← done (← addBuffer a b x) a b
  badOp op a b inplace
where
  done (r : Option Value) (a b : Value) : M Value := do
    match r with | some r => return r | none => badOp op a b inplace

def unop (op : UnaryOp) (v : @& Value) : M Value := do
  match op, v with
  | .not_, v => return .bool !(← truthy v)
  | .uSub, .int n => return .int (-n)
  | .uSub, .float f => return .float (-f)
  | .uSub, .complex a b => return .complex (-a) (-b)
  | .uAdd, .int _ | .uAdd, .float _ | .uAdd, .complex .. => return v
  | .invert, .int n => return .int (-n - 1)
  | .uSub, .bool b => return .int (if b then -1 else 0)
  | .uAdd, .bool b => return .int (if b then 1 else 0)
  | .invert, .bool b =>
    issue "DeprecationWarning" "Bitwise inversion '~' on bool is deprecated. This returns the bitwise inversion of the underlying int object and is usually not what you expect from the negation of a bool object. Use the 'not' operator for boolean negation or ~int(x) for the bitwise inversion of the underlying int."
    return .int (if b then -2 else -1)
  | _, _ =>
    let (n, sym) := match op with
      | .uSub => ("__neg__", "-") | .uAdd => ("__pos__", "+") | _ => ("__invert__", "~")
    match ← special v n with
    | some f => call f #[v]
    | none => typeError s!"bad operand type for unary {sym}: '{← typeName v}'"

-- ============================================================
-- Iteration
-- ============================================================

/-- `operator.length_hint`. -/
def lengthHint (v : @& Value) (d : Int) : M Int := do
  if let some n ← (try lenOpt v catch e => if ← isExc e "TypeError" then pure none else throw e) then return n
  match ← special v "__length_hint__" with
  | none => return d
  | some f =>
    let r ← try call f #[v] catch e => if ← isExc e "TypeError" then return d else throw e
    match r with
    | .notImpl => return d
    | r => match (match r.prim with | .int n => some n | .bool b => some (if b then 1 else 0) | _ => none : Option Int) with
      | some n =>
        if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "Python int too large to convert to C ssize_t"
        if n < 0 then valueError "__length_hint__() should return >= 0" else return n
      | _ => typeError s!"__length_hint__ must be an integer, not {← typeName r}"

def mkIter (kind : String) (it : Iter) : BaseIO Value := return .iter kind (← mkU it)
/-- The iterator `it` of a built-in type over `v`: an instance of a subclass lives as long as it is gone through. -/
def heldIter (v it : Value) : BaseIO Value := do
  let .obj .. := v | return it
  let .iter k r := it | return it
  return .iter k (← mkU (Iter.held v r))
/-- The cell with the place of an iterator, and the instance that it goes through if it holds one. -/
def iterRef (r : U) : BaseIO (Cell Iter × Option Value) := do
  match ← (r.ref Iter).get with
  | .held o u => return (u.ref Iter, some o)
  | _ => return (r.ref Iter, none)

/-- Name of the iterator of a range: another one if a number does not fit in a C `long`. -/
def rangeIterName (xs : Array Int) : String :=
  if xs.all fun x => -0x8000000000000000 ≤ x && x < 0x8000000000000000 then "range_iterator" else "longrange_iterator"

-- The dict of a native `OrderedDict` has "slots": a count of reorderings, then the keys removed by the methods of `dict`,
-- which `OrderedDict` does not know about.
/-- Changes when keys are added, removed or moved in an `OrderedDict`. -/
def odState (d : Dict) : Nat :=
  let moves := match d.slots[0]? with
    | some (Value.int n) => n.toNat
    | _ => 0
  d.size + moves * 2 ^ 32
/-- Is it a key whose hash is always the same? An `OrderedDict` looks for the others again when it gives its keys. -/
def fixedHash : Value → Bool
  | .unbound | .str _ | .wide _ | .int _ | .bool _ | .bytes _ | .float _ | .none => true
  | _ => false
/-- A method of `dict` has removed `k`. -/
def odLost (r : U) (k : Value) : BaseIO Unit := do
  if (← rdDict r).slots.size > 0 then modDict r fun d => { d with slots := d.slots.push k }
/-- The iterator of the dict of an `OrderedDict`; `k`: 6 keys, 7 values, 8 items, and from the end 9, 10, 11. That of an empty one is at its end already. -/
def odictIter (r : U) (k : Nat) : BaseIO Value := do
  let d ← rdDict r
  mkIter "odict_iterator" (if d.live == 0 then .done else .dict k r 0 d.live (odState d))

def iterOpt (v : @& Value) : M (Option Value) := do
  match v with
  | .list r => return some (← mkIter "list_iterator" (.list r 0))
  | .tuple a => return some (← mkIter "tuple_iterator" (.arr a 0))
  | .str s => return some (← mkIter (if s.length == s.utf8ByteSize then "str_ascii_iterator" else "str_iterator") (.str s 0))
  | .wide s => return some (← mkIter "str_iterator" (.str s 0))
  | .range a b s => return some (← mkIter (rangeIterName (let n := rangeLen a b s; #[a, b, s, n] ++ if n == 0 then #[] else #[if s > 0 then b + s - 1 else b + s + 1])) (.range a s (rangeLen a b s)))
  | .dict r => do
    let d ← rdDict r
    if d.slots.size > 0 then return some (← odictIter r 6)
    return some (← mkIter "dict_keyiterator" (.dict 0 r 0 d.live d.live))
  | .dview k r => do
    let d ← rdDict r
    if d.slots.size > 0 then return some (← odictIter r (6 + k % 4))
    let k := k % 4
    return some (← mkIter (if k == 0 then "dict_keyiterator" else if k == 1 then "dict_valueiterator" else "dict_itemiterator") (.dict k r 0 d.live d.live))
  | .set r | .fset r => return some (← mkIter "set_iterator" (.set r 0 (← rdSet r).used))
  | .bytes b => return some (← mkIter "bytes_iterator" (.arr (b.data.map fun x => .int x.toNat) 0))
  | .bytearray _ => return some (← mkIter "bytearray_iterator" (.getitem v 0))
  | .mview r => do
    if (← (r.ref MView).get).released then released
    if (← (r.ref MView).get).shape.isEmpty then typeError "invalid indexing of 0-dim memory"
    return some (← mkIter "memory_iterator" (.getitem v 0))
  | .iter .. | .gen 0 _ => return some v
  | .mproxy v => iterOpt v
  | _ =>
    let own ← match v with | .obj _ _ (.owned g _) => if ← g.hasBlock then (← nativeIter.get) v else pure none | _ => pure none
    match ← (if own.isSome then pure own else specialQ v "__iter__") with
    | some f =>
      let i ← if own.isSome then pure f else call f #[v]
      if i matches .iter .. | .gen 0 _ then return some i
      if (← lookupMro (← typeOfM i) "__next__").isNone then typeError s!"iter() returned non-iterator of type '{← typeName i}'"
      return some i
    | none =>
      if ← isNoneSlot v "__iter__" then return none
      match ← special v "__getitem__" with
      | some _ =>
        if v matches .cls _ then return none
        -- native classes that are mappings only
        if let some (.bi _ _ r) := ← lookupMro (← typeOfM v) "__getitem__" then
          if let .cls c := (← rdFn r).owner then
            if (← rdCls c).native then
              if (← (← nativeAttr.get) "sq_item" (← typeOfM v)).isNone then return none
            else if !["mmap", "Array", "_Pointer", "Element"].contains (← rdCls c).name then return none
        return some (← mkIter "iterator" (.getitem v 0))
      | none => return none
partial_fixpoint

def getIter (v : @& Value) : M Value := do
  match ← iterOpt v with
  | some i => return i
  | none => typeError s!"'{← typeName v}' object is not iterable"
/-- `getIter` where CPython puts its own message in place of any `TypeError`. -/
@[inline] def iterOr (v : @& Value) (msg : BaseIO String) : M Value := do
  try getIter v catch e => if ← isExc e "TypeError" then typeError (← msg) else throw e

/-- Resume an awaitable: `inl` when it suspends with a value, `inr` with its result. -/
initialize agenHook : Cell (Value → Except Value Value → M (Value ⊕ Value)) ← mkCell fun _ _ => pure (.inr .none)
initialize getitemHook : Cell (Value → Value → M Value) ← mkCell fun _ _ => pure .none
/-- The next line of a text file, if it is at hand and no method of a subclass has a say; `unbound` otherwise. -/
initialize lineHook : Cell (Value → U → M Value) ← mkCell fun _ _ => pure .unbound
initialize hashHook : Cell (Value → M UInt64) ← mkCell fun _ => pure 0

def nextEntry (d : Dict) (i : Nat) : Option (Nat × Entry) := d.first i
/-- Like `nextEntry` from the end; `i` counts the entries already passed. -/
def prevEntry (d : Dict) (i : Nat) : Option (Nat × Entry) := d.last i

def nextElem (s : PSet) (i : Nat) : Option (Nat × Value) :=
  if h : i < s.tab.size then
    match s.tab[i].k with
    | .unbound | .dummy => nextElem s (i + 1)
    | k => some (i, k)
  else none
termination_by s.tab.size - i

/-- Where an iterator puts the items of its next tuple: those of the last one, changed in place when the program did not keep it, as in
CPython. They are taken out of the iterator meanwhile, since what gives the items may run any code. -/
def again (last : Cell (Array Value)) (n : Nat) : BaseIO (Array Value) := do
  let a ← last.modifyGet fun a => (a, #[])
  return if a.size == n then a else Array.replicate n .none
@[extern c inline "lean_is_exclusive(#1)"] private opaque alonePrim (a : @& Array Value) : BaseIO Bool
/-- `again` for `zip`, `enumerate` and `zip_longest`, which go on holding the tuple they gave first: while the program has it, each of the
others is a new one, not to be kept in `last` (second result). -/
def lend (last : Cell (Array Value)) (n : Nat) : BaseIO (Array Value × Bool) := do
  let a ← last.modifyGet fun a => (a, #[])
  if a.size != n then return (Array.replicate n .none, true)
  if ← alonePrim a then return (a, true)
  last.set a
  return (Array.replicate n .none, false)

/-- The step of `odictIter`: the iterator knows the key that comes next, so that it is at its end once it has given the last one, whatever happens to the
dict afterwards. -/
def odictNext (c : Cell Iter) (k : Nat) (r : U) (i live state : Nat) : M (Option Value) := do
  let d ← rdDict r
  if d.live != live || odState d != state then
    c.set .done
    raise "RuntimeError" "OrderedDict mutated during iteration"
  let from_ (i : Nat) := if k < 9 then nextEntry d i else prevEntry d i
  let some (i, e) := from_ i | c.set .done; return none
  -- the key is looked up, its value too
  if !fixedHash e.k then
    let h ← try (← hashHook.get) e.k catch x => c.set .done; throw x
    if h != e.h then
      c.set .done
      keyError e.k
  c.set (if (from_ (i + 1)).isNone then .done else .dict k r (i + 1) live state)
  return some (if k % 3 == 0 then e.k else if k % 3 == 1 then e.v else .tuple #[e.k, e.v])

/-- `StopIteration` with its value. -/
def stopWith (r : Value) : BaseIO Value := mkExcF (excT "StopIteration") (if r matches .none then #[] else #[r]) (Dict.ofStrs [("value", r)])

/-- The context of an exception, `unbound` in one that is not to get any (`outOfContext`). -/
@[inline] def contextOf (d : ExcData) : Value := if d.context matches .unbound then .none else d.context
/-- `e` is given to the caller by `PyErr_SetRaisedException`: what is being handled there does not become its context (`caughtAt`). -/
def outOfContext (e : Value) : BaseIO Unit := do
  if let .exc r := e.prim then modExc r fun x => if x.tb matches .none && x.context matches .none then { x with context := .unbound } else x

/-- The end, if `e` is a `StopIteration`. -/
@[noinline] def ended {α : Type} (x : α) (e : Value) : M α := do
  if ← isExc e "StopIteration" then return x else throw e

/-- `zip(…, strict=True)`: the argument `k`, counted from 0, ends too early or too late. -/
@[noinline] def zipUneven (k : Nat) (how : String) : M Unit :=
  valueError s!"zip() argument {k + 1} is {how} than argument{if k == 1 then "" else "s"} {if k == 1 then "1" else s!"1-{k}"}"

mutual
/-- Next item, or `none` at the end, also where that is said by a `StopIteration`. The loops of built-in functions ask here whether what they kept
took the last of the memory. -/
def next? (it : @& Value) : M (Option Value) := do
  match it with
  | .iter _ r =>
    memoryLeft
    let v ← iterStep r
    if !(v matches .unbound) then return some v
    try iterMore it r catch e => ended none e
  | .gen _ r => memoryLeft; (← genHook.get) r (.ok .none)
  | _ => try iterNext? it catch e => ended none e
partial_fixpoint

/-- What `tp_iternext` gives: the next item, or `none` at the end; a `StopIteration` that has a value, or that comes from code of the program, is
raised. It is what iterators ask of another one, and `next()`, `yield from`; the others ask `next?`. -/
def iterNext? (it : @& Value) : M (Option Value) := do
  memoryLeft
  match it with
  | .iter _ r =>
    let v ← iterStep r
    if !(v matches .unbound) then return some v
    iterMore it r
  | .gen _ r => genNext? r
  | .obj .. => match it.prim with
    | .opq u => match ← (← lineHook.get) it u with
      | .unbound => nextOther it
      | l => return some l
    -- a subclass of an iterator: its own `__next__` counts
    | p@(.iter ..) => if (← special it "__next__") matches some (.bi ..) then iterNext? p else nextOther it
    | _ => nextOther it
  | _ => nextOther it
partial_fixpoint

def genNext? (r : @& U) : M (Option Value) := do
  let v ← (← genHook.get) r (.ok .none)
  if v.isNone then
    let ret := (← (r.ref GenState).get).ret
    if !(ret matches .none) then throw (← stopWith ret)
  return v

/-- `iterNext?` of an iterator that another one goes through and whose `iterStep` gave nothing: that of `it` gave nothing either, as it was tried from
there, and is not tried again. So iterators of iterators, `n` deep, take `n` steps and not `32 * n` for an item. -/
def innerNext? (it : @& Value) : M (Option Value) := match it with
  | .iter _ r => do memoryLeft; iterMore it r
  | _ => iterNext? it
partial_fixpoint

/-- `iterNext?` where `iterStep` gives nothing: `r` is the cell of the iterator `it`. -/
def iterMore (it : @& Value) (r : @& U) : M (Option Value) := do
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
    | .str s p =>  -- one form: an iterator
      if p.byteIdx < s.utf8ByteSize then
        let ch := p.get s
        if h : ch = escC then
          let q := p.next s
          c.set (.str s (q.next s))
          return some (.wide ((String.singleton escC).push (q.get s)))
        else
          c.set (.str s (p.next s))  -- one form: where an iterator is
          return some (.str (String.singleton ch) (h := .one h))
      else c.set .done; return none
    | .range x st n =>
      match n with
      | 0 => return none
      | n + 1 => c.set (.range (x + st) st n); return some (.int x)
    | .dict k d i live left =>
      if k ≥ 6 then return ← odictNext c k d i live left
      let dd ← rdDict d
      if dd.live != live then
        c.set (.dict k d i 0xFFFFFFFFFFFFFFFF left)
        raise "RuntimeError" "dictionary changed size during iteration"
      match if k < 3 then nextEntry dd i else prevEntry dd i with
      | none => c.set .done; return none
      | some (i, e) =>
        if left == 0 then raise "RuntimeError" "dictionary keys changed during iteration"
        c.set (.dict k d (i + 1) live (left - 1))
        let k := k % 3
        return some (if k == 0 then e.k else if k == 1 then e.v else .tuple #[e.k, e.v])
    | .revSeq o xs i =>
      if i < 0 then c.set .done; return none
      if let some a := xs then
        c.set (.revSeq o xs (i - 1))
        return a[i.toNat]?
      try
        let v ← (← getitemHook.get) o (.int i)
        -- what gave the item, or another thread meanwhile, may have moved this iterator on: read its place again, as CPython (`enum` and `getitem` too)
        if let .revSeq o xs i ← c.get then c.set (.revSeq o xs (i - 1))
        return some v
      catch e =>
        c.set .done
        if (← isExc e "IndexError") || (← isExc e "StopIteration") then return none
        throw e
    | .set s i used =>
      let ss ← rdSet s
      if ss.used != used then raise "RuntimeError" "Set changed size during iteration"
      match nextElem ss i with
      | none => c.set .done; return none
      | some (i, k) => c.set (.set s (i + 1) used); return some k
    | .map f its =>
      askRoom
      if its.size == 1 then
        let v ← stepV its[0]!
        if v matches .unbound then return none
        return some (← call f #[v])
      let mut args := #[]
      for i in its do
        let v ← stepV i
        if v matches .unbound then return none
        args := args.push v
      return some (← call f args)
    | .filter f i =>
      askRoom
      sift f i
    | .zip its strict last =>
      if its.isEmpty then return none
      askRoom
      let (args', mine) ← lend last its.size
      let mut args := args'
      for h : k in [0:its.size] do
        match ← zipAsk its[k] strict with
        | some v => args := args.set! k v
        | none =>
          if strict then zipEnd its k
          return none
      if mine then last.set args
      return some (.tuple args)
    | .enum i .. =>
      askRoom
      let some v ← innerNext? i | return none
      let .enum i n last ← c.get | return none
      c.set (.enum i (n + 1) last)
      let (args, mine) ← lend last 2
      let args := (args.set! 0 (.int n)).set! 1 v
      if mine then last.set args
      return some (.tuple args)
    | .getitem o i =>
      if i ≥ 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "iter index too large"
      try
        let seq? ← match o with
          | .obj _ _ (.owned ..) => (← nativeItem.get) o i.toNat
          | _ => pure none
        let v ← match seq? with
          | some v => pure v
          | none =>
            if i ≥ 0x7fffffffffffffff then raise "OverflowError" "iter index too large"
            (← getitemHook.get) o (.int i)
        if let .getitem o i ← c.get then c.set (.getitem o (i + 1))
        return some v
      catch e =>
        if (← isExc e "IndexError") || (← isExc e "StopIteration") then c.set .done; return none
        throw e
    | .call f _ =>
      let v ← try call f #[] catch e =>
        if ← isExc e "StopIteration" then c.set .done; return none
        throw e
      -- the call may have used up the iterator
      let .call _ s ← c.get | return none
      if ← (← eqHook.get) s v then c.set .done; return none
      return some v
    | .fn f _ | .via f _ => askRoom; f
    | .held _ u =>
      askRoom
      let v ← iterNext? (.iter "" u)
      if v.isNone then c.set .done
      return v
    | .coro g => match g with
      | .gen _ r => genNext? r
      | _ => return none
    | .agen .. => match ← (← agenHook.get) it (.ok .none) with
      | .inl y => return some y
      | .inr r => throw (← stopWith r)
partial_fixpoint

/-- What `zip` asks of an argument. -/
def zipAsk (it : @& Value) (strict : Bool) : M (Option Value) := if strict then next? it else iterNext? it
partial_fixpoint

/-- `zip(…, strict=True)` when the argument `k` has ended: so must all others. -/
def zipEnd (its : @& Array Value) (k : Nat) : M Unit := do
  if k > 0 then zipUneven k "shorter"
  for j in [1:its.size] do
    if (← next? its[j]!).isSome then zipUneven j "longer"
partial_fixpoint

/-- `iterNext?` of an iterator that Lean does not know: its `__next__`. -/
def nextOther (it : @& Value) : M (Option Value) := do
    if let .obj _ _ (.owned g _) := it then if ← g.hasBlock then
      if let some v ← (← nativeNext.get) it true then return if v matches .unbound then none else some v
    match ← special it "__next__" with
    | some f => return some (← call f #[it])
    | none => typeError s!"'{← typeName it}' object is not an iterator"

/-- Next item that `f`, or its own truth, lets through. -/
def sift (f i : @& Value) : M (Option Value) := do
  let v ← stepV i
  if v matches .unbound then return none
  let good ← match f with
    | .none => truthy v
    | _ => if isCls f boolT then truthy v else truthy (← call f #[v])
  if good then return some v else sift f i
partial_fixpoint

/-- `stepV` where `iterStep` gives nothing. -/
def nextMore (it : @& Value) : M Value := do
  match ← (match it with | .iter _ r => do memoryLeft; iterMore it r | _ => iterNext? it) with | some v => return v | none => return .unbound
partial_fixpoint

/-- `iterNext?` with `unbound` at the end; a generator is not asked in the short way (`nextV`). -/
def stepV (it : @& Value) : M Value := do
  match it with
  | .iter _ r => match ← iterStep r with
    | .unbound => nextMore it
    | v => return v
  | _ => nextMore it
partial_fixpoint
end

@[noinline] def nextLast (it : @& Value) : M Value := do
  try nextMore it catch e => ended .unbound e

/-- Next item, or `unbound` at the end. -/
@[inline] def nextV (it : Value) : M Value := do
  match it with
  | .iter _ r => match ← iterStep r with
    | .unbound => nextLast it
    | v => return v
  | .gen _ r => (← genNextHook.get) r
  | _ => nextLast it

/-- Call `f` on every item until it returns false. -/
@[specialize] partial def forEach (v : Value) (f : Value → M Bool) : M Unit := do
  match v with
  | .tuple a => for x in a do if !(← f x) then return
  | _ =>
    let it ← getIter v
    repeat do
      match ← nextV it with
      | .unbound => return
      | x => if !(← f x) then return
      memoryLeft

/-- Refuse a number of times, the index `n` of `v`, that is no `Py_ssize_t`. -/
def countOk (v : Value) (n : Int) : M Unit := do
  if n > 0x7FFFFFFFFFFFFFFF || n < -0x8000000000000000 then raise "OverflowError" s!"cannot fit '{← typeName v}' into an index-sized integer"

/-- Whatever an iterator still gives. -/
def drain (it : Value) : M (Array Value) := do
  let mut out := #[]
  repeat do
    match ← nextV it with
    | .unbound => break
    | x =>
      arrayRoom out
      out := out.push x
    memoryLeft
  return out
/-- How many items `v` says that it has, once its iterator is there. Nothing here needs the number: what counts is that programs see the question,
that an exception goes on, and that no list holds that much, with the `held` items that it has. Objects that would not run code of the program are
not asked. No bytes object holds more than `most`. -/
def askLength (v : @& Value) (held : Nat := 0) (most : Int := 0x7FFFFFFFFFFFFFFF) : M Int := do
  let own ← match v with
    | .obj .. => pure true
    | .iter _ r => match ← (r.ref Iter).get with
      | .getitem o _ | .revSeq o _ _ => pure (o matches .obj ..)
      | _ => pure (v matches .iter "repeat" _)
    | _ => pure false
  if !own then return 0
  let n ← lengthHint v 8
  if n > most then raise "OverflowError" "byte string is too large"
  if n + held ≤ 0x7FFFFFFFFFFFFFFF then sizeOk (n.toNat + held)
  return n
/-- All items of an iterable, as `PySequence_List` and `PySequence_Tuple` take them: first its iterator, then its length, then the items. They go into a
list that has `held` items. Functions of CPython that do not ask for the length use `drain (← getIter v)`. -/
def toArr (v : @& Value) (held : Nat := 0) : M (Array Value) := do
  match v with
  | .tuple a => return a
  | .list r => rdList r
  | .dict r => return (← rdDict r).keys
  | .dview k r => do
    let d ← rdDict r
    let k := k % 4
    if d.slots.size > 0 then
      for e in d.entries do if !(e.k matches .unbound) && !fixedHash e.k then if (← (← hashHook.get) e.k) != e.h then keyError e.k
    return if k == 0 then d.keys else if k == 1 then d.values else d.items.map fun (k, v) => .tuple #[k, v]
  | .set r | .fset r => return (← rdSet r).elems
  | .range a b s =>
    sizeOk (rangeLen a b s) 40
    return (Array.range (rangeLen a b s)).map fun (i : Nat) => .int (a + s * (i : Int))
  | _ =>
    -- the array grows by doubling
    if let .bytes b := v then sizeOk b.size 24
    let it ← getIter v
    discard <| askLength v held
    drain it
/-- `PySequence_Fast`: other objects than lists and tuples are asked for an iterator, of which a list is made. -/
def fastArr (v : @& Value) : M (Array Value) := do
  match v with
  | .tuple _ | .list _ => toArr v
  | _ => toArr (← getIter v)
/-- `fastArr` with the message for what gives no iterator. -/
@[inline] def fastOr (v : @& Value) (msg : BaseIO String) : M (Array Value) := do
  match v with
  | .tuple _ | .list _ => toArr v
  | _ => toArr (← iterOr v msg)
/-- `list.extend`: item after item, since the program may see the list grow. -/
def listExtend (r : U) (v : @& Value) : M Unit := do
  let c := r.ref (Array Value)
  match v with
  | .tuple _ | .list _ | .dict _ | .dview .. | .set _ | .fset _ | .range .. =>
    let xs ← toArr v
    c.modify (· ++ xs)
  | _ =>
    if let .bytes b := v then sizeOk (b.size + (← c.get).size) 24
    let it ← getIter v
    discard <| askLength v (← c.get).size
    repeat do
      match ← nextV it with
      | .unbound => break
      | x => listPush r x
      memoryLeft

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

partial def bytesLt (a b : ByteArray) : Bool :=
  let n := min a.size b.size
  let rec go (i : Nat) : Bool :=
    if i ≥ n then a.size < b.size
    else
      let x := a.get! i
      let y := b.get! i
      if x == y then go (i + 1) else x < y
  go 0

/-- 40 bits that depend on all those of two numbers. -/
def mixed (a b : UInt64) : UInt64 :=
  let x := a * 0x9E3779B97F4A7C15
  let x := ((x ^^^ (x >>> 32)) + b) * 0xC2B2AE3D27D4EB4F
  ((x ^^^ (x >>> 29)) * 0x9E3779B97F4A7C15) >>> 24
def idOf (v : Value) : BaseIO Nat := do
  let c : USize ← match v with | .obj _ _ (.owned g _) => g.block | _ => pure 0
  -- what stands for an object of C may be made again
  if c != 0 then return c.toNat
  match v.handle? with
  -- the attributes of an object share its address
  | some u => return u.addr.toNat + (if v matches .dict _ then 8 else 0)
  | none => match v with
    | .none => return 0x7F0000000010
    | .bool b => return if b then 0x7F0000000020 else 0x7F0000000030
    | .ellipsis => return 0x7F0000000040
    | .notImpl => return 0x7F0000000050
    | .int n => if oneInt n then return 0x600000000000 + 32 * (n + 5).toNat else return (← v.raw).toNat
    | .str s => if oneText s then return 0x500000000000 + ((16 * hashStr s) &&& 0xFFFFFFFFFFF).toNat else return (← strAddr s).toNat
    | .wide s => return (← strAddr s).toNat
    | .bytes b => if b.size ≤ 1 then return 0x300000000000 + ((16 * hashBytes b) &&& 0xFFFFFFFFFFF).toNat else return (← bytesAddr b).toNat
    | .tuple a => if a.isEmpty then return 0x7F0000001000 else return (← arrAddr a).toNat
    | .float _ | .complex .. | .slice .. | .range .. | .meth .. | .mproxy _ | .dview .. | .super .. => return (← v.raw).toNat
    | _ => return 0

/-- `id()` of a `mappingproxy`: programs read the dict of a class from the memory at that address (`Capi/TypeApi.lean`). -/
initialize proxyId : Cell (Value → BaseIO Nat) ← mkCell fun v => idOf v
/-- Where the block of a class or of a constant is, or will be if C code gets it (0 for other values), and the class of such a place (`Capi/Core.lean`). -/
initialize blockPlace : Cell (Value → BaseIO USize) ← mkCell fun _ => return 0
initialize classAt : Cell (USize → BaseIO (Option U)) ← mkCell fun _ => return none
/-- The address that stands for a generator (`GenState.addr`, `GenState.ident`). -/
def genAddr (r : U) : BaseIO Nat := do
  let s ← (r.ref GenState).get
  match s.ident with
  | some c => return c.ref.addr.toNat
  | none => return (if s.addr == 0 then r.addr else s.addr).toNat
/-- What `id()` tells: `idOf`, but for classes and constants, whose address is asked by programs that give it to C. -/
def pyId (v : Value) : BaseIO Nat := do
  match v with
  | .cls _ | .none | .bool _ | .ellipsis | .notImpl =>
    let p ← (← blockPlace.get) v
    if p == 0 then idOf v else return p.toNat
  | .gen _ r => genAddr r
  | _ => idOf v

/-- `contains`, below. -/
initialize hasHook : Cell (Value → Value → M Bool) ← mkCell fun _ _ => pure false
/-- Equality of a memory view and another object, if that one has a buffer. -/
initialize viewEqHook : Cell (Value → Value → M (Option Bool)) ← mkCell fun _ _ => pure none

/-- Where the walk through a dict goes on after the entry `i`, whose key is `k`, once the dict has changed; it had `size` entries, with those that went. -/
private def entryAfter (s : U) (strict : Bool) (k : Value) (i size : Nat) : M Nat := do
  let now ← rdDict s
  if strict && (now.size > size || now.size == 0) then raise "RuntimeError" "dict mutated during update"
  if now.size ≥ size then return i + 1
  -- the table was made again without the entries that went
  for j in [0:now.size] do if ← (now.keyAt j.toUSize).is k then return j + 1
  return 0
private partial def restEntries (s : U) (strict : Bool) (i : Nat) (f : Entry → M Bool) : M Bool := do
  let d ← rdDict s
  let some e := d.at? i | return true
  let size := d.size
  if e.k matches .unbound then return ← restEntries s strict (i + 1) f
  if !(← f e) then return false
  restEntries s strict (← entryAfter s strict e.k i size) f
/-- The entries `es` that a dict has, from `i` on, as long as it has them: 0 if `f` had them all, 1 if it said `false`, `n + 2` if the dict changed and the walk goes on at `n`
(apart, for `f` to be no closure here). `es` is held: a change makes another array. -/
@[specialize] private partial def entriesFrom (s : U) (strict : Bool) (es : Dict) (i : Nat) (f : Entry → M Bool) : M Nat := do
  if i < es.size then
    let e := es.at! i
    if e.k matches .unbound then entriesFrom s strict es (i + 1) f
    else if !(← f e) then return 1
    else if ← holdsEntries s es then entriesFrom s strict es (i + 1) f
    else if ← sameEntries es (← rdDict s) then entriesFrom s strict es (i + 1) f
    else return (← entryAfter s strict e.k i es.size) + 2
  else return 0
/-- Calls `f` with the entries of a dict, until it says `false`, as `_PyDict_Next` gives them: `f` may run code that changes the dict, and then what follows
is read as it is by then. `strict`: a key that comes meanwhile is an error, as it is for `dict_merge`. -/
@[inline] def allEntries (s : U) (strict : Bool) (f : Entry → M Bool) : M Bool := do
  match ← entriesFrom s strict (← rdDict s) 0 f with
  | 0 => return true
  | 1 => return false
  | n + 2 => restEntries s strict n f

/-- `warnBytes`, where `x` was asked whether it equals `y` and does not know: bytes look at the class of the other object, texts and numbers do not. -/
@[noinline] def warnMixed (op : CmpOp) (x y : Value) : M Unit := do
  if !(op matches .eq | .notEq) then return
  match x.prim, y.prim with
  | .bytes _, .str _ | .bytes _, .wide _ => warnBytes "Comparison between bytes and string"
  | .bytes _, .int _ | .bytes _, .bool _ => warnBytes "Comparison between bytes and int"
  | .bytearray _, .str _ | .bytearray _, .wide _ => warnBytes "Comparison between bytearray and string"
  | _, _ => pure ()

mutual

/-- Comparison of plain builtin values; `none` if undefined for these types. -/
partial def primCmp (op : CmpOp) (a b : Value) : M (Option Bool) := do
  let isEq := op == .eq || op == .notEq
  match a, b with
  | .int x, .int y => return some (ordBool op (x < y) (x == y))
  | .text x, .text y => return some (if isEq then (x.1 == y.1) == (op == .eq) else ordBool op (x.lt y) (x.1 == y.1))
  | .str x, .wide y | .wide x, .str y | .wide x, .wide y => return some (if isEq then (x == y) == (op == .eq) else ordBool op (ltP x y) (x == y))
  | .float x, .float y => return some (flt x y)
  | .none, .none => if isEq then return some (op == .eq) else return none
  | .tuple x, .tuple y => some <$> recurse " in comparison" (seqCmp op x y)
  | .list x, .list y => if isEq && x.addr == y.addr then return some (op == .eq) else some <$> recurse " in comparison" (listCmp op x y)
  | .dict x, .dict y => if isEq then return some ((← recurse " in comparison" (dictEq x y)) == (op == .eq)) else return none
  | .set x, .set y | .fset x, .fset y | .set x, .fset y | .fset x, .set y => recurse " in comparison" do
    let sx ← rdSet x
    let sy ← rdSet y
    match op with
    | .eq | .notEq => return some ((← onlyIf (sx.used == sy.used) (subset x y)) == (op == .eq))
    | .ltE => return some (← onlyIf (sx.used ≤ sy.used) (subset x y))
    | .lt => return some (← onlyIf (sx.used < sy.used) (subset x y))
    | .gtE => return some (← onlyIf (sy.used ≤ sx.used) (subset y x))
    | .gt => return some (← onlyIf (sy.used < sx.used) (subset y x))
    | _ => return none
  | .range a b s, .range c d t =>
    let n := rangeLen a b s
    let m := rangeLen c d t
    if isEq then return some ((n == m && (n == 0 || (a == c && (n == 1 || s == t)))) == (op == .eq)) else return none
  | .complex x y, _ => cplx x y b
  | _, .complex x y => cplx x y a
  | .slice a b c, .slice d e f => recurse " in comparison" (primCmp op (.tuple #[a, b, c]) (.tuple #[d, e, f]))
  | .dview _ _, _ | _, .dview _ _ => recurse " in comparison" (views isEq)
  | _, _ =>
    if isNum a && isNum b then
      match a, b with
      | .float f, _ => return some (mixed (intOf b) f true)
      | _, .float f => return some (mixed (intOf a) f false)
      | _, _ => return some (ordBool op (intOf a < intOf b) (intOf a == intOf b))
    if (a matches .mview _) || (b matches .mview _) then
      if isEq then return (← (← viewEqHook.get) a b).map (· == (op == .eq)) else return none
    -- bytes compare with bytes, a bytearray with any buffer
    if !(a matches .bytearray _ || b matches .bytearray _ || (a matches .bytes _ && b matches .bytes _)) then return ← idCmp isEq
    let get (v : Value) : M (Option ByteArray) := do try bytesOf? v catch _ => return none
    let (x, y) ← match a, b with
      | a, .obj .. => do let y ← inUse a (get b); pure (← get a, y)
      | .obj .., b => do let x ← inUse b (get a); pure (x, ← get b)
      | a, b => pure (← get a, ← get b)
    match x, y with
    | some x, some y => return some (ordBool op (bytesLt x y) (x == y))
    | _, _ => idCmp isEq
where
  -- `dictview_richcompare`: is each item of one in the other? Items are looked for one by one, as values may have no hash.
  views (isEq : Bool) : M (Option Bool) := do
    let size : Value → M (Option Nat) := fun v => do match v with
      | .dview k r => if k % 4 == 1 then return none else return some (← rdDict r).live
      | .set _ | .fset _ | .obj _ _ (.set _) | .obj _ _ (.fset _) => return some (← pyLen v)
      | _ => return none
    let some n ← size a | idCmp isEq
    let some m ← size b | idCmp isEq
    let within (x y : Value) : M Bool := do
      let it ← getIter x
      repeat do
        let some e ← next? it | break
        if !(← (← hasHook.get) y e) then return false
      return true
    match op with
    | .eq | .notEq => return some ((← onlyIf (n == m) (if a matches .dview .. then within a b else within b a)) == (op == .eq))
    | .ltE => return some (← onlyIf (n ≤ m) (within a b))
    | .lt => return some (← onlyIf (n < m) (within a b))
    | .gtE => return some (← onlyIf (m ≤ n) (within b a))
    | .gt => return some (← onlyIf (m < n) (within b a))
    | _ => return none
  idCmp (isEq : Bool) : M (Option Bool) := do
    if isEq then
      if (← a.is b) then return some (op == .eq)
      if let .meth s f _ := a then if let .meth t g _ := b then
        if (← s.is t) then if ← (if f matches .bi .. then (f.is g : BaseIO Bool) else recurse " in comparison" (eqv f g)) then return some (op == .eq)
    return none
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
    if !(isNum o || o matches .complex ..) then return none
    let e := match o with
      | .complex u v => x == u && y == v
      | .float f => y == 0 && x == f
      | o => y == 0 && x.isFinite && cmpIntFloat (intOf o) x == .eq
    return some (e == (op == .eq))

/-- `set_issubset` once the sizes are compared. -/
partial def subset (a b : U) : M Bool := do
  let mut all := true
  let mut i := 0
  repeat do
    let some (j, e) := (← (a.ref PSet).get).next? i | break
    if !(← PSet.locateIn (b.ref PSet) e.h e.k eqv).1 then all := false; break
    i := j
  return all

partial def dictEq (x y : U) : M Bool := do
  if x.addr == y.addr then return true
  if (← rdDict x).live != (← rdDict y).live then return false
  allEntries x false fun e => do
    let some i ← Dict.findIn y e.h e.k eqv | return false
    eqv e.v ((← rdDict y).valAt i.toUSize)

partial def seqCmp (op : CmpOp) (a b : Array Value) : M Bool := do
  if op == .eq || op == .notEq then
    if a.size != b.size then return op == .notEq
    -- each item is the same object: nothing to go down into
    if (← sameArr a b).1 then return op == .eq
    for h : i in [0:a.size] do
      if !(← eqv a[i] b[i]!) then return op == .notEq
    return op == .eq
  for i in [0:min a.size b.size] do
    match a[i]!, b[i]! with
    | .int x, .int y => if x == y then continue else return ordBool op (x < y) false
    | .text x, .text y => if x.1 == y.1 then continue else return ordBool op (x.lt y) false  -- one form: the other goes the general way
    -- not a number: left to what follows
    | .float x, .float y => if x == y then continue else if x < y then return ordBool op true false else if y < x then return ordBool op false false
    | _, _ => pure ()
    if !(← eqv a[i]! b[i]!) then return ← truthy (← richcmp op a[i]! b[i]!)
  return ordBool op (a.size < b.size) (a.size == b.size)

/-- As `seqCmp`, on lists that comparing their items may change. -/
partial def listCmp (op : CmpOp) (x y : U) : M Bool := do
  let isEq := op == .eq || op == .notEq
  if isEq && (← rdList x).size != (← rdList y).size then return op == .notEq
  go isEq 0
where
  go (isEq : Bool) (i : Nat) : M Bool := do
    match (← rdList x)[i]?, (← rdList y)[i]? with
    | some a, some b =>
      if ← eqv a b then go isEq (i + 1) else
      match (← rdList x)[i]?, (← rdList y)[i]? with
      | some a, some b => if isEq then return op == .notEq else truthy (← richcmp op a b)
      | _, _ => sizes
    | _, _ => sizes
  sizes : M Bool := do
    let n := (← rdList x).size
    let m := (← rdList y).size
    if op == .eq then return n == m else if op == .notEq then return n != m else return ordBool op (n < m) (n == m)

/-- What of `v` is compared with `w`: a `bytearray` needs the class to find a buffer (`array.array`), a view of a dict to ask a set that has methods of its own. -/
partial def cmpPrim (v w : Value) : Value := match v.prim with
  | .opq p => if w matches .bytearray _ then v else .opq p
  | .set r => if w.prim matches .dview .. then v else .set r
  | .fset r => if w.prim matches .dview .. then v else .fset r
  | p => p
/-- Rich comparison returning whatever the operands' methods return. -/
partial def richcmp (op : CmpOp) (a b : @& Value) : M Value := do
  let user : Value → Bool | .obj .. | .cls _ | .mproxy _ => true | _ => false
  if !user a && !user b then
    if let some r ← primCmp op a b then return .bool r
    if ← bytesWarn.get then
      warnMixed op a b
      warnMixed op b a
  else
    if (op == .eq || op == .notEq) && ((a matches .mview _) || (b matches .mview _)) then
      if let some r ← (← viewEqHook.get) a b then return .bool (r == (op == .eq))
    let (n, rn, _) := cmpNames op
    let ta ← typeOfM a
    let tb ← typeOfM b
    let rfirst ← if isCls ta tb then pure false else isSubclassRaw tb ta
    if rfirst then if let some r ← cmpTry op a b b a rn then return r
    if let some r ← cmpTry op a b a b n then return r
    if !rfirst then if let some r ← cmpTry op a b b a rn then return r
  match op with
  | .eq => return .bool ((← a.is b))
  | .notEq => return .bool !((← a.is b))
  | _ => typeError s!"'{(cmpNames op).2.2}' not supported between instances of '{← typeName a}' and '{← typeName b}'"

/-- What the method `name` of `x` answers about `y`; the comparison is `a op b`. The operands are borrowed, here as in all that calls a special
method: they have the references that the caller has, and those of the method's frame. -/
partial def cmpTry (op : CmpOp) (a b x y : @& Value) (name : String) : M (Option Value) := do
  if x matches .obj .. | .cls _ | .mproxy _ then match ← specialQ x name with
    | some f => match ← call f #[x, y] with
      | .notImpl => return none
      | r => return some r
    | none => return none
  -- a `bytearray` compares with any buffer (`array.array`)
  else if y.prim matches .obj .. && !(x matches .bytearray _) then return none
  else match x, y.prim with
  -- integers and floats leave wider numbers to the other operand, whose class may answer something else
  | .int _, .float _ | .int _, .complex .. | .bool _, .float _ | .bool _, .complex .. | .float _, .complex .. => return none
  | _, _ => match ← primCmp op (cmpPrim a b) (cmpPrim b a) with
    | some r => return some (.bool r)
    | none =>
      if ← bytesWarn.get then warnMixed op x y
      return none

/-- `a is b or a == b`, as containers compare. -/
partial def eqv (a b : @& Value) : M Bool := do
  match keyEqFast a b with
  | some r => return r
  | none =>
    if ← a.is b then return true
    -- two numbers, neither equal to itself
    if let .float _ := a then if let .float _ := b then return false
    truthy (← richcmp .eq a b)

end

mutual

def hashItems (a : @& Array Value) (i : Nat) (acc : UInt64) : M UInt64 := do
  if h : i < a.size then
    match a[i] with
    | .str s => hashItems a (i + 1) (tupleStep acc (hashStr s))  -- one form: the other goes the general way
    | .int n => hashItems a (i + 1) (tupleStep acc (hashInt n))
    | v => hashItems a (i + 1) (tupleStep acc (← hashV v))
  else return tupleEnd acc a.size
partial_fixpoint
/-- `weakref.__hash__`: the hash of the object, asked once and kept in `WeakData.hash`, as it must not change; it outlives the object. -/
def hashWeak (w : U) : M UInt64 := do
  let d ← (w.ref WeakData).get
  if let some h := d.hash then return h
  let some x ← weakGet d | typeError "weak object has gone away"
  let h ← hashV x
  (w.ref WeakData).modify ({ · with hash := some h })
  return h
partial_fixpoint
def hashV (v : @& Value) : M UInt64 := do
  match v with
  | .str s | .wide s => return hashStr s
  | .int n => return hashInt n
  | .bool b => return if b then 1 else 0
  | .none => return 0xFCA86420
  | .float f => if f.isNaN then return ofInt ((← idOf v) / 16) else return hashFloat f
  | .complex a b => let h := hashFloat a + 1000003 * hashFloat b; return if h == 0xFFFFFFFFFFFFFFFF then 0xFFFFFFFFFFFFFFFE else h
  | .bytes b => return hashBytes b
  | .tuple a =>
    askRoom
    hashItems a 0 tupleSeed
  | .fset r =>
    let mut h : UInt64 := 0
    for e in (← rdSet r).live do h := h ^^^ ((e.h ^^^ (89869747 : UInt64) ^^^ (e.h <<< (16 : UInt64))) * (3644798167 : UInt64))
    h := h ^^^ ((UInt64.ofNat (← rdSet r).used + 1) * 1927868237)
    h := h ^^^ (h >>> 11) ^^^ (h >>> 25)
    h := h * 69069 + 907133923
    return if h == 0xFFFFFFFFFFFFFFFF then 590923713 else h
  | .slice a b c => do
    askRoom
    let mut acc : UInt64 := 2870177450012600261
    for x in [a, b, c] do
      acc := acc + (← hashV x) * 14029467366897019727
      acc := (acc <<< 31) ||| (acc >>> 33)
      acc := acc * 11400714785074694791
    return if acc == 0xFFFFFFFFFFFFFFFF then 1546275796 else acc
  | .range a b s =>
    let n := rangeLen a b s
    hashV (.tuple #[.int n, if n == 0 then .none else .int a, if n ≤ 1 then .none else .int s])
  | .obj .. | .cls _ => match ← lookupMro (← typeOfM v) "__hash__" with
    | some (.bi "__hash__" k r) =>
      let owner := (← rdFn r).owner
      if isCls owner objectT then if !(v.prim matches .float _) then return ← ofId v
      if isCls owner weakT then if let .weak w := v.prim then askRoom; return ← hashWeak w
      hashBy (.bi "__hash__" k r)
    | some .none | none => typeError s!"unhashable type: '{← typeName v}'"
    | some f => hashBy f
  | .meth s f _ => askRoom; return (← match s.handle? with | some r => pure (r.addr.toUInt64 >>> 4) | none => hashV s) * 31 + (← hashV f)
  | .mview r =>
    let m ← (r.ref MView).get
    if let some h := m.hash then return h
    if m.released then released
    if !m.ro then valueError "cannot hash writable memoryview object"
    if !(m.obj matches .none) then discard <| hashV m.obj
    if !['B', 'b', 'c'].contains (viewChar m.format) then valueError "memoryview: hashing is restricted to formats 'B', 'b' or 'c'"
    let h := hashBytes (← m.bytes)
    (r.ref MView).modify ({ · with hash := some h })
    return h
  | .dview 1 _ | .dview 5 _ | .super .. => return (← v.raw).toUInt64 >>> 4
  | .list _ | .dict _ | .set _ | .bytearray _ | .dview .. => typeError s!"unhashable type: '{← typeName v}'"
  | .ellipsis => return 7
  | .notImpl => return 11
  | .mproxy v => askRoom; hashV v
  | .gen _ r => return ofInt ((← genAddr r) / 16)
  | _ => ident
partial_fixpoint
where
  /-- By the identity. -/
  ofId (v : Value) : BaseIO UInt64 := do match v with
    | .obj _ _ (.owned g _) => if ← g.hasBlock then return (← g.block).toUInt64 >>> 4 else return ofInt ((← idOf v) / 16)
    | .obj _ d _ => return d.addr.toUInt64 >>> 4
    | .cls r => return r.addr.toUInt64 >>> 4
    | _ => return ofInt ((← idOf v) / 16)
  hashBy (f : Value) : M UInt64 := do
    if f matches .bi .. then
      if let .float x := v.prim then if x.isNaN then return ofInt ((← idOf v) / 16)
      if ← isObjectFn f "__hash__" then return ofInt ((← idOf v) / 16)
    match (← call (← match f with | .func _ | .bi _ 1 _ | .bi _ 2 _ => pure f | _ => return ← viaBind f) #[v]).prim with  -- leaves: that is the hash
    | .int n => return ofInt n
    | .bool b => return if b then 1 else 0
    | _ => typeError "__hash__ method should return an integer"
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

end

mutual

partial def setOf (a : @& Array Value) : M PSet := do
  let mut s := PSet.empty
  for x in a do s ← setAdd s x
  return s

partial def setAdd (s : PSet) (x : @& Value) : M PSet := do
  let h ← hashV x
  let (found, i) ← s.locate h x eqv
  if found then return s
  setRoom s
  return s.insertAt i h x

end

/-- Add an element to a set in place. A comparison may run code that changes the set: the search is made again, as CPython does. -/
partial def setPut (r : Cell PSet) (h : UInt64) (k : Value) : M Unit := do
  let (found, i) ← PSet.locateIn r h k eqv true
  if found then return
  -- the place of a deleted element, seen before the last comparison, may have been taken since
  if (← r.get).tab[i]!.isLive then return ← setPut r h k
  setRoom (← r.get)
  r.modify (·.insertAt i h k)

/-- What `look` says of an element; an unhashable set stands for the frozenset with the same elements. -/
@[inline] private def lookFor (look : UInt64 → Value → M (Bool × Nat)) (x : @& Value) : M (Bool × Nat) := do
  let h ← try hashV x catch e =>
    let .set y := x.prim | throw e
    if !(← isExc e "TypeError") then throw e
    let x := Value.fset (← mkU { (← rdSet y) with guard := none })
    return ← look (← hashV x) x
  look h x
/-- Position of an element in a set that nothing else can see. -/
def setFind (s : PSet) (x : @& Value) : M (Bool × Nat) := lookFor (fun h k => s.locate h k eqv) x
def setHas (s : PSet) (x : @& Value) : M Bool := do return (← setFind s x).1
/-- Position of an element in the set of a cell, as it is after the search. -/
def setFindIn (c : Cell PSet) (x : @& Value) : M (Bool × Nat) := lookFor (fun h k => PSet.locateIn c h k eqv) x
/-- `f` for each element that comes from place `i` on, until it answers false: `set_next`, which sees what the set becomes meanwhile. -/
@[specialize] partial def eachOf (c : Cell PSet) (f : SEntry → M Bool) (i : Nat := 0) : M Unit := do
  let some (j, e) := (← c.get).next? i | return
  if ← f e then eachOf c f j
/-- `f` for each entry of a dict from place `i` on, as the dict is at that time (`_PyDict_Next`). -/
@[specialize] partial def eachEntry (r : U) (f : Entry → M Unit) (i : Nat := 0) : M Unit := do
  let some e := (← rdDict r).at? i | return
  if !(e.k matches .unbound) then f e
  eachEntry r f (i + 1)
/-
What follows is `setobject.c`, for what decides the order of the elements: programs print sets, and those of numbers come in the same order each
time. New sets, which nothing else can see, are values that grow; the operations that change a set work on its cell, element by element, since a
comparison may run code that looks at the set. `same` says that both operands are one object.
-/

@[inline] private def setAddH (s : PSet) (h : UInt64) (k : Value) : M PSet := do
  let (found, i) ← s.locate h k eqv
  return if found then s else s.insertAt i h k
/-- `set_discard_entry`: was it there? -/
def setDrop (r : Cell PSet) (h : UInt64) (k : Value) : M Bool := do
  let (found, i) ← PSet.locateIn r h k eqv
  if found then r.modify (·.eraseAt i)
  return found

/-- `set_update_internal` for a set that nothing else can see. -/
def setJoin (s : PSet) (v : @& Value) : M PSet := do
  match v.prim with
  | .set r | .fset r =>
    let o ← rdSet r
    let (done, s) := s.absorb o
    if done then return s
    let mut s := s
    for e in o.tab do if e.isLive then s ← setAddH s e.h e.k
    return s
  | _ => match v with
    | .dict r =>
      let mut s := s.reserve (← rdDict r).live
      let mut i := 0
      repeat do
        let some e := (← rdDict r).at? i | break
        i := i + 1
        if !(e.k matches .unbound) then s ← setAddH s e.h e.k
      return s
    | .tuple _ | .list _ | .range .. | .dview .. =>
      let mut s := s
      for x in ← toArr v do s ← setAdd s x
      return s
    | _ =>
      let it ← getIter v
      let mut s := s
      repeat do
        match ← nextV it with
        | .unbound => break
        | x => s ← setAdd s x
      return s
/-- `make_new_set`: what `set(v)` holds. -/
def toSet (v : @& Value) : M PSet := setJoin PSet.empty v
/-- Neither the hash of `v` nor its comparison with another such value runs code of the program (`bytes` may warn: option `-b`), or can fail. -/
def mute (v : Value) : Bool :=
  let one : Value → Bool | .int _ | .str _ | .wide _ | .none | .bool _ | .float _ => true | _ => false
  match v with
  | .tuple xs => xs.all one
  | v => one v
/-- The same for the set itself. -/
def setUpdate (c : Cell PSet) (v : Value) (same : Bool := false) : M Unit := do
  if same then return
  match v.prim with
  | .set r | .fset r =>
    let o ← rdSet r
    if ← c.modifyGet (·.absorb o) then return
    eachOf (r.ref PSet) fun e => do setPut c e.h e.k; return true
  | _ => match v with
    | .dict r =>
      let n := (← rdDict r).live
      c.modify (·.reserve n)
      eachEntry r fun e => setPut c e.h e.k
    | _ =>
      if v matches .tuple _ | .list _ | .range .. then
        if (← c.get).fill == 0 then
          let xs ← toArr v
          if xs.all mute then
            -- nothing can look at the set meanwhile
            let mut s ← c.modifyGet fun s => (s, PSet.empty)
            for x in xs do s ← setAdd s x
            return ← c.set s
      forEach v fun x => do setPut c (← hashV x) x; return true

def setOr (a : PSet) (o : Value) (same : Bool := false) : M PSet := if same then pure a.copy else setJoin a.copy o

/-- `set_intersection`: goes through the smaller of two sets, and no further than needed through something else. -/
def setAnd (a : Cell PSet) (o : Value) (same : Bool := false) : M PSet := do
  if same then return (← a.get).copy
  let mut s := PSet.empty
  match o.prim with
  | .set r | .fset r =>
    let b := r.ref PSet
    let (a, b) := if (← b.get).used > (← a.get).used then (b, a) else (a, b)
    let mut i := 0
    repeat do
      let some (j, e) := (← b.get).next? i | break
      if (← PSet.locateIn a e.h e.k eqv).1 then s ← setAddH s e.h e.k
      i := j
  | _ =>
    let it ← getIter o
    repeat do
      match ← nextV it with
      | .unbound => break
      | k =>
        let h ← hashV k
        if (← PSet.locateIn a h k eqv).1 then
          s ← setAddH s h k
          if s.used ≥ (← a.get).used then break
  return s

/-- `set_difference_update_internal`. -/
def setMinus (c : Cell PSet) (o : Value) (same : Bool := false) : M Unit := do
  if same then c.modify (·.clear); return
  match o.prim with
  | .set r | .fset r =>
    let b ← if (← rdSet r).used / 8 > (← c.get).used then mkCell (← setAnd c o) else pure (r.ref PSet)
    eachOf b fun e => do discard <| setDrop c e.h e.k; return true
  | _ => forEach o fun k => do discard <| setDrop c (← hashV k) k; return true
  c.modify (·.purge)
/-- `set_difference`. -/
def setSub (a : Cell PSet) (o : Value) : M PSet := do
  let n := (← a.get).used
  let after : M PSet := do
    let c ← mkCell (← a.get).copy
    setMinus c o
    c.get
  let keep (has : UInt64 → Value → M Bool) : M PSet := do
    let mut s := PSet.empty
    let mut i := 0
    repeat do
      let some (j, e) := (← a.get).next? i | break
      if !(← has e.h e.k) then s ← setAddH s e.h e.k
      i := j
    return s
  match o.prim, o with
  | .set r, _ | .fset r, _ =>
    if n / 4 > (← rdSet r).used then after else keep fun h k => return (← PSet.locateIn (r.ref PSet) h k eqv).1
  | _, .dict r =>
    if n / 4 > (← rdDict r).live then after else keep fun h k => return (← Dict.findIn r h k eqv).isSome
  | _, _ => after

private def setFlip (c : Cell PSet) (h : UInt64) (k : Value) : M Unit := do if !(← setDrop c h k) then setPut c h k
/-- `set_symmetric_difference_update`. -/
def setXorUpdate (c : Cell PSet) (o : Value) (same : Bool := false) : M Unit := do
  if same then c.modify (·.clear); return
  match o.prim, o with
  | .set r, _ | .fset r, _ => eachOf (r.ref PSet) fun e => do setFlip c e.h e.k; return true
  | _, .dict r => eachEntry r fun e => setFlip c e.h e.k
  | _, _ => for e in (← toSet o).tab do if e.isLive then setFlip c e.h e.k
/-- `set_symmetric_difference`: starts from the other operand. -/
def setXor (a : Cell PSet) (o : Value) : M PSet := do
  let c ← mkCell (← toSet o)
  eachOf a fun e => do setFlip c e.h e.k; return true
  c.get

/-- `|=`, `&=`, `-=` and `^=` on the set `r`; false: not with this operand. -/
def setInPlace (op : BinOp) (r : U) (o : Value) : M Bool := do
  let some same := (match o.prim with | .set q | .fset q => some (q.addr == r.addr) | _ => none) | return false
  let c := r.ref PSet
  match op with
  | .bitOr => setUpdate c o same
  | .sub => setMinus c o same
  | .bitXor => setXorUpdate c o same
  | .bitAnd =>
    let s ← setAnd c o same
    c.modify fun old => { s with guard := old.guard, finger := old.finger }
  | _ => return false
  return true

/-- A literal set of constants: CPython's compiler makes a frozen set of the items, then another of the elements of this one. The set keeps the
order of the items in its source, for the cache of compiled code (`constItems`). -/
def constSet (items : Array Value) : M PSet := do
  let s ← setOf (← setOf items).elems
  let mut order := 0
  for x in items.reverse do order := order * s.tab.size + (← setFind s x).2
  return { s with finger := order * 2 + 1 }
/-- The items of `constSet`, in the order of the source: equal ones come as the first of them. -/
def constItems (s : PSet) : Array Value := Id.run do
  if s.finger % 2 == 0 then return s.elems
  let mut n := s.finger / 2
  let mut out := #[]
  let mut seen := Array.replicate s.tab.size false
  while out.size < s.used do
    let i := n % s.tab.size
    if !seen[i]! then
      seen := seen.set! i true
      out := out.push s.tab[i]!.k
    n := n / s.tab.size
  return out

def dictGet? (d : Dict) (k : @& Value) : M (Option Value) := do
  match k with
  | .str s => d.ask s  -- one form: the other goes the general way
  | _ => d.get? (← hashV k) k eqv
/-- `dictGet?` in the dict of a cell: what an `__eq__` changes there meanwhile is taken into account. -/
def dictGetR (r : U) (k : @& Value) : M (Option Value) := do
  match k with
  | .str s =>  -- one form: the other goes the general way
    let h := hashStr s
    let d ← rdDict r
    let i := d.findStrU h s
    if i < Dict.unsure then return some (d.valAt i) else if i == Dict.nowhere then return none else asked h
  | _ =>
    let h ← hashV k
    let d ← rdDict r
    let i := d.findFast h k
    if i < Dict.unsure then return some (d.valAt i) else if i == Dict.nowhere then return none else asked h
where
  asked (h : UInt64) : M (Option Value) := do
    let some i ← Dict.findIn r h k eqv | return none
    return some ((← rdDict r).valAt i.toUSize)
/-- `hashV` of a key to store: the function that stores it has taken its reference. -/
def hashKey (k : @& Value) : M UInt64 := do
  let k' ← oneMore k
  let h ← hashV k
  held k'
  return h
def dictSet (d : Dict) (k v : Value) : M Dict := do
    let h ← hashKey k
    if let .str s := k then if ← d.nextIs h s then return d.fill v  -- one form: the other goes the general way
    match ← d.find h k eqv with
    | some i => return d.setAt i v
    | none => return d.push h k v
/-- The dictionary of keyword arguments, under the keys that the caller gave. -/
def dictOfKw (kw : Kw) : M Dict := do
  if ← anyOwn.get then kw.foldlM (fun d (n, v) => do dictSet d (← argKey n) v) Dict.empty
  else
    let some (n, _) := kw[0]? | return Dict.empty
    let h := hashStr n
    let d ← kw.foldlM (fun d (n, v) => d.putStr (.plain n) v) (← Dict.begin h kw.size)
    d.finish h kw.size
    return d
/-- Set with a known hash, keeping the dict unshared. -/
def dictSetH (r : U) (h : UInt64) (k v : Value) : M Unit := do
  match ← Dict.findIn r h k eqv with
  | some i =>
    if !(← hasAt r i v) then
      let old ← if ← orderly then pure ((← rdDict r).valAt i.toUSize) else pure .unbound
      modDict r (·.setAt i v)
      letEnd old
  | none => dictRoom r; modDict r (·.push h k v)
def dictSetR (r : U) (k v : Value) : M Unit := do
  match k with
  | .obj .. => dictSetH r (← hashKey k) k v
  | _ => dictSetH r (← hashV k) k v
/-- Put the keys and values of `xs`, from the place `i` on, into a dict. The objects of a class often come with the same names. -/
partial def dictFill (r : U) (xs : @& Array Value) (i : USize := 0) : M Unit := do
  let x ← rdDict r
  if h : i.toNat < xs.size then
    if x.size == 0 && x.slots.isEmpty && x.guard.isNone && x.fwd.isNone then if let .str s := xs[i] then  -- one form: the other goes the general way
      let h := hashStr s
      let n := (xs.size - i.toNat) / 2
      let (d, i) ← names i (← Dict.begin h n)
      if i + 1 < xs.usize then modDict r fun _ => d; return ← rest i
      d.finish h n
      modDict r fun _ => d
      return
  rest i
where
  -- as long as the keys are texts, nobody sees the dict
  names (i : USize) (d : Dict) : M (Dict × USize) := do
    if i + 1 < xs.usize then if let .str s := xs[i.toNat]! then  -- one form: the other goes the general way
      let v := xs[i.toNat + 1]!
      let h := hashStr s
      if ← d.nextIs h s then return ← names (i + 2) (d.fill v)
      return ← names (i + 2) (← dictSet d xs[i.toNat]! v)
    return (d, i)
  rest (i : USize) : M Unit := do
    if i + 1 < xs.usize then dictSetR r xs[i.toNat]! xs[i.toNat + 1]!; rest (i + 2)
def dictDel (r : U) (k : @& Value) : M (Option Value) := do
  let h ← hashV k
  match ← Dict.findIn r h k eqv with
  | some i =>
    let v := (← rdDict r).valAt i.toUSize
    modDict r (·.eraseAt i)
    return some v
  | none => return none

/-- `func_get_annotation_dict`: the annotations of a function, whose dict is made when it is asked for; `None` if it has none. -/
def annotationsOf (r : U) : M Value := do
  match (← rdFunc r).ann with
  | .tuple a => do
    let mut d := Dict.empty
    for k in [0:a.size / 2] do d ← dictSet d a[2 * k]! a[2 * k + 1]!
    let v := Value.dict (← mkU d)
    (r.ref FuncData).modify ({ · with ann := v })
    return v
  | v => return v

-- ============================================================
-- Text
-- ============================================================

/-- Limit on the length of decimal integers in text, 0 for none. -/
initialize maxDigits : Cell Nat ← mkCell 4300
/-- What a program put in the place of a function of `_pylong`, which CPython calls for big numbers: ours are converted by GMP, and the module is not asked
as long as it is the one of the library. -/
@[noinline] def ownPylong (name : String) : M (Option Value) := do
  let some (.module d) := (← rdDict sysModules).getStr? "_pylong" | return none
  let some f := (← rdDict d).getStr? name | return none
  if let .func r := f then if (← (r.ref FuncData).get).globals.raw == d.raw then return none
  return some f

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
def addrText (v : Value) : BaseIO String := return "0x" ++ hexPad (← idOf v) 1
/-- The same for what may be a class. -/
def idText (v : Value) : BaseIO String := return "0x" ++ hexPad (← pyId v) 1

/-- The texts of the items of a container, with commas, between `o` and `c`. -/
def listed (o : String) (es : Array String) (c : String) : M String := do
  let mut s := o
  for h : i in [0:es.size] do
    if i > 0 then s := s ++ ", "
    textRoom s es[i].utf8ByteSize
    s := s ++ es[i]
  return s ++ c

mutual
partial def reprV (v : @& Value) : M String := do
  match v with
  | .wide s => textOk s 24; return strRepr s
  | .str s => if s.utf8ByteSize > 0x100000 then sizeOk s.utf8ByteSize; sizeOk (3 * if s.utf8ByteSize == s.length then escapedSize s.toUTF8 else shownSize s); return strRepr s else return strRepr s
  | .int n => intText n
  | .none => return "None"
  | .bool b => return if b then "True" else "False"
  | .float f => return floatRepr f
  | .complex a b => return complexRepr a b
  | .bytes b => if b.size > 0x100000 then sizeOk (3 * escapedSize b true); return bytesRepr b else return bytesRepr b
  | .bytearray r =>
    let b ← (r.ref ByteArray).get
    if b.size > 0x40000 then sizeOk (7 * escapedSize b true)
    let s := bytesRepr b
    -- `bytearray` escapes a single quote even between double ones
    return s!"bytearray({if s.startsWith "b\"" then s.replace "'" "\\'" else s})"
  | .ellipsis => return "Ellipsis"
  | .notImpl => return "NotImplemented"
  -- a text for each item, and the array of these
  | .tuple a => recurse " while getting the repr of an object" do
    sizeOk a.size 64
    let es ← a.mapM fun x => do memoryLeft; reprV x
    listed "(" es (if es.size == 1 then ",)" else ")")
  | .list r => withReprGuard v "[...]" <| recurse " while getting the repr of an object" do
    sizeOk (← rdList r).size 64
    let mut out := #[]
    let mut i := 0
    -- items may change while their `__repr__` runs
    while i < (← rdList r).size do
      out := out.push (← reprV (← rdList r)[i]!)
      memoryLeft
      i := i + 1
    listed "[" out "]"
  | .dict r => withReprGuard v "{...}" <| recurse " while getting the repr of an object" do
    sizeOk (← rdDict r).size 96
    let mut out := #[]
    let mut i := 0
    repeat
      let some e := (← rdDict r).at? i | break
      i := i + 1
      memoryLeft
      if !(e.k matches .unbound) then out := out.push s!"{← reprV e.k}: {← reprV e.v}"
    listed "{" out "}"
  -- the text of a set is made from that of a list of its elements
  | .set r => withReprGuard v "set(...)" <| recurse (units := 2) " while getting the repr of an object" do
    let es ← (← rdSet r).elems.mapM fun x => do memoryLeft; reprV x
    if es.isEmpty then return "set()" else listed "{" es "}"
  | .fset r => withReprGuard v "frozenset(...)" <| recurse (units := 2) " while getting the repr of an object" do
    let es ← (← rdSet r).elems.mapM fun x => do memoryLeft; reprV x
    if es.isEmpty then return "frozenset()" else listed "frozenset({" es "})"
  | .dview k r => do
    let n := if k % 4 == 0 then "dict_keys" else if k % 4 == 1 then "dict_values" else "dict_items"
    -- shares the guard of its dict through the inner list
    let u ← (withReprGuard (.dict r) "..." <| recurse (units := 2) " while getting the repr of an object" do
      let es ← (← toArr v).mapM fun x => do memoryLeft; reprV x
      listed s!"{n}([" es "])")
    return u
  | .slice a b c => recurse " while getting the repr of an object" do return s!"slice({← reprV a}, {← reprV b}, {← reprV c})"
  | .range a b s => return if s == 1 then s!"range({a}, {b})" else s!"range({a}, {b}, {s})"
  | .cls _ => match ← special v "__repr__" with
    | some f@(.func _) => strOf (← call f #[v])
    | _ => return s!"<class '{← qualName v}'>"
  | .obj .. => match ← specialQ v "__repr__" with
    | some f =>
      -- a function in Python counts itself (`depth`), and so does the text of a list, tuple, dict or set, for the built-in types made of one
      let own : Bool := match f with
        | .func _ => true
        | .bi .. => match v.prim with | .list _ | .tuple _ | .dict _ | .set _ | .fset _ => true | _ => false
        | _ => false
      strOf (← if own then call f #[v] else recurse " while getting the repr of an object" (call f #[v]))
    | none => return s!"<{← qualName (typeOf v)} object at {← addrText v}>"
  | .func r => return s!"<function {(← rdFunc r).qual} at {← addrText v}>"
  | .bi n k r => do
    let nf ← rdFn r
    if k == 1 || k == 3 then return s!"<method '{n}' of '{← tpName nf.owner}' objects>"
    if k == 2 then return s!"<slot wrapper '{n}' of '{← tpName nf.owner}' objects>"
    if nf.owner matches .cls _ then return s!"<built-in method {n} of type object at {← idText nf.owner}>"
    return s!"<built-in function {n}>"
  | .meth s f _ =>
    match f with
    | .bi n k _ => if k ≥ 8 then methodText s (boundFn f) else
      let t ← typeName s
      let at_ ← idText s
      return if k == 2 then s!"<method-wrapper '{n}' of {t} object at {at_}>" else s!"<built-in method {n} of {t} object at {at_}>"
    | _ => methodText s f
  | .module d => do
    -- as `importlib._bootstrap._module_repr`
    let mut m ← rdDict d
    if d.addr == builtinsD.addr && (← warmMod.get) matches .none then
      -- the one module whose `__spec__` nothing has asked for yet
      (← warmHook.get)
      m ← rdDict d
    let d := m
    let get (n : String) := match d.getStr? n with | some .none | none => Value.none | some v => v
    match get "__spec__" with
    | .none =>
      let name ← match d.getStr? "__name__" with | some n => reprV n | none => pure "'?'"
      let file ← match d.getStr? "__file__" with
        | some f => pure (some f)
        | none => if (d.getStr? "__getattr__").isSome then tryAttr v "__file__" else pure none
      match file with
      | some f => return s!"<module {name} from {← reprV f}>"
      | none => match get "__loader__" with
        | .none => return s!"<module {name}>"
        | l => return s!"<module {name} ({← reprV l})>"
    | sp =>
      let at_ (n : String) : M Value := return (← tryAttr sp n).getD .none
      let name ← match ← at_ "name" with | .none => pure "'?'" | n => reprV n
      match ← at_ "origin" with
      | .none => match ← at_ "loader" with
        | .none => return s!"<module {name}>"
        | l =>
          if (← shortName l) == "NamespaceLoader" then
            if let some p ← tryAttr l "_path" then
              return s!"<module {name} (namespace) from {← reprV (← mkList (← toArr p))}>"
          return s!"<module {name} ({← reprV l})>"
      | o => if ← truthy (← at_ "has_location") then return s!"<module {name} from {← reprV o}>" else return s!"<module {name} ({← strOf (← call strT #[o])})>"
  | .gen k r => return s!"<{if k == 0 then "generator" else if k == 1 then "coroutine" else "async_generator"} object {(← (r.ref GenState).get).qual} at 0x{hexPad (← genAddr r) 1}>"
  | v@(.super ..) => do
    let some (c, s, t) ← superOf v | return "<super: <class 'NULL'>, NULL>"
    let cr := s!"<class '{← tpName c}'>"
    if s matches .none then return s!"<super: {cr}, NULL>"
    return s!"<super: {cr}, <{← tpName t} object>>"
  | .mview r => return s!"<{if (← (r.ref MView).get).released then "released memory" else "memory"} at {← addrText v}>"
  | .iter "count" _ | .iter "repeat" _ => match ← special v "__repr__" with
    | some f => strOf (← call f #[v])
    | none => return "<iterator>"
  | .mproxy v => recurse " while getting the repr of an object" do return s!"mappingproxy({← reprV v})"
  | .desc m r => do
    let d ← (r.ref DescData).get
    return s!"<{if m then "member" else "attribute"} '{d.name}' of '{← tpName d.owner}' objects>"
  | _ => return s!"<{← typeName v} object at {← addrText v}>"
where
  methodText (s f : Value) : M String := do
    let q ← match ← getattr? f "__qualname__" with | some (.str q) | some (.wide q) => pure q | _ => match ← getattr? f "__name__" with | some (.str q) | some (.wide q) => pure q | _ => pure "?"
    return s!"<bound method {q} of {← recurse " while getting the repr of an object" (reprV s)}>"
  strOf (r : Value) : M String := do
    match r.prim with
    | .str s | .wide s => return s
    | _ => typeError s!"__repr__ returned non-string (type {← typeName r})"
/-- Decimal text of an integer, refused beyond the configured number of digits. -/
partial def intText (n : Int) : M String := do
  let lim ← maxDigits.get
  let bits := n.natAbs.log2
  if bits > 2128 then
    let exceeds : M Unit := valueError s!"Exceeds the limit ({lim} digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"
    -- `long_to_decimal_string_internal`: the first look is at the digits of 30 bits, and the only one where `_pylong` is asked
    let size := bits / 30 + 1
    if lim > 0 && lim / 90 ≤ (size - 11) / 10 then exceeds
    if size > 1000 then
      let some f ← ownPylong "int_to_decimal_string" | return intStr n
      let .str s := (← call f #[.int n]).prim | typeError "_pylong.int_to_decimal_string did not return a str"  -- one form: ASCII
      return s
    let t := intStr n
    if lim > 0 && (if n < 0 then t.length - 1 else t.length) > lim then exceeds
    return t
  return intStr n
end

partial def strV (v : @& Value) : M String := do
  match v with
  | .str s | .wide s => return s
  | .int n => intText n
  | .obj .. | .cls _ => match ← special v "__str__" with
    | some f => match (← if f matches .func _ then call f #[v] else recurse " while getting the str of an object" (call f #[v])).prim with
      | .str s | .wide s => return s
      | r => typeError s!"__str__ returned non-string (type {← typeName r})"
    | none => reprV v
  | .mproxy v => recurse " while getting the str of an object" (strV v)
  | .bytes _ => warnBytes "str() on a bytes instance"; reprV v
  | .bytearray _ => warnBytes "str() on a bytearray instance"; reprV v
  | _ => reprV v

/-- `repr(v)`, which may be an instance of a subclass of `str`. -/
def reprObj (v : @& Value) : M Value := do
  if v matches .obj .. then if let some f@(.func _) ← special v "__repr__" then
    let r : Value ← recurse " while getting the repr of an object" (call f #[v])
    if r.prim.isText then return r
    typeError s!"__repr__ returned non-string (type {← typeName r})"
  return mkText (← reprV v)

/-- `str(v)`, which may be an instance of a subclass of `str`. -/
def strObj (v : @& Value) : M Value := do
  if v matches .obj .. then if let some f ← special v "__str__" then
    let r ← if f matches .func _ then call f #[v] else recurse " while getting the str of an object" (call f #[v])
    if r.prim.isText then return r
    typeError s!"__str__ returned non-string (type {← typeName r})"
  return mkText (← strV v)

def liftE {α : Type} (x : Except String α) : M α :=
  match x with
  | .ok a => return a
  | .error m => valueError m

/-- A block of characters that these texts do not use. -/
def blockFor (l : Array String) : M Nat := do
  let some b := freeBlock l | raise "NotImplementedError" "a text that uses all private characters"
  return b
/-- `f a` for a function that goes through texts character by character and knows only those that stand for themselves (`Points.lean`): the others are
replaced on the way in, and put back in what comes out. -/
partial def swapped (a : Array Value) (f : Array Value → M Value) : M Value := do
  let b ← blockFor (← a.foldlM texts #[])
  let given ← a.mapM (out b)
  back b given (← told b (f given))
where
  /-- An error may name a text. -/
  told {α : Type} (b : Nat) (x : M α) : M α := do
    try x catch e =>
      if let .exc r := e.prim then
        let d ← rdExc r
        let args ← d.args.mapM (back b #[])
        modExc r ({ · with args })
      throw e
  texts (l : Array String) (v : Value) : M (Array String) := do
    match v.prim with
    | .str s | .wide s => return l.push s
    | .tuple t => t.foldlM texts l
    | _ => return l
  out (b : Nat) (v : Value) : M Value := do
    match v.prim with
    | .wide s => return mkText (swapOut b s)
    | .tuple t => if t.any (fun (v : Value) => v.prim matches .wide _) then return .tuple (← t.mapM (out b)) else return v
    | _ => return v
  /-- `given`: what the function was given. One with nothing to change gives that very text: then it is the one of `a`, not another made of it. -/
  back (b : Nat) (given : Array Value) (v : Value) : M Value := do
    match v with
    | .str s =>  -- one form: without a mark by `swapOut`
      for x in given, y in a do
        if let .str t := x then if (← sameStr s t).1 then return y.prim  -- one form: made by `out`
      return mkText (swapIn b s)
    | .tuple t => return .tuple (← t.mapM (back b given))
    | .list r => (r.ref (Array Value)).set (← (← rdList r).mapM (back b given)); return v
    | v => return v
/-- Is one of these texts, or of those in a tuple, a `.wide`? -/
def anyWide (a : @& Array Value) : Bool := go 0
where
  go (i : Nat) : Bool := if h : i < a.size then (match a[i] with | .unbound | .text _ => false | v => one v) || go (i + 1) else false  -- one form: a `.wide` goes to `one`
  one : Value → Bool
    | .wide _ | .obj _ _ (.wide _) | .obj _ _ (.owned _ (.wide _)) => true
    | .tuple t => t.any fun (v : Value) => (v.prim matches .wide _)
    | _ => false
/-- Methods of `str` that do not count characters, or count them rightly. -/
def pointwise : List String := ["encode", "translate", "maketrans", "join", "format", "format_map", "__mod__", "__rmod__", "__getitem__", "__contains__", "__iter__", "__len__", "__hash__",
  "__repr__", "__str__", "__format__", "__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__", "__add__", "__mul__", "__rmul__", "__new__", "__getnewargs__", "__sizeof__"]
/-- The numbers of the locale: read by `_locale`, which `setlocale` stands in. -/
initialize numLocale : Cell (M NumLocale) ← mkCell (pure {})

partial def formatV (v : @& Value) (spec : String) (name : Option String := none) : M String := do
  if v matches .obj .. | .cls _ then
    if let some f ← special v "__format__" then
      let v' ← oneMore v
      let r ← call f #[v, mkText spec]
      held v'
      match r.prim with
      | .str s | .wide s => return s
      | r => typeError s!"__format__ must return a str, not {← typeName r}"
  if spec.isEmpty then return ← strV v
  if (match v with | .wide _ => true | .obj .. => (v.prim matches .wide _) | _ => false) || hasEsc spec then
    let s := v.prim.text?.getD ""
    let b ← blockFor #[s, spec]
    return swapIn b (← swapped.told #[] b <| formatV (if v.prim.isText then mkText (swapOut b s) else v) (swapOut b spec) (← match name with | some n => pure (some n) | none => some <$> typeName v))
  let tn ← match name with | some n => pure n | none => typeName v
  let get (d : Char) : M Spec := do
    let sp ← liftE (parseSpec spec tn d)
    -- groups are put in a list of characters
    if sp.width > 0x2000 then sizeOk sp.width (if sp.sep.isSome || sp.ty == some 'n' then 100 else 4)
    if let some p := sp.prec then if p > 0x40000 && p ≤ 0x7FFFFFFF then sizeOk p 8
    return sp
  let num (r : Except String String) : M String := match r with
    | .error m => if m.startsWith "\x00" then raise "OverflowError" (m.drop 1).toString else valueError m
    | .ok t => return t
  let loc (sp : Spec) : M NumLocale := do if sp.ty == some 'n' then ← numLocale.get else return {}
  match v with
  | .str s => liftE (fmtStr (← get '<') s tn)  -- one form: without a mark by `swapOut`
  | .int n => do
    let sp ← get '>'
    -- a digit for each bit, each three or each four
    if n.natAbs.log2 > 0x40000 then sizeOk n.natAbs.log2 (match sp.ty with | some 'b' => 20 | some 'o' => 7 | _ => 5)
    if sp.ty matches none | some 'd' | some 'n' then discard <| intText n
    num (fmtInt sp n tn (← loc sp))
  | .bool b => do let sp ← get '>'; num (fmtInt sp (if b then 1 else 0) tn (← loc sp))
  | .float f => do let sp ← get '>'; liftE (fmtFloat sp f tn (← loc sp))
  | .complex a b => do let sp ← get '>'; liftE (fmtComplex sp a b (← loc sp))
  | _ => typeError s!"unsupported format string passed to {tn}.__format__"

/-- `format(v, spec)`, likewise. -/
def formatObj (v : @& Value) (spec : Value) : M Value := do
  if v matches .obj .. | .cls _ then
    if let some f ← special v "__format__" then
      -- the bound method holds it
      let v' ← oneMore v
      let r ← call f #[v, spec]
      held v'
      if r.prim.isText then return r
      typeError s!"__format__ must return a str, not {← typeName r}"
  let some s := spec.prim.text? | typeError s!"format() argument 2 must be str, not {← if spec matches .none then pure "None" else typeName spec}"
  return mkText (← formatV v s)

-- ============================================================
-- Subscripts
-- ============================================================

/-- Start, end and step of a slice over `n` items (`_PySlice_GetLongIndices`). -/
def sliceEnds (a b c : Value) (n : Nat) : M (Int × Int × Int) := do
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
  return (s, e, step)
/-- Its start, its step and how many items it takes. -/
def sliceSpan (a b c : Value) (n : Nat) : M (Int × Int × Nat) := do
  let (s, e, step) ← sliceEnds a b c n
  return (s, step, rangeLen s e step)

/-- The same for a slice whose items, of so many bytes, will be copied: refused if there is no memory for them. -/
def copySpan (a b c : Value) (n each : Nat) : M (Int × Int × Nat) := do
  let sp ← sliceSpan a b c n
  sizeOk sp.2.2 each
  return sp

/-- `PySlice_Unpack`: the parts of a slice as numbers or `None`. They are converted before anything is done with the values to store, and before the size
is asked, since `__index__` may change it. -/
def sliceNumsAsk (x y z : Value) : M (Value × Value × Value) := do
  let num (v : Value) : M Value := do
    if v matches .none | .int _ then return v
    match ← index? v with
    | some i => return .int i
    | none => typeError "slice indices must be integers or None or have an __index__ method"
  let z ← num z
  if z matches .int 0 then valueError "slice step cannot be zero"
  let x ← num x
  return (x, ← num y, z)
@[inline] def usualSlice (x y z : Value) : Bool := (z matches .none) && (x matches .none | .int _) && (y matches .none | .int _)
@[inline] def sliceNums (x y z : Value) : M (Value × Value × Value) := do if usualSlice x y z then return (x, y, z) else sliceNumsAsk x y z
/-- `f` for the parts of a slice as numbers, without a tuple for the usual ones. `f` refuses a step of zero. -/
@[inline] def withSlice {α : Type} (x y z : Value) (f : Value → Value → Value → M α) : M α := do
  if (x matches .none | .int _) && (y matches .none | .int _) && (z matches .none | .int _) then f x y z else
  let (x, y, z) ← sliceNumsAsk x y z
  f x y z

def pick {α : Type} [Inhabited α] (a : Array α) (sp : Int × Int × Nat) : Array α :=
  let (s, st, n) := sp
  if st == 1 then a.extract s.toNat (s.toNat + n)
  else pickArr a s st n

/-- Is this too large for a `Py_ssize_t`? -/
def tooWide (i : Int) : Bool := i > 0x7FFFFFFFFFFFFFFF || i < -0x8000000000000000

/-- Normalised index or IndexError. -/
def normIdx (i : Int) (n : Nat) (what : String) : M Nat := do
  let j := if i < 0 then i + n else i
  if j < 0 || j ≥ n then
    if tooWide i && what != "range object" then indexError "cannot fit 'int' into an index-sized integer"
    indexError (if what.isEmpty then "index out of range" else s!"{what} index out of range")
  return j.toNat

def bytesPart (b : ByteArray) (sp : Int × Int × Nat) : ByteArray :=
  let (s, st, n) := sp
  if st == 1 then if n == b.size then b else b.extract s.toNat (s.toNat + n) else pickBytes b s st n

def isAsciiS (s : String) : Bool := s.length == s.utf8ByteSize

/-- The last few long texts for which something was made, the newest first. The newest is always kept, the others only when they are not large. -/
def recentPut {α : Type} (l : Array (String × α)) (s : String) (a : α) : Array (String × α) :=
  #[(s, a)] ++ (l.filter fun (t, _) => t.utf8ByteSize ≤ 0x100000).extract 0 3
/-- A text and its `charPlaces`, which the type says. -/
abbrev TextPlaces := { e : String × ByteArray // e.2 = charPlaces e.1 }
/-- Texts that are not ASCII, with their `charPlaces`. A cache: programs cannot see it, but by the time.
Invariant: in each entry `(s, p)`, `p = charPlaces s`: no other can be written. It stays so in memory too: `s` is a value of Lean, and the entry has a reference to it, so
that nothing changes it in place (what does asks first whether it is alone) and its address is not given to another text. An entry is used for `t` only when `sameStr s t` says yes, which proves `s = t`.
It ends when `placesOf`, the only writer, lets it go (as `recentPut` does). -/
initialize textPlaces : Cell (Array TextPlaces) ← mkCell #[]
/-- Which texts were asked for a place in their middle: their address and size. Nothing is true of a mark, whose text may be gone: it only decides whether a table is made now, never what is answered. -/
initialize placesAsked : Cell (Array USize) ← mkCell (.replicate 16 0)
@[extern c inline "((size_t)#1 ^ lean_string_size(#1) << 48)"] private opaque textMark (s : @& String) : BaseIO USize
/-- The table of a text that is asked for the second time: the first time is a walk, and does not keep the text. -/
@[noinline] private def placesOf (s : String) : BaseIO (Option { p : ByteArray // p = charPlaces s }) := do
  let l ← textPlaces.get
  for t in l do
    let r ← sameStr s t.1.1
    if e : r.1 = true then return some ⟨t.1.2, by rw [t.2, ← r.2 e]⟩
  let k ← textMark s
  let h := ((k >>> 4) ^^^ (k >>> 12)).toNat % 16
  if (← placesAsked.get)[h]! != k then
    placesAsked.modify (·.set! h k)
    return none
  -- no table when memory is short; nothing is said of it, since the walk does without
  if s.length > 0x400000 then if (← keepAside 10) != 0 || !(← hasRoom (s.length / 4 + 64).toUSize) then return none
  let p := charPlaces s
  textPlaces.modify fun l => #[⟨(s, p), rfl⟩] ++ (l.filter fun t => t.1.1.utf8ByteSize ≤ 0x100000).extract 0 3
  return some ⟨p, rfl⟩
/-- The offset of the character `i` of `s`, or of its end. -/
abbrev Offset (s : String) (i : Nat) := { a : USize // Ref.Fits s → Ref.IsOffset s (min i s.length) a }
/-- Offset of the character `i` in a text that is not ASCII, or its end. -/
@[noinline] private def placeOf (s : String) (i : Nat) : BaseIO (Offset s i) := do
  let z := s.utf8ByteSize.toUSize
  if h : i ≥ s.length then return ⟨z, fun f => by rw [Nat.min_eq_right h]; exact Ref.isOffset_end f⟩ else
  if i ≤ 128 then return ⟨charsForth s 0 i.toUSize, forth h⟩
  if s.length - i ≤ 128 then return ⟨charsBack s z (s.length - i).toUSize, back h⟩
  match ← placesOf s with
  | some p => return ⟨placeIn s p.1 i.toUSize, fun f => by
    have a := size f (Nat.le_of_not_ge h)
    have b := placeIn_eq (i := i.toUSize) f (by omega)
    have e : min i s.length = i := by omega
    rw [← p.2, a] at b; rw [e]; exact b⟩
  | none => return if i ≤ s.length / 2 then ⟨charsForth s 0 i.toUSize, forth h⟩ else ⟨charsBack s z (s.length - i).toUSize, back h⟩
where
  size {s : String} {n : Nat} (f : Ref.Fits s) (h : n ≤ s.length) : n.toUSize.toNat = n :=
    Ref.toNat_toUSize (Nat.lt_of_le_of_lt (Nat.le_trans h (Ref.length_le s)) f.lt)
  forth {s : String} {i : Nat} (h : ¬ i ≥ s.length) (f : Ref.Fits s) : Ref.IsOffset s (min i s.length) (charsForth s 0 i.toUSize) := by
    have b := charsForth_eq (n := i.toUSize) f (Ref.isOffset_zero s)
    rwa [size f (Nat.le_of_not_ge h), Nat.zero_add] at b
  back {s : String} {i : Nat} (h : ¬ i ≥ s.length) (f : Ref.Fits s) :
      Ref.IsOffset s (min i s.length) (charsBack s s.utf8ByteSize.toUSize (s.length - i).toUSize) := by
    have b := charsBack_eq (n := (s.length - i).toUSize) f (Ref.isOffset_end f)
    rw [size f (by omega)] at b
    have e : s.length - (s.length - i) = min i s.length := by omega
    rwa [e] at b
/-- Offset of the character `i`, or the end of the text. -/
@[inline] def offsetOf (s : String) (i : Nat) : BaseIO (Offset s i) := do
  if h : isAsciiS s = true then return ⟨(min i s.length).toUSize, fun f => Ref.isOffset_ascii f (by simpa [isAsciiS] using h) (by omega)⟩ else placeOf s i
/-- Offset of the character `n` further than `i`, which is at the offset `a`. -/
def offsetPast (s : String) (i : Nat) (a : Offset s i) (n : Nat) : BaseIO (Offset s (i + n)) := do
  if h : isAsciiS s = true then return ⟨(min (i + n) s.length).toUSize, fun f => Ref.isOffset_ascii f (by simpa [isAsciiS] using h) (by omega)⟩ else
  if h : n ≤ 256 then return ⟨charsForth s a.1 n.toUSize, fun f => by
    have b := charsForth_eq (n := n.toUSize) f (a.2 f)
    rw [Ref.toNat_toUSize (by rcases USize.size_eq with q | q <;> omega)] at b
    have e : min (min i s.length + n) s.length = min (i + n) s.length := by omega
    rwa [e] at b⟩
  else placeOf s (i + n)

/-- Where the code point `i` begins. -/
def offsetP (s : String) (i : Nat) : BaseIO USize := do if hasEsc s then return (forthP s 0 i).toUSize else return (← offsetOf s i).1
def strAt (s : String) (i : Nat) : BaseIO Char := return String.Pos.Raw.get s ⟨(← offsetOf s i).1.toNat⟩

/-- The characters from `lo` to `hi`, both at most the length. -/
def strCut (s : String) (lo hi : Nat) : BaseIO { r : String // Ref.Fits s → hi ≤ s.length → r = Ref.part s lo hi } := do
  if h : lo ≥ hi then return ⟨"", fun _ _ => by rw [Ref.part, List.drop_of_length_le (by rw [List.length_take]; omega)]⟩ else
  let a ← offsetOf s lo
  let b ← offsetPast s lo a (hi - lo)
  return ⟨textCut s a.1 b.1 (hi - lo).toUSize, fun f l => by
    have x := a.2 f; have y := b.2 f
    have ex : min lo s.length = lo := by omega
    have ey : min (lo + (hi - lo)) s.length = hi := by omega
    generalize a.1 = a at *; generalize b.1 = b at *
    rw [ex] at x; rw [ey] at y
    exact textCut_eq x y (by omega) (Ref.toNat_toUSize (by have := Ref.length_le s; have := f.lt; omega))⟩
@[inline] def strPart (s : String) (lo hi : Nat) : BaseIO String := return (← strCut s lo hi).1
def strSlice (s : String) (sp : Int × Int × Nat) : BaseIO String := do
  let (st, step, n) := sp
  if n == 0 then return ""
  if step == 1 && n == s.length then return s
  if step == 1 then return ← strPart s st.toNat (st.toNat + n)
  -- only what lies between the first and the last one
  let last := st + step * (n - 1 : Nat)
  let low := min st last
  let high := (max st last).toNat + 1
  let s ← if low == 0 && (high == s.length || s.utf8ByteSize < 64) then pure s else strPart s low.toNat high
  let st := st - low
  return if isAsciiS s then latin1 (pickBytes s.toUTF8 st step n)
    else (pick (s.foldl (·.push ·) (Array.mkEmpty s.length)) (st, step, n)).foldl String.push ""

/-- `strSlice` as a value: a part of a text without a mark has none. -/
def Text.slice (t : Text) (sp : Int × Int × Nat) : BaseIO Value := do
  let (st, step, n) := sp
  if step == 1 && n != 0 then
    if n == t.1.length then return .text t  -- one form: the same text
    let r ← strCut t.1 st.toNat (st.toNat + n)
    if h : Ref.Fits t.1 ∧ st.toNat + n ≤ t.1.length then return .str r.1 (h := by rw [r.2 h.1 h.2]; exact t.2.part _ _)
    return mkText r.1
  return mkText (← strSlice t.1 sp)
/-- Is there room for what `Text.slice` makes of a large text? With a step, of the part from the first to the last that is taken: its text
unless it is the whole, its bytes, those that are taken, and their text; characters one by one if they are not ASCII. -/
@[noinline] def sliceRoom (s : String) (sp : Int × Int × Nat) : M Unit := do
  if sp.2.1 == 1 then sizeOk (min s.utf8ByteSize (4 * sp.2.2))
  else
    let span := sp.2.1.natAbs * (sp.2.2 - 1) + 1
    let part := if span < s.length then min s.utf8ByteSize (4 * span) else 0
    if isAsciiS s then sizeOk (2 * sp.2.2 + span + min part span) else sizeOk ((span + sp.2.2) * 24 + part)
/-- The text of one character. -/
def charV (c : Char) : Value := if h : c = escC then .wide (String.singleton c) else .str (String.singleton c) (h := .one h)

/-- `PyIndex_Check`: runs nothing. -/
def isIndex (v : @& Value) : M Bool := do
  match v.prim with
  | .int _ | .bool _ => return true
  | _ => return (← lookupMro (← typeOfM v) "__index__").isSome

def needIdx (v : @& Value) (what : String) : M Int := do
  match v with
  | .int n => return n
  | _ => match ← index? v with
    | some n =>
      if tooWide n && what != "range" then indexError s!"cannot fit '{← typeName v}' into an index-sized integer"
      return n
    | none =>
      let t ← typeName v
      typeError (what ++ " indices must be integers" ++ (if what == "string" then s!", not '{t}'" else s!" or slices, not {t}"))

/-- `cls[item]` for classes without `__class_getitem__`. -/
initialize aliasHook : Cell (Value → Value → M Value) ← mkCell fun a _ => pure a

/-- Has the class `c`, a subclass of `dict`, the method in C that `dict` has? -/
def sameAsDict (c : Value) (n : Nm) : BaseIO Bool := do
  let .cls c := c | return false
  let .cls d := dictT | return false
  match ← mroStr c n.h n.s with
  | .bi _ _ f => match ← mroStr d n.h n.s with | .bi _ _ g => return f.addr == g.addr | _ => return false
  | _ => return false

def getitem (o i : @& Value) : M Value := do
  match o with
  | .list r => match i with
    | .slice x y z => withSlice x y z fun x y z => do
      let a ← rdList r
      mkList (pick a (← copySpan x y z a.size 8))
    | _ =>
      let n ← needIdx i "list"
      let a ← rdList r
      return a[← normIdx n a.size "list"]!
  | .tuple a => match i with
    | .slice x y z => do
      let sp ← copySpan x y z a.size 8
      return if sp.2.1 == 1 && sp.2.2 == a.size then o else .tuple (pick a sp)
    | _ => return a[← normIdx (← needIdx i "tuple") a.size "tuple"]!
  | .dict r => match ← dictGetR r i with
    | some v => return v
    | none => keyError i
  | .wide s =>
    let u := units s
    match i with
    | .slice x y z =>
      let (st, step, n) ← copySpan x y z u.size 1
      if step == 1 && n == u.size then return .wide s
      return mkText ((List.range n).foldl (fun o (k : Nat) => o ++ u[(st + step * (k : Nat)).toNat]!) "")
    | _ => return mkText u[← normIdx (← needIdx i "string") u.size "string"]!
  | .text t => match i with  -- one form: the other is above
    | .slice x y z => do
      let sp ← copySpan x y z t.1.length 1
      if t.1.utf8ByteSize > 0x40000 then sliceRoom t.1 sp
      t.slice sp
    | _ => return charV (← strAt t.1 (← normIdx (← needIdx i "string") t.1.length "string"))
  | .bytes b => match i with
    | .slice x y z => return .bytes (bytesPart b (← copySpan x y z b.size 1))
    | _ => return .int (b.get! (← normIdx (← needIdx i "byte") b.size "")).toNat
  | .bytearray r => match i with
    | .slice x y z => withSlice x y z fun x y z => do
      let b ← (r.ref ByteArray).get
      let sp ← copySpan x y z b.size 1
      return .bytearray (← mkU (← if sp.2.1 == 1 && sp.2.2 == b.size then cellBytes r else pure (bytesPart b sp)))
    | _ =>
      let n ← needIdx i "bytearray"
      let b ← (r.ref ByteArray).get
      return .int (b.get! (← normIdx n b.size "bytearray")).toNat
  | .mview r => (← viewGet.get) r i
  | .range a b s =>
    let n := rangeLen a b s
    match i with
    | .slice x y z =>
      let (st, stop, step) ← sliceEnds x y z n
      return .range (a + s * st) (a + s * stop) (s * step)
    | _ => return .int (a + s * (← normIdx (← needIdx i "range") n "range object"))
  | .mproxy v => getitem v i
  | .cls r =>
    if let some g ← special o "__getitem__" then return ← call g #[o, i]
    if isCls o typeT then return ← (← aliasHook.get) o i
    match ← tryAttr o "__class_getitem__" with
    | some .none | none => typeError s!"type '{← tpName o}' is not subscriptable"
    | some f => call f #[i]
  | .obj c _ (.dict r) =>
    if ← sameAsDict c "__getitem__" then
      if let some v ← dictGetR r i then return v
      match ← special o "__missing__" with
      | some f => call f #[o, i]
      | none => keyError i
    else general
  | _ => general
partial_fixpoint
where
  general : M Value := do
    match ← special o "__getitem__" with
    | some f => call f #[o, i]
    | none => typeError s!"'{← typeName o}' object is not subscriptable"

/-- `a` with `xs` at `at_`, `at_ + step`… A loop of its own: a `for` over any type is run by closures, one within the other. -/
partial def putSpan {α : Type} (a : Array α) (at_ step : Int) (xs : @& Array α) (i : Nat := 0) : Array α :=
  if h : i < xs.size then putSpan (a.set! at_.toNat xs[i]) (at_ + step) step xs (i + 1) else a
/-- `putSpan` for bytes. -/
partial def putBytes (a : ByteArray) (at_ step : Int) (xs : @& ByteArray) (i : Nat := 0) : ByteArray :=
  if i < xs.size then putBytes (a.set! at_.toNat (xs.get! i)) (at_ + step) step xs (i + 1) else a
def spanFits (size n : Nat) (what := "sequence") : M Unit := do
  if size != n then valueError s!"attempt to assign {what} of size {size} to extended slice of size {n}"
/-- Replace the span of a slice. -/
def spliceArr {α : Type} (a : Array α) (sp : Int × Int × Nat) (xs : Array α) : M (Array α) := do
  let (s, st, n) := sp
  if st == 1 then return arrSplice a s.toNat (s.toNat + n) xs
  spanFits xs.size n
  return putSpan a s st xs

/-- `a` without the elements of a span. -/
def dropSpan {α : Type} (a : Array α) (sp : Int × Int × Nat) : Array α :=
  let (s, st, n) := sp
  if n == 0 then a else
  if st == 1 then a.extract 0 s.toNat ++ a.extract (s.toNat + n) a.size else
  let first := if st > 0 then s.toNat else (s + st * (n - 1 : Nat)).toNat
  go st.natAbs first (first + st.natAbs * (n - 1)) 0 (Array.mkEmpty (a.size - n))
where
  /-- Without those from `first` to `last`, one in `step`. -/
  go (step first last i : Nat) (out : Array α) : Array α :=
    if h : i < a.size then
      go step first last (i + 1) (if first ≤ i && i ≤ last && (i - first) % step == 0 then out else out.push a[i])
    else out

/-- The items of a span that is about to be replaced. They are held until this is done: CPython releases them afterwards. -/
def removed (a : Array Value) (sp : Int × Int × Nat) : Array Value :=
  let (s, st, n) := sp
  if st == 1 then a.extract s.toNat (s.toNat + n) else (Array.range n).map fun (i : Nat) => a[(s + st * (i : Int)).toNat]!
/-- From the last to the first, but from the first to the last when the step is not 1. -/
@[noinline] def dropRemoved (old : Array Value) (step : Int) : BaseIO Unit := if step == 1 then releaseVals old.reverse else releaseVals old

def byteOf (v : Value) : M UInt8 := do
  let n ← index v
  if n < 0 || n > 255 then valueError "byte must be in range(0, 256)"
  return n.toNat.toUInt8

def setitem (o : @& Value) (i v : Value) : M Unit := do
  match o with
  | .list r => match i with
    | .slice x y z =>
      let (x, y, z) ← sliceNums x y z
      -- a list put into itself is copied, not asked
      let own := match v with | .obj _ _ (.list q) => q.addr == r.addr | _ => false
      let xs ← if own then rdList r else fastOr v (return "must assign iterable to extended slice")
      let (s, st, n) ← sliceSpan x y z (← rdList r).size
      if n == 0 && xs.isEmpty then return
      if st != 1 then spanFits xs.size n
      let old := removed (← rdList r) (s, st, n)
      if st == 1 then (r.ref (Array Value)).modify fun a => arrSplice a s.toNat (s.toNat + n) xs
      else (r.ref (Array Value)).modify (putSpan · s st xs)
      dropRemoved old st
    | _ =>
      let k ← normIdx (← needIdx i "list") (← rdList r).size "list assignment"
      let old ← if ← orderly then pure ((← rdList r)[k]?.getD .unbound) else pure .unbound
      (r.ref (Array Value)).modify (·.set! k v)
      letEnd old
  | .dict r => dictSetR r i v
  | .bytearray r => match i with
    | .slice x y z =>
      let (x, y, z) ← sliceNums x y z
      -- numbers are refused, arrays of numpy too (`PyNumber_Check`)
      let number ← match v.prim with
        | .int _ | .bool _ | .float _ | .complex .. | .str _ | .wide _ => pure true
        | .bytes _ | .bytearray _ | .mview _ | .list _ | .tuple _ => pure false
        | _ => pure ((← special v "__index__").isSome || (← special v "__int__").isSome || (← special v "__float__").isSome)
      if number then typeError "can assign only bytes, buffers, or iterables of ints in range(0, 256)"
      let xs ← match ← bytesAny? v with
        | some b => pure b
        | none => pure ⟨← (← drain (← iterOr v (return s!"cannot convert '{← typeName v}' object to bytearray"))).mapM byteOf⟩
      let sp ← sliceSpan x y z (← (r.ref ByteArray).get).size
      if sp.2.1 == 1 then
        if xs.size != sp.2.2 then noExports r
        return ← (r.ref ByteArray).modify fun a => bytesSplice a sp.1.toNat (sp.1.toNat + sp.2.2) xs
      if xs.size == 0 then
        if sp.2.2 > 0 then noExports r
        (r.ref ByteArray).modify fun a => ⟨dropSpan a.data sp⟩
        return
      spanFits xs.size sp.2.2 "bytes"
      (r.ref ByteArray).modify (putBytes · sp.1 sp.2.1 xs)
    | _ =>
      let n ← needIdx i "bytearray"
      let b ← byteOf v
      let k ← normIdx n (← (r.ref ByteArray).get).size "bytearray"
      (r.ref ByteArray).modify (·.set! k b)
  | .mview r => (← viewSet.get) r i v
  | .obj c _ (.dict r) => if ← sameAsDict c "__setitem__" then dictSetR r i v else general
  | _ => general
where general : M Unit := do
  match ← special o "__setitem__" with
  | some f => discard <| call f #[o, i, v]; held i; held v
  -- a class with one of the two has a slot for both
  | none => if (← special o "__delitem__").isSome then attrError "__setitem__" else typeError s!"'{← typeName o}' object does not support item assignment"

def delitem (o i : @& Value) : M Unit := do
  match o with
  | .list r =>
    match i with
    | .slice x y z =>
      let (x, y, z) ← sliceNums x y z
      let (s, st, n) ← sliceSpan x y z (← rdList r).size
      if n == 0 then return
      let old := removed (← rdList r) (if st < 0 then (s + st * (n - 1 : Int), -st, n) else (s, st, n))
      if st == 1 then (r.ref (Array Value)).modify fun a => arrSplice a s.toNat (s.toNat + n) #[]
      else
        (r.ref (Array Value)).set (dropSpan (← rdList r) (s, st, n))
      dropRemoved old st
    | _ =>
      let k ← normIdx (← needIdx i "list") (← rdList r).size "list assignment"
      let old ← if ← orderly then pure ((← rdList r)[k]?.getD .unbound) else pure .unbound
      (r.ref (Array Value)).modify fun a => if k + 1 == a.size then a.pop else arrErase a k
      letEnd old
  | .dict r => match ← dictDel r i with
    | some v => letEnd v
    | none => keyError i
  | .bytearray r =>
    let sp ← match i with
      | .slice x y z => do
        let (x, y, z) ← sliceNums x y z
        sliceSpan x y z (← (r.ref ByteArray).get).size
      | _ => return ← do
        let k ← normIdx (← needIdx i "bytearray") (← (r.ref ByteArray).get).size "bytearray"
        noExports r
        (r.ref ByteArray).modify fun a => bytesSplice a k (k + 1) .empty
    if sp.2.2 > 0 then noExports r
    if sp.2.1 == 1 then (r.ref ByteArray).modify fun a => bytesSplice a sp.1.toNat (sp.1.toNat + sp.2.2) .empty
    else (r.ref ByteArray).set ⟨dropSpan (← (r.ref ByteArray).get).data sp⟩
  | _ => match ← special o "__delitem__" with
    | some f => discard <| call f #[o, i]
    | none =>
      if (← special o "__setitem__").isSome then attrError "__delitem__"
      -- `PySequence_DelItem` for an integer, if there are methods of sequences, which every class of the program has
      let c ← typeOfM o
      let seq ← match c with
        | .cls r => if !(← rdCls r).builtin then pure true else (#["__len__", "__contains__", "__getitem__"] : Array Nm).anyM fun n => return (← lookupMro c n).isSome
        | _ => pure true
      typeError s!"'{← typeName o}' object {if seq && (← isIndex i) then "doesn't" else "does not"} support item deletion"

@[extern c inline "({ \n%:ifdef __APPLE__\nextern size_t lp_memmem(size_t, size_t, size_t, size_t);\n%:define LP_MEMMEM(a, b, c, d) ((void*)lp_memmem((size_t)(a), b, (size_t)(c), d))\n%:else\nextern void* memmem(const void*, size_t, const void*, size_t);\n%:define LP_MEMMEM memmem\n%:endif\n uint8_t* a_ = lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#1), i_ = #3; void* r_ = i_ > n_ ? 0 : LP_MEMMEM(a_ + i_, n_ - i_, lean_sarray_cptr(#2), lean_sarray_size(#2)); r_ ? (size_t)((uint8_t*)r_ - a_) : (size_t)-1; })"]
private opaque memmem (s p : @& ByteArray) (i : USize) : USize
/-- Byte offset of the first occurrence of `p` in `s` at or after offset `i`, in linear time. -/
def findBytes (s p : ByteArray) (i : Nat) : Option Nat :=
  if i + p.size > s.size then none else
  let r := memmem s p i.toUSize
  if r == (0 : USize) - 1 then none else some r.toNat
-- The same question for two texts, without a copy of either: `x in t` had no other need of memory. The type says that the answer is that of `findBytes`; that it is one more search
-- with `memmem`, in the same bytes, is what is trusted (`LeanPythonTest/Texts.lean` compares it with the definition with lists). Lean has no search in a `String` but one character
-- at a time; and to refuse a copy that has no room would give `x in t` an error that its theorem (`contains_text`) and CPython do not have.
@[extern c inline "(uint8_t)({ \n%:ifdef __APPLE__\nextern size_t lp_memmem(size_t, size_t, size_t, size_t);\n%:define LP_MEMMEM(a, b, c, d) ((void*)lp_memmem((size_t)(a), b, (size_t)(c), d))\n%:else\nextern void* memmem(const void*, size_t, const void*, size_t);\n%:define LP_MEMMEM memmem\n%:endif\n LP_MEMMEM(lean_string_cstr(#1), lean_string_size(#1) - 1, lean_string_cstr(#2), lean_string_size(#2) - 1) != 0; })"]
private opaque hasTextPrim (s p : @& String) : { r : Bool // r = (findBytes s.toUTF8 p.toUTF8 0).isSome } := ⟨_, rfl⟩
/-- Is `p` in `s`? -/
@[noinline] def hasText (s p : @& String) : Bool := (hasTextPrim s p).1
theorem hasText_eq (s p : String) : hasText s p = (findBytes s.toUTF8 p.toUTF8 0).isSome := (hasTextPrim s p).2

/-- Place of `p` in `s`, from `i` on. -/
def findPoints (s p : Array Nat) (i : Nat) : Option Nat :=
  (List.range (s.size + 1 - p.size - i)).findSome? fun k => if (List.range p.size).all fun j => s[i + k + j]? == p[j]? then some (i + k) else none
/-- What `==` says of two values of the simplest types, `none` when it is not seen at once. -/
@[inline] def seenEq (a b : @& Value) : Option Bool :=
  match keyEqFast a b with
  | some r => some r
  | none => match a, b with
    | .none, .int _ | .none, .str _ | .none, .wide _ | .int _, .none | .str _, .none | .wide _, .none => some false
    | _, _ => none
/-- Twice the place of the first item from `i` on that is equal to `x`, plus 1 when its class must be asked; else `nowhere`. -/
partial def scanEq (a : @& Array Value) (x : @& Value) (i : USize) : USize :=
  if h : i < a.usize then
    have h : i.toNat < a.size := by
      simp [Array.usize, USize.lt_iff_toNat_lt] at h
      exact Nat.lt_of_lt_of_le h (Nat.mod_le _ _)
    match seenEq (a.uget i h) x with
    | some true => i <<< 1
    | some false => scanEq a x (i + 1)
    | none => (i <<< 1) ||| 1
  else nowhere
where nowhere : USize := 0 - 1
/-- The array has the reference to the item: nothing here takes one more, as programs that count them would see. -/
@[noinline] private def itemEq (a : @& Array Value) (x : @& Value) (i : Nat) : M Bool := do if h : i < a.size then eqv a[i] x else return false
/-- Place of the first item of a list from `i` on that is equal to `x`. The list is read again after each `__eq__`, which may change it. -/
partial def listFind (r : @& U) (x : @& Value) (i : Nat) : M (Option Nat) := do
  let a ← rdList r
  let n := scanEq a x i.toUSize
  if n == scanEq.nowhere then return none
  let i := (n >>> 1).toNat
  if n &&& 1 == 0 then return some i
  if ← itemEq a x i then return some i
  listFind r x (i + 1)

def contains (o x : @& Value) : M Bool := do
  match o with
  | .mproxy v => contains v x
  | .list r => return (← listFind r x 0).isSome
  | .tuple a => do
    for y in a do if ← eqv y x then return true
    return false
  | .dict r | .dview 0 r | .dview 4 r => return (← dictGetR r x).isSome
  | .dview 2 r | .dview 6 r => match x.prim with
    | .tuple #[k, v] => match ← dictGetR r k with
      | some w => eqv w v
      | none => return false
    | _ => return false
  | .set r | .fset r =>
    -- text and numbers at once: no `__hash__`, seldom an `__eq__`
    if x matches .str _ | .int _ then  -- one form: the other goes the general way
      let n := (← rdSet r).quick (match x with | .str s => hashStr s | .int n => hashInt n | _ => 0) x  -- one form: the other goes the general way
      if n != 0 then return n &&& 1 == 0
    return (← setFindIn (r.ref PSet) x).1
  | .dview _ _ | .mview _ => iterHas
  | .str s => match x.prim with  -- one form: the other is below
    | .str p => return hasText s p
    | .wide _ => return false
    | _ => typeError s!"'in <string>' requires string as left operand, not {← typeName x}"
  | .wide s => match x.prim with
    | .str p | .wide p => return (findPoints (points s) (points p) 0).isSome
    | _ => typeError s!"'in <string>' requires string as left operand, not {← typeName x}"
  | .range a b s => match x.prim with
    | .int n =>
      if x matches .obj .. then return ← iterHas
      return (if s > 0 then a ≤ n && n < b else b < n && n ≤ a) && (n - a) % s == 0
    | _ => iterHas
  | .bytes _ | .bytearray _ =>
    let whole : M ByteArray := return (← bytesOf? o).getD .empty
    -- a number first, as `PyNumber_AsSsize_t`, whose errors do not count
    let n ← match x with
      | .bytes _ | .bytearray _ => pure none
      | .int n => pure (some n)
      | _ => try index? x catch _ => pure none
    match n with
    | some n =>
      if n < 0 || n > 255 then valueError "byte must be in range(0, 256)"
      return hasByteB (← whole) n.toNat.toUInt8
    | none => match ← bytesOf? x with
      | some p => return (findBytes (← whole) p 0).isSome
      | none => typeError s!"a bytes-like object is required, not '{← typeName x}'"
  | _ =>
    if let .obj _ _ (.owned g _) := o then if ← g.hasBlock then
      if let some r ← (← nativeHas.get) o x then return r
    match ← special o "__contains__" with
    | some f => truthy (← call f #[o, x])
    | none => if ← isNoneSlot o "__contains__" then typeError s!"'{← typeName o}' object is not a container" else iterHas
partial_fixpoint
where
  iterHas : M Bool := do
    let it ← iterOr o (return s!"argument of type '{← typeName o}' is not iterable")
    repeat do
      let some y ← next? it | return false
      if ← eqv y x then return true
    return false

/-- The comparison of two values that are integers or bools: apart, so that `compareOp` stays short for two integers. -/
@[noinline] def numCmp (op : CmpOp) (a b : @& Value) : Value := .bool (ordBool op (intOf a < intOf b) (intOf a == intOf b))
/-- One link of a comparison chain. -/
def compareOp (op : CmpOp) (a b : @& Value) : M Value := do
  match op with
  | .is_ => return .bool ((← a.is b))
  | .isNot => return .bool !((← a.is b))
  | .in_ => return .bool (← contains b a)
  | .notIn => return .bool !(← contains b a)
  | _ => match a, b with
    | .int x, .int y => return .bool (ordBool op (x < y) (x == y))
    -- a bool is 1 or 0; here for the same reason as the texts below
    | .bool _, .int _ | .int _, .bool _ | .bool _, .bool _ => return numCmp op a b
    -- `==` and `!=` of two texts, as `primCmp` answers: here, because `richcmp` is `partial` and has no equation (`KernelText.lean`)
    | .str x, .str y | .str x, .wide y | .wide x, .str y | .wide x, .wide y => match op with
      | .eq => return .bool (x == y)
      | .notEq => return .bool (x != y)
      | _ => richcmp op a b
    | _, _ => richcmp op a b

-- ============================================================
-- Type tests
-- ============================================================

/-- `__bases__` of an object standing for a class. -/
def basesOf? (v : Value) : M (Option (Array Value)) := do
  match ← tryAttr v "__bases__" with | some (.tuple bs) => return some bs | _ => return none
/-- Search among objects that describe classes through `__bases__`. -/
partial def abstractSub (a c : Value) : M Bool := do
  if (← a.is c) then return true
  match ← basesOf? a with
  | some #[b] => abstractSub b c
  | some bs => if bs.isEmpty then return false else recurse " in __issubclass__" (bs.anyM (abstractSub · c))
  | none => return false
/-- Without looking for `__subclasscheck__`. -/
def plainSubclass (a c : Value) : M Bool := do
  match a, c with
  | .cls _, .cls _ => isSubclassRaw a c
  | _, _ =>
    if (← basesOf? a).isNone then typeError "issubclass() arg 1 must be a class"
    if (← basesOf? c).isNone then typeError "issubclass() arg 2 must be a class, a tuple of classes, or a union"
    abstractSub a c

/-- `_Py_union_args`: the classes of `X | Y` (set by `Lib/Generic.lean`). -/
initialize unionArgs : Cell (Value → M (Option (Array Value))) ← mkCell fun _ => pure none

/-- The answer of the special method `f` of `c`, which CPython calls as a bound method: `c` is borrowed, so that the caller's reference counts too. -/
private def bound (f : Value) (c x : @& Value) : M Bool := do truthy (← call f #[c, x])

partial def isSubclass (a c : Value) : M Bool := do
  match c with
  | .tuple cs => cs.anyM fun c => if c.prim matches .tuple _ then recurse " in __subclasscheck__" (isSubclass a c) else isSubclass a c
  | .obj _ _ (.tuple cs) => isSubclass a (.tuple cs)
  | _ =>
    match ← special c "__subclasscheck__" with
    | some f => bound f c a
    | none =>
      if let some cs ← (← unionArgs.get) c then
        if !(a matches .cls _) then typeError "issubclass() arg 1 must be a class"
        return ← cs.anyM (isSubclass a)
      plainSubclass a c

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
  -- a tuple of classes, the usual case, costs no count
  | .tuple cs => cs.anyM fun c => if c.prim matches .tuple _ then recurse " in __instancecheck__" (isInstance v c) else isInstance v c
  | .obj _ _ (.tuple cs) => isInstance v (.tuple cs)
  | .cls r =>
    if isCls (typeOf v) c then return true
    if (← rdCls r).mcls matches .unbound then
      if ← isSubclassRaw (← typeOfM v) c then return true
      -- proxies and mocks claim another class through a `__class__` property
      instByClass v c
    else match ← special c "__instancecheck__" with
      | some f => bound f c v
      | none => isSubclassRaw (← typeOfM v) c
  | _ => match ← special c "__instancecheck__" with
    | some f => bound f c v
    | none => do
      if let some cs ← (← unionArgs.get) c then
        return ← cs.anyM (isInstance v)
      if (← basesOf? c).isNone then typeError "isinstance() arg 2 must be a type, a tuple of types, or a union"
      match ← tryAttr v "__class__" with | some k => abstractSub k c | none => return false

/-- `type.__instancecheck__`. -/
partial def typeInstCheck (v c : Value) : M Bool := do
  if ← isSubclassRaw (← typeOfM v) c then return true
  instByClass v c

/-- Stable merge sort with a test that cannot fail. -/
class SortItem (α : Type) extends Inhabited α where
  lt : α → α → Bool

namespace PureSort
variable {α : Type} [SortItem α]
@[specialize] partial def place (out : Array α) (x : α) (k : Nat) : Array α :=
  if k > 0 && SortItem.lt x out[k - 1]! then place out x (k - 1) else if k == out.size then out.push x else out.insertIdx! k x
@[specialize] partial def small (a : @& Array α) (i : Nat) (out : Array α) : Array α :=
  if h : i < a.size then small a (i + 1) (place out a[i] out.size) else out
@[specialize] partial def merge (x y : @& Array α) (i j : Nat) (out : Array α) : Array α :=
  if h : i < x.size then
    if h' : j < y.size then
      if SortItem.lt y[j] x[i] then merge x y i (j + 1) (out.push y[j]) else merge x y (i + 1) j (out.push x[i])
    else merge x y (i + 1) j (out.push x[i])
  else if h' : j < y.size then merge x y i (j + 1) (out.push y[j]) else out
@[specialize] partial def sort (a : Array α) : Array α :=
  if a.size ≤ 8 then small a 0 (Array.mkEmpty a.size) else
  let m := a.size / 2
  let x := sort (a.extract 0 m)
  let y := sort (a.extract m a.size)
  if !SortItem.lt y[0]! x.back! then x ++ y else merge x y 0 0 (Array.mkEmpty a.size)
end PureSort

structure IntItem where
  k : Int
  v : Value
instance : SortItem IntItem := { default := ⟨0, .none⟩, lt := fun a b => a.k < b.k }
structure StrItem where
  k : String
  v : Value
instance : SortItem StrItem := { default := ⟨"", .none⟩, lt := fun a b => a.k < b.k }

@[extern c inline "({ extern void* malloc(size_t); extern void free(void*); struct e_ { int64_t k; size_t i; }; size_t n_ = lean_array_size(#1); lean_object** p_ = lean_array_cptr(#1); lean_object** v_ = lean_array_cptr(#2); lean_object* r_ = lean_box(0); struct e_* a_ = (struct e_*)malloc((2 * n_ + 1) * sizeof(struct e_)); struct e_* b_ = a_ + n_; int t_ = n_ ? lean_obj_tag(p_[0]) : 0, s_ = t_ == 7, ok_ = a_ && (t_ == 4 || t_ == 5 || t_ == 7); for (size_t i_ = 0; ok_ && i_ < n_; i_++) { lean_object* o_ = p_[i_]; int64_t k_ = 0; if (lean_obj_tag(o_) != t_) { ok_ = 0; break; } if (t_ == 4) { lean_object* z_ = lean_ctor_get(o_, 0); if (lean_is_scalar(z_)) k_ = lean_scalar_to_int64(z_); else { int l_ = ((int*)((char*)z_ + 8))[1]; uint64_t h_ = **(uint64_t**)((char*)z_ + 16); if ((l_ != 1 && l_ != -1) || h_ >> 63) { ok_ = 0; break; } k_ = l_ > 0 ? (int64_t)h_ : -(int64_t)h_; } } else if (t_ == 5) { double f_ = lean_ctor_get_float(o_, 0); if (f_ != f_) { ok_ = 0; break; } if (f_ == 0) f_ = 0; __builtin_memcpy(&k_, &f_, 8); if (k_ < 0) k_ = -(k_ & 0x7fffffffffffffffLL); } else { lean_object* z_ = lean_ctor_get(o_, 0); size_t l_ = lean_string_size(z_) - 1; const uint8_t* q_ = (const uint8_t*)lean_string_cstr(z_); uint64_t h_ = 0; if (lean_string_len(z_) != l_ && __builtin_memchr(q_, 0xF4, l_)) { ok_ = 0; break; } if (l_ >= 8) { __builtin_memcpy(&h_, q_, 8); h_ = __builtin_bswap64(h_); } else for (size_t j_ = 0; j_ < 8; j_++) h_ = h_ << 8 | (j_ < l_ ? q_[j_] : 0); k_ = (int64_t)(h_ ^ 0x8000000000000000ULL); } a_[i_].k = k_; a_[i_].i = i_; } if (ok_) { for (size_t l_ = 0; l_ < n_; l_ += 8) { size_t h_ = l_ + 8 < n_ ? l_ + 8 : n_; for (size_t i_ = l_ + 1; i_ < h_; i_++) { struct e_ x_ = a_[i_]; size_t j_ = i_; while (j_ > l_ && (x_.k < a_[j_ - 1].k || (s_ && x_.k == a_[j_ - 1].k && ({ lean_object* u_ = lean_ctor_get(p_[x_.i], 0); lean_object* w_ = lean_ctor_get(p_[a_[j_ - 1].i], 0); size_t c_ = lean_string_size(u_), d_ = lean_string_size(w_); int m_ = c_ <= 8 && d_ <= 8 ? 0 : __builtin_memcmp(lean_string_cstr(u_), lean_string_cstr(w_), c_ < d_ ? c_ : d_); m_ < 0 || (m_ == 0 && c_ < d_); })))) { a_[j_] = a_[j_ - 1]; j_--; } a_[j_] = x_; } } for (size_t g_ = 8; g_ < n_; g_ *= 2) { for (size_t l_ = 0; l_ < n_; l_ += 2 * g_) { size_t i_ = l_, m_ = l_ + g_ < n_ ? l_ + g_ : n_, j_ = m_, h_ = l_ + 2 * g_ < n_ ? l_ + 2 * g_ : n_, k_ = l_; if (m_ == h_ || !(a_[m_].k < a_[m_ - 1].k || (s_ && a_[m_].k == a_[m_ - 1].k && ({ lean_object* u_ = lean_ctor_get(p_[a_[m_].i], 0); lean_object* w_ = lean_ctor_get(p_[a_[m_ - 1].i], 0); size_t c_ = lean_string_size(u_), d_ = lean_string_size(w_); int m_ = c_ <= 8 && d_ <= 8 ? 0 : __builtin_memcmp(lean_string_cstr(u_), lean_string_cstr(w_), c_ < d_ ? c_ : d_); m_ < 0 || (m_ == 0 && c_ < d_); })))) { __builtin_memcpy(b_ + l_, a_ + l_, (h_ - l_) * sizeof(struct e_)); continue; } while (i_ < m_ && j_ < h_) if ((a_[j_].k < a_[i_].k || (s_ && a_[j_].k == a_[i_].k && ({ lean_object* u_ = lean_ctor_get(p_[a_[j_].i], 0); lean_object* w_ = lean_ctor_get(p_[a_[i_].i], 0); size_t c_ = lean_string_size(u_), d_ = lean_string_size(w_); int m_ = c_ <= 8 && d_ <= 8 ? 0 : __builtin_memcmp(lean_string_cstr(u_), lean_string_cstr(w_), c_ < d_ ? c_ : d_); m_ < 0 || (m_ == 0 && c_ < d_); })))) b_[k_++] = a_[j_++]; else b_[k_++] = a_[i_++]; while (i_ < m_) b_[k_++] = a_[i_++]; while (j_ < h_) b_[k_++] = a_[j_++]; } struct e_* y_ = a_; a_ = b_; b_ = y_; } lean_object* o_ = lean_alloc_array(n_, n_); for (size_t i_ = 0; i_ < n_; i_++) { lean_object* x_ = v_[a_[i_].i]; lean_inc(x_); lean_array_cptr(o_)[i_] = x_; } r_ = lean_alloc_ctor(1, 1, 0); lean_ctor_set(r_, 0, o_); } free(a_ < b_ ? a_ : b_); r_; })"]
private opaque sortPrim (keys vals : @& Array Value) : Option (Array Value)
/-- `vals` in the order of `keys`, if these are all integers of 64 bits, all floats (without NaN) or all strings. -/
@[noinline] def sortQuick (keys vals : @& Array Value) : Option (Array Value) := if keys.size == 0 || keys.size != vals.size then none else sortPrim keys vals

/-- `vs` in the order of `ks`, and the exception of a comparison that ended the sort before, if any: `vs` is then in the order of that moment. Keys whose
order is one and that run no code of the program are compared directly, the others as `list.sort` of CPython compares them, in the same order. -/
def sortPairs (ks vs : Array Value) : M (Array Value × Option Value) := do
  if let some r := sortQuick ks vs then return (r, none)
  sizeOk ks.size 96
  if ks.all (· matches .int _) then
    return ((PureSort.sort (ks.zipWith (fun k v => ({ k := match k with | .int n => n | _ => 0, v } : IntItem)) vs)).map (·.v), none)
  if ks.all fun | .str s => !hasSurr s | _ => false then  -- one form: the other goes the general way
    return ((PureSort.sort (ks.zipWith (fun k v => ({ k := match k with | .str s => s | _ => "", v } : StrItem)) vs)).map (·.v), none)  -- one form: the other goes the general way
  -- `unsafe_object_compare`: objects of one class are asked once more after a first `NotImplemented`
  let oneClass := match ks[0]? with
    | some (.obj c ..) => ks.all fun | .obj c' .. => isCls c c' | _ => false
    | _ => false
  let less (i j : Nat) : M UInt8 := do
    let a := ks[i]!
    let b := ks[j]!
    if oneClass then if let some r ← cmpTry .lt a b a b "__lt__" then return if ← truthy r then 1 else 0
    return if ← truthy (← richcmp .lt a b) then 1 else 0
  let failed ← mkCell Value.none
  let (order, ok) ← Timsort.sort ks.size fun i j => do
    match ← (less i j).toBaseIO with
    | .ok r => return r
    | .error e => failed.set e; return 2
  let e ← failed.get
  return (order.map (vs[·]!), if ok then none else some e)

/-- `list.sort`: what `sortPairs` gives; an exception of `key` itself is raised. -/
def sortKeyed (a : Array Value) (key : Value) (reverse : Bool) : M (Array Value × Option Value) := do
  sizeOk a.size 40
  let ks ← if key matches .none then pure a else a.mapM fun x => do memoryLeft; call key #[x]
  if !reverse then return ← sortPairs ks a
  -- reversing before and after keeps equal items in their original order
  let (r, e) ← sortPairs ks.reverse a.reverse
  return (r.reverse, e)

def sortV (a : Array Value) (key : Value) (reverse : Bool) : M (Array Value) := do
  let (r, e) ← sortKeyed a key reverse
  if let some e := e then throw e
  return r

initialize
  getitemHook.set getitem
  eqHook.set eqv
initialize do hashHook.set hashV; clsHash.set hashV
initialize hasHook.set contains

/-- Is this function of a class written in Lean? -/
private def isStock : Value → Bool
  | .bi .. => true
  | _ => false
/-- An attribute whose name `k` is of a class derived from `str`: read it (`x` is `none`), set it, or delete it (`unbound`). Methods of the
program get the object itself, and a dictionary keeps it as a key. When the class gives it another hash than its text has, it is not the name of
what a plain text names. `plain`: the methods of `object`, whatever the class has. -/
def attrByKey (o k : Value) (s : String) (x : Option Value) (plain : Bool := false) : M (Option Value) := do
  let c ← typeOfM o
  let own := (← hashV k) != hashStr s
  let ofClasses (c : Value) : M (Option Value) := do
    let .cls r := c | return none
    for m in (← rdCls r).mro do if let .cls m := m then if let some v ← dictGetR (← rdCls m).ns k then return some v
    return none
  let stored : M (Option Value) := do match ← dictOf? o with | some d => dictGetR d k | none => return none
  match x with
  | none =>
    let get : M (Option Value) := do
      if !plain then if let some f ← lookupMro c "__getattribute__" then if !isStock f then return some (← call (← bind f o c) #[k])
      if !own then return ← if plain then plainAttr o s else objAttr o s
      let ca ← ofClasses c
      if let some a := ca then if ← isDataDescr a then return some (← bind a o c)
      if let .cls r := o then
        if plain then
          if !(← dictAside r) then if let some v ← dictGetR (← rdCls r).ns k then return some v
        else if let some a ← ofClasses o then
          return some (← match a with
            | .obj ac _ _ => do match ← wrapped a o with
              | .unbound => match ← lookupMro ac "__get__" with | some g => call g #[a, .none, o] | none => pure a
              | x => pure x
            | _ => pure a)
      else if let some v ← stored then return some v
      match ca with | some a => return some (← bind a o c) | none => return none
    -- what the program adds for names that are not found
    let last ← if plain then pure none else match o with
      | .module r => pure ((← rdDict r).getStr? "__getattr__")
      | _ => match ← lookupMro c "__getattr__" with | some f => some <$> bind f o c | none => pure none
    match last with
    | none => if own || !(← lookupMro c "__getattribute__").all isStock then get else getattr? o s
    | some f =>
      let r ← try get catch e => if ← isExc e "AttributeError" then pure none else throw e
      match r with | some v => return some v | none => return some (← call f #[k])
  | some v =>
    let del := v matches .unbound
    let f ← lookupMro c (if del then "__delattr__" else "__setattr__")
    if !plain then if let some f := f then if !isStock f then
      discard <| call (← bind f o c) (if del then #[k] else #[k, v])
      return none
    -- a class makes a plain text of the name
    if o matches .cls _ then setattr o s v; return none
    let a ← if own then ofClasses c else lookupMro c s
    let hidden ← match a with | some a => isDataDescr a | none => pure false
    if own && hidden then raise "NotImplementedError" s!"a descriptor under a key of class '{← typeName k}' cannot be set"
    match ← if hidden || (del && !own) then pure none else dictOf? o with
    | some d =>
      if !del then dictSetR d k v
      else if (← dictDel d k).isNone then noAttr o s
    | none => if own then noAttr o s else if plain then (if del then objDelattr o s else objSetattr o s v) else setattr o s v
    return none

end LeanPython.VM
