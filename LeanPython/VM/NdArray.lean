/- Native loops behind the `numpy` module: fixed-width integer scalars and element-wise work on flat buffers.
Each takes only what it computes exactly as NumPy does; everything else is for the general code, in `numpy/__init__.py`. -/
import LeanPython.VM.Ops
set_option autoImplicit false

namespace LeanPython.VM.NdArray

inductive Op where
  | add | sub | mul | floordiv | mod | and | or | xor | lshift | rshift

def op? : String → Option Op
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "floordiv" => some .floordiv | "mod" => some .mod
  | "and" => some .and | "or" => some .or | "xor" => some .xor | "lshift" => some .lshift | "rshift" => some .rshift
  | _ => none

/-- The integer that the low `bits` bits of a word are, in two's complement or unsigned. -/
@[inline] def narrow (bits : Nat) (signed : Bool) (x : Int64) : Int :=
  if signed then
    if bits == 64 then x.toInt else
      let k := Int64.ofNat (64 - bits)
      ((x <<< k) >>> k).toInt
  else if bits == 64 then Int.ofNat x.toUInt64.toNat
  else Int.ofNat (x.toUInt64 &&& (((1 : UInt64) <<< UInt64.ofNat bits) - 1)).toNat

/-- Is `n` a value of the type? -/
@[inline] def fits (bits : Nat) (signed : Bool) (n : Int) : Bool := narrow bits signed n.toInt64 == n

/-- An operation on two values of a type of at most 64 bits, with NumPy's results: they wrap around, division by zero gives 0, and shifts by a
number of bits that the type does not have leave nothing but the sign. -/
@[inline] def arith (op : Op) (bits : Nat) (signed : Bool) (a b : Int) : Int :=
  let x := a.toInt64
  let y := b.toInt64
  match op with
  | .add => narrow bits signed (x + y)
  | .sub => narrow bits signed (x - y)
  | .mul => narrow bits signed (x * y)
  | .and => narrow bits signed (x &&& y)
  | .or => narrow bits signed (x ||| y)
  | .xor => narrow bits signed (x ^^^ y)
  | .floordiv =>
    if b == 0 then 0 else if signed then
      let q := x / y
      let r := x % y
      narrow bits signed (if r != 0 && decide (r < 0) != decide (y < 0) then q - 1 else q)
    else Int.ofNat (x.toUInt64 / y.toUInt64).toNat
  | .mod =>
    if b == 0 then 0 else if signed then
      let r := x % y
      narrow bits signed (if r != 0 && decide (r < 0) != decide (y < 0) then r + y else r)
    else Int.ofNat (x.toUInt64 % y.toUInt64).toNat
  | .lshift => if b < 0 || b ≥ bits then 0 else narrow bits signed (x <<< y)
  | .rshift =>
    if b < 0 || b ≥ bits then (if a < 0 then -1 else 0)
    else if signed then (x >>> y).toInt else Int.ofNat (x.toUInt64 >>> y.toUInt64).toNat

@[inline] def isInt (v : Value) : Bool := v matches .int _

/-- An integer scalar of NumPy type `c`. -/
@[inline] def scalar (c : Value) (n : Int) : BaseIO Value := return .obj c (← mkU Dict.empty) (.int n)

/-- Width of an integer type, negative for unsigned ones. -/
@[inline] def bits? (t : Value) : BaseIO (Option Int) := do
  match ← lookupMro t "_bits" with | some (.int n) => return some n | _ => return none

def method (name : String) (f : Fn) : M Value := return .bi name 1 (← mkU ({ owner := objectT, fn := f } : NFn))

/-- The value of `v` as an operand next to type `t`, when it does not change the type of the result: a Python integer in its range, a bool, or a
scalar of the same type. -/
@[inline] def operand? (t : Value) (bits : Nat) (signed : Bool) (v : Value) : Option Int :=
  match v with
  | .int y => if fits bits signed y then some y else none
  | .bool b => some (if b then 1 else 0)
  | .obj c _ (.int y) => if isCls c t then some y else none
  | _ => none

/-- `scalar_op(general, name, bits, signed, reflected)`: an arithmetic method for a scalar type. -/
def scalarOp (a : Array Value) : M Value := do
  let general := a[0]!
  let .str n := a[1]! | typeError "name expected"
  let some op := op? n | valueError s!"unknown operation {n}"
  let bits := (intOf a[2]!).toNat
  let signed := a[3]! matches .bool true
  let refl := a[4]! matches .bool true
  method n fun a kw => do
    if a.size == 2 && kw.isEmpty then
      if let .obj c _ (.int x) := a[0]! then
        if let some y := operand? c bits signed a[1]! then
          return ← scalar c (if refl then arith op bits signed y x else arith op bits signed x y)
    callKw general a kw

/-- `scalar_cmp(name)`: a comparison of an integer scalar, with an integer or, as floats, with a float. -/
def scalarCmp (a : Array Value) : M Value := do
  let .str n := a[0]! | typeError "name expected"
  let some (f, g) := cmp? n | valueError s!"unknown comparison {n}"
  method s!"__{n}__" fun a _ => do
    if h : a.size = 2 then
      if let .int x := a[0].prim then
        match a[1].prim with
        | .int y => return .bool (f x y)
        | .bool b => return .bool (f x (if b then 1 else 0))
        | .float y => return .bool (g (intToFloat x) y)
        | _ => return .notImpl
    typeError s!"__{n}__() takes an integer scalar and another operand"
where
  cmp? : String → Option ((Int → Int → Bool) × (Float → Float → Bool))
    | "eq" => some ((· == ·), (· == ·))
    | "ne" => some ((· != ·), (· != ·))
    | "lt" => some (fun x y => x < y, fun x y => x < y)
    | "le" => some (fun x y => x ≤ y, fun x y => x ≤ y)
    | "gt" => some (fun x y => x > y, fun x y => x > y)
    | "ge" => some (fun x y => x ≥ y, fun x y => x ≥ y)
    | _ => none

/-- Flat position of an all-integer index, or `none` when the general code has to deal with it. -/
def flat? (shape : Array Value) (key : Value) : Option Nat :=
  let dim (i : Nat) := (intOf shape[i]!).toNat
  let at? (v : Value) (n : Nat) : Option Nat :=
    let k? := match v with | .int k | .obj _ _ (.int k) => some k | _ => none
    match k? with
    | some k =>
      let k := if k < 0 then k + n else k
      if 0 ≤ k && k < n then some k.toNat else none
    | none => none
  match key with
  | .tuple ks =>
    if ks.size != shape.size then none else
      ks.size.fold (init := some 0) fun i h acc => do return (← acc) * dim i + (← at? ks[i] (dim i))
  | _ => if shape.size == 1 then at? key (dim 0) else none

/-- An instance of `ndarray`. The class has `__slots__`: its values are in the order of their names, `_d`, `_ix`, `dtype`, `shape`. -/
structure Arr where
  buf : U
  ix : Value
  type : Value
  shape : Array Value

/-- What does not look like an instance of `ndarray` is left to the general code. -/
@[inline] def arr? (o : Value) : BaseIO (Option Arr) := do
  let .obj _ attrs _ := o | return none
  let #[.list buf, ix, type, .tuple shape] := (← rdDict attrs).slots | return none
  return some { buf, ix, type, shape }

@[inline] def mkArr (cls : Value) (a : Arr) : BaseIO Value := do
  let attrs ← newAttrs
  modDict attrs ({ · with slots := #[.list a.buf, a.ix, a.type, .tuple a.shape] })
  return .obj cls attrs .unbound

/-- The elements in their order, `none` when some are not integers. -/
def elems? (a : Arr) : BaseIO (Option (Array Value)) := do
  let d ← rdList a.buf
  match a.ix with
  | .none => return if d.all isInt then some d else none
  | .list r =>
    let ix ← rdList r
    if ix.all fun i => match i with | .int i => 0 ≤ i && i < d.size && isInt d[i.toNat]! | _ => false then
      return some (ix.map fun i => d[(intOf i).toNat]!)
    return none
  | _ => return none

/-- Buffer and position of the element that `key` names, with the element type. -/
@[inline] def element? (o key : Value) : M (Option (U × Nat × Value)) := do
  let some a ← arr? o | return none
  let some p := flat? a.shape key | return none
  match a.ix with
  | .none => return some (a.buf, p, a.type)
  | .list r => match (← rdList r)[p]? with
    | some (.int i) => return some (a.buf, i.toNat, a.type)
    | _ => return none
  | _ => return none

def sameShape (a b : Array Value) : Bool := a.size == b.size && a.size.all fun i h => intOf a[i] == intOf b[i]!

/-- `getitem(general)` and `setitem(general)`: the subscript methods, handling single integer elements here. -/
def getitemM (a : Array Value) : M Value := do
  let general := a[0]!
  method "__getitem__" fun a kw => do
    if a.size == 2 then
      if let some (buf, i, t) ← element? a[0]! a[1]! then
        if let some (.int n) := (← rdList buf)[i]? then
          if (← bits? t).isSome then return ← scalar t n
      -- a part of a vector: a view, by its positions in the buffer
      if let .slice x y z := a[1]! then if let some v ← arr? a[0]! then if let #[.int n] := v.shape then
        let span ← sliceSpan x y z n.toNat
        let ix ← match v.ix with
          | .list r => pure (pick (← rdList r) span)
          | _ => pure (pick ((Array.range n.toNat).map fun (i : Nat) => Value.int (Int.ofNat i)) span)
        return ← mkArr (typeOf a[0]!) { v with ix := ← mkList ix, shape := #[.int ix.size] }
    callKw general a kw

def setitemM (a : Array Value) : M Value := do
  let general := a[0]!
  method "__setitem__" fun a kw => do
    if a.size == 3 then
      if let some (buf, i, t) ← element? a[0]! a[1]! then if let some bits ← bits? t then
        let n? ← match a[2]! with
          | .obj c _ (.int n) => do
            -- a NumPy scalar of another type is cut down to this one, a Python integer has to fit
            if (← bits? c).isSome then pure (some (narrow bits.natAbs (bits > 0) n.toInt64)) else pure none
          | v => pure (operand? t bits.natAbs (bits > 0) v)
        if let some n := n? then
          if i < (← rdList buf).size then
            (buf.ref (Array Value)).modify (·.set! i (.int n))
            return .none
      -- `a[:] = b`, of the same type and shape
      if let .slice .none .none .none := a[1]! then if let some v ← arr? a[0]! then if let some w ← arr? a[2]! then
        if v.ix matches .none && w.ix matches .none && (← v.type.is w.type) && sameShape v.shape w.shape then
          (v.buf.ref (Array Value)).set (← rdList w.buf)
          return .none
    callKw general a kw

@[specialize] def loop (op : Op) (bits : Nat) (signed : Bool) (f g : Nat → Int) (n : Nat) : Array Value := Id.run do
  let mut out := Array.mkEmpty n
  for i in [0:n] do out := out.push (.int (arith op bits signed (f i) (g i)))
  return out

/-- `vector(name, bits, a, b)`: element-wise operation on two lists of integers of the type, or a list and one integer.
`bits` is negative for unsigned types. -/
def vector (a : Array Value) : M Value := do
  let .str n := a[0]! | typeError "name expected"
  let some op := op? n | valueError s!"unknown operation {n}"
  let bits := (intOf a[1]!).natAbs
  let signed := intOf a[1]! > 0
  let ok (v : Value) : Bool := match v with | .int n => fits bits signed n | _ => false
  match a[2]!, a[3]! with
  | .list x, .list y => do
    let x ← rdList x
    let y ← rdList y
    if x.size == y.size && x.all ok && y.all ok then return ← mkList (loop op bits signed (fun i => intOf x[i]!) (fun i => intOf y[i]!) x.size)
  | .list x, .int v => do
    let x ← rdList x
    if x.all ok && ok (.int v) then return ← mkList (loop op bits signed (fun i => intOf x[i]!) (fun _ => v) x.size)
  | .int v, .list y => do
    let y ← rdList y
    if y.all ok && ok (.int v) then return ← mkList (loop op bits signed (fun _ => v) (fun i => intOf y[i]!) y.size)
  | _, _ => pure ()
  typeError "two lists of integers of the type and of one length are expected, or one and an integer"

/-- `binary(general, name, reflected)`: an arithmetic method for an array of integers and an array of the same type and shape, one of its rows, or
a number that does not change the type. -/
def binaryM (a : Array Value) : M Value := do
  let general := a[0]!
  let .str name := a[1]! | typeError "name expected"
  let some op := op? name | return general
  let refl := a[2]! matches .bool true
  method name fun a kw => do
    if a.size == 2 && kw.isEmpty then if let some v ← arr? a[0]! then if v.shape.size > 0 then if let some b ← bits? v.type then
      let bits := b.natAbs
      let signed := b > 0
      let make (d : Array Value) : M Value := do
        mkArr (typeOf a[0]!) { buf := ← mkU d, ix := .none, type := v.type, shape := v.shape }
      if let some k := operand? v.type bits signed a[1]! then
        if let some x ← elems? v then
          return ← make (if refl then loop op bits signed (fun _ => k) (fun i => intOf x[i]!) x.size
            else loop op bits signed (fun i => intOf x[i]!) (fun _ => k) x.size)
      else if let some w ← arr? a[1]! then
        let row := v.shape.extract (v.shape.size - w.shape.size) v.shape.size
        if w.shape.size > 0 && (← v.type.is w.type) && sameShape row w.shape then
          if let some x ← elems? v then if let some y ← elems? w then
            let m := y.size
            return ← make (if refl then loop op bits signed (fun i => intOf y[i % m]!) (fun i => intOf x[i]!) x.size
              else if m == x.size then loop op bits signed (fun i => intOf x[i]!) (fun i => intOf y[i]!) x.size
              else loop op bits signed (fun i => intOf x[i]!) (fun i => intOf y[i % m]!) x.size)
    callKw general a kw

/-- `sum(general, int64, uint64)`: the sum of all elements, which has 64 bits whatever the type of the elements. -/
def sumM (a : Array Value) : M Value := do
  let general := a[0]!
  let signedT := a[1]!
  let unsignedT := a[2]!
  method "sum" fun a kw => do
    if a.size == 1 && kw.isEmpty then if let some v ← arr? a[0]! then if let some bits ← bits? v.type then if let some x ← elems? v then
      let s := x.foldl (fun s v => s + (intOf v).toInt64) (0 : Int64)
      return ← scalar (if bits > 0 then signedT else unsignedT) (narrow 64 (bits > 0) s)
    callKw general a kw

/-- `reshape(general)`: the same elements in another shape, given by numbers of which one may be -1. The elements of a view of several dimensions
are not always at regular distances in the new shape: the general code tells when there has to be a copy. -/
def reshapeM (a : Array Value) : M Value := do
  let general := a[0]!
  method "reshape" fun a kw => do
    if a.size > 1 && kw.isEmpty then if let some v ← arr? a[0]! then if v.ix matches .none || v.shape.size == 1 then
      let want := a.extract 1 a.size
      if want.all fun x => match x with | .int n => decide (n ≥ -1) | _ => false then
        let n := v.shape.foldl (fun n x => n * intOf x) 1
        let known := want.foldl (fun n x => if intOf x == -1 then n else n * intOf x) 1
        let free := want.foldl (fun n x => if intOf x == -1 then n + 1 else n) 0
        if known > 0 && n % known == 0 && (free == 1 || (free == 0 && n == known)) then
          return ← mkArr (typeOf a[0]!) { v with shape := want.map fun x => if intOf x == -1 then .int (n / known) else x }
    callKw general a kw

/-- `ints(bits, values)`: a new list of the integers of a list or tuple, None unless all are Python integers in the range of the type. -/
def ints (a : Array Value) : M Value := do
  let bits := (intOf a[0]!).natAbs
  let signed := intOf a[0]! > 0
  let xs ← toArr a[1]!
  if xs.all fun v => match v with | .int n => fits bits signed n | _ => false then mkList xs else return .none

/-- `take(buffer, positions)`. -/
def take (a : Array Value) : M Value := do
  let .list d := a[0]! | typeError "list expected"
  let d ← rdList d
  mkList (← (← toArr a[1]!).mapM fun i => match i with
    | .int i => match if i < 0 then none else d[i.toNat]? with
      | some v => return v
      | none => raise "IndexError" "index out of bounds"
    | _ => typeError "integer expected")

/-- `put(buffer, positions, values)`. -/
def put (a : Array Value) : M Value := do
  let .list d := a[0]! | typeError "list expected"
  let vs ← toArr a[2]!
  let ix ← toArr a[1]!
  let size := (← rdList d).size
  if vs.size != ix.size || !ix.all fun i => match i with | .int i => 0 ≤ i && i < size | _ => false then raise "IndexError" "index out of bounds"
  (d.ref (Array Value)).modify fun d => ix.size.fold (init := d) fun k h d => d.set! (intOf ix[k]).toNat vs[k]!
  return .none

/-- `matmul(bits, a, b, n, m, k)`: product of an n×m and an m×k matrix of integers. -/
def matmul (a : Array Value) : M Value := do
  let bits := intOf a[0]!
  let x ← toArr a[1]!
  let y ← toArr a[2]!
  let n := (intOf a[3]!).toNat
  let m := (intOf a[4]!).toNat
  let k := (intOf a[5]!).toNat
  if x.size != n * m || y.size != m * k || !x.all isInt || !y.all isInt then valueError "matrices of integers of the sizes given are expected"
  let mut out := Array.mkEmpty (n * k)
  for i in [0:n] do
    for j in [0:k] do
      let mut s : Int64 := 0
      for q in [0:m] do s := s + (intOf x[i * m + q]!).toInt64 * (intOf y[q * k + j]!).toInt64
      out := out.push (.int (narrow bits.natAbs (bits > 0) s))
  mkList out

end LeanPython.VM.NdArray
