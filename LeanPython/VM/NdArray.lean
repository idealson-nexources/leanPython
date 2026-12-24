/- Native loops behind the `numpy` module: fixed-width integer scalars and element-wise work on flat buffers. -/
import LeanPython.VM.Ops
set_option autoImplicit false

namespace LeanPython.VM.NdArray
open LeanPython.AST

/-- Reduce to a two's complement (or unsigned) integer of the given width. -/
@[inline] def wrap (bits : Nat) (signed : Bool) (n : Int) : Int :=
  if n.natAbs < 0x7fffffff && bits ≥ 32 && (signed || n ≥ 0) then n
  else if bits == 64 && signed then n.toInt64.toInt
  else
    let m : Int := (1 <<< bits : Nat)
    let r := n % m
    if signed && r ≥ m / 2 then r - m else r

def binOp? : String → Option BinOp
  | "add" => some .add | "sub" => some .sub | "mul" => some .mult | "floordiv" => some .floorDiv | "mod" => some .mod
  | "and" => some .bitAnd | "or" => some .bitOr | "xor" => some .bitXor | "lshift" => some .lShift | "rshift" => some .rShift
  | _ => none

@[inline] def apply (op : BinOp) (a b : Int) : M Int := do
  match op with
  | .add => return a + b
  | .sub => return a - b
  | .mult => return a * b
  | .mod => if b != 0 then return a.fmod b
  | _ => pure ()
  match ← intOp op a b with
  | some (.int n) => return n
  | _ => typeError "unsupported array operation"

@[inline] def int? (v : Value) : Option Int :=
  match v with
  | .int n => some n
  | .obj _ _ (.int n) => some n
  | .bool b => some (if b then 1 else 0)
  | _ => none

/-- An integer scalar of NumPy type `c`. -/
@[inline] def scalar (c : Value) (n : Int) : BaseIO Value := return .obj c (← mkU Dict.empty) (.int n)

/-- `scalar_op(name, bits, signed, reflected)`: an arithmetic method for a scalar type. -/
def scalarOp (a : Array Value) : M Value := do
  let .str n := a[0]! | typeError "name expected"
  let some op := binOp? n | valueError s!"unknown operation {n}"
  let bits := (intOf a[1]!).toNat
  let signed := a[2]! matches .bool true
  let refl := a[3]! matches .bool true
  fnV' n fun a _ => do
    match int? a[0]!, int? a[1]! with
    | some x, some y => scalar (typeOf a[0]!) (wrap bits signed (← if refl then apply op y x else apply op x y))
    | some x, none => match a[1]!.prim with
      | .float y =>
        let some c ← lookupMro (typeOf a[0]!) "_float" | return .notImpl
        match ← if refl then floatOp op y (intToFloat x) else floatOp op (intToFloat x) y with
        | some r => return .obj c (← mkU Dict.empty) r
        | none => return .notImpl
      | _ => return .notImpl
    | _, _ => return .notImpl
where
  fnV' (n : String) (f : Fn) : M Value := return .bi n 1 (← mkU ({ owner := objectT, fn := f } : NFn))

/-- Flat position of an all-integer index, or `none` when the general code has to deal with it. -/
def flat? (shape : Array Value) (key : Value) : Option Nat :=
  let dim (i : Nat) := (intOf shape[i]!).toNat
  let at? (v : Value) (n : Nat) : Option Nat := match int? v with
    | some k =>
      let k := if k < 0 then k + n else k
      if 0 ≤ k && k < n then some k.toNat else none
    | none => none
  match key with
  | .tuple ks =>
    if ks.size != shape.size then none else
      ks.size.fold (init := some 0) fun i h acc => do return (← acc) * dim i + (← at? ks[i] (dim i))
  | _ => if shape.size == 1 then at? key (dim 0) else none

/-- Buffer and position of the element that `key` names, with the element type. `ndarray` has `__slots__`: its values are in the order of
their names, `_d`, `_ix`, `dtype`, `shape`. What does not look like that is left to the general code. -/
@[inline] def element? (o key : Value) : M (Option (U × Nat × Value)) := do
  let .obj _ attrs _ := o | return none
  let #[.list buf, ix, t, .tuple shape] := (← rdDict attrs).slots | return none
  let some p := flat? shape key | return none
  match ix with
  | .none => return some (buf, p, t)
  | .list r => match (← rdList r)[p]? with
    | some (.int i) => return some (buf, i.toNat, t)
    | _ => return none
  | _ => return none

/-- `getitem(general)` and `setitem(general)`: the subscript methods, handling single integer elements here. -/
def getitemM (a : Array Value) : M Value := do
  let general := a[0]!
  return .bi "__getitem__" 1 (← mkU ({ owner := objectT, fn := fun a _ => do
    if a.size == 2 then
      if let some (buf, i, t) ← element? a[0]! a[1]! then
        if let some n := (← rdList buf)[i]?.bind int? then
          if (← lookupMro t "_bits").isSome then return ← scalar t n
    call general a } : NFn))

def setitemM (a : Array Value) : M Value := do
  let general := a[0]!
  return .bi "__setitem__" 1 (← mkU ({ owner := objectT, fn := fun a _ => do
    if a.size == 3 then
      if let some n := int? a[2]! then
        if let some (buf, i, t) ← element? a[0]! a[1]! then
          if let some (.int bits) ← lookupMro t "_bits" then
            let bits8 := bits.natAbs
            (buf.ref (Array Value)).modify (·.set! i (.int (wrap bits8 (bits > 0) n)))
            return .none
    call general a } : NFn))

/-- `vector(name, bits, a, b)`: element-wise operation on two integer lists, or a list and a number.
`bits` is negative for unsigned types. Returns None when an operand is not an integer. -/
def vector (a : Array Value) : M Value := do
  let .str n := a[0]! | typeError "name expected"
  let some op := binOp? n | return .none
  let bits := (intOf a[1]!).natAbs
  let signed := intOf a[1]! > 0
  match a[2]!, a[3]! with
  | .list x, .list y => do
    let x ← rdList x
    let y ← rdList y
    go op bits signed (fun i => x[i]!) (fun i => y[i]!) (min x.size y.size)
  | .list x, v => do let x ← rdList x; go op bits signed (fun i => x[i]!) (fun _ => v) x.size
  | v, .list y => do let y ← rdList y; go op bits signed (fun _ => v) (fun i => y[i]!) y.size
  | _, _ => return .none
where
  @[specialize] go (op : BinOp) (bits : Nat) (signed : Bool) (f g : Nat → Value) (n : Nat) : M Value := do
    let mut out := Array.mkEmpty n
    for i in [0:n] do
      match int? (f i), int? (g i) with
      | some x, some y => out := out.push (.int (wrap bits signed (← apply op x y)))
      | _, _ => return .none
    mkList out

/-- `take(buffer, positions)`. -/
def take (a : Array Value) : M Value := do
  let .list d := a[0]! | typeError "list expected"
  let d ← rdList d
  mkList (← (← toArr a[1]!).mapM fun i => match i with
    | .int i => match d[i.toNat]? with
      | some v => return v
      | none => raise "IndexError" "index out of bounds"
    | _ => typeError "integer expected")

/-- `put(buffer, positions, values)`. -/
def put (a : Array Value) : M Value := do
  let .list d := a[0]! | typeError "list expected"
  let vs ← toArr a[2]!
  let ix ← toArr a[1]!
  (d.ref (Array Value)).modify fun d => ix.size.fold (init := d) fun k h d => d.set! (intOf ix[k]).toNat vs[k]!
  return .none

/-- `matmul(bits, a, b, n, m, k)`: product of an n×m and an m×k matrix of integers, None if there is anything else in them. -/
def matmul (a : Array Value) : M Value := do
  let bits := intOf a[0]!
  let x ← toArr a[1]!
  let y ← toArr a[2]!
  let n := (intOf a[3]!).toNat
  let m := (intOf a[4]!).toNat
  let k := (intOf a[5]!).toNat
  let some x := x.mapM int? | return .none
  let some y := y.mapM int? | return .none
  let mut out := Array.mkEmpty (n * k)
  for i in [0:n] do
    for j in [0:k] do
      let mut s : Int := 0
      for q in [0:m] do s := s + x[i * m + q]! * y[q * k + j]!
      out := out.push (.int (wrap bits.natAbs (bits > 0) s))
  mkList out

end LeanPython.VM.NdArray
