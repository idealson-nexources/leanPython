/- The number types: `int`, `bool`, `float` and `complex`. -/
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM.Numbers
open LeanPython.AST (BinOp UnaryOp)

/-- `pow(b, e, m)` -/
def powMod3 (b e m : Int) : M Int := do
  if m == 0 then valueError "pow() 3rd argument cannot be 0"
  let base := (b % m).toNat
  let md := m.natAbs
  let r ← if e ≥ 0 then pure (powMod base e.toNat md) else do
    -- extended Euclid for the inverse
    let mut (r0, r1) := ((md : Int), (base : Int))
    let mut (s0, s1) := ((0 : Int), (1 : Int))
    while r1 != 0 do
      let q := r0 / r1
      (r0, r1) := (r1, r0 - q * r1)
      (s0, s1) := (s1, s0 - q * s1)
    if r0 != 1 then valueError "base is not invertible for the given modulus"
    pure (powMod (s0 % (md : Int)).toNat e.natAbs md)
  return if m < 0 && r != 0 then (r : Int) + m else r

def order (fn : String) (v : Value) : M Bool := do
  if !(v.prim matches .str _ | .wide _) then typeError s!"{fn}() argument 'byteorder' must be str, not {← argTypeName v}"
  match v.prim with
  | .str "big" => return true
  | .str "little" => return false
  | _ => valueError "byteorder must be either 'little' or 'big'"

def badHex {α : Type} : M α := valueError "invalid hexadecimal floating-point string"

/-- `float.fromhex` -/
def fromHex (s : String) : M Float := do
  let sp (c : Char) := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)
  let l := (stripBy sp s).toList
  let (neg, r) := match l with | '-' :: r => (true, r) | '+' :: r => (false, r) | _ => (false, l)
  let low := String.ofList (r.map Char.toLower)
  let sg (f : Float) := if neg then -f else f
  if low == "inf" || low == "infinity" then return sg (1.0 / 0.0)
  if low == "nan" then return sg nanF
  let r := match r with | '0' :: 'x' :: r | '0' :: 'X' :: r => r | r => r
  let isH (c : Char) := (digitVal c).any (· < 16)
  let (ip, r) := r.span isH
  let (fp, r) := match r with | '.' :: r => r.span isH | r => ([], r)
  if ip.isEmpty && fp.isEmpty then badHex
  let ex : Int ← match r with
    | [] => pure 0
    | c :: r => do
      if c != 'p' && c != 'P' then badHex
      let (en, r) := match r with | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
      let (d, r) := r.span Char.isDigit
      if d.isEmpty || !r.isEmpty then badHex
      let n : Int := natOfDigits 10 (d.toArray.map fun c => c.toNat - 48)
      pure (if en then -n else n)
  let m := natOfDigits 16 ((ip ++ fp).toArray.map fun c => (digitVal c).getD 0)
  if m == 0 then return sg 0.0
  let e : Int := ex - 4 * fp.length
  let top : Int := (m.log2 : Int) + e
  if top < -1080 then return sg 0.0
  let f := if top > 1030 then 1.0 / 0.0 else if e ≥ 0 then ratToFloat neg (m <<< e.toNat) 1 else ratToFloat neg m (1 <<< (-e).toNat)
  if f.isInf then raise "OverflowError" "hexadecimal value too large to represent as a float"
  return f

/-- Text of a complex number. -/
def parseComplex (s : String) : Option (Float × Float) := do
  let l ← dropUnderscores ((stripBy isSpace s).toList.map asciiDigit)
  let l ← match l with
    | '(' :: r => match r.reverse with
      | ')' :: r => some ((stripBy isSpace (String.ofList r.reverse)).toList)
      | _ => none
    | l => some l
  let isJ (l : List Char) := l == ['j'] || l == ['J']
  let sign (l : List Char) : Option (Float × List Char) := match l with
    | '+' :: r => some (1.0, r) | '-' :: r => some (-1.0, r) | r => some (1.0, r)
  match floatPrefix l with
  | none =>
    -- `j`, `+j`, `-j`
    let (f, r) ← sign l
    if isJ r then some (0, f) else none
  | some (x, []) => some (x, 0)
  | some (x, r) =>
    if isJ r then return (0, x)
    if !(r.head? == some '+' || r.head? == some '-') then none
    match floatPrefix r with
    | some (y, r') => if isJ r' then some (x, y) else none
    | none => let (f, r') ← sign r; if isJ r' then some (x, f) else none

/-- Text given to `float`. -/
def floatOfText (v : Value) : M (Option Float) := do
  let bad {α : Type} (t : String) : M α := valueError s!"could not convert string to float: {t}"
  match v.prim with
  | .str s | .wide s => match parseFloat? s with
    | some f => return some f
    | none => bad (← reprV v.prim)
  | p => match ← bytesPlain? (if p matches .opq _ then v else p) with
    | some b => match (if b.data.any (· > 127) then none else parseFloat? (latin1 b)) with
      | some f => return some f
      | none => bad (← reprV (if p matches .opq _ then v else p))
    | none => return none

/-- `PyNumber_Float` for a number: a subclass is asked by its `__float__`, even one of `float`. -/
def numFloat (v : @& Value) : M Float := do
  match v with
  | .obj .. => match ← special v "__float__" with
    | some f => do
      let r ← call f #[v]
      match r.prim with
      | .float x => do
        if r matches .obj .. then subclassNote s!"{← typeName v}.__float__" r "float"
        return x
      | _ => typeError s!"{← typeName v}.__float__ returned non-float (type {← typeName r})"
    | none => toFloat (.int (← index v))
  | _ => toFloat v

/-- `float.__new__`. -/
def floatNew (cls : Value) (v : @& Value) : M Value := do
  if isCls cls floatT then if v matches .float _ then return v
  let f ← match ← (if v matches .obj .. then (do
      if (v.prim matches .str _ | .wide _ | .bytes _ | .bytearray _) || (← special v "__float__").isSome || (← special v "__index__").isSome || (← bufOf? v).isNone then return none
      floatOfText v) else floatOfText v) with
    | some f => pure f
    | none =>
      if (← special v "__float__").isSome || (← special v "__index__").isSome || isNum v then
        numFloat v
      else match ← floatOfText v with
        | some f => pure f
        | none => typeError s!"float() argument must be a string or a real number, not '{← typeName v}'"
  wrapAs cls floatT (.float f)

def isInt (v : Value) : Bool := v.prim matches .int _ | .bool _

initialize do
  let bin (t : Value) (ops : List BinOp) (ok : Value → Bool) := do
    for op in ops do
      let (n, rn, _, _) := opNames op
      let nm := if op == .pow then "value, mod=None, /" else "value, /"
      regS t n nm fun v a => do
        if !ok a[0]! then return .notImpl
        if op == .pow then if !(a[1]! matches .unbound | .none) then
          if !isCls t intT then
            if isCls t complexT then valueError "complex modulo"
            typeError "pow() 3rd argument not allowed unless all arguments are integers"
          if !isInt a[1]! then return .notImpl
          return .int (← powMod3 (← index v.prim) (← index a[0]!.prim) (← index a[1]!.prim))
        return (← primOp op v.prim a[0]!.prim).getD .notImpl
      regS t rn nm fun v a => do
        if !ok a[0]! then return .notImpl
        return (← primOp op a[0]!.prim v.prim).getD .notImpl
  let arith : List BinOp := [.add, .sub, .mult, .div, .pow]
  let isReal (v : Value) := isNum v.prim
  let divm : List BinOp := [.mod, .floorDiv]
  bin intT (arith ++ divm ++ [.lShift, .rShift, .bitOr, .bitXor, .bitAnd]) isInt
  bin floatT (arith ++ divm) isReal
  bin complexT arith fun v => isReal v || v.prim matches .complex ..
  bin boolT [.bitOr, .bitXor, .bitAnd] isInt
  for (t, ok) in [(intT, isInt), (floatT, isReal)] do
    let dm (a b : Value) : M Value := do
      let zero := match b with | .float x => x == 0 | .int n => n == 0 | .bool x => !x | _ => false
      if zero then if isCls t floatT then zeroDiv "float divmod()"
      match ← primOp .floorDiv a b, ← primOp .mod a b with
      | some q, some r => return .tuple #[q, r]
      | _, _ => return .notImpl
    regS t "__divmod__" "value, /" fun v a => do if ok a[0]! then dm v.prim a[0]!.prim else return .notImpl
    regS t "__rdivmod__" "value, /" fun v a => do if ok a[0]! then dm a[0]!.prim v.prim else return .notImpl
    -- a number that is asked for what it is gives itself
    regS t "__float__" "" fun v _ => do if v.prim matches .float _ then return v.prim else return .float (← toFloat v.prim)
    for n in ["__int__", "__trunc__"] do regS t n "" fun v _ => do if v.prim matches .int _ then return v.prim else return .int (← toInt v.prim)
    regS t "__round__" "ndigits=None, /" fun v a => pyRound v.prim (dUnb a[0]! .none)
    regS t "conjugate" "" fun v _ => unop .uAdd v.prim
    regGet t "real" fun v => unop .uAdd v.prim
  regGet intT "imag" fun _ => return .int 0
  regGet floatT "imag" fun _ => return .float 0
  for t in [intT, floatT, complexT] do
    for (n, op) in [("__neg__", UnaryOp.uSub), ("__pos__", .uAdd)] do regS t n "" fun v _ => unop op v.prim
    regS t "__bool__" "" fun v _ => return .bool (← truthy v.prim)
    regS t "__abs__" "" fun v _ => do
      match v.prim with
      | v@(.int n) => return if n ≥ 0 then v else .int n.natAbs
      | .bool b => return .int (if b then 1 else 0)
      | .float f => return .float f.abs
      | .complex a b =>
        let r := hypotF a b
        if r.isInf && !a.isInf && !b.isInf then raise "OverflowError" "absolute value too large"
        return .float r
      | v => typeError s!"bad operand type for abs(): '{← typeName v}'"
    regS t "__getnewargs__" "" fun v _ => return .tuple (match v.prim with | .complex a b => #[.float a, .float b] | .bool b => #[.int (if b then 1 else 0)] | .int n => #[freshInt n] | .float f => #[freshFloat f] | v => #[v])
  -- int
  regNew intT "x=0, /, base=10" fun cls a => do
    match a[0]!, a[1]! with
    | .unbound, .unbound => wrapAs cls intT (.int 0)
    | .unbound, _ => typeError "int() missing string argument"
    | x, .unbound =>
      if isCls cls intT && x matches .int _ then return x
      let x' ← oneMore x
      let n ← toInt x
      held x'
      wrapAs cls intT (.int n)
    | x, b => wrapAs cls intT (.int (← intParse x (← index b)))
  let fl (t : Value) (n : String) (f : Value → M Int) := regS t n "" fun v _ => return .int (← f v.prim)
  let itself (v : Value) : M Value := do if v.prim matches .int _ then return v.prim else return .int (← index v.prim)
  for n in ["__floor__", "__ceil__", "__index__"] do regS intT n "" fun v _ => itself v
  fl floatT "__floor__" fun v => do floatToInt (← toFloat v).floor
  fl floatT "__ceil__" fun v => do floatToInt (← toFloat v).ceil
  regS intT "__invert__" "" fun v _ => return .int (-(← index v.prim) - 1)
  regS boolT "__invert__" "" fun v _ => unop .invert v.prim
  fl intT "bit_length" fun v => do let n := (← index v).natAbs; return if n == 0 then 0 else n.log2 + 1
  fl intT "bit_count" fun v => do
    let n := (← index v).natAbs
    sizeOk (n.log2 / 8 + 1)
    return ((putNat n (n.log2 / 8 + 1) true .empty).foldl (fun (k : UInt64) (c : UInt8) =>
      let b : UInt64 := c.toUInt64
      let b : UInt64 := b - ((b >>> (1 : UInt64)) &&& (0x55 : UInt64))
      let b : UInt64 := (b &&& (0x33 : UInt64)) + ((b >>> (2 : UInt64)) &&& (0x33 : UInt64))
      k + ((b + (b >>> (4 : UInt64))) &&& (0x0F : UInt64))) 0).toNat
  regS intT "is_integer" "" fun _ _ => return .bool true
  regS intT "as_integer_ratio" "" fun v _ => return .tuple #[← itself v, .int 1]
  regGet intT "numerator" itself
  regGet intT "denominator" fun _ => return .int 1
  regS intT "__sizeof__" "" fun v _ => do
    let n := (← index v.prim).natAbs
    return .int ((← sizesOf (typeOf v)).1 + 4 * (if n == 0 then 1 else n.log2 / 30 + 1) : Nat)
  regS intT "to_bytes" "length=1, byteorder='big', *, signed=False" fun v a => do
    let len ← if a[0]! matches .unbound then pure 1 else ssize a[0]!
    let o ← order "to_bytes" (dUnb a[1]! (.lit "big"))
    let sg ← optBool a[2]! false
    if len < 0 then valueError "length argument must be non-negative"
    let n ← index v.prim
    sizeOk len.toNat (if n < 0 then 6 else 3)
    return .bytes (← intToBytes n len.toNat o sg)
  regSClass intT "from_bytes" "bytes, byteorder='big', *, signed=False" fun cls a => do
    let v := a[0]!
    let o ← order "from_bytes" (dUnb a[1]! (.lit "big"))
    let sg ← optBool a[2]! false
    let b ← match (← if v matches .obj .. then special v "__bytes__" else pure none) with
      | some f => match (← call f #[v]).prim with
        | .bytes b => pure b
        | r => typeError s!"__bytes__ returned non-bytes (type {← typeName r})"
      | none => match ← bytesAny? v with
        | some b => pure b
        | none =>
          let isIt ← match v.prim with | .str _ | .wide _ | .int _ | .bool _ => pure none | _ => iterOpt v
          let some it := isIt | typeError s!"cannot convert '{← typeName v}' object to bytes"
          if v matches .obj .. then discard <| askLength v
          pure ⟨← (← toArr it).mapM byteOf⟩
    let n := Value.int (bytesToInt b o sg)
    if isCls cls intT then return n else call cls #[n]
  -- bool
  setFlags boolT (final := true)
  regNew boolT "x=False, /" fun _ a => do if a[0]! matches .unbound then return .bool false else return .bool (← truthy a[0]!)
  regS boolT "__repr__" "" fun v _ => return mkText (← reprV v.prim)
  -- float
  regNew floatT "x=0, /" fun cls a => if a[0]! matches .unbound then wrapAs cls floatT (.float 0) else floatNew cls a[0]!
  regS floatT "is_integer" "" fun v _ => do let f ← toFloat v.prim; return .bool (f == f.floor && f.isFinite)
  regS floatT "hex" "" fun v _ => return mkText (floatHex (← toFloat v.prim))
  regS floatT "as_integer_ratio" "" fun v _ => do
    let f ← toFloat v.prim
    if f.isNaN then valueError "cannot convert NaN to integer ratio"
    if f.isInf then raise "OverflowError" "cannot convert Infinity to integer ratio"
    let (n, d) := floatRatio f
    let g := Nat.gcd n d
    return .tuple #[.int (if f < 0 then -((n / g : Nat) : Int) else (n / g : Nat)), .int (d / g : Nat)]
  regSClass floatT "__getformat__" "typestr, /" fun _ a => do
    let k ← strArg a[0]! "__getformat__() argument"
    if k != "double" && k != "float" then valueError "__getformat__() argument 1 must be 'double' or 'float'"
    return .lit "IEEE, little-endian"
  regSClass floatT "fromhex" "string, /" fun cls a => do
    let some s := a[0]!.prim.text? | typeError "bad argument type for built-in operation"
    let r := Value.float (← fromHex s)
    if isCls cls floatT then return r else call cls #[r]
  -- complex
  regNew complexT "real=0, imag=0" fun cls a => do
    let (r, i) := (a[0]!, a[1]!)
    if isCls cls complexT && i matches .unbound then if r matches .complex .. then return r
    if let some s := r.prim.text? then
      if !(i matches .unbound) then typeError "complex() can't take second arg if first is a string"
      match parseComplex s with
      | some (x, y) => return ← wrapAs cls complexT (.complex x y)
      | none => valueError "complex() arg is a malformed string"
    if i.prim matches .str _ | .wide _ then typeError "complex() second arg can't be a string"
    let num (v : Value) : M Bool := do
      return isNum v.prim || v.prim matches .complex .. || (← special v "__float__").isSome || (← special v "__index__").isSome
    -- a part: its value, and whether it is complex
    let mut (cr, rc) := ((0.0, 0.0), false)
    if !(r matches .unbound) then
      let viaC ← if r matches .complex .. then pure none else special r "__complex__"
      match viaC with
      | some f =>
        -- the bound method, and the tuple of arguments
        let r' ← oneMore r
        let r'' ← oneMore r
        let z ← call f #[r]
        held r'
        held r''
        match z.prim with
        | .complex x y =>
          if z matches .obj .. then subclassNote "__complex__" z "complex"
          (cr, rc) := ((x, y), true)
        | _ => typeError s!"__complex__ returned non-complex (type {← typeName z})"
      | none =>
        if !(← num r) then typeError s!"complex() first argument must be a string or a number, not '{← typeName r}'"
        match r.prim with
        | .complex x y => (cr, rc) := ((x, y), true)
        | _ => cr := (← numFloat r, 0)
    let mut (ci, ic) := ((0.0, 0.0), false)
    if !(i matches .unbound) then
      if !(← num i) then typeError s!"complex() second argument must be a number, not '{← typeName i}'"
      match i.prim with
      | .complex x y => (ci, ic) := ((x, y), true)
      | _ => ci := (← numFloat i, 0)
    let re := if ic then cr.1 - ci.2 else cr.1
    let im := if rc then (if i matches .unbound then cr.2 else ci.1 + cr.2) else ci.1
    wrapAs cls complexT (.complex re im)
  regS complexT "conjugate" "" fun v _ => return match v.prim with | .complex x y => .complex x (-y) | v => v
  regS complexT "__complex__" "" fun v _ => return v.prim
  regGet complexT "real" (fun v => return match v.prim with | .complex x _ => .float x | _ => .none) (member := true)
  regGet complexT "imag" (fun v => return match v.prim with | .complex _ x => .float x | _ => .none) (member := true)

end LeanPython.VM.Numbers
