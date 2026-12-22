/- Constructors and methods of the built-in types other than `str` and `bytes`. -/
import LeanPython.VM.Eval
import LeanPython.VM.Text
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

/-- Build an instance of `cls`, a subclass of the builtin type `base`. -/
def wrapAs (cls base v : Value) : M Value := do
  if isCls cls base then return v
  return .obj cls (← mkU Dict.empty) v

def excValue (name : String) (args : Array Value) : BaseIO Value := mkExc (excT name) args

def floatToInt := percent.floatToInt

def cmpOps : List (String × CmpOp) :=
  [("__eq__", .eq), ("__ne__", .notEq), ("__lt__", .lt), ("__le__", .ltE), ("__gt__", .gt), ("__ge__", .gtE)]
def allOps : List BinOp := [.add, .sub, .mult, .matMult, .div, .mod, .pow, .lShift, .rShift, .bitOr, .bitXor, .bitAnd, .floorDiv]

def intParse (v : Value) (base : Int) : M Int := do
  let s ← match v.prim with
    | .str s => pure s
    | v => match ← bytesOf? v with
      | some b => pure (latin1 b)
      | none => typeError "int() can't convert non-string with explicit base"
  if base != 0 && (base < 2 || base > 36) then valueError "int() base must be >= 2 and <= 36, or 0"
  match parseInt? s base.toNat with
  | some n => return n
  | none => valueError s!"invalid literal for int() with base {base}: {← reprV v.prim}"

def toInt (v : Value) : M Int := do
  match v.prim with
  | .int n => return n
  | .bool b => return if b then 1 else 0
  | .float f => floatToInt f
  | .str _ | .bytes _ | .bytearray _ => intParse v 10
  | _ =>
    for n in ["__int__", "__index__", "__trunc__"] do
      if let some f ← special v n then
        match (← call f #[v]).prim with
        | .int n => return n
        | .bool b => return if b then 1 else 0
        | r => typeError s!"{n} returned non-int (type {← typeName r})"
    typeError s!"int() argument must be a string, a bytes-like object or a real number, not '{← typeName v}'"

/-- Round half to even at `nd` decimal digits, exactly. -/
def roundFloat (f : Float) (nd : Int) : Float :=
  if f.isNaN || f.isInf then f else
  let (neg, m, e) := floatParts f
  if nd > 330 then f else if nd < -330 then (if neg then -0.0 else 0.0) else
  let (num, den) : Nat × Nat := if e ≥ 0 then (m <<< e.toNat, 1) else (m, 1 <<< (-e).toNat)
  let q := if nd ≥ 0 then divRound (num * 10 ^ nd.toNat) den else divRound num (den * 10 ^ (-nd).toNat)
  let r := if nd ≥ 0 then ratToFloat false q (10 ^ nd.toNat) else ratToFloat false (q * 10 ^ (-nd).toNat) 1
  if neg then -r else r

def roundInt (n nd : Int) : Int :=
  if nd ≥ 0 then n else
    let p := 10 ^ (-nd).toNat
    let q : Int := divRound n.natAbs p * p
    if n < 0 then -q else q

def pyRound (v nd : Value) : M Value := do
  match v.prim, nd with
  | .float f, .none => return .int (← floatToInt (roundFloat f 0))
  | .float f, n => return .float (roundFloat f (← index n))
  | .int n, .none => return .int n
  | .int n, d => return .int (roundInt n (← index d))
  | .bool b, _ => return .int (if b then 1 else 0)
  | _, _ => match ← special v "__round__" with
    | some f => call f (if nd matches .none then #[v] else #[v, nd])
    | none => typeError s!"type {← typeName v} doesn't define __round__ method"

def floatHex (f : Float) : String :=
  if f.isNaN then "nan" else if f.isInf then (if f < 0 then "-inf" else "inf") else
  let (neg, m, e) := floatParts f
  let s := if neg then "-" else ""
  if m == 0 then s ++ "0x0.0p+0" else
  let norm := m ≥ 0x10000000000000
  let ex := e + 52
  s ++ (if norm then "0x1." else "0x0.") ++ hexPad (m % 0x10000000000000) 13 ++ "p" ++ (if ex ≥ 0 then "+" else "") ++ toString ex

def intToBytes (n : Int) (len : Nat) (big signed : Bool) : M ByteArray := do
  if n < 0 && !signed then raise "OverflowError" "can't convert negative int to unsigned"
  let lim : Nat := 256 ^ len
  if (if signed then 2 * n ≥ lim || 2 * n < -(lim : Int) else n ≥ lim) && !(n == 0) then raise "OverflowError" "int too big to convert"
  let mut m := (n % lim).toNat
  let mut a : Array UInt8 := Array.mkEmpty len
  for _ in [0:len] do
    a := a.push (m % 256).toUInt8
    m := m / 256
  return ⟨if big then a.reverse else a⟩

def bytesToInt (b : ByteArray) (big signed : Bool) : Int :=
  let n : Nat := if big then b.data.foldl (fun a x => a * 256 + x.toNat) 0 else b.data.foldr (fun x a => a * 256 + x.toNat) 0
  let lim : Nat := 256 ^ b.size
  if signed && b.size > 0 && 2 * n ≥ lim then (n : Int) - (lim : Int) else n

def initNum : BaseIO Unit := do
  regStatic intT "__new__" fun a kw => do
    let cls := a[0]!
    let base := argOr a kw 2 "base" .unbound
    match a[1]? with
    | none => wrapAs cls intT (.int 0)
    | some v =>
      if base matches .unbound then wrapAs cls intT (.int (← toInt v))
      else wrapAs cls intT (.int (← intParse v (← index base)))
  regStatic boolT "__new__" fun a _ => return .bool (← truthy (a[1]?.getD (.bool false)))
  regStatic floatT "__new__" fun a _ => do
    let f ← match a[1]? with
      | none => pure 0.0
      | some v => match v.prim with
        | .str s => match parseFloat? s with
          | some f => pure f
          | none => valueError s!"could not convert string to float: {strRepr s}"
        | p => match ← bytesOf? p with
          | some b => match parseFloat? (latin1 b) with
            | some f => pure f
            | none => valueError s!"could not convert string to float: {bytesRepr b}"
          | none =>
            if (toFloat? p).isNone && (← special v "__float__").isNone && (← special v "__index__").isNone then
              typeError s!"float() argument must be a string or a real number, not '{← typeName v}'"
            toFloat v
    wrapAs a[0]! floatT (.float f)
  regStatic complexT "__new__" fun a kw => do
    let c (v : Value) : M (Float × Float) := do
      match v.prim with
      | .complex a b => return (a, b)
      | .str s => match parseComplex s with
        | some c => return c
        | none => valueError "complex() arg is a malformed string"
      | v => return (← toFloat v, 0)
    let (x, y) ← c (argOr a kw 1 "real" (.int 0))
    let (u, w) ← c (argOr a kw 2 "imag" (.int 0))
    wrapAs a[0]! complexT (.complex (x - w) (y + u))
  for t in [intT, floatT, complexT] do
    for op in allOps do
      let (n, rn, _, _) := opNames op
      regN t n 1 2 fun a => do
        if op == .pow then if let .int m := opt a 2 then return ← powMod' (← index a[0]!) (← index a[1]!) m
        return (← primOp op a[0]! a[1]!.prim).getD .notImpl
      regN t rn 1 2 fun a => return (← primOp op a[1]!.prim a[0]!).getD .notImpl
    for (n, op) in [("__neg__", UnaryOp.uSub), ("__pos__", .uAdd)] do
      regN t n 0 0 fun a => unop op a[0]!
    regN t "__bool__" 0 0 fun a => return .bool (← truthy a[0]!)
    regN t "__abs__" 0 0 fun a => absV a[0]!
    if !isCls t complexT then
      regN t "__float__" 0 0 fun a => return .float (← toFloat a[0]!)
      for n in ["__int__", "__trunc__"] do regN t n 0 0 fun a => return .int (← toInt a[0]!)
      regN t "__round__" 0 1 fun a => pyRound a[0]! (opt a 1)
      regN t "__divmod__" 1 1 fun a => do
        match ← primOp .floorDiv a[0]! a[1]!.prim, ← primOp .mod a[0]! a[1]!.prim with
        | some q, some r => return .tuple #[q, r]
        | _, _ => return .notImpl
      regN t "conjugate" 0 0 fun a => return a[0]!
      regGet t "real" fun v => return v.prim
      regGet t "imag" fun v => return if v.prim matches .float _ then .float 0 else .int 0
    else
      regN t "conjugate" 0 0 fun a => match a[0]! with | .complex x y => return .complex x (-y) | v => return v
      regGet t "real" fun v => match v.prim with | .complex x _ => return .float x | _ => return .none
      regGet t "imag" fun v => match v.prim with | .complex _ x => return .float x | _ => return .none
  let fl (f : Value → M Int) (v : Value) : M Value := return .int (← f v)
  regN intT "__floor__" 0 0 fun a => fl index a[0]!
  regN intT "__ceil__" 0 0 fun a => fl index a[0]!
  regN floatT "__floor__" 0 0 fun a => fl (fun v => do floatToInt (← toFloat v).floor) a[0]!
  regN floatT "__ceil__" 0 0 fun a => fl (fun v => do floatToInt (← toFloat v).ceil) a[0]!
  regN intT "__invert__" 0 0 fun a => unop .invert a[0]!
  regN intT "__index__" 0 0 fun a => return .int (← index a[0]!)
  regN intT "bit_length" 0 0 fun a => do let n := (← index a[0]!).natAbs; return .int (if n == 0 then 0 else n.log2 + 1)
  regN intT "bit_count" 0 0 fun a => return .int ((Nat.toDigits 2 (← index a[0]!).natAbs).filter (· == '1')).length
  regN intT "is_integer" 0 0 fun _ => return .bool true
  regN intT "as_integer_ratio" 0 0 fun a => return .tuple #[.int (← index a[0]!), .int 1]
  regGet intT "numerator" fun v => return .int (← index v)
  regGet intT "denominator" fun _ => return .int 1
  regN intT "to_bytes" 0 2 (names := ["length", "byteorder", "signed"]) fun a => do
    let len ← index (opt a 1 (.int 1))
    if len < 0 then valueError "length argument must be non-negative"
    let o ← order (opt a 2 (.str "big"))
    return .bytes (← intToBytes (← index a[0]!) len.toNat o (← truthy (opt a 3 (.bool false))))
  regClass intT "from_bytes" fun a kw => do
    let v := argOr a kw 1 "bytes" .none
    let b ← match ← bytesOf? v with
      | some b => pure b
      | none => match ← special v "__bytes__" with
        | some f => pure ((← bytesOf? (← call f #[v])).getD .empty)
        | none => do if v.prim matches .str _ then typeError "cannot convert 'str' object to bytes"
                     pure ⟨← (← toArr v).mapM byteOf⟩
    let o ← order (argOr a kw 2 "byteorder" (.str "big"))
    let n := Value.int (bytesToInt b o (← truthy ((kw.find "signed").getD (.bool false))))
    if isCls a[0]! intT then return n else call a[0]! #[n]
  regN floatT "is_integer" 0 0 fun a => do let f ← toFloat a[0]!; return .bool (f == f.floor && !f.isInf)
  regN floatT "hex" 0 0 fun a => return .str (floatHex (← toFloat a[0]!))
  regN floatT "as_integer_ratio" 0 0 fun a => do
    let f ← toFloat a[0]!
    if f.isNaN then valueError "cannot convert NaN to integer ratio"
    if f.isInf then raise "OverflowError" "cannot convert Infinity to integer ratio"
    let (n, d) := floatRatio f
    let g := Nat.gcd n d
    return .tuple #[.int (if f < 0 then -((n / g : Nat) : Int) else (n / g : Nat)), .int (d / g : Nat)]
  regClass floatT "fromhex" fun a _ => do
    let s := (stripBy isSpace (← strArg a[1]! "fromhex() argument")).toLower
    let (neg, s) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, if s.startsWith "+" then (s.drop 1).toString else s)
    if let some f := (if s.contains "x" then none else parseFloat? s) then return .float (if neg then -f else f)
    let s := if s.startsWith "0x" then (s.drop 2).toString else s
    let (m, e) := match s.splitOn "p" with | [m, e] => (m, (parseInt? e 10).getD 0) | _ => (s, 0)
    let (ip, fp) := match m.splitOn "." with | [i, f] => (i, f) | _ => (m, "")
    match parseInt? (ip ++ fp) 16 with
    | none => valueError "invalid hexadecimal floating-point string"
    | some n =>
      let e := e - 4 * fp.length
      return .float (if e ≥ 0 then ratToFloat neg (n.toNat <<< e.toNat) 1 else ratToFloat neg n.toNat (1 <<< (-e).toNat))
where
  order (v : Value) : M Bool := do
    match v.prim with
    | .str "big" => return true
    | .str "little" => return false
    | _ => valueError "byteorder must be either 'little' or 'big'"
  parseComplex (s : String) : Option (Float × Float) :=
    let s := stripBy isSpace s
    let s := if s.startsWith "(" && s.endsWith ")" then ((s.drop 1).dropEnd 1).toString else s
    if s.endsWith "j" || s.endsWith "J" then
      let b := (s.dropEnd 1).toString.toList.toArray
      -- the imaginary part starts at the last sign that is not an exponent's
      let cut := ((List.range b.size).reverse.find? fun i => (b[i]! == '+' || b[i]! == '-') && (i == 0 || !(b[i-1]! == 'e' || b[i-1]! == 'E'))).getD 0
      let re := String.ofList (b.toList.take cut)
      let im := String.ofList (b.toList.drop cut)
      let im := if im == "+" || im == "-" || im == "" then im ++ "1" else im
      match (if re.isEmpty then some 0.0 else parseFloat? re), parseFloat? im with
      | some a, some b => some (a, b)
      | _, _ => none
    else (parseFloat? s).map (·, 0)
  absV (v : Value) : M Value := do
    match v with
    | .int n => return .int n.natAbs
    | .bool b => return .int (if b then 1 else 0)
    | .float f => return .float f.abs
    | .complex a b => return .float (a * a + b * b).sqrt
    | v => typeError s!"bad operand type for abs(): '{← typeName v}'"
  powMod' (b e m : Int) : M Value := do
    if m == 0 then valueError "pow() 3rd argument cannot be 0"
    let base := (b % m).toNat
    let md := m.natAbs
    let b' ← if e ≥ 0 then pure (powMod base e.toNat md) else do
      -- extended Euclid for the inverse
      let mut (r0, r1) := ((md : Int), (base : Int))
      let mut (s0, s1) := ((0 : Int), (1 : Int))
      while r1 != 0 do
        let q := r0 / r1
        (r0, r1) := (r1, r0 - q * r1)
        (s0, s1) := (s1, s0 - q * s1)
      if r0 != 1 then valueError "base is not invertible for the given modulus"
      pure (powMod (s0 % (md : Int)).toNat e.natAbs md)
    return .int (if m < 0 && b' != 0 then (b' : Int) + m else b')

-- ============================================================
-- Containers
-- ============================================================

def lref (v : Value) : M (Cell (Array Value)) := do
  match v.prim with | .list r => return r.ref (Array Value) | _ => typeError s!"expected a list, got {← typeName v}"
def dref (v : Value) : M U := do
  match v.prim with | .dict r => return r | _ => typeError s!"expected a dict, got {← typeName v}"
def sref (v : Value) : M U := do
  match v.prim with | .set r | .fset r => return r | _ => typeError s!"expected a set, got {← typeName v}"

/-- The set built by `set(v)`, with CPython's table growth. -/
def toSet (v : Value) : M PSet := do
  match v.prim with
  | .set r | .fset r =>
    let s ← rdSet r
    if s.tab.size == 8 && s.fill == s.used then return s
    setMerge PSet.empty s.live
  | _ => match v with
    | .dict r => setMerge PSet.empty ((← rdDict r).entries.filterMap fun e => match e.k with | .unbound => none | k => some ⟨e.h, k⟩)
    | _ => setOf (← toArr v)

def dictUpdate (r : U) (v : Value) : M Unit := do
  match v with
  | .dict s =>
    for e in (← rdDict s).entries do
      match e.k with
      | .unbound => pure ()
      | .str k => modDict r (·.setStr k e.v)
      | k => dictSetR r k e.v
  | _ =>
    if (← tryAttr v "keys").isSome then for (k, x) in ← mapItems v do dictSetR r k x
    else
      let mut i := 0
      for p in ← toArr v do
        let kv ← match ← iterOpt p with
          | some it => toArr it
          | none => typeError s!"cannot convert dictionary update sequence element #{i} to a sequence"
        if kv.size != 2 then valueError s!"dictionary update sequence element #{i} has length {kv.size}; 2 is required"
        dictSetR r kv[0]! kv[1]!
        i := i + 1

def setAnd (a b : PSet) : M PSet := do
  let (a, b) := if b.used > a.used then (b, a) else (a, b)
  let mut s := PSet.empty
  for e in b.live do
    if (← a.locate e.h e.k eqv).1 then
      let (_, i) ← s.locate e.h e.k eqv
      s := s.insertAt i e.h e.k
  return s
def setSub (a b : PSet) : M PSet := do
  let mut s := PSet.empty
  for e in a.live do
    if !(← b.locate e.h e.k eqv).1 then
      let (_, i) ← s.locate e.h e.k eqv
      s := s.insertAt i e.h e.k
  return s
def setOr (a b : PSet) : M PSet := do setMerge (← setMerge PSet.empty a.live) b.live
def setXor (a b : PSet) : M PSet := do
  let mut s ← setMerge PSet.empty b.live
  for e in a.live do
    let (found, i) ← s.locate e.h e.k eqv
    s := if found then s.eraseAt i else s.insertAt i e.h e.k
  return s

def initContainers : BaseIO Unit := do
  -- list
  regStatic listT "__new__" fun a _ => do wrapAs a[0]! listT (← mkList #[])
  regN listT "__init__" 0 1 fun a => do
    if let some v := a[1]? then (← lref a[0]!).set (← toArr v)
    return .none
  regN listT "append" 1 1 fun a => do (← lref a[0]!).modify (·.push a[1]!); return .none
  regN listT "extend" 1 1 fun a => do let xs ← toArr a[1]!; (← lref a[0]!).modify (· ++ xs); return .none
  regN listT "clear" 0 0 fun a => do (← lref a[0]!).set #[]; return .none
  regN listT "copy" 0 0 fun a => do mkList (← (← lref a[0]!).get)
  regN listT "reverse" 0 0 fun a => do (← lref a[0]!).modify Array.reverse; return .none
  regN listT "insert" 2 2 fun a => do
    let r ← lref a[0]!
    let (i, _) ← span #[a[1]!] 0 (← r.get).size
    r.modify fun l => l.insertIdxIfInBounds i a[2]!
    return .none
  regN listT "pop" 0 1 fun a => do
    let r ← lref a[0]!
    let n := (← r.get).size
    if n == 0 then indexError "pop from empty list"
    let i ← index (opt a 1 (.int (-1)))
    let i := if i < 0 then i + n else i
    if i < 0 || i ≥ n then indexError "pop index out of range"
    let v := (← r.get)[i.toNat]!
    r.modify fun l => if i.toNat + 1 == n then l.pop else l.eraseIdxIfInBounds i.toNat
    return v
  regN listT "remove" 1 1 fun a => do
    let r ← lref a[0]!
    let l ← r.get
    for h : i in [0:l.size] do
      if ← eqv l[i] a[1]! then
        r.modify (·.eraseIdxIfInBounds i)
        return .none
    valueError "list.remove(x): x not in list"
  reg listT "sort" fun a kw => do
    if a.size > 1 then typeError "sort() takes no positional arguments"
    let r ← lref a[0]!
    r.set (← sortV (← r.get) ((kw.find "key").getD .none) (← truthy ((kw.find "reverse").getD (.bool false))))
    return .none
  for t in [listT, tupleT, rangeT] do
    let nm := if isCls t tupleT then "tuple" else "list"
    regN t "index" 1 3 fun a => do
      let l ← toArr a[0]!
      let (lo, hi) ← span a 2 l.size
      for i in [lo:hi] do if ← eqv l[i]! a[1]! then return .int i
      if isCls t rangeT then valueError s!"{← reprV a[1]!} is not in range"
      if isCls t tupleT then valueError s!"{nm}.index(x): x not in {nm}"
      valueError s!"{← reprV a[1]!} is not in list"
    regN t "count" 1 1 fun a => do
      let mut n := 0
      for x in ← toArr a[0]! do if ← eqv x a[1]! then n := n + 1
      return .int n
  for t in [listT, tupleT, bytesT, bytearrayT, strT] do
    regN t "__add__" 1 1 fun a => return (← primOp .add a[0]! a[1]!.prim).getD .notImpl
    regN t "__mul__" 1 1 fun a => return (← primOp .mult a[0]! a[1]!.prim).getD .notImpl
    regN t "__rmul__" 1 1 fun a => return (← primOp .mult a[0]! a[1]!.prim).getD .notImpl
  regN listT "__iadd__" 1 1 fun a => do let xs ← toArr a[1]!; (← lref a[0]!).modify (· ++ xs); return a[0]!
  reg listT "__iadd__" fun a _ => do let xs ← toArr a[1]!; (← lref a[0]!).modify (· ++ xs); return a[0]!
  -- tuple
  regStatic tupleT "__new__" fun a _ => do wrapAs a[0]! tupleT (.tuple (← match a[1]? with | some v => toArr v | none => pure #[]))
  -- range, slice
  regStatic rangeT "__new__" fun a _ => do
    let n (i : Nat) : M Int := index a[i]!
    match a.size with
    | 2 => return .range 0 (← n 1) 1
    | 3 => return .range (← n 1) (← n 2) 1
    | 4 => do
      let s ← n 3
      if s == 0 then valueError "range() arg 3 must not be zero"
      return .range (← n 1) (← n 2) s
    | k => typeError s!"range expected at {if k < 2 then "least 1 argument" else "most 3 arguments"}, got {k - 1}"
  let part (i : Nat) (v : Value) : M Value := match v with
    | .range a b c => return .int (if i == 0 then a else if i == 1 then b else c)
    | .slice a b c => return if i == 0 then a else if i == 1 then b else c
    | _ => return .none
  for t in [rangeT, sliceT] do
    regGet t "start" (part 0)
    regGet t "stop" (part 1)
    regGet t "step" (part 2)
  regStatic sliceT "__new__" fun a _ => return match a.size with
    | 2 => .slice .none a[1]! .none
    | _ => .slice a[1]! (a[2]?.getD .none) (a[3]?.getD .none)
  regN sliceT "indices" 1 1 fun a => do
    let .slice x y z := a[0]! | return .none
    let n ← index a[1]!
    let (s, st, _) ← sliceSpan x y z n.toNat
    let (e, _, _) ← sliceSpan y .none z n.toNat
    let e := if y matches .none then (if st > 0 then n else -1) else e
    return .tuple #[.int s, .int e, .int st]
  -- dict
  regStatic dictT "__new__" fun a _ => do wrapAs a[0]! dictT (← mkDict .empty)
  let upd (r : U) (a : Array Value) (kw : Kw) (n : String) : M Value := do
    if a.size > 2 then typeError s!"{n} expected at most 1 argument, got {a.size - 1}"
    if let some v := a[1]? then
      -- a dict subclass with its own iteration goes through the protocol
      match v with
      | .obj _ _ (.dict s) => dictUpdate r (.dict s)
      | _ => dictUpdate r v
    for (k, v) in kw do modDict r (·.setStr k v)
    return .none
  reg dictT "__init__" fun a kw => do upd (← dref a[0]!) a kw "dict"
  reg dictT "update" fun a kw => do upd (← dref a[0]!) a kw "update"
  regClass dictT "fromkeys" fun a _ => do
    let o ← call a[0]! #[]
    for k in ← toArr a[1]! do setitem o k (a[2]?.getD .none)
    return o
  regN dictT "get" 1 2 fun a => return (← dictGet? (← rdDict (← dref a[0]!)) a[1]!).getD (opt a 2)
  regN dictT "setdefault" 1 2 fun a => do
    let r ← dref a[0]!
    if let some v ← dictGet? (← rdDict r) a[1]! then return v
    dictSetR r a[1]! (opt a 2)
    return opt a 2
  regN dictT "pop" 1 2 fun a => do
    match ← dictDel (← dref a[0]!) a[1]! with
    | some v => return v
    | none => if a.size > 2 then return a[2]! else keyError a[1]!
  regN dictT "popitem" 0 0 fun a => do
    let r ← dref a[0]!
    match (← rdDict r).items.back? with
    | some (k, v) => discard <| dictDel r k; return .tuple #[k, v]
    | none => keyError (.str "popitem(): dictionary is empty")
  regN dictT "clear" 0 0 fun a => do (Dict.empty |> ((← dref a[0]!).ref Dict).set); return .none
  regN dictT "copy" 0 0 fun a => do mkDict (← rdDict (← dref a[0]!))
  regN dictT "keys" 0 0 fun a => return .dview 0 (← dref a[0]!)
  regN dictT "values" 0 0 fun a => return .dview 1 (← dref a[0]!)
  regN dictT "items" 0 0 fun a => return .dview 2 (← dref a[0]!)
  regN dictT "__or__" 1 1 fun a => return (← (← binHook.get) .bitOr a[0]! a[1]!.prim).getD .notImpl
  regN dictT "__ror__" 1 1 fun a => return (← (← binHook.get) .bitOr a[1]!.prim a[0]!).getD .notImpl
  reg dictT "__ior__" fun a _ => do dictUpdate (← dref a[0]!) a[1]!; return a[0]!
  -- `__missing__` applies to subclasses
  reg dictT "__getitem__" fun a _ => do
    match ← dictGet? (← rdDict (← dref a[0]!)) a[1]! with
    | some v => return v
    | none =>
      if a[0]! matches .obj .. then if let some f ← special a[0]! "__missing__" then return ← call f a
      keyError a[1]!
  -- set, frozenset
  regStatic setT "__new__" fun a _ => do wrapAs a[0]! setT (.set (← mkU PSet.empty))
  regN setT "__init__" 0 1 fun a => do
    if let some v := a[1]? then ((← sref a[0]!).ref PSet).set (← toSet v)
    return .none
  regStatic fsetT "__new__" fun a _ => do
    match a[1]? with
    | none => wrapAs a[0]! fsetT (.fset (← mkU PSet.empty))
    | some (.fset r) => if isCls a[0]! fsetT then return .fset r else wrapAs a[0]! fsetT (.fset r)
    | some v => wrapAs a[0]! fsetT (.fset (← mkU (← toSet v)))
  for t in [setT, fsetT] do
    let mk (s : PSet) (v : Value) : M Value := do let r ← mkU s; return if v matches .fset _ then .fset r else .set r
    for (n, f) in [("union", setOr), ("intersection", setAnd), ("difference", setSub)] do
      reg t n fun a _ => do
        let mut s ← rdSet (← sref a[0]!)
        if a.size == 1 then s ← toSet a[0]!
        for x in a.extract 1 a.size do s ← f s (← toSet x)
        mk s a[0]!.prim
    regN t "symmetric_difference" 1 1 fun a => do mk (← setXor (← rdSet (← sref a[0]!)) (← toSet a[1]!)) a[0]!
    regN t "issubset" 1 1 fun a => return .bool (← subset (← rdSet (← sref a[0]!)) (← toSet a[1]!))
    regN t "issuperset" 1 1 fun a => return .bool (← subset (← toSet a[1]!) (← rdSet (← sref a[0]!)))
    regN t "isdisjoint" 1 1 fun a => return .bool ((← setAnd (← rdSet (← sref a[0]!)) (← toSet a[1]!)).used == 0)
    regN t "copy" 0 0 fun a => do mk (← toSet a[0]!) a[0]!
    for op in [BinOp.bitOr, .bitAnd, .sub, .bitXor] do
      let (n, rn, _, _) := opNames op
      regN t n 1 1 fun a => return (← (← binHook.get) op a[0]! a[1]!.prim).getD .notImpl
      regN t rn 1 1 fun a => return (← (← binHook.get) op a[1]!.prim a[0]!).getD .notImpl
  regN setT "add" 1 1 fun a => do
    let r ← sref a[0]!
    let h ← hashV a[1]!
    let (found, i) ← (← rdSet r).locate h a[1]! eqv
    if !found then (r.ref PSet).modify (·.insertAt i h a[1]!)
    return .none
  regN setT "discard" 1 1 fun a => do
    let r ← sref a[0]!
    if let some s ← setDel (← rdSet r) a[1]! then (r.ref PSet).set s
    return .none
  regN setT "remove" 1 1 fun a => do
    let r ← sref a[0]!
    match ← setDel (← rdSet r) a[1]! with
    | some s => (r.ref PSet).set s; return .none
    | none => keyError a[1]!
  regN setT "pop" 0 0 fun a => do
    let r ← sref a[0]!
    match nextElem (← rdSet r) 0 with
    | some (i, v) => (r.ref PSet).modify (·.eraseAt i); return v
    | none => keyError (.str "pop from an empty set")
  regN setT "clear" 0 0 fun a => do ((← sref a[0]!).ref PSet).set PSet.empty; return .none
  reg setT "update" fun a _ => do
    let r ← sref a[0]!
    for x in a.extract 1 a.size do
      match x.prim with
      | .set s | .fset s => (r.ref PSet).set (← setMerge (← rdSet r) (← rdSet s).live)
      | _ => for y in ← toArr x do (r.ref PSet).set (← setAdd (← rdSet r) y)
    return .none
  for (n, f) in [("intersection_update", setAnd), ("difference_update", setSub), ("symmetric_difference_update", setXor)] do
    reg setT n fun a _ => do
      let r ← sref a[0]!
      for x in a.extract 1 a.size do (r.ref PSet).set (← f (← rdSet r) (← toSet x))
      return .none
  for (n, op) in [("__ior__", BinOp.bitOr), ("__iand__", .bitAnd), ("__isub__", .sub), ("__ixor__", .bitXor)] do
    reg setT n fun a _ => do
      match ← (← binHook.get) op a[0]!.prim a[1]!.prim with
      | some (.set s) => ((← sref a[0]!).ref PSet).set (← rdSet s); return a[0]!
      | _ => return .notImpl
  -- dict views
  for t in [keysT, itemsT] do
    regN t "isdisjoint" 1 1 fun a => return .bool ((← setAnd (← toSet a[0]!) (← toSet a[1]!)).used == 0)
  for t in [keysT, valuesT, itemsT] do
    regGet t "mapping" fun v => match v with | .dview _ r => return .dict r | _ => return .none
  -- bytes, bytearray, memoryview, str constructors
  let mkBytes (a : Array Value) (kw : Kw) : M ByteArray := do
    match a[1]? with
    | none => return .empty
    | some v =>
      if let some b ← bytesOf? v then return b
      if let .str s := v.prim then
        match argOr a kw 2 "encoding" .none with
        | .none => typeError "string argument without an encoding"
        | e => return ← encodeS s (← strArg e "encoding") (← strArg (argOr a kw 3 "errors" (.str "strict")) "errors")
      if let some f ← special v "__bytes__" then
        match ← bytesOf? (← call f #[v]) with
        | some b => return b
        | none => typeError "__bytes__ returned non-bytes"
      if v.prim matches .int _ | .bool _ then
        let n ← index v
        if n < 0 then valueError "negative count"
        return ⟨Array.replicate n.toNat 0⟩
      match ← iterOpt v with
      | some it =>
        let xs ← toArr it
        return ⟨← xs.mapM fun x => do
          let n ← index x
          if n < 0 || n > 255 then valueError "bytes must be in range(0, 256)"
          return n.toNat.toUInt8⟩
      | none => match ← index? v with
        | some n => return ⟨Array.replicate n.toNat 0⟩
        | none => typeError s!"cannot convert '{← typeName v}' object to bytes"
  regStatic bytesT "__new__" fun a kw => do wrapAs a[0]! bytesT (.bytes (← mkBytes a kw))
  regStatic bytearrayT "__new__" fun a _ => do wrapAs a[0]! bytearrayT (.bytearray (← mkU ByteArray.empty))
  reg bytearrayT "__init__" fun a kw => do
    if let .bytearray r := a[0]!.prim then (r.ref ByteArray).set (← mkBytes a kw)
    return .none
  regStatic mviewT "__new__" fun a _ => do
    match a[1]!.prim with
    | .bytes b => return .mview (.bytes b)
    | .bytearray r => return .mview (.bytearray r)
    | .mview m => return .mview m
    | v => typeError s!"memoryview: a bytes-like object is required, not '{← typeName v}'"
  regStatic strT "__new__" fun a kw => do
    let s ← match argOr a kw 1 "object" .unbound with
      | .unbound => pure ""
      | v =>
        if a.size > 2 || kw.any (·.1 != "object") then
          match ← bytesOf? v with
          | some b => decodeB b (← strArg (argOr a kw 2 "encoding" (.str "utf-8")) "encoding") (← strArg (argOr a kw 3 "errors" (.str "strict")) "errors")
          | none => typeError s!"decoding to str: need a bytes-like object, {← typeName v} found"
        else strV v
    wrapAs a[0]! strT (.str s)
  regN strT "__mod__" 1 1 fun a => return .str (← percent (← selfS a) a[1]! false)
  regN bytesT "__mod__" 1 1 fun a => return .bytes (unLatin1 (← percent (latin1 (← selfB a)) a[1]! true))
  regN bytesT "__bytes__" 0 0 fun a => return a[0]!
  -- iterators
  let it1 (f : Value → M Value) : Fn := fun a _ => f a[1]!
  regStatic mapT "__new__" fun a _ => do
    if a.size < 3 then typeError "map() must have at least two arguments."
    mkIter "map" (.map a[1]! (← (a.extract 2 a.size).mapM getIter))
  regStatic filterT "__new__" fun a _ => do mkIter "filter" (.filter a[1]! (← getIter a[2]!))
  regStatic zipT "__new__" fun a kw => do
    mkIter "zip" (.zip (← (a.extract 1 a.size).mapM getIter) (← truthy ((kw.find "strict").getD (.bool false))))
  regStatic enumT "__new__" fun a kw => do
    mkIter "enumerate" (.enum (← getIter (argOr a kw 1 "iterable" .none)) (← index (argOr a kw 2 "start" (.int 0))))
  regStatic reversedT "__new__" <| it1 fun v => do
    match v with
    | .list r => mkIter "reversed" (.revList r (← rdList r).size)
    | _ =>
      if let some f ← special v "__reversed__" then return ← call f #[v]
      match v.prim with
      | .tuple _ | .str _ | .bytes _ | .range .. | .dict _ | .dview .. | .bytearray _ => mkIter "reversed" (.arr (← toArr v).reverse 0)
      | .list r => mkIter "reversed" (.revList r (← rdList r).size)
      | _ =>
        if (← special v "__getitem__").isNone || (← special v "__len__").isNone then typeError s!"'{← typeName v}' object is not reversible"
        let n ← pyLen v
        mkIter "reversed" (.map (← fnV "getitem" fun a _ => getitem v a[0]!) #[← mkIter "range_iterator" (.range ((n : Int) - 1) (-1) n)])

-- ============================================================
-- Protocol methods shared by all builtin types
-- ============================================================

def stopIter {α : Type} (r : Value) : M α := do
  throw (← mkExc (excT "StopIteration") (if r matches .none then #[] else #[r]))

def genRet (v : Value) : BaseIO Value := do
  match v with | .gen _ r => return (← (r.ref GenState).get).ret | _ => return .none

def genThrow (v e : Value) : M Value := do
  match ← stepSub v (.error e) with
  | .inl y => return y
  | .inr r => stopIter r

def genClose (v : Value) : M Value := do
  try
    match ← stepSub v (.error (← mkExc (excT "GeneratorExit") #[])) with
    | .inl _ => raise "RuntimeError" s!"{← typeName v} ignored GeneratorExit"
    | .inr r => return r
  catch e =>
    if (← isExc e "GeneratorExit") || (← isExc e "StopIteration") then return .none
    throw e

def excOfArgs (a : Array Value) : M Value := do
  match a[1]!, opt a 2 with
  | .cls _, .none => toExc a[1]!
  | .cls _, v => if v matches .obj .. then return v else call a[1]! #[v]
  | e, _ => toExc e

def initProtocols : BaseIO Unit := do
  let containers := [strT, bytesT, bytearrayT, mviewT, tupleT, listT, dictT, setT, fsetT, rangeT, keysT, valuesT, itemsT]
  let numeric := [intT, floatT, complexT]
  for t in containers ++ numeric ++ [sliceT, noneT] do
    for (n, op) in cmpOps do
      regN t n 1 1 fun a => return ((← primCmp op a[0]! a[1]!.prim).map Value.bool).getD .notImpl
    regN t "__repr__" 0 0 fun a => return .str (← reprV a[0]!)
    if [listT, dictT, setT, bytearrayT].any (isCls t ·) then regV t "__hash__" .none
    else regN t "__hash__" 0 0 fun a => return .int (← hashV a[0]!).toInt64.toInt
    regN t "__format__" 1 1 fun a => return .str (← formatV a[0]! (← strArg a[1]! "format spec"))
  regN strT "__str__" 0 0 fun a => return a[0]!
  for t in containers do
    regN t "__len__" 0 0 fun a => return .int (← pyLen a[0]!)
    regN t "__iter__" 0 0 fun a => getIter a[0]!
    regN t "__contains__" 1 1 fun a => return .bool (← contains a[0]! a[1]!)
  for t in [strT, bytesT, bytearrayT, mviewT, tupleT, listT, rangeT] do
    regN t "__getitem__" 1 1 fun a => getitem a[0]! a[1]!
  for t in [bytearrayT, listT, dictT, mviewT] do
    regN t "__setitem__" 2 2 fun a => do setitem a[0]! a[1]! a[2]!; return .none
    regN t "__delitem__" 1 1 fun a => do delitem a[0]! a[1]!; return .none
  for t in [listT, dictT, rangeT, tupleT] do
    if !isCls t tupleT then regN t "__reversed__" 0 0 fun a => do mkIter "reversed" (.arr (← toArr a[0]!).reverse 0)
  for t in [listT, dictT, setT, fsetT, tupleT] do
    regClass t "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  -- iterators and generators
  for t in [iteratorT, genT, coroT] do
    if !isCls t coroT then
      regN t "__iter__" 0 0 fun a => return a[0]!
      regN t "__next__" 0 0 fun a => do
        match ← next? a[0]! with
        | some v => return v
        | none => stopIter (← genRet a[0]!)
    if !isCls t genT then regN t "__await__" 0 0 fun a => return a[0]!
    regN t "send" 1 1 fun a => do
      match ← stepSub a[0]! (.ok a[1]!) with
      | .inl y => return y
      | .inr r => stopIter r
    regN t "throw" 1 3 fun a => do genThrow a[0]! (← excOfArgs a)
    regN t "close" 0 0 fun a => genClose a[0]!
  regN iteratorT "__length_hint__" 0 0 fun a => match a[0]! with
    | .iter _ r => do match ← (r.ref Iter).get with
      | .arr a i => return .int (a.size - i : Nat)
      | .list l i => return .int ((← rdList l).size - i : Nat)
      | .range _ _ n => return .int n
      | _ => return .int 0
    | _ => return .int 0
  for t in [genT, coroT, agenT] do
    let st (f : GenState → Value) (v : Value) : M Value := do
      match v with | .gen _ r => return f (← (r.ref GenState).get) | _ => return .none
    let run := st fun s => .bool (s.status matches .running)
    let fr := st fun s => if s.status matches .done then .none else .bool true
    let state := st fun s => .str (match s.status with | .created => "CREATED" | .suspended => "SUSPENDED" | .running => "RUNNING" | .done => "CLOSED")
    for p in ["gi", "cr", "ag"] do
      regGet t (p ++ "_running") run
      regGet t (p ++ "_frame") fr
    regGet t "_state" state
    regGet t "__name__" (st fun s => .str (s.name.splitOn ".").getLast!)
    regGet t "__qualname__" (st fun s => .str s.name)
  let step (g : Value) (mode : Nat) (v : Value) : M Value := mkIter "async_generator_asend" (.agen g mode v)
  regN agenT "__aiter__" 0 0 fun a => return a[0]!
  regN agenT "__anext__" 0 0 fun a => step a[0]! 0 .none
  regN agenT "asend" 1 1 fun a => step a[0]! 0 a[1]!
  regN agenT "athrow" 1 3 fun a => do step a[0]! 1 (← excOfArgs a)
  regN agenT "aclose" 0 0 fun a => step a[0]! 2 .none

-- ============================================================
-- object, type, exceptions, functions
-- ============================================================

def defaultRepr (v : Value) : M String := do
  let c ← typeOfM v
  let q ← match c with
    | .cls r => do
      let cd ← rdCls r
      let d ← rdDict cd.ns
      let q := match d.getStr? "__qualname__" with | some (.str q) => q | _ => cd.name
      match d.getStr? "__module__" with
      | some (.str m) => pure (m ++ "." ++ q)
      | _ => pure q
    | _ => pure "?"
  return s!"<{q} object at {addrText v}>"

def dirOf (v : Value) : M (Array Value) := do
  let mut d := Dict.empty
  let add (d : Dict) (x : Dict) : Dict := x.keys.foldl (fun d k => match k with | .str s => d.setStr s .none | _ => d) d
  match v with
  | .module r => d := add d (← rdDict r)
  | .cls r => for c in (← rdCls r).mro do if let .cls k := c then d := add d (← rdDict (← rdCls k).ns)
  | _ =>
    if let .obj _ r _ := v then d := add d (← rdDict r)
    if let .cls r ← typeOfM v then for c in (← rdCls r).mro do if let .cls k := c then d := add d (← rdDict (← rdCls k).ns)
  sortV d.keys .none false

def initObject : BaseIO Unit := do
  let own (n : String) (f : Fn) : BaseIO Unit := do regV objectT n (.bi ("object." ++ n) true (← mkU f))
  regV objectT "__new__" (.staticm (.bi "object.__new__" false (← mkU (fun (a : Array Value) (_ : Kw) => do
    let c : Value := a[0]?.getD .none
    match c with
    | .cls r =>
      let cd ← rdCls r
      if !cd.builtin then
        for k in cd.mro do
          if let .cls kr := k then
            if [intT, strT, bytesT, listT, dictT, setT, fsetT, tupleT, floatT, bytearrayT].any (isCls k ·) then
              typeError s!"object.__new__({cd.name}) is not safe, use {(← rdCls kr).name}.__new__()"
        if ← isSubclassRaw c baseExcT then return .obj c (← mkU Dict.empty) (.tuple (a.extract 1 a.size))
      match ← lookupMro c "__abstractmethods__" with
      | some (.fset s) =>
        let s ← rdSet s
        if s.used > 0 then
          let ns ← strsOf (← mkList (← sortV s.elems .none false))
          typeError s!"Can't instantiate abstract class {cd.name} without an implementation for abstract method{if ns.size == 1 then "" else "s"} {", ".intercalate (ns.toList.map fun n => s!"'{n}'")}"
      | _ => pure ()
      return .obj c (← mkU Dict.empty) .unbound
    | _ => typeError "object.__new__(X): X is not a type object" : Fn))))
  own "__init__" fun a kw => do
    -- extra arguments are accepted only when `__new__` consumes them
    if a.size > 1 || !kw.isEmpty then
      if let some (.staticm (.bi "object.__new__" _ _)) ← lookupMro (← typeOfM a[0]!) "__new__" then
        typeError s!"{← typeName a[0]!}.__init__() takes exactly one argument (the instance to initialize)"
    return .none
  own "__eq__" fun a _ => return if a[0]!.is a[1]! then .bool true else .notImpl
  own "__ne__" fun a _ => do
    match ← special a[0]! "__eq__" with
    | some f => match ← call f a with
      | .notImpl => return .notImpl
      | r => return .bool !(← truthy r)
    | none => return .notImpl
  own "__hash__" fun a _ => return .int (match a[0]!.handle? with | some u => (u.addr.toUInt64 >>> 4).toNat | none => 0)
  own "__repr__" fun a _ => return .str (← defaultRepr a[0]!)
  own "__str__" fun a _ => return .str (← reprV a[0]!)
  own "__format__" fun a _ => do
    if let .str s := a[1]! then if !s.isEmpty then typeError s!"unsupported format string passed to {← typeName a[0]!}.__format__"
    return .str (← strV a[0]!)
  own "__setattr__" fun a _ => do
    let n ← strArg a[1]! "attribute name"
    objSetattr a[0]! n a[2]!
    return .none
  own "__getattribute__" fun a _ => do
    let n ← strArg a[1]! "attribute name"
    let r ← match a[0]! with | v@(.obj ..) => objAttr v n | v => getattr? v n
    match r with
    | some v => return v
    | none => noAttr a[0]! n
  own "__delattr__" fun a _ => do objDelattr a[0]! (← strArg a[1]! "attribute name"); return .none
  own "__dir__" fun a _ => do mkList (← dirOf a[0]!)
  own "__sizeof__" fun _ _ => return .int 48
  regClass objectT "__init_subclass__" fun a kw => do
    if !kw.isEmpty then typeError s!"{← clsName a[0]!}.__init_subclass__() takes no keyword arguments"
    return .none
  regClass objectT "__subclasshook__" fun _ _ => return .notImpl
  -- type
  regStatic typeT "__new__" fun a kw => do
    if a.size != 4 then typeError "type() takes 1 or 3 arguments"
    let .dict src := a[3]!.prim | typeError "type.__new__() argument 3 must be dict"
    let ns ← mkU (← rdDict src)
    let bs ← toArr a[2]!
    if ((← rdDict ns).getStr? "__module__").isNone then
      if let some f ← curFrame.get then
        if let some m := (← rdDict f.globals).getStr? "__name__" then modDict ns (·.setStr "__module__" m)
    newClass a[0]! (← strArg a[1]! "type name") bs ns kw
  regV typeT "__init__" (.bi "type.__init__" true (← mkU (fun _ _ => return .none : Fn)))
  regV typeT "__call__" (.bi "type.__call__" true (← mkU (fun a kw => instantiate a[0]! (a.extract 1 a.size) kw : Fn)))
  regClass typeT "__prepare__" fun _ _ => do mkDict .empty
  reg typeT "__instancecheck__" fun a _ => return .bool (← isSubclassRaw (← typeOfM a[1]!) a[0]!)
  reg typeT "__subclasscheck__" fun a _ => return .bool (← isSubclassRaw a[1]! a[0]!)
  reg typeT "mro" fun a _ => do match a[0]! with | .cls r => mkList (← rdCls r).mro | _ => return .none
  reg typeT "__subclasses__" fun a _ => do
    let cs ← (← allClasses.get).filterM fun c => do match c with
      | .cls r => return (← rdCls r).bases.any (isCls a[0]! ·)
      | _ => return false
    mkList cs
  reg typeT "__repr__" fun a _ => return .str (← reprV a[0]!)
  reg typeT "__hash__" fun a _ => return .int (match a[0]!.handle? with | some u => (u.addr.toUInt64 >>> 4).toNat | none => 0)
  reg typeT "__or__" fun a _ => return (← (← binHook.get) .bitOr a[0]! a[1]!).getD .notImpl
  reg typeT "__ror__" fun a _ => return (← (← binHook.get) .bitOr a[1]! a[0]!).getD .notImpl
  reg typeT "__setattr__" fun a _ => do
    if let .cls r := a[0]! then
      let n ← strArg a[1]! "attribute name"
      if (← rdCls r).builtin then typeError s!"cannot set '{n}' attribute of immutable type '{(← rdCls r).name}'"
      modDict (← rdCls r).ns (·.setStr n a[2]!)
    return .none
  -- functions and descriptors
  for t in [funcT, biT, methT] do
    reg t "__call__" fun a kw => callKw a[0]! (a.extract 1 a.size) kw
    reg t "__get__" fun a _ => return if a[1]! matches .none then a[0]! else match a[0]! with | .meth .. => a[0]! | f => .meth a[1]! f
  regStatic methT "__new__" fun a _ => return .meth a[2]! a[1]!
  regStatic propT "__new__" fun a kw => do
    return .prop (argOr a kw 1 "fget" .none) (argOr a kw 2 "fset" .none) (argOr a kw 3 "fdel" .none)
  reg propT "__get__" fun a _ => if a[1]! matches .none then return a[0]! else bind a[0]! a[1]! .none
  regStatic staticT "__new__" fun a _ => return .staticm a[1]!
  regStatic classmT "__new__" fun a _ => return .classm a[1]!
  regStatic superT "__new__" fun a _ => do
    match a.size with
    | 3 => return .super a[1]! a[2]!
    | _ => raise "RuntimeError" "super(): no arguments"
  regStatic moduleT "__new__" fun a _ => do
    let n ← strArg a[1]! "module name"
    return .module (← mkU (Dict.ofStrs [("__name__", .str n), ("__doc__", a[2]?.getD .none)]))
  regStatic noneT "__new__" fun _ _ => return .none
  regN noneT "__bool__" 0 0 fun _ => return .bool false

/-- A frame object as Python code sees it. -/
def newFrame (name file line globals locals back : Value) : BaseIO Value := do
  let q := match name with | .str "" => .str "<module>" | n => n
  let code := .obj codeT (← mkU (Dict.ofStrs [("co_name", q), ("co_qualname", q), ("co_filename", file), ("co_firstlineno", line)])) .unbound
  return .obj frameT (← mkU (Dict.ofStrs [("f_code", code), ("f_lineno", line), ("f_globals", globals), ("f_locals", locals), ("f_builtins", .dict builtinsD),
    ("f_back", back), ("f_lasti", .int (-1)), ("f_trace", .none)])) .unbound

def initExc : BaseIO Unit := do
  let set (e : Value) (n : String) (v : Value) := setExcAttr e n v
  regStatic baseExcT "__new__" fun a _ => return .obj a[0]! (← mkU Dict.empty) (.tuple (a.extract 1 a.size))
  let ini (t : Value) (f : Value → Array Value → Kw → M Unit) : BaseIO Unit := reg t "__init__" fun a kw => do
    let e := a[0]!
    let args := a.extract 1 a.size
    if let .obj _ _ (.tuple p) := e then
      if !(p.size == args.size && (p.zip args).all fun (x, y) => x.is y) then set e "args" (.tuple args)
    f e args kw
    return .none
  ini baseExcT fun e _ kw => do
    if !kw.isEmpty then typeError s!"{← typeName e}() takes no keyword arguments"
  reg baseExcT "__repr__" fun a _ => do
    let args ← excArgs a[0]!
    let n ← typeName a[0]!
    if args.size == 1 then return .str s!"{n}({← reprV args[0]!})"
    return .str (n ++ (← reprV (.tuple args)))
  reg baseExcT "__str__" fun a _ => do
    match ← excArgs a[0]! with
    | #[] => return .str ""
    | #[x] => return .str (← strV x)
    | xs => return .str (← reprV (.tuple xs))
  reg (excT "KeyError") "__str__" fun a _ => do
    match ← excArgs a[0]! with
    | #[x] => return .str (← reprV x)
    | #[] => return .str ""
    | xs => return .str (← reprV (.tuple xs))
  let tbFrames (v : Value) : M (Array Value) := do
    match v with
    | .obj _ d _ => match (← rdDict d).getStr? "frames" with | some (.tuple fs) => return fs | _ => return #[]
    | _ => return #[]
  let tbFirst (v : Value) : M (Value × Value × Value) := return match (← tbFrames v)[0]?.getD .none with
    | .tuple #[f, l, n] => (f, l, n)
    | _ => (.str "?", .int 0, .str "?")
  regGet tracebackT "tb_lineno" fun v => return (← tbFirst v).2.1
  regGet tracebackT "tb_lasti" fun _ => return .int (-1)
  regGet tracebackT "tb_next" fun v => do
    let fs ← tbFrames v
    if fs.size ≤ 1 then return .none
    return .obj tracebackT (← mkU (Dict.ofStrs [("frames", .tuple (fs.extract 1 fs.size))])) .unbound
  regGet tracebackT "tb_frame" fun v => do
    let (f, l, n) ← tbFirst v
    newFrame n f l (.dict (← mkU Dict.empty)) (.dict (← mkU Dict.empty)) .none
  reg frameT "clear" fun _ _ => return .none
  reg baseExcT "with_traceback" fun a _ => do set a[0]! "__traceback__" a[1]!; return a[0]!
  reg baseExcT "add_note" fun a _ => do
    if !(a[1]! matches .str _) then typeError s!"note must be a str, not '{← typeName a[1]!}'"
    match ← getattr? a[0]! "__notes__" with
    | some (.list r) => (r.ref (Array Value)).modify (·.push a[1]!)
    | _ => set a[0]! "__notes__" (← mkList #[a[1]!])
    return .none
  let nth (i : Nat) (v : Value) : M Value := return (← excArgs v)[i]?.getD .none
  regGet (excT "StopIteration") "value" (nth 0)
  regGet (excT "StopAsyncIteration") "value" (nth 0)
  regGet (excT "SystemExit") "code" fun v => do
    let a ← excArgs v
    return if a.size > 1 then .tuple a else a[0]?.getD .none
  ini (excT "OSError") fun e args _ => do
    let two := args.size ≥ 2 && args.size ≤ 5
    set e "errno" (if two then args[0]! else .none)
    set e "strerror" (if two then args[1]! else .none)
    set e "filename" (if two then args[2]?.getD .none else .none)
    if two then set e "args" (.tuple (args.extract 0 2))
  reg (excT "OSError") "__str__" fun a _ => do
    let g (n : String) : M Value := return (← getattr? a[0]! n).getD .none
    match ← g "errno", ← g "strerror", ← g "filename" with
    | .none, _, _ => match ← excArgs a[0]! with
      | #[] => return .str ""
      | #[x] => return .str (← strV x)
      | xs => return .str (← reprV (.tuple xs))
    | n, s, .none => return .str s!"[Errno {← strV n}] {← strV s}"
    | n, s, f => return .str s!"[Errno {← strV n}] {← strV s}: {← reprV f}"
  regStatic (excT "OSError") "__new__" fun a _ => do
    let sub := match a[1]?, a.size > 2 && isCls a[0]! (excT "OSError") with
      | some (.int n), true => (([(2, "FileNotFoundError"), (17, "FileExistsError"), (13, "PermissionError"), (1, "PermissionError"),
          (20, "NotADirectoryError"), (21, "IsADirectoryError"), (110, "TimeoutError"), (111, "ConnectionRefusedError"),
          (104, "ConnectionResetError"), (32, "BrokenPipeError")] : List (Int × String)).lookup n).map excT
      | _, _ => none
    return .obj (sub.getD a[0]!) (← mkU Dict.empty) (.tuple (a.extract 1 a.size))
  for n in ["ImportError", "NameError", "AttributeError"] do
    ini (excT n) fun e args kw => do
      set e "name" ((kw.find "name").getD .none)
      if n == "ImportError" then
        set e "path" ((kw.find "path").getD .none)
        set e "msg" (args[0]?.getD .none)
      if n == "AttributeError" then set e "obj" ((kw.find "obj").getD .none)
  for n in ["UnicodeDecodeError", "UnicodeEncodeError"] do
    ini (excT n) fun e args _ => do
      for (k, i) in [("encoding", 0), ("object", 1), ("start", 2), ("end", 3), ("reason", 4)] do set e k (args[i]?.getD .none)
    reg (excT n) "__str__" fun a _ => do
      match ← getattr? a[0]! "__msg__" with
      | some m => return m
      | none =>
        let g (n : String) : M String := do strV ((← getattr? a[0]! n).getD .none)
        return .str s!"'{← g "encoding"}' codec can't {if n == "UnicodeDecodeError" then "decode bytes" else "encode characters"} in position {← g "start"}-{← g "end"}: {← g "reason"}"
  regGet (excT "SyntaxError") "msg" (nth 0)
  reg (excT "SyntaxError") "__str__" fun a _ => do
    let m ← strV (← nth 0 a[0]!)
    match ← nth 1 a[0]! with
    | .tuple t => return .str s!"{m} ({((← strV t[0]!).splitOn "/").getLast!}, line {← strV t[1]!})"
    | _ => return .str m

/-- Operators needing hashing or user calls. -/
def moreOps (op : BinOp) (a b : Value) : M (Option Value) := do
  let set? : Value → M (Option PSet) := fun v => do match v with
    | .set r | .fset r => return some (← rdSet r)
    | .dview 0 _ | .dview 2 _ => return some (← toSet v)
    | _ => return none
  match op, a, b with
  | .mod, .str s, _ => return some (.str (← percent s b false))
  | .mod, .bytes s, _ => return some (.bytes (unLatin1 (← percent (latin1 s) b true)))
  | .mod, .bytearray r, _ => return some (.bytearray (← mkU (unLatin1 (← percent (latin1 (← (r.ref ByteArray).get)) b true))))
  | .bitOr, .dict x, .dict y => do
    let r ← mkU (← rdDict x)
    dictUpdate r (.dict y)
    return some (.dict r)
  | _, _, _ =>
    if op == .bitOr || op == .bitAnd || op == .sub || op == .bitXor then
      match ← set? a, ← set? b with
      | some x, some y =>
        let s ← match op with
          | .bitOr => setOr x y | .bitAnd => setAnd x y | .sub => setSub x y | _ => setXor x y
        let r ← mkU s
        return some (if a matches .fset _ then .fset r else .set r)
      | _, _ => pure ()
    if op == .bitOr && ((← isTy a) || (← isTy b)) && ((← isTy a) || a matches .none) && ((← isTy b) || b matches .none) then
      let u ← getattr (← importModule "typing") "_union"
      return some (← call u #[a, b])
    return none
where
  isTy (v : Value) : M Bool := do
    match v with
    | .cls _ => return true
    | .obj c _ _ => return (← lookupMro c "__is_type_form__").isSome
    | _ => return false

initialize binHook.set moreOps

end LeanPython.VM
