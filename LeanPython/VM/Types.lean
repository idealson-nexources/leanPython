/- Constructors and methods of the built-in types other than `str` and `bytes`. -/
import LeanPython.VM.Eval
import LeanPython.VM.Text
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

/-- Build an instance of `cls`, a subclass of the builtin type `base`. -/
def wrapAs (cls base v : Value) : M Value := do
  if isCls cls base then return v
  newObj cls v

def floatToInt := percent.floatToInt

def cmpOps : List (String × CmpOp) :=
  [("__eq__", .eq), ("__ne__", .notEq), ("__lt__", .lt), ("__le__", .ltE), ("__gt__", .gt), ("__ge__", .gtE)]
def allOps : List BinOp := [.add, .sub, .mult, .matMult, .div, .mod, .pow, .lShift, .rShift, .bitOr, .bitXor, .bitAnd, .floorDiv]

/-- `int(text, base)`; `shown` is the object cited in errors. -/
def intParse (v : Value) (base : Int) : M Int := do
  let s ← match v.prim with
    | .str s => pure s
    | v => match ← (if v matches .bytes _ | .bytearray _ then bytesOf? v else pure none) with
      | some b => pure (latin1 b)
      | none => typeError "int() can't convert non-string with explicit base"
  if base != 0 && (base < 2 || base > 36) then valueError "int() base must be >= 2 and <= 36, or 0"
  if base != 0 then if let some n := few v.prim then return n
  let isB := !(v.prim matches .str _)
  let lim ← maxDigits.get
  if base == 10 && lim > 0 && s.utf8ByteSize > lim + 1 then
    -- without splitting the text
    let t := s.toUTF8
    let i := if t.get! 0 == 43 || t.get! 0 == 45 then 1 else 0
    if t.size - i > lim && t.foldl (fun ok c => ok && c ≥ 48 && c ≤ 57) true i then
      valueError s!"Exceeds the limit ({lim} digits) for integer string conversion: value has {t.size - i} digits; use sys.set_int_max_str_digits() to increase the limit"
  if base == 10 && (lim == 0 || s.utf8ByteSize ≤ lim) then if let some n := plainNat? s then return n
  match (if isB && s.any (fun (c : Char) => c.toNat > 127) then none else intDigits? s base.toNat) with
  | some (neg, b, ds) =>
    if b &&& (b - 1) != 0 && ds.size > 640 then
      let lim ← maxDigits.get
      if lim > 0 && ds.size > lim then
        valueError s!"Exceeds the limit ({lim} digits) for integer string conversion: value has {ds.size} digits; use sys.set_int_max_str_digits() to increase the limit"
    let n := natOfDigits b ds
    return if neg then -(n : Int) else n
  | none =>
    let shown ← match v.prim with | .str _ | .bytes _ => reprV v.prim | v => do reprV (.bytes ((← bytesOf? v).getD .empty))
    valueError s!"invalid literal for int() with base {base}: {shown}"
where
  few : Value → Option Nat
    | .str s => if base != 10 && s.utf8ByteSize < 64 then smallNat? s.toUTF8 base.toNat else none
    | .bytes b => smallNat? b base.toNat
    | _ => none

def subclassNote (what : String) (r : Value) (base : String) : M Unit := do
  issue "DeprecationWarning" s!"{what} returned non-{base} (type {← typeName r}).  The ability to return an instance of a strict subclass of {base} is deprecated, and may not be supported in a future version of Python."

def toInt (v : Value) : M Int := do
  let viaInt : M (Option Int) := do
    let some f ← special v "__int__" | return none
    let r ← call f #[v]
    match r.prim with
    | .int n => do
      if r matches .obj .. then subclassNote "__int__" r "int"
      return some n
    | .bool b => subclassNote "__int__" r "int"; return some (if b then 1 else 0)
    | r => typeError s!"__int__ returned non-int (type {← typeName r})"
  match v with
  | .int n => return n
  | .bool b => return if b then 1 else 0
  | .float f => floatToInt f
  | .str _ | .bytes _ | .bytearray _ => intParse v 10
  | _ =>
    if let some n ← viaInt then return n
    if let some n ← index? v then return n
    if let some f ← special v "__trunc__" then
      issue "DeprecationWarning" "The delegation of int() to __trunc__ is deprecated."
      let r ← call f #[v]
      match r.prim with
      | .int n => return n
      | .bool b => return if b then 1 else 0
      | _ => match ← index? r with
        | some n => return n
        | none => typeError s!"__trunc__ returned non-Integral (type {← typeName r})"
    if v.prim matches .str _ then return ← intParse v 10
    if let some b := ← bytesPlain? v then return ← intParse (.bytes b) 10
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

/-- `float.__round__` and `int.__round__`. -/
def pyRound (v nd : Value) : M Value := do
  let v' := if v matches .obj .. then Value.none else v
  match v', nd with
  | .float f, .none => return .int (← floatToInt (roundFloat f 0))
  | .float f, n =>
    let r := roundFloat f (← index n)
    if r.isInf && !f.isInf then raise "OverflowError" "rounded value too large to represent"
    return .float r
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
  let bits := 8 * len - (if signed then 1 else 0)
  let fits := match n with
    | .ofNat 0 => true
    | .ofNat m => m.log2 < bits
    | .negSucc m => len > 0 && (m == 0 || m.log2 < bits)
  if !fits then raise "OverflowError" "int too big to convert"
  return putNat (if n < 0 then (n + 2 ^ (8 * len)).toNat else n.toNat) len big (ByteArray.emptyWithCapacity len)

def bytesToInt (b : ByteArray) (big signed : Bool) : Int :=
  let n := natAt b 0 b.size big
  if signed && b.size > 0 && b.get! (if big then 0 else b.size - 1) ≥ 128 then (n : Int) - (2 ^ (8 * b.size) : Nat) else n

-- ============================================================
-- Containers
-- ============================================================

def lref (v : Value) : M (Cell (Array Value)) := do
  match v.prim with | .list r => discard <| rdList r; return r.ref (Array Value) | _ => typeError s!"expected a list, got {← typeName v}"
def dref (v : Value) : M U := do
  match v.prim with | .dict r => return r | _ => typeError s!"expected a dict, got {← typeName v}"
def sref (v : Value) : M U := do
  match v.prim with | .set r | .fset r => return r | _ => typeError s!"expected a set, got {← typeName v}"

/-- Elements with their hashes, when `v` is a set or a dict of the exact kind. -/
def hashed? (v : Value) : M (Option (Array SEntry)) := do
  match v with
  | .set r | .fset r | .obj _ _ (.set r) | .obj _ _ (.fset r) => return some (← rdSet r).live
  | .dict r => return some ((← rdDict r).entries.filterMap fun e => match e.k with | .unbound => none | k => some ⟨e.h, k⟩)
  | _ => return none

/-- The set built by `set(v)`, with CPython's table growth. -/
def toSet (v : Value) : M PSet := do
  match v.prim with
  | .set r | .fset r =>
    let s ← rdSet r
    if s.tab.size == 8 && s.fill == s.used then return { s with guard := none, finger := 0 }
    setMerge PSet.empty s.live
  | _ => match ← hashed? v with
    | some es => setMerge PSet.empty es
    | none => setOf (← toArr v)

/-- Is this method the one of the built-in class? -/
def isStock (v : Value) (name : String) : M Bool := do
  let .obj c _ _ := v | return true
  let f ← lookupMro c name
  return f matches some (.bi ..)

def dictUpdate (r : U) (v : Value) : M Unit := do
  let merge (s : U) : M Unit := do
    if s.addr == r.addr then return
    let es := (← rdDict s).entries
    let n := (← rdDict s).live
    for e in es do
      if !(e.k matches .unbound) then
        dictSetH r e.h e.k e.v
        if (← rdDict s).live != n then raise "RuntimeError" "dict mutated during update"
  if let .dict s := v.prim then if ← isStock v "__iter__" then return ← merge s
  if let some ks ← tryAttr v "keys" then
    let it ← getIter (← call ks #[])
    repeat do
      let some k ← next? it | break
      dictSetR r k (← getitem v k)
  else
    let it ← getIter v
    let mut i := 0
    repeat do
      let some p ← next? it | break
      let kv ← match ← iterOpt p with
        | some it => toArr it
        | none => typeError s!"cannot convert dictionary update sequence element #{i} to a sequence"
      if kv.size != 2 then valueError s!"dictionary update sequence element #{i} has length {kv.size}; 2 is required"
      dictSetR r kv[0]! kv[1]!
      i := i + 1
/-- `PyDict_Copy`: a class that redefines `__iter__` is asked for its keys. -/
def dictCopy (v : Value) : M Value := do
  let d ← rdDict (← dref v)
  if d.live == 0 || (← isStock v "__iter__") then return ← mkDict d.copy
  let r ← mkU Dict.empty
  dictUpdate r v
  return .dict r

def setAnd (a : PSet) (o : Value) : M PSet := do
  let mut s := PSet.empty
  match o.prim with
  | .set r | .fset r =>
    let b ← rdSet r
    let (a, b) := if b.used > a.used then (b, a) else (a, b)
    for e in b.live do
      if (← a.locate e.h e.k eqv).1 then
        let (found, i) ← s.locate e.h e.k eqv
        if !found then s := s.insertAt i e.h e.k
  | _ =>
    for k in ← toArr o do
      let h ← hashV k
      if (← a.locate h k eqv).1 then
        let (found, i) ← s.locate h k eqv
        if !found then s := s.insertAt i h k
  return s
/-- Remove the elements of `o`. -/
def setMinus (a : PSet) (o : Value) : M PSet := do
  let mut s := a
  let es ← match ← hashed? o with
    | some es => pure es
    | none => (← toArr o).mapM fun k => return ⟨← hashV k, k⟩
  for e in es do
    let (found, i) ← s.locate e.h e.k eqv
    if found then s := s.eraseAt i
  -- drop the marks of deleted elements when they are too many
  if (s.fill - s.used) > s.tab.size / 5 then return { (← setMerge ({ PSet.empty with tab := Array.replicate s.tab.size default }) s.live) with guard := s.guard, finger := 0 }
  return s
def setSub (a : PSet) (o : Value) : M PSet := do
  let some es ← hashed? o | setMinus (← setMerge PSet.empty a.live) o
  if a.used / 4 > es.size then return ← setMinus (← setMerge PSet.empty a.live) o
  let mut b := PSet.empty
  match o.prim with
  | .set r | .fset r => b ← rdSet r
  | _ => b ← setMerge b es
  let mut s := PSet.empty
  for e in a.live do
    if !(← b.locate e.h e.k eqv).1 then
      let (found, i) ← s.locate e.h e.k eqv
      if !found then s := s.insertAt i e.h e.k
  return s
/-- Add the elements of `o`. -/
def setPlus (a : PSet) (o : Value) : M PSet := do
  match ← hashed? o with
  | some es => setMerge a es
  | none =>
    let mut s := a
    for k in ← toArr o do s ← setAdd s k
    return s
def setOr (a : PSet) (o : Value) : M PSet := do setPlus (← setMerge PSet.empty a.live) o
def setXor (a : PSet) (o : Value) : M PSet := do
  let mut s ← toSet o
  for e in a.live do
    let (found, i) ← s.locate e.h e.k eqv
    s := if found then s.eraseAt i else s.insertAt i e.h e.k
  return s

/-- Contents given to `bytes` and `bytearray`; `bad` is the message for items that are not bytes. -/
def bytesFrom (v enc errs : Value) (bad : String) : M ByteArray := do
  let given (v : Value) := !(v matches .unbound)
  if !given v then
    if given enc then typeError "encoding without a string argument"
    if given errs then typeError "errors without a string argument"
    return .empty
  if let .str s := v.prim then
    if !given enc then typeError "string argument without an encoding"
    return ← encodeS s (← strArg enc "encoding") (← strArg (if given errs then errs else .str "strict") "errors")
  if given enc then typeError "encoding without a string argument"
  if given errs then typeError "errors without a string argument"
  let count (n : Int) : M ByteArray := do
    if n < 0 then valueError "negative count"
    if n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "cannot fit 'int' into an index-sized integer"
    if n > 0x1000000000 then throw (← mkExc (excT "MemoryError") #[])
    return ⟨Array.replicate n.toNat 0⟩
  match v with
  | .bytes b => return b
  | .int n => return ← count n
  | _ => pure ()
  if let some n ← (try index? v catch e => if ← isExc e "TypeError" then pure none else throw e) then return ← count n
  if let some b ← bytesAny? v then return b
  match ← iterOpt v with
  | some it =>
    let mut out := ByteArray.empty
    repeat do
      let some x ← next? it | break
      let n ← index x
      if n < 0 || n > 255 then valueError bad
      out := out.push n.toNat.toUInt8
    return out
  | none => typeError s!"cannot convert '{← typeName v}' object to bytes"

-- ============================================================
-- Protocol methods shared by all builtin types
-- ============================================================

def initProtocols : BaseIO Unit := do
  let containers := [strT, bytesT, bytearrayT, mviewT, tupleT, listT, dictT, setT, fsetT, rangeT, keysT, valuesT, itemsT]
  let numeric := [intT, floatT, complexT]
  for t in containers ++ numeric ++ [sliceT, noneT] do
    for (n, op) in cmpOps do
      regN t n 1 1 fun a => do
        match a[0]!.prim, a[1]!.prim with
        -- answered by the other operand
        | .int _, .float _ | .int _, .complex .. | .bool _, .float _ | .bool _, .complex .. | .float _, .complex ..
        | .bytes _, .bytearray _ | .bytes _, .mview _ | .set _, .dview .. | .fset _, .dview .. => return .notImpl
        | x, _ => return ((← primCmp op a[0]! (cmpPrim a[1]! x)).map Value.bool).getD .notImpl
    regN t "__repr__" 0 0 fun a => return .str (← reprV a[0]!)
    if [setT, fsetT].any (isCls t ·) then
      reg t "__repr__" fun a _ => do
        if isCls (typeOf a[0]!) t then return .str (← reprV a[0]!)
        -- subclasses show their name
        let n ← typeName a[0]!
        return .str (← withReprGuard a[0]! s!"{n}(...)" do
          let es ← (← toArr a[0]!.prim).mapM reprV
          return if es.isEmpty then s!"{n}()" else s!"{n}(\{" ++ ", ".intercalate es.toList ++ "})")
    if [listT, dictT, setT, bytearrayT, keysT, itemsT].any (isCls t ·) then regV t "__hash__" .none
    else regN t "__hash__" 0 0 fun a => return .int (← hashV a[0]!).toInt64.toInt
    let own ← clsName t
    reg t "__format__" fun a kw => do
      if a.size != 2 || !kw.isEmpty then typeError s!"{own}.__format__() takes exactly one argument ({a.size - 1} given)"
      let spec ← strArg a[1]! "__format__() argument"
      -- without a specification the format of an instance of a subclass is its text
      if spec.isEmpty then if a[0]! matches .obj .. then return .str (← strV a[0]!)
      return .str (← formatV a[0]!.prim spec)
  regN strT "__str__" 0 0 fun a => return a[0]!
  for t in containers do
    regN t "__len__" 0 0 fun a => return .int (← pyLen a[0]!)
    let own ← clsName t
    reg t "__iter__" fun a kw => do
      if a.isEmpty then typeError "unbound method __iter__() needs an argument"
      if a.size != 1 || !kw.isEmpty then slotArgs own "__iter__" (a.size - 1) !kw.isEmpty
      heldIter a[0]! (← getIter a[0]!.prim)
    regN t "__contains__" 1 1 fun a => return .bool (← contains a[0]! a[1]!)
  for t in [strT, bytesT, bytearrayT, mviewT, tupleT, listT, rangeT] do
    regN t "__getitem__" 1 1 fun a => getitem a[0]! a[1]!
  for t in [bytearrayT, listT, dictT, mviewT] do
    regN t "__setitem__" 2 2 fun a => do setitem a[0]! a[1]! a[2]!; return .none
    regN t "__delitem__" 1 1 fun a => do
      delitem a[0]! a[1]!
      if let .dict r := a[0]! then odLost r a[1]!
      return .none
  for t in [listT, dictT, setT, fsetT, tupleT] do
    regClass t "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!

/-- Operators needing hashing or user calls. -/
def moreOps (op : BinOp) (a b : Value) : M (Option Value) := do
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
      let run (x : PSet) (y : Value) : M (Option Value) := do
        let r ← mkU (← match op with | .bitOr => setOr x y | .bitAnd => setAnd x y | .sub => setSub x y | _ => setXor x y)
        return some (if a matches .fset _ then .fset r else .set r)
      let isView : Value → Bool | .dview 0 _ | .dview 2 _ => true | _ => false
      match a, b with
      | .set r, .set _ | .set r, .fset _ | .fset r, .set _ | .fset r, .fset _ => return ← run (← rdSet r) b
      | _, _ =>
        -- views of dicts accept any iterable on the other side
        if isView a || isView b then
          if op == .bitAnd then
            let (a, b) := if isView a then (a, b) else (b, a)
            let mut s := PSet.empty
            for x in ← toArr b do if ← contains a x then s ← setAdd s x
            return some (← newSet s)
          return ← run (← toSet a) b
    return none

initialize binHook.set moreOps

end LeanPython.VM
