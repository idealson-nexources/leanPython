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
    | .str s | .wide s => pure s
    | v => match ← (if v matches .bytes _ | .bytearray _ then bytesOf? v else pure none) with
      | some b => pure (latin1 b)
      | none => typeError "int() can't convert non-string with explicit base"
  if base != 0 && (base < 2 || base > 36) then valueError "int() base must be >= 2 and <= 36, or 0"
  if base != 0 then if let some n := few v.prim then return n
  let isB := !v.prim.isText
  let lim ← maxDigits.get
  if base == 10 && lim > 0 && s.utf8ByteSize > lim then
    -- without splitting the text
    let t := s.toUTF8
    let i := if t.get! 0 == 43 || t.get! 0 == 45 then 1 else 0
    if t.size - i > lim && t.foldl (fun ok c => ok && c ≥ 48 && c ≤ 57) true i then
      valueError s!"Exceeds the limit ({lim} digits) for integer string conversion: value has {t.size - i} digits; use sys.set_int_max_str_digits() to increase the limit"
  let own ← if base == 10 && s.utf8ByteSize > 6000 then ownPylong "int_from_string" else pure none
  if own.isNone && base == 10 && (lim == 0 || s.utf8ByteSize ≤ lim) then if let some n := plainNat? s then return n
  match (if isB && s.any (fun (c : Char) => c.toNat > 127) then none else intDigits? s base.toNat) with
  | some (neg, b, ds) =>
    if b &&& (b - 1) != 0 && ds.size > 640 then
      let lim ← maxDigits.get
      if lim > 0 && ds.size > lim then
        valueError s!"Exceeds the limit ({lim} digits) for integer string conversion: value has {ds.size} digits; use sys.set_int_max_str_digits() to increase the limit"
    if let some f := own then if ds.size > 6000 then
      let .int n := (← call f #[.str (String.ofList (ds.toList.map fun d => Char.ofNat (48 + d)))]).prim | typeError "_pylong.int_from_string did not return an int"  -- one form: ASCII
      return if neg then -n else n
    let n := natOfDigits b ds
    return if neg then -(n : Int) else n
  | none =>
    let shown ← match v.prim with | .str _ | .wide _ | .bytes _ => reprV v.prim | v => do reprV (.bytes ((← bytesOf? v).getD .empty))
    valueError s!"invalid literal for int() with base {base}: {shown}"
where
  few : Value → Option Nat
    | .str s => if base != 10 && s.utf8ByteSize < 64 then smallNat? s.toUTF8 base.toNat else none  -- one form: digits
    | .bytes b => smallNat? b base.toNat
    | _ => none

def subclassNote (what : String) (r : Value) (base : String) : M Unit := do
  issue "DeprecationWarning" s!"{what} returned non-{base} (type {← typeName r}).  The ability to return an instance of a strict subclass of {base} is deprecated, and may not be supported in a future version of Python."

def toInt (v : @& Value) : M Int := do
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
  | .str _ | .wide _ | .bytes _ | .bytearray _ => intParse v 10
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
    if v.prim.isText then return ← intParse v 10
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
  -- more than twice the number, whose power need not be made
  if (-nd).toNat ≥ n.natAbs.log2 + 2 then 0 else
    let p := 10 ^ (-nd).toNat
    let q : Int := divRound n.natAbs p * p
    if n < 0 then -q else q

/-- `float.__round__` and `int.__round__`. -/
def pyRound (v nd : @& Value) : M Value := do
  let v' := if v matches .obj .. then Value.none else v
  match v', nd with
  | .float f, .none => return .int (← floatToInt (roundFloat f 0))
  | .float f, n =>
    let r := roundFloat f (← index n)
    if r.isInf && !f.isInf then raise "OverflowError" "rounded value too large to represent"
    return .float r
  | .int _, .none => return v
  | .int n, d => let d ← index d; return if d ≥ 0 then v else .int (roundInt n d)
  | .bool b, _ => return .int (if b then 1 else 0)
  | _, _ => match ← special v "__round__" with
    | some f =>
      let v' ← oneMore v
      let r ← call f (if nd matches .none then #[v] else #[v, nd])
      held v'
      return r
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
  sizeOk len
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

/-- `PyDict_Copy`: a class that redefines `__iter__` is asked for its keys. -/
def dictCopy (v : Value) : M Value := do
  let d ← rdDict (← dref v)
  sizeOk d.size 40
  if d.live == 0 || (← plainDict? v).isSome then return ← mkDict d.copy
  let r ← mkU Dict.empty
  dictUpdate r v
  return .dict r

/-- `dictviews_to_set`: the keys of an exact dict are taken with its size. -/
def viewAsSet (v : Value) : M PSet := toSet (match v with | .dview 0 r => .dict r | v => v)
/-- `_PyDictView_Intersect`: `a` or `b` is a view of keys or of items. -/
def viewAnd (a b : Value) : M PSet := do
  let isView : Value → Bool | .dview k _ => k % 4 != 1 | _ => false
  let size (v : Value) : M Nat := do match v with | .dview _ r => return (← rdDict r).live | _ => return 0
  let (v, o) := if isView a then (a, b) else (b, a)
  let n ← size v
  if let .set r := o then
    if n ≤ (← rdSet r).used then return ← setAnd (r.ref PSet) v
  let (v, o) := if isView o && (← size o) > n then (o, v) else (v, o)
  let it ← getIter o
  let mut s := PSet.empty
  repeat do
    match ← nextV it with
    | .unbound => break
    | x => if ← contains v x then s ← setAdd s x
  return s
/-- `dictitems_xor`: the items of the second dict that the first does not have, then the others of the first. -/
def itemsXor (a b : U) : M PSet := do
  let rest ← mkU (← rdDict a).copy
  let out ← mkCell PSet.empty
  let add (k v : Value) : M Unit := do let x := Value.tuple #[k, v]; setPut out (← hashV x) x
  discard <| allEntries b false fun e => do
    let same ← match ← Dict.findIn rest e.h e.k eqv with | some i => eqv ((← rdDict rest).valAt i.toUSize) e.v | none => pure false
    -- looked for once more to be taken out
    if same then if let some i ← Dict.findIn rest e.h e.k eqv then modDict rest (·.eraseAt i)
    if !same then add e.k e.v
    return true
  for (k, v) in (← rdDict rest).items do add k v
  out.get

/-- `out` and the bytes that an iterator still gives. A function of its own, not a loop with closures: it runs once for each byte. -/
partial def bytesItems (it : @& Value) (arr : Bool) (out : ByteArray) : M ByteArray := do
  let some x ← next? it | return out
  let n ← match x with | .int n => pure n | x => index x
  if n < 0 || n > 255 then valueError (if arr then "byte must be in range(0, 256)" else "bytes must be in range(0, 256)")
  bytesRoom out 1
  bytesItems it arr (out.push n.toNat.toUInt8)

/-- Contents given to `bytes` or to `bytearray`. -/
def bytesFrom (v enc errs : Value) (arr : Bool := false) : M ByteArray := do
  let given (v : Value) := !(v matches .unbound)
  if !given v then
    if given enc then typeError "encoding without a string argument"
    if given errs then typeError "errors without a string argument"
    return .empty
  let named (v : Value) (n : String) : M String := do
    match v.prim with
    | .str s | .wide s => return s
    | _ => typeError s!"{if arr then "bytearray" else "bytes"}() argument '{n}' must be str, not {← argTypeName v}"
  if let some s := v.prim.text? then
    if !given enc then typeError "string argument without an encoding"
    return ← encodeS s (← named enc "encoding") (← if given errs then named errs "errors" else pure "strict")
  if given enc then typeError "encoding without a string argument"
  if given errs then typeError "errors without a string argument"
  let count (n : Int) : M ByteArray := do
    if n < 0 then valueError "negative count"
    if n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "cannot fit 'int' into an index-sized integer"
    sizeOk n.toNat
    return repByte n.toNat 0
  match v with
  | .bytes b => return b
  | .int n => return ← count n
  | _ => pure ()
  if let some n ← (try index? v catch e => if ← isExc e "TypeError" then pure none else throw e) then return ← count n
  if let some b ← bytesAny? v then
    sizeOk b.size
    return b
  let it ← iterOr v (return s!"cannot convert '{← typeName v}' object to {if arr then "bytearray" else "bytes"}")
  if !arr then discard <| askLength v (most := 0x7FFFFFFFFFFFFFFF - 33)
  bytesItems it arr .empty

-- ============================================================
-- Protocol methods shared by all builtin types
-- ============================================================

def initProtocols : BaseIO Unit := do
  let containers := [strT, bytesT, bytearrayT, mviewT, tupleT, listT, dictT, setT, fsetT, rangeT, keysT, valuesT, itemsT]
  let numeric := [intT, floatT, complexT]
  for t in containers ++ numeric ++ [sliceT, noneT] do
    -- the values of a dict are compared as any object
    let values := isCls t valuesT
    if !values then for (n, op) in cmpOps do
      regN t n 1 1 fun a => do
        match a[0]!.prim, a[1]!.prim with
        -- answered by the other operand
        | .int _, .float _ | .int _, .complex .. | .bool _, .float _ | .bool _, .complex .. | .float _, .complex ..
        | .bytes _, .bytearray _ | .bytes _, .mview _ | .set _, .dview .. | .fset _, .dview .. => return .notImpl
        | x, _ => match ← primCmp op a[0]! (cmpPrim a[1]! x) with
          | some r => return .bool r
          | none =>
            if ← bytesWarn.get then warnMixed op x a[1]!
            return .notImpl
    regN t "__repr__" 0 0 fun a => return mkText (← reprV a[0]!)
    if [setT, fsetT].any (isCls t ·) then
      reg t "__repr__" fun a _ => do
        if isCls (typeOf a[0]!) t then return mkText (← reprV a[0]!)
        -- subclasses show their name
        let n ← typeName a[0]!
        return mkText (← withReprGuard a[0]! s!"{n}(...)" <| recurse (units := 2) " while getting the repr of an object" do
          if (← pyLen a[0]!.prim) == 0 then return s!"{n}()"
          -- a list of what the object itself says that it holds
          let es ← (← toArr a[0]!).mapM fun x => do memoryLeft; reprV x
          listed s!"{n}(\{" es "})")
    if [keysT, valuesT, itemsT].any (isCls t ·) then
      regO t "__repr__" 0 fun a => do
        let s ← reprV a[0]!.prim
        if isCls (typeOf a[0]!) t then return mkText s
        -- the views of an `OrderedDict`; `...` in itself
        let own ← clsName t
        let n ← typeName a[0]!
        return mkText (if s.startsWith own then n ++ (s.drop own.length).toString else s)
    if isCls t bytesT then regN t "__str__" 0 0 fun a => return mkText (← strV a[0]!)
    if isCls t bytearrayT then
      let shown (v : Value) : M Value := do
        let s ← reprV v.prim
        if isCls (typeOf v) t then return .str s  -- one form: ASCII
        return mkText ((← typeName v) ++ (s.drop "bytearray".length).toString)
      regO t "__repr__" 0 fun a => shown a[0]!
      regO t "__str__" 0 fun a => do warnBytes "str() on a bytearray instance"; shown a[0]!
    if [listT, dictT, setT, bytearrayT, keysT, itemsT].any (isCls t ·) then regV t "__hash__" .none
    else if !values then regN t "__hash__" 0 0 fun a => return .int (← hashV a[0]!).toInt64.toInt
    let own ← clsName t
    -- the others have the one of `object`
    if [strT, intT, floatT, complexT].any (isCls t ·) then reg t "__format__" fun a kw => do
      if a.size != 2 || !kw.isEmpty then typeError s!"{own}.__format__() takes exactly one argument ({a.size - 1} given)"
      let spec ← strArg a[1]! "__format__() argument"
      -- without a specification the format of an instance of a subclass is its text
      if spec.isEmpty then if a[0]! matches .obj .. then return mkText (← strV a[0]!)
      let name ← if a[0]! matches .obj .. then some <$> typeName a[0]! else pure none
      return mkText (← formatV a[0]!.prim spec name)
  regN strT "__str__" 0 0 fun a => return a[0]!
  for t in containers do
    regN t "__len__" 0 0 fun a => return .int (← pyLen a[0]!)
    let own ← clsName t
    reg t "__iter__" fun a kw => do
      if a.isEmpty then typeError "unbound method __iter__() needs an argument"
      if a.size != 1 || !kw.isEmpty then slotArgs own "__iter__" (a.size - 1) !kw.isEmpty
      heldIter a[0]! (← getIter a[0]!.prim)
    if !isCls t valuesT && !isCls t mviewT then regN t "__contains__" 1 1 fun a => return .bool (← contains a[0]! a[1]!)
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
  | .mod, .str s, _ | .mod, .wide s, _ => return some (mkText (← percent s b false))
  | .mod, .bytes s, _ => return some (.bytes (unLatin1 (← percent (latin1 s) b true)))
  | .mod, .bytearray r, _ => return some (.bytearray (← mkU (unLatin1 (← percent (latin1 (← (r.ref ByteArray).get)) b true))))
  | _, _, _ =>
    if op == .bitOr then if let .dict x := a then if b.prim matches .dict _ then
      let r ← mkU (← rdDict x).copy
      dictUpdate r b
      return some (.dict r)
    if op == .bitOr || op == .bitAnd || op == .sub || op == .bitXor then
      let isView : Value → Bool | .dview k _ => k % 4 != 1 | _ => false
      match a, b with
      | .set r, .set q | .set r, .fset q | .fset r, .set q | .fset r, .fset q =>
        let x := r.ref PSet
        let same := r.addr == q.addr
        let s ← match op with | .bitOr => setOr (← x.get) b same | .bitAnd => setAnd x b same | .sub => setSub x b | _ => setXor x b
        if a matches .fset _ then return some (.fset (← mkU s))
        return some (← newSet s)
      | _, _ =>
        -- views of dicts accept any iterable on the other side, and make a set
        if isView a || isView b then
          if op == .bitAnd then return some (← newSet (← viewAnd a b))
          if op == .bitXor then
            if let .dview k x := a then if let .dview k' y := b then
              if k % 4 == 2 && k' % 4 == 2 then return some (← newSet (← itemsXor x y))
          let c ← mkCell (← viewAsSet a)
          match op with | .bitOr => setUpdate c b | .sub => setMinus c b | _ => setXorUpdate c b
          return some (← newSet (← c.get))
    return none

initialize binHook.set moreOps

end LeanPython.VM
