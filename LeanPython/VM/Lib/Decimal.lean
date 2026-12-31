/- `_decimal`: the classes of CPython's `_decimal.c`; the arithmetic is in `VM/Dec.lean`. -/
import LeanPython.VM.Dec
import LeanPython.VM.Lib.Sysmods
set_option autoImplicit false

namespace LeanPython.VM.DecMod
open LeanPython.VM.Dec (Num Rnd)
abbrev DS := Dec.S
open LeanPython.AST (BinOp CmpOp)
abbrev DCtx := Dec.Ctx

instance : Nonempty Num := ⟨default⟩
initialize decT : Value ← mkCls "decimal" "Decimal"
initialize ctxT : Value ← mkCls "decimal" "Context"
initialize mgrT : Value ← mkCls "decimal" "ContextManager" (final := true)
initialize mixinT : Value ← mkCls "decimal" "SignalDictMixin"
/-- Instances of `SignalDict` show the traps or the flags of a context. -/
structure Sig where
  ctx : Option (Cell DCtx) := none
  traps : Bool := false
instance : Nonempty Sig := ⟨{}⟩
structure CtxObj where
  data : Cell DCtx
  traps : Value
  flags : Value
instance : Nonempty CtxObj := (inferInstance : Nonempty (Cell DCtx)).elim fun c => ⟨⟨c, .none, .none⟩⟩
structure Mgr where
  here : Value
  back : Value
instance : Nonempty Mgr := ⟨⟨.none, .none⟩⟩

/-- What the module creates when it is first imported. -/
structure Env where
  exc : Value := .none
  /-- name, condition, class -/
  signals : Array (String × UInt32 × Value) := #[]
  conds : Array (String × UInt32 × Value) := #[]
  sigDict : Value := .none
  tuple : Value := .none
  rational : Value := .none
  dflt : Value := .none
  basic : Value := .none
  extended : Value := .none
  var : Value := .none
instance : Nonempty Env := ⟨{}⟩
initialize envC : Cell Env ← mkCell {}
initialize ready : Cell Bool ← mkCell false

def isA (v t : Value) : BaseIO Bool := do
  match v with
  | .obj c _ _ => if isCls c t then return true else isSubclassRaw c t
  | _ => return false
def rd (v : Value) : M Num := do
  match v with
  | .obj _ _ (.opq u) => (u.ref Num).get
  | _ => (← payload Num v).get
def ctxObj (v : Value) : M CtxObj := do (← payload CtxObj v).get
def ctxOf (v : Value) : M (Cell DCtx) := do return (← ctxObj v).data

-- ============================================================
-- Contexts
-- ============================================================

def newCtx (cls : Value) (x : DCtx) : M Value := do
  let e ← envC.get
  let data ← mkCell x
  let sd (traps : Bool) : M Value := do
    let v ← call e.sigDict #[]
    (← payload Sig v).set { ctx := some data, traps }
    return v
  mkInst cls ({ data, traps := ← sd true, flags := ← sd false } : CtxObj)
def copyCtx (v : Value) (clear : Bool := false) : M Value := do
  let x ← (← ctxOf v).get
  newCtx ctxT (if clear then { x with status := 0 } else x)
def curV : M Value := do
  let e ← envC.get
  match ← cvarGet? e.var with
  | some v => return v
  | none =>
    let v ← copyCtx e.dflt true
    cvarSet e.var v
    return v
def cur : M (Cell DCtx) := do
  let c ← ctxData (← curCtx.get)
  if let some u := (← c.get).decimal then return u.ref DCtx
  let r ← ctxOf (← curV)
  c.modify ({ · with decimal := some r.ref })
  return r
def setCur (v : Value) : M Unit := do
  if !(← isA v ctxT) then typeError "argument must be a context"
  let e ← envC.get
  cvarSet e.var (← if (← v.is e.dflt) || (← v.is e.basic) || (← v.is e.extended) then copyCtx v true else pure v)
/-- Optional context argument. -/
def ctxArg (v : Value) : M (Cell DCtx) := do
  match v with
  | .unbound | .none => cur
  | _ =>
    if !(← isA v ctxT) then typeError "optional argument must be a context"
    ctxOf v

/-- Record conditions; raise the exception of a trapped one. -/
def addStatus (c : Cell DCtx) (st : UInt32) : M Unit := do
  if st == 0 then return
  if (← c.get).status &&& st != st then c.modify fun x => { x with status := x.status ||| st }
  if st &&& Dec.Malloc != 0 then outOfMemory
  let bad := st &&& (← c.get).traps
  if bad != 0 then
    let e ← envC.get
    let some (_, _, cls) := e.signals.find? (fun (_, f, _) => bad &&& f != 0) | raise "RuntimeError" "internal error in flags_as_exception"
    let l := (e.conds ++ e.signals.extract 1 e.signals.size).filterMap fun (_, f, c) => if bad &&& f != 0 then some c else none
    throw (← call cls #[← mkList l])

def mkDec (x : Num) (cls : Value := decT) : M Value := mkInst cls x
def done (c : Cell DCtx) (r : Num × UInt32) : M Value := do
  addStatus c r.2
  mkDec r.1

def rounds : Array (String × Rnd) := #[(interned "ROUND_UP", .up), (interned "ROUND_DOWN", .down), (interned "ROUND_CEILING", .ceiling), (interned "ROUND_FLOOR", .floor),
  (interned "ROUND_HALF_UP", .halfUp), (interned "ROUND_HALF_DOWN", .halfDown), (interned "ROUND_HALF_EVEN", .halfEven), (interned "ROUND_05UP", .r05up)]
def roundName (r : Rnd) : String := ((rounds.find? (·.2 == r)).map (·.1)).getD "?"
def getRound (v : Value) : M Rnd := do
  if let some s := v.prim.text? then if let some (_, r) := rounds.find? (·.1 == s) then return r
  typeError "valid values for rounding are:\n  [ROUND_CEILING, ROUND_FLOOR, ROUND_UP, ROUND_DOWN,\n   ROUND_HALF_UP, ROUND_HALF_DOWN, ROUND_HALF_EVEN,\n   ROUND_05UP]"

def keyFlag (v : Value) : M UInt32 := do
  match (← envC.get).signals.find? (fun (_, _, c) => isCls c v) with
  | some (_, f, _) => return f
  | none => raise "KeyError" "valid values for signals are:\n  [InvalidOperation, FloatOperation, DivisionByZero,\n   Overflow, Underflow, Subnormal, Inexact, Rounded,\n   Clamped]"
def sig (v : Value) : M (Cell DCtx × Bool) := do
  match ← (← payload Sig v).get with
  | { ctx := some c, traps } => return (c, traps)
  | _ => valueError "invalid signal dict"
def sigVal (v : Value) : M UInt32 := do
  let (c, t) ← sig v
  let x ← c.get
  return if t then x.traps else x.status
def isSig (v : Value) : M Bool := do isA v mixinT
def dictFlags (v : Value) : M UInt32 := do
  let .dict r := v.prim | typeError "argument must be a signal dict"
  let d ← rdDict r
  if d.live != 9 then raise "KeyError" "invalid signal dict"
  let mut f : UInt32 := 0
  for (_, k, c) in (← envC.get).signals do
    let some x ← dictGet? d c | raise "KeyError" "invalid signal dict"
    if ← truthy x then f := f ||| k
  return f
def flagsArg (v : Value) : M UInt32 := do
  match v.prim with
  | .list r => do
    let mut f : UInt32 := 0
    for x in (← rdList r) do f := f ||| (← keyFlag x)
    return f
  | _ => if ← isSig v then sigVal v else dictFlags v

def dictOnly (v : Value) : M UInt32 := do if ← isSig v then sigVal v else dictFlags v

/-- An attribute of a context that is a number: `PyLong_AsSsize_t`, which does not ask for `__index__`. -/
def ctxInt (v : Value) : M Int := do
  if !(v.prim matches .int _ | .bool _) then typeError "an integer is required"
  ssize v
/-- Attributes of a context: name and setter. -/
def setters : List (String × (Cell DCtx → Value → M Unit)) := [
  ("prec", fun c v => do
    let n ← ctxInt v
    if n < 1 || n > Dec.maxPrec then valueError "valid range for prec is [1, MAX_PREC]"
    c.modify ({ · with prec := n.toNat })),
  ("rounding", fun c v => do let r ← getRound v; c.modify ({ · with round := r })),
  ("Emin", fun c v => do
    let n ← ctxInt v
    if n > 0 || n < Dec.minEmin then valueError "valid range for Emin is [MIN_EMIN, 0]"
    c.modify ({ · with emin := n })),
  ("Emax", fun c v => do
    let n ← ctxInt v
    if n < 0 || n > Dec.maxEmax then valueError "valid range for Emax is [0, MAX_EMAX]"
    c.modify ({ · with emax := n })),
  ("capitals", fun c v => do
    let n ← ctxInt v
    if n != 0 && n != 1 then valueError "valid values for capitals are 0 or 1"
    c.modify ({ · with caps := n == 1 })),
  ("clamp", fun c v => do
    let n ← ctxInt v
    if n != 0 && n != 1 then valueError "valid values for clamp are 0 or 1"
    c.modify ({ · with clamp := n == 1 })),
  ("flags", fun c v => do let f ← dictOnly v; c.modify ({ · with status := f })),
  ("traps", fun c v => do let f ← dictOnly v; c.modify ({ · with traps := f }))]
def setAll (c : Cell DCtx) (a : Array Value) : M Unit := do
  -- the traps are set before the flags
  let mut i := 0
  let mut late : M Unit := pure ()
  for (n, f) in setters do
    let v := a[i]!
    i := i + 1
    if v matches .none | .unbound then continue
    if n == "flags" then late := (do let f ← flagsArg v; c.modify ({ · with status := f }))
    else if n == "traps" then (do let f ← flagsArg v; c.modify ({ · with traps := f }))
    else f c v
  late

-- ============================================================
-- Conversions
-- ============================================================

def excName (v : Value) : BaseIO String := do
  let t ← typeOfM v
  match t with
  | .cls r => if (← rdCls r).builtin then qualName t else clsName t
  | _ => clsName t
def noConv {α : Type} (v : Value) : M α := do typeError s!"conversion from {← excName v} to Decimal is not supported"

/-- Decimal or integer operand. -/
def opnd? (v : Value) : M (Option Num) := do
  match v with
  | .int n => return some (Dec.ofInt n)
  | .obj c _ _ => if ← (do return isCls c decT || (← isSubclassRaw c decT)) then return some (← rd v)
  | _ => pure ()
  match v.prim with
  | .int n => return some (Dec.ofInt n)
  | .bool b => return some (Dec.ofInt (if b then 1 else 0))
  | _ => return none
def opnd (v : Value) : M Num := do match ← opnd? v with | some x => return x | none => noConv v

def ofFloat (f : Float) : Num :=
  if f.isNaN then Dec.nan else
    let neg := isNegF f
    if f.isInf then Dec.inf neg else
      let (n, d) := floatRatio f
      let g := Nat.gcd n d
      let k := Nat.log2 (d / g)
      Dec.mk neg (n / g * 5 ^ k) (-k)
/-- Text with ASCII digits; empty when some character cannot be part of a number. -/
def ascii (s : String) (strip : Bool) : String :=
  let s := if strip then String.ofList ((stripBy isSpace s).toList.filter (fun (c : Char) => c != '_')) else s
  if s.all (fun (c : Char) => c.toNat < 128) then s else
    let s := s.map fun (c : Char) => if isSpace c then ' ' else asciiDigit c
    if s.all (fun (c : Char) => c.toNat < 128) then s else ""
def tupleText (v : Value) : M String := do
  let t ← match v.prim with
    | .tuple t => pure t
    | .list r => rdList r
    | _ => typeError "argument must be a tuple or list"
  if t.size != 3 then valueError "argument must be a sequence of length 3"
  let int? (v : Value) : Option Int := match v.prim with | .int n => some n | .bool b => some (if b then 1 else 0) | _ => none
  let sg ← match int? t[0]! with
    | some 0 => pure "+"
    | some 1 => pure "-"
    | _ => valueError "sign must be an integer with the value 0 or 1"
  let (special, e) : String × Int ← match t[2]!.prim with
    | .str "F" => pure ("Inf", 0)
    | .str "n" => pure ("NaN", 0)
    | .str "N" => pure ("sNaN", 0)
    | .str _ | .wide _ => valueError "string argument in the third position must be 'F', 'n' or 'N'"
    | _ => match int? t[2]! with
      | some _ => (do let e ← ssize t[2]!; pure ("", e))
      | none => valueError "exponent must be an integer"
  let bad {α : Type} : M α := valueError "coefficient must be a tuple of digits"
  let ds ← match t[1]!.prim with
    | .tuple t => pure t
    | .list r => rdList r
    | _ => bad
  let mut s := ""
  for d in ds do
    match int? d with
    | some n => if 0 ≤ n && n ≤ 9 then s := s.push (Char.ofNat (48 + n.toNat)) else bad
    | none => bad
  if special == "Inf" then s := ""
  if special == "" then return s!"{sg}{if s.isEmpty then "0" else s}E{e}"
  return sg ++ special ++ s

/-- Exact conversion, by `Decimal(…)`. -/
def exactNum (c : Cell DCtx) (v : Value) : M Num := do
  let settle (r : Num × UInt32) : M Num := do
    let (x, st) := r
    let bad := st &&& (Dec.Inexact ||| Dec.Rounded ||| Dec.Clamped) != 0
    addStatus c ((if bad then st ||| Dec.Invalid else st) &&& Dec.Errors)
    return if bad then Dec.nan else x
  if v matches .unbound then return Dec.mk false 0 0
  if let some x ← opnd? v then return x
  match v.prim with
  | .str s | .wide s => settle (Dec.ofStr (ascii s true) Dec.maxCtx 0)
  | .tuple _ | .list _ => settle (Dec.ofStr (← tupleText v) Dec.maxCtx 0)
  | .float f =>
    addStatus c Dec.FloatOp
    return ofFloat f
  | _ => noConv v
/-- Conversion with rounding, by `Context.create_decimal`. -/
def rounded (c : Cell DCtx) (v : Value) : M Value := do
  let x ← c.get
  if v matches .unbound then return ← mkDec (Dec.mk false 0 0)
  if let some a ← opnd? v then
    if a.isNan && a.n > (if x.clamp then x.prec - 1 else x.prec) then return ← done c (Dec.err Dec.ConvSyntax 0)
    return ← done c (Dec.fix a x 0)
  match v.prim with
  | .str s | .wide s => done c (Dec.ofStr (ascii s false) x 0)
  | .tuple _ | .list _ => done c (Dec.ofStr (← tupleText v) x 0)
  | .float f =>
    addStatus c Dec.FloatOp
    done c (Dec.fix (ofFloat f) x 0)
  | _ => noConv v

def toIntVal (c : Cell DCtx) (a : Num) (r : Rnd) : M Value := do
  if a.isNan then valueError "cannot convert NaN to integer"
  if a.isInf then raise "OverflowError" "cannot convert Infinity to integer"
  if a.c != 0 && a.e > Dec.tooBig then outOfMemory
  let (b, st) := Dec.toInt false a { ← c.get with round := r } 0
  addStatus c st
  let n := if b.c == 0 then 0 else b.c * Dec.p10 b.e.toNat
  return .int (if b.neg then -(n : Int) else n)
def toFloatVal (a : Num) : M Float := do
  if a.isSnan then valueError "cannot convert signaling NaN to float"
  if a.isNan then return if a.neg then -nanF else nanF
  if a.isInf then return if a.neg then -1.0 / 0.0 else 1.0 / 0.0
  if a.c < 9007199254740992 && a.e.natAbs ≤ 22 then
    let m := Float.ofNat a.c
    let p := Float.ofNat (Dec.p10 a.e.natAbs)
    let f := if a.e ≥ 0 then m * p else m / p
    return if a.neg then -f else f
  return (parseFloat? (Dec.toText a)).getD nanF

-- ============================================================
-- Operations shared by `Decimal` and `Context`
-- ============================================================

abbrev Op1 := Num → DCtx → DS Num
abbrev Op2 := Num → Num → DCtx → DS Num
def bool1 : List (String × (Num → DCtx → Bool)) := [
  ("is_finite", fun a _ => a.isFin), ("is_infinite", fun a _ => a.isInf), ("is_nan", fun a _ => a.isNan), ("is_qnan", fun a _ => a.kind == .qnan),
  ("is_signed", fun a _ => a.neg), ("is_snan", fun a _ => a.isSnan), ("is_zero", fun a _ => a.isZero),
  ("is_normal", fun a x => a.isFin && a.c != 0 && a.adj ≥ x.emin), ("is_subnormal", fun a x => a.isFin && a.c != 0 && a.adj < x.emin)]
def ops1 : List (String × Op1) := [
  ("exp", Dec.exp), ("ln", Dec.ln), ("log10", Dec.log10), ("next_minus", Dec.nextMinus), ("next_plus", Dec.nextPlus), ("normalize", Dec.reduce),
  ("sqrt", Dec.sqrt), ("logb", Dec.logb), ("logical_invert", Dec.invert)]
def ops2 : List (String × Op2) := [
  ("compare", Dec.compare false), ("compare_signal", Dec.compare true), ("max", Dec.maxMin false true), ("max_mag", Dec.maxMin true true),
  ("min", Dec.maxMin false false), ("min_mag", Dec.maxMin true false), ("next_toward", Dec.nextToward), ("remainder_near", Dec.remNear),
  ("compare_total", fun a b _ => return Dec.ofInt (Dec.cmpTotal a b)),
  ("compare_total_mag", fun a b _ => return Dec.ofInt (Dec.cmpTotal (a.withNeg false) (b.withNeg false))),
  ("copy_sign", fun a b _ => return a.withNeg b.neg), ("logical_and", Dec.logical (· && ·)), ("logical_or", Dec.logical (· || ·)),
  ("logical_xor", Dec.logical (· != ·)), ("rotate", Dec.rotate), ("scaleb", Dec.scaleb), ("shift", Dec.shift)]
def sameQuantum (a b : Num) : Bool := if a.isFin && b.isFin then a.e == b.e else (a.isNan && b.isNan) || (a.isInf && b.isInf)

/-- Method taking arguments by position or by name, with the messages of an unnamed `PyArg_ParseTupleAndKeywords`. -/
def va (t : Value) (name sg : String) (f : Value → Array Value → M Value) : BaseIO Unit := do
  let g := Thunk.mk fun _ => parseSig sg
  let q := s!"{← clsName t}.{name}"
  reg t name fun a kw => do f a[0]! (← bindSig "function" q g.get (a.extract 1 a.size) kw)
/-- Method of a context with `n` positional arguments. -/
def pos (name : String) (n : Nat) (f : Value → Array Value → M Value) : BaseIO Unit :=
  reg ctxT name fun a kw => do
    if !kw.isEmpty then typeError s!"Context.{name}() takes no keyword arguments"
    if a.size != n + 1 then
      if n == 1 then typeError s!"Context.{name}() takes exactly one argument ({a.size - 1} given)"
      typeError s!"function takes exactly {n} argument{pl n} ({a.size - 1} given)"
    f a[0]! (a.extract 1 a.size)

-- ============================================================
-- Decimal
-- ============================================================

def fmt (v : Value) (a : Array Value) : M Value := do
  let c ← cur
  let x ← c.get
  let some f := a[0]!.prim.text? | typeError "format arg must be str"
  if hasSurr f then discard <| encUtf8 f "strict"
  let n ← rd v
  let some sp := Dec.parseSpec? f x.caps | do
    -- other formats are left to the Python version, as in CPython
    try
      let p ← call (← getattr (← importModule "_pydecimal") "Decimal") #[mkText (Dec.toText n x.caps)]
      return ← callMeth p "__format__" #[a[0]!, ← curV]
    catch e => if ← isExc e "ValueError" then valueError "invalid format string" else throw e
  let mut sp := sp
  let conv (d : Value) (bad : String) : M (String × String × List Nat) := do
    let .dict r := d.prim | typeError "optional argument must be a dict"
    let d ← rdDict r
    let get (k dflt : String) : M String := do
      match ← dictGet? d (mkText k) with
      | none => return dflt
      | some v => match v.prim with | .str s | .wide s => return s | _ => typeError s!"expected str, got {← typeName v}"
    let dot ← get "decimal_point" sp.dot
    let sep ← get "thousands_sep" sp.sep
    let g ← match ← dictGet? d (.lit "grouping") with
      | none => pure sp.grouping
      | some v => match v.prim with
        | .str s | .wide s => pure ((points s).toList)
        | _ => (← toArr v).toList.mapM fun x => do let n : Int ← index x; return n.toNat
    if dot.isEmpty || dot.utf8ByteSize > 4 || sep.utf8ByteSize > 4 || g.any (· > 127) then valueError bad
    return (dot, sep, g)
  if !(a[1]! matches .unbound) then
    let (dot, sep, grouping) ← conv a[1]! "invalid override dict"
    sp := { sp with dot, sep, grouping }
  else if sp.locale then
    -- one character each, in the encoding of `LC_CTYPE` whatever that of `LC_NUMERIC` is
    let l := Ffi.usz (← Ffi.c "localeconv")
    let text (i : USize) : M String := do
      let b ← Ffi.cstrAt (← Ffi.peek (l + i))
      if b.size ≤ 1 && b.data.all (· < 128) then return Ffi.fsDecode b
      let o ← Ffi.room 8
      if (← Ffi.c "mbstowcs" #[.b o, .b (b.push 0), .i 2]) != 1 then
        valueError "invalid decimal point or unsupported combination of LC_CTYPE and LC_NUMERIC"
      return strN (Ffi.u32 o 0)
    sp := { sp with dot := ← text 0, sep := ← text 8, grouping := (← Ffi.cstrAt (← Ffi.peek (l + 16))).data.toList.map (·.toNat) }
  -- the characters of the result, most of which may be zeros; they go through a list
  let ty := sp.type.toLower
  -- what is asked for (`prec`) is written only by `e`, `f` and `%`, of a number; an exponent below what `f` shows is not
  let size := sp.width + n.n + (if !(n.kind matches .fin) then 0 else if ty == 'f' || ty == '%' then n.e.toNat + sp.prec.getD (-n.e).toNat else if ty == 'e' then sp.prec.getD 0 else 0)
  if sp.width ≤ Dec.maxPrec && sp.prec.getD 0 ≤ Dec.maxPrec && size > 0x4000 && n.n + n.e ≤ Dec.tooBig then sizeOk size 100
  match Dec.format n sp x with
  | some s => return mkText s
  | none => valueError "format specification exceeds internal limits of _decimal"

def cmpOp (op : CmpOp) (v w : Value) : M Value := do
  let c ← cur
  let a ← rd v
  let isEq := op == .eq || op == .notEq
  let float (f : Float) : M Num := do
    if !isEq then addStatus c Dec.FloatOp else c.modify fun x => { x with status := x.status ||| Dec.FloatOp }
    return ofFloat f
  let (a, b) ← match ← opnd? w with
    | some b => pure (a, b)
    | none => match w.prim with
      | .float f => pure (a, ← float f)
      | .complex re im => if isEq && im == 0 then pure (a, ← float re) else return .notImpl
      | _ => do
        if !(← isInstance w (← envC.get).rational) then return .notImpl
        let b := Dec.ofInt (← index (← getattr w "numerator"))
        if !a.isFin then pure (a, b) else
          let d ← index (← getattr w "denominator")
          let (r, st) := Dec.mul { a with e := 0 } (Dec.ofInt d) Dec.maxCtx 0
          if st != 0 then valueError "exact conversion for comparison failed"
          pure ({ r with e := a.e }, b)
  if a.isNan || b.isNan then
    if a.isSnan || b.isSnan || !isEq then addStatus c Dec.Invalid
    return .bool (op == .notEq)
  let r := Dec.cmp a b
  return .bool (match op with | .eq => r == 0 | .notEq => r != 0 | .lt => r < 0 | .ltE => r ≤ 0 | .gt => r > 0 | _ => r ≥ 0)

def initDec : BaseIO Unit := do
  let t := decT
  regNew t "value=, context=" (shown := "function") fun cls a => do
    let c ← ctxArg a[1]!
    if isCls cls decT && isCls (typeOf a[0]!) decT then return a[0]!
    mkDec (← exactNum c a[0]!) cls
  let bin (n : String) (f : Op2) : BaseIO Unit := do
    let go (v w : Value) : M Value := do
      let some a ← opnd? v | return .notImpl
      let some b ← opnd? w | return .notImpl
      let c ← cur
      done c (f a b (← c.get) 0)
    reg t s!"__{n}__" fun a _ => go a[0]! a[1]!
    reg t s!"__r{n}__" fun a _ => go a[1]! a[0]!
  bin "add" Dec.add
  bin "sub" Dec.sub
  bin "mul" Dec.mul
  bin "truediv" Dec.div
  bin "floordiv" Dec.divint
  bin "mod" Dec.rem
  let dm (v w : Value) : M Value := do
    let some a ← opnd? v | return .notImpl
    let some b ← opnd? w | return .notImpl
    let c ← cur
    let ((q, r), st) := Dec.divmod a b (← c.get) 0
    addStatus c st
    return .tuple #[← mkDec q, ← mkDec r]
  reg t "__divmod__" fun a _ => dm a[0]! a[1]!
  reg t "__rdivmod__" fun a _ => dm a[1]! a[0]!
  let pw (v w m : Value) : M Value := do
    let some a ← opnd? v | return .notImpl
    let some b ← opnd? w | return .notImpl
    let c ← cur
    if m matches .none | .unbound then return ← done c (Dec.pow a b (← c.get) 0)
    let some m ← opnd? m | return .notImpl
    done c (Dec.powmod a b m (← c.get) 0)
  reg t "__pow__" fun a _ => pw a[0]! a[1]! (a[2]?.getD .none)
  reg t "__rpow__" fun a _ => pw a[1]! a[0]! (a[2]?.getD .none)
  for (n, f) in [("__neg__", Dec.minus), ("__pos__", Dec.plus), ("__abs__", Dec.abs)] do
    reg t n fun a _ => do let c ← cur; done c (f (← rd a[0]!) (← c.get) 0)
  reg t "__bool__" fun a _ => do return .bool !(← rd a[0]!).isZero
  reg t "__int__" fun a _ => do toIntVal (← cur) (← rd a[0]!) .down
  for (n, r) in [("__trunc__", Rnd.down), ("__floor__", .floor), ("__ceil__", .ceiling)] do
    regS t n "" fun v _ => do toIntVal (← cur) (← rd v) r
  reg t "__float__" fun a _ => do return .float (← toFloatVal (← rd a[0]!))
  regS t "__complex__" "" fun v _ => do return .complex (← toFloatVal (← rd v)) 0
  for (n, op) in [("__eq__", CmpOp.eq), ("__ne__", .notEq), ("__lt__", .lt), ("__le__", .ltE), ("__gt__", .gt), ("__ge__", .gtE)] do
    reg t n fun a _ => cmpOp op a[0]! a[1]!
  reg t "__hash__" fun a _ => do
    let x ← rd a[0]!
    if x.isSnan then typeError "Cannot hash a signaling NaN value"
    if x.isNan then return .int ((← idOf a[0]!) / 16)
    return .int (Dec.hash x)
  let text (v : Value) : M String := do return Dec.toText (← rd v) (← (← cur).get).caps
  reg t "__str__" fun a _ => do return mkText (← text a[0]!)
  reg t "__repr__" fun a _ => do return mkText s!"Decimal('{← text a[0]!}')"
  regS t "__reduce__" "" fun v _ => do return .tuple #[typeOf v, .tuple #[mkText (← text v)]]
  regS t "__copy__" "" fun v _ => return v
  regS t "__deepcopy__" "memo, /" fun v _ => return v
  regRaw t "__format__" fun a kw => do fmt a[0]! (← bindSig "function" "Decimal.__format__" (parseSig "fmt, override=, /") (a.extract 1 a.size) kw)
  regS t "__sizeof__" "" fun v _ => do let x ← rd v; return .int (104 + (if x.n > 76 then (x.n + 18) / 19 * 8 else 0) : Nat)
  regGet t "real" fun v => return v
  regGet t "imag" fun _ => mkDec (Dec.mk false 0 0)
  va t "__round__" "ndigits=, /" fun v a => do
    let c ← cur
    let x ← rd v
    if a[0]! matches .unbound then return ← toIntVal c x .halfEven
    if !(a[0]!.prim matches .int _ | .bool _) then typeError "optional arg must be an integer"
    let y ← ssize a[0]!
    done c (Dec.quantize x (Dec.mk false 1 (-y)) (← c.get) 0)
  regSClass t "from_float" "f, /" fun cls a => do
    let x ← match a[0]!.prim with
      | .int n => pure (Dec.ofInt n)
      | .bool b => pure (Dec.ofInt (if b then 1 else 0))
      | .float f => pure (ofFloat f)
      | _ => typeError "argument must be int or float"
    let r ← mkDec x
    if isCls cls decT then return r else call cls #[r]
  regS t "as_tuple" "" fun v _ => do
    let x ← rd v
    let ds := if x.isInf then #[Value.int 0] else if x.n == 0 then #[] else (natText x.c).toList.toArray.map fun c => Value.int (c.toNat - 48 : Nat)
    call (← envC.get).tuple #[.int (if x.neg then 1 else 0), .tuple ds,
      match x.kind with | .inf => .lit "F" | .qnan => .lit "n" | .snan => .lit "N" | .fin => .int x.e]
  regS t "as_integer_ratio" "" fun v _ => do
    let x ← rd v
    if x.isNan then valueError "cannot convert NaN to integer ratio"
    if x.isInf then raise "OverflowError" "cannot convert Infinity to integer ratio"
    if x.c == 0 then return .tuple #[.int 0, .int 1]
    if x.e.natAbs > Dec.tooBig then outOfMemory
    let s (n : Nat) : Value := .int (if x.neg then -(n : Int) else n)
    if x.e ≥ 0 then return .tuple #[s (x.c * Dec.p10 x.e.toNat), .int 1]
    let d := Dec.p10 x.e.natAbs
    let g := Nat.gcd x.c d
    return .tuple #[s (x.c / g), .int (d / g : Nat)]
  -- named operations
  for (n, f) in ops1 do
    va t n "context=" fun v a => do let c ← ctxArg a[0]!; done c (f (← rd v) (← c.get) 0)
  for (n, f) in ops2 do
    va t n "other, context=" fun v a => do
      let c ← ctxArg a[1]!
      done c (f (← rd v) (← opnd a[0]!) (← c.get) 0)
  for (n, f) in bool1 do
    if n == "is_normal" || n == "is_subnormal" then
      va t n "context=" fun v a => do return .bool (f (← rd v) (← (← ctxArg a[0]!).get))
    else regS t n "" fun v _ => do return .bool (f (← rd v) {})
  regS t "is_canonical" "" fun _ _ => return .bool true
  va t "fma" "other, third, context=" fun v a => do
    let c ← ctxArg a[2]!
    done c (Dec.fma (← rd v) (← opnd a[0]!) (← opnd a[1]!) (← c.get) 0)
  va t "same_quantum" "other, context=" fun v a => do
    discard <| ctxArg a[1]!
    return .bool (sameQuantum (← rd v) (← opnd a[0]!))
  let withRound (c : Cell DCtx) (r : Value) : M DCtx := do
    let x ← c.get
    if r matches .none | .unbound then return x else return { x with round := ← getRound r }
  va t "quantize" "exp, rounding=, context=" fun v a => do
    let c ← ctxArg a[2]!
    let x ← withRound c a[1]!
    done c (Dec.quantize (← rd v) (← opnd a[0]!) x 0)
  for (n, ex) in [("to_integral", false), ("to_integral_value", false), ("to_integral_exact", true)] do
    va t n "rounding=, context=" fun v a => do
      let c ← ctxArg a[1]!
      done c (Dec.toInt ex (← rd v) (← withRound c a[0]!) 0)
  regS t "adjusted" "" fun v _ => do let x ← rd v; return .int (if x.isFin then x.adj else 0)
  for n in ["canonical", "conjugate"] do regS t n "" fun v _ => return v
  regS t "radix" "" fun _ _ => mkDec (Dec.ofInt 10)
  regS t "copy_abs" "" fun v _ => do mkDec ((← rd v).withNeg false)
  regS t "copy_negate" "" fun v _ => do mkDec (Dec.negate (← rd v))
  va t "number_class" "context=" fun v a => do return mkText (Dec.className (← rd v) (← (← ctxArg a[0]!).get))
  va t "to_eng_string" "context=" fun v a => do return mkText (Dec.toText (← rd v) (← (← ctxArg a[0]!).get).caps true)

-- ============================================================
-- Context
-- ============================================================

def signalText (f : UInt32) : String :=
  let names := #[(1, "Clamped"), (Dec.IeeeInvalid, "InvalidOperation"), (4, "DivisionByZero"), (0x40, "Inexact"), (0x400, "FloatOperation"),
    (0x800, "Overflow"), (0x1000, "Rounded"), (0x2000, "Subnormal"), (0x4000, "Underflow")]
  let bits := (List.range 15).filterMap fun i =>
    let b : UInt32 := ((1 <<< i : Nat)).toUInt32
    if f &&& b == 0 then none
    else if Dec.IeeeInvalid &&& b != 0 && f &&& Dec.IeeeInvalid &&& (b - 1) != 0 then none
    else (names.find? fun (m, _) => m &&& b != 0).map (·.2)
  "[" ++ ", ".intercalate bits ++ "]"

def initCtx : BaseIO Unit := do
  regNoNew [mgrT]
  let t := ctxT
  let kws := "prec=, rounding=, Emin=, Emax=, capitals=, clamp=, flags=, traps="
  regStatic t "__new__" fun a _ => do
    let some cls := a[0]? | typeError "Context.__new__(): not enough arguments"
    newCtx cls (← match (← envC.get).dflt with | .none => pure { traps := Dec.IeeeInvalid ||| Dec.DivZero ||| Dec.Overflow } | d => (do return { ← (← ctxOf d).get with caps := true }))
  va t "__init__" kws fun v a => do
    setAll (← ctxOf v) a
    return .none
  let get (n : String) (x : DCtx) : Value := match n with
    | "prec" => .int x.prec
    | "rounding" => mkText (roundName x.round)
    | "Emin" => .int x.emin
    | "Emax" => .int x.emax
    | "capitals" => .int (if x.caps then 1 else 0)
    | _ => .int (if x.clamp then 1 else 0)
  for (n, f) in setters do
    let g (v : Value) : M Value := do
      let o ← ctxObj v
      match n with
      | "traps" => return o.traps
      | "flags" => return o.flags
      | _ => return get n (← o.data.get)
    if n != "flags" && n != "traps" then regGet t n g (some fun v x => do
      if x matches .unbound then raise "AttributeError" "context attributes cannot be deleted"
      f (← ctxOf v) x)
  -- `context_getattr`, `context_setattr`: these two are no descriptors
  if let .cls r := t then modCls r ({ · with hasGetattribute := true, hasSetattr := true })
  let base (n : String) : M Value := do return (← lookupMro objectT n).getD .none
  let two (n : Value) : Option String := match n.prim with
    | .str s | .wide s => if s == "traps" then some "traps" else if s == "flags" then some "flags" else none
    | _ => none
  regS t "__getattribute__" "name, /" fun v a => do
    match two a[0]! with
    | some "traps" => return (← ctxObj v).traps
    | some _ => return (← ctxObj v).flags
    | none => call (← base "__getattribute__") #[v, a[0]!]
  regS t "__setattr__" "name, value, /" fun v a => do
    match two a[0]! with
    | some n => for (k, f) in setters do if k == n then f (← ctxOf v) a[1]!
    | none => discard <| call (← base "__setattr__") #[v, a[0]!, a[1]!]
    return .none
  regS t "__delattr__" "name, /" fun v a => do
    if (two a[0]!).isSome then raise "AttributeError" "context attributes cannot be deleted"
    call (← base "__delattr__") #[v, a[0]!]
  reg t "__repr__" fun a _ => do
    let x ← (← ctxOf a[0]!).get
    return mkText s!"Context(prec={x.prec}, rounding={roundName x.round}, Emin={x.emin}, Emax={x.emax}, capitals={if x.caps then 1 else 0}, clamp={if x.clamp then 1 else 0}, flags={signalText x.status}, traps={signalText x.traps})"
  for n in ["copy", "__copy__"] do regS t n "" fun v _ => copyCtx v
  regS t "__reduce__" "" fun v _ => do
    let x ← (← ctxOf v).get
    let l (f : UInt32) : M Value := do mkList ((← envC.get).signals.filterMap fun (_, k, c) => if f &&& k != 0 then some c else none)
    return .tuple #[typeOf v, .tuple #[.int x.prec, mkText (roundName x.round), .int x.emin, .int x.emax,
      .int (if x.caps then 1 else 0), .int (if x.clamp then 1 else 0), ← l x.status, ← l x.traps]]
  regS t "clear_flags" "" fun v _ => do (← ctxOf v).modify ({ · with status := 0 }); return .none
  regS t "clear_traps" "" fun v _ => do (← ctxOf v).modify ({ · with traps := 0 }); return .none
  regS t "Etiny" "" fun v _ => do return .int (← (← ctxOf v).get).etiny
  regS t "Etop" "" fun v _ => do return .int (← (← ctxOf v).get).etop
  regS t "radix" "" fun _ _ => mkDec (Dec.ofInt 10)
  va t "create_decimal" "num=, /" fun v a => do rounded (← ctxOf v) a[0]!
  pos "create_decimal_from_float" 1 fun v a => do
    let c ← ctxOf v
    match a[0]!.prim with
    | .int n => done c (Dec.fix (Dec.ofInt n) (← c.get) 0)
    | .bool b => done c (Dec.fix (Dec.ofInt (if b then 1 else 0)) (← c.get) 0)
    | .float f => done c (Dec.fix (ofFloat f) (← c.get) 0)
    | _ => typeError "argument must be int or float"
  let un (n : String) (f : Op1) : BaseIO Unit := pos n 1 fun v a => do
    let c ← ctxOf v
    done c (f (← opnd a[0]!) (← c.get) 0)
  let bi (n : String) (f : Op2) : BaseIO Unit := pos n 2 fun v a => do
    let c ← ctxOf v
    done c (f (← opnd a[0]!) (← opnd a[1]!) (← c.get) 0)
  for (n, f) in ops1 do un n f
  for (n, f) in ops2 do bi n f
  un "abs" Dec.abs
  un "minus" Dec.minus
  un "plus" Dec.plus
  un "to_integral" (Dec.toInt false)
  un "to_integral_value" (Dec.toInt false)
  un "to_integral_exact" (Dec.toInt true)
  un "_apply" Dec.fix
  un "copy_abs" fun a _ => return a.withNeg false
  un "copy_negate" fun a _ => return Dec.negate a
  pos "copy_decimal" 1 fun _ a => do if ← isA a[0]! decT then return a[0]! else mkDec (← opnd a[0]!)
  bi "add" Dec.add
  bi "subtract" Dec.sub
  bi "multiply" Dec.mul
  bi "divide" Dec.div
  bi "divide_int" Dec.divint
  bi "remainder" Dec.rem
  bi "quantize" Dec.quantize
  pos "divmod" 2 fun v a => do
    let c ← ctxOf v
    let ((q, r), st) := Dec.divmod (← opnd a[0]!) (← opnd a[1]!) (← c.get) 0
    addStatus c st
    return .tuple #[← mkDec q, ← mkDec r]
  va t "power" "a, b, modulo=" fun v a => do
    let c ← ctxOf v
    let x ← opnd a[0]!
    let y ← opnd a[1]!
    if a[2]! matches .none | .unbound then return ← done c (Dec.pow x y (← c.get) 0)
    done c (Dec.powmod x y (← opnd a[2]!) (← c.get) 0)
  pos "fma" 3 fun v a => do
    let c ← ctxOf v
    done c (Dec.fma (← opnd a[0]!) (← opnd a[1]!) (← opnd a[2]!) (← c.get) 0)
  for (n, f) in bool1 do pos n 1 fun v a => do return .bool (f (← opnd a[0]!) (← (← ctxOf v).get))
  for n in ["is_canonical", "canonical"] do
    pos n 1 fun _ a => do
      if !(← isA a[0]! decT) then typeError "argument must be a Decimal"
      return if n == "canonical" then a[0]! else .bool true
  pos "number_class" 1 fun v a => do return mkText (Dec.className (← opnd a[0]!) (← (← ctxOf v).get))
  pos "to_sci_string" 1 fun v a => do return mkText (Dec.toText (← opnd a[0]!) (← (← ctxOf v).get).caps)
  pos "to_eng_string" 1 fun v a => do return mkText (Dec.toText (← opnd a[0]!) (← (← ctxOf v).get).caps true)
  pos "same_quantum" 2 fun _ a => do return .bool (sameQuantum (← opnd a[0]!) (← opnd a[1]!))
  -- signal dictionaries
  let s := mixinT
  regStatic s "__new__" fun a _ => do mkInst a[0]! ({} : Sig)
  reg s "__init__" fun a _ => do (← payload Sig a[0]!).set {}; return .none
  reg s "__len__" fun a _ => do discard <| sig a[0]!; return .int 9
  reg s "__iter__" fun a _ => do discard <| sig a[0]!; getIter (.tuple ((← envC.get).signals.map (·.2.2)))
  reg s "__getitem__" fun a _ => do let f ← sigVal a[0]!; return .bool (f &&& (← keyFlag a[1]!) != 0)
  reg s "__setitem__" fun a _ => do
    let (c, tr) ← sig a[0]!
    let k ← keyFlag a[1]!
    let on ← truthy a[2]!
    let f (x : UInt32) : UInt32 := if on then x ||| k else x &&& ~~~k
    c.modify fun x => if tr then { x with traps := f x.traps } else { x with status := f x.status }
    return .none
  reg s "__delitem__" fun a _ => do discard <| sig a[0]!; valueError "signal keys cannot be deleted"
  reg s "__repr__" fun a _ => do
    let f ← sigVal a[0]!
    return mkText ("{" ++ ", ".intercalate ((← envC.get).signals.toList.map fun (n, k, _) => s!"<class 'decimal.{n}'>:{if f &&& k != 0 then "True" else "False"}") ++ "}")
  regV s "__hash__" .none
  for (n, ne) in [("__eq__", false), ("__ne__", true)] do
    reg s n fun a _ => do
      let f ← sigVal a[0]!
      if ← isSig a[1]! then return .bool ((f == (← sigVal a[1]!)) != ne)
      if a[1]!.prim matches .dict _ then
        let g ← try some <$> dictFlags a[1]! catch e => if (← isExc e "KeyError") || (← isExc e "TypeError") then pure none else throw e
        return match g with | some g => .bool ((f == g) != ne) | none => .notImpl
      return .notImpl
  regS s "copy" "" fun v _ => do
    let f ← sigVal v
    let r ← mkU Dict.empty
    for (_, k, c) in (← envC.get).signals do dictSetR r c (.bool (f &&& k != 0))
    return .dict r
  -- `with localcontext()`
  regS mgrT "__enter__" "" fun v _ => do
    let m ← (← payload Mgr v).get
    setCur m.here
    return m.here
  reg mgrT "__exit__" fun a _ => do setCur (← (← payload Mgr a[0]!).get).back; return .none

/-- Classes and contexts made with the help of Python modules. -/
def setup : M Unit := do
  if ← ready.get then return
  let numbers ← importModule "numbers"
  discard <| callMeth (← getattr numbers "Number") "register" #[decT]
  let ns : M Value := do return .dict (← mkU (Dict.ofStrs [("__module__", Value.lit "decimal")]))
  let mk (name : String) (bases : Array Value) : M Value := do call typeT #[mkText name, .tuple bases, ← ns]
  let exc ← mk "DecimalException" #[excT "ArithmeticError"]
  let clamped ← mk "Clamped" #[exc]
  let roundedE ← mk "Rounded" #[exc]
  let inexact ← mk "Inexact" #[exc]
  let subnormal ← mk "Subnormal" #[exc]
  let underflow ← mk "Underflow" #[inexact, roundedE, subnormal]
  let overflow ← mk "Overflow" #[inexact, roundedE]
  let zero ← mk "DivisionByZero" #[exc, excT "ZeroDivisionError"]
  let fop ← mk "FloatOperation" #[exc, excT "TypeError"]
  let inv ← mk "InvalidOperation" #[exc]
  let signals := #[("InvalidOperation", Dec.IeeeInvalid, inv), ("FloatOperation", Dec.FloatOp, fop), ("DivisionByZero", Dec.DivZero, zero),
    ("Overflow", Dec.Overflow, overflow), ("Underflow", Dec.Underflow, underflow), ("Subnormal", Dec.Subnormal, subnormal),
    ("Inexact", Dec.Inexact, inexact), ("Rounded", Dec.Rounded, roundedE), ("Clamped", Dec.Clamped, clamped)]
  let conds := #[("InvalidOperation", Dec.Invalid, inv), ("ConversionSyntax", Dec.ConvSyntax, ← mk "ConversionSyntax" #[inv]),
    ("DivisionImpossible", Dec.DivImpossible, ← mk "DivisionImpossible" #[inv]),
    ("DivisionUndefined", Dec.DivUndefined, ← mk "DivisionUndefined" #[inv, excT "ZeroDivisionError"]),
    ("InvalidContext", Dec.InvContext, ← mk "InvalidContext" #[inv])]
  let tuple ← callKw (← getattr (← importModule "collections") "namedtuple") #[.lit "DecimalTuple", .lit "sign digits exponent"] #[("module", .lit "decimal")]
  let sigDict ← mk "SignalDict" #[mixinT, ← getattr (← importModule "collections.abc") "MutableMapping"]
  let var ← mkInst contextVarT ({ name := .lit "decimal_context", default := .unbound } : CVar)
  envC.set { exc, signals, conds, sigDict, tuple, rational := ← getattr numbers "Rational", var }
  let dfltC : DCtx := { traps := Dec.IeeeInvalid ||| Dec.DivZero ||| Dec.Overflow }
  let dflt ← newCtx ctxT dfltC
  let basic ← newCtx ctxT { dfltC with prec := 9, round := .halfUp, traps := dfltC.traps ||| Dec.Underflow ||| Dec.Clamped }
  let extended ← newCtx ctxT { prec := 9 }
  envC.modify ({ · with dflt, basic, extended })
  ready.set true

initialize do
  initDec
  initCtx
  defMod "_decimal" do
    setup
    let e ← envC.get
    let f := fnS "decimal"
    let lc ← mkCell #[← f "getcontext" "" fun _ => curV,
      ← f "setcontext" "context, /" fun a => do setCur a[0]!; return .none,
      ← f "localcontext" "ctx=, prec=, rounding=, Emin=, Emax=, capitals=, clamp=, flags=, traps=" fun a => do
        let back ← curV
        let src ← match a[0]! with
          | .none | .unbound => pure back
          | v => (do if ← isA v ctxT then return v else typeError "optional argument must be a context")
        let here ← copyCtx src
        setAll (← ctxOf here) (a.extract 1 a.size)
        mkInst mgrT ({ here, back } : Mgr)]
    return (← lc.get).toList ++ [("Decimal", decT), ("Context", ctxT), ("DecimalTuple", e.tuple), ("DecimalException", e.exc),
      ("DefaultContext", e.dflt), ("BasicContext", e.basic), ("ExtendedContext", e.extended), ("HAVE_CONTEXTVAR", .bool true), ("HAVE_THREADS", .bool true),
      ("MAX_PREC", .int Dec.maxPrec), ("MAX_EMAX", .int Dec.maxEmax), ("MIN_EMIN", .int Dec.minEmin), ("MIN_ETINY", .int Dec.minEtiny),
      ("__name__", .lit "decimal"), ("__version__", .lit "1.70"), ("__libmpdec_version__", .lit "2.5.1"), ("__doc__", .lit "C decimal arithmetic module")] ++
      (e.signals.toList ++ e.conds.toList.drop 1).map (fun (n, _, c) => (n, c)) ++ rounds.toList.map fun (n, _) => (n, mkText n)

end LeanPython.VM.DecMod
