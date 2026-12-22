/- Native parts of the standard library; `Lib/*.py` builds the public modules on top. -/
import LeanPython.VM.NdArray
import LeanPython.VM.Zlib
import LeanPython.VM.Builtins
import LeanPython.VM.Hash
import LeanPython.VM.Regex
import Std.Time
set_option autoImplicit false

namespace LeanPython.VM

def nat (name : String) (lo hi : Nat) (f : Array Value → M Value) : BaseIO (String × Value) := do
  return (name, ← fnV name fun a kw => do
    if !kw.isEmpty then typeError s!"{name}() takes no keyword arguments"
    if a.size < lo || a.size > hi then
      if lo == hi then typeError s!"{name}() takes exactly {if lo == 1 then "one argument" else s!"{lo} arguments"} ({a.size} given)"
      arity name a lo hi
    f a)

def bytesArg (v : Value) : M ByteArray := do
  match ← bytesOf? v with
  | some b => return b
  | none => typeError s!"a bytes-like object is required, not '{← typeName v}'"

-- ============================================================
-- math
-- ============================================================

def isqrtN (n : Nat) : Nat := Hash.iroot 2 n

/-- Natural logarithm of an integer of any size. -/
def logInt (n : Nat) : Float :=
  let b := n.log2
  if b < 1000 then (intToFloat n).log else (ratToFloat false n (1 <<< b)).log + b.toFloat * Float.log 2

def frexp (f : Float) : Float × Int :=
  if f == 0 || f.isNaN || f.isInf then (f, 0) else
  let (_, m, e) := floatParts f
  let b := m.log2 + 1
  let r := ratToFloat false m (1 <<< b)
  (if f < 0 then -r else r, e + b)

def ldexp (f : Float) (n : Int) : Float :=
  if f == 0 || f.isNaN || f.isInf then f else
  let (neg, m, e) := floatParts f
  let e := e + n
  if e > 1100 then (if neg then -1.0 / 0.0 else 1.0 / 0.0) else if e < -1200 then (if neg then -0.0 else 0.0) else
  if e ≥ 0 then ratToFloat neg (m <<< e.toNat) 1 else ratToFloat neg m (1 <<< (-e).toNat)

/-- Lanczos approximation of `lgamma` for `x > 0`. -/
def lgammaPos (x : Float) : Float :=
  let cs : List Float := [676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059,
    12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7]
  let y := x - 1
  let a := (cs.zipIdx.foldl (fun a (c, i) => a + c / (y + i.toFloat + 1)) 0.99999999999980993)
  let t := y + 7.5
  0.5 * (2 * 3.141592653589793 : Float).log + (y + 0.5) * t.log - t + a.log

/-- Exactly rounded sum of finite floats. -/
def fsum (xs : Array Float) : Float :=
  let ps := xs.map floatParts
  let e := ps.foldl (fun a (_, _, e) => min a e) 0
  let n : Int := ps.foldl (fun a (neg, m, x) => let v : Int := m <<< (x - e).toNat; if neg then a - v else a + v) 0
  ratToFloat (n < 0) n.natAbs (1 <<< (-e).toNat)

def mathMod : BaseIO Dict := do
  let domain {α : Type} : M α := valueError "math domain error"
  let f1 (n : String) (f : Float → Float) (ok : Float → Bool := fun _ => true) := nat n 1 1 fun a => do
    let x ← toFloat a[0]!
    if !x.isNaN && !ok x then domain
    let y := f x
    if y.isInf && !x.isInf then raise "OverflowError" "math range error"
    if y.isNaN && !x.isNaN then domain
    return .float y
  let viaSpecial (n sp : String) (f : Float → Float) := nat n 1 1 fun a => do
    match a[0]! with
    | .int n => return .int n
    | .float x => return .int (← floatToInt (f x))
    | v => match ← special v sp with
      | some g => call g #[v]
      | none => return .int (← floatToInt (f (← toFloat v)))
  let logB (v : Value) : M Float := do
    match v.prim with
    | .int n => if n ≤ 0 then domain else return logInt n.toNat
    | _ => let x ← toFloat v; if x ≤ 0 then domain else return x.log
  let nonneg (v : Value) (n : String) : M Nat := do
    let k ← index v
    if k < 0 then valueError s!"{n} must be a non-negative integer"
    return k.toNat
  let expm1 (x : Float) : Float := if x.abs < 1e-5 then x + x * x / 2 + x * x * x / 6 else x.exp - 1
  let log1p (x : Float) : Float := let u := 1 + x; if u == 1 then x else u.log * x / (u - 1)
  let trunc (x : Float) := if x < 0 then x.ceil else x.floor
  let fs := #[
    ← f1 "sqrt" Float.sqrt (· ≥ 0), ← f1 "cbrt" Float.cbrt, ← f1 "exp" Float.exp, ← f1 "exp2" Float.exp2, ← f1 "expm1" expm1,
    ← f1 "log1p" log1p (· > -1), ← f1 "sin" Float.sin, ← f1 "cos" Float.cos, ← f1 "tan" Float.tan,
    ← f1 "asin" Float.asin (·.abs ≤ 1), ← f1 "acos" Float.acos (·.abs ≤ 1), ← f1 "atan" Float.atan,
    ← f1 "sinh" Float.sinh, ← f1 "cosh" Float.cosh, ← f1 "tanh" Float.tanh, ← f1 "asinh" Float.asinh,
    ← f1 "acosh" Float.acosh (· ≥ 1), ← f1 "atanh" Float.atanh (·.abs < 1), ← f1 "fabs" Float.abs,
    ← f1 "degrees" (fun x => x * (180 / 3.141592653589793)), ← f1 "radians" (fun x => x * (3.141592653589793 / 180)),
    ← f1 "lgamma" (fun x => if x > 0 then lgammaPos x else ((3.141592653589793 / (3.141592653589793 * x).sin).abs).log - lgammaPos (1 - x)),
    ← f1 "gamma" (fun x => if x == x.floor && x < 24 then (List.range (x.toUInt64.toNat - 1)).foldl (fun a i => a * (i + 1).toFloat) 1
        else if x > 0 then (lgammaPos x).exp else 3.141592653589793 / ((3.141592653589793 * x).sin * (lgammaPos (1 - x)).exp)) (fun x => !(x ≤ 0 && x == x.floor)),
    ← viaSpecial "floor" "__floor__" Float.floor, ← viaSpecial "ceil" "__ceil__" Float.ceil, ← viaSpecial "trunc" "__trunc__" trunc,
    ← nat "log" 1 2 fun a => do
      let x ← logB a[0]!
      match a[1]? with
      | none => return .float x
      | some b => do let d ← logB b; if d == 0 then zeroDiv "float division by zero" else return .float (x / d),
    ← nat "log2" 1 1 fun a => do
      match a[0]!.prim with
      | .int n => if n ≤ 0 then domain else if n.toNat == 1 <<< n.toNat.log2 then return .float n.toNat.log2.toFloat
                  else return .float (if n.toNat.log2 < 1000 then (intToFloat n).log2 else logInt n.toNat / Float.log 2)
      | v => let x ← toFloat v; if x ≤ 0 then domain else return .float x.log2,
    ← nat "log10" 1 1 fun a => do
      match a[0]!.prim with
      | .int n => if n ≤ 0 then domain else return .float (if n.toNat.log2 < 1000 then (intToFloat n).log10 else logInt n.toNat / Float.log 10)
      | v => let x ← toFloat v; if x ≤ 0 then domain else return .float x.log10,
    ← nat "pow" 2 2 fun a => do
      let x ← toFloat a[0]!
      let y ← toFloat a[1]!
      if (x < 0 && y != y.floor && !y.isInf) || (x == 0 && y < 0) then domain
      let r := Float.pow x y
      if r.isInf && !x.isInf && !y.isInf then raise "OverflowError" "math range error"
      return .float r,
    ← nat "atan2" 2 2 fun a => return .float (Float.atan2 (← toFloat a[0]!) (← toFloat a[1]!)),
    ← nat "fmod" 2 2 fun a => do
      let x ← toFloat a[0]!
      let y ← toFloat a[1]!
      if y == 0 || x.isInf then domain
      if y.isInf then return .float x
      let r := fmodPy x.abs y.abs
      return .float (if x < 0 then -r else r),
    ← nat "remainder" 2 2 fun a => do
      let x ← toFloat a[0]!
      let y ← toFloat a[1]!
      if y == 0 then domain
      let r := fmodPy x.abs y.abs
      let q := ((x.abs - r) / y.abs)
      let r := if 2 * r > y.abs || (2 * r == y.abs && fmodPy q 2 == 1) then r - y.abs else r
      return .float (if x < 0 then -r else r),
    ← nat "modf" 1 1 fun a => do
      let x ← toFloat a[0]!
      if x.isInf then return .tuple #[.float (if x < 0 then -0.0 else 0.0), .float x]
      return .tuple #[.float (x - trunc x), .float (trunc x)],
    ← nat "frexp" 1 1 fun a => do let (m, e) := frexp (← toFloat a[0]!); return .tuple #[.float m, .int e],
    ← nat "ldexp" 2 2 fun a => do
      let r := ldexp (← toFloat a[0]!) (← index a[1]!)
      if r.isInf && !(← toFloat a[0]!).isInf then raise "OverflowError" "math range error"
      return .float r,
    ← nat "copysign" 2 2 fun a => do
      let x := (← toFloat a[0]!).abs
      return .float (if isNegF (← toFloat a[1]!) then -x else x),
    ← nat "isnan" 1 1 fun a => return .bool (← toFloat a[0]!).isNaN,
    ← nat "isinf" 1 1 fun a => return .bool (← toFloat a[0]!).isInf,
    ← nat "isfinite" 1 1 fun a => return .bool (← toFloat a[0]!).isFinite,
    ← nat "gcd" 0 1000 fun a => return .int (← a.foldlM (fun g x => return Nat.gcd g (← index x).natAbs) 0),
    ← nat "lcm" 0 1000 fun a => return .int (← a.foldlM (fun g x => return Nat.lcm g (← index x).natAbs) 1),
    ← nat "isqrt" 1 1 fun a => do
      let n ← index a[0]!
      if n < 0 then valueError "isqrt() argument must be nonnegative"
      return .int (isqrtN n.toNat),
    ← nat "factorial" 1 1 fun a => do
      if a[0]!.prim matches .float _ then typeError "'float' object cannot be interpreted as an integer"
      let n ← index a[0]!
      if n < 0 then valueError "factorial() not defined for negative values"
      return .int ((List.range n.toNat).foldl (fun a i => a * (i + 1)) 1 : Nat),
    ← nat "comb" 2 2 fun a => do
      let n ← nonneg a[0]! "n"
      let k ← nonneg a[1]! "k"
      if k > n then return .int 0
      let k := min k (n - k)
      return .int ((List.range k).foldl (fun a i => a * (n - i) / (i + 1)) 1 : Nat),
    ← nat "perm" 1 2 fun a => do
      let n ← nonneg a[0]! "n"
      let k ← if a.size > 1 && !(a[1]! matches .none) then nonneg a[1]! "k" else pure n
      if k > n then return .int 0
      return .int ((List.range k).foldl (fun a i => a * (n - i)) 1 : Nat),
    ← nat "hypot" 0 1000 fun a => do
      let xs ← a.mapM toFloat
      if xs.any Float.isInf then return .float (1.0 / 0.0)
      let m := xs.foldl (fun a x => if x.abs > a then x.abs else a) 0.0
      if m == 0 then return .float 0
      return .float (m * (fsum (xs.map fun x => (x / m) * (x / m))).sqrt),
    ← nat "fsum" 1 1 fun a => do
      let xs ← (← toArr a[0]!).mapM toFloat
      if xs.any (!·.isFinite) then return .float (xs.foldl (· + ·) 0)
      return .float (fsum xs),
    ← nat "nextafter" 2 2 fun a => do
      let x ← toFloat a[0]!
      let y ← toFloat a[1]!
      if x == y || x.isNaN || y.isNaN then return .float y
      if x == 0 then return .float (if y > 0 then Float.ofBits 1 else -(Float.ofBits 1))
      return .float (Float.ofBits (if (y > x) == (x > 0) then x.toBits + 1 else x.toBits - 1)),
    ← nat "ulp" 1 1 fun a => do
      let x := (← toFloat a[0]!).abs
      return .float (Float.ofBits (x.toBits + 1) - x)]
  return Dict.ofStrs (fs.toList ++ [("pi", .float 3.141592653589793), ("e", .float 2.718281828459045), ("tau", .float 6.283185307179586),
    ("inf", .float (1.0 / 0.0)), ("nan", .float (0.0 / 0.0))])

-- ============================================================
-- re, json
-- ============================================================

initialize reCache : Cell (Std.HashMap (String × Nat) Regex.Prog) ← mkCell {}
/-- Last subject, kept as an array for repeated searches. -/
initialize reText : Cell (String × Array Char) ← mkCell ("", #[])

def reProg (p : String) (fl : Nat) : M Regex.Prog := do
  if let some r := (← reCache.get)[(p, fl)]? then return r
  match Regex.compile p fl with
  | .ok r =>
    reCache.modify fun m => (if m.size > 500 then {} else m).insert (p, fl) r
    return r
  | .error m => valueError m

def reMod : BaseIO Dict := do
  return Dict.ofStrs [
    ← nat "compile" 2 2 fun a => do
      let p ← reProg (← strArg a[0]! "pattern") (← index a[1]!).toNat
      return .tuple #[.int p.groups, ← mkDict (Dict.ofStrs (p.names.map fun (n, i) => (n, .int i))), .int p.flags],
    ← nat "exec" 6 6 fun a => do
      let p ← reProg (← strArg a[0]! "pattern") (← index a[1]!).toNat
      let s ← strArg a[2]! "string"
      let (t, chars) ← reText.get
      let cs ← if t == s && chars.size == s.length then pure chars else do
        let cs := s.toList.toArray
        reText.set (s, cs)
        pure cs
      match Regex.exec cs (← index a[4]!).toNat p (← index a[5]!).toNat (← index a[3]!).toNat with
      | none => return .none
      | some r => return .tuple (r.map fun x => match x with | some (i, j) => .tuple #[.int i, .int j] | none => .none)]

structure JHooks where
  obj : Value
  pairs : Value
  flt : Value
  int : Value

/-- JSON reader; failures raise `ValueError(message, position)`. -/
partial def jsonVal (h : JHooks) (s : Array Char) (i : Nat) : M (Value × Nat) := do
  let i := ws i
  match s[i]? with
  | none => bad "Expecting value" i
  | some '"' => do let (t, j) ← str (i + 1) i ""; return (.str t, j)
  | some '{' => obj (ws (i + 1)) #[] true
  | some '[' => arr (ws (i + 1)) #[]
  | some 't' => word i "true" (.bool true)
  | some 'f' => word i "false" (.bool false)
  | some 'n' => word i "null" .none
  | some 'N' => word i "NaN" (.float (0.0 / 0.0))
  | some 'I' => word i "Infinity" (.float (1.0 / 0.0))
  | some c =>
    if c == '-' && s[i + 1]? == some 'I' then return ← word i "-Infinity" (.float (-1.0 / 0.0))
    let digs (j : Nat) := Id.run do
      let mut j := j
      while (s[j]?.any Char.isDigit) do j := j + 1
      return j
    let a := if c == '-' then i + 1 else i
    let j := digs a
    if j == a then bad "Expecting value" i
    let j := if s[a]! == '0' then a + 1 else j
    let f := if s[j]? == some '.' && (s[j + 1]?.any Char.isDigit) then digs (j + 1) else j
    let e := if s[f]? == some 'e' || s[f]? == some 'E' then
        let k := if s[f + 1]? == some '+' || s[f + 1]? == some '-' then f + 2 else f + 1
        if digs k > k then digs k else f
      else f
    let t := String.ofList (s.extract i e).toList
    if e == j then
      if h.int matches .none then return (.int (t.toInt?.getD 0), e) else return (← call h.int #[.str t], e)
    if h.flt matches .none then return (.float ((parseFloat? t).getD 0), e) else return (← call h.flt #[.str t], e)
where
  bad {α : Type} (m : String) (i : Nat) : M α := do throw (← mkExc (excT "ValueError") #[.str m, .int i])
  ws (i : Nat) : Nat := if s[i]?.any fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r' then ws (i + 1) else i
  word (i : Nat) (w : String) (v : Value) : M (Value × Nat) := do
    if s.extract i (i + w.length) == w.toList.toArray then return (v, i + w.length) else bad "Expecting value" i
  hex4 (i : Nat) : M Nat := do
    match parseInt? ("0x" ++ String.ofList (s.extract i (i + 4)).toList) 16 with
    | some n => if i + 4 ≤ s.size then return n.toNat else bad "Invalid \\uXXXX escape" (i - 1)
    | none => bad "Invalid \\uXXXX escape" (i - 1)
  str (i start : Nat) (acc : String) : M (String × Nat) := do
    match s[i]? with
    | none => bad "Unterminated string starting at" start
    | some '"' => return (acc, i + 1)
    | some '\\' => match s[i + 1]? with
      | none => bad "Unterminated string starting at" start
      | some 'u' => do
        let n ← hex4 (i + 2)
        if 0xD800 ≤ n && n < 0xDC00 && s[i + 6]? == some '\\' && s[i + 7]? == some 'u' then
          let m ← hex4 (i + 8)
          if 0xDC00 ≤ m && m < 0xE000 then return ← str (i + 12) start (acc.push (Char.ofNat (0x10000 + (n - 0xD800) * 1024 + (m - 0xDC00))))
        str (i + 6) start (acc.push (Char.ofNat n))
      | some c => match [('"', '"'), ('\\', '\\'), ('/', '/'), ('b', Char.ofNat 8), ('f', Char.ofNat 12), ('n', '\n'), ('r', '\r'), ('t', '\t')].lookup c with
        | some r => str (i + 2) start (acc.push r)
        | none => bad "Invalid \\escape" i
    | some c => if c.toNat < 32 then bad "Invalid control character at" i else str (i + 1) start (acc.push c)
  arr (i : Nat) (acc : Array Value) : M (Value × Nat) := do
    if s[i]? == some ']' && acc.isEmpty then return (← mkList acc, i + 1)
    let (v, j) ← jsonVal h s i
    let j := ws j
    match s[j]? with
    | some ',' => arr (j + 1) (acc.push v)
    | some ']' => return (← mkList (acc.push v), j + 1)
    | _ => bad "Expecting ',' delimiter" j
  obj (i : Nat) (acc : Array (Value × Value)) (first : Bool) : M (Value × Nat) := do
    if s[i]? == some '}' && first then return (← fin acc, i + 1)
    if s[i]? != some '"' then bad "Expecting property name enclosed in double quotes" i
    let (k, j) ← str (i + 1) i ""
    let j := ws j
    if s[j]? != some ':' then bad "Expecting ':' delimiter" j
    let (v, j) ← jsonVal h s (j + 1)
    let acc := acc.push (.str k, v)
    let j := ws j
    match s[j]? with
    | some ',' => obj (ws (j + 1)) acc false
    | some '}' => return (← fin acc, j + 1)
    | _ => bad "Expecting ',' delimiter" j
  fin (kvs : Array (Value × Value)) : M Value := do
    if !(h.pairs matches .none) then return ← call h.pairs #[← mkList (kvs.map fun (k, v) => .tuple #[k, v])]
    let d ← mkDict (kvs.foldl (fun d (k, v) => match k with | .str k => d.setStr k v | _ => d) Dict.empty)
    if h.obj matches .none then return d else call h.obj #[d]

def jsonQuote (s : String) (ascii : Bool) : String :=
  (s.foldl (fun a c => match c with
    | '"' => a ++ "\\\"" | '\\' => a ++ "\\\\" | '\n' => a ++ "\\n" | '\r' => a ++ "\\r" | '\t' => a ++ "\\t"
    | c =>
      let n := c.toNat
      if n == 8 then a ++ "\\b" else if n == 12 then a ++ "\\f"
      else if n < 32 || (ascii && n > 126 && n < 0x10000) then a ++ "\\u" ++ hexPad n 4
      else if ascii && n ≥ 0x10000 then
        a ++ "\\u" ++ hexPad (0xD800 + (n - 0x10000) / 1024) 4 ++ "\\u" ++ hexPad (0xDC00 + (n - 0x10000) % 1024) 4
      else a.push c) "\"").push '"'

def jsonMod : BaseIO Dict := do
  return Dict.ofStrs [
    ← nat "quote" 2 2 fun a => return .str (jsonQuote (← strArg a[0]! "string") (← truthy a[1]!)),
    ← nat "parse" 6 6 fun a => do
      let s := (← strArg a[0]! "JSON text").toList.toArray
      let h : JHooks := ⟨a[1]!, a[2]!, a[3]!, a[4]!⟩
      let (v, i) ← jsonVal h s (← index a[5]!).toNat
      return .tuple #[v, .int i]]

-- ============================================================
-- Operating system
-- ============================================================

/-- Run host I/O on `path`, raising `OSError` with an errno. -/
def osIO {α : Type} (path : String) (x : IO α) : M α := do
  match ← (x.toBaseIO : BaseIO _) with
  | .ok a => return a
  | .error e =>
    let isDir ← (System.FilePath.mk path).isDir
    let (n, m) : Int × String := match e with
      | .noFileOrDirectory .. => (2, "No such file or directory")
      | .alreadyExists .. => (17, "File exists")
      | .permissionDenied .. => (13, "Permission denied")
      | .inappropriateType .. => if isDir then (21, "Is a directory") else (20, "Not a directory")
      | .unsatisfiedConstraints .. => (39, "Directory not empty")
      | .resourceBusy .. => (16, "Device or resource busy")
      | .invalidArgument .. => (22, "Invalid argument")
      | _ => (5, toString e)
    throw (← call (excT "OSError") #[.int n, .str m, .str path])

def osMod : BaseIO Dict := do
  let p1 (n : String) (f : String → M Value) := nat n 1 1 fun a => do f (← strArg a[0]! "path")
  let two (n : String) (f : String → ByteArray → M Value) := nat n 2 2 fun a => do f (← strArg a[0]! "path") (← bytesArg a[1]!)
  let meta? (p : String) : BaseIO (Option IO.FS.Metadata) := return (← (System.FilePath.mk p).metadata.toBaseIO).toOption
  return Dict.ofStrs [
    ← nat "getcwd" 0 0 fun _ => return .str (← io IO.currentDir).toString,
    ← nat "getenv" 1 1 fun a => return ((← IO.getEnv (← strArg a[0]! "name")).map .str).getD .none,
    ← nat "environ" 0 0 fun _ => do
      let b ← try io (IO.FS.readBinFile "/proc/self/environ") catch _ => pure .empty
      let mut d := Dict.empty
      for l in (← decodeB b "utf-8" "replace").splitOn "\x00" do
        match l.splitOn "=" with
        | k :: v@(_ :: _) => if !k.isEmpty then d := d.setStr k (.str ("=".intercalate v))
        | _ => pure ()
      mkDict d,
    ← nat "getpid" 0 0 fun _ => return .int (← IO.Process.getPID).toNat,
    ← p1 "listdir" fun p => do mkList ((← osIO p (System.FilePath.mk p).readDir).map fun e => .str e.fileName),
    ← p1 "stat" fun p => do
      match ← meta? p with
      | none => return .none
      | some m =>
        let k := match m.type with | .dir => "dir" | .file => "file" | .symlink => "link" | _ => "other"
        return .tuple #[.str k, .int m.byteSize.toNat, .float (Float.ofInt m.modified.1 + m.modified.2.toNat.toFloat / 1e9)],
    ← p1 "mkdir" fun p => do osIO p (IO.FS.createDir p); return .none,
    ← p1 "rmdir" fun p => do osIO p (IO.FS.removeDir p); return .none,
    ← p1 "remove" fun p => do osIO p (IO.FS.removeFile p); return .none,
    ← p1 "realpath" fun p => return .str (← osIO p (IO.FS.realPath p)).toString,
    ← nat "rename" 2 2 fun a => do
      let p ← strArg a[0]! "path"
      osIO p (IO.FS.rename p (← strArg a[1]! "path"))
      return .none,
    ← p1 "read" fun p => do
      if ← (System.FilePath.mk p).isDir then throw (← call (excT "OSError") #[.int 21, .str "Is a directory", .str p])
      return .bytes (← osIO p (IO.FS.readBinFile p)),
    ← two "write" fun p b => do osIO p (IO.FS.writeBinFile p b); return .none,
    ← two "append" fun p b => do osIO p (IO.FS.withFile p .append fun h => h.write b); return .none,
    ← nat "urandom" 1 1 fun a => do return .bytes (← io (IO.getRandomBytes (← index a[0]!).toNat.toUSize)),
    ← nat "write_fd" 2 2 fun a => do
      let s ← strArg a[1]! "text"
      if (← index a[0]!) == 1 then writeOut s else writeErr s
      return .none,
    ← nat "write_raw" 1 1 fun a => do io do (← IO.getStdout).write (← match a[0]! with | .bytes b => pure b | _ => pure .empty); return .none,
    ← nat "flush" 0 0 fun _ => do io (do (← IO.getStdout).flush); return .none,
    ← nat "readline" 0 0 fun _ => return .str (← io do (← IO.getStdin).getLine),
    ← nat "run" 3 3 fun a => do
      let args ← strsOf a[0]!
      let cwd := match a[1]! with | .str s => some (System.FilePath.mk s) | _ => none
      let input := match a[2]! with | .str s => some s | _ => none
      let r ← osIO args[0]! (IO.Process.output { cmd := args[0]!, args := args.extract 1 args.size, cwd } input)
      return .tuple #[.int r.exitCode.toNat, .str r.stdout, .str r.stderr]]

def timeMod : BaseIO Dict := do
  return Dict.ofStrs [
    ← nat "time_ns" 0 0 fun _ => do
      let t ← io Std.Time.Timestamp.now
      return .int t.toNanosecondsSinceUnixEpoch.toInt,
    ← nat "monotonic_ns" 0 0 fun _ => return .int (← IO.monoNanosNow),
    ← nat "sleep" 1 1 fun a => do
      let s ← toFloat a[0]!
      if s < 0 then valueError "sleep length must be non-negative"
      io (IO.sleep (s * 1000).ceil.toUInt64.toUInt32)
      return .none]

/-- Bits of a float at 2, 4 or 8 bytes, as an integer. -/
def packFloat (f : Float) (n : Nat) : M Int := do
  if n == 8 then return f.toBits.toNat
  if n == 4 then
    let r := f.toFloat32
    if r.isInf && !f.isInf then raise "OverflowError" "float too large to pack with f format"
    return r.toBits.toNat
  -- half precision
  let s := if isNegF f then 0x8000 else 0
  if f.isNaN then return s + 0x7E00
  if f.isInf then return s + 0x7C00
  let (_, m, e) := floatParts f
  let q (sh : Int) : Nat := if e + sh ≥ 0 then m <<< (e + sh).toNat else divRound m (1 <<< (-(e + sh)).toNat)
  if m == 0 then return s
  let ex : Int := e + m.log2
  if ex < -14 then return s + q 24
  let r := q (10 - ex)
  let v := ((ex + 15) * 1024 : Int) + r - 1024
  if v ≥ 0x7C00 then raise "OverflowError" "float too large to pack with e format"
  return s + v

def structMod : BaseIO Dict := do
  return Dict.ofStrs [
    ← nat "float_bits" 2 2 fun a => return .int (← packFloat (← toFloat a[0]!) (← index a[1]!).toNat),
    ← nat "bits_float" 2 2 fun a => do
      let b := (← index a[0]!).toNat
      match ← index a[1]! with
      | 8 => return .float (Float.ofBits b.toUInt64)
      | 4 => return .float (Float32.ofBits b.toUInt32).toFloat
      | _ =>
        let e := (b >>> 10) % 32
        let m := b % 1024
        let v := if e == 31 then (if m == 0 then 1.0 / 0.0 else 0.0 / 0.0)
          else if e == 0 then ldexp m.toFloat (-24) else ldexp (1024 + m).toFloat ((e : Int) - 25)
        return .float (if b ≥ 0x8000 then -v else v)]

def sysMod : BaseIO Dict := do
  return Dict.ofStrs [
    ("modules", .dict sysModules), ("path", .list searchPath), ("argv", ← mkList #[.str ""]),
    ← nat "exit" 0 1 fun a => do throw (← mkExc (excT "SystemExit") a),
    ← nat "getrecursionlimit" 0 0 fun _ => return .int (← recLimit.get),
    ← nat "setrecursionlimit" 1 1 fun a => do recLimit.set (← index a[0]!).toNat; return .none,
    ← nat "intern" 1 1 fun a => return a[0]!,
    ← nat "getsizeof" 1 2 fun _ => return .int 56,
    ← nat "getrefcount" 1 1 fun _ => return .int 2,
    ← nat "exc_info" 0 0 fun _ => do
      match ← curExc.get with
      | .none => return .tuple #[.none, .none, .none]
      | e => return .tuple #[typeOf e, e, (← getattr? e "__traceback__").getD .none],
    ← nat "exception" 0 0 fun _ => curExc.get,
    ← nat "_register_stdout" 1 1 fun a => do stdoutObj.set a[0]!; return .none]

/-- The frame `n` calls above the running one, with its current line. -/
def frameAt (n : Nat) : M (Option (Frame × Nat)) := do
  let some f ← curFrame.get | return none
  let mut f := f
  let mut l ← curLine.get
  for _ in [0:n] do
    let some b := f.back | return none
    l := f.callLine
    f := b
  return some (f, l)

/-- Make methods copied from class `old` to `new` see `new` as their `__class__`. -/
partial def rebindClass (old new : Value) : M Unit := do
  let .cls r := new | return
  for e in (← rdDict (← (r.ref ClassData).get).ns).entries do fix e.v
where
  fix (v : Value) : M Unit := do match v with
    | .func r =>
      for c in (← (r.ref FuncData).get).caps do
        if let .cell r := c then
          if (← (r.ref Value).get).is old then (r.ref Value).set new
    | .prop a b c => fix a; fix b; fix c
    | .staticm f | .classm f => fix f
    | _ => return

def toolsMod : BaseIO Dict := do
  return Dict.ofStrs [
    ← nat "format_exception" 1 1 fun a => return .str (← formatExc a[0]!),
    ← nat "caller_globals" 1 1 fun a => do
      match ← frameAt (← index a[0]!).toNat with | some (f, _) => return .dict f.globals | none => raise "ValueError" "call stack is not deep enough",
    ← nat "frame" 1 1 fun a => do
      match ← frameAt (← index a[0]!).toNat with
      | some (f, l) => return .tuple #[.dict f.globals, .str f.name, .str f.file, .int l, ← localsOf f]
      | none => return .none,
    ← nat "new_frame" 6 6 fun a => return ← newFrame a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!,
    ← nat "frame_types" 0 0 fun _ => return .tuple #[tracebackT, frameT, codeT],
    ← nat "inflate" 2 2 fun a => do
      match Zlib.inflate (← bytesArg a[0]!) (← index a[1]!).toNat with
      | .ok (o, n) => return .tuple #[.bytes o, .int n]
      | .error .short => return .none
      | .error (.bad m) => return .str m,
    ← nat "deflate" 2 2 fun a => return .bytes (Zlib.deflate (← bytesArg a[0]!) (← index a[1]!).toNat),
    ← nat "adler32" 2 2 fun a => return .int (Zlib.adler32 (← bytesArg a[0]!) (← index a[1]!).toNat.toUInt32).toNat,
    ← nat "blake2" 4 4 fun a => return .bytes (Hash.blake2 (← truthy a[0]!) (← bytesArg a[1]!) (← bytesArg a[2]!) (← truthy a[3]!)),
    ← nat "romix" 3 3 fun a => return .bytes (Hash.roMix (← bytesArg a[0]!) (← index a[1]!).toNat (← index a[2]!).toNat),
    ← nat "np_scalar_op" 4 4 NdArray.scalarOp,
    ← nat "np_getitem" 1 1 NdArray.getitemM,
    ← nat "np_setitem" 1 1 NdArray.setitemM,
    ← nat "np_vector" 4 4 NdArray.vector,
    ← nat "np_take" 2 2 NdArray.take,
    ← nat "np_put" 3 3 NdArray.put,
    ← nat "np_matmul" 6 6 NdArray.matmul,
    ← nat "embedded_names" 0 0 fun _ => do
      return .tuple ((((← embedded.get).toList.map (·.1)) ++ (← natives.get).toList.map (·.1)).toArray.map .str),
    ← nat "exc_group_base" 0 0 fun _ => return excT "BaseExceptionGroup",
    ← nat "rebind_class" 2 2 fun a => do rebindClass a[0]! a[1]!; return .none,
    ← nat "headline" 1 1 fun a => return .str (← formatExc.headline a[0]!),
    ← nat "digest" 3 3 fun a => do
      match Hash.digest (← strArg a[0]! "name") (← index a[1]!).toNat (← bytesArg a[2]!) with
      | some b => return .bytes b
      | none => valueError s!"unsupported hash type {← strV a[0]!}",
    ← nat "isidentifier" 1 1 fun a => return .bool (isIdentS (← strArg a[0]! "name")),
    ← nat "gen_state" 1 1 fun a => getattr a[0]! "_state"]

initialize natives.modify fun m =>
  [("math", mathMod), ("_re", reMod), ("_json", jsonMod), ("_os", osMod), ("_time", timeMod), ("_struct", structMod), ("sys", sysMod),
   ("_tools", toolsMod)].foldl (fun m (k, v) => m.insert k v) m

initialize
  initNum
  initStr
  initBytes
  initContainers
  initProtocols
  initObject
  initExc
  initBuiltins
  modDict sysModules (·.setStr "builtins" (.module builtinsD))

end LeanPython.VM
