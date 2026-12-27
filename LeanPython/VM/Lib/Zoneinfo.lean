/- `_zoneinfo`: a port of CPython's `_zoneinfo.c`. -/
import LeanPython.VM.Lib.Datetime
set_option autoImplicit false

namespace LeanPython.VM.ZoneMod
open DtMod

/-- What applies during a period: offset in seconds, then the objects handed out. -/
structure Info where
  off : Int := 0
  utcoff : Value := .none
  dstoff : Value := .none
  name : Value := .none
instance : Inhabited Info := ⟨{}⟩

/-- When a rule of a TZ string applies; `t` is the time of day in seconds. -/
inductive Day where
  | cal (month week day t : Int)
  | day (julian : Bool) (day t : Int)

structure Rule where
  std : Info := {}
  /-- Summer time, its start and its end. -/
  dst : Option (Info × Day × Day) := none
instance : Inhabited Rule := ⟨{}⟩

inductive Source where | nocache | cache | file
deriving BEq

structure Zone where
  key : Value := .none
  fileRepr : String := ""
  source : Source := .nocache
  utc : Array Int := #[]
  /-- Transitions in local time, for `fold=0` and `fold=1`. -/
  wall0 : Array Int := #[]
  wall1 : Array Int := #[]
  infos : Array Info := #[]
  before : Info := {}
  after : Rule := {}
  fixed : Bool := false
instance : Nonempty Zone := ⟨{}⟩

-- ============================================================
-- TZ strings
-- ============================================================

abbrev P := StateT Nat Option

def digits (b : ByteArray) (min max : Nat) : P Int := do
  let mut v : Int := 0
  for i in [0:max] do
    let c := at! b (← get)
    if !isDig c then if i < min then failure else return v
    v := v * 10 + (c.toNat - 48 : Nat)
    modify (· + 1)
  return v

def eat (b : ByteArray) (c : Char) : P Bool := do
  if at! b (← get) == c.toUInt8 then modify (· + 1); return true else return false

def isAl (c : UInt8) : Bool := (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122)

partial def abbr (b : ByteArray) : P String := do
  let i ← get
  let quoted := at! b i == 60
  let ok (c : UInt8) : Bool := isAl c || (quoted && (isDig c || c == 43 || c == 45))
  let rec scan (j : Nat) : Nat := if ok (at! b j) then scan (j + 1) else j
  let i := if quoted then i + 1 else i
  let j := scan i
  if quoted then if at! b j != 62 then failure
  if !quoted && i == j then failure
  set (if quoted then j + 1 else j)
  return String.ofList ((b.extract i j).toList.map fun c => Char.ofNat c.toNat)

/-- `[+-]h[hh][:mm[:ss]]`: hours and the whole in seconds. -/
def clock (b : ByteArray) : P (Int × Int) := do
  let sign : Int ← if ← eat b '-' then pure (-1) else do discard <| eat b '+'; pure 1
  let h ← digits b 1 3
  let mut s := h * 3600
  if ← eat b ':' then
    s := s + (← digits b 2 2) * 60
    if ← eat b ':' then s := s + (← digits b 2 2)
  return (sign * h, sign * s)

def offset (b : ByteArray) : P Int := do
  let (h, s) ← clock b
  if h > 24 || h < -24 then failure
  return -s

def rule (b : ByteArray) : P Day := do
  let time : P Int := do
    if !(← eat b '/') then return 7200
    let (h, s) ← clock b
    if h < -167 || h > 167 then failure
    return s
  if ← eat b 'M' then
    let m ← digits b 1 2
    if !(← eat b '.') then failure
    let w ← digits b 1 1
    if !(← eat b '.') then failure
    let d ← digits b 1 1
    let t ← time
    if m < 1 || m > 12 || w < 1 || w > 5 || d > 6 then failure
    return .cal m w d t
  let julian ← eat b 'J'
  let d ← digits b 1 3
  let t ← time
  if d < (if julian then 1 else 0) || d > 365 then failure
  return .day julian d t

/-- Seconds since 1970 in local time of the transition in year `y`. -/
def Day.at (d : Day) (y : Int) : Int :=
  match d with
  | .cal m w d t =>
    let first := (toOrd y m 1 + 6) % 7
    let k := (d - (first + 1)) % 7 + 1 + (w - 1) * 7
    let k := if k > monthDays y m then k - 7 else k
    (toOrd y m k - 719163) * 86400 + t
  | .day julian d t =>
    let d := if julian && d ≥ 59 && isLeap y then d + 1 else d
    (toOrd y 1 1 - 719163 - 1 + d) * 86400 + t

def info (off dst : Int) (name : Value) : M Info := do
  return { off, utcoff := ← mkDelta 0 off 0, dstoff := ← mkDelta 0 dst 0, name }

def parseTz (v : Value) : M Rule := do
  let .bytes b := v.prim | typeError s!"expected bytes, {← typeName v} found"
  let bad {α : Type} (what : String) : M α := do valueError s!"{what} {← reprV v}"
  let run {α : Type} (p : P α) (i : Nat) (what : String) : M (α × Nat) := do
    match p.run i with | some r => return r | none => bad what
  let (std, i) ← run (abbr b) 0 "Invalid STD format in"
  let (so, i) ← run (offset b) i "Invalid STD offset in"
  let s ← info so 0 (mkText std)
  if at! b i == 0 then return { std := s }
  let (dst, i) ← run (abbr b) i "Invalid DST format in"
  let (d, i) ← if at! b i == 44 then pure (so + 3600, i) else run (offset b) i "Invalid DST offset in"
  let next (i : Nat) : M (Day × Nat) := do
    if at! b i != 44 then bad "Missing transition rules in TZ string:"
    run (rule b) (i + 1) "Malformed transition rule in TZ string:"
  let (start, i) ← next i
  let (stop, i) ← next i
  if at! b i != 0 then bad "Extraneous characters at end of TZ string:"
  return { std := s, dst := some (← info d (d - so) (mkText dst), start, stop) }

-- ============================================================
-- Zone data
-- ============================================================

/-- Amount of summer time of each period, guessed from the offsets around it. -/
def dstOffsets (idx : Array Nat) (off : Array Int) (isdst : Array Bool) : Array Int := Id.run do
  let n := off.size
  let mut r := Array.replicate n (0 : Int)
  for i in [1:idx.size] do
    let k := idx[i]!
    if !isdst[k]! || r[k]! != 0 then continue
    let p := idx[i - 1]!
    let mut d := if isdst[p]! then 0 else off[k]! - off[p]!
    if d == 0 && k + 1 < n then
      let some q := idx[i + 1]? | continue
      if isdst[q]! then continue
      d := off[k]! - off[q]!
    r := r.set! k d
  for k in [0:n] do if isdst[k]! && r[k]! == 0 then r := r.set! k 3600
  return r

def load (common file : Value) : M Zone := do
  let data ← callMeth common "load_data" #[file]
  let .tuple data := data | typeError s!"Invalid data result type: {← reprV data}"
  let seq (i : Nat) : M (Array Value) := do
    match data[i]? with
    | some (.tuple a) => return a
    | some _ => raise "SystemError" "bad argument to internal function"
    | none => indexError "tuple index out of range"
  let utc ← (← seq 1).mapM index
  let off ← (← seq 2).mapM index
  let n := off.size
  let idx0 ← seq 0
  if idx0.size < utc.size then indexError "tuple index out of range"
  let idx ← (idx0.extract 0 utc.size).mapM fun v => do
    let k ← index v
    if k < 0 || k ≥ n then valueError s!"Invalid transition index found while reading TZif: {k}"
    return k.toNat
  let isdst ← (← seq 3).mapM truthy
  let names ← seq 4
  if isdst.size < n || names.size < n then indexError "tuple index out of range"
  let dst := dstOffsets idx off isdst
  let mut tt := #[]
  for k in [0:n] do tt := tt.push (← info off[k]! dst[k]! names[k]!)
  -- local times: with the larger offset of both sides for `fold=0`, the smaller for `fold=1`
  let mut wall0 := #[]
  let mut wall1 := #[]
  for i in [0:utc.size] do
    let a := off[if i == 0 then 0 else idx[i - 1]!]!
    let b := off[idx[i]!]!
    wall0 := wall0.push (utc[i]! + max a b)
    wall1 := wall1.push (utc[i]! + min a b)
  let before := (((List.range n).find? fun k => !isdst[k]!).map fun k => tt[k]!).getD (tt[0]?.getD {})
  let tz := data[5]?.getD .none
  let after ← if ← truthy tz then parseTz tz else do
    if n == 0 then valueError "No time zone information found."
    let t := tt[idx.back?.getD (n - 1)]!
    pure { std := { t with } }
  let fixed ← if n > 1 || after.dst.isSome then pure false
    else match tt[0]? with
      | none => pure true
      | some t => pure (t.off == after.std.off && (← eqv t.dstoff after.std.dstoff) && (← eqv t.name after.std.name))  -- read anyway: durations and names
  return { utc, wall0, wall1, infos := idx.map (tt[·]!), before, after, fixed }

-- ============================================================
-- Queries
-- ============================================================

/-- Number of values up to and including `v`. -/
partial def bisect (a : Array Int) (v : Int) (lo hi : Nat) : Nat :=
  if lo < hi then
    let m := (lo + hi) / 2
    if a[m]! > v then bisect a v lo m else bisect a v (m + 1) hi
  else hi

/-- Seconds since 1970 of the date and time as written, the year and `fold`. -/
def stamp (v : Value) : M (Int × Int × Bool) := do
  if isCls (typeOf v) dtT then
    let x ← dt v
    return ((toOrd x.y x.mo x.d - 719163) * 86400 + x.h * 3600 + x.mi * 60 + x.s, x.y, x.fold)
  let n (a : String) : M Int := do index (← getattr v a)
  let ord ← index (← callMeth v "toordinal" #[])
  let s := (ord - 719163) * 86400 + (← n "hour") * 3600 + (← n "minute") * 60 + (← n "second")
  if ← isA v dtT then
    let x ← dt v
    return (s, x.y, x.fold)
  return (s, ← n "year", (← n "fold") != 0)

def within (t a b : Int) : Bool := if a < b then t ≥ a && t < b else t < b || t ≥ a

def Rule.local (r : Rule) (t y : Int) (fold : Bool) : Info :=
  match r.dst with
  | none => r.std
  | some (d, a, b) =>
    let diff := d.off - r.std.off
    let (a, b) := (a.at y, b.at y)
    let (a, b) := if fold == (diff ≥ 0) then (a, b - diff) else (a + diff, b)
    if within t a b then d else r.std

def Rule.utc (r : Rule) (t y : Int) : Info × Bool :=
  match r.dst with
  | none => (r.std, false)
  | some (d, a, b) =>
    let diff := d.off - r.std.off
    let a := a.at y - r.std.off
    let b := b.at y - d.off
    let (x, z) := if diff > 0 then (b, b + diff) else (a, a - diff)
    (if within t a b then d else r.std, t ≥ x && t < z)

def Zone.find (z : Zone) (v : Value) : M Info := do
  if v matches .none then return if z.fixed then z.after.std else {}
  let (t, y, fold) ← stamp v
  let w := if fold then z.wall1 else z.wall0
  let n := w.size
  if n != 0 && t < w[0]! then return z.before
  if n == 0 || t > w[n - 1]! then return z.after.local t y fold
  return z.infos[bisect w t 0 n - 1]!

def fromUtc (z : Zone) (self v : Value) : M Value := do
  if !(← isA v dtT) then typeError "fromutc: argument must be a datetime"
  let x ← dt v
  if !(← x.tz.is self) then valueError "fromutc: dt.tzinfo is not self"
  let (t, y, _) ← stamp v
  let n := z.utc.size
  let prev (i : Nat) : Info := if i == 0 then z.before else z.infos[i - 1]!
  let (tt, fold) :=
    if n != 0 && t < z.utc[0]! then (z.before, false)
    else if n == 0 || t > z.utc[n - 1]! then
      let (tt, fold) := z.after.utc t y
      if n == 0 then (tt, fold) else
      let diff := (prev (n - 1)).off - tt.off
      (tt, fold || (diff > 0 && t < z.utc[n - 1]! + diff))
    else
      let i := bisect z.utc t 0 n - 1
      let tt := z.infos[i]!
      (tt, (prev i).off - tt.off > t - z.utc[i]!)
  if isCls (typeOf v) dtT then
    newDt { ← addDelta x (← td tt.utcoff) 1 with fold }
  else
    let r ← binop .add v tt.utcoff
    if !fold then return r
    if isCls (typeOf r) dtT then newDt { ← dt r with fold := true }
    else callKw (← getattr r "replace") #[] #[("fold", .int 1)]

-- ============================================================
-- The module
-- ============================================================

/-- State of one instance of the module. -/
structure St where
  /-- Zones used last, most recent first. -/
  strong : Array (Value × Value) := #[]
deriving Inhabited

def zone (v : Value) : M (Cell Zone) := payload Zone v

def initMod : M (List (String × Value)) := do
  let t ← mkCls "zoneinfo" "ZoneInfo" tzT (weak := true)
  giveOwn t "__getattribute__"
  let findFile ← getattr (← importModule "zoneinfo._tzpath") "find_tzfile"
  let ioOpen ← getattr (← importModule "io") "open"
  let common ← importModule "zoneinfo._common"
  let newCache : M Value := do call (← getattr (← importModule "weakref") "WeakValueDictionary") #[]
  let weak ← newCache
  let st ← mkCell ({} : St)
  let cacheOf (cls : Value) : M Value := do if isCls cls t then return weak else getattr cls "_weak_cache"
  let inStrong (key : Value) : M (Option Nat) := do
    let a := (← st.get).strong
    for h : i in [0:a.size] do if ← eqv key a[i].1 then return some i
    return none
  let eject (i : Nat) : M Unit := st.modify fun s => { s with strong := s.strong.extract 0 i ++ s.strong.extract (i + 1) s.strong.size }
  let fresh (cls key : Value) (source : Source) : M Value := do
    let path ← call findFile #[key]
    let file ← if path matches .none then callMeth common "load_tzdata" #[key] else call ioOpen #[path, .str "rb"]
    let z ← try load common file
      catch e =>
        discard <| callMeth file "close" #[]
        throw e
    discard <| callMeth file "close" #[]
    mkInst cls { z with key, source }
  let get (cls key : Value) : M Value := do
    let base := isCls cls t
    if base then
      if let some i ← inStrong key then
        let x := (← st.get).strong[i]!
        eject i
        st.modify fun s => { s with strong := #[x] ++ s.strong }
        return x.2
    let cache ← cacheOf cls
    let mut z ← callMeth cache "get" #[key, .none]
    if z matches .none then
      z ← callMeth cache "setdefault" #[key, ← fresh cls key .cache]
      (← zone z).modify ({ · with source := .cache })
    if base then st.modify fun s => { s with strong := (#[(key, z)] ++ s.strong).extract 0 8 }
    return z
  regNew t "key" fun cls a => get cls a[0]!
  regSClass t "no_cache" "key" fun cls a => fresh cls a[0]! .nocache
  regSClass t "clear_cache" "*, only_keys=" fun cls a => do
    let cache ← cacheOf cls
    match a[0]! with
    | .none | .unbound =>
      discard <| callMeth cache "clear" #[]
      if isCls cls t then st.set {}
    | keys =>
      let it ← getIter keys
      repeat
        let some k ← next? it | break
        if isCls cls t then if let some i ← inStrong k then eject i
        discard <| callMeth cache "pop" #[k, .none]
    return .none
  regSClass t "from_file" "file_obj, /, key=" fun cls a => do
    let fileRepr ← reprV a[0]!
    mkInst cls { ← load common a[0]! with fileRepr, source := .file, key := dUnb a[1]! .none }
  regS t "utcoffset" "dt, /" fun v a => do return (← (← (← zone v).get).find a[0]!).utcoff
  regS t "dst" "dt, /" fun v a => do return (← (← (← zone v).get).find a[0]!).dstoff
  regS t "tzname" "dt, /" fun v a => do return (← (← (← zone v).get).find a[0]!).name
  regS t "fromutc" "dt, /" fun v a => do fromUtc (← (← zone v).get) v a[0]!
  regGet t "key" (fun v => return (← (← zone v).get).key) none true
  let repr (v : Value) : M Value := do
    let z ← (← zone v).get
    let n ← DtMod.nameOf v
    let key ← reprV z.key
    return mkText (if z.key matches .none then s!"{n}.from_file({z.fileRepr})" else s!"{n}(key={key})")
  reg t "__repr__" fun a _ => repr a[0]!
  reg t "__str__" fun a _ => do match (← (← zone a[0]!).get).key with | .none => repr a[0]! | k => return k
  regS t "__reduce__" "" fun v _ => do
    let z ← (← zone v).get
    if z.source == .file then
      throw (← call (← getattr (← importModule "pickle") "PicklingError") #[.str "Cannot pickle a ZoneInfo file from a file stream."])
    return .tuple #[← getattr v "_unpickle", .tuple #[z.key, .int (if z.source == .cache then 1 else 0)]]
  regSClass t "_unpickle" "key, from_cache, /" fun cls a => do
    if (← index a[1]!) % 256 != 0 then get cls a[0]! else fresh cls a[0]! .nocache
  regClass t "__init_subclass__" fun a _ => do
    setattr a[0]! "_weak_cache" (← newCache)
    return .none
  return [("ZoneInfo", t), ("__doc__", .str "C implementation of the zoneinfo module")]

initialize defMod "_zoneinfo" initMod

end LeanPython.VM.ZoneMod
