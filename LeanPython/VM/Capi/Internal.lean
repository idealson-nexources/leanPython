/- C API: private functions that CPython exports, which `_testinternalcapi` asks for: hash tables of C (`hashtable.c`), names for the system (`fileutils.c`), distance between
two names (`suggestions.c`), calls that an interpreter has to make (`ceval_gil.c`), stages of the compiler (`compile.c`). -/
import LeanPython.VM.Capi.Subinterp
import LeanPython.VM.Capi.Os
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32)

-- ============================================================
-- Hash tables
-- ============================================================

-- The structure is CPython's, since C code reads it: 0 entries, 8 buckets, 16 their array, 24 function that finds an entry, 32 hash, 40 comparison, 48 and 56 what ends a key
-- and a value, 64 `malloc`, 72 `free`. An entry: 0 the next one, 8 hash, 16 key, 24 value.
-- The functions of the table are called as they are: C code has the turn, or needs none, as in CPython.
private def tableMin : USize := 16
private def bucketsFor (n : USize) : USize := Id.run do
  let mut k := tableMin
  for _ in [0:60] do if k < n then k := k * 2
  return k
private def bucketAt (t h : USize) : BaseIO USize := return (← peek (t + 16)) + 8 * (h &&& ((← peek (t + 8)) - 1))
/-- Entry of a key and the place that leads to it, or 0. -/
private def entryOf (t key : USize) : BaseIO (USize × USize) := do
  let h ← callRaw (← peek (t + 32)) key
  let same ← peek (t + 40)
  let mut place ← bucketAt t h
  let mut e ← peek place
  while e != 0 do
    if (← peek (e + 8)) == h then if (← callRaw same key (← peek (e + 16))).toUInt32 != 0 then return (e, place)
    place := e
    e ← peek place
  return (0, 0)
/-- Zeros from the allocator of the table. -/
private def tableRoom (malloc n : USize) : BaseIO USize := do
  let p ← callRaw malloc (8 * n)
  if p != 0 then for i in [0:n.toNat] do poke (p + 8 * i.toUSize) 0
  return p
private def rehash (t : USize) : BaseIO Bool := do
  let old ← peek (t + 8)
  let size := bucketsFor ((← peek t) * 10 / 3)
  if size == old then return true
  let new ← tableRoom (← peek (t + 64)) size
  if new == 0 then return false
  let was ← peek (t + 16)
  for i in [0:old.toNat] do
    let mut e ← peek (was + 8 * i.toUSize)
    while e != 0 do
      let next ← peek e
      let b := new + 8 * ((← peek (e + 8)) &&& (size - 1))
      poke e (← peek b)
      poke b e
      e := next
  discard <| callRaw (← peek (t + 72)) was
  poke (t + 8) size
  poke (t + 16) new
  return true

@[export PyLean_Py_hashtable_hash_ptr] def hashPtr (p : USize) : BaseIO USize := return (p >>> 4) ||| (p <<< 60)
@[export PyLean_Py_hashtable_compare_direct] def comparePtr (a b : USize) : BaseIO UInt32 := return if a == b then 1 else 0
@[export PyLean_Py_hashtable_get_entry_generic] def tableEntry (t key : USize) : BaseIO USize := return (← entryOf t key).1
@[export PyLean_Py_hashtable_new_full] def tableNewFull (hash compare endKey endValue allocator : USize) : BaseIO USize := do
  let (malloc, free) ← if allocator == 0 then pure (← symAddr "PyMem_Malloc", ← symAddr "PyMem_Free") else pure (← peek allocator, ← peek (allocator + 8))
  let t ← callRaw malloc 80
  if t == 0 then return 0
  let b ← tableRoom malloc tableMin
  if b == 0 then
    discard <| callRaw free t
    return 0
  let find ← symAddr "_Py_hashtable_get_entry_generic"
  for (x, i) in [0, tableMin, b, find, hash, compare, endKey, endValue, malloc, free].zipIdx do poke (t + 8 * i.toUSize) x
  return t
@[export PyLean_Py_hashtable_new] def tableNew (hash compare : USize) : BaseIO USize := tableNewFull hash compare 0 0 0
@[export PyLean_Py_hashtable_size] def tableSize (t : USize) : BaseIO USize := return 80 + 8 * (← peek (t + 8)) + 32 * (← peek t)
@[export PyLean_Py_hashtable_len] def tableLen (t : USize) : BaseIO USize := peek t
/-- The key must not be there. -/
@[export PyLean_Py_hashtable_set] def tableSet (t key value : USize) : BaseIO UInt32 := do
  let e ← callRaw (← peek (t + 64)) 32
  if e == 0 then return 0xFFFFFFFF
  let h ← callRaw (← peek (t + 32)) key
  poke (e + 8) h
  poke (e + 16) key
  poke (e + 24) value
  let n := (← peek t) + 1
  poke t n
  if 2 * n > (← peek (t + 8)) then
    if !(← rehash t) then
      poke t (n - 1)
      discard <| callRaw (← peek (t + 72)) e
      return 0xFFFFFFFF
  let b ← bucketAt t h
  poke e (← peek b)
  poke b e
  return 0
@[export PyLean_Py_hashtable_get] def tableGet (t key : USize) : BaseIO USize := do
  let e ← callRaw (← peek (t + 24)) t key
  if e == 0 then return 0 else peek (e + 24)
@[export PyLean_Py_hashtable_steal] def tableSteal (t key : USize) : BaseIO USize := do
  let (e, place) ← entryOf t key
  if e == 0 then return 0
  poke place (← peek e)
  let n := (← peek t) - 1
  poke t n
  let value ← peek (e + 24)
  discard <| callRaw (← peek (t + 72)) e
  if 10 * n < (← peek (t + 8)) then discard <| rehash t
  return value
@[export PyLean_Py_hashtable_foreach] def tableEach (t f data : USize) : BaseIO UInt32 := do
  let mut i : USize := 0
  while i < (← peek (t + 8)) do
    let mut e ← peek ((← peek (t + 16)) + 8 * i)
    while e != 0 do
      let r := (← callRaw f t (← peek (e + 16)) (← peek (e + 24)) data).toUInt32
      if r != 0 then return r
      e ← peek e
    i := i + 1
  return 0
private def endEntries (t : USize) : BaseIO Unit := do
  let (endKey, endValue, free) := (← peek (t + 48), ← peek (t + 56), ← peek (t + 72))
  let mut i : USize := 0
  while i < (← peek (t + 8)) do
    let mut e ← peek ((← peek (t + 16)) + 8 * i)
    while e != 0 do
      let next ← peek e
      if endKey != 0 then discard <| callRaw endKey (← peek (e + 16))
      if endValue != 0 then discard <| callRaw endValue (← peek (e + 24))
      discard <| callRaw free e
      e := next
    poke ((← peek (t + 16)) + 8 * i) 0
    i := i + 1
@[export PyLean_Py_hashtable_clear] def tableClear (t : USize) : BaseIO Unit := do
  endEntries t
  poke t 0
  discard <| rehash t
@[export PyLean_Py_hashtable_destroy] def tableDestroy (t : USize) : BaseIO Unit := do
  endEntries t
  let free ← peek (t + 72)
  discard <| callRaw free (← peek (t + 16))
  discard <| callRaw free t

-- ============================================================
-- Names for the system
-- ============================================================

/-- Wide characters, `n` of them, or up to the zero if it is negative. -/
private def wides (p n : USize) : BaseIO (Array UInt32) := do
  let mut out := #[]
  let mut i : USize := 0
  while (if n.toNat ≥ 2 ^ 63 then true else i < n) do
    let c ← peek32 (p + 4 * i)
    if c == 0 && n.toNat ≥ 2 ^ 63 then break
    out := out.push c
    i := i + 1
  return out

/-- The path is made shorter in its place; the result may begin later, after a first `./`. -/
@[export PyLean_Py_normpath] def normPathC (path size : USize) : BaseIO USize := do
  let cs ← wides path size
  if cs.isEmpty then return path
  let slash : UInt32 := 47
  let skip := if cs[0]! == 46 && cs[1]? == some slash then 2 + ((cs.extract 2 cs.size).toList.takeWhile (· == slash)).length else 0
  let rest := cs.extract skip cs.size
  let s := String.ofList (rest.toList.map fun c => chrN c.toNat)
  let r := normpath s
  -- the `.` that `os.path` says for nothing
  let r := if r == "." && !(skip == 0 && s == ".") then "" else r
  let p := path + 4 * skip.toUSize
  let mut q := p
  for c in r.toList do
    poke32 q (ordC c).toUInt32
    q := q + 4
  poke32 q 0
  return p

/-- Numbers of `_Py_error_handler`. -/
@[export PyLean_Py_GetErrorHandler] def errorHandler (errors : USize) : BaseIO UInt32 := do
  if errors == 0 then return 1
  return match ← cstr errors with
    | "strict" => 1 | "surrogateescape" => 2 | "replace" => 3 | "ignore" => 4 | "backslashreplace" => 5 | "surrogatepass" => 6 | "xmlcharrefreplace" => 7 | _ => 8

/-- Without the UTF-8 mode CPython asks the functions of C, which know only the first two ways to treat errors; all is UTF-8 here. -/
private def knownErrors (current errors : UInt32) : BaseIO Bool := do
  if errors == 1 || errors == 2 then return true
  return errors == 6 && current == 0 && (Ffi.isMac || (← Ffi.utf8Mode.get))
/-- The two reasons, texts of C that live for ever. -/
initialize reasons : Cell (USize × USize) ← mkCell (0, 0)
private def reasonAt (place : USize) (decode : Bool) : BaseIO Unit := do
  if place == 0 then return
  if (← reasons.get).1 == 0 then reasons.set (← cdup "encoding error", ← cdup "decoding error")
  let (e, d) ← reasons.get
  poke place (if decode then d else e)
/-- 0; -1 without memory; -2 with the character at fault and the reason; -3 for a way to treat errors that is not supported. -/
@[export PyLean_Py_EncodeLocaleEx] def encodeLocaleEx (text out errorAt reason : USize) (current errors : UInt32) : BaseIO UInt32 := do
  if !(← knownErrors current errors) then return 0 - 3
  let mut b := ByteArray.empty
  let mut i : USize := 0
  for c in ← wides text (0 - 1) do
    let lone := 0xD800 ≤ c && c < 0xE000
    if errors == 2 && 0xDC80 ≤ c && c ≤ 0xDCFF then b := b.push (c - 0xDC00).toUInt8
    else if lone && errors == 6 then b := ((b.push ((0xE0 : UInt32) ||| (c >>> 12)).toUInt8).push ((0x80 : UInt32) ||| ((c >>> 6) &&& 63)).toUInt8).push ((0x80 : UInt32) ||| (c &&& 63)).toUInt8
    else if lone || c > 0x10FFFF then
      if errorAt != 0 then poke errorAt i
      reasonAt reason false
      return 0 - 2
    else b := b ++ (String.singleton (Char.ofNat c.toNat)).toUTF8
    i := i + 1
  let p ← rawMalloc (b.usize + 1)
  if p == 0 then return 0 - 1
  putBytes p (b.push 0)
  poke out p
  return 0
@[export PyLean_Py_DecodeLocaleEx] def decodeLocaleEx (arg out len reason : USize) (current errors : UInt32) : BaseIO UInt32 := do
  if !(← knownErrors current errors) then return 0 - 3
  let mut cs := ((Ffi.fsDecode (← getBytes arg (← strlen arg))).toList.map ordC)
  let mut done : Array Nat := #[]
  let mut at_ := 0
  -- a byte that is not UTF-8 is a surrogate there, and nothing else is
  while !cs.isEmpty do
    match cs with
    | [] => break
    | c :: r =>
      if 0xDC80 ≤ c && c ≤ 0xDCFF && errors != 2 then
        let pass := match r with
          | a :: b :: _ => if errors == 6 && c == 0xDCED && 0xDCA0 ≤ a && a ≤ 0xDCBF && 0xDC80 ≤ b && b ≤ 0xDCBF then some (0xD000 + (a - 0xDC80) * 64 + (b - 0xDC80)) else none
          | _ => none
        match pass with
        | some x =>
          done := done.push x
          at_ := at_ + 3
          cs := r.drop 2
        | none =>
          if len != 0 then poke len at_.toUSize
          reasonAt reason true
          return 0 - 2
      else
        done := done.push c
        at_ := at_ + (if c < 0x80 || 0xD800 ≤ c && c < 0xE000 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4)
        cs := r
  let p ← rawMalloc (4 * (done.usize + 1))
  if p == 0 then return 0 - 1
  for h : i in [0:done.size] do poke32 (p + 4 * i.toUSize) done[i].toUInt32
  poke32 (p + 4 * done.usize) 0
  poke out p
  if len != 0 then poke len done.usize
  return 0

-- ============================================================
-- Distance between two names
-- ============================================================

/-- Cost of a character for another: 2, or 1 if only the case differs. -/
private def costOf (a b : UInt8) : Nat :=
  let low (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c + 32 else c
  if a &&& 31 != b &&& 31 then 2 else if a == b then 0 else if low a == low b then 1 else 2
/-- `levenshtein_distance`, on UTF-8; `most + 1` for what is farther than `most`. -/
private def distance (a b : List UInt8) (most : Nat) : Nat := Id.run do
  let rec trim : List UInt8 → List UInt8 → List UInt8 × List UInt8
    | x :: a, y :: b => if x == y then trim a b else (x :: a, y :: b)
    | a, b => (a, b)
  let (a, b) := trim a b
  let (a, b) := trim a.reverse b.reverse
  let (a, b) := (a.reverse.toArray, b.reverse.toArray)
  if a.isEmpty || b.isEmpty then return (a.size + b.size) * 2
  if a.size > 40 || b.size > 40 then return most + 1
  let (a, b) := if b.size < a.size then (b, a) else (a, b)
  if (b.size - a.size) * 2 > most then return most + 1
  let mut row := (Array.range a.size).map fun i => (i + 1) * 2
  let mut result := 0
  for h : j in [0:b.size] do
    let mut before := j * 2
    result := before
    let mut least := none
    for h : i in [0:a.size] do
      let other := before + costOf b[j] a[i]
      before := row[i]!
      result := min (min result before + 2) other
      row := row.set! i result
      least := some (min result (least.getD result))
    if least.getD 0 > most then return most + 1
  return result
@[export PyLean_Py_UTF8_Edit_Cost] def editCost (a b most : USize) : BaseIO USize := api (0 - 1) do
  let bytes (p : USize) : M ByteArray := do
    match ← callMeth (← fromC p) "encode" #[.str "utf-8"] with | .bytes b => return b | _ => badCall
  let (x, y) := (← bytes a, ← bytes b)
  let most := if most == 0 - 1 then 2 * max x.size y.size else most.toNat
  return (distance x.toList y.toList most).toUSize

-- ============================================================
-- Calls that an interpreter has to make
-- ============================================================

/-- Calls waiting for an interpreter, which any of its threads makes; written by any thread, without the turn. Operations: 0 how many `i` has (all of them if it is 0),
1 put, unless it has 31, as many as CPython's ring holds, 2 take its first one into the two words at `f`, 3 forget its own, 4 a new lock (in a new process). -/
@[extern c inline "({ static struct { size_t i, f, a; } q_[256]; static unsigned n_; static char l_; size_t x_ = 0, i_ = #2; unsigned k_, j_; if (#1 == 4) __atomic_clear(&l_, __ATOMIC_RELEASE); \
  while (__atomic_test_and_set(&l_, __ATOMIC_ACQUIRE)) ; \
  if (#1 < 2) for (k_ = 0; k_ < n_; k_++) x_ += !i_ || q_[k_].i == i_; \
  if (#1 == 1) { if (x_ < 31 && n_ < 256) { q_[n_].i = i_; q_[n_].f = #3; q_[n_++].a = #4; x_ = 1; } else x_ = 0; } \
  if (#1 == 2) for (k_ = 0; k_ < n_; k_++) if (q_[k_].i == i_) { ((size_t*)#3)[0] = q_[k_].f; ((size_t*)#3)[1] = q_[k_].a; for (n_--; k_ < n_; k_++) q_[k_] = q_[k_ + 1]; x_ = 1; break; } \
  if (#1 == 3) { for (j_ = k_ = 0; k_ < n_; k_++) if (q_[k_].i != i_) q_[j_++] = q_[k_]; n_ = j_; } \
  __atomic_clear(&l_, __ATOMIC_RELEASE); x_; })"]
private opaque ownCallsPrim (op : UInt8) (i f a : USize) : BaseIO USize
@[noinline] private def ownCalls (op : UInt8) (i f a : USize := 0) : BaseIO USize := ownCallsPrim op i f a
initialize VM.afterForkChild.modify fun old => do old; discard <| ownCalls 4

@[export PyLean_PyEval_AddPendingCall] def addPendingFor (interp f a : USize) (mainOnly : UInt32) : BaseIO UInt32 := do
  if mainOnly != 0 then return ← addPendingCall f a
  if (← ownCalls 1 interp f a) == 0 then return 0xFFFFFFFF
  -- a mark, and not `alert`: this thread may have no lock
  discard <| Ffi.sigState 4 65
  return 0

/-- The interpreters that are making their calls. -/
initialize ownBusy : Cell (List USize) ← mkCell []
initialize attendHook.modify fun old => do
  old
  if (← ownCalls 0) == 0 then return
  if ← started.get then
    let me ← peek ((← tstate.get) + Off.ts.interp)
    let n ← ownCalls 0 me
    if n > 0 then if !(← ownBusy.get).contains me then
      ownBusy.modify (me :: ·)
      let words ← calloc 16
      try
        -- one that is put again is for the next time
        for _ in [0:n.toNat] do
          if (← ownCalls 2 me words) == 0 then break
          let r ← callC (← peek words) (← peek (words + 8))
          if r.toUInt32 != 0 then discard <| status r
      finally
        cfree words
        ownBusy.modify (·.erase me)
  if (← ownCalls 0) > 0 then alert
initialize interpEnd.modify (·.push fun _ => do discard <| ownCalls 3 (← peek ((← tstate.get) + Off.ts.interp)))

@[export PyLean_PyInterpreterID_LookUp] def interpLookUp (o : USize) : BaseIO USize := api 0 do
  let v ← fromC o
  if ← isInstance v interpIdT then return (← findInterp (← interpNumber v)).ptr
  let some n ← index? v | typeError s!"interpreter ID must be an int, got {String.ofList ((← tpName (← typeOfM v)).toList.take 100)}"
  if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "int too big to convert"
  if n < 0 then valueError s!"interpreter ID must be a non-negative int, got {← reprV v}"
  return (← findInterp n.toNat).ptr
@[export PyLean_PyImport_ClearExtension] def importClear (name file : USize) : BaseIO USize := int0 do
  let (.str n, .str f) := ((← fromC name).prim, (← fromC file).prim) | badCall
  clearExtension n f

-- ============================================================
-- Stages of the compiler
-- ============================================================

@[export PyLean_PyCompile_CodeGen] def compileCodeGen (ast _file flags : USize) (optimize mode : UInt32) : BaseIO USize := obj do
  if flags != 0 then if (← peek32 flags) != 0 then raise "NotImplementedError" "_PyCompile_CodeGen: flags are not supported"
  let level ← if optimize == 0xFFFFFFFF then optLevel.get else pure optimize.toNat
  Bytecode.codegen (← fromC ast) (.int level) (.int mode.toNat)
@[export PyLean_PyCompile_OptimizeCfg] def compileOptimize (instrs consts : USize) (nlocals : UInt32) : BaseIO USize := obj do
  Bytecode.optimizeCfg (← fromC instrs) (← fromC consts) (.int nlocals.toNat)
/-- `umd`: `_PyCompile_CodeUnitMetadata`. -/
@[export PyLean_PyCompile_Assemble] def compileAssemble (umd file instrs : USize) : BaseIO USize := obj do
  let mut d := Dict.empty
  for (n, i) in ["name", "qualname", "consts", "names", "varnames", "cellvars", "freevars", "fasthidden"].zipIdx do
    d := d.setStr n (← fromC (← peek (umd + 8 * i.toUSize)))
  for (n, i) in ["argcount", "posonlyargcount", "kwonlyargcount"].zipIdx do d := d.setStr n (.int (Ffi.toI (← peek (umd + 64 + 8 * i.toUSize))))
  d := d.setStr "firstlineno" (.int (← peek32 (umd + 88)).toNat)
  Bytecode.assembleCode (← fromC file) (← fromC instrs) (← mkDict d)

underscored internalNames "_Py_hashtable_hash_ptr _Py_hashtable_compare_direct _Py_hashtable_get_entry_generic _Py_hashtable_new_full _Py_hashtable_new _Py_hashtable_size _Py_hashtable_len _Py_hashtable_set _Py_hashtable_get _Py_hashtable_steal _Py_hashtable_foreach _Py_hashtable_clear _Py_hashtable_destroy _Py_normpath _Py_GetErrorHandler _Py_EncodeLocaleEx _Py_DecodeLocaleEx _Py_UTF8_Edit_Cost _PyEval_AddPendingCall _PyInterpreterID_LookUp _PyImport_ClearExtension _PyCompile_CodeGen _PyCompile_OptimizeCfg _PyCompile_Assemble"

end LeanPython.VM.Capi
