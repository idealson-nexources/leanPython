/- Small modules: `_queue`, `_locale`, `_symtable`. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Lib.Thread
set_option autoImplicit false

namespace LeanPython.VM.MiscMod
open Ffi

-- ============================================================
-- _queue
-- ============================================================

structure Q where
  items : Array Value := #[]
  head : Nat := 0
  deriving Inhabited

initialize do
  let emptyT ← mkExcClass "Empty" "_queue" (excT "Exception")
  let t ← mkCls "_queue" "SimpleQueue" (weak := true)
  regNew t "" fun c _ => mkInst c ({} : Q)
  let q (v : Value) : M (Cell Q) := payload Q v
  let put (v x : Value) : M Value := do
    (← q v).modify fun s => { s with items := s.items.push x }
    wakeLocks
    return .none
  let get (v : Value) (ns : Option Nat) : M Value := do
    let c ← q v
    if !(← lockWait (do let s ← c.get; return s.head < s.items.size) ns) then throw (← call emptyT #[])
    let s ← c.modifyGet fun s => (s, default)
    let x := s.items[s.head]!
    let s := { s with items := s.items.set! s.head .none, head := s.head + 1 }
    c.set (if s.head > 64 && 2 * s.head > s.items.size then { items := s.items.extract s.head s.items.size } else s)
    return x
  regS t "put" "item, block=True, timeout=None" fun v a => put v a[0]!
  regS t "put_nowait" "item" fun v a => put v a[0]!
  regS t "get" "block=True, timeout=None" fun v a => do
    let block ← optBool a[0]! true
    if !block then return ← get v (some 0)
    if a[1]! matches .unbound | .none then return ← get v none
    let n ← nsOf a[1]! true
    if n < 0 then valueError "'timeout' must be a non-negative number"
    if n > timeoutMax * 1000000000 then raise "OverflowError" "timeout value is too large"
    get v (some n.toNat)
  regS t "get_nowait" "" fun v _ => get v (some 0)
  regS t "empty" "" fun v _ => do let s ← (← q v).get; return .bool (s.head ≥ s.items.size)
  regS t "qsize" "" fun v _ => do let s ← (← q v).get; return .int (s.items.size - s.head : Nat)
  regClass t "__class_getitem__" fun a _ => do call (← getattr (← importModule "types") "GenericAlias") a
  defMod "_queue" (return [("Empty", emptyT), ("SimpleQueue", t)])

-- ============================================================
-- _locale
-- ============================================================

def wide (s : String) : ByteArray := (s.foldl (fun b c => b ++ leBytes (ordC c) 4) ByteArray.empty) ++ leBytes 0 4

/-- Text of the C library in the encoding of the `LC_CTYPE` locale: `PyUnicode_DecodeLocale`. -/
def decodeLocale (b : ByteArray) : M String := do
  if b.data.all (· < 128) then return fsDecode b
  let zb := b.push 0
  let o ← room (4 * (b.size + 1))
  let n ← c "mbstowcs" #[.b o, .b zb, .i (b.size + 1)]
  if n ≥ 0 then return String.ofList ((List.range n.toNat).map fun i => chrN (u32 o (4 * i)))
  let st ← room 8
  let mut i := 0
  while i < b.size do
    let k ← c "mbrtowc" #[.null, .b (zb.extract i zb.size), .i (b.size - i), .b st]
    if k ≤ 0 then break
    i := i + k.toNat
  throw (← call (excT "UnicodeDecodeError") #[.str "locale", .bytes b, .int i, .int (i + 1), .str "decoding error"])

/-- The pointers of `localeconv()`: the first ten. -/
def lconv : M (Array USize) := do
  let p := usz (← c "localeconv")
  (Array.range 10).mapM fun i => peek (p + (8 * i).toUSize)

/-- Decode texts of another category, whose encoding may not be that of `LC_CTYPE`: this one changes meanwhile, unless they are ASCII. -/
def decodeOf (category : Int) (xs : Array ByteArray) : M (Array String) := do
  if xs.all (·.data.all (· < 128)) then return xs.map fsDecode
  let old ← cstrAt (usz (← c "setlocale" #[.i (plat 0 2), .null]))
  let new ← cstrAt (usz (← c "setlocale" #[.i category, .null]))
  if new == old then return ← xs.mapM decodeLocale
  discard <| c "setlocale" #[.i (plat 0 2), z new]
  try xs.mapM decodeLocale
  finally discard <| c "setlocale" #[.i (plat 0 2), z old]

/-- Decimal point, separator and sizes of groups of the `LC_NUMERIC` locale: `_Py_GetLocaleconvNumeric`. -/
def numbers : M NumLocale := do
  let l ← lconv
  let texts ← decodeOf (plat 1 4) #[← cstrAt l[0]!, ← cstrAt l[1]!]
  return { point := texts[0]!, sep := texts[1]!, sizes := (← cstrAt l[2]!).data.toList.map (·.toNat) }

def langinfoMac : List (String × Int) := [("RADIXCHAR", 50), ("THOUSEP", 51), ("CRNCYSTR", 56), ("D_T_FMT", 1), ("D_FMT", 2), ("T_FMT", 3), ("AM_STR", 5), ("PM_STR", 6),
    ("CODESET", 0), ("T_FMT_AMPM", 4), ("ERA", 45), ("ERA_D_FMT", 46), ("ERA_D_T_FMT", 47), ("ERA_T_FMT", 48), ("ALT_DIGITS", 49), ("YESEXPR", 52), ("NOEXPR", 53)]
  ++ (List.range 7).flatMap (fun (i : Nat) => [(s!"DAY_{i + 1}", (7 + i : Int)), (s!"ABDAY_{i + 1}", (14 + i : Int))])
  ++ (List.range 12).flatMap (fun (i : Nat) => [(s!"MON_{i + 1}", (21 + i : Int)), (s!"ABMON_{i + 1}", (33 + i : Int))])
def langinfoLinux : List (String × Int) := [("RADIXCHAR", 65536), ("THOUSEP", 65537), ("CRNCYSTR", 262159), ("D_T_FMT", 131112), ("D_FMT", 131113), ("T_FMT", 131114),
    ("AM_STR", 131110), ("PM_STR", 131111), ("CODESET", 14), ("T_FMT_AMPM", 131115), ("ERA", 131116), ("ERA_D_FMT", 131118), ("ERA_D_T_FMT", 131120),
    ("ERA_T_FMT", 131121), ("ALT_DIGITS", 131119), ("YESEXPR", 327680), ("NOEXPR", 327681), ("_DATE_FMT", 131180)]
  ++ (List.range 7).flatMap (fun (i : Nat) => [(s!"DAY_{i + 1}", (131079 + i : Int)), (s!"ABDAY_{i + 1}", (131072 + i : Int))])
  ++ (List.range 12).flatMap (fun (i : Nat) => [(s!"MON_{i + 1}", (131098 + i : Int)), (s!"ABMON_{i + 1}", (131086 + i : Int))])

def langinfo : List (String × Int) := if isMac then langinfoMac else langinfoLinux

initialize do
  let errorT ← mkExcClass "Error" "locale" (excT "Exception")
  let text (p : Int) : M String := do decodeLocale (← cstrAt (usz p))
  numLocale.set numbers
  let str (v : Value) (fn : String) (i : Nat) : M ByteArray := do
    let .str s := v.prim | typeError s!"{fn}() argument {i} must be str, not {← typeName v}"
    if s.contains '\x00' then valueError "embedded null character"
    fsEncode s
  let grouping (p : Int) : M Value := do
    let b ← cstrAt (usz p)
    let xs := b.data.map fun x => Value.int x.toNat
    mkList (if b.isEmpty || b.data.back? == some 127 then xs else xs.push (.int 0))
  defMod "_locale" do return without "bind_textdomain_codeset bindtextdomain dcgettext dgettext gettext textdomain" <| [("Error", errorT), ("LC_CTYPE", .int (plat 0 2)),
      ("LC_NUMERIC", .int (plat 1 4)), ("LC_TIME", .int (plat 2 5)), ("LC_COLLATE", .int (plat 3 1)), ("LC_MONETARY", .int (plat 4 3)), ("LC_MESSAGES", .int (plat 5 6)), ("LC_ALL", .int (plat 6 0)), ("CHAR_MAX", .int 127)] ++ langinfo.map (fun (n, v) => (n, Value.int v)) ++ [
    ← fnS "_locale" "setlocale" "category, locale=None, /" fun a => do
      let k ← cInt a[0]!
      if a[1]! matches .unbound | .none then
        let p ← c "setlocale" #[.i k, .null]
        if p == 0 then throw (← call errorT #[.str "locale query failed"])
        return .str (← text p)
      if !(a[1]!.prim matches .str _) then typeError s!"setlocale() argument 2 must be str or None, not {← typeName a[1]!}"
      let p ← c "setlocale" #[.i k, z (← str a[1]! "setlocale" 2)]
      if p == 0 then throw (← call errorT #[.str "unsupported locale setting"])
      let r ← cstrAt (usz p)
      -- files opened from now on have the encoding of this locale
      let enc ← cstrAt (usz (← c "nl_langinfo" #[.i (plat 14 0)]))
      localeEnc.set (if enc.isEmpty then "UTF-8" else fsDecode enc)
      return .str (← decodeLocale r),
    ← fnS "_locale" "localeconv" "" fun _ => do
      let p := usz (← c "localeconv")
      let s (i : Nat) : M Value := do return .str (← text (toI (← peek (p + (8 * i).toUSize))))
      let g (i : Nat) : M Value := do grouping (toI (← peek (p + (8 * i).toUSize)))
      let n (i : Nat) : M Value := do return .int (← peek8 (p + 80 + i.toUSize)).toNat
      let l ← numbers
      let money ← decodeOf (plat 4 3) (← (← lconv).extract 3 7 |>.mapM (cstrAt ·))
      return .dict (← mkU (Dict.ofStrs [("int_curr_symbol", .str money[0]!), ("currency_symbol", .str money[1]!), ("mon_decimal_point", .str money[2]!),
        ("mon_thousands_sep", .str money[3]!),
        ("mon_grouping", ← g 7), ("positive_sign", ← s 8), ("negative_sign", ← s 9), ("int_frac_digits", ← n 0), ("frac_digits", ← n 1), ("p_cs_precedes", ← n 2),
        ("p_sep_by_space", ← n 3), ("n_cs_precedes", ← n 4), ("n_sep_by_space", ← n 5), ("p_sign_posn", ← n 6), ("n_sign_posn", ← n 7),
        ("decimal_point", .str l.point), ("thousands_sep", .str l.sep), ("grouping", ← g 2)])),
    ← fnS "_locale" "nl_langinfo" "key, /" fun a => do
      let k ← cInt a[0]!
      if !(langinfo.any (·.2 == k)) then valueError "unsupported langinfo constant"
      let p ← c "nl_langinfo" #[.i k]
      if p == 0 then return .str ""
      if k != plat 131116 45 && k != plat 131119 49 then return .str (← text p)
      -- eras and other digits are several texts, one after the other in the C library
      let mut out := ByteArray.empty
      let mut q := usz p
      for _ in [0:if k == plat 131119 49 then 100 else 100000] do
        let x ← cstrAt q
        if x.isEmpty then break
        out := (if out.isEmpty then out else out.push 59) ++ x
        q := q + (x.size + 1).toUSize
      return .str (← decodeLocale out),
    ← fnS "_locale" "getencoding" "" fun _ => return .str (← localeEnc.get),
    ← fnS "_locale" "strcoll" "os1, os2, /" fun a => do
      let x ← strArg a[0]! "strcoll() argument 1"
      let y ← strArg a[1]! "strcoll() argument 2"
      if x.contains '\x00' || y.contains '\x00' then valueError "embedded null character"
      return .int (← ci "wcscoll" #[.b (wide x), .b (wide y)]),
    ← fnS "_locale" "strxfrm" "string, /" fun a => do
      let s ← strArg a[0]! "strxfrm() argument"
      if s.contains '\x00' then valueError "embedded null character"
      let x := wide s
      let n ← c "wcsxfrm" #[.null, .b x, .i 0]
      if n < 0 then osErrN 22
      let b ← room (4 * (n.toNat + 1))
      discard <| c "wcsxfrm" #[.b b, .b x, .i (n + 1)]
      return .str (String.ofList ((List.range n.toNat).map fun i => chrN (u32 b (4 * i)))),
    ← fnS "_locale" "gettext" "msg, /" fun a => do let m := z (← str a[0]! "gettext" 1); return .str (← text (← c "gettext" #[m])),
    ← fnS "_locale" "dgettext" "domain, msg, /" fun a => do
      let d ← if a[0]! matches .none then pure Arg.null else z <$> str a[0]! "dgettext" 1
      let m := z (← str a[1]! "dgettext" 2)
      return .str (← text (← c "dgettext" #[d, m])),
    ← fnS "_locale" "dcgettext" "domain, msg, category, /" fun a => do
      let d ← if a[0]! matches .none then pure Arg.null else z <$> str a[0]! "dcgettext" 1
      let m := z (← str a[1]! "dcgettext" 2)
      return .str (← text (← c "dcgettext" #[d, m, .i (← cInt a[2]!)])),
    ← fnS "_locale" "textdomain" "domain, /" fun a => do
      let d ← if a[0]! matches .none then pure Arg.null else z <$> str a[0]! "textdomain" 1
      let p ← c "textdomain" #[d]
      if p == 0 then osErrN (← errno)
      return .str (← text p),
    ← fnS "_locale" "bindtextdomain" "domain, dir, /" fun a => do
      let d ← str a[0]! "bindtextdomain" 1
      if d.isEmpty then throw (← call errorT #[.str "domain must be a non-empty string"])
      let dir ← if a[1]! matches .none then pure Arg.null else do
        let p ← call (← getattr (← importModule "posix") "fspath") #[a[1]!]
        z <$> (match p.prim with | .bytes b => pure b | _ => str p "bindtextdomain" 2)
      let p ← c "bindtextdomain" #[z d, dir]
      if p == 0 then
        let e ← errno
        if e == 0 then return .none
        osErrN e
      return .str (← text p),
    ← fnS "_locale" "bind_textdomain_codeset" "domain, codeset, /" fun a => do
      let d ← str a[0]! "bind_textdomain_codeset" 1
      let s ← if a[1]! matches .none then pure Arg.null else z <$> str a[1]! "bind_textdomain_codeset" 2
      let p ← c "bind_textdomain_codeset" #[z d, s]
      if p == 0 then return .none
      return .str (← text p)]

-- ============================================================
-- _symtable
-- ============================================================

structure Entry where
  id : Nat
  ste : Syn.Symtab.Ste
  syms : Value
  varnames : Value
  children : Value
  deriving Inhabited

initialize do
  let t ← mkCls "builtins" "symtable entry" (final := true)
  let e (v : Value) : M Entry := do (← payload Entry v).get
  regStatic t "__new__" fun _ _ => typeError "cannot create 'symtable entry' instances"
  let kind (k : Syn.Symtab.Kind) : Int := match k with | .func => 0 | .cls => 1 | .module => 2 | .annotation => 3 | .bound => 4 | .alias => 5 | .params => 6
  let mem (n : String) (f : Entry → Value) : BaseIO Unit := regGet t n (fun v => return f (← e v)) (member := true)
  mem "id" fun s => .int s.id
  mem "name" fun s => .str s.ste.name
  mem "symbols" (·.syms)
  mem "varnames" (·.varnames)
  mem "children" (·.children)
  mem "nested" fun s => .int (if s.ste.nested then 1 else 0)
  mem "type" fun s => .int (kind s.ste.kind)
  mem "lineno" fun s => .int s.ste.p.l
  reg t "__repr__" fun a _ => do let s ← e a[0]!; return .str s!"<symtable entry {s.ste.name}({s.id}), line {s.ste.p.l}>"
  let consts : List (String × Int) := [("USE", 16), ("DEF_GLOBAL", 1), ("DEF_NONLOCAL", 8), ("DEF_LOCAL", 2), ("DEF_PARAM", 4), ("DEF_FREE", 32), ("DEF_FREE_CLASS", 64),
    ("DEF_IMPORT", 128), ("DEF_BOUND", 134), ("DEF_ANNOT", 256), ("TYPE_FUNCTION", 0), ("TYPE_CLASS", 1), ("TYPE_MODULE", 2), ("TYPE_ANNOTATION", 3),
    ("TYPE_TYPE_VAR_BOUND", 4), ("TYPE_TYPE_ALIAS", 5), ("TYPE_TYPE_PARAM", 6), ("LOCAL", 1), ("GLOBAL_EXPLICIT", 2), ("GLOBAL_IMPLICIT", 3), ("FREE", 4),
    ("CELL", 5), ("SCOPE_OFF", 12), ("SCOPE_MASK", 15)]
  defMod "_symtable" do return consts.map (fun (n, v) => (n, Value.int v)) ++ [
    ← fnS "_symtable" "symtable" "source, filename, startstr, /" fun a => do
      let file ← match a[1]!.prim with
        | .str s => pure s
        | .bytes b => pure (fsDecode b)
        | _ => strV (← call (← getattr (← importModule "posix") "fspath") #[a[1]!])
      let s ← srcText a[0]! "symtable"
      let mode ← match a[2]!.prim with
        | .str "exec" => pure SrcMode.exec
        | .str "eval" => pure .eval
        | .str "single" => pure .single
        | .str _ => valueError "symtable() arg 3 must be 'exec' or 'eval' or 'single'"
        | _ => typeError s!"symtable() argument 3 must be str, not {← typeName a[2]!}"
      let cell ← mkCell (none : Option Syn.Symtab.Table)
      discard <| parseCode s file mode { file, table := some cell }
      let some tab ← cell.get | raise "SystemError" "no symbol table"
      let all ← tab.all.get
      let base := (← IO.monoNanosNow) * 16
      -- children come after their parents
      let mut objs := Array.replicate all.size Value.none
      for r in [0:all.size] do
        let i := all.size - 1 - r
        let s := all[i]!
        let syms := Dict.ofStrs (s.order.toList.filterMap fun (n : String) => (s.syms.get? n).map fun (f : Nat) => (n, Value.int f))
        objs := objs.set! i (← mkInst t ({ id := base + 16 * i, ste := s, syms := .dict (← mkU syms), varnames := ← mkList (s.params.map .str)
                                           children := ← mkList (s.kids.map (objs[·]!)) } : Entry))
      return objs[0]!]

-- methods that CPython repeats in the classes themselves
initialize do
  let copy (c : Value) (name : String) : BaseIO Unit := do
    let .cls r := c | return
    if ((← rdDict (← rdCls r).ns).getStr? name).isSome then return
    if let some (.bi _ _ u) := ← lookupMro c name then reg c name (← rdFn u).fn
  for (n, _) in excTree do copy (excT n) "__init__"
  for n in ["AttributeError", "NameError"] do copy (excT n) "__str__"
  for c in [baseExcT, bytearrayT, bytesT, complexT, dictT, enumT, filterT, intT, listT, mapT, mviewT, propT, rangeT, reversedT, setT, sliceT, tupleT, zipT] do
    copy c "__getattribute__"
  for c in [bytearrayT, bytesT] do copy c "__str__"

end LeanPython.VM.MiscMod
