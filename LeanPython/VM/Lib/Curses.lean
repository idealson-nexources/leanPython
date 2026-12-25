/- `_curses` and `_curses_panel`: ports of CPython's `_cursesmodule.c` and `_curses_panel.c` over the system's
ncurses, found at run time. -/
import LeanPython.VM.Lib.Posix
import LeanPython.VM.Lib.Misc
import LeanPython.VM.Lib.Fault
set_option autoImplicit false

namespace LeanPython.VM.CursesMod
open Ffi

@[extern c inline "((size_t(*)(size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t))#1)(#2,#3,#4,#5,#6,#7,#8,#9,#10,#11)"]
private opaque call10 (f a b c d e g h i j k : USize) : BaseIO USize

initialize loaded : Cell (Option Bool) ← mkCell none
def load : BaseIO Bool := do
  if let some b := ← loaded.get then return b
  let ok ← openLib ["libncursesw.so.6", "libncursesw.so.5"] ["/usr/lib/libncurses.5.4.dylib"]
  if ok && !isMac then discard <| c? "dlopen" #[z "libtinfo.so.6".toUTF8, .i 0x102]
  loaded.set (some ok)
  return ok
initialize panelLoaded : Cell (Option Bool) ← mkCell none
def loadPanel : BaseIO Bool := do
  if let some b := ← panelLoaded.get then return b
  let ok := (← load) && (← openLib ["libpanelw.so.6"] ["/usr/lib/libpanel.5.4.dylib"])
  panelLoaded.set (some ok)
  return ok

initialize errT : Value ← mkExcClass "error" "_curses" (excT "Exception")
initialize panelErrT : Value ← mkExcClass "error" "_curses_panel" (excT "Exception")
def finalT (module name : String) : BaseIO Value := do
  let t ← mkCls module name
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t
initialize windowT : Value ← finalT "_curses" "window"
initialize panelT : Value ← finalT "_curses_panel" "panel"

structure Win where
  win : USize
  encoding : String
  deriving Inhabited

structure State where
  setup : Bool := false
  init : Bool := false
  colors : Bool := false
  encoding : String := "utf-8"
instance : Nonempty State := ⟨{}⟩
initialize st : Cell State ← mkCell {}

def fail {α : Type} (m : String) : M α := do throw (← call errT #[.str m])
def failed {α : Type} (n : String) : M α := fail s!"{n}() returned ERR"
def check (r : Int) (n : String) : M Value := do if r == -1 then failed n else return .none
def initialised : M Unit := do if !(← st.get).init then fail "must call initscr() first"
def colored : M Unit := do
  initialised
  if !(← st.get).colors then fail "must call start_color() first"
def setupDone : M Unit := do if !(← st.get).setup then fail "must call (at least) setupterm() first"

def var (n : String) : M USize := do
  match ← sym? n with | some p => return p | none => raise "NotImplementedError" s!"{n} is not available on this platform"
def getInt (n : String) : M Int := return (← peek32 (← var n)).toInt32.toInt
def stdscr : M USize := do peek (← var "stdscr")

def newWin (win : USize) (encoding : Option String := none) : M Value := do
  let e ← match encoding with
    | some e => pure e
    | none =>
      let b ← cstrAt (usz (← c "nl_langinfo" #[.i (plat 14 0)]))
      pure (if b.isEmpty then "utf-8" else fsDecode b)
  mkInst windowT ({ win, encoding := e } : Win)
def orNull (p : Int) (encoding : Option String := none) : M Value := do
  if p == 0 then fail "curses function returned NULL"
  newWin (usz p) encoding
def winOf (v : Value) : M USize := do return (← (← payload Win v).get).win
def isPad (w : USize) : M Bool := return (← c "is_pad" #[.p w]) % 256 != 0

def long (v : Value) : M Int := do
  let n ← index v
  if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "Python int too large to convert to C long"
  return n
def short (v : Value) : M Int := do
  let n ← long v
  if n < -32768 then raise "OverflowError" "signed short integer is less than minimum"
  if n > 32767 then raise "OverflowError" "signed short integer is greater than maximum"
  return n
def strArg (fn : String) (v : Value) : M ByteArray := do
  let .str s := v.prim | typeError s!"{fn}() argument must be str, not {← typeName v}"
  if s.contains '\x00' then valueError "embedded null character"
  return s.toUTF8

/-- A character with attributes, as a `chtype`. -/
def chtype (encoding : String) (v : Value) : M Int := do
  let over {α : Type} : M α := raise "OverflowError" "byte doesn't fit in chtype"
  let n : Int ← match v with
    | .bytes b => if b.size == 1 then pure ((b.get! 0).toNat : Int) else bad
    | .int n => pure n
    | .str s =>
      if s.length != 1 then typeError s!"expect bytes or str of length 1, or int, got a str of length {s.length}"
      let n := ordC (String.Pos.Raw.get s 0)
      if n > 128 then
        let b ← encodeS s encoding "strict"
        if b.size == 1 then pure (b.get! 0).toNat else over
      else pure n
    | _ => bad
  if n < 0 || n > 0xFFFFFFFF then over
  return n
where bad {α : Type} : M α := do typeError s!"expect bytes or str of length 1, or int, got {← typeName v}"
def winCh (w v : Value) : M Int := do chtype (← (← payload Win w).get).encoding v

def orInt (a b : Int) : Int := Int.ofNat ((a % 0x100000000).toNat ||| (b % 0x100000000).toNat)

def color (v : Value) (allowDefault : Bool) : M Int := do
  let n ← index v
  let most ← getInt "COLORS"
  if n ≥ most then valueError s!"Color number is greater than COLORS-1 ({most - 1})."
  if n < 0 then if allowDefault then return -1 else valueError "Color number is less than 0."
  return n
def pair (v : Value) : M Int := do
  let n ← index v
  if n > 0x7FFFFFFF then valueError "Color pair is greater than maximum (2147483647)."
  if n < 0 then valueError "Color pair is less than 0."
  return n
def component (v : Value) : M Int := do
  let n ← index v
  if n > 1000 then valueError "Color component is greater than 1000"
  if n < 0 then valueError "Color component is less than 0"
  return n

/-- Wide string, with its final zero. -/
def wide (s : String) : ByteArray := s.foldl (fun b c => b ++ leBytes (ordC c) 4) .empty ++ leBytes 0 4

/-- Text in the module's namespace. -/
def publish (names : List (String × Int)) (also : Bool := false) : M Unit := do
  let m ← importModule "_curses"
  for (n, v) in names do setattr m n (.int v)
  if also then
    let m ← importModule "curses"
    for (n, v) in names do setattr m n (.int v)
def updateSize (also : Bool) : M Unit := do publish [("LINES", ← getInt "LINES"), ("COLS", ← getInt "COLS")] also

/-- Split off optional `y, x` in front: name of the method, least and most arguments without them. -/
def coords (n : String) (least most : Nat) (a : Array Value) : M (Option (Int × Int) × Array Value) := do
  let k := a.size
  if least ≤ k && k ≤ most then return (none, a)
  if least + 2 ≤ k && k ≤ most + 2 then return (some (← cInt a[0]!, ← cInt a[1]!), a.extract 2 k)
  typeError s!"_curses.window.{n} requires {least} to {most + 2} arguments"
def yx (n : String) (a : Array Value) : M (Option (Int × Int)) := do
  match a with
  | #[] => return none
  | #[y, x] => return some (← cInt y, ← cInt x)
  | _ => typeError s!"_curses.window.{n} requires 0 to 2 arguments"

/-- Run with the window's attributes changed. -/
def withAttr (w : USize) (attr : Option Int) (act : M Int) : M Int := do
  let some at' := attr | act
  let old ← ci "getattrs" #[.p w]
  discard <| c "wattrset" #[.p w, .i at']
  let r ← act
  discard <| c "wattrset" #[.p w, .i old]
  return r

/-- `putwin` and `getwin` go through a temporary file. -/
def withFile {α : Type} (act : USize → M α) : M α := do
  let fp ← c "tmpfile"
  if fp == 0 then osErr
  try act (usz fp) finally discard <| c "fclose" #[.i fp]

def constants : List (String × Int) := [
  ("ERR", -1), ("OK", 0), ("A_ATTRIBUTES", 0xFFFFFF00), ("A_NORMAL", 0), ("A_STANDOUT", 0x10000), ("A_UNDERLINE", 0x20000), ("A_REVERSE", 0x40000),
  ("A_BLINK", 0x80000), ("A_DIM", 0x100000), ("A_BOLD", 0x200000), ("A_ALTCHARSET", 0x400000), ("A_INVIS", 0x800000), ("A_PROTECT", 0x1000000),
  ("A_CHARTEXT", 0xFF), ("A_COLOR", 0xFF00), ("A_HORIZONTAL", 0x2000000), ("A_LEFT", 0x4000000), ("A_LOW", 0x8000000), ("A_RIGHT", 0x10000000),
  ("A_TOP", 0x20000000), ("A_VERTICAL", 0x40000000), ("A_ITALIC", 0x80000000), ("COLOR_BLACK", 0), ("COLOR_RED", 1), ("COLOR_GREEN", 2),
  ("COLOR_YELLOW", 3), ("COLOR_BLUE", 4), ("COLOR_MAGENTA", 5), ("COLOR_CYAN", 6), ("COLOR_WHITE", 7)]
  -- the first version of the mouse in ncurses, which macOS has, gives 6 bits to each of 4 buttons
  ++ ((List.range (if isMac then 4 else 5)).flatMap fun i => [("PRESSED", 2), ("RELEASED", 1), ("CLICKED", 4), ("DOUBLE_CLICKED", 8), ("TRIPLE_CLICKED", 16)].map
    fun (n, v) => (s!"BUTTON{i + 1}_{n}", Int.ofNat (v * (if isMac then 64 else 32) ^ i)))
  ++ [("BUTTON_SHIFT", plat 0x4000000 0x2000000), ("BUTTON_CTRL", plat 0x2000000 0x1000000), ("BUTTON_ALT", plat 0x8000000 0x4000000), ("ALL_MOUSE_EVENTS", plat 0xFFFFFFF 0x7FFFFFF),
    ("REPORT_MOUSE_POSITION", plat 0x10000000 0x8000000)]

/-- Line-drawing characters: name and place in `acs_map`. -/
def acs : List (String × Char) := [
  ("ULCORNER", 'l'), ("LLCORNER", 'm'), ("URCORNER", 'k'), ("LRCORNER", 'j'), ("LTEE", 't'), ("RTEE", 'u'), ("BTEE", 'v'), ("TTEE", 'w'), ("HLINE", 'q'),
  ("VLINE", 'x'), ("PLUS", 'n'), ("S1", 'o'), ("S9", 's'), ("DIAMOND", '`'), ("CKBOARD", 'a'), ("DEGREE", 'f'), ("PLMINUS", 'g'), ("BULLET", '~'),
  ("LARROW", ','), ("RARROW", '+'), ("DARROW", '.'), ("UARROW", '-'), ("BOARD", 'h'), ("LANTERN", 'i'), ("BLOCK", '0'), ("BSSB", 'l'), ("SSBB", 'm'),
  ("BBSS", 'k'), ("SBBS", 'j'), ("SBSS", 'u'), ("SSSB", 't'), ("SSBS", 'v'), ("BSSS", 'w'), ("BSBS", 'q'), ("SBSB", 'x'), ("SSSS", 'n'), ("S3", 'p'),
  ("S7", 'r'), ("LEQUAL", 'y'), ("GEQUAL", 'z'), ("PI", '{'), ("NEQUAL", '|'), ("STERLING", '}')]

initialize versionT : Value ← mkStructSeq "curses" "ncurses_version" ["major", "minor", "patch"] 3 (noNew := true)

-- ============================================================
-- Windows
-- ============================================================

/-- `addstr` and the like: `n?` tells that a length follows the text. -/
def putText (name wname : String) (n? : Bool) (v : Value) (a : Array Value) : M Value := do
  let k := if n? then 2 else 1
  let (at', a) ← coords name k (k + 1) a
  let len ← if n? then some <$> cInt a[1]! else pure none
  let attr ← match a[k]? with | some x => some <$> long x | none => pure none
  let w ← winOf v
  let (fn, b) ← match a[0]! with
    | .str s =>
      if s.contains '\x00' then valueError "embedded null character"
      pure (wname, wide s)
    | .bytes b =>
      if b.data.contains 0 then valueError "embedded null byte"
      pure (name, b.push 0)
    | x => typeError s!"expect bytes or str, got {← typeName x}"
  let r ← withAttr w attr do
    let tail : Array Arg := #[.b b] ++ (match len with | some n => #[Arg.i n] | none => #[])
    match at' with
    | some (y, x) => ci ("mvw" ++ fn) (#[.p w, .i y, .i x] ++ tail)
    | none => ci ("w" ++ fn) (#[.p w] ++ tail)
  -- the names in the messages are those of the macros
  check r (match fn with | "ins_wstr" => "inswstr" | "ins_nwstr" => "insn_wstr" | n => n)

/-- Read at most 1023 bytes with `wgetnstr` or `winnstr`. -/
def readText (name fn : String) (wait : Bool) (v : Value) (a : Array Value) : M Value := do
  let (at', n?) ← match a with
    | #[] => pure (none, none)
    | #[n] => pure (none, some (← cInt n))
    | #[y, x] => pure (some (← cInt y, ← cInt x), none)
    | #[y, x, n] => pure (some (← cInt y, ← cInt x), some (← cInt n))
    | _ => typeError s!"{name} requires 0 {if wait then "to" else "or"} 3 arguments"
  if let some n := n? then if n < 0 then valueError "'n' must be nonnegative"
  let w ← winOf v
  let buf ← room 1024
  let n := min (n?.getD 1023) 1023
  let (fn, args) := match at' with
    | some (y, x) => ("mvw" ++ fn, #[.p w, .i y, .i x, .b buf, .i n])
    | none => ("w" ++ fn, #[.p w, .b buf, .i n])
  let r ← if wait then blockingInt fn args else ci fn args
  return .bytes (if r == -1 then .empty else upToNul buf)

def refresh (name pad plain : String) (v : Value) (a : Array Value) : M Value := do
  let w ← winOf v
  let ns ← match a.size with
    | 0 => pure #[]
    | 6 => a.mapM cInt
    | _ => typeError s!"_curses.window.{name} requires 0 to 6 arguments"
  if ← isPad w then
    if ns.isEmpty then fail (if name == "refresh" then "refresh() for a pad requires 6 arguments" else s!"{name}() called for a pad requires 6 arguments")
    return ← check (← blockingInt pad (#[.p w] ++ ns.map .i)) pad
  if !ns.isEmpty then typeError s!"{name}() takes no arguments (6 given)"
  check (← blockingInt plain #[.p w]) (if name == "refresh" then pad else plain)

def copyWin (name : String) (v : Value) (a : Array Value) : M Value := do
  if a.size != 1 && a.size != 7 then typeError s!"_curses.window.{name} requires 1 to 7 arguments"
  if !isCls (typeOf a[0]!) windowT then typeError s!"{name}() argument 1 must be _curses.window, not {← typeName a[0]!}"
  let w ← winOf v
  let d ← winOf a[0]!
  if a.size == 1 then return ← check (← ci name #[.p w, .p d]) name
  let n ← (a.extract 1 7).mapM fun x => usz <$> cInt x
  let r ← call10 (← var "copywin") w d n[0]! n[1]! n[2]! n[3]! n[4]! n[5]! (if name == "overlay" then 1 else 0) 0
  check (int32 (toI r)) "copywin"

def getKeyCode (name : String) (v : Value) (a : Array Value) : M Int := do
  let w ← winOf v
  match ← yx name a with
  | none => blockingInt "wgetch" #[.p w]
  | some (y, x) => blockingInt "mvwgetch" #[.p w, .i y, .i x]

def subWindow (name : String) (a : Array Value) : M (Array Int) := do
  match a.size with
  | 2 => return #[0, 0] ++ (← a.mapM cInt)
  | 4 => a.mapM cInt
  | _ => typeError s!"_curses.window.{name} requires 2 to 4 arguments"

initialize do
  let t := windowT
  regStatic t "__new__" fun _ _ => typeError "cannot create '_curses.window' instances"
  regS t "__del__" "" fun v _ => do
    let w ← winOf v
    if w != 0 && w != (← stdscr) then discard <| c "delwin" #[.p w]
    return .none
  regGet t "encoding" (fun v => do return .str (← (← payload Win v).get).encoding) (some fun v x => do
    if x matches .unbound then typeError "encoding may not be deleted"
    let .str s := x.prim | typeError "setting encoding to a non-string"
    discard <| encodeS s "ascii" "strict"
    (← payload Win v).modify ({ · with encoding := s }))
  let r (n sig : String) (f : Value → Array Value → M Value) := regS t n sig f
  let raw (n : String) (f : Value → Array Value → M Value) := reg t n fun a kw => do
    if !kw.isEmpty then typeError s!"_curses.window.{n}() takes no keyword arguments"
    f a[0]! (a.extract 1 a.size)
  for (n, f) in [("untouchwin", "untouchwin"), ("touchwin", "touchwin"), ("redrawwin", "redrawwin"), ("insertln", "winsertln"), ("erase", "werase"),
      ("deleteln", "wdeleteln")] do
    r n "" fun v _ => do check (← ci f #[.p (← winOf v)]) f
  for (n, f) in [("syncup", "wsyncup"), ("syncdown", "wsyncdown"), ("standend", "wstandend"), ("standout", "wstandout"), ("cursyncup", "wcursyncup"),
      ("clrtoeol", "wclrtoeol"), ("clrtobot", "wclrtobot"), ("clear", "wclear")] do
    r n "" fun v _ => do discard <| c f #[.p (← winOf v)]; return .none
  r "is_wintouched" "" fun v _ => do return .bool ((← c "is_wintouched" #[.p (← winOf v)]) % 256 != 0)
  for (n, f) in [("idcok", "idcok"), ("immedok", "immedok"), ("timeout", "wtimeout")] do
    r n "arg, /" fun v a => do discard <| c f #[.p (← winOf v), .i (← cInt a[0]!)]; return .none
  for (n, f) in [("clearok", "clearok"), ("idlok", "idlok"), ("keypad", "keypad"), ("leaveok", "leaveok"), ("nodelay", "nodelay"),
      ("notimeout", "notimeout"), ("scrollok", "scrollok"), ("syncok", "syncok"), ("insdelln", "winsdelln")] do
    r n "arg, /" fun v a => do check (← ci f #[.p (← winOf v), .i (← cInt a[0]!)]) f
  for (n, f) in [("mvwin", "mvwin"), ("mvderwin", "mvderwin"), ("move", "wmove"), ("resize", "wresize")] do
    r n "y, x, /" fun v a => do check (← ci f #[.p (← winOf v), .i (← cInt a[0]!), .i (← cInt a[1]!)]) f
  for (n, f, g) in [("getyx", "getcury", "getcurx"), ("getbegyx", "getbegy", "getbegx"), ("getmaxyx", "getmaxy", "getmaxx"), ("getparyx", "getpary", "getparx")] do
    r n "" fun v _ => do
      let w ← winOf v
      return .tuple #[.int (← ci f #[.p w]), .int (← ci g #[.p w])]
  raw "addch" fun v a => do
    let (at', a) ← coords "addch" 1 2 a
    let attr ← match a[1]? with | some x => long x | none => pure 0
    let w ← winOf v
    let put (n : String) (x : Arg) : M Int := do
      match at' with
      | some (y, x') => ci ("mvw" ++ n) #[.p w, .i y, .i x', x]
      | none => ci ("w" ++ n) #[.p w, x]
    match a[0]! with
    | .str s =>
      if s.length != 1 then typeError s!"expect bytes or str of length 1, or int, got a str of length {s.length}"
      let cell ← room 32
      discard <| c "setcchar" #[.b cell, .b (wide s), .i attr, .i ((attr % 0x10000).toNat / 256 : Nat), .null]
      check (← put "add_wch" (.b cell)) "add_wch"
    | x => check (← put "addch" (.i (orInt (← winCh v x) attr))) "addch"
  raw "addstr" (putText "addstr" "addwstr" false)
  raw "addnstr" (putText "addnstr" "addnwstr" true)
  raw "insstr" (putText "insstr" "ins_wstr" false)
  raw "insnstr" (putText "insnstr" "ins_nwstr" true)
  for n in ["attroff", "attron", "attrset"] do
    r n "attr, /" fun v a => do check (← ci ("w" ++ n) #[.p (← winOf v), .i (← long a[0]!)]) n
  let withCh (v : Value) (a : Array Value) : M Int := do return orInt (← winCh v a[0]!) (← if a[1]! matches .unbound then pure 0 else long a[1]!)
  r "bkgd" "ch, attr=, /" fun v a => do check (← ci "wbkgd" #[.p (← winOf v), .i (← withCh v a)]) "bkgd"
  r "bkgdset" "ch, attr=, /" fun v a => do discard <| c "wbkgdset" #[.p (← winOf v), .i (← withCh v a)]; return .none
  r "echochar" "ch, attr=, /" fun v a => do
    let w ← winOf v
    check (← ci (if ← isPad w then "pechochar" else "wechochar") #[.p w, .i (← withCh v a)]) "echochar"
  r "border" "ls=, rs=, ts=, bs=, tl=, tr=, bl=, br=, /" fun v a => do
    let n ← a.mapM fun x => if x matches .unbound then pure (0 : USize) else usz <$> winCh v x
    discard <| call10 (← var "wborder") (← winOf v) n[0]! n[1]! n[2]! n[3]! n[4]! n[5]! n[6]! n[7]! 0
    return .none
  raw "box" fun v a => do
    if a.size != 0 && a.size != 2 then typeError "_curses.window.box requires 0 to 2 arguments"
    let n ← a.mapM (winCh v)
    discard <| c "box" #[.p (← winOf v), .i (n[0]?.getD 0), .i (n[1]?.getD 0)]
    return .none
  raw "chgat" fun v a => do
    let (at', num, attr) ← match a with
      | #[x] => pure (none, -1, ← long x)
      | #[n, x] => pure (none, ← cInt n, ← long x)
      | #[y, x, l] => pure (some (← cInt y, ← cInt x), -1, ← long l)
      | #[y, x, n, l] => pure (some (← cInt y, ← cInt x), ← cInt n, ← long l)
      | _ => typeError "chgat requires 1 to 4 arguments"
    let w ← winOf v
    let attr := (attr % 0x100000000).toNat
    let color := attr / 256 % 256
    let attr := attr / 256 * 256
    match at' with
    | some (y, x) =>
      let r ← ci "mvwchgat" #[.p w, .i y, .i x, .i num, .i attr, .i color, .null]
      discard <| c "touchline" #[.p w, .i y, .i 1]
      check r "chgat"
    | none =>
      let y ← ci "getcury" #[.p w]
      let r ← ci "wchgat" #[.p w, .i num, .i attr, .i color, .null]
      discard <| c "touchline" #[.p w, .i y, .i 1]
      check r "chgat"
  raw "delch" fun v a => do
    let w ← winOf v
    match ← yx "delch" a with
    | none => check (← ci "wdelch" #[.p w]) "wdelch"
    | some (y, x) => check (← ci "mvwdelch" #[.p w, .i y, .i x]) "mvwdelch"
  raw "derwin" fun v a => do
    let n ← subWindow "derwin" a
    orNull (← c "derwin" (#[.p (← winOf v)] ++ n.map .i))
  for n in ["subwin", "subpad"] do
    raw n fun v a => do
      let n ← subWindow "subwin" a
      let s ← (← payload Win v).get
      orNull (← c (if ← isPad s.win then "subpad" else "subwin") (#[.p s.win] ++ n.map .i)) (some s.encoding)
  r "enclose" "y, x, /" fun v a => do return .bool ((← c "wenclose" #[.p (← winOf v), .i (← cInt a[0]!), .i (← cInt a[1]!)]) % 256 != 0)
  r "getbkgd" "" fun v _ => do return .int ((← c "getbkgd" #[.p (← winOf v)]) % 0x100000000)
  raw "getch" fun v a => do return .int (← getKeyCode "getch" v a)
  raw "getkey" fun v a => do
    let n ← getKeyCode "getkey" v a
    if n == -1 then
      (← signalHook.get)
      fail "no input"
    if n ≤ 255 then return .str (chrN n.toNat).toString
    return .str (fsDecode (← cstrAt (usz (← c "keyname" #[.i n]))))
  raw "get_wch" fun v a => do
    let w ← winOf v
    let out ← room 8
    let n ← match ← yx "get_wch" a with
      | none => blockingInt "wget_wch" #[.p w, .b out]
      | some (y, x) => blockingInt "mvwget_wch" #[.p w, .i y, .i x, .b out]
    if n == -1 then
      (← signalHook.get)
      fail "no input"
    return if n == 256 then .int (i32 out 0) else .str (chrN (u32 out 0)).toString
  raw "getstr" (readText "getstr" "getnstr" true)
  raw "instr" (readText "instr" "innstr" false)
  for (n, f) in [("hline", "whline"), ("vline", "wvline")] do
    raw n fun v a => do
      let (at', a) ← coords n 2 3 a
      let w ← winOf v
      let ch ← winCh v a[0]!
      let len ← cInt a[1]!
      let attr ← match a[2]? with | some x => long x | none => pure 0
      if let some (y, x) := at' then if (← ci "wmove" #[.p w, .i y, .i x]) == -1 then return ← failed "wmove"
      check (← ci f #[.p w, .i (orInt ch attr), .i len]) n
  raw "insch" fun v a => do
    let (at', a) ← coords "insch" 1 2 a
    let w ← winOf v
    let ch := orInt (← winCh v a[0]!) (← match a[1]? with | some x => long x | none => pure 0)
    check (← match at' with | none => ci "winsch" #[.p w, .i ch] | some (y, x) => ci "mvwinsch" #[.p w, .i y, .i x, .i ch]) "insch"
  raw "inch" fun v a => do
    let w ← winOf v
    let n ← match ← yx "inch" a with | none => c "winch" #[.p w] | some (y, x) => c "mvwinch" #[.p w, .i y, .i x]
    return .int (n % 0x100000000)
  r "is_linetouched" "line, /" fun v a => do
    let n ← c "is_linetouched" #[.p (← winOf v), .i (← cInt a[0]!)]
    if n % 256 == 255 then typeError "is_linetouched: line number outside of boundaries"
    return .bool (n % 256 != 0)
  raw "noutrefresh" (refresh "noutrefresh" "pnoutrefresh" "wnoutrefresh")
  raw "refresh" (refresh "refresh" "prefresh" "wrefresh")
  raw "overlay" (copyWin "overlay")
  raw "overwrite" (copyWin "overwrite")
  r "putwin" "file, /" fun v a => withFile fun fp => do
    discard <| check (← ci "putwin" #[.p (← winOf v), .p fp]) "putwin"
    discard <| c "fseek" #[.p fp, .i 0, .i 0]
    let mut res := Value.none
    repeat
      let buf ← room 8192
      let n ← c "fread" #[.b buf, .i 1, .i 8192, .p fp]
      if n ≤ 0 then break
      res ← callMeth a[0]! "write" #[.bytes (buf.extract 0 n.toNat)]
    return res
  r "redrawln" "beg, num, /" fun v a => do check (← ci "wredrawln" #[.p (← winOf v), .i (← cInt a[0]!), .i (← cInt a[1]!)]) "redrawln"
  r "setscrreg" "top, bottom, /" fun v a => do check (← ci "wsetscrreg" #[.p (← winOf v), .i (← cInt a[0]!), .i (← cInt a[1]!)]) "wsetscrreg"
  raw "scroll" fun v a => do
    let w ← winOf v
    match a with
    | #[] => check (← ci "scroll" #[.p w]) "scroll"
    | #[n] => check (← ci "wscrl" #[.p w, .i (← cInt n)]) "scroll"
    | _ => typeError "_curses.window.scroll requires 0 to 1 arguments"
  raw "touchline" fun v a => do
    let w ← winOf v
    if a.size != 2 && a.size != 3 then typeError "_curses.window.touchline requires 2 to 3 arguments"
    let s ← cInt a[0]!
    let n ← cInt a[1]!
    check (← if a.size == 2 then ci "touchline" #[.p w, .i s, .i n] else do ci "wtouchln" #[.p w, .i s, .i n, .i (if ← truthy a[2]! then 1 else 0)]) "touchline"
-- ============================================================
-- The module
-- ============================================================

initialize do
  nativeCond.modify (·.insert "_curses" load)
  defMod "_curses" do
    discard <| load
    let l ← mkCell (#[] : Array (String × Value))
    let f (n sig : String) (act : Array Value → M Value) : M Unit := do let x ← fnS "_curses" n sig act; l.modify (·.push x)
    let truth (x : Int) : Value := .bool (x % 256 != 0)
    let flag (v : Value) : M Bool := do if v matches .unbound then return true else truthy v
    for n in ["beep", "def_prog_mode", "def_shell_mode", "doupdate", "endwin", "flash", "nocbreak", "noecho", "nonl", "noraw", "reset_prog_mode",
        "reset_shell_mode", "resetty", "savetty"] do
      f n "" fun _ => do initialised; check (← ci n) n
    for n in ["cbreak", "echo", "nl", "raw"] do
      f n "flag=, /" fun a => do
        let b ← flag a[0]!
        initialised
        check (← ci (if b then n else "no" ++ n)) n
    for n in ["can_change_color", "has_colors", "has_ic", "has_il", "isendwin"] do f n "" fun _ => do initialised; return truth (← c n)
    for n in ["flushinp", "noqiflush"] do f n "" fun _ => do initialised; discard <| c n; return .none
    f "baudrate" "" fun _ => do initialised; return .int (← ci "baudrate")
    f "termattrs" "" fun _ => do initialised; return .int ((← c "termattrs") % 0x100000000)
    for n in ["longname", "termname"] do f n "" fun _ => do initialised; return .bytes (← cstrAt (usz (← c n)))
    f "erasechar" "" fun _ => do initialised; return .bytes ⟨#[((← c "erasechar") % 256).toNat.toUInt8]⟩
    f "killchar" "" fun _ => do return .bytes ⟨#[((← c "killchar") % 256).toNat.toUInt8]⟩
    f "filter" "" fun _ => do discard <| c "filter"; return .none
    let colorFn := "init_extended_color"
    f "color_content" "color_number, /" fun a => do
      let n ← color a[0]! false
      colored
      let b ← room 12
      let p ← dataPtr b
      if (← ci "extended_color_content" #[.i n, .p p, .p (p + 4), .p (p + 8)]) == -1 then failed "extended_color_content"
      return .tuple #[.int (i32 (← memRead p 12) 0), .int (i32 (← memRead p 12) 4), .int (i32 b 8)]
    f "init_color" "color_number, r, g, b, /" fun a => do
      let n ← color a[0]! false
      let (r, g, b) := (← component a[1]!, ← component a[2]!, ← component a[3]!)
      colored
      check (← ci colorFn #[.i n, .i r, .i g, .i b]) colorFn
    let badPair {α : Type} (n : Int) (fn : String) : M α := do
      let most ← getInt "COLOR_PAIRS"
      if n ≥ most then valueError s!"Color pair is greater than COLOR_PAIRS-1 ({most - 1})."
      failed fn
    f "init_pair" "pair_number, fg, bg, /" fun a => do
      let n ← pair a[0]!
      let fg ← color a[1]! true
      let bg ← color a[2]! true
      colored
      if (← ci "init_extended_pair" #[.i n, .i fg, .i bg]) == -1 then badPair n "init_extended_pair"
      return .none
    f "pair_content" "pair_number, /" fun a => do
      let n ← pair a[0]!
      colored
      let b ← room 8
      let p ← dataPtr b
      if (← ci "extended_pair_content" #[.i n, .p p, .p (p + 4)]) == -1 then badPair n "extended_pair_content"
      return .tuple #[.int (i32 (← memRead p 8) 0), .int (i32 b 4)]
    f "color_pair" "pair_number, /" fun a => do
      let n ← pair a[0]!
      colored
      return .int (n * 256 % 0x10000)
    f "pair_number" "attr, /" fun a => do
      let n ← cInt a[0]!
      colored
      return .int (n / 256 % 256)
    f "curs_set" "visibility, /" fun a => do
      let n ← cInt a[0]!
      initialised
      let r ← ci "curs_set" #[.i n]
      if r == -1 then failed "curs_set"
      return .int r
    f "delay_output" "ms, /" fun a => do let n ← cInt a[0]!; initialised; check (← ci "delay_output" #[.i n]) "delay_output"
    f "getsyx" "" fun _ => do
      initialised
      let w ← peek (← var "newscr")
      if w == 0 then return .tuple #[.int 0, .int 0]
      if (← c "is_leaveok" #[.p w]) % 256 != 0 then return .tuple #[.int (-1), .int (-1)]
      return .tuple #[.int (← ci "getcury" #[.p w]), .int (← ci "getcurx" #[.p w])]
    f "setsyx" "y, x, /" fun a => do
      let y ← cInt a[0]!
      let x ← cInt a[1]!
      initialised
      let w ← peek (← var "newscr")
      if w != 0 then
        let off := y == -1 && x == -1
        discard <| c "leaveok" #[.p w, .i (if off then 1 else 0)]
        if !off then discard <| c "wmove" #[.p w, .i y, .i x]
      return .none
    f "getmouse" "" fun _ => do
      initialised
      let b ← room 24
      if (← ci "getmouse" #[.b b]) == -1 then failed "getmouse"
      return .tuple #[.int (getN b 0 2).toUInt16.toInt16.toInt, .int (i32 b 4), .int (i32 b 8), .int (i32 b 12), .int (u32 b 16)]
    f "ungetmouse" "id, x, y, z, bstate, /" fun a => do
      let e := struct [(← short a[0]!, 4), (← cInt a[1]!, 4), (← cInt a[2]!, 4), (← cInt a[3]!, 4), (← index a[4]!, 4)]
      initialised
      check (← ci "ungetmouse" #[.b e]) "ungetmouse"
    f "getwin" "file, /" fun a => do
      initialised
      withFile fun fp => do
        let d ← callMeth a[0]! "read" #[]
        let .bytes b := d.prim | typeError s!"f.read() returned {← typeName d} instead of bytes"
        if (← c "fwrite" #[.b b, .i 1, .i b.size, .p fp]) != b.size then osErr
        discard <| c "fseek" #[.p fp, .i 0, .i 0]
        orNull (← c "getwin" #[.p fp])
    f "halfdelay" "tenths, /" fun a => do
      let n ← long a[0]!
      if n < 0 then raise "OverflowError" "unsigned byte integer is less than minimum"
      if n > 255 then raise "OverflowError" "unsigned byte integer is greater than maximum"
      initialised
      check (← ci "halfdelay" #[.i n]) "halfdelay"
    f "has_key" "key, /" fun a => do let n ← cInt a[0]!; initialised; return truth (← c "has_key" #[.i n])
    f "initscr" "" fun _ => do
      if (← st.get).init then
        let w ← stdscr
        discard <| c "wrefresh" #[.p w]
        return ← newWin w
      let w ← c "initscr"
      if w == 0 then fail "curses function returned NULL"
      st.modify ({ · with init := true, setup := true })
      let map ← var "acs_map"
      publish (← acs.mapM fun (n, ch) => return ("ACS_" ++ n, ((← peek32 (map + 4 * ch.toNat.toUSize)).toNat : Int)))
      updateSize false
      let v ← newWin (usz w)
      st.modify ({ · with encoding := "utf-8" })
      let e ← (← payload Win v).get
      st.modify ({ · with encoding := e.encoding })
      return v
    f "setupterm" "term=, fd=" fun a => do
      let term ← match a[0]! with
        | .unbound | .none => pure none
        | v =>
          let .str s := v.prim | typeError s!"setupterm() argument 'term' must be str or None, not {← typeName v}"
          if s.contains '\x00' then valueError "embedded null character"
          pure (some s.toUTF8)
      let mut fd ← if a[1]! matches .unbound then pure (-1) else cInt a[1]!
      if fd == -1 then
        let out := (← tryAttr (← importModule "sys") "stdout").getD .none
        if out matches .none then fail "lost sys.stdout"
        fd ← (fun p => (p.1.toNat : Int)) <$> Fault.fdOf out
      if !(← st.get).setup then
        let e ← room 8
        if (← ci "setupterm" #[(term.map z).getD .null, .i fd, .b e]) == -1 then
          fail (match i32 e 0 with | 0 => "setupterm: could not find terminal" | -1 => "setupterm: could not find terminfo database" | _ => "setupterm: unknown error")
      st.modify ({ · with setup := true })
      return .none
    f "get_escdelay" "" fun _ => do return .int (← getInt "ESCDELAY")
    f "get_tabsize" "" fun _ => do return .int (← getInt "TABSIZE")
    for (n, what) in [("set_escdelay", "ms"), ("set_tabsize", "size")] do
      f n (what ++ ", /") fun a => do
        let k ← cInt a[0]!
        if k ≤ 0 then valueError s!"{what} must be > 0"
        check (← ci n #[.i k]) n
    f "intrflush" "flag, /" fun a => do let b ← truthy a[0]!; initialised; check (← ci "intrflush" #[.null, .i (if b then 1 else 0)]) "intrflush"
    f "meta" "yes, /" fun a => do let b ← truthy a[0]!; initialised; check (← ci "meta" #[.p (← stdscr), .i (if b then 1 else 0)]) "meta"
    f "is_term_resized" "nlines, ncols, /" fun a => do
      let y ← cInt a[0]!
      let x ← cInt a[1]!
      initialised
      return truth (← c "is_term_resized" #[.i y, .i x])
    f "keyname" "key, /" fun a => do
      let n ← cInt a[0]!
      initialised
      if n < 0 then valueError "invalid key number"
      return .bytes (← cstrAt (usz (← c "keyname" #[.i n])))
    f "mouseinterval" "interval, /" fun a => do let n ← cInt a[0]!; initialised; check (← ci "mouseinterval" #[.i n]) "mouseinterval"
    f "mousemask" "newmask, /" fun a => do
      let n ← index a[0]!
      initialised
      let old ← room 8
      let now ← c "mousemask" #[.i (n % 0x100000000), .b old]
      return .tuple #[.int (now % 0x100000000), .int (u32 old 0)]
    f "napms" "ms, /" fun a => do let n ← cInt a[0]!; initialised; return .int (← ci "napms" #[.i n])
    f "newpad" "nlines, ncols, /" fun a => do
      let y ← cInt a[0]!
      let x ← cInt a[1]!
      initialised
      orNull (← c "newpad" #[.i y, .i x])
    let nw ← fnV "newwin" fun a kw => do
      if !kw.isEmpty then typeError "_curses.newwin() takes no keyword arguments"
      if a.size != 2 && a.size != 4 then typeError "_curses.newwin requires 2 to 4 arguments"
      let n ← a.mapM cInt
      initialised
      orNull (← c "newwin" #[.i n[0]!, .i n[1]!, .i (n[2]?.getD 0), .i (n[3]?.getD 0)])
    l.modify (·.push ("newwin", nw))
    f "putp" "string, /" fun a => do
      let some b ← (if a[0]! matches .str _ then pure none else bytesOf? a[0]!) | typeError s!"a bytes-like object is required, not '{← typeName a[0]!}'"
      discard <| noNul b "embedded null byte"
      check (← ci "putp" #[z b]) "putp"
    f "qiflush" "flag=, /" fun a => do
      let b ← flag a[0]!
      initialised
      discard <| c (if b then "qiflush" else "noqiflush")
      return .none
    f "update_lines_cols" "" fun _ => do updateSize true; return .none
    for n in ["resizeterm", "resize_term"] do
      f n "nlines, ncols, /" fun a => do
        let y ← short a[0]!
        let x ← short a[1]!
        initialised
        discard <| check (← ci n #[.i y, .i x]) n
        updateSize true
        return .none
    f "start_color" "" fun _ => do
      initialised
      if (← ci "start_color") == -1 then failed "start_color"
      st.modify ({ · with colors := true })
      publish [("COLORS", ← getInt "COLORS"), ("COLOR_PAIRS", ← getInt "COLOR_PAIRS")]
      return .none
    f "use_default_colors" "" fun _ => do colored; check (← ci "use_default_colors") "use_default_colors"
    for n in ["tigetflag", "tigetnum"] do
      f n "capname, /" fun a => do
        let s ← strArg n a[0]!
        setupDone
        return .int (← ci n #[z s])
    f "tigetstr" "capname, /" fun a => do
      let s ← strArg "tigetstr" a[0]!
      setupDone
      let p ← c "tigetstr" #[z s]
      if p == 0 || p == -1 then return .none
      return .bytes (← cstrAt (usz p))
    f "tparm" "str, i1=, i2=, i3=, i4=, i5=, i6=, i7=, i8=, i9=, /" fun a => do
      let some s ← (if a[0]! matches .str _ then pure none else bytesOf? a[0]!) | typeError s!"a bytes-like object is required, not '{← typeName a[0]!}'"
      discard <| noNul s "embedded null byte"
      let n ← (a.extract 1 10).mapM fun x => if x matches .unbound then pure (0 : USize) else usz <$> cInt x
      setupDone
      let s ← fresh (s.push 0)
      let p ← call10 (← var "tparm") (← dataPtr s) n[0]! n[1]! n[2]! n[3]! n[4]! n[5]! n[6]! n[7]! n[8]!
      -- the text stays alive until here
      if p == 0 || s.isEmpty then fail "tparm() returned NULL"
      return .bytes (← cstrAt p)
    f "typeahead" "fd, /" fun a => do let n ← cInt a[0]!; initialised; check (← ci "typeahead" #[.i n]) "typeahead"
    f "unctrl" "ch, /" fun a => do
      initialised
      return .bytes (← cstrAt (usz (← c "unctrl" #[.i (← chtype (← st.get).encoding a[0]!)])))
    f "ungetch" "ch, /" fun a => do
      initialised
      check (← ci "ungetch" #[.i (← chtype (← st.get).encoding a[0]!)]) "ungetch"
    f "unget_wch" "ch, /" fun a => do
      initialised
      let n ← match a[0]! with
        | .str s =>
          if s.length != 1 then typeError s!"expect str of length 1 or int, got a str of length {s.length}"
          pure (ordC (String.Pos.Raw.get s 0) : Int)
        | .int n =>
          if n < -0x8000000000000000 || n > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "int doesn't fit in long"
          if n < -0x80000000 || n > 0x7FFFFFFF then raise "OverflowError" "character doesn't fit in wchar_t"
          pure n
        | v => typeError s!"expect str of length 1 or int, got {← typeName v}"
      check (← ci "unget_wch" #[.i n]) "unget_wch"
    f "use_env" "flag, /" fun a => do discard <| c "use_env" #[.i (if ← truthy a[0]! then 1 else 0)]; return .none
    f "has_extended_color_support" "" fun _ => return .bool true
    -- names of the keys, as told by the library
    let mut keys : List (String × Value) := []
    for k in [257:511] do
      let n := fsDecode (← cstrAt (usz (← c "keyname" #[.i k])))
      if n.isEmpty || n == "UNKNOWN KEY" then continue
      let n := if n.startsWith "KEY_F(" then String.ofList (n.toList.filter fun c => c != '(' && c != ')') else n
      keys := (n, .int k) :: keys
    -- `ncurses 6.4.20240113`
    let v := (((fsDecode (← cstrAt (usz (← c "curses_version")))).splitOn " ").getLast!.splitOn ".").map fun s => Value.int (s.toNat?.getD 0)
    return (← l.get).toList ++ constants.map (fun (n, v) => (n, .int v)) ++ keys ++ [("KEY_MIN", .int 257), ("KEY_MAX", .int 511),
      ("error", errT), ("window", windowT), ("version", .bytes "2.2".toUTF8), ("__version__", .bytes "2.2".toUTF8),
      ("ncurses_version", ← structSeq versionT 3 v.toArray)]

-- ============================================================
-- Panels
-- ============================================================

structure Panel where
  pan : USize
  win : Value
  user : Value := .unbound
  deriving Nonempty
/-- The panels alive: address, and weak reference to the object. -/
initialize panels : Cell (Array (USize × Value)) ← mkCell #[]

def panelFail {α : Type} (n : String) : M α := do throw (← call panelErrT #[.str n])
def panelCheck (r : Int) (n : String) : M Value := do if r == -1 then panelFail s!"{n}() returned ERR" else return .none
def findPanel (p : Int) (who : String) : M Value := do
  if p == 0 then return .none
  for (q, w) in ← panels.get do
    if q == usz p then
      let v ← call w #[]
      if !(v matches .none) then return v
  raise "RuntimeError" s!"{who}: can't find Panel Object"

initialize do
  let t := panelT
  let get (v : Value) : M Panel := do (← payload Panel v).get
  regStatic t "__new__" fun _ _ => typeError "cannot create '_curses_panel.panel' instances"
  regS t "__del__" "" fun v _ => do
    let p ← get v
    if p.pan == 0 then return .none
    (← payload Panel v).modify ({ · with pan := 0, user := .unbound })
    discard <| c "del_panel" #[.p p.pan]
    panels.modify (·.filter (·.1 != p.pan))
    return .none
  for (n, f) in [("bottom", "bottom_panel"), ("hide", "hide_panel"), ("show", "show_panel"), ("top", "top_panel")] do
    regS t n "" fun v _ => do panelCheck (← ci f #[.p (← get v).pan]) n
  for (n, f) in [("above", "panel_above"), ("below", "panel_below")] do
    regS t n "" fun v _ => do findPanel (← c f #[.p (← get v).pan]) f
  regS t "hidden" "" fun v _ => do return .bool ((← ci "panel_hidden" #[.p (← get v).pan]) != 0)
  regS t "move" "y, x, /" fun v a => do
    panelCheck (← ci "move_panel" #[.p (← get v).pan, .i (← cInt a[0]!), .i (← cInt a[1]!)]) "move_panel"
  regS t "window" "" fun v _ => do return (← get v).win
  let window (fn : String) (x : Value) : M USize := do
    if !isCls (typeOf x) windowT then typeError s!"{fn}() argument must be _curses.window, not {← typeName x}"
    winOf x
  regS t "replace" "win, /" fun v a => do
    let w ← window "replace" a[0]!
    if (← ci "replace_panel" #[.p (← get v).pan, .p w]) == -1 then panelFail "replace_panel() returned ERR"
    (← payload Panel v).modify ({ · with win := a[0]! })
    return .none
  regS t "set_userptr" "obj, /" fun v a => do
    initialised
    (← payload Panel v).modify ({ · with user := a[0]! })
    return .none
  regS t "userptr" "" fun v _ => do
    initialised
    match (← get v).user with
    | .unbound => panelFail "no userptr set"
    | u => return u
  nativeCond.modify (·.insert "_curses_panel" loadPanel)
  defMod "_curses_panel" do
    discard <| loadPanel
    discard <| importModule "_curses"
    let f := fnS "_curses_panel"
    return [
      ← f "new_panel" "win, /" fun a => do
        let w ← window "new_panel" a[0]!
        initialised
        let p ← c "new_panel" #[.p w]
        if p == 0 then panelFail "curses function returned NULL"
        let v ← mkInst panelT ({ pan := usz p, win := a[0]! } : Panel)
        -- programs cannot make such references
        let weakly (b : Bool) : M Unit := do if let .cls r := panelT then modCls r ({ · with hasWeak := b })
        weakly true
        let r ← mkWeak weakT v .none
        weakly false
        panels.modify (·.push (usz p, r))
        return v,
      ← f "bottom_panel" "" fun _ => do initialised; findPanel (← c "panel_above" #[.null]) "panel_above",
      ← f "top_panel" "" fun _ => do initialised; findPanel (← c "panel_below" #[.null]) "panel_below",
      ← f "update_panels" "" fun _ => do initialised; discard <| c "update_panels"; return .none,
      ("error", panelErrT), ("panel", panelT), ("version", .str "2.1"), ("__version__", .str "2.1")]

end LeanPython.VM.CursesMod
