/- `readline`: a port of CPython's `readline.c` on top of the system's GNU readline, found at run time. -/
import LeanPython.VM.Lib.Misc
set_option autoImplicit false

namespace LeanPython.VM.ReadlineMod
open Ffi

initialize loaded : Cell (Option Bool) ← mkCell none
def load : BaseIO Bool := do
  if let some b := ← loaded.get then return b
  let ok ← openLib ["libreadline.so.8", "libreadline.so.7"] ["/usr/lib/libedit.3.dylib"]
  loaded.set (some ok)
  return ok

structure State where
  display : Value := .none
  startup : Value := .none
  preInput : Value := .none
  completer : Value := .none
  begidx : Int := 0
  endidx : Int := 0
  /-- Lines written to the history file (-1: all). -/
  length : Int := -1
  auto : Bool := true
  delims : USize := 0
  /-- Line read, once complete; 0 at the end of the input. -/
  line : Option USize := none
instance : Nonempty State := ⟨{}⟩
initialize st : Cell State ← mkCell {}

@[extern c inline "({ ((size_t*)#1)[0] = #2; 0; })"] private opaque pokePrim (p v : USize) : BaseIO UInt32
/-- Address of a variable of the library. -/
def var (n : String) : M USize := do
  -- the names of the C library's files on macOS
  let n := if isMac && (n == "stdin" || n == "stdout") then s!"__{n}p" else n
  match ← sym? n with | some p => return p | none => raise "NotImplementedError" s!"{n} is not available on this platform"
def getInt (n : String) : M Int := return (← peek32 (← var n)).toInt32.toInt
def setInt (n : String) (v : UInt32) : M Unit := do poke32 (← var n) v
/-- The same for a variable that libedit does not have. -/
def setInt? (n : String) (v : UInt32) : M Unit := do if let some p := ← sym? n then poke32 p v
def getPtr (n : String) : M USize := do peek (← var n)
def setPtr (n : String) (v : USize) : M Unit := do discard <| pokePrim (← var n) v

def encode (v : Value) : M ByteArray := do
  let some s := v.prim.text? | typeError s!"argument must be str, not {← typeName v}"
  let b ← fsEncode s
  if b.data.contains 0 then valueError "embedded null byte"
  return b
def decode (p : USize) : BaseIO Value := do if p == 0 then return .str "" else return mkText (fsDecode (← cstrAt p))
def strdup (b : ByteArray) : M USize := return usz (← c "strdup" #[z b])

-- ============================================================
-- Functions called by the library, always while the interpreter lock is held
-- ============================================================

def onHook (f : Value) : BaseIO UInt32 := do
  if f matches .none then return 0
  let act : M UInt32 := do
    let r ← call f #[]
    if r matches .none then return 0
    return (← cInt r).toInt32.toUInt32
  match ← act.toBaseIO with | .ok n => return n | .error _ => return 0
@[export lp_rl_startup] def startupCb (_ : UInt32) : BaseIO UInt32 := do onHook (← st.get).startup
@[export lp_rl_preinput] def preInputCb (_ : UInt32) : BaseIO UInt32 := do onHook (← st.get).preInput
@[export lp_rl_line] def lineCb (line : USize) : BaseIO UInt32 := do
  st.modify ({ · with line := some line })
  discard <| c? "rl_callback_handler_remove" #[]
  return 0
@[export lp_rl_display] def displayCb (matches' : USize) (n longest : UInt32) : BaseIO UInt32 := do
  let act : M Unit := do
    let mut a := #[]
    for i in [0:n.toNat] do a := a.push (← decode (← peek (matches' + 8 * (i + 1).toUSize)))
    discard <| call (← st.get).display #[← decode (← peek matches'), ← mkList a, .int longest.toNat]
  discard <| act.toBaseIO
  return 0
@[export lp_rl_entry] def entryCb (text : USize) (state : UInt32) : BaseIO USize := do
  let f := (← st.get).completer
  if f matches .none then return 0
  let act : M USize := do
    setInt "rl_attempted_completion_over" 1
    let r ← call f #[← decode text, .int state.toNat]
    if r matches .none then return 0
    strdup (← encode r)
  match ← act.toBaseIO with | .ok p => return p | .error _ => return 0

@[extern c inline "({ extern uint32_t lp_rl_startup(uint32_t); (size_t)lp_rl_startup; })"] private opaque startupAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_rl_preinput(uint32_t); (size_t)lp_rl_preinput; })"] private opaque preInputAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_rl_line(size_t); (size_t)lp_rl_line; })"] private opaque lineAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern uint32_t lp_rl_display(size_t,uint32_t,uint32_t); (size_t)lp_rl_display; })"] private opaque displayAddr (u : Unit) : BaseIO USize
@[extern c inline "({ extern size_t lp_rl_entry(size_t,uint32_t); (size_t)lp_rl_entry; })"] private opaque entryAddr (u : Unit) : BaseIO USize

@[export lp_rl_complete] def completeCb (text : USize) (start stop : UInt32) : BaseIO USize := do
  let act : M USize := do
    setInt "rl_completion_append_character" 0
    setInt? "rl_completion_suppress_append" 0
    -- positions in characters
    let line ← memRead (← getPtr "rl_line_buffer") stop.toNat
    let a := (fsDecode (line.extract 0 start.toNat)).length
    let b := a + (fsDecode (line.extract start.toNat stop.toNat)).length
    st.modify ({ · with begidx := a, endidx := b })
    return usz (← c "rl_completion_matches" #[.p text, .p (← entryAddr ())])
  match ← act.toBaseIO with | .ok p => return p | .error _ => return 0
@[extern c inline "({ extern size_t lp_rl_complete(size_t,uint32_t,uint32_t); (size_t)lp_rl_complete; })"] private opaque completeAddr (u : Unit) : BaseIO USize

-- ============================================================
-- Reading a line
-- ============================================================

/-- A variable of GNU readline, which libedit does not know. -/
def bindVar (n v : String) : M Unit := do if !isMac then discard <| c "rl_variable_bind" #[z n.toUTF8, z v.toUTF8]
def historyLength : M Int := getInt "history_length"
def freeEntry (e : Int) : M Unit := do
  if isMac then
    -- libedit leaves the entry to us: its line, its data, itself
    let e := usz e
    for p in [← peek e, ← peek (e + 8), e] do discard <| c "free" #[.p p]
  else
    let d ← c "free_history_entry" #[.i e]
    discard <| c "free" #[.i d]

/-- libedit looks at the basic ones. -/
def setDelims (d : USize) : M Unit := do
  if isMac then setPtr "rl_basic_word_break_characters" d
  setPtr "rl_completer_word_break_characters" d

def setup : M Unit := do
  setPtr "rl_readline_name" (← strdup "python".toUTF8)
  -- libedit puts the keys back when it starts
  if isMac then discard <| c "rl_initialize"
  discard <| c "using_history"
  let some insert ← sym? "rl_insert" | return
  let some complete ← sym? "rl_complete" | return
  let meta' ← var "emacs_meta_keymap"
  discard <| c "rl_bind_key" #[.i 9, .p insert]
  discard <| c "rl_bind_key_in_map" #[.i 9, .p complete, .p meta']
  discard <| c "rl_bind_key_in_map" #[.i 27, .p complete, .p meta']
  setPtr "rl_startup_hook" (← startupAddr ())
  setPtr "rl_pre_input_hook" (← preInputAddr ())
  setPtr "rl_attempted_completion_function" (← completeAddr ())
  let d ← strdup " \t\n`~!@#$%^&*()-=+[{]}\\|;:'\",<>/?".toUTF8
  st.modify ({ · with delims := d })
  setDelims d
  if (← ci "isatty" #[.i 1]) == 0 then bindVar "enable-meta-key" "off"
  if isMac then discard <| c "rl_read_init_file" #[.null] else discard <| c "rl_initialize"
  bindVar "enable-bracketed-paste" "off"

/-- A line typed after `prompt`, with its end of line; empty at the end of the input. -/
def readLine (prompt : ByteArray) : M ByteArray := do
  let sin ← getPtr "stdin"
  let sout ← getPtr "stdout"
  if sin != (← getPtr "rl_instream") || sout != (← getPtr "rl_outstream") then
    setPtr "rl_instream" sin
    setPtr "rl_outstream" sout
    discard <| c "rl_prep_terminal" #[.i 1]
  setInt? "rl_catch_signals" 0
  st.modify ({ · with line := none })
  discard <| c "rl_callback_handler_install" #[z prompt, .p (← lineAddr ())]
  while (← st.get).line.isNone do
    -- struct pollfd: descriptor 0, POLLIN
    let r ← blockingInt "poll" #[.b (← fresh (struct [(0, 4), (1, 2), (0, 2)])), .i 1, .i (-1)]
    if r > 0 then discard <| c "rl_callback_read_char"
    else if (← errno) == 4 then
      try (← signalHook.get) catch e =>
        for f in ["rl_free_line_state", "rl_callback_sigcleanup", "rl_cleanup_after_signal", "rl_callback_handler_remove"] do discard <| c? f #[]
        throw e
  let p := (← st.get).line.getD 0
  if p == 0 then return .empty
  let b ← cstrAt p
  if (← st.get).auto && !b.isEmpty then
    let n ← historyLength
    let e := usz (← if n > 0 then c "history_get" #[.i n] else pure 0)
    let last ← if e == 0 then pure .empty else cstrAt (← peek e)
    if last != b then discard <| c "add_history" #[.p p]
  discard <| c "free" #[.p p]
  return b.push 10

/-- `input` when both files are the terminal. -/
def input (sin sout : Value) (prompt : Option Value) : M (Option Value) := do
  let tty (f : Value) (fd : Int) : M Bool := do
    try
      let .int n := (← callMeth f "fileno" #[]).prim | return false
      return n == fd && (← ci "isatty" #[.i fd]) != 0
    catch _ => return false
  if !(← tty sin 0) || !(← tty sout 1) then return none
  if let some f ← tryAttr sout "flush" then discard <| call f #[]
  let b ← readLine (← match prompt with | some p => do fsEncode (← strV p) | none => pure .empty)
  if b.isEmpty then throw (← mkExc (excT "EOFError") #[])
  return some (mkText (fsDecode (b.extract 0 (b.size - 1))))

-- ============================================================
-- The module
-- ============================================================

def fileArg (v : Value) : M (Option ByteArray) := do
  match v with
  | .none | .unbound => return none
  | v => match (← fspathV v).prim with
    | .str s | .wide s => return some (← noNul (← fsEncode s) "embedded null byte")
    | .bytes b => return some (← noNul b "embedded null byte")
    | _ => return none
def argF (f : Option ByteArray) : Arg := match f with | some b => z b | none => .null
def check (e : Int) : M Value := do if e != 0 then osErrN e else return .none
def hook (name : String) (f : Value) (set : State → Value → State) : M Value := do
  let f := dUnb f .none
  if !(f matches .none) && !(← isCallable f) then typeError s!"set_{name}(func): argument not callable"
  st.modify (set · f)
  return .none

initialize do
  nativeCond.modify (·.insert "readline" load)
  let m := "readline"
  let text (n : String) (f : ByteArray → M Unit) : BaseIO (String × Value) := fnS m n "string, /" fun a => do f (← encode a[0]!); return .none
  let truncate (f : Option ByteArray) : M Unit := do
    let n := (← st.get).length
    if n ≥ 0 then discard <| ci "history_truncate_file" #[argF f, .i n]
  let index' (v : Value) : M Int := do
    let n ← cInt v
    if n < 0 then valueError "History index cannot be negative"
    return n
  defMod m do
    let act : M (List (String × Value)) := do
      if !(← load) then return []
      if (← st.get).delims == 0 then setup
      editHook.set (some input)
      return [("__doc__", mkText s!"Importing this module enables command line editing using {plat "GNU" "libedit"} readline."),
        ("_READLINE_VERSION", .int (← getInt "rl_readline_version")), ("_READLINE_RUNTIME_VERSION", .int (← getInt "rl_readline_version")),
        ("_READLINE_LIBRARY_VERSION", ← decode (← getPtr "rl_library_version"))]
    let base ← match ← act.toBaseIO with | .ok l => pure l | .error _ => pure []
    -- libedit cannot add to a history file
    return (if isMac then (·.filter (·.1 != "append_history_file")) else id) <| base ++ [
      ← text "parse_and_bind" fun b => do
        let p ← strdup b
        discard <| c "rl_parse_and_bind" #[.p p]
        discard <| c "free" #[.p p],
      ← fnS m "read_init_file" "filename=, /" fun a => do
        let r ← check (← ci "rl_read_init_file" #[argF (← fileArg a[0]!)])
        bindVar "enable-bracketed-paste" "off"
        return r,
      ← fnS m "read_history_file" "filename=, /" fun a => do check (← ci "read_history" #[argF (← fileArg a[0]!)]),
      ← fnS m "write_history_file" "filename=, /" fun a => do
        let f ← fileArg a[0]!
        let e ← ci "write_history" #[argF f]
        if e == 0 then truncate f
        check e,
      ← fnS m "append_history_file" "nelements, filename=, /" fun a => do
        let n ← cInt a[0]!
        if n < 0 then valueError "nelements must be positive"
        let f ← fileArg a[1]!
        let e ← ci "append_history" #[.i n, argF f]
        if e == 0 then truncate f
        check e,
      ← fnS m "set_history_length" "length, /" fun a => do
        let n ← cInt a[0]!
        st.modify ({ · with length := n })
        return .none,
      ← fnS m "get_history_length" "" fun _ => return .int (← st.get).length,
      ← fnS m "set_completion_display_matches_hook" "function=, /" fun a => do
        let r ← hook "completion_display_matches_hook" a[0]! fun s f => { s with display := f }
        setPtr "rl_completion_display_matches_hook" (← if (← st.get).display matches .none then pure 0 else displayAddr ())
        return r,
      ← fnS m "set_startup_hook" "function=, /" fun a => hook "startup_hook" a[0]! fun s f => { s with startup := f },
      ← fnS m "set_pre_input_hook" "function=, /" fun a => hook "pre_input_hook" a[0]! fun s f => { s with preInput := f },
      ← fnS m "set_completer" "function=, /" fun a => hook "completer" a[0]! fun s f => { s with completer := f },
      ← fnS m "get_completer" "" fun _ => return (← st.get).completer,
      ← fnS m "get_completion_type" "" fun _ => return .int (← getInt "rl_completion_type"),
      ← fnS m "get_begidx" "" fun _ => return .int (← st.get).begidx,
      ← fnS m "get_endidx" "" fun _ => return .int (← st.get).endidx,
      ← text "set_completer_delims" fun b => do
        let d ← strdup b
        let old := (← st.get).delims
        st.modify ({ · with delims := d })
        setDelims d
        discard <| c "free" #[.p old],
      ← fnS m "get_completer_delims" "" fun _ => do decode (← getPtr "rl_completer_word_break_characters"),
      ← fnS m "set_auto_history" "enabled, /" fun a => do
        let b ← truthy a[0]!
        st.modify ({ · with auto := b })
        return .none,
      ← text "add_history" fun b => do discard <| c "add_history" #[z b],
      ← fnS m "remove_history_item" "pos, /" fun a => do
        let n ← index' a[0]!
        let e ← c "remove_history" #[.i n]
        if e == 0 then valueError s!"No history item at position {n}"
        freeEntry e
        return .none,
      ← fnS m "replace_history_item" "pos, line, /" fun a => do
        let n ← index' a[0]!
        let e ← c "replace_history_entry" #[.i n, z (← encode a[1]!), .null]
        if e == 0 then valueError s!"No history item at position {n}"
        freeEntry e
        return .none,
      ← fnS m "get_history_item" "index, /" fun a => do
        let e ← c "history_get" #[.i (← cInt a[0]!)]
        if e == 0 then return .none
        decode (← peek (usz e)),
      ← fnS m "get_current_history_length" "" fun _ => return .int (← historyLength),
      ← fnS m "get_line_buffer" "" fun _ => do decode (← getPtr "rl_line_buffer"),
      ← fnS m "clear_history" "" fun _ => do discard <| c "clear_history"; return .none,
      ← text "insert_text" fun b => do discard <| c "rl_insert_text" #[z b],
      ← fnS m "redisplay" "" fun _ => do discard <| c "rl_redisplay"; return .none]

end LeanPython.VM.ReadlineMod
