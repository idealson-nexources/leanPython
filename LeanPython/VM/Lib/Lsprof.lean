/- `_lsprof`, the profiler behind `cProfile`. -/
import LeanPython.VM.Lib.Time
set_option autoImplicit false

namespace LeanPython.VM.Lsprof

structure Sub where
  tt : Int := 0
  it : Int := 0
  calls : Nat := 0
  rec_ : Nat := 0
  level : Nat := 0
  deriving Inhabited
structure Entry where
  what : Value
  own : Sub := {}
  /-- By the number of the function called. -/
  calls : Array (Nat × Sub) := #[]
  deriving Inhabited
structure Ctx where
  t0 : Int
  sub : Int := 0
  entry : Nat
  deriving Inhabited
structure St where
  entries : Array Entry := #[]
  index : Std.HashMap USize Nat := {}
  stack : List Ctx := []
  enabled : Bool := false
  subcalls : Bool := true
  builtins : Bool := true
  inTimer : Bool := false
  /-- `None` is a timer that cannot be called; no timer is `unbound`. -/
  timer : Value := .unbound
  unit : Float := 0
  deriving Inhabited

initialize entryT : Value ← mkStructSeq "_lsprof" "profiler_entry" ["code", "callcount", "reccallcount", "totaltime", "inlinetime", "calls"] 6
initialize subT : Value ← mkStructSeq "_lsprof" "profiler_subentry" ["code", "callcount", "reccallcount", "totaltime", "inlinetime"] 5

/-- What stands for a function in the results: a code object, or a text for a native one, which keeps no reference to its object. -/
def describe (f : Value) : M Value := do
  match f with
  | .meth self (.bi name ..) _ =>
    if let some d ← lookupMro (typeOf self) name then return mkText (← reprV d)
    return mkText s!"<built-in method {name}>"
  | .bi name kind _ =>
    if kind != 0 then return mkText (← reprV f)
    match ← tryAttr f "__module__" with
    | some (.str m) | some (.wide m) => return mkText s!"<built-in method {m}.{name}>"
    | _ => return mkText s!"<built-in method {name}>"
  | _ => return f
def keyOf (f : Value) : USize :=
  match f with
  | .meth _ (.bi _ _ u) _ | .bi _ _ u => u.addr
  | .obj _ u _ => u.addr
  | _ => 0

/-- Time in nanoseconds, or in units of the timer given. -/
def now (c : Cell St) : BaseIO Int := do
  let s ← c.get
  if s.timer matches .unbound then return (← IO.monoNanosNow : Nat)
  c.modify ({ · with inTimer := true })
  let r ← (do
    let v ← call s.timer #[]
    if !(s.unit > 0) then return ← nsOf v
    let .int n := (match v.prim with | .bool b => Value.int (if b then 1 else 0) | x => x) | typeError s!"expect int, got {← typeName v}"
    if n ≥ 1 <<< 63 || n < -(1 <<< 63) then raise "OverflowError" "timestamp too large to convert to C _PyTime_t"
    return n : M Int).toBaseIO
  c.modify ({ · with inTimer := false })
  match r with
  | .ok n => return n
  | .error e =>
    (← unraisableHook.get) e "Exception ignored in: " s.timer
    return 0

def Sub.enter (s : Sub) : Sub := { s with level := s.level + 1 }
def Sub.leave (s : Sub) (tt it : Int) : Sub :=
  { s with level := s.level - 1, calls := s.calls + 1, it := s.it + it, tt := if s.level == 1 then s.tt + tt else s.tt, rec_ := if s.level == 1 then s.rec_ else s.rec_ + 1 }
def Entry.on (e : Entry) (callee : Nat) (f : Sub → Sub) : Entry :=
  match e.calls.findIdx? (·.1 == callee) with
  | some i => { e with calls := e.calls.modify i fun (n, s) => (n, f s) }
  | none => { e with calls := e.calls.push (callee, f {}) }

def enter (c : Cell St) (f : Value) : BaseIO Unit := do
  let k := keyOf f
  let i ← match (← c.get).index[k]? with
    | some i => pure i
    | none => do
      let what ← match ← (describe f).toBaseIO with | .ok v => pure v | .error _ => pure (.str "?")
      c.modifyGet fun s => (s.entries.size, { s with entries := s.entries.push { what }, index := s.index.insert k s.entries.size })
  c.modify fun s =>
    let es := s.entries.modify i fun e => { e with own := e.own.enter }
    let es := match s.subcalls, s.stack with | true, p :: _ => es.modify p.entry (·.on i Sub.enter) | _, _ => es
    { s with entries := es, stack := { t0 := 0, entry := i } :: s.stack }
  let t0 ← now c
  c.modify fun s => { s with stack := match s.stack with | x :: r => { x with t0 } :: r | [] => [] }
def stop (c : Cell St) (i : Nat) : BaseIO Unit := do
  let t ← now c
  c.modify fun s => match s.stack with
    | [] => s
    | x :: r =>
      let tt := t - x.t0
      let it := tt - x.sub
      let es := s.entries.modify i fun e => { e with own := e.own.leave tt it }
      match r with
      | [] => { s with entries := es, stack := [] }
      | p :: r =>
        let known := s.subcalls && es[p.entry]!.calls.any (·.1 == i)
        { s with entries := if known then es.modify p.entry (·.on i (·.leave tt it)) else es, stack := { p with sub := p.sub + tt } :: r }
def leave (c : Cell St) (f : Value) : BaseIO Unit := do
  let s ← c.get
  if s.stack.isEmpty then return
  match s.index[keyOf f]? with
  | some i => stop c i
  | none => c.modify fun s => { s with stack := s.stack.drop 1 }
partial def flush (c : Cell St) : BaseIO Unit := do
  if let x :: _ := (← c.get).stack then
    stop c x.entry
    flush c

/-- With tracing off: neither the timer nor the names must be profiled. -/
def quiet (x : BaseIO Unit) : BaseIO Unit := do
  let was ← tracing.get
  tracing.set false
  let pos ← curPos.get
  x
  curPos.set pos
  if was && (← profHook.get).isSome then
    tracing.set true
    attention.set true
def isNative (f : Value) : Bool := f matches .bi .. | .meth _ (.bi ..) _

initialize do
  let t ← mkCls "_lsprof" "Profiler"
  regMaker t fun c _ _ => mkInst c ({} : St)
  regS t "__init__" "timer=None, timeunit=0.0, subcalls=True, builtins=True" fun v a => do
    let c ← payload St v
    let unit ← if a[1]! matches .unbound then pure 0.0 else toFloat a[1]!
    let subcalls ← optBool a[2]! true
    let builtins ← optBool a[3]! true
    c.modify fun s => { s with timer := a[0]!, unit, subcalls, builtins }
    return .none
  let mon : M Value := do getattr (← importModule "sys") "monitoring"
  let hook (c : Cell St) (ev : Nat) (f : Value) : BaseIO Unit := do
    if isNative f && !(← c.get).builtins then return
    quiet (if ev == 0 then enter c f else leave c f)
  let start (v : Value) (subcalls builtins : Option Bool) : M Unit := do
    let c ← payload St v
    -- the options stay, whatever comes of it
    c.modify fun s => { s with subcalls := subcalls.getD s.subcalls, builtins := builtins.getD s.builtins }
    try discard <| callMeth (← mon) "use_tool_id" #[.int 2, .str "cProfile"]
    catch _ => valueError "Another profiling tool is already active"
    c.modify ({ · with enabled := true })
    profHook.set (some (hook c))
    startTracing
  let halt (v : Value) : M Unit := do
    let c ← payload St v
    if (← c.get).inTimer then raise "RuntimeError" "cannot disable profiler in external timer"
    if (← c.get).enabled then
      profHook.set none
      startTracing
      discard <| callMeth (← mon) "free_tool_id" #[.int 2]
      c.modify ({ · with enabled := false })
      flush c
  let opt (v : Value) : M (Option Bool) := do if v matches .unbound then return none else return some (← truthy v)
  regS t "enable" "subcalls=, builtins=" fun v a => do start v (← opt a[0]!) (← opt a[1]!); return .none
  regS t "disable" "" fun v _ => do halt v; return .none
  regS t "clear" "" fun v _ => do
    let c ← payload St v
    if (← c.get).inTimer then raise "RuntimeError" "cannot clear profiler in external timer"
    c.modify ({ · with entries := #[], index := {}, stack := [] })
    return .none
  regS t "getstats" "" fun v _ => do
    let s ← (← payload St v).get
    let k := if s.timer matches .unbound then 1e-9 else if s.unit == 0 then 1e-9 else s.unit
    let sec (n : Int) : Value := .float (k * Float.ofInt n)
    let mut r := #[]
    for e in s.entries do
      if e.own.calls == 0 then continue
      let subs ← e.calls.mapM fun (i, x) =>
        structSeq subT 5 #[s.entries[i]!.what, .int x.calls, .int x.rec_, sec x.tt, sec x.it]
      let l ← if subs.isEmpty then pure Value.none else mkList subs
      r := r.push (← structSeq entryT 6 #[e.what, .int e.own.calls, .int e.own.rec_, sec e.own.tt, sec e.own.it, l])
    mkList r
  for (n, k) in [("_pystart_callback", 2), ("_pyreturn_callback", 3), ("_ccall_callback", 4), ("_creturn_callback", 4)] do
    reg t n fun a _ => do
      if a.size - 1 < k then typeError s!"{n} expected {k} arguments, got {a.size - 1}"
      let c ← payload St a[0]!
      let f := if k == 4 then a[3]! else a[1]!
      if k != 4 || (isNative f && (← c.get).builtins) then
        if n == "_pystart_callback" || n == "_ccall_callback" then enter c f else leave c f
      return .none
  defMod "_lsprof" do return [("Profiler", t), ("profiler_entry", entryT), ("profiler_subentry", subT)]

end LeanPython.VM.Lsprof
