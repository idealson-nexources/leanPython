/- Runs the bytecode of CPython 3.12 for code objects that have no source: read by `marshal`, made by `types.CodeType`
or changed by `replace` (after Python/bytecodes.c). An opcode without a meaning here raises. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Bytecode.Assemble
import LeanPython.VM.Bytecode.Jump
import LeanPython.VM.Bytecode.Spec
set_option autoImplicit false

namespace LeanPython.VM.Bytecode
open LeanPython.AST (BinOp CmpOp UnaryOp)

-- ============================================================
-- Location and exception tables
-- ============================================================

/-- Run of code units with the same location. -/
structure Run where
  units : Nat
  /-- Last line given, also for code without a location. -/
  line : Int
  loc : Loc

def runs (t : ByteArray) (first : Int) : Array Run := Id.run do
  let mut out := #[]
  let mut line := first
  let mut i := 0
  let varint (i : Nat) : Nat × Nat := Id.run do
    let mut i := i
    let mut n := 0
    let mut sh := 0
    while i < t.size do
      let b := t.get! i
      n := n + ((b &&& 63).toNat <<< sh)
      sh := sh + 6
      i := i + 1
      if b &&& 64 == 0 then break
    return (n, i)
  let signed (n : Nat) : Int := if n % 2 == 1 then -(n / 2 : Nat) else (n / 2 : Nat)
  while i < t.size do
    let b := (t.get! i).toNat
    let code := (b >>> 3) &&& 15
    let units := (b &&& 7) + 1
    i := i + 1
    if code == 15 then out := out.push { units, line, loc := noLoc }
    else if code == 14 then
      let (d, j) := varint i
      let (e, j) := varint j
      let (c, j) := varint j
      let (ec, j) := varint j
      line := line + signed d
      i := j
      out := out.push { units, line, loc := { l := line, el := line + e, c := (c : Int) - 1, ec := (ec : Int) - 1 } }
    else if code == 13 then
      let (d, j) := varint i
      line := line + signed d
      i := j
      out := out.push { units, line, loc := { l := line, el := line, c := -1, ec := -1 } }
    else if code ≥ 10 then
      line := line + (code - 10 : Nat)
      if i + 1 < t.size then out := out.push { units, line, loc := { l := line, el := line, c := (t.get! i).toNat, ec := (t.get! (i + 1)).toNat } }
      i := i + 2
    else
      let s := if i < t.size then (t.get! i).toNat else 0
      let c := code * 8 + s / 16
      out := out.push { units, line, loc := { l := line, el := line, c, ec := c + s % 16 } }
      i := i + 1
  return out

/-- Entry of the exception table, in code units. -/
structure Handler where
  start : Nat
  stop : Nat
  target : Nat
  depth : Nat
  lasti : Bool
  deriving Inhabited

def handlers (t : ByteArray) : Array Handler := Id.run do
  let mut nums := #[]
  let mut n := 0
  for b in t do
    n := n * 64 + (b &&& 63).toNat
    if b &&& 64 == 0 then
      nums := nums.push n
      n := 0
  return (Array.range (nums.size / 4)).map fun k =>
    let g (j : Nat) : Nat := nums[4 * k + j]!
    { start := g 0, stop := g 0 + g 1, target := g 2, depth := g 3 / 2, lasti := g 3 % 2 == 1 }

-- ============================================================
-- Programs
-- ============================================================

/-- Bytecode made ready to run; every array is indexed by code unit. -/
structure Prog where
  ops : ByteArray
  /-- With what `EXTENDED_ARG` adds. -/
  args : Array Nat
  /-- Packed source ranges, 0 without a line. -/
  pos : Array Nat
  /-- Does a line begin here? -/
  starts : Array Bool
  excs : Array Handler
  consts : Array Value
  names : Array Nm
  /-- Slot for the value sent into a `yield`. -/
  sent : Nat
  /-- Unit where tracing begins. -/
  first : Nat
  /-- How much it has run: calls count for ten, jumps back for one. -/
  heat : Cell Nat
  /-- The caches of observed code, by instruction. -/
  sites : Option (Cell (Array Spec.Site)) := none
instance : Nonempty Prog := ⟨{ ops := .empty, args := #[], pos := #[], starts := #[], excs := #[], consts := #[], names := #[], sent := 0, first := 0, heat := ⟨Classical.choice inferInstance, ⟨0⟩⟩ }⟩

def prepare (r : Raw) (line : Nat) (heat : Cell Nat) : Prog := Id.run do
  let n := r.code.size / 2
  let mut ops := ByteArray.empty
  let mut args := Array.mkEmpty n
  let mut ext := 0
  let mut skip := 0
  for i in [0:n] do
    let op := (r.code.get! (2 * i)).toNat
    let a := (r.code.get! (2 * i + 1)).toNat
    ops := ops.push op.toUInt8
    if skip > 0 then
      skip := skip - 1
      args := args.push 0
    else
      let arg := ext * 256 + a
      args := args.push arg
      if op == Op.EXTENDED_ARG then ext := arg
      else
        ext := 0
        skip := caches op
  let mut pos := Array.mkEmpty n
  let nat (i : Int) : Nat := i.toNat
  for q in runs r.lines line do
    let l := q.loc
    let p := if l.l < 0 then 0 else if l.c < 0 then packPos (nat l.l) (nat l.el) 0 0 else packPos (nat l.l) (nat l.el) (nat l.c) (nat l.ec)
    for _ in [0:q.units] do pos := pos.push p
  while pos.size < n do pos := pos.push 0
  -- as `initialize_lines` in Python/instrumentation.c does
  let excs := handlers r.excs
  let mut starts := Array.replicate n false
  let mut first := 0
  while first < n && (ops.get! first).toNat != Op.RESUME do first := first + 1
  let mut last : Int := -1
  let mut i := first
  while i < n do
    let op := (ops.get! i).toNat
    if !(op == Op.END_ASYNC_FOR || op == Op.END_FOR || op == Op.END_SEND || op == Op.RESUME) then
      -- an empty file has the line 0
      let l : Int := if pos[i]! == 0 then -1 else posLine pos[i]!
      if l != last && l != -1 then starts := starts.setIfInBounds i true
      last := l
    i := i + 1 + (if op == Op.EXTENDED_ARG then 0 else caches op)
  -- lines also begin where jumps and exceptions lead
  i := first
  while i < n do
    let op := (ops.get! i).toNat
    let a := args[i]!
    i := i + 1 + (if op == Op.EXTENDED_ARG then 0 else caches op)
    let to := if op == Op.POP_JUMP_IF_FALSE || op == Op.POP_JUMP_IF_TRUE || op == Op.POP_JUMP_IF_NONE || op == Op.POP_JUMP_IF_NOT_NONE
        || op == Op.JUMP_FORWARD then i + a
      else if op == Op.FOR_ITER || op == Op.SEND then i + a + 1
      else if op == Op.JUMP_BACKWARD || op == Op.JUMP_BACKWARD_NO_INTERRUPT then i - a
      else n
    if pos[to]?.getD 0 != 0 then starts := starts.setIfInBounds to true
  for h in excs do
    if pos[h.target]?.getD 0 != 0 && (ops.get! h.target).toNat != Op.END_ASYNC_FOR then starts := starts.setIfInBounds h.target true
  return { ops, args, pos, starts, excs, consts := r.consts, names := r.names.map .of, sent := r.locals.size, first, heat }

/-- Where this code gives the events that `Mon.quiet` counts, except `PY_START`: with the places that `go`, `newLine` and `stepEnter` tell. One too many
only keeps the code watched; one that is missing would lose events. -/
def places (p : Prog) : Array (Nat × Nat) := Id.run do
  let n := p.args.size
  let mut out := #[]
  -- `go` tells of a line where one begins, if what ran before is on another line: from `j` to `to`
  let mut lines := Array.replicate n false
  let news (j to : Nat) : Bool := p.starts[to]?.getD false && p.pos[to]! != 0 && (posLine p.pos[j]! != posLine p.pos[to]! || (p.ops.get! j).toNat == Op.RESUME)
  let mut i := 0
  while i < n do
    let op := (p.ops.get! i).toNat
    let a := p.args[i]!
    let next := i + 1 + (if op == Op.EXTENDED_ARG then 0 else caches op)
    let branch := op == Op.POP_JUMP_IF_FALSE || op == Op.POP_JUMP_IF_TRUE || op == Op.POP_JUMP_IF_NONE || op == Op.POP_JUMP_IF_NOT_NONE
    if op == Op.RETURN_VALUE || op == Op.RETURN_CONST then out := out.push (Mon.pyReturn, Mon.exact i)
    if op == Op.YIELD_VALUE then out := out.push (Mon.pyYield, Mon.exact i)
    if op == Op.RESUME && a &&& 3 != 0 then out := out.push (Mon.pyResume, Mon.exact i)
    if branch || op == Op.FOR_ITER then out := out.push (Mon.branch, Mon.exact i)
    if op == Op.JUMP_FORWARD || op == Op.JUMP_BACKWARD then out := out.push (Mon.jump, Mon.exact i)
    let leaves := op == Op.RETURN_VALUE || op == Op.RETURN_CONST || op == Op.RAISE_VARARGS || op == Op.RERAISE || op == Op.JUMP_FORWARD || op == Op.JUMP_BACKWARD
      || op == Op.JUMP_BACKWARD_NO_INTERRUPT
    if !leaves && op != Op.END_FOR && news i next then lines := lines.setIfInBounds next true
    -- a loop that is over goes on after `END_FOR`, which never runs
    for to in (if branch || op == Op.JUMP_FORWARD then [next + a] else if op == Op.FOR_ITER then [next + a + 1] else if op == Op.SEND then [next + a]
        else if op == Op.JUMP_BACKWARD || op == Op.JUMP_BACKWARD_NO_INTERRUPT then [next - a] else []) do
      if news i to || op == Op.JUMP_BACKWARD && posLine (p.pos[to]?.getD 0) == posLine p.pos[i]! then lines := lines.setIfInBounds to true
    i := next
  for h in p.excs do
    for j in [h.start:min h.stop n] do if news j h.target then lines := lines.setIfInBounds h.target true
  for h : k in [0:lines.size] do if lines[k] then out := out.push (Mon.line, Mon.exact k)
  return out

/-- `Mon.unitHook`: the unit that stands for what the tree does at `pos`. Where several fit, the first, but the last one for another turn of a loop. -/
def unitOf (p : Prog) (ev pos to line : Nat) (again : Bool) : Option (Nat × Nat) := Id.run do
  let n := p.args.size
  let op (i : Nat) : Nat := if i < n then (p.ops.get! i).toNat else 0
  let at_ (i : Nat) : Nat := p.pos[i]?.getD 0
  let next (i : Nat) : Nat := i + 1 + caches (op i)
  let target (i : Nat) : Nat := if op i == Op.JUMP_BACKWARD then next i - p.args[i]! else next i + p.args[i]! + (if op i == Op.FOR_ITER then 1 else 0)
  -- the only jump at one unit
  if ev == Mon.jump then if let some i := Mon.exact? to then
    return if op i == Op.JUMP_BACKWARD || op i == Op.JUMP_FORWARD then some (i, target i) else none
  let fits (i : Nat) : Bool :=
    let o := op i
    if ev == Mon.line then p.starts[i]! && o != Op.END_FOR && posLine (at_ i) == posLine pos
    else if ev == Mon.pyReturn then o == Op.RETURN_VALUE || o == Op.RETURN_CONST
    else if ev == Mon.pyYield then o == Op.YIELD_VALUE
    else if ev == Mon.pyResume then o == Op.RESUME && p.args[i]! &&& 3 != 0
    else if ev == Mon.jump then (o == Op.JUMP_FORWARD || o == Op.JUMP_BACKWARD) && at_ (target i) == to
    else if ev == Mon.branch then o == Op.POP_JUMP_IF_FALSE || o == Op.POP_JUMP_IF_TRUE || o == Op.POP_JUMP_IF_NONE || o == Op.POP_JUMP_IF_NOT_NONE || o == Op.FOR_ITER
    else false
  let mut all := #[]
  let mut k := 0
  while k < n do
    if fits k then all := all.push k
    k := if op k == Op.EXTENDED_ARG then k + 1 else next k
  let pick (l : Array Nat) : Option Nat := if again then l.back? else l[0]?
  if ev == Mon.line then
    let back := all.filter fun k => (List.range n).any fun j => op j == Op.JUMP_BACKWARD && target j == k
    let some i := (if again then back[0]? <|> all.back? else (all.filter (!back.contains ·))[0]? <|> all[0]?) | return none
    return some (i, i)
  if ev == Mon.jump then
    let some i := pick (all.filter fun i => posLine (at_ i) == line) <|> all[0]? | return none
    return some (i, target i)
  if ev == Mon.branch then
    let near := all.filter fun i => posLine (at_ i) == posLine pos
    let same := near.filter fun i => at_ i == pos
    if to == 0 then return near.find? (op · == Op.FOR_ITER) |>.map fun i => (i, target i)
    let l := posLine to
    -- where the branch leads: by the position, else by the line if only one side is on it
    let goes (i : Nat) : Option Nat :=
      let x := next i
      let a := at_ (if op x == Op.JUMP_BACKWARD then target x else x)
      let b := at_ (target i)
      -- a `continue` is only the jump
      if op i == Op.FOR_ITER || (a == to || at_ x == to) && a != at_ i then some x
      else if b == to then some (target i)
      else if a == to then some x
      else if (posLine a == l) == (posLine b == l) then none
      else some (if posLine a == l then x else target i)
    let some i := pick (same.filter (goes · |>.isSome)) <|> pick (near.filter (goes · |>.isSome)) <|> pick same <|> pick near | return none
    -- `to` begins neither side: the body of an `except`, after what the handler does first (at the position of the test), or what follows an `if`
    return some (i, (goes i).getD (if at_ (next i) == at_ i then next i else target i))
  let some i := pick (all.filter fun i => at_ i == pos) <|> pick (all.filter fun i => posLine (at_ i) == posLine pos) <|> all.back? | return none
  return some (i, i)

/-- State of a frame that runs bytecode. In `stack`, `.unbound` stands for NULL and `.cell` for a closure cell. -/
structure Machine where
  prog : U
  stack : Cell (Array Value)
  /-- Unit being executed. -/
  pc : Cell Nat
  /-- Names given by `KW_NAMES` for the next call. -/
  kw : Cell (Array Value)
  /-- Exceptions being handled in this frame. -/
  handling : Cell Nat
  /-- Where to go on when the delegate of a suspended `yield from` ends. -/
  sendTo : Cell (Option Nat)
  /-- Where the exception that `RERAISE` raises again came from. -/
  lasti : Cell (Option Nat)
instance : Nonempty Machine :=
  let c {α : Type} (a : α) : Cell α := ⟨Classical.choice inferInstance, ⟨a⟩⟩
  ⟨{ prog := Classical.choice inferInstance, stack := c #[], pc := c 0, kw := c #[], handling := c 0, sendTo := c none, lasti := c none }⟩

/-- How a run of instructions ends. -/
inductive Out where
  | ret (v : Value)
  | yield (v : Value) (sub : Option Value)
instance : Inhabited Out := ⟨.ret .none⟩

namespace Machine

@[inline] def push (m : Machine) (v : Value) : M Unit := m.stack.modify (·.push v)
@[inline] def pop (m : Machine) : M Value := m.stack.modifyGet fun s => (s.back?.getD .unbound, s.pop)
/-- The upper `n` values, the lowest first. -/
@[inline] def popN (m : Machine) (n : Nat) : M (Array Value) := m.stack.modifyGet fun s => (s.extract (s.size - n) s.size, s.shrink (s.size - n))
/-- The `i`th value from the top, which is the first. -/
@[inline] def peek (m : Machine) (i : Nat) : M Value := do
  let s ← m.stack.get
  return s[s.size - i]?.getD .unbound

end Machine

def cmpOps : Array CmpOp := #[.lt, .ltE, .eq, .notEq, .gt, .gtE]
def binOps : Array BinOp := #[.add, .bitAnd, .floorDiv, .lShift, .matMult, .mult, .mod, .bitOr, .pow, .rShift, .sub, .div, .bitXor]

/-- `raise v from cause` -/
def raiseFrom {α : Type} (v : Value) (cause : Option Value) : M α := do
  let x ← toExc v
  if let some c := cause then
    let c ← match c with
      | .none => pure .none
      | c => toExc c "exception causes must derive from BaseException"
    if let .exc r := x.prim then modExc r ({ · with cause := c, suppress := true })
  setContext x (← curExc.get)
  throw x

/-- The namespace of the frame, as a value. -/
def namespaceOf (fr : Frame) : Value := match fr.nsObj with | .unbound => .dict (fr.ns.getD fr.globals) | o => o

/-- An item of a mapping that may lack it. -/
def itemOr (o k : Value) (els : M Value) : M Value := do
  match ← (try some <$> getitem o k catch e => if ← isExc e "KeyError" then pure none else throw e) with
  | some v => return v
  | none => els

/-- The code as bytecode, whatever the closure of its tree is: that of a scope that sees a class lacks `__classdict__`. -/
initialize codedClosureHook : Cell (VM.Code → BaseIO VM.Code) ← mkCell fun c => return c

def makeFunction (fr : Frame) (code dflts kwd ann closure : Value) : M Value := do
  if !isCode code then typeError "expected code object"
  let c ← codeOf code
  let caps := match closure with | .tuple a => a | _ => #[]
  let c ← if caps.size != c.info.caps.size then (← codedClosureHook.get) c else pure c
  let i := c.info
  let run ← observedIn c fr.globals
  if caps.size != i.caps.size then raise "NotImplementedError" s!"closure of {i.name}"
  let ds ← match dflts with | .unbound => pure #[] | .tuple a => pure a | _ => typeError "defaults must be a tuple"
  let an ← match ann with
    | .unbound => pure .none
    | .tuple a => do
      let mut d := Dict.empty
      for k in [0:a.size / 2] do d ← dictSet d a[2 * k]! a[2 * k + 1]!
      pure (.dict (← mkU d))
    | v => pure v
  -- a function compiled from source may look names up in the namespace of the class around it
  let ns ← if !i.useNs then pure none else match fr.nsObj with
    | .unbound => pure (some (fr.ns.getD fr.globals))
    | o => match subDict? o with
      | some d => do noteGlobals o; pure (some d)
      | none => some <$> standIn o
  if !caps.isEmpty then Gc.tick 0
  newFunc { code := run, defaults := ds, kwDefaults := if kwd matches .unbound then .none else kwd, caps := caps.map fun | v@(.obj ..) => (cell? v).elim v .cell | v => v
            globals := fr.globals, attrs := ← mkU Dict.empty, name := i.name, qual := i.qual, ann := an, ns, builtins := ← builtinsIn fr }

/-- `super()` looks at the variables of the caller. -/
def superArgs (fr : Frame) : M (Array Value) := do
  let i := fr.code.info
  if i.npos == 0 && !i.hasVar then raise "RuntimeError" "super(): no arguments"
  let self ← rawLoc fr 0
  if self matches .unbound then raise "RuntimeError" "super(): arg[0] deleted"
  let some s := i.slotNames.findIdx? (· == "__class__") | raise "RuntimeError" "super(): __class__ cell not found"
  let cls ← rawLoc fr s
  if cls matches .unbound then raise "RuntimeError" "super(): empty __class__ cell"
  if !(cls matches .cls _) then raise "RuntimeError" s!"super(): __class__ is not a type ({← typeName cls})"
  return #[cls, self]

/-- A call; what the stack holds below the arguments is `a`, `b`: a method with its object, or NULL and what is called. -/
def callOn (fr : Frame) (a b : Value) (args : Array Value) (kw : Kw) : M Value := do
  let (f, args) := match a with | .unbound | .dummy => (b, args) | _ => (a, #[b] ++ args)
  if args.isEmpty && kw.isEmpty && (isCls f superT) then return ← callSuper fr (← superArgs fr)
  callT fr f args kw (a matches .dummy)

def intrinsic1 (fr : Frame) (k : Nat) (x : Value) : M Value := do
  match k with
  | 1 => intrinsic .display #[x]
  | 2 => do
    for n in ← starNames x do assign fr (.name n) (← getattr x n)
    return .none
  | 3 => do
    let kind := fr.code.info.kind
    let what := match kind with | .coro => "coroutine" | .agen => "async generator" | _ => "generator"
    let conv ← if ← isExc x "StopIteration" then pure (some "StopIteration")
      else if kind == .agen && (← isExc x "StopAsyncIteration") then pure (some "StopAsyncIteration") else pure none
    let some n := conv | return x
    let y ← mkExc (excT "RuntimeError") #[mkText s!"{what} raised {n}"]
    if let .exc r := y.prim then modExc r ({ · with cause := x, context := x, suppress := true })
    return y
  | 4 => return x
  | 5 => unop .uAdd x
  | 6 => return .tuple (← toArr x)
  | 7 => intrinsic .typeVar #[x, .none, .bool false]
  | 8 => intrinsic .paramSpec #[x]
  | 9 => intrinsic .typeVarTuple #[x]
  | 10 => intrinsic .genericBase #[x]
  | 11 => match x with
    | .tuple #[n, ps, f] => intrinsic .typeAlias #[n, ps, f]
    | _ => typeError "bad type alias"
  | _ => raise "NotImplementedError" s!"CALL_INTRINSIC_1 {k}"

def intrinsic2 (k : Nat) (x y : Value) : M Value := do
  match k with
  | 1 => do
    let xs := (← toArr y).filter fun e => !(e matches .none)
    return (← finishStar x .none xs).getD .none
  | 2 => intrinsic .typeVar #[x, y, .bool false]
  | 3 => intrinsic .typeVar #[x, y, .bool true]
  | 4 => intrinsic .setParams #[x, y]
  | _ => raise "NotImplementedError" s!"CALL_INTRINSIC_2 {k}"

/-- Fill what `CALL_FUNCTION_EX` and `DICT_MERGE` give as keywords. -/
def kwOf (v : Value) : M Kw := do
  (← mapItems v).mapM fun (k, x) => return (← argName k, x)

-- ============================================================
-- Instructions
-- ============================================================

/-- Raise again an exception that this frame has already seen. -/
def again {α : Type} (fr : Frame) (e : Value) : M α := do
  if ← tracing.get then mon fr Mon.reraise #[e]
  rethrow e

/-- Less common instructions, that only change the stack and the frame. -/
def rare (fr : Frame) (m : Machine) (p : Prog) (op arg i : Nat) : M Unit := do
  let name : M Nm := match p.names[arg]? with | some n => pure n | none => raise "SystemError" "bad name index"
  match op with
  | 5 => do -- END_SEND
    let v ← m.pop
    discard <| m.pop
    m.push v
  | 11 => do m.push (← unop .uSub (← m.pop))
  | 12 => do m.push (.bool (!(← truthy (← m.pop))))
  | 15 => do m.push (← unop .invert (← m.pop))
  | 26 => do -- BINARY_SLICE
    let a ← m.popN 3
    m.push (← getitem a[0]! (.slice a[1]! a[2]! .none))
  | 27 => do -- STORE_SLICE
    let a ← m.popN 4
    setitem a[1]! (.slice a[2]! a[3]! .none) a[0]!
  | 30 => do m.push (.int (← pyLen (← m.peek 1)))
  | 31 => do -- MATCH_MAPPING
    let v ← m.peek 1
    m.push (.bool (← match v with | .dict _ | .mproxy _ => pure true | _ => isSeqMap v 2))
  | 32 => do -- MATCH_SEQUENCE
    let v ← m.peek 1
    m.push (.bool (← match v with | .tuple _ | .list _ | .range .. | .mview _ => pure true | _ => isSeqMap v 1))
  | 33 => do -- MATCH_KEYS
    let .tuple ks ← m.peek 1 | typeError "bad keys"
    m.push (match ← mapValues (← m.peek 2) ks with | some a => .tuple a | none => .none)
  | 152 => do -- MATCH_CLASS
    let a ← m.popN 3
    let .tuple ns := a[2]! | typeError "bad names"
    let ns ← ns.mapM fun v => do match v.prim with | .str s | .wide s => pure s | _ => typeError "bad names"
    m.push (match ← classAttrs a[0]! a[1]! arg ns with | some a => .tuple a | none => .none)
  | 35 => do -- PUSH_EXC_INFO
    let e ← m.pop
    m.push (← enterHandler e)
    m.push e
    m.handling.modify (· + 1)
  | 89 => do -- POP_EXCEPT
    leaveHandler (← m.pop)
    m.handling.modify (· - 1)
  | 36 => do -- CHECK_EXC_MATCH
    let t ← m.pop
    m.push (.bool (← excMatches (← m.peek 1) t))
  | 37 => do -- CHECK_EG_MATCH
    let a ← m.popN 2
    let (hit, rest) ← matchStar fr a[0]! a[1]!
    m.push rest
    m.push hit
    if !(hit matches .none) then curExc.set hit
  | 49 => do -- WITH_EXCEPT_START
    let e ← m.peek 1
    let ex ← m.peek 4
    m.push (← callT fr ex #[typeOf e, e, ← excTb e] #[])
  | 50 => do m.push (← intrinsic .aiter #[← m.pop])
  | 51 => do m.push (← intrinsic .anext #[← m.peek 1])
  | 52 => do -- BEFORE_ASYNC_WITH
    let .tuple a ← intrinsic .aenter #[← m.pop] | pure ()
    m.push a[0]!
    m.push a[1]!
  | 53 => do -- BEFORE_WITH
    let o ← m.pop
    let (v, ex) ← enterCtx o
    m.push (.meth o ex)
    m.push v
  | 131 => do -- GET_AWAITABLE
    let v ← m.pop
    m.push (← awaitIter (← if arg == 2 then intrinsic .aexit #[v] else pure v))
  | 61 => do let a ← m.popN 2; delitem a[0]! a[1]!
  | 69 => do -- GET_YIELD_FROM_ITER
    let v ← m.pop
    match v with
    | .gen 1 _ =>
      if fr.code.info.flags &&& 0x180 == 0 then typeError "cannot 'yield from' a coroutine object in a non-coroutine generator"
      m.push v
    | _ => m.push (← getIter v)
  | 71 => do -- LOAD_BUILD_CLASS
    match ← builtinOf fr.builtins "__build_class__" with
    | .unbound => raise "NameError" "__build_class__ not found"
    | f => m.push f
  | 74 => m.push (excT "AssertionError")
  | 75 => m.push .none -- RETURN_GENERATOR: the call made the generator
  | 85 => discard <| exec fr .setupAnn
  | 87 => m.push (namespaceOf fr)
  | 90 => do -- STORE_NAME
    let v ← m.pop
    assign fr (.name (← name).s) (cellV v)
  | 91 => do delTarget fr (.name (← name).s)
  | 97 => do assign fr (.glob (← name)) (← m.pop)
  | 98 => do delTarget fr (.glob (← name))
  | 92 => do -- UNPACK_SEQUENCE
    let xs ← unpack (← m.pop) arg false
    m.stack.modify (· ++ xs.reverse)
  | 94 => do -- UNPACK_EX
    let before := arg % 256
    let after := arg / 256
    let xs ← unpack (← m.pop) (before + after) true before
    m.stack.modify (· ++ (xs.extract (xs.size - after) xs.size).reverse)
    m.push (← mkList (xs.extract before (xs.size - after)))
    m.stack.modify (· ++ (xs.extract 0 before).reverse)
  | 96 => do delattr (← m.pop) (← name).s
  | 101 => do -- LOAD_NAME
    let n ← name
    -- a function made of the code of a module
    if fr.ns.isNone && (fr.nsObj matches .unbound) then m.push (← lookupAsked fr n p.pos[i]!) else
    m.push (← eval fr (.name n.s none p.pos[i]!))
  | 175 => do -- LOAD_FROM_DICT_OR_GLOBALS
    let n ← name
    m.push (← itemOr (← m.pop) (mkText n.s) (lookupAsked fr n p.pos[i]!))
  | 176 => do -- LOAD_FROM_DICT_OR_DEREF
    m.push (← itemOr (← m.pop) (mkText (fr.code.info.slotNames[arg]?.getD "")) (getLoc fr arg "" 0))
  | 104 => do m.push (← newSet (← setOf (← m.popN arg)))
  | 105 => do -- BUILD_MAP
    let a ← m.popN (2 * arg)
    let mut d := Dict.empty
    for k in [0:arg] do d ← dictSet d a[2 * k]! a[2 * k + 1]!
    m.push (← newDict d)
  | 156 => do -- BUILD_CONST_KEY_MAP
    let .tuple ks ← m.pop | raise "SystemError" "bad BUILD_CONST_KEY_MAP keys argument"
    let a ← m.popN arg
    if ks.size != arg then raise "SystemError" "bad BUILD_CONST_KEY_MAP keys argument"
    let mut d := Dict.empty
    for k in ks, v in a do d ← dictSet d k v
    m.push (← newDict d)
  | 108 => do -- IMPORT_NAME
    let a ← m.popN 2
    let from_ ← match a[1]! with | .list l => (.tuple ·) <$> rdList l | v => pure v
    m.push (← doImport fr (← name).s from_ (← index a[0]!).toNat)
  | 109 => do m.push (← importAttr (← m.peek 1) (← name).s)
  | 126 => do delTarget fr (.loc arg)
  | 139 => do delTarget fr (.loc arg)
  | 132 => do -- MAKE_FUNCTION
    let c ← m.pop
    let get (bit : Nat) : M Value := if arg &&& bit != 0 then m.pop else pure .unbound
    let closure ← get 8
    let ann ← get 4
    let kwd ← get 2
    let ds ← get 1
    m.push (← makeFunction fr c ds kwd ann closure)
  | 133 => do -- BUILD_SLICE
    let a ← m.popN arg
    m.push (.slice a[0]! a[1]! (a[2]?.getD .none))
  | 135 => do -- MAKE_CELL
    let v := (← fr.locals.get)[arg]!
    let c ← mkU v
    fr.locals.modify (·.set! arg (.cell c))
  | 143 => do -- LOAD_FAST_AND_CLEAR
    m.push (← fr.locals.get)[arg]!
    fr.locals.modify (·.set! arg .unbound)
  | 141 => do -- LOAD_SUPER_ATTR
    let a ← m.popN 3
    let some n := p.names[arg / 4]? | raise "SystemError" "bad name index"
    let s ← if arg &&& 2 != 0 then callT fr a[0]! #[a[1]!, a[2]!] #[]
      else if (isCls a[0]! superT) then callSuper fr #[a[1]!, a[2]!] else callT fr a[0]! #[] #[]
    let v ← getattr s n.s
    if arg &&& 1 != 0 then
      -- the specialized form does not bind the method
      let direct ← match p.sites with | some c => pure ((← c.get)[i]!.form == 67) | none => pure false
      match v with
      | .meth o f@(.func _) _ => if direct && (← o.is a[2]!) then m.push f; m.push o; return
      | _ => pure ()
      m.push .unbound
    m.push v
  | 146 => do -- SET_ADD
    let v ← m.pop
    if let .set r ← m.peek arg then setPut (r.ref PSet) (← hashV v) v
  | 147 => do -- MAP_ADD
    let a ← m.popN 2
    if let .dict r ← m.peek arg then dictSetR r a[0]! a[1]!
  | 163 => do -- SET_UPDATE
    let v ← m.pop
    if let .set r ← m.peek arg then setUpdate (r.ref PSet) v
  | 162 => do -- LIST_EXTEND
    let v ← m.pop
    if !(← iterable v) then typeError s!"Value after * must be an iterable, not {← typeName v}"
    if let .list r ← m.peek arg then listExtend r v
  | 165 => do -- DICT_UPDATE
    let v ← m.pop
    if let .dict r ← m.peek arg then dictUpdate r v (onlyMap := true)
  | 164 => do -- DICT_MERGE
    let v ← m.pop
    let f ← m.peek (arg + 2)
    let some items ← mapItems? v | typeError s!"{← funcStr f} argument after ** must be a mapping, not {← typeName v}"
    if let .dict r ← m.peek arg then
      for (k, x) in items do
        if (← dictGetR r k).isSome then
          typeError s!"{← funcStr f} got multiple values for keyword argument '{← strV k}'"
        dictSetR r k x
  | 142 => do -- CALL_FUNCTION_EX
    let kw ← if arg &&& 1 != 0 then kwOf (← m.pop) else pure #[]
    let args ← m.pop
    let f ← m.pop
    discard <| m.pop
    let args ← match args with
      | .tuple a => pure a
      | v => do
        if !(← iterable v) then typeError s!"{← funcStr f} argument after * must be an iterable, not {← typeName v}"
        toArr v
    let r ← if arg &&& 1 != 0 then withNames (callOn fr .unbound f args kw) else callOn fr .unbound f args kw
    m.push r
    -- as after `CALL`
    if ← attending then attendOf r
  | 155 => do -- FORMAT_VALUE
    let spec ← if arg &&& 4 != 0 then some <$> m.pop else pure none
    let v ← m.pop
    let v ← match arg &&& 3 with
      | 1 => pure (mkText (← strV v))
      | 2 => pure (mkText (← reprV v))
      | 3 => pure (mkText (asciiText (← reprV v)))
      | _ => pure v
    match spec with
    | none => match v with
      | .str _ | .wide _ => m.push v
      | _ => m.push (mkText (← formatV v ""))
    | some s => match s.prim with
      | .str sp | .wide sp => m.push (mkText (← formatV v sp))
      | _ => typeError "bad format specification"
  | 157 => do -- BUILD_STRING
    let mut s := ""
    for v in ← m.popN arg do if let some t := v.prim.text? then s := s ++ t
    m.push (mkText s)
  | 173 => do m.push (← intrinsic1 fr arg (← m.pop))
  | 174 => do let a ← m.popN 2; m.push (← intrinsic2 arg a[0]! a[1]!)
  | 172 => do -- KW_NAMES
    let some (.tuple ns) := p.consts[arg]? | raise "SystemError" "bad KW_NAMES"
    m.kw.set ns
  | _ =>
    if op ≥ 177 && op ≤ 236 || (popPush op arg).isNone then raise "SystemError" s!"{fr.code.info.file}:{posLine p.pos[i]!}: unknown opcode {op}"
    raise "NotImplementedError" s!"opcode {op}"


/-- Tell monitoring tools of the jump or branch at unit `i`. -/
@[noinline] def leap (fr : Frame) (ev i to : Nat) : M Unit := do
  if (← tracedFrame.get).isNone then
    Mon.fire (monCall fr) fr.code.self ev (Mon.exact i) (return #[.int (2 * to)])

/-- For what is told next, the frame is at unit `i`. -/
@[noinline] def comeTo (fr : Frame) (p : Prog) (i : Nat) : BaseIO Unit := do
  let q := p.pos[i]!
  curPos.set q
  noteUnit fr i q
initialize stoppedHook.set fun fr u => do
  let m ← (u.ref Machine).get
  comeTo fr (← (m.prog.ref Prog).get) (← m.pc.get)

/-- Tell of one instruction. -/
@[noinline] def instr (fr : Frame) (i : Nat) : M Unit := do
  if (← tracedFrame.get).isSome then return
  let q ← curPos.get
  if ← Mon.wants Mon.instruction then Mon.fire (monCall fr) fr.code.self Mon.instruction (Mon.exact i) (pure #[])
  if (← opcodesOn.get) && !((← traceFn.get) matches .none) then
    if (← rdDict (← frameDict fr)).getStr? "f_trace_opcodes" matches some (.bool true) then traceLocal fr "opcode" .none
  curPos.set q

/-- The machine that tells of a new line, and the unit that begins it. -/
initialize atLine : Cell (ByThread (Machine × Prog × Nat)) ← mkCell #[]

/-- Tell of a new line; where the trace function wants to go on, if it does. -/
@[noinline] def newLine (fr : Frame) (m : Machine) (p : Prog) (i q : Nat) (jump : Bool := false) : M (Option Nat) := do
  setMine atLine (some (m, p, i))
  noteUnit fr i q
  try attend fr q true jump finally setMine atLine none
  if (← tracedFrame.get).isSome then return none
  let j ← jumpTo.get
  if let some to := j then
    jumpTo.set none
    m.pc.set to
  else curPos.set q
  return j

/-- `frame_setlineno`. -/
def jump (fr : Frame) (l : Int) : M Unit := do
  let some (m, p, i) ← mine atLine | raise "NotImplementedError" "jumping to another line is supported in the running frame only"
  let n := p.args.size
  let mut places := #[]
  let mut last := 0
  for k in [0:n] do
    let x := posLine p.pos[k]!
    if x != 0 && x != last && (k == 0 || p.pos[k]! != p.pos[k - 1]!) then
      places := places.push (x, k)
      last := x
  let some new := (places.toList.filterMap fun (x, _) => if (x : Int) ≥ l then some x else none).min?
    | valueError s!"line {l} comes after the current code block"
  let st := Jump.stacks p.ops p.args (fr.code.info.kind != .plain) (p.excs.map fun h => (h.start, h.target, h.depth, h.lasti))
  match Jump.choose st i (places.toList.filterMap fun (x, k) => if x == new then some k else none) with
  | .error why => valueError why
  | .ok to =>
    bindMissing fr
    let mut s := st[i]!
    while s > st[to]! do
      let v ← m.pop
      if Jump.top s == Jump.except then
        leaveHandler v
        m.handling.modify (· - 1)
      s := Jump.pop s
    jumpTo.set (some to)
initialize codeJump.set jump

/-- Let the cache of an instruction with the opcode `op` see its operands. -/
@[noinline] def adapt (fr : @& Frame) (m : @& Machine) (p : @& Prog) (sites : Cell (Array Spec.Site)) (i op arg : Nat) : BaseIO Unit := do
  if caches op == 0 then return
  let st ← m.stack.get
  let top (k : Nat) : Value := st[st.size - k]?.getD .unbound
  match op with
  | 106 =>
    let some n := p.names[arg / 2]? | return
    Spec.pass sites i (Spec.loadAttrHolds (top 1) n) (Spec.loadAttr (top 1) n (arg &&& 1 != 0))
  | 95 =>
    let some n := p.names[arg]? | return
    Spec.pass sites i (Spec.storeAttrHolds (top 1) n) (Spec.storeAttr (top 1) n)
    let t := (typeOf (top 1)).addr.toNat
    if (← sites.get)[i]!.a != t then sites.modify (·.modify i ({ · with a := t }))
  | 116 =>
    let some n := p.names[arg / 2]? | return
    if (← standsFor fr.builtins).isSome then return
    Spec.pass sites i (Spec.loadGlobalHolds fr.globals fr.builtins) (Spec.loadGlobal fr.globals fr.builtins n)
  | 171 =>
    let kw := (← m.kw.get).size > 0
    let popped := (p.ops[i + 4]?.getD 0) == 1
    let b := top (arg + 1)
    Spec.simple sites i <| match top (arg + 2), b with
      | .unbound, _ | .dummy, .meth (.cls _) _ _ | .dummy, .meth (.module _) _ _ => Spec.callForm b false arg kw popped
      | .dummy, .meth _ f _ => Spec.callForm f true (arg + 1) kw popped
      | .dummy, _ => Spec.callForm b false arg kw popped
      | f, _ => Spec.callForm f true (arg + 1) kw popped
  | 122 =>
    let a := top 2
    let into : BaseIO Bool := do
      if (p.ops[i + 2]?.getD 0) != 125 then return false
      match (← fr.locals.get)[p.args[i + 2]!]? with
      | some (.cell _) | none => return false
      | some v => return (← v.is a)
    Spec.simple sites i (return (← Spec.binaryOp arg a (top 1) into, 0))
  | 107 => Spec.simple sites i (return (Spec.compare arg (top 2) (top 1), 0))
  | 25 => Spec.simple sites i (Spec.subscr (top 2) (top 1))
  | 60 => Spec.simple sites i (return (← Spec.storeSubscr (top 2) (top 1), 0))
  | 92 => Spec.simple sites i (return (← Spec.unpackSeq (top 1) arg, 0))
  | 93 => Spec.simple sites i (return (Spec.forIter (top 1), 0))
  | 123 => Spec.simple sites i (return (if top 2 matches .gen 0 _ | .gen 1 _ then 168 else 0, 0))
  | 141 => Spec.simple sites i (return (if (isCls (top 3) superT) && top 2 matches .cls _ then if arg &&& 1 != 0 then 67 else 66 else 0, 0))
  | _ => return

/-- Run instructions from `i` on, until the frame is left or an exception is raised (`m.pc` then tells where). -/
partial def go (fr : @& Frame) (m : @& Machine) (p : @& Prog) (i : Nat) : M Out := do
  if h : i < p.args.size then
    let arg := p.args[i]
    let op := (p.ops.get! i).toNat
    let prev ← m.pc.get
    m.pc.set i
    let q := p.pos[i]!
    curPos.set q
    if ← attending then
      -- `tracemalloc`: what the last instruction made belongs to its line
      if ← memOn.get then
        if let some v := (← m.stack.get).back? then
          if p.pos[prev]! != 0 then curPos.set p.pos[prev]!
          memSee v
          curPos.set q
      -- objects released by the last instruction are finalized before anything is told, at its line
      if p.pos[prev]! != 0 then
        m.pc.set prev
        curPos.set p.pos[prev]!
      runPending
      m.pc.set i
      curPos.set q
      -- `f_lasti`
      if ← tracing.get then noteUnit fr i q
      if q != 0 && p.starts[i]! && (posLine p.pos[prev]! != posLine q || (p.ops.get! prev).toNat == Op.RESUME) then
        if let some to ← newLine fr m p i q then return ← go fr m p to
      if ← tracing.get then
        if i ≥ p.first && op != Op.RESUME && op != Op.END_FOR then instr fr i
    if let some sites := p.sites then adapt fr m p sites i op arg
    let nx := i + 1
    match op with
    | 124 => do m.push (← fr.locals.get)[arg]!; go fr m p nx -- LOAD_FAST
    | 125 => do let v ← m.pop; fr.locals.modify (·.set! arg v); go fr m p nx -- STORE_FAST
    | 100 => do m.push p.consts[arg]!; go fr m p nx -- LOAD_CONST
    | 0 | 9 | 144 | 149 | 151 => go fr m p nx -- CACHE, NOP, EXTENDED_ARG, COPY_FREE_VARS, RESUME
    | 1 => do discard <| m.pop; go fr m p nx -- POP_TOP
    | 2 => do m.push .unbound; go fr m p nx -- PUSH_NULL
    | 4 => do discard <| m.popN 2; go fr m p nx -- END_FOR
    | 116 => do -- LOAD_GLOBAL
      if arg &&& 1 != 0 then m.push .unbound
      m.push (← lookupAsked fr p.names[arg / 2]! q)
      go fr m p (nx + 4)
    | 106 => do -- LOAD_ATTR
      let o ← m.pop
      let v ← fetch o p.names[arg / 2]!
      if arg &&& 1 != 0 then
        match v with
        | .meth s f@(.func _) _ =>
          -- only objects that look up attributes in the general way give the function itself
          if (← s.is o) && !(o matches .cls _) then m.push f; m.push s else m.push .unbound; m.push v
        | .meth s _ _ => m.push (if (← s.is o) then .dummy else .unbound); m.push v
        | _ => m.push .unbound; m.push v
      else m.push v
      go fr m p (nx + 9)
    | 171 => do -- CALL
      let mut args ← m.popN arg
      let two ← m.popN 2
      let ns ← m.kw.get
      let mut kw : Kw := #[]
      if ns.size > 0 then
        m.kw.set #[]
        for h : k in [0:ns.size] do
          kw := kw.push (← argName ns[k], args[args.size - ns.size + k]!)
        args := args.extract 0 (args.size - ns.size)
      let r ← callOn fr two[0]! two[1]! args kw
      m.push r
      -- a signal that came during a call is answered there
      if ← attending then attendOf r
      go fr m p (nx + 3)
    | 107 => do -- COMPARE_OP
      let b ← m.pop
      let a ← m.pop
      m.push (← compareOp cmpOps[arg / 16]! a b)
      go fr m p (nx + 1)
    | 122 => do -- BINARY_OP
      let b ← m.pop
      let a ← m.pop
      m.push (← if arg ≥ 13 then augment binOps[arg - 13]! a b else binop binOps[arg]! a b)
      go fr m p (nx + 1)
    | 25 => do -- BINARY_SUBSCR
      let b ← m.pop
      let a ← m.pop
      m.push (← getitem a b)
      go fr m p (nx + 1)
    | 60 => do -- STORE_SUBSCR
      let a ← m.popN 3
      setitem a[1]! a[2]! a[0]!
      go fr m p (nx + 1)
    | 95 => do -- STORE_ATTR
      let o ← m.pop
      store o p.names[arg]! (← m.pop)
      go fr m p (nx + 4)
    | 114 | 115 | 128 | 129 => do -- POP_JUMP_IF_FALSE, _TRUE, _NOT_NONE, _NONE
      let v ← m.pop
      let stay ← match op with
        | 114 => truthy v
        | 115 => (!·) <$> truthy v
        | 128 => pure (v matches .none)
        | _ => pure !(v matches .none)
      let to := if stay then nx else nx + arg
      if ← tracing.get then leap fr Mon.branch i to
      go fr m p to
    | 110 => do -- JUMP_FORWARD
      if ← tracing.get then leap fr Mon.jump i (nx + arg)
      go fr m p (nx + arg)
    | 140 => do -- JUMP_BACKWARD
      if ← hailed then (← attendHook.get)
      p.heat.modify (· + 1)
      if ← tracing.get then
        leap fr Mon.jump i (nx - arg)
        -- a loop on one line tells trace functions of it each time
        let to := p.pos[nx - arg]!
        if posLine to == posLine q && q != 0 then
          if let some to ← newLine fr m p (nx - arg) to true then return ← go fr m p to
      go fr m p (nx - arg)
    | 134 => go fr m p (nx - arg)
    | 68 => do m.push (← getIter (← m.pop)); go fr m p nx -- GET_ITER
    | 93 => do -- FOR_ITER
      let it ← m.peek 1
      match ← next? it with
      | some v =>
        if ← tracing.get then leap fr Mon.branch i (nx + 1)
        m.push v
        go fr m p (nx + 1)
      | none =>
        if ← tracing.get then stopped fr it; leap fr Mon.branch i (nx + 1 + arg + 1)
        discard <| m.pop
        go fr m p (nx + 1 + arg + 1)
    | 117 => do -- IS_OP
      let b ← m.pop
      m.push (.bool ((← (← m.pop).is b) != (arg == 1)))
      go fr m p nx
    | 118 => do -- CONTAINS_OP
      let b ← m.pop
      m.push (.bool ((← contains b (← m.pop)) != (arg == 1)))
      go fr m p nx
    | 120 => do m.push (← m.peek arg); go fr m p nx -- COPY
    | 99 => do -- SWAP
      m.stack.modify fun s => if arg ≤ s.size && arg > 0 then s.swapIfInBounds (s.size - 1) (s.size - arg) else s
      go fr m p nx
    | 102 => do m.push (.tuple (← m.popN arg)); go fr m p nx
    | 103 => do m.push (← mkList (← m.popN arg)); go fr m p nx
    | 145 => do -- LIST_APPEND
      let v ← m.pop
      if let .list r ← m.peek arg then (r.ref (Array Value)).modify (·.push v)
      go fr m p nx
    | 127 | 137 => do m.push (← getLoc fr arg "" 0); go fr m p nx -- LOAD_FAST_CHECK, LOAD_DEREF
    | 136 => do m.push (← fr.locals.get)[arg]!; go fr m p nx -- LOAD_CLOSURE
    | 138 => do setLoc fr arg (← m.pop); go fr m p nx -- STORE_DEREF
    | 83 => do -- RETURN_VALUE
      let v ← m.pop
      return .ret (if fr.code.info.flags &&& 2 != 0 then cellV v else v)
    | 121 => return .ret p.consts[arg]!
    | 123 => do -- SEND
      let v ← m.pop
      let it ← m.peek 1
      match ← stepSub it (.ok v) with
      | .inl y =>
        let nx := nx + 1
        -- suspended here, the iterator is asked again without coming back to this frame
        let resume := p.args[nx + 1]?.getD 0
        if p.ops.get! nx == 150 && nx + 1 < p.ops.size && p.ops.get! (nx + 1) == 151 && resume &&& 3 ≥ 2 then
          m.pc.set nx
          m.sendTo.set (some (nx + arg))
          if ← tracing.get then comeTo fr p nx
          return .yield y (some it)
        m.push y
        go fr m p nx
      | .inr v =>
        if ← tracing.get then
          comeTo fr p (nx + 1 + arg)
          traceStop fr it v true
        m.push v
        go fr m p (nx + 1 + arg)
    | 150 => return .yield (← m.pop) none -- YIELD_VALUE
    | 54 => do -- END_ASYNC_FOR
      let a ← m.popN 2
      if ← isExc a[1]! "StopAsyncIteration" then go fr m p nx else again fr a[1]!
    | 55 => do -- CLEANUP_THROW
      let a ← m.popN 3
      if ← isExc a[2]! "StopIteration" then
        m.push .none
        m.push (← excField a[2]! "value")
        go fr m p nx
      else again fr a[2]!
    | 119 => do -- RERAISE
      let e ← m.pop
      if arg > 0 then if let .int k ← m.peek arg then
        curPos.set (p.pos[k.toNat]?.getD 0)
        m.lasti.set (some k.toNat)
      again fr e
    | 130 => do -- RAISE_VARARGS
      match arg with
      | 0 => match ← curExc.get with
        | .none => raise "RuntimeError" "No active exception to reraise"
        | e => again fr e
      | 1 => raiseFrom (← m.pop) none
      | _ => do
        let c ← m.pop
        raiseFrom (← m.pop) (some c)
    | _ => do
      rare fr m p op arg i
      go fr m p (nx + caches op)
  else raise "SystemError" "bytecode without an end"

/-- Go to the handler of an exception raised at `m.pc`, or let it out. `seen`: the frame already is in its traceback. -/
partial def unwind (fr : Frame) (m : Machine) (p : Prog) (e : Value) (seen : Bool) : M Nat := do
  let i ← m.pc.get
  let at_ := (← m.lasti.get).getD i
  m.lasti.set none
  -- entries do not overlap
  match p.excs.find? fun h => h.start ≤ i && i < h.stop with
  | none =>
    leftAt fr (p.pos[at_]?.getD 0)
    if seen then rethrow e else throw e
  | some h =>
    if !seen then caughtAt fr e
    m.kw.set #[]
    m.stack.modify (·.shrink h.depth)
    if h.lasti then m.push (.int at_)
    m.push e
    if ← tracing.get then
      m.pc.set h.target
      noteUnit fr h.target (← curPos.get)
      if let .error e ← (handledIn fr e).toBaseIO then return ← unwind fr m p e false
      -- the line of the handler is new after that one
      m.pc.set i
    return h.target

partial def loop (fr : Frame) (m : Machine) (p : Prog) (i : Nat) : M Out := do
  match ← (go fr m p i).toBaseIO with
  | .ok o => return o
  | .error e => loop fr m p (← unwind fr m p e false)

/-- See `codeHook`. -/
def resume (fr : Frame) (u : Option U) (flow : Except Value Flow) : M Next := do
  let u ← match u with
    | some u => pure u
    | none => do
      let .mk #[.run prog] _ _ := fr.code.body | raise "SystemError" "no bytecode"
      if (← Compile.observing.get) != 0 then if (← (prog.ref Prog).get).sites.isNone then if ← Compile.observes fr.code.info then
        let sites ← mkCell (Array.replicate (← (prog.ref Prog).get).args.size Spec.start)
        (prog.ref Prog).modify ({ · with sites := some sites })
      let l := max 1 fr.code.info.line
      curPos.set (packPos l l 0 0)
      mkU ({ prog, stack := ← mkCell (Array.mkEmpty 8), pc := ← mkCell 0, kw := ← mkCell #[], handling := ← mkCell 0, sendTo := ← mkCell none, lasti := ← mkCell none } : Machine)
  let m ← (u.ref Machine).get
  let p ← (m.prog.ref Prog).get
  let at_ ← m.pc.get
  let to ← m.sendTo.get
  m.sendTo.set none
  let start ← match flow with
    | .error e =>
      -- there always is a value sent, below the exception
      m.push .none
      unwind fr m p e true
    | .ok _ =>
      if fr.code.info.kind != .plain && (← m.stack.get).size + at_ > 0 then
        let v ← slotGet fr.locals.ref p.sent
        fr.locals.modify (·.set! p.sent .none)
        -- the iterator that was asked instead of this frame is exhausted
        let told : Except Value Unit ← if let some k := to then if ← tracing.get then (do
            m.pc.set k
            comeTo fr p k
            traceStop fr (← m.peek 1) v true : M Unit).toBaseIO else pure (.ok ())
          else pure (.ok ())
        m.push v
        match told with
        | .ok _ => pure (to.getD (at_ + 1))
        | .error e => unwind fr m p e false
      else pure at_
  match ← loop fr m p start with
  | .ret v => return .stop (.done (.ok v))
  | .yield v sub =>
    if fr.code.info.kind == .plain then raise "SystemError" "yield outside a generator"
    let i ← m.pc.get
    -- the outermost handler only converts `StopIteration`
    let needs := p.excs.any fun h => h.start ≤ i && i < h.stop && !(p.ops.get! h.target == 173 && p.args[h.target]! == 3)
      && !(p.ops.get! h.target == 55 && !(p.excs.any fun g => g.start ≤ h.target && h.target < g.stop && !(p.ops.get! g.target == 173 && p.args[g.target]! == 3)))
    -- trace functions are told of a generator that is closed
    let needs := needs || (← tracing.get)
    return .stop (.yield v [.code u ((← m.handling.get) > 0) needs] (some (.loc p.sent)) sub)

initialize codeHook.set resume

/-- The body of a code object that runs `r`. -/
def bodyOf (r : Raw) (line : Nat) : BaseIO Block := do
  return .mk #[.run (← mkU (prepare r line (← mkCell 0)))] #[0] true

end LeanPython.VM.Bytecode
