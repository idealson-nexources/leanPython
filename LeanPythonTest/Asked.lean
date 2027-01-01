import LeanPython.Interpreter.Core
import LeanPython.VM.Lib
import LeanPython.VM.KernelAsked
/-
What `Entry.asks` (`VM/KernelAsked.lean`) says that a call reads, looked at in a real one: the program is compiled, read from what the compiler gave, its steps are listed, and **this very list** is gone through in the interpreter: each answer where the list says that it is read. So the list is not shown to be complete, nor to be in the order of the evaluator: that is the theorem.
Then the call itself, which has to give what the meaning says. That is a trial, no proof.
-/
set_option autoImplicit false
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Kernel.Asked LeanPython.Interpreter

deriving instance DecidableEq for Nm
deriving instance DecidableEq for LeanPython.AST.BinOp
deriving instance DecidableEq for LeanPython.AST.CmpOp
deriving instance DecidableEq for Tm
deriving instance DecidableEq for Asked.Body
/-- Two values of these programs: the same integer, or the same object. -/
private def one : Value → Value → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .list a, .list b | .func a, .func b => a.raw == b.raw
  | .bi _ k a, .bi _ j b => k == j && a.raw == b.raw
  | _, _ => false
/-- No list stands in the cell of the variable, if it has one that another function shares. -/
def loose (fr : Frame) (i : Nat) (lists : List U) : BaseIO Bool := do
  return match (← fr.locals.get)[i]? with | some (.cell d) => lists.all fun r => r.raw != d.raw | _ => true
def see : Look → BaseIO Bool
  | .new r c lists => return r.raw == c.raw && lists.all fun d => d.raw != c.raw && c.raw != depth.ref.raw && c.raw != curFrame.ref.raw && c.raw != curPos.ref.raw
  | .free fr i lists => return (← loose fr i lists) && lists.all fun r => r.raw != fr.locals.ref.raw
  -- the integer is not written yet, so this is looked at before, and whatever the answer will be: more than what the list asks
  | .freeInt fr i _ lists => return (← loose fr i lists) && lists.all fun r => r.raw != fr.locals.ref.raw
  | .depth d => return (← depth.get) == d
  | .room d => return d < (← recLimit.get)
  | .untraced => return !(← tracing.get)
  | .quiet => return !(← attending)
  | .down => return !(← hailed)
  | .closed => return !(← listOpen.get)
  | .stack => return !(← stackLow)
  | .slot fr i v => return one (← slotGetPrim fr.locals.ref i) v
  | .name fr n v => do
    let x ← dictStr fr.globals n.h n.s
    return one (← if x matches .unbound then dictStr fr.builtins n.h n.s else pure x) v
  | .counts q => return (← rdFn q).one.isSome
  | .noArgs f n => return (← argArr f n).isEmpty
  | .usual f args => usualCall f args #[] tracing.ref Mon.watching.ref
  | .code fr f => return match Fun.read f.name fr.code.body with | some g => g.body = f.body && g.lines == f.lines && g.susp == f.susp | none => false
  | .fresh fr lists => return lists.all fun r => r.raw != fr.locals.ref.raw
  | .plain fr => return !(← hasFrameObj fr)
  -- no frame ends here: the rest of the list still holds it, so this tells only that `dropFrame` leaves such a frame alone
  | .clean fr => return (← dropFrame fr) matches .clean
/-- What the evaluator does there, and the looks above have not done. -/
def act : Move → BaseIO Unit
  | .depth d => setPosPrim depth.ref d
  | .enter fr => enterFrame curFrame.ref fr
  | .pos n => setPos n
  | .none => letEnd .none
  | .leave fr => leaveFrame curFrame.ref fr
  | .tick => Gc.tick 0
  | .put fr i v => slotSet fr.locals.ref i v
  | .putInt fr i n => do unless ← slotIntPrim fr.locals.ref i n do slotSet fr.locals.ref i (.int n)
  | .quiet | .down | .stack | .name .. | .args .. | .drop _ => pure ()
/-- Goes through the steps. `loud`: the flag is raised before the look of this number (from 1) among those at the flag. It gives how many looks there are, and how many at the flag. -/
partial def go (cells : IO.Ref (Array U)) (loud : Nat) (k : Acts) (looks flags : Nat) : ExceptT String BaseIO (Nat × Nat) := do
  match k with
  | .done => return (looks, flags)
  | .no => throw "no list for this call"
  | .look l k =>
    let flag := l matches .quiet || l matches .down
    if flag && flags + 1 == loud then alert
    unless ← see l do throw (if flag then s!"the flag, {flags + 1}" else s!"the answer {looks + 1}")
    go cells loud k (looks + 1) (if flag then flags + 1 else flags)
  | .move m k => do act m; go cells loud k looks flags
  | .push r v k => do
    match ← (listPush r v).toBaseIO with | .ok _ => pure () | .error _ => throw "append"
    go cells loud k looks flags
  | .made a k => do
    let r ← listNew a
    cells.modify (·.push r)
    go cells loud (k r) looks flags
  | .opened f args k => do go cells loud (k (← openFrame f args curFrame.ref curPos.ref)) looks flags

/-- Runs `act` in a module made of `source`, told what the names are. -/
def withModule (source : String) (act : (String → M Value) → M String) : BaseIO String := do
  hosted.set true
  hereIsMain
  config.set { argv := #[""] }
  let r ← (do
    start (← libPath)
    runSource source "t.py" none
    let some (.module d) := (← rdDict sysModules).getStr? "__main__" | return "no __main__"
    act (fun n => getattr (.module d) (.plain n)) : M String).toBaseIO
  let r ← match r with | .ok s => pure s | .error e => match ← (formatExc.headline e).toBaseIO with | .ok m => pure m | .error _ => pure "exception"
  discard <| finish.toBaseIO
  return r
/-- The cells of the lists that are new in `last`, found from the value `v` that should be `x`. One that cannot be reached so gets none, and the trial then fails: it is for programs that give the lists that they make. -/
partial def learn (cells : IO.Ref (Array U)) (last : Lists) (x : Item) (v : Value) : BaseIO Unit := do
  let .list i := x | return
  let .list r := v | return
  if (← cells.get)[i]?.any (·.raw == depth.ref.raw) then cells.modify (·.set! i r)
  for x in last i, v in ← rdList r do learn cells last x v
/-- **Every step of the calls of `names`' last function, in the interpreter.** `calls`: the arguments, and what the lists hold. -/
def tryAsked (source : String) (names : List String) (calls : List (List Item × List (List Int))) : BaseIO String := withModule source fun get => do
  attention.set false
  let fs ← names.mapM fun n => do
    let .func r ← get n | valueError "no function"
    let some f := Fun.read n (← rdFunc r).code.body | valueError s!"{n}: not one of these programs"
    return (f, r)
  let .module b ← get "__builtins__" | valueError "no builtins"
  let .bi tag 0 q ← getattr (.module b) (.plain "len") | valueError "no len"
  let mut told := #[]
  for (vs, ls) in calls do
    let h : Lists := ⟨ls.length, fun i => ((ls[i]?.getD []).map Item.int).toArray⟩
    let make : M (Asked.Ctx × IO.Ref (Array U)) := do
      let cells ← ls.toArray.mapM fun (l : List Int) => return (← mkCell ((l.map Value.int).toArray)).ref
      let cells ← IO.mkRef cells
      -- a list that the call makes has its number before it has its cell: this is read once the list is made, or the trial fails
      return ({ ρ := fun i => unsafe unsafeBaseIO do return (← cells.get)[i]?.getD q, tag, len := q }, cells)
    let steps (C : Asked.Ctx) : M Acts := do
      let some e := table C fs.reverse (.plain (names.getLast?.getD "")) | valueError "no function in the table"
      return e.asks (← depth.get) vs h fun _ _ => .done
    let (C, cells) ← make
    let some e := table C fs.reverse (.plain (names.getLast?.getD "")) | valueError "no function in the table"
    let some (x, last) := e.means vs h | valueError "no meaning"
    let check (C : Asked.Ctx) (what : String) : M Unit := for i in [0:last.n] do
      unless (← rdList (C.ρ i)) |>.isEqv ((last i).map (·.value C.ρ)) one do valueError s!"{what}: the list {i}"
    let (looks, flags) ← match ← (go cells 0 (← steps C) 0 0).run with | .ok n => pure n | .error what => valueError what
    check C "the steps"
    -- the call itself
    let (C, cells) ← make
    let v ← callFunc e.ref (vs.map (·.value C.ρ)).toArray #[]
    -- of the lists that the call made, those that can be reached from its value get their cells here
    cells.modify fun a => a ++ Array.replicate (last.n - a.size) depth.ref
    learn cells last x v
    let met := (← cells.get).map (·.raw)
    for i in [0:met.size] do
      if met[i]! == depth.ref.raw then valueError "a list that the call made is not in its value"
      for j in [0:i] do if met[i]! == met[j]! then valueError "one list where there should be two"
    unless one v (x.value C.ρ) do valueError "the call gives something else"
    check C "the call"
    -- the flag, before each look at it
    let d ← depth.get; let fr ← curFrame.get
    for k in [1:flags + 1] do
      let (C, cells) ← make
      match ← (go cells k (← steps C) 0 0).run with
      | .ok _ => valueError s!"a flag that is up is not seen, {k}"
      | .error what => unless what == s!"the flag, {k}" do valueError what
      attention.set false; depth.set d; curFrame.set fr
    told := told.push s!"{looks}, {flags}"
  return "; ".intercalate told.toList

def steps_ : String := "
def put(xs, x):
    xs.append(x)
    return xs

def last(xs):
    return xs[-1] + xs[0]

def f(xs, ys, x):
    put(ys, x).append(len(xs))
    return last(put(xs, len(ys) + x)) + len(ys)
"
/-- info: "99, 27; 99, 27; 99, 27" -/
#guard_msgs in #eval tryAsked steps_ ["put", "last", "f"] [([.list 0, .list 1, .int 5], [[1, 2], []]), ([.list 0, .list 0, .int (-3)], [[7]]), ([.list 1, .list 0, .int 0], [[], [4, 5, 6]])]
-- an index out of the list: no meaning, so no list of steps; and a program that is none of these
/-- info: "ValueError: no meaning" -/
#guard_msgs in #eval tryAsked steps_ ["put", "last"] [([.list 0], [[]])]
/-- info: "ValueError: f: not one of these programs" -/
#guard_msgs in #eval tryAsked "def f(x):\n    if x: return 1\n    return 2\n" ["f"] [([.int 1], [])]
-- a name that leads elsewhere when the call begins is seen: `len` is another function
/-- info: "ValueError: the answer 35" -/
#guard_msgs in #eval tryAsked (steps_ ++ "\ndef len(x): return 0\n") ["put", "last", "f"] [([.list 0, .list 1, .int 5], [[1, 2], []])]

/-- `if`, with and without `else`, one in another, one that returns and one that does not; the six comparisons, as conditions and as values; `-` and `*`. -/
def branches : String := "
def add(xs, a, b):
    if a < b:
        xs.append(b - a)
    elif a == b:
        xs.append(0)
        return a * b
    else:
        if a >= 7:
            return -1
        xs.append(a * 3 - b)
    xs.append(a <= b)
    return len(xs)

def six(xs, a, b):
    xs.append(a < b)
    xs.append(a <= b)
    xs.append(a > b)
    xs.append(a >= b)
    xs.append(a == b)
    xs.append(a != b)
    if a <= b:
        xs.append(1)
    if a > b:
        xs.append(2)
    if a != b:
        xs.append(3)
    return a != b

def put(xs, a):
    xs.append(a)
    return len(xs)

def both(xs, a):
    if len(xs) < 3:
        return put(xs, a)
    else:
        return xs[-1]

def effects(xs, a):
    xs.append(put(xs, a) <= put(xs, a) * both(xs, a))
    return put(xs, a) - put(xs, both(xs, a))

def g(xs, a, b):
    if add(xs, a, b) > effects(xs, a) - 1:
        xs.append(six(xs, b, a))
    return a >= b
"
/-- info: "338, 108; 325, 103; 354, 113; 345, 112" -/
#guard_msgs in #eval tryAsked branches ["add", "six", "put", "both", "effects", "g"] [([.list 0, .int 1, .int 5], [[]]), ([.list 0, .int 4, .int 4], [[1]]), ([.list 0, .int 9, .int 4], [[]]), ([.list 0, .int 6, .int (-4)], [[]])]
-- two functions that the reader takes and that have no meaning for these arguments: one ends without `return`, one compares a list
/-- info: "ValueError: no meaning" -/
#guard_msgs in #eval tryAsked "def f(x):\n    if x < 1: return 1\n" ["f"] [([.int 1], [])]
/-- info: "ValueError: no meaning" -/
#guard_msgs in #eval tryAsked "def f(x):\n    return x < 1\n" ["f"] [([.list 0], [[]])]
-- two texts of one program, at other places and with other names of variables: one form, and no `>` for a `<`
/-- info: "true false" -/
#guard_msgs in #eval withModule "def f(x):\n    if x < 1: return x\n    return 2\n\ndef g(other):\n\n    if other < 1:\n        return other\n    return 2\n\ndef h(x):\n    if x > 1: return x\n    return 2\n" fun get => do
  let read (n : String) : M (Option Asked.Body) := do
    let .func r ← get n | return none
    return (Fun.read n (← rdFunc r).code.body).map (·.body.bare)
  let some f ← read "f" | return "not read"
  let some g ← read "g" | return "not read"
  let some h ← read "h" | return "not read"
  return s!"{decide (f = g)} {decide (f = h)}"

/-- Variables that are written, by each of the three ways; `//`, `%` and `-e`, with both signs; one that is written twice, in a block, and read after it; a large integer. -/
def variables : String := "
def parts(a, b):
    q = a // b
    r = a % b
    n = -a
    m = q * b + r
    if m == a:
        n = n - 1
        big = m * 100000000000000000000
    else:
        big = 0
    return big + n

def h(xs, a, b):
    ys = xs
    n = len(ys)
    small = a < b
    ys.append(small)
    k = parts(a, b) % -(b - 100)
    k = k // (n - 7)
    xs.append(-k)
    a = xs[-1]
    b = parts(a, 3)
    b = b - 1
    c = b
    c = c + 1
    ys = n
    if b < c:
        xs = a
    else:
        a = 0
    return a + b + xs

def least(xs, a):
    if a < 0:
        m = 0
    else:
        m = a
    xs.append(m)
    return m
"
/-- info: "179, 64; 179, 64; 179, 64" -/
#guard_msgs in #eval tryAsked variables ["parts", "h"] [([.list 0, .int 17, .int 5], [[]]), ([.list 0, .int (-17), .int 5], [[1]]), ([.list 0, .int 170000000000000000000, .int (-7)], [[3, 4]])]
-- a division by zero has no meaning here
/-- info: "ValueError: no meaning" -/
#guard_msgs in #eval tryAsked variables ["parts"] [([.int 1, .int 0], [])]
-- the block of `else` and the other one, each writing the same variable
/-- info: "25, 10; 26, 10" -/
#guard_msgs in #eval tryAsked variables ["least"] [([.list 0, .int (-4)], [[]]), ([.list 0, .int 4], [[]])]
/-- A function that shares a variable is refused, for its `lambda`: so `free` is never at risk in these trials. -/
def sharing : String := "
def f(xs, a):
    b = a * 2
    b = b + 1
    xs.append(b)
    g = lambda: b
    return b
"
/-- info: "ValueError: f: not one of these programs" -/
#guard_msgs in #eval tryAsked sharing ["f"] [([.list 0, .int 1], [[]])]
-- `v += e` and `a = b = e` are other statements
/-- info: "ValueError: f: not one of these programs" -/
#guard_msgs in #eval tryAsked "
def f(a):
    a += 1
    return a
" ["f"] [([.int 1], [])]
/-- info: "ValueError: f: not one of these programs" -/
#guard_msgs in #eval tryAsked "
def f(a):
    b = c = a
    return b
" ["f"] [([.int 1], [])]

/-- New lists: empty, with what calls give, one in another, in a variable, written after, and two that hold the same. -/
def news : String := "
def issue(log):
    number = len(log) * 10 + 1
    log.append(number)
    return number

def line(a, b, c):
    return [a, b, c]

def report(log):
    return line(len(log), issue(log), [issue(log), len(log)])

def pair(log, x):
    ys = []
    ys.append(x)
    zs = [ys, report(log), ys]
    if len(ys) == 1:
        ys = [x]
    ys.append(len(zs))
    zs.append(ys)
    return zs
"
/-- info: "105, 27; 105, 27" -/
#guard_msgs in #eval tryAsked news ["issue", "line", "report"] [([.list 0], [[]]), ([.list 0], [[7, 8]])]
/-- info: "167, 50; 167, 50" -/
#guard_msgs in #eval tryAsked news ["issue", "line", "report", "pair"] [([.list 0, .int 4], [[]]), ([.list 0, .list 0], [[7, 8]])]
/-- info: "ValueError: f: not one of these programs" -/
#guard_msgs in #eval tryAsked "
def f(xs):
    return [*xs]
" ["f"] [([.list 0], [[]])]
-- no list at the start, a new list that is an argument of `append`, of `len`, and one that is read and written again
/-- info: "55, 16" -/
#guard_msgs in #eval tryAsked "
def inner(x):
    return [[x], []]

def f(x):
    xs = inner(x)
    xs[1].append([])
    xs[0].append(len(xs[1]))
    return [xs, xs[0]]
" ["inner", "f"] [([.int 3], [])]
-- a list that is no more when the call ends: this trial cannot tell its cell
/-- info: "ValueError: a list that the call made is not in its value" -/
#guard_msgs in #eval tryAsked "
def f(x):
    return len([x])
" ["f"] [([.int 3], [])]
