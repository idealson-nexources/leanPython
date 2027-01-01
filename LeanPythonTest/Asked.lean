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
def see : Look → BaseIO Bool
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
  | .quiet | .down | .stack | .name .. | .args .. | .drop _ => pure ()
/-- Goes through the steps. `loud`: the flag is raised before the look of this number (from 1) among those at the flag. It gives how many looks there are, and how many at the flag. -/
partial def go (loud : Nat) (k : Acts) (looks flags : Nat) : ExceptT String BaseIO (Nat × Nat) := do
  match k with
  | .done => return (looks, flags)
  | .no => throw "no list for this call"
  | .look l k =>
    let flag := l matches .quiet || l matches .down
    if flag && flags + 1 == loud then alert
    unless ← see l do throw (if flag then s!"the flag, {flags + 1}" else s!"the answer {looks + 1}")
    go loud k (looks + 1) (if flag then flags + 1 else flags)
  | .move m k => do act m; go loud k looks flags
  | .push r v k => do
    match ← (listPush r v).toBaseIO with | .ok _ => pure () | .error _ => throw "append"
    go loud k looks flags
  | .opened f args k => do go loud (k (← openFrame f args curFrame.ref curPos.ref)) looks flags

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
    let h : Lists := fun i => ((ls[i]?.getD []).map Item.int).toArray
    let make : M Asked.Ctx := do
      let cells ← ls.toArray.mapM fun (l : List Int) => return (← mkCell ((l.map Value.int).toArray)).ref
      return { n := ls.length, ρ := fun i => cells[i]?.getD q, tag, len := q }
    let steps (C : Asked.Ctx) : M Acts := do
      let some e := table C fs.reverse (.plain (names.getLast?.getD "")) | valueError "no function in the table"
      return e.asks (← depth.get) vs h fun _ _ => .done
    let C ← make
    let some e := table C fs.reverse (.plain (names.getLast?.getD "")) | valueError "no function in the table"
    let some (x, last) := e.means vs h | valueError "no meaning"
    let check (C : Asked.Ctx) (what : String) : M Unit := for i in [0:C.n] do
      unless (← rdList (C.ρ i)) |>.isEqv ((last i).map (·.value C.ρ)) one do valueError s!"{what}: the list {i}"
    let (looks, flags) ← match ← (go 0 (← steps C) 0 0).run with | .ok n => pure n | .error what => valueError what
    check C "the steps"
    -- the call itself
    let C ← make
    unless one (← callFunc e.ref (vs.map (·.value C.ρ)).toArray #[]) (x.value C.ρ) do valueError "the call gives something else"
    check C "the call"
    -- the flag, before each look at it
    let d ← depth.get; let fr ← curFrame.get
    for k in [1:flags + 1] do
      match ← (go k (← steps (← make)) 0 0).run with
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
/-- info: "95, 27; 95, 27; 95, 27" -/
#guard_msgs in #eval tryAsked steps_ ["put", "last", "f"] [([.list 0, .list 1, .int 5], [[1, 2], []]), ([.list 0, .list 0, .int (-3)], [[7]]), ([.list 1, .list 0, .int 0], [[], [4, 5, 6]])]
-- an index out of the list: no meaning, so no list of steps; and a program that is none of these
/-- info: "ValueError: no meaning" -/
#guard_msgs in #eval tryAsked steps_ ["put", "last"] [([.list 0], [[]])]
/-- info: "ValueError: f: not one of these programs" -/
#guard_msgs in #eval tryAsked "def f(x):\n    if x: return 1\n    return 2\n" ["f"] [([.int 1], [])]
-- a name that leads elsewhere when the call begins is seen: `len` is another function
/-- info: "ValueError: the answer 34" -/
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
/-- info: "328, 108; 315, 103; 343, 113; 335, 112" -/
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
