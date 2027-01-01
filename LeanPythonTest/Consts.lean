/- `KernelConst.lean`: the import of a module that has constants and a docstring beside its `def`s. What the compiler makes is what `Item` speaks of; the laws `write_` and `Listed` tried at each statement, and `write_` for values of every kind; what is left out; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelConst
set_option autoImplicit false

namespace ConstsTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def withPython (act : M String) : BaseIO String := do
  hosted.set true
  hereIsMain
  config.set { argv := #[""] }
  let r ← (do start (← libPath); runSource "" "t.py" none; act : M String).toBaseIO
  let r ← match r with
    | .ok s => pure s
    | .error e => match ← (formatExc.headline e).toBaseIO with | .ok m => pure m | .error _ => pure "exception"
  discard <| finish.toBaseIO
  return r
private def text := "'''Said of the module.'''
def one(n: int) -> int: return n + limit
limit = 3
nothing = None
yes = True
part = 1.5
far = -40
big = 8462480737302404222943232
name = 'é' + ' b'
odd = '\\ud800'
def two(xs: list[int]) -> int: return limit
last = ''
__version__ = '1.0'
__all__ = ['one', 'two', '\u00e9', '\ud800']
pair = ('one', 2)
nested = (1, (2, 3))
raw = b'x'
imaginary = 2j
empty = []
__secret = 0
"
/-- What `Item` says of a statement: the name and the constant; `none` for a `def`, whose own test is `Notes.lean`. -/
private def item : S → Except String (Option (Nm × Option Value))
  | .assign #[.name n] (.const v) => if n.h != hashOf (key n) then .error "hash" else if !(v matches .unbound) then .ok (some (n, some v)) else .error "no value"
  | .assign #[.name n] (.list es) => if n.h != hashOf (key n) then .error "hash" else if es.all fun | .const v => light v | _ => false then .ok (some (n, none)) else .error "not a list of constants"
  | .assign #[.name n] (.fn ..) => .ok (some (n, none))
  | .pass => .ok none
  | .assign .. => .error "another assignment"
  | _ => .error "another statement"
private def codeOf (s : String) (d : U) : M (Code × Frame) := do
  let code ← parseCode s "m.py" .exec { file := "m.py" }
  return (code, { locals := ← mkCell #[], globals := d, ns := none, code, builtins := builtinsD })
private def items (s : String) : M String := do
  let (c, _) ← codeOf s (← mkU Dict.empty)
  let .mk ss _ _ := c.body
  return ", ".intercalate (← ss.toList.mapM fun s => do match item s with
    | .ok none => return "pass"
    | .ok (some (n, none)) => return s!"{n.s}()"
    | .ok (some (n, some v)) => return s!"{n.s} {← reprV v}"
    | .error e => return e)

/-- info: "__doc__ 'Said of the module.', pass, one(), limit 3, nothing None, yes True, part 1.5, far -40, big 8462480737302404222943232, name 'é b', odd '\\ud800', two(), last '', __version__ '1.0', __all__(), pair ('one', 2), nested (1, (2, 3)), raw b'x', imaginary 2j, empty(), __secret 0" -/
#guard_msgs in #eval withPython (items text)
-- Left out: two names, a value that is computed, an annotation on the name, a docstring that is formatted.
/-- info: "another assignment, another assignment, not a list of constants, not a list of constants, not a list of constants" -/
#guard_msgs in #eval withPython (items "d = e = 1
f = len('abc')
g = [1, [2]]
h = [a]
i = [*'ab']
")
/-- info: "another statement" -/
#guard_msgs in #eval withPython (items "f'Said {1}.'\n")

/-- Each statement: before it nobody asks for attention, and what the name has is light (`unbound`, or the `None` that a new module has under `__doc__`); after it the name finds this very value, the statement counts no object, and every other name finds what it found. -/
private def statements (s : String) : M String := do
  let .module d ← mkModule (← mkU (Dict.ofStrs [("__name__", .lit "m"), ("__doc__", .none), ("__package__", .lit "")])) | return "no module"
  let (c, fr) ← codeOf s d
  let .mk ss _ _ := c.body
  let names := #[Nm.of "__name__", Nm.of "__doc__", Nm.of "__package__", builtinsNm] ++ ss.filterMap fun s => match item s with | .ok (some (n, _)) => some n | _ => none
  let look : M (Array Value) := names.mapM fun n => dictStr d n.h n.s
  let mut (wrong, consts, over) := (0, 0, 0)
  runPending
  for st in ss do
    let .ok x := item st | return "a statement that the theorem does not speak of"
    let was ← look
    let some (n, v) := x | do
      if !((← execB fr st) matches .next) then wrong := wrong + 1
      for (p, q) in was.zip (← look) do if !(← p.is q) then wrong := wrong + 1
      continue
    let before ← dictStr d n.h n.s
    if ← attending then wrong := wrong + 1
    if !light before then wrong := wrong + 1
    if !(before matches .unbound) then over := over + 1
    let made ← Gc.made
    if !((← execB fr st) matches .next) then wrong := wrong + 1
    if let some v := v then
      consts := consts + 1
      if (← Gc.made) != made then wrong := wrong + 1
      if !(← (← dictStr d n.h n.s).is v) then wrong := wrong + 1
    for (m, (p, q)) in names.zip (was.zip (← look)) do
      if m.s != n.s then if !(← p.is q) then wrong := wrong + 1
  return s!"{consts} constants, {over} over a value, wrong {wrong}"
/-- info: "16 constants, 1 over a value, wrong 0" -/
#guard_msgs in #eval withPython (statements text)

-- `write_` for values of every kind, those that an import gives among them, each over nothing and over each light value: the write ends, the name finds that very object, every other name finds what it found, no object is counted and nobody asks for attention.
/-- info: "19 values over 8, wrong 0; code that ran: []" -/
#guard_msgs in #eval withPython do
  let d ← mkU (Dict.ofStrs [("__name__", .lit "m")])
  let (c, fr) ← codeOf ("import math, typing, __future__
ran = []
class Loud:
    def __eq__(self, other): ran.append('eq'); return True
    def __hash__(self): ran.append('hash'); return 1
    def __bool__(self): ran.append('bool'); return True
    def __getattr__(self, name): ran.append(name); raise AttributeError(name)
    def __del__(self): ran.append('del')
def f(): yield
values = [math, typing.Optional, typing.List, typing.cast, typing.TypeVar, __future__.annotations, Loud, Loud(), f, f(), math.floor, [1], {1: 2}, {3}, frozenset([4]), b'x', 2j, (1, (2, [])), object()]
olds = [None, True, 3, 10**30, 1.5, 'text', '\\ud800']
") d
  discard <| bodyFrom fr c.body 0
  let .list vs ← dictStr d (Nm.of "values").h "values" | return "no values"
  let .list os ← dictStr d (Nm.of "olds").h "olds" | return "no olds"
  let m ← mkU (Dict.ofStrs [("__name__", .lit "m"), ("other", .int 1)])
  let n := Nm.of "x"
  let mut wrong := 0
  runPending
  let vs ← rdList vs
  let os := #[Value.unbound] ++ (← rdList os)
  for v in vs do for u in os do
    let before : List (String × Value) := [("__name__", .lit "m")] ++ (if u matches .unbound then [] else [("x", u)]) ++ [("other", .int 1)]
    modDict m fun _ => Dict.ofStrs before
    if !light u then wrong := wrong + 1
    let made ← Gc.made
    putStr m n v
    if (← Gc.made) != made || (← attending) then wrong := wrong + 1
    if !(← (← dictStr m n.h n.s).is v) then wrong := wrong + 1
    if !(← (← dictStr m (Nm.of "other").h "other").is (.int 1)) || !((← dictStr m (Nm.of "__name__").h "__name__") matches .str "m") || (← rdDict m).size != 3 then wrong := wrong + 1
  return s!"{vs.size} values over {os.size}, wrong {wrong}; code that ran: {← reprV (← dictStr d (Nm.of "ran").h "ran")}"

-- The laws of a list: the statement counts one object; the cell is another than those before; each list has its texts then, and still after the last statement.
/-- info: "3 lists, wrong 0" -/
#guard_msgs in #eval withPython do
  let .module d ← mkModule (← mkU (Dict.ofStrs [("__name__", .lit "m"), ("__doc__", .none)])) | return "no module"
  let (c, fr) ← codeOf (text ++ "more = ['one', 'two']\nlast = 1\ndef three(): pass\n") d
  let .mk ss _ _ := c.body
  let mut (seen, wrong) := ((#[] : Array (Nm × U × Array Value)), 0)
  let same (r : U) (a : Array Value) : M Bool := do
    let b ← (r.ref (Array Value)).get
    if a.size != b.size then return false
    for (x, y) in a.zip b do if !(← x.is y) then return false
    return true
  runPending
  for st in ss do
    let made ← Gc.made
    if !((← execB fr st) matches .next) then wrong := wrong + 1
    if let .assign #[.name n] (.list es) := st then
      if (← Gc.made) != made + 1 then wrong := wrong + 1
      let .list r ← dictStr d n.h n.s | return "no list"
      if ← seen.anyM fun (_, q, _) => (Value.list q).is (.list r) then wrong := wrong + 1
      seen := seen.push (n, r, es.map fun | .const v => v | _ => .unbound)
    for (n, r, a) in seen do if !(← (← dictStr d n.h n.s).is (.list r)) || !(← same r a) then wrong := wrong + 1
  return s!"{seen.size} lists, wrong {wrong}"

-- A new module has `None` under `__doc__`, by `module_from_spec` too, which the import calls.
/-- info: "None, None" -/
#guard_msgs in #eval withPython do
  let d ← mkU (Dict.ofStrs [("__name__", .lit "m")])
  let (c, fr) ← codeOf ("import types, importlib.util
from importlib.machinery import ModuleSpec
a = types.ModuleType('m').__dict__['__doc__']
b = importlib.util.module_from_spec(ModuleSpec('m', None)).__dict__['__doc__']
") d
  discard <| bodyFrom fr c.body 0
  return s!"{← reprV (← dictStr d (Nm.of "a").h "a")}, {← reprV (← dictStr d (Nm.of "b").h "b")}"

-- Why what stands there before must be light: the end of another value may run code, which may write any name.
/-- info: "'by the end of the old one'" -/
#guard_msgs in #eval withPython do
  let d ← mkU (Dict.ofStrs [("__name__", .lit "m")])
  let (c, fr) ← codeOf ("class A:
    def __del__(self):
        global other
        other = 'by the end of the old one'
other = 1
x = A()
x = 3
") d
  discard <| bodyFrom fr c.body 0
  runPending
  reprV (← dictStr d (Nm.of "other").h "other")

/-- info: 'LeanPython.VM.Kernel.items_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms items_hold
/-- info: 'LeanPython.VM.Kernel.Model.items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.items
end ConstsTest
