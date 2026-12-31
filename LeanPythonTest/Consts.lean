/- `KernelConst.lean`: the import of a module that has constants and a docstring beside its `def`s. What the compiler makes is what `Item` speaks of; the law `const_` tried at each statement; what is left out; the axioms. -/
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
"
/-- What `Item` says of a statement: the name and the constant; `none` for a `def`, whose own test is `Notes.lean`. -/
private def item : S → Except String (Option (Nm × Option Value))
  | .assign #[.name n] (.const v) => if n.h != hashOf (key n) then .error "hash" else if light v && !(v matches .unbound) then .ok (some (n, some v)) else .error "not light"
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

/-- info: "__doc__ 'Said of the module.', pass, one(), limit 3, nothing None, yes True, part 1.5, far -40, big 8462480737302404222943232, name 'é b', odd '\\ud800', two(), last ''" -/
#guard_msgs in #eval withPython (items text)
-- Left out: a tuple, bytes, a complex number, two names, a value that is computed, an annotation on the name, a docstring that is formatted.
/-- info: "not light, not light, not light, another assignment, another assignment" -/
#guard_msgs in #eval withPython (items "a = (1, 2)
b = b'x'
c = 2j
d = e = 1
f = len('abc')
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
/-- info: "10 constants, 1 over a value, wrong 0" -/
#guard_msgs in #eval withPython (statements text)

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
/-- info: 'LeanPython.VM.Kernel.Model.consts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.consts
end ConstsTest
