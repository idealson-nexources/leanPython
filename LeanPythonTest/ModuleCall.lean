/- `KernelModule.lean`: a function called through its module. The shape of the code; the laws tried on every name of every module that is loaded; whole calls whose argument changes the module, beside what the theorems say, with
altered laws that an example refutes; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelModule
set_option autoImplicit false

namespace ModuleCallTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def program := "import sys, json, collections, types
other, third = types.ModuleType('other'), types.ModuleType('third')
for m, text in (other, 'rate = 3\\ndef scale(x): return x * rate\\ndef twice(x): return x * 2\\n'), (third, 'def scale(x): return -x\\n'):
    exec(text, m.__dict__)
    sys.modules[m.__name__] = m
rate = 10
first, scale = other, other.scale
def relay(x): return other.scale(x)
def step(x, act):
    global other
    if act == 1: first.scale = first.twice
    elif act == 2: del first.scale
    elif act == 3: raise KeyError(x)
    elif act == 4: other = third
    elif act == 5: first.rate = 7
    return x
def moved(x, act): return other.scale(step(x, act))
def late(x, act):
    y = step(x, act)
    return other.scale(y)
def again():
    global other
    other, first.scale, first.rate = first, scale, 3
"
private def withPython (act : U → M String) : BaseIO String := do
  hosted.set true
  hereIsMain
  config.set { argv := #[""] }
  let r ← (do
    start (← libPath)
    runSource program "t.py" none
    let some (.module d) := (← rdDict sysModules).getStr? "__main__" | return "no __main__"
    act d : M String).toBaseIO
  let r ← match r with
    | .ok s => pure s
    | .error e => match ← (formatExc.headline e).toBaseIO with | .ok m => pure m | .error _ => pure "exception"
  discard <| finish.toBaseIO
  return r

/-- info: "relay" -/
#guard_msgs in #eval withPython fun m => do
  let .func r ← getattr (.module m) "relay" | return "no function"
  return if (← rdFunc r).code.body matches .mk #[.ret (.meth _ _ (.glob _ _) _ #[.loc 0 _ _])] _ _ then "relay" else "?"

-- `Offers` and `fetch_module`, for every name of every module that is loaded: the search in C gives what the dict holds, and `getattr` the very object; the first look in C (`ownStr`) leaves a module to `fetch`. `asked`: the names that
-- the theorem leaves out, `None` most often. To let go of a module that `sys.modules` holds gives no alert, and leaves the module as it was.
/-- info: "wrong 0, some names true, some asked true" -/
#guard_msgs in #eval withPython fun _ => do
  let mut (names, wrong, asked) := (0, 0, 0)
  for v in (← rdDict sysModules).vals do
    let .module d := v | continue
    let e ← rdDict d
    let size := e.live
    for (k, x) in pairs e do
      let some s := k.text? | continue
      let n := Nm.of s
      if !(atOnce x) || ownName n then asked := asked + 1; continue
      names := names + 1
      if !(← (← dictStr d n.h n.s).is x) || !(← (← fetch (.module d) n).is x) || !((← ownStr (.module d) n.h n.s) matches .unbound) then wrong := wrong + 1
    letGo (Value.module d)
    if (← attending) || (← rdDict d).live != size then wrong := wrong + 1
  return s!"wrong {wrong}, some names {decide (1000 < names)}, some asked {decide (0 < asked)}"

-- Whole calls. `moved`: what the argument does to the module comes too late for the function, and in time for the names that the function reads. Altered: the function is found after the arguments (`late` is the program that does
-- so); the function reads the names of its caller, where `rate` is 10.
/-- info: "360 calls, wrong 0, 60 errors; altered: found after 178, names of the caller 295" -/
#guard_msgs in #eval withPython fun m => do
  let (moved, late, again) := (← getattr (.module m) "moved", ← getattr (.module m) "late", ← getattr (.module m) "again")
  let said (f : Value) (x : Int) (act : Nat) : M String := do
    let r ← try reprV (← call f #[.int x, .int act]) catch e => formatExc.headline e
    discard <| call again #[]
    return r
  let mut (calls, wrong, errors, after_, caller) := (0, 0, 0, 0, 0)
  for j in [0:60] do
    let x : Int := ((j : Int) - 30) * (if j % 3 == 0 then 2 ^ 70 else 1)
    for act in [0:6] do
      calls := calls + 1
      let want := if act == 3 then s!"KeyError: {x}" else toString (x * if act == 5 then 7 else 3)
      let got ← said moved x act
      if got != want then wrong := wrong + 1
      if act == 3 then errors := errors + 1
      if got != (← said late x act) then after_ := after_ + 1
      if act != 3 && got != toString (x * 10) then caller := caller + 1
  return s!"{calls} calls, wrong {wrong}, {errors} errors; altered: found after {after_}, names of the caller {caller}"

/-- info: 'LeanPython.VM.Kernel.module_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_reaches
/-- info: 'LeanPython.VM.Kernel.raised_module_arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raised_module_arg
/-- info: 'LeanPython.VM.Kernel.does_module_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_module_attr
/-- info: 'LeanPython.VM.Kernel.relay_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms relay_call
/-- info: 'LeanPython.VM.Kernel.Model.mods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.mods
end ModuleCallTest
