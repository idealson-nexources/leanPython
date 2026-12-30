/- `KernelBind.lean`: the shape of the code; `methStr` on instances of eleven kinds, for names drawn at random, beside its law and an altered one; the call by both ways; what the theorems do not say, beside CPython; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelBind
set_option autoImplicit false

namespace BindTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter

private def program := "class C:
    def m(self): return 1
def use(x): return x.m()
def make(n, kind):
    def f(self): return 1
    names, key = {n: f}, hash(n)
    if kind == 'class key': names[key] = 5
    if kind == 'class key first': names = {key: 5, n: f}
    if kind == 'hook': names['__getattribute__'] = object.__getattribute__
    c = type('T', (), names)
    if kind == 'base': c = type('S', (c,), {})
    if kind == 'base key': c = type('S', (c,), {key: 5})
    if kind == 'far key': c = type('S', (type('R', (c,), {key: 5}),), {})
    x = c()
    x.other = 3
    if kind == 'own': x.__dict__[n] = lambda: 2
    if kind == 'key': x.__dict__[key] = 5
    if kind == 'both': x.__dict__[key] = 5; x.__dict__[n] = lambda: 2
    if kind == 'given': x.__dict__ = {'other': 3}
    names = {}
    exec(f'def use(x): return x.{n}()', names)
    return x, f, names['use']
def cases():
    out = []
    class D:
        def m(self, *a): return 'class', a
    x = D()
    # the function is found before the arguments are evaluated
    out.append(x.m(setattr(x, 'm', lambda *a: ('own', a))))
    out.append(x.m(1))
    del x.m
    out.append(x.m(setattr(D, 'm', lambda self, *a: ('new', a))))
    out.append(x.m())
    x.m = 3
    for f in (lambda: x.m(1 / 0), lambda: x.m(1), lambda: C().n(), lambda: C().m(1)):
        try: out.append(f())
        except Exception as e: out.append(f'{type(e).__name__}: {e}')
    class Loud:
        def __del__(self): out.append('end')
        def m(self): out.append('in'); return 'out'
    out.append(Loud().m())
    y = Loud(); y.__dict__[hash('m')] = 5
    def pop(l): return l.pop()
    l = [y]; del y
    out.append(pop(l).m())
    return out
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
private def get (d : U) (n : String) : M Value := getattr (.module d) n

/-- info: "use m, m says 1" -/
#guard_msgs in #eval withPython fun m => do
  let .func f ← get m "use" | return "no function"
  let .cls c ← get m "C" | return "no class"
  let .func g := (← mroStr c (Nm.plain "m").h "m") | return "no method"
  match (← rdFunc f).code.body, (← rdFunc g).code.body with
  | .mk #[.ret (.meth _ _ (.loc 0 _ _) n #[])] _ _, .mk #[.ret (.const (.int v))] _ _ => return s!"use {n.s}, m says {v}"
  | _, _ => return "?"

-- `Any.Binds.found`, and `use_call`. The hypotheses are read first: `ClassFacts.Simple`, `has`, and `look … = none`. For each kind: how often they hold, how often `methStr` gives the function and nothing; then the answers of the call.
-- An integer that came into the dict of the class after the name is not met (`class key`), one that came before is.
-- Altered: `methStr` always gives the function where they hold; the call gives 1 whatever the instance has.
/--
info: plain: holds 40 of 40, function 40, nothing 0, calls [1]
base: holds 40 of 40, function 40, nothing 0, calls [1]
key: holds 40 of 40, function 0, nothing 40, calls [1]
class key: holds 40 of 40, function 40, nothing 0, calls [1]
class key first: holds 40 of 40, function 0, nothing 40, calls [1]
base key: holds 40 of 40, function 0, nothing 40, calls [1]
far key: holds 40 of 40, function 0, nothing 40, calls [1]
given: holds 40 of 40, function 0, nothing 40, calls [1]
own: holds 0 of 40, function 0, nothing 40, calls [2]
both: holds 0 of 40, function 0, nothing 40, calls [2]
hook: holds 0 of 40, function 0, nothing 40, calls [1]
wrong 0; altered: always the function 200, always 1 80
-/
#guard_msgs in #eval show IO Unit from do
  IO.println (← withPython fun m => do
    let make ← get m "make"
    let mut (text, wrong, always, one) := ("", 0, 0, 0)
    for kind in ["plain", "base", "key", "class key", "class key first", "base key", "far key", "given", "own", "both", "hook"] do
      let mut (holds, func, nothing, says) := (0, 0, 0, ([] : List String))
      -- names whose hash is that of an integer
      let names := (List.range 1000).filterMap fun j => let n := Nm.of s!"n{j}"; if hashOf (.int n.h.toInt64.toInt) == n.h && n.h == hashOf (key n) then some n else none
      for n in names.take 40 do
        let .tuple #[x, f, use] ← call make #[key n, mkText kind] | return "no tuple"
        let .obj (.cls c) d _ := x | return "no instance"
        let k := (← clsKind c)
        let simple := !(k &&& 1 == 1) && !(k &&& 2 == 0) && !(k &&& 4 != 0) && k &&& 8 == 0
        let free := (← rdDict d).keys.all fun k => !(match k with | .str s => s == n.s | _ => false)
        let same ← (← mroStr c n.h n.s).is f
        let there := simple && free && same
        if there then holds := holds + 1
        let v ← methStr x n.h n.s
        if ← v.is f then func := func + 1
        else if v matches .unbound then
          nothing := nothing + 1
          if there then always := always + 1
        else wrong := wrong + 1
        let r ← reprV (← call use #[x])
        if there && r != "1" then wrong := wrong + 1
        if r != "1" then one := one + 1
        if !says.contains r then says := says ++ [r]
      text := text ++ s!"{kind}: holds {holds} of 40, function {func}, nothing {nothing}, calls {says}\n"
    return text ++ s!"wrong {wrong}; altered: always the function {always}, always 1 {one}")

-- What the theorems do not say, beside CPython 3.12.16
/--
info: "[('class', (None,)), ('own', (1,)), ('class', (None,)), ('new', ()), 'ZeroDivisionError: division by zero', \"TypeError: 'int' object is not callable\", \"AttributeError: 'C' object has no attribute 'n'\", 'TypeError: C.m() takes 1 positional argument but 2 were given', 'in', 'end', 'out', 'in', 'end', 'out']"
-/
#guard_msgs in #eval withPython fun m => do return s!"{← reprV (← call (← get m "cases") #[])}"

/-- info: 'LeanPython.VM.Kernel.method_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms method_from
/-- info: 'LeanPython.VM.Kernel.method_comes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms method_comes
/-- info: 'LeanPython.VM.Kernel.use_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms use_call
/-- info: 'LeanPython.VM.Kernel.Model.use_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.use_world
end BindTest
