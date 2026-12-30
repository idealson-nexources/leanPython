/- `KernelRemove.lean`: the shape of the code; what is registered for `list.remove`; `drop(xs, x)` on lists drawn at random, beside `firstOf` and two altered laws; items whose `==` is a function of Python and changes the list; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelRemove
set_option autoImplicit false

namespace ListRemoveTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter

private def program := "def drop(xs, x):
    xs.remove(x)
    return xs
class Eq:
    def __init__(self, n, act): self.n, self.act = n, act
    def __eq__(self, o):
        self.act()
        return self.n == o
def cases():
    out = []
    def go(xs, x):
        try: out.append((xs.remove(x), len(xs), [getattr(v, 'n', v) for v in xs]))
        except Exception as e: out.append(f'{type(e).__name__}: {e}')
    go([1, 2, 1], True)
    go([0, False, 0.0], 0.0)
    nan = float('nan')
    go([0, nan], float('nan'))
    go([1, 2, nan], nan)
    go([[1], [2], [1, 2]], [2])
    go([None, 1], 1)
    # `==` changes the list: what stands at the place goes, or nothing if there is no such place
    xs = [Eq(1, lambda: xs.insert(0, 7)), 2]
    go(xs, 1)
    ys = [Eq(1, lambda: ys.clear()), 2]
    go(ys, 1)
    zs = [Eq(1, lambda: zs.pop()), 2]
    go(zs, 1)
    def boom(): raise KeyError('boom')
    go([3, Eq(1, boom), 1], 1)
    return out
ended = []
marked = '\\ud800'
class Loud:
    def __del__(self): ended.append(len(held))
def ends():
    global held
    held = [1, Loud(), 2]
    class Any:
        def __eq__(self, o): return type(o) is Loud
    held.remove(Any())
    return ended, held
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

/-- info: "drop remove" -/
#guard_msgs in #eval withPython fun m => do
  let .func r := ← get m "drop" | return "no function"
  match (← rdFunc r).code.body with
  | .mk #[.expr (.meth _ _ (.loc 0 _ _) n #[.loc 1 _ _]), .ret (.loc 0 _ _)] _ _ => return if n.h != appendH then "drop " ++ n.s else "append"
  | _ => return "?"

-- `Facts.ListMethod` but for `fn`, which is a function (`registers` says what is put there), and `Signed removeSig 1 1`
/-- info: "[value, /] 1 1 1 tag 1 owner true" -/
#guard_msgs in #eval withPython fun _ => do
  let .cls c := listT | return "no class"
  let .bi _ k r := (← mroStr c (Nm.plain "remove").h "remove") | return "no method"
  let g := parseSig removeSig
  return s!"[{removeSig}] {g.least} {g.npos} {g.names.size} tag {k} owner {isCls listT (← rdFn r).owner}"

-- `drop_call`: lists of 0 to 6 items among integers, texts, a text with a mark; the value among these and two that are nowhere. Altered: the last item that is equal leaves; every one that is equal leaves
/-- info: "1400 calls, 994 without the item, wrong 0, altered: the last 61, each 100" -/
#guard_msgs in #eval withPython fun m => do
  let f ← get m "drop"
  let some_ : Array Value := #[.int 0, .int 1, .int (10 ^ 30), mkText "0", mkText "", ← get m "marked"]
  let all := some_ ++ #[.int (-1), mkText "no"]
  let mut (calls, out, wrong, last, each, seed) := (0, 0, 0, 0, 0, 7)
  for n in [0:7] do for _ in [0:25] do
    let mut l : Array Value := #[]
    for _ in [0:n] do
      seed := (seed * 1103515245 + 12345) % 2147483648
      l := l.push some_[seed / 65536 % some_.size]!
    for x in all do
      calls := calls + 1
      let eq (v : Value) := keyEqFast v x == some true
      if l.any fun v => (keyEqFast v x).isNone then wrong := wrong + 1
      let xs ← mkList l
      let .list r := xs | return "no list"
      let alike (a b : Array Value) := a.size == b.size && (a.zip b).all fun (u, v) => keyEqFast u v == some true
      match firstOf l x, ← hand f #[xs, x] with
      | some k, .value v =>
        let got ← rdList r
        if !(← v.is xs) || !alike got (l.eraseIdxIfInBounds k) then wrong := wrong + 1
        let back := ((Array.range n).filter fun k => eq l[k]!).back!
        if !alike got (l.eraseIdxIfInBounds back) then last := last + 1
        if !alike got (l.filter fun v => !eq v) then each := each + 1
      | none, .raised e =>
        out := out + 1
        if (← formatExc.headline e) != "ValueError: list.remove(x): x not in list" || !alike (← rdList r) l then wrong := wrong + 1
      | _, _ => wrong := wrong + 1
  return s!"{calls} calls, {out} without the item, wrong {wrong}, altered: the last {last}, each {each}"

-- What the theorems do not say, beside CPython 3.12.16
/-- info: "[(None, 2, [2, 1]), (None, 2, [False, 0.0]), 'ValueError: list.remove(x): x not in list', (None, 2, [1, 2]), (None, 2, [[1], [1, 2]]), (None, 1, [None]), (None, 2, [1, 2]), (None, 0, []), (None, 0, []), \"KeyError: 'boom'\"] ([2], [1, 2])" -/
#guard_msgs in #eval withPython fun m => do return s!"{← reprV (← call (← get m "cases") #[])} {← reprV (← call (← get m "ends") #[])}"

/-- info: 'LeanPython.VM.Kernel.does_removeFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_removeFrom
/-- info: 'LeanPython.VM.Kernel.drop_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drop_call
end ListRemoveTest
