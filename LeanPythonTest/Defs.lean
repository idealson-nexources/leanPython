/- `KernelDef.lean`: the import of a module of `def`s. The blocks that the compiler makes are those of the theorem; the laws of `Loads` tried at each statement of such an import; what `module_ends` says is left, compared with
what is there; a module that `Topmost` leaves out; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelDef
set_option autoImplicit false

namespace DefsTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def text := "def one(x): return x
def two(x, y=2, z='t'): return one(x) + y
def three(xs):
    def inner(): return xs
    return inner
def four(a, *, k=None): return a
def five(a: int, b: 'list[int]' = None) -> str: return b
def six(a: 'int', b: 'list[int]' = None) -> 'str': return b
"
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
/-- The `def` of a statement, if it is one of which the theorem speaks; else, why not. -/
private def header : S → Except String Header
  | .assign #[.name n] (.fn code ds kw note) =>
    let vs := ds.map fun | .const v => some v | _ => none
    if vs.any (·.isNone) then .error "a default" else if kw.any (·.isSome) then .error "by name" else if code.info.useNs then .error "in a class" else if !code.info.caps.isEmpty then .error "captured"
    else if n.h != hashOf (key n) then .error "hash" else
    let ok (an : Value) := Except.ok { name := n, code, vs := vs.map (·.getD .none), kw, note, an }
    match note with
    | none => ok .none
    | some (.annDict xs) => match xs.mapM fun | (n, .const v) => some #[mkText n, v] | _ => none with | some ys => ok (.tuple ys.flatten) | none => .error "an annotation"
    | some _ => .error "an annotation"
  | _ => .error "no def"
/-- The dict of a new module; `own`: with the built-in names of the frame under `__builtins__`. -/
private def fresh (own := false) : M U := do
  let d ← mkU (Dict.empty.setStr "__name__" (.lit "m"))
  if own then putStr d builtinsNm (.dict builtinsD)
  return d
private def codeOf (s : String) (d : U) : M (Code × Frame) := do
  let code ← parseCode s "m.py" .exec { file := "m.py" }
  return (code, { locals := ← mkCell #[], globals := d, ns := none, code, builtins := builtinsD })

/-- info: "one, two, three, by name, an annotation, six" -/
#guard_msgs in #eval withPython do
  let (c, _) ← codeOf text (← fresh)
  let .mk ss _ _ := c.body
  return ", ".intercalate (ss.toList.map fun s => match header s with | .ok d => d.name.s | .error e => e)

-- Each statement: before it nobody disturbs, and `__builtins__` is what the frame has; the cell that it makes is none of those before; behind it every function made so far holds what `Header.data` says, but for its code, which
-- has no equality here and is compared by its object and its name; each name finds the very function, and the names that are not written yet find nothing.
private def usable := (text.splitOn "def four")[0]! ++ "def six" ++ (text.splitOn "def six")[1]!
private def statements (own : Bool) : M String := do
  let d ← fresh own
  let (c, fr) ← codeOf usable d
  let .mk ss _ _ := c.body
  let mut (made, wrong) : Array (Header × U) × Nat := (#[], 0)
  let all := ss.filterMap fun s => match header s with | .ok d => some d | .error _ => none
  if fr.nsObj matches .unbound then pure () else wrong := wrong + 1
  if all.size != ss.size then return "a statement that the theorem does not speak of"
  for (st, me) in ss.zip all do
    if ← attending then wrong := wrong + 1
    if (← funcWatch.get).isSome || (← Compile.observing.get) != 0 then wrong := wrong + 1
    if (← match ← dictStr d builtinsNm.h builtinsNm.s with | .unbound => pure own | .dict b => pure (b.addr != fr.builtins.addr) | _ => pure true) || (← builtinsIn fr).addr != fr.builtins.addr then wrong := wrong + 1
    if !((← execB fr st) matches .next) then wrong := wrong + 1
    let .func r ← dictStr d me.name.h me.name.s | wrong := wrong + 1
    if made.any (·.2.addr == r.addr) then wrong := wrong + 1
    made := made.push (me, r)
    -- the steps that must leave what is told as it is, each once, before all is looked at again
    setPos 1
    discard <| mkU Dict.empty
    discard <| Compile.observing.get
    for h : j in [0:all.size] do
      let v ← dictStr d all[j].name.h all[j].name.s
      match made[j]? with
      | none => if !(v matches .unbound) then wrong := wrong + 1
      | some (h, u) =>
        if !(← v.is (.func u)) then wrong := wrong + 1
        let x ← rdFunc u
        let y := h.data fr x.attrs
        let same (a b : Array Value) : M Bool := do return a.size == b.size && (← (a.zip b).allM fun (p, q) => return ← p.is q)
        if x.name != y.name || x.qual != y.qual || x.globals.addr != d.addr || x.builtins.addr != y.builtins.addr || x.ns.isSome || !x.caps.isEmpty || !(← same x.defaults y.defaults) || !(x.kwDefaults matches .none) ||
          (← reprV x.ann) != (← reprV y.ann) || !(← x.code.self.is y.code.self) || (← rdDict x.attrs).live != 0 then wrong := wrong + 1
  return s!"{made.size} functions, wrong {wrong}"
/-- info: "4 functions, wrong 0; 4 functions, wrong 0" -/
#guard_msgs in #eval withPython do return s!"{← statements false}; {← statements true}"

-- The whole block, by `bodyFrom`: `None`, and the names are there. With the name `__builtins__` in the module, whose dict is another one, the functions have other built-in names than the frame: `Topmost.same` leaves it out.
/-- info: "None, 4 names; other built-in names: true" -/
#guard_msgs in #eval withPython do
  let d ← fresh
  let s := usable
  let (c, fr) ← codeOf s d
  let v ← bodyFrom fr c.body 0
  let e ← fresh
  putStr e builtinsNm (.dict (← fresh))
  let (c', fr') ← codeOf s e
  discard <| bodyFrom fr' c'.body 0
  let .func r ← dictStr e (Nm.of "one").h "one" | return "?"
  return s!"{← reprV v}, {(← rdDict d).live - 1} names; other built-in names: {(← rdFunc r).builtins.addr != fr'.builtins.addr}"

/-- info: 'LeanPython.VM.Kernel.module_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_holds
/-- info: 'LeanPython.VM.Kernel.loaded_finds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loaded_finds
/-- info: 'LeanPython.VM.Kernel.Model.loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.loads
end DefsTest
