/- The theorems of `KernelRuntime.lean`, `KernelGround.lean` and `KernelHost.lean`: what `Module` says of the reference program, read in the interpreter; what the laws of `Any.Runtime` say of frames, of the depth and of new cells, tried;
then the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelHost
set_option autoImplicit false

namespace RuntimeTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter

-- the program
private def program := "def weighted(xs: list[int]) -> int:
    i, acc = 0, 0
    while i < len(xs):
        acc += (i + 1) * xs[i]
        i += 1
    return acc
class Gate:
    def __init__(self, cell, fail):
        self.cell, self.fail, self.calls = cell, fail, 0
        self.seen = None
    @property
    def value(self):
        self.calls += 1
        self.seen = len(self.cell)
        self.cell.append(7)
        if self.fail:
            raise ValueError('after callback')
        return self.cell
def mixed(xs, d, gate):
    total = weighted(xs)
    d['a'].append(total)
    y = gate.value
    return len(d['b']), y is d['b']
def run(shared, fail):
    a = [1]
    b = a if shared else [1]
    gate = Gate(a, fail)
    raised = False
    try:
        out = mixed([2, -1, 4], {'a': a, 'b': b}, gate)
    except ValueError:
        raised = True
        out = None
    return out, raised, a, b
"
private def withPython (act : U → M String) (program : String := program) : BaseIO String := do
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


-- `Stands`: a function, its code object and `len` are themselves; and the function made again by the same `def` is another one, with the same code object
/-- info: "[(mixed, (true, (true, true))), (weighted, (true, (true, true)))], len true, again false true" -/
#guard_msgs in #eval withPython (program := program ++ "made = []\nfor k in range(2):\n    def f():\n        return 1\n    made.append(f)\nlength = len\n") fun m => do
  let mut told := []
  for n in ["mixed", "weighted"] do
    let .func r ← get m n | return "no function"
    let code := (← rdFunc r).code.self
    told := told ++ [(n, ← (Value.func r).is (.func r), code matches .obj .., ← code.is (← rdFunc r).code.self)]
  let l ← get m "length"
  let .list made ← get m "made" | return "no list"
  let #[.func f, .func g] ← rdList made | return "no pair"
  return s!"{told}, len {← l.is l}, again {← (Value.func f).is (.func g)} {← (← rdFunc f).code.self.is (← rdFunc g).code.self}"

-- `ends`: a list that a dict alone holds, one that a name holds too, a dict, a tuple of these, are let go of by the writes `d[k] = 0` and `del d[k]`, while an instance with `__del__` lives, so that `letEnd`
-- looks into what goes: no code runs, no alert is given, and what the names hold is as it was. The instance itself is not `Quiet`: when `d` lets it go, the alert is given.
/-- info: "one false, two false, dict false, tuple false, del false; kept [1, 2] {'k': [3]} {'one': 0, 'two': 0, 'dict': 0, 'tuple': 0}, loud true" -/
#guard_msgs in #eval withPython (program := "class D:\n    def __del__(self): pass\nxs = [1, 2]\nys = {'k': [3]}\nd = {'one': [4, [5]], 'two': xs, 'dict': {'a': [6]}, 'tuple': (xs, ys, [7]), 'del': [xs, [8]], 'loud': D()}\n") fun m => do
  let .dict d ← get m "d" | return "no dict"
  let mut seen := []
  for n in ["one", "two", "dict", "tuple"] do
    setitem (.dict d) (mkText n) (.int 0)
    seen := seen ++ [s!"{n} {← attending}"]
  delitem (.dict d) (mkText "del")
  seen := seen ++ [s!"del {← attending}"]
  let xs ← reprV (← get m "xs")
  let ys ← reprV (← get m "ys")
  delitem (.dict d) (mkText "loud")
  return s!"{", ".intercalate seen}; kept {xs} {ys} {← reprV (.dict d)}, loud {← attending}"

-- `own`, `NoSlot`: the first look of `o.s` finds what the slot `s` holds, and no pair of the dict shows it; so the law asks that what the class has by the name is no descriptor of a slot. By another name the first look finds
-- what the dict has, then nothing. `ordinary`: the record of `C` counts slots, that of a class of its own names does not. `bare`: what `o` holds in its slot stands in the cell that is its dict; an instance that was given
-- the `__dict__` of another has its pairs elsewhere, and the other has them still
/-- info: "s: own 7, dict nothing, slot true; n: own 5, dict 5, slot false; z: own nothing, dict nothing, slot false; slots 1 0; in the cell #[7]; given true false" -/
#guard_msgs in #eval withPython (program := "class C:\n    __slots__ = ('s', '__dict__')\nclass P: pass\no = C()\no.s = 7\no.n = 5\na, b = P(), P()\na.x = 1\nb.__dict__ = a.__dict__\n") fun m => do
  let o ← get m "o"
  let .obj (.cls c) d _ := o | return "no instance"
  let .obj (.cls p) a _ ← get m "a" | return "no instance"
  let .obj _ b _ ← get m "b" | return "no instance"
  let show_ (v : Value) : M String := do if v matches .unbound then return "nothing" else reprV v
  let look (n : Nm) : M String := do
    return s!"{n.s}: own {← show_ (← ownStr o n.h n.s)}, dict {← show_ (← dictStr d n.h n.s)}, slot {((← lookupMro (.cls c) n.s).getD .unbound) matches .desc ..}"
  return s!"{← look "s"}; {← look "n"}; {← look "z"}; slots {(← rdCls c).nslots} {(← rdCls p).nslots}; in the cell {← (← rdDict d).slots.mapM reprV}; given {(← rdDict b).fwd.isSome} {(← rdDict a).fwd.isSome}"

-- `raise_`, `args_`: the `KeyError` of `d[k]` is another one each time, with the key alone for argument, and no attribute of its own; `SystemExit`, made in the same way, has one (`excInitFields`)
/-- info: "KeyError #['k'] 0 true, KeyError #['k'] 0 true, same false; d {'a': [1]}; SystemExit 1" -/
#guard_msgs in #eval withPython (program := "d = {'a': [1]}\n") fun m => do
  let d ← get m "d"
  let one : M Value := do try getitem d (mkText "k") catch e => return e
  let show_ (e : Value) : M String := do
    let .obj (.cls c) _ (.exc x) := e | return "no exception"
    return s!"{(← rdCls c).name} {← (← excArgs e).mapM reprV} {(← rdExc x).fields.live} {match excT "KeyError" with | .cls k => k.raw == c.raw | _ => false}"
  let a ← one
  let b ← one
  let .obj _ _ (.exc x) ← mkExc (excT "SystemExit") #[.int 3] | return "no exit"
  return s!"{← show_ a}, {← show_ b}, same {← a.is b}; d {← reprV d}; SystemExit {(← rdExc x).fields.live}"

-- `puts`, `lost`, `spot`, `class_`: what they say of an instance, asked of the primitives themselves; then the operations that rest on them. `share` where the two arguments are one object, then two: the same list goes to both. An attribute
-- written over ends where nothing else holds it and stays where something does, no code runs, no alert is given, though an instance with `__del__` lives; a name keeps its place, one taken out and written again goes last. The two `AttributeError`s have one
-- text; only that of the read has `name` and `obj`. `class_` speaks of four `Bool`s of the record, `told_seek` rests on the last two: a class with `__getattr__` (`G`) has the last one, so it is not `Simple`, and there `getattr?` finds what the program answers (`seek`).
/-- info: "spots ([0, 1], true), record (true, false, false, false, Box; false, true), lost true, seek (none, (some 5)); one 4 true, two 7 true; ['items', 'size'] {'items': 0, 'size': 3} [1, 2, 9] false; again ['size', 'items'] [4]; read 'Box' object has no attribute 'z' 2, delete 'Box' object has no attribute 'z' 0, new true; {'size': 3, 'items': [4]}" -/
#guard_msgs in #eval withPython (program := "class D:\n    def __del__(self): pass\nkeep = D()\nclass Box:\n    def __init__(self, items, size):\n        self.items = items\n        self.size = size\nclass G(Box):\n    def __getattr__(self, n): return 5\ndef share(a, b, x):\n    a.items = b.items\n    a.items.append(x)\n    a.size = len(b.items)\n    return b.size\nxs = [1, 2]\nbox, other, last, g = Box([1, 2, 3], 7), Box([0], 5), Box(xs, 7), G([], 0)\n") fun m => do
  let box ← get m "box"
  let .obj (.cls c) d _ := box | return "no instance"
  let g ← get m "g"
  let spot (n : Nm) : M USize := (privately LeanPython.VM.strAtPrim) d n.h n.s
  let cd ← rdCls c
  let .obj (.cls gc) _ _ := g | return "no instance"
  let gd ← rdCls gc
  let spots := s!"spots ({[(← spot "items").toNat, (← spot "size").toNat]}, {(← spot "z") == Dict.nowhere})"
  let lost := (← dictStr d (Nm.of "z").h "z") matches .unbound
  let seek := s!"({← (← getattr? box "z").mapM reprV}, {← (← getattr? g "z").mapM reprV})"
  let share ← get m "share"
  let items (o : Value) : M Value := getattr o "items"
  let one ← call share #[box, box, .int 4]
  let same ← (← items box).is (← items box)
  let other ← get m "other"
  let last ← get m "last"
  let two ← call share #[other, last, .int 9]
  let both ← (← items other).is (← items last)
  let names (o : Value) : M String := do
    let .obj _ d _ := o | return ""
    reprV (.list (← mkU (← rdDict d).keys))
  -- the list goes with one instance only, then its last place
  store other "items" (.int 0)
  let seen := s!"{← names other} {← reprV (.dict (match other with | .obj _ d _ => d | _ => d))} {← reprV (← get m "xs")} {← attending}"
  store box "items" .none
  delattr box "items"
  store box "items" (.list (← mkU #[Value.int 4]))
  store box "size" (.int 3)
  let again := s!"{← names box} {← reprV (← items box)}"
  let caught (x : M Unit) : M Value := do try x; return .none catch e => return e
  let r ← caught (discard <| fetch box "z")
  let r' ← caught (delattr box "z")
  let text (e : Value) : M String := do
    let .obj _ _ (.exc x) := e | return "no exception"
    let said ← (← excArgs e).mapM strV
    return s!"{said[0]!} {(← rdExc x).fields.live}"
  return s!"{spots}, record ({cd.hasDict}, {cd.hasSetattr}, {cd.hasGetattribute}, {cd.hasGetattr}, {shownName cd}; {gd.hasGetattribute}, {gd.hasGetattr}), lost {lost}, seek {seek}; one {← reprV one} {same}, two {← reprV two} {both}; {seen}; again {again}; read {← text r}, delete {← text r'}, new {!(← r.is r')}; {← reprV (.dict d)}"

-- `class_`: the four bits of `clsKind`, read in C, are the four `Bool`s of the record, for every class that there is after some imports: slots, exceptions, several bases, a method given or taken away once the class and its subclass are made, `__bases__` changed.
/-- info: "wrong 0, bits seen [true, true, true, true], not on all [true, true, true, true]" -/
#guard_msgs in #eval withPython (program := "import enum, typing, dataclasses, threading, collections
class A: pass
class S: __slots__ = ('x',)
class G(A):
    def __getattr__(s, n): return 1
class T(A):
    def __getattribute__(s, n): return 1
class W(A):
    def __setattr__(s, n, v): pass
class All(G, T, W, Exception): pass
class Late(A): pass
class Under(Late): pass
Late.__getattr__ = lambda s, n: 1
class Gone(A): __getattr__ = lambda s, n: 1
del Gone.__getattr__
class E(Exception): pass
E.__getattribute__ = lambda s, n: 1
class R(A): pass
R.__bases__ = (T,)
seen = []; todo = [object]
while todo:
    c = todo.pop()
    if c not in seen: seen.append(c); todo += type.__subclasses__(c)
") fun m => do
  let .list l ← get m "seen" | return "no list"
  let mut (wrong, on, off) := (0, [false, false, false, false], [false, false, false, false])
  for v in (← rdList l) do
    let .cls r := v | return "no class"
    let k ← clsKind r
    let e ← rdCls r
    let has := [e.hasDict, e.hasSetattr, e.hasGetattribute, e.hasGetattr]
    if has != [!(k &&& 2 == 0), k &&& 4 != 0, k &&& 1 == 1, !(k &&& 8 == 0)] then wrong := wrong + 1
    on := on.zipWith (· || ·) has
    off := off.zipWith (fun a b => a || !b) has
  return s!"wrong {wrong}, bits seen {on}, not on all {off}"

-- **Where a key of the instance's dict is an integer that has the hash of the name, C gives up**: `find` (`.dummy`), `puts`, `none_`, `spot` (`Dict.unsure`), for a name that is there and for one that is not; `own` finds nothing. The hash of the texts
-- is one of integers for these names (`hashOf`). The search made again in Lean is right: read, write, `del`, `AttributeError`, and an attribute that is new; the integers stay as they were, and `eqHook` holds `eqv` (`asks`: seen by what it says of two values).
/-- info: "gives up: there true true true own true, absent true true true; reads 7, writes 8, new 9, deletes [111, 112, 'n', 'z'] then [111, 112, 'z'], again false, raises 'Box' object has no attribute 'n' twice; integers 111 and 112; asks true false" -/
#guard_msgs in #eval withPython (program := "class Box:\n    pass\nbox = Box()\n") fun m => do
  let box ← get m "box"
  let .obj _ d _ := box | return "no instance"
  -- names whose hash is that of an integer
  let named (s : String) : Option (Nm × Int) := let n := Nm.of s; let i := n.h.toInt64.toInt; if hashOf (.int i) == n.h && n.h == hashOf (key n) then some (n, i) else none
  let some (n, i) := (List.range 1000).findSome? fun j => named s!"n{j}" | return "no name"
  let some (z, j) := (List.range 1000).findSome? fun j => named s!"z{j}" | return "no name"
  setitem (.dict d) (.int i) (.int 111)
  setitem (.dict d) (.int j) (.int 112)
  let up (n : Nm) : M String := do
    let e ← rdDict d
    let find := (← dictStr d n.h n.s) matches .dummy
    let spot := (← (privately LeanPython.VM.strAtPrim) d n.h n.s) == Dict.unsure
    let put := (← (privately LeanPython.VM.putAt) d n.h n.s (.int 5)) == Dict.unsure
    return s!"{find} {spot} {put && (← rdDict d).vals.size == e.vals.size}"
  let absent ← up z
  setitem (.dict d) (key n) (.int 7)
  let there ← up n
  let own := (← ownStr box n.h n.s) matches .unbound
  let read ← reprV (← fetch box n)
  store box n (.int 8)
  let wrote ← reprV (← getitem (.dict d) (key n))
  store box z (.int 9)
  let new ← reprV (← fetch box z)
  let names : M String := do
    let l ← (← rdDict d).keys.mapM fun k => do if k matches .int _ then reprV (← getitem (.dict d) k) else return s!"'{(← strV k).take 1}'"
    return s!"{l.toList}"
  let before ← names
  delattr box n
  let after ← names
  let again ← dropStr d n
  let caught (x : M Unit) : M String := do try x; return "nothing" catch e => return (← strV e).replace n.s "n"
  let r ← caught (discard <| fetch box n)
  let r' ← caught (delattr box n)
  let eq ← eqHook.get
  return s!"gives up: there {there} own {own}, absent {absent}; reads {read}, writes {wrote}, new {new}, deletes {before} then {after}, again {again}, raises {if r == r' then r ++ " twice" else r ++ ", " ++ r'}; \
    integers {← reprV (← getitem (.dict d) (.int i))} and {← reprV (← getitem (.dict d) (.int j))}; asks {← eq (key n) (key n)} {← eq (.int i) (key n)}"

-- `hosting`: a program in Lean in the frame of `f`. Python code that it calls sees that frame, its variables and the one that called it; the variables end with it, before the caller goes on (`y` first: `f_locals`, which was read, holds `x` too); an exception
-- has the frame in its traceback; the depth is one more, and is back after. An argument that the program in Lean holds too ends in its turn, first: the program has left its cell. `hosted`: the frame has the code object of `f`, and as many variables, whatever its block is
/-- info: "look: (f, ['x'], main), then 7, ended ['y', 'x'], depth 1; raises ValueError f look, ended []; depth back true; held by the program ['a', 'b']" -/
#guard_msgs in #eval withPython (program := "import sys\nout = []\nclass D:\n    def __init__(self, n): self.n = n\n    def __del__(self): out.append(self.n)\ndef f(x):\n    y = 1\n    return x\ndef look(bad):\n    g = sys._getframe(1)\n    if bad: raise ValueError('f')\n    return f'({g.f_code.co_name}, {sorted(g.f_locals)}, {g.f_back.f_code.co_name[1:-1] if g.f_back else \"main\"})'\ndef names(e):\n    t, l = e.__traceback__, []\n    while t: l.append(t.tb_frame.f_code.co_name); t = t.tb_next\n    return ' '.join(l)\n") fun m => do
  let .func f ← get m "f" | return "no function"
  let look ← get m "look"
  let d0 ← depth.get
  let mut seen := ""
  let make (n : String) : M Value := do call (← get m "D") #[mkText n]
  let shown ← mkCell ""
  let deep ← mkCell 0
  let v ← hosting f #[← make "x"] "g" 0 0 fun fr => do
    shown.set (← strV (← call look #[.bool false]))
    deep.set ((← depth.get) - d0)
    setLoc fr 1 (← make "y")
    return .int 7
  seen := s!"look: {← shown.get}, then {← reprV v}, ended {← reprV (← get m "out")}, depth {← deep.get}"
  let .list out ← get m "out" | return "no list"
  (out.ref (Array Value)).set #[]
  let e ← try hosting f #[.int 1] "g" 0 0 (fun _ => call look #[.bool true]) catch e => pure e
  let back := (← depth.get) == d0
  let names ← strV (← call (← get m "names") #[e])
  let ended ← reprV (← get m "out")
  let a ← make "a"
  discard <| hosting f #[a] "g" 0 0 fun fr => do
    if ← a.is look then raise "ValueError" ""
    setLoc fr 1 (← make "b")
    return .none
  return s!"{seen}; raises {← match e with | .obj (.cls c) .. => (·.name) <$> (rdCls c : M ClassData) | _ => pure "nothing"} {names}, ended {ended}; depth back {back}; held by the program {← reprV (← get m "out")}"

-- `Module`: the five functions are of positional parameters only (`Usual`), with these numbers of parameters and variables, and see the same globals and built-in names; a name of theirs is
-- found where `Finds` says; the class has a property at `value` and nothing at the names of the attributes
/-- info: "run 2 7, mixed 3 5, weighted 1 3, __init__ 3 3, getter 1 1; ValueError True, len True, True" -/
#guard_msgs in #eval withPython fun m => do
  let g ← get m "Gate"
  let some (.obj _ _ (.prop pr)) ← lookupMro g "value" | return "no property"
  let some init_ ← lookupMro g "__init__" | return "no __init__"
  let mut told : List String := []
  let mut builtins : List USize := []
  for (n, f) in [("run", ← get m "run"), ("mixed", ← get m "mixed"), ("weighted", ← get m "weighted"), ("__init__", init_), ("getter", (← (pr.ref PropData).get).get)] do
    let .func r := f | return s!"{n} is no function"
    let fd ← rdFunc r
    let i := fd.code.info
    if !(i.simple && i.kind == .plain && !i.useNs && !i.coded && !i.tracer) then return s!"{n} is not usual"
    if fd.globals.addr != m.addr then return s!"{n} has other globals"
    builtins := fd.builtins.addr :: builtins
    told := told ++ [s!"{n} {i.npos} {i.slotNames.size}"]
  if builtins.eraseDups.length != 1 then return "other built-in names"
  let .func r ← get m "run" | return "no function"
  let bu := (← rdFunc r).builtins
  let named (n : Nm) (p : Value → M Bool) : M String := do
    let some v := (← rdDict bu).getStr? n | return "no"
    return if !((← rdDict m).getStr? n).isSome && (← p v) then "True" else "False"
  let mut free := true
  for n in ["calls", "seen", "cell", "fail"] do if (← lookupMro g n).isSome then free := false
  -- `Module.tame`: its instances have no finalizer
  if let .cls c := g then if (← rdCls c).hasDel then free := false
  return s!"{", ".intercalate told}; ValueError {← named "ValueError" fun v => pure (v matches .cls _)}, len {← named "len" fun v => do
    let .bi _ 0 r := v | return false
    return (← rdFn r).one.isSome}, {if free then "True" else "False"}"

-- the laws of frames and of the depth: a frame that is opened has the code, the globals and the variables told, whatever number of frames live, and writing in one leaves the others;
-- after a call, by a value or by an exception, the depth is what it was
/-- info: "wrong 0" -/
#guard_msgs in #eval withPython fun m => do
  let .func r ← get m "weighted" | return "no function"
  let fd ← rdFunc r
  let mut wrong := 0
  let mut frames : Array Frame := #[]
  for k in [0:200] do
    if !(← usualCall r #[.int k] #[] tracing.ref Mon.watching.ref) then wrong := wrong + 1
    let fr ← openFrame r #[.int k] curFrame.ref curPos.ref
    if fr.code.info.slotNames.size != 3 || fr.globals.addr != fd.globals.addr || fr.builtins.addr != fd.builtins.addr then wrong := wrong + 1
    slotSet fr.locals.ref 1 (.int (k + 1))
    frames := frames.push fr
  let mut k : Int := 0
  for fr in frames do
    unless (← slotGetPrim fr.locals.ref 0) matches .int _ do wrong := wrong + 1
    if (← reprV (← slotGetPrim fr.locals.ref 0)) != toString k || (← reprV (← slotGetPrim fr.locals.ref 1)) != toString (k + 1) then wrong := wrong + 1
    unless (← slotGetPrim fr.locals.ref 2) matches .unbound do wrong := wrong + 1
    k := k + 1
  let run ← get m "run"
  let before ← depth.get
  for bad in [false, true] do
    discard <| call run #[.bool false, .bool bad]
    if (← depth.get) != before then wrong := wrong + 1
  return s!"wrong {wrong}"

-- `Shows.odd`: with an integer that has the hash of a text, the first look is unsure or right, and `find` finds the place either way
/-- info: "wrong 0" -/
#guard_msgs in #eval withPython fun _ => do
  let mut wrong := 0
  let words := (List.range 200).map fun k => s!"w{k}"
  for w in words do
    let k := mkText w
    let h ← hashV k
    let n : Value := .int h.toInt64.toInt
    let l ← mkList #[]
    let d ← dictSet (← dictSet .empty n l) k (.int 1)
    if (← d.find (← hashV n) n eqv) != some 0 || (← d.find h k eqv) != some 1 then wrong := wrong + 1
    if (← (← dictSet .empty n l).find h k eqv).isSome then wrong := wrong + 1
  return s!"wrong {wrong}"

-- `Quiet`, `Locals`, `Leaves.drop`, `Carries`, `let_go`: a value that the laws let in a variable is read back, and the end of its frame runs no code and gives no alert. **And why they let no other in, nor speak
-- of a world where an exception waits**: a cell is not what is read back, the end of an instance of a class with `__del__` gives the alert, and `refusal` sees what waits, until it is taken
/-- info: "wrong 0; a cell read back: false; __del__: ended by itself false, alert true; waits: none, pending, none" -/
#guard_msgs in #eval withPython (program := "class Q: pass\nclass D:\n    def __del__(self): pass\ndef f(a, b):\n    c = a\n    return c\ndef q(): return Q()\ndef d(): return D()\n") fun m => do
  let rested : M Unit := do
    while !(← attending) do Gc.tick 0
    runPending
  let .func r ← get m "f" | return "no function"
  let mut wrong := 0
  let quiet : Array (M Value) := #[pure .none, pure (.bool true), pure (.int 7), pure (.int (2 ^ 80)), pure (mkText "text"), mkList #[.int 1], do return .dict (← mkU (← dictSet .empty (mkText "a") (← mkList #[]))),
    do return .tuple #[.int 1, ← mkList #[]], do call (← get m "q") #[]]
  for make in quiet do
    let fr ← openFrame r #[.int 1, .int 2] curFrame.ref curPos.ref
    slotSet fr.locals.ref 2 (← make)
    let one ← slotGetPrim fr.locals.ref 2
    if one matches .cell _ | .unbound then wrong := wrong + 1
    if (← typeOf one |> reprV) != (← typeOf (← make) |> reprV) then wrong := wrong + 1
    rested
    let mut own := false
    if (← dropFrame fr) matches .clean then own := true
    if !own || (← attending) then wrong := wrong + 1
  let fr ← openFrame r #[.int 1, .int 2] curFrame.ref curPos.ref
  slotSet fr.locals.ref 2 (.cell (← mkU (Value.int 7)))
  let cell := (← slotGetPrim fr.locals.ref 2) matches .cell _
  let fr ← openFrame r #[.int 1, .int 2] curFrame.ref curPos.ref
  slotSet fr.locals.ref 2 (← call (← get m "d") #[])
  rested
  let clean := (← dropFrame fr) matches .clean
  let alert ← attending
  runPending
  let see : M String := do return match ← refusal with | none => "none" | some .turn => "turn" | some .pending => "pending"
  let one ← see
  pendErr.set (.int 5)
  let two ← see
  discard <| takeErr
  return s!"wrong {wrong}; a cell read back: {cell}; __del__: ended by itself {clean}, alert {alert}; waits: {one}, {two}, {← see}"

-- `Raising`, `is_exc`: in a frame of the module, `ValueError('after callback')` makes another exception each time: its cells are none of those made before, its class is `ValueError`, its arguments are
-- the text, `toExc` gives the exception itself, and those made earlier keep theirs. The same of what `mixed` raises. So no value is the one that `raise` gets in all these worlds
/-- info: "wrong 0, 400 cells" -/
#guard_msgs in #eval withPython fun m => do
  let .func r ← get m "weighted" | return "no function"
  let fr ← openFrame r #[.none] curFrame.ref curPos.ref
  let ex : E := .call 0 (.glob "ValueError" 0) #[.const (mkText "after callback")]
  let some (.cls ve) := (← rdDict fr.builtins).getStr? "ValueError" | return "no ValueError"
  let mut wrong := 0
  let mut made : Array (Value × U × U) := #[]
  for k in [0:200] do
    let e ← if k % 2 == 0 then eval fr ex else do
      let a ← mkList #[.int 1]
      let gate ← call (← get m "Gate") #[a, .bool true]
      let d ← newDict (← dictSet (← dictSet .empty (mkText "a") a) (mkText "b") a)
      try discard <| call (← get m "mixed") #[← mkList #[.int 2], d, gate]; pure .none catch e => pure e
    let .obj (.cls c) a (.exc x) := e | return "no exception"
    if c.addr != ve.addr then wrong := wrong + 1
    let .obj _ _ (.exc y) ← toExc e | return "no exception"
    if y.addr != x.addr then wrong := wrong + 1
    made := made.push (e, a, x)
  for (_, _, x) in made do
    match (← rdExc x).args with
    | #[.str t] => if t != "after callback" then wrong := wrong + 1
    | _ => wrong := wrong + 1
  let cells := (made.map fun (_, a, x) => [a.addr, x.addr]).toList.flatten.eraseDups
  return s!"wrong {wrong}, {cells.length} cells"

-- `Keeping`, that is `ClassFacts.keeps`: the facts of the start for `ValueError("…")`. They are true of the classes that only keep their arguments; not of those whose `__init__` or `__new__` is another
/-- info: "ValueError true, KeyError true, TypeError true, ZeroDivisionError true, StopIteration false, OSError false, ImportError false" -/
#guard_msgs in #eval withPython fun _ => do
  let mut told : List String := []
  for n in ["ValueError", "KeyError", "TypeError", "ZeroDivisionError", "StopIteration", "OSError", "ImportError"] do
    let some v := (← rdDict builtinsD).getStr? n | return "no class"
    let .cls c := v | return "no class"
    let d ← rdCls c
    let some (.bi _ nk q) ← lookupMro v "__new__" | return "no __new__"
    let some (.bi _ ik g) ← lookupMro v "__init__" | return "no __init__"
    let qD ← rdFn q
    let first ← do samePtr (← rdFn g).fn (← excInit.get)
    let plain := d.mcls matches .unbound && !d.native && !d.noNew && d.tpNew matches .unbound && !d.hasDel && d.nslots == 0 && !d.abstract && !d.hadNew && d.keys.vals.isEmpty && d.keys.live == 0
    told := told ++ [s!"{n} {plain && nk == 0 && ik == 2 && first && qD.keeps && !isCls qD.owner objectT && Shortcuts.all fun t => !isCls v t}"]
  return ", ".intercalate told

-- `ground_caught`, `ground_linked`: the traceback and the context are written, also in an exception that has a context already, and round a cycle of contexts; arguments and variables stay
/-- info: "wrong 0" -/
#guard_msgs in #eval withPython fun m => do
  let .func r ← get m "weighted" | return "no function"
  let fr ← openFrame r #[.int 5] curFrame.ref curPos.ref
  let mut wrong := 0
  let mut all : Array Value := #[]
  for k in [0:6] do all := all.push (← eval fr (.call 0 (.glob "ValueError" 0) #[.const (.int k)]))
  for k in [0:40] do
    let e := all[k % 6]!
    let c := all[(k * k + 1) % 6]!
    let .obj _ _ (.exc x) := e | return "no exception"
    setContext e c
    if !(← e.is c) && !(← (contextOf (← rdExc x)).is c) then wrong := wrong + 1
    let old := (← rdExc x).tb
    caughtAt fr e
    if (← rdExc x).tb matches .none || (← (← rdExc x).tb.is old) then wrong := wrong + 1
    leaveHandler (← enterHandler e)
    if !(← (← toExc e).is e) then wrong := wrong + 1
    for j in [0:6] do
      let .obj _ _ (.exc y) := all[j]! | return "no exception"
      let #[.int n] := (← rdExc y).args | return "other arguments"
      if n != j then wrong := wrong + 1
    unless (← slotGetPrim fr.locals.ref 0) matches .int 5 do wrong := wrong + 1
  return s!"wrong {wrong}"

-- `Life.left`, `Stock.left`: what the theorems take off is what the interpreter counts. `run` in the order (shared, fail) = (no, no), (yes, no), (no, yes), (yes, yes), three times each
/-- info: "list 1, dict 1, exception 1, caughtAt 1, handler 0, frame 0; run 5 4 9 8, runCost 5 4 9 8" -/
#guard_msgs in #eval withPython fun m => do
  let cost {α : Type} (x : M α) : M Nat := do
    let a ← Gc.made
    discard <| x
    return ((← Gc.made) - a).toNat
  let .func r ← get m "weighted" | return "no function"
  let fr ← openFrame r #[.int 5] curFrame.ref curPos.ref
  let ex := LeanPython.VM.E.call 0 (.glob "ValueError" 0) #[.const (.int 1)]
  let e ← eval fr ex
  let prims := s!"list {← cost (eval fr (.list #[.const (.int 1)]))}, dict {← cost (eval fr (.dict 0 #[(some (.const (.int 1)), .const (.int 2))]))}, exception {← cost (eval fr ex)}, \
    caughtAt {← cost (liftM (caughtAt fr e))}, handler {← cost (do leaveHandler (← enterHandler e))}, frame {← cost (liftM (openFrame r #[.int 5] curFrame.ref curPos.ref))}"
  let run ← get m "run"
  let mut found : List Nat := []
  let mut said : List Nat := []
  for (shared, bad) in [(false, false), (true, false), (false, true), (true, true)] do
    let mut all : List Nat := []
    for _ in [0:3] do all := (← cost (call run #[.bool shared, .bool bad])) :: all
    match all.eraseDups with
    | [n] => found := found ++ [n]
    | _ => return "not the same each time"
    said := said ++ [runCost shared bad]
  return s!"{prims}; run {" ".intercalate (found.map toString)}, runCost {" ".intercalate (said.map toString)}"

-- `quiet` and `tick`: from an alert on, 1023 objects without another, and the next one is due. A call of `run` with as many left as `runCost` says ends without an alert, and one object more brings it
/-- info: "1023 quiet, then due: true; run: 0 alerts before the end, then due: 4 of 4" -/
#guard_msgs in #eval withPython fun m => do
  let next : BaseIO Unit := do
    while !(← attending) do Gc.tick 0
    runPending
  next
  let mut quiet := 0
  for _ in [0:1023] do
    Gc.tick 0
    if !(← attending) then quiet := quiet + 1
  Gc.tick 0
  let due ← attending
  let run ← get m "run"
  let mut early := 0
  let mut after := 0
  for (shared, bad) in [(false, false), (true, false), (false, true), (true, true)] do
    next
    for _ in [0:1023 - runCost shared bad] do Gc.tick 0
    discard <| call run #[.bool shared, .bool bad]
    if ← attending then early := early + 1
    Gc.tick 0
    if ← attending then after := after + 1
  return s!"{quiet} quiet, then due: {due}; run: {early} alerts before the end, then due: {after} of 4"

/-- info: 'LeanPython.VM.Kernel.Any.held_enters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_enters
/-- info: 'LeanPython.VM.Kernel.Any.held_inits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_inits
/-- info: 'LeanPython.VM.Kernel.Any.held_gated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_gated
/-- info: 'LeanPython.VM.Kernel.Any.held_summed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_summed
/-- info: 'LeanPython.VM.Kernel.Any.held_opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_opened
/-- info: 'LeanPython.VM.Kernel.Any.held_news' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_news
/-- info: 'LeanPython.VM.Kernel.Any.held_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_shows
/-- info: 'LeanPython.VM.Kernel.Any.held_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_classes
/-- info: 'LeanPython.VM.Kernel.call_in_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_in_at
/-- info: 'LeanPython.VM.Kernel.makes_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_call
/-- info: 'LeanPython.VM.Kernel.callback_spares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callback_spares
/-- info: 'LeanPython.VM.Kernel.run_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_call
/-- info: 'LeanPython.VM.Kernel.told_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_rows
/-- info: 'LeanPython.VM.Kernel.told_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_twice
/-- info: 'LeanPython.VM.Kernel.left_right_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms left_right_call
/-- info: 'LeanPython.VM.Kernel.Shows.find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shows.find
/-- info: 'LeanPython.VM.Kernel.context_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context_none
/-- info: 'LeanPython.VM.Kernel.Model.runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.runtime
/-- info: 'LeanPython.VM.Kernel.Model.run_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.run_model
/-- info: 'LeanPython.VM.Kernel.Any.held_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_handles
/-- info: 'LeanPython.VM.Kernel.Any.held_unsaid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_unsaid
/-- info: 'LeanPython.VM.Kernel.Any.held_unwinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_unwinds
/-- info: 'LeanPython.VM.Kernel.Any.held_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_through
/-- info: 'LeanPython.VM.Kernel.Any.held_quits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_quits
/-- info: 'LeanPython.VM.Kernel.Any.held_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_throws
/-- info: 'LeanPython.VM.Kernel.mixed_told' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixed_told
/-- info: 'LeanPython.VM.Kernel.Model.raising' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.raising
/-- info: 'LeanPython.VM.Kernel.makes_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_error
/-- info: 'LeanPython.VM.Kernel.makes_raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms makes_raised
/-- info: 'LeanPython.VM.Kernel.Any.held_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_errors
/-- info: 'LeanPython.VM.Kernel.Any.held_keeping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_keeping
/-- info: 'LeanPython.VM.Kernel.raising_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raising_of
/-- info: 'LeanPython.VM.Kernel.run_call_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_call_error
/-- info: 'LeanPython.VM.Kernel.Any.held_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_calm
/-- info: 'LeanPython.VM.Kernel.Leaves.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Leaves.both
/-- info: 'LeanPython.VM.Kernel.ground_caught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_caught
/-- info: 'LeanPython.VM.Kernel.Safe.toBaseIO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Safe.toBaseIO
/-- info: 'LeanPython.VM.Kernel.ground_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_linked
/-- info: 'LeanPython.VM.Kernel.ground_is_exc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_is_exc
/-- info: 'LeanPython.VM.Kernel.is_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms is_none
/-- info: 'LeanPython.VM.Kernel.ground_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_enter
/-- info: 'LeanPython.VM.Kernel.ground_leave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_leave
/-- info: 'LeanPython.VM.Kernel.ground_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_leaves
/-- info: 'LeanPython.VM.Kernel.ground_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_passes
/-- info: 'LeanPython.VM.Kernel.ground_begin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_begin
/-- info: 'LeanPython.VM.Kernel.ground_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_finish
/-- info: 'LeanPython.VM.Kernel.ground_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_next
/-- info: 'LeanPython.VM.Kernel.runtime_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runtime_of
/-- info: 'LeanPython.VM.Kernel.Model.ground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.ground
/-- info: 'LeanPython.VM.Kernel.never_quiet' does not depend on any axioms -/
#guard_msgs in #print axioms never_quiet
/-- info: 'LeanPython.VM.Kernel.told_make' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_make
/-- info: 'LeanPython.VM.Kernel.told_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_throw
/-- info: 'LeanPython.VM.Kernel.told_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_args
/-- info: 'LeanPython.VM.Kernel.told_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_ends
/-- info: 'LeanPython.VM.Kernel.told_dicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_dicts
/-- info: 'LeanPython.VM.Kernel.told_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_misses
/-- info: 'LeanPython.VM.Kernel.told_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_new
/-- info: 'LeanPython.VM.Kernel.told_pends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_pends
/-- info: 'LeanPython.VM.Kernel.told_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_adds
/-- info: 'LeanPython.VM.Kernel.told_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_read
/-- info: 'LeanPython.VM.Kernel.told_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_write
/-- info: 'LeanPython.VM.Kernel.told_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_assign
/-- info: 'LeanPython.VM.Kernel.told_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_drop
/-- info: 'LeanPython.VM.Kernel.told_dropStr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_dropStr
/-- info: 'LeanPython.VM.Kernel.told_undropped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_undropped
/-- info: 'LeanPython.VM.Kernel.told_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_delete
/-- info: 'LeanPython.VM.Kernel.told_undeleted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_undeleted
/-- info: 'LeanPython.VM.Kernel.told_seek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_seek
/-- info: 'LeanPython.VM.Kernel.told_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_lost
/-- info: 'LeanPython.VM.Kernel.del_attr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms del_attr_eq
/-- info: 'LeanPython.VM.Kernel.has_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms has_empty
/-- info: 'LeanPython.VM.Kernel.Model.aside_exc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.aside_exc
/-- info: 'LeanPython.VM.Kernel.Any.Core.open_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.Core.open_
/-- info: 'LeanPython.VM.Kernel.frame_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_in
/-- info: 'LeanPython.VM.Kernel.frame_in_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_in_err
/-- info: 'LeanPython.VM.Kernel.call_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_native
/-- info: 'LeanPython.VM.Kernel.lodged_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lodged_calls
/-- info: 'LeanPython.VM.Kernel.told_hosting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_hosting
/-- info: 'LeanPython.VM.Kernel.Model.hosts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.hosts
/-- info: 'LeanPython.VM.Kernel.Model.stands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.stands
/-- info: 'LeanPython.VM.Kernel.Model.old_quiet_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.old_quiet_refused
/-- info: 'LeanPython.VM.Kernel.ground_make' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_make
/-- info: 'LeanPython.VM.Kernel.ground_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_obj
/-- info: 'LeanPython.VM.Kernel.Leads.bind' does not depend on any axioms -/
#guard_msgs in #print axioms Leads.bind
/-- info: 'LeanPython.VM.Kernel.Leads.past' does not depend on any axioms -/
#guard_msgs in #print axioms Leads.past
/-- info: 'LeanPython.VM.Kernel.Model.old_wait_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.old_wait_refused
/-- info: 'LeanPython.VM.Kernel.Model.old_locals_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.old_locals_refused
/-- info: 'LeanPython.VM.Kernel.Model.old_end_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.old_end_refused
/-- info: 'LeanPython.VM.Kernel.Model.Calm.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.Calm.quiet
/-- info: 'LeanPython.VM.Kernel.Quiet.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Quiet.mono
/-- info: 'LeanPython.VM.Kernel.good_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms good_tables
/-- info: 'LeanPython.VM.Kernel.ground_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_handles
/-- info: 'LeanPython.VM.Kernel.ground_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ground_drops
/-- info: 'LeanPython.VM.Kernel.Any.held_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_good
/-- info: 'LeanPython.VM.Kernel.Any.held_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Any.held_drops
/-- info: 'LeanPython.VM.Kernel.Model.old_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.old_refused
/-- info: 'LeanPython.VM.Kernel.does_askAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_askAt
/-- info: 'LeanPython.VM.Kernel.does_putRare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_putRare
/-- info: 'LeanPython.VM.Kernel.does_askStr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_askStr
/-- info: 'LeanPython.VM.Kernel.told_unfound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_unfound
/-- info: 'LeanPython.VM.Kernel.told_unasked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_unasked
/-- info: 'LeanPython.VM.Kernel.told_noAttr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_noAttr
/-- info: 'LeanPython.VM.Kernel.Model.good_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.good_of
/-- info: 'LeanPython.VM.Kernel.Model.odd_told' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.odd_told
/-- info: 'LeanPython.VM.Kernel.Model.old_lost_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.old_lost_refused
/-- info: 'LeanPython.VM.Kernel.Model.old_own_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.old_own_refused
/-- info: 'LeanPython.VM.Kernel.Model.loud_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.loud_program
/-- info: 'LeanPython.VM.Kernel.Model.old_wait_program_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.old_wait_program_refused
end RuntimeTest
