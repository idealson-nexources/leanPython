/- `KernelNote.lean`: the import of a module of `def`s with annotations such as `list[int]`. What the compiler makes is what `Note` speaks of; the laws of `Notes` tried at each statement; what `noted_holds` says is left,
compared with what is there; what is left out; the axioms. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelNote
set_option autoImplicit false

namespace NotesTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.Interpreter

private def text := "def total(xs: list[int]) -> int: return sum(xs)
def rows(t: list[list[int]], by: dict[str, list[int]]) -> dict[str, int]: return {}
def same(a, b: 'x', *c: None, d: tuple[int, ...] = 1) -> None: pass
def pair(a: tuple[int, str], b: set[bool]) -> frozenset[float]: return a
def plain(a, b=2): return a
def first(xs: list[(int,)], n: list[3]) -> type: return xs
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
/-- How many aliases, if `Note` speaks of it; `none` if not. That the class takes `[ ]` is asked where the statement runs. -/
private partial def note : E → Option Nat
  | .const _ | .name _ none _ => some 0
  | .sub _ (.name _ none _) i => (· + 1) <$> note i
  | .tuple es => es.foldlM (fun n e => (n + ·) <$> note e) 0
  | _ => none
private def cost (d : Header) : Option Nat := match d.note with
  | none => some 0
  | some (.annDict xs) => xs.foldlM (fun n (_, e) => (n + ·) <$> note e) 0
  | some _ => none
private def header : S → Except String (Header × Nat)
  | .assign #[.name n] (.fn code ds kw note) =>
    let vs := ds.map fun | .const v => some v | _ => none
    let d : Header := { name := n, code, vs := vs.map (·.getD .none), kw, note }
    if vs.any (·.isNone) then .error "a default" else if kw.any (·.isSome) then .error "by name" else if code.info.useNs then .error "in a class" else if !code.info.caps.isEmpty then .error "captured"
    else if n.h != hashOf (key n) then .error "hash" else match cost d with | some k => .ok (d, k) | none => .error "an annotation"
  | _ => .error "no def"
private def codeOf (s : String) (d : U) : M (Code × Frame) := do
  let code ← parseCode s "m.py" .exec { file := "m.py" }
  return (code, { locals := ← mkCell #[], globals := d, ns := none, code, builtins := builtinsD })
private def heads (s : String) : M String := do
  let (c, _) ← codeOf s (← mkU Dict.empty)
  let .mk ss _ _ := c.body
  return ", ".intercalate (ss.toList.map fun s => match header s with | .ok (d, k) => s!"{d.name.s} {k}" | .error e => e)

/-- info: "total 1, rows 5, by name, pair 3, plain 0, first 2" -/
#guard_msgs in #eval withPython (heads text)
-- Left out: a union, an attribute, a default that is computed, `list[*T]`, a default given by name.
/-- info: "an annotation, an annotation, a default, an annotation" -/
#guard_msgs in #eval withPython (heads "def a(x: int | None): pass
def b(x: m.T): pass
def c(x: int = -k): pass
def d(x: tuple[*T]): pass
")

/-- Is `v` what `Worth` says of `e`? The class and the arguments are the same objects. -/
private partial def worth (fr : Frame) : E → Value → M Bool
  | .const c, v => c.is v
  | .name n _ _, v => do (← finds fr n).is v
  | .sub _ (.name n _ _) i, .obj c _ (.opq u) => do
    let a ← (u.ref Alias).get
    if !isCls c aliasT || a.starred || a.params.isSome || !(← (← finds fr n).is a.origin) then return false
    match i with
    | .const x => let vs := argsOf x; return vs.size == a.args.size && (← (vs.zip a.args).allM fun (p, q) => return ← p.is q)
    | .tuple es => return es.size == a.args.size && (← (es.zip a.args).allM fun (e, v) => worth fr e v)
    | i => return a.args.size == 1 && (← worth fr i a.args[0]!)
  | _, _ => return false
where finds (fr : Frame) (n : Nm) : M Value := do match ← dictStr fr.globals n.h n.s with | .unbound => dictStr fr.builtins n.h n.s | v => return v

private def usable := "\n".intercalate ((text.splitOn "\n").filter fun l => !l.startsWith "def same")
/-- The laws that hold before each statement, for the class `r`; the number of those that fail. -/
private def laws (d : U) (c : Value) : M Nat := do
  let .cls r := c | return 100
  let mut wrong := 0
  if !((← oddOf d) matches .unbound) then wrong := wrong + 1
  if ← stackLow then wrong := wrong + 1
  if !((← rdCls r).mcls matches .unbound) then wrong := wrong + 1
  if isCls c typeT then wrong := wrong + 1
  if (← lookupMro typeT itemNm).isSome || (← lookupMro typeT classItemNm).isSome then wrong := wrong + 1
  let some (.bi _ 3 u) ← lookupMro c classItemNm | return wrong + 100
  -- `type_`; that `getattr?` then does what `objAttr` does is `seek_look`, and what both give here is seen as well
  match ← typeRecord with
  | some d => if !d.builtin || d.hasGetattribute then wrong := wrong + 1
  | none => return wrong + 100
  for a in [← getattr? c classItemNm, ← objAttr c classItemNm] do
    if let some (.meth s (.bi _ 3 v)) := a then if !(← s.is c) || v.addr != u.addr then wrong := wrong + 1 else pure ()
    else wrong := wrong + 1
  let .cls g := aliasT | return wrong + 100
  if (← rdCls g).hasDel then wrong := wrong + 1
  -- what the record does, and what `aliasHook` holds: the class and the item, in a new cell each time
  let x : Value := .int 5
  let made ← [(← rdFn u).fn #[c, x] #[], (← aliasHook.get) c x, mkAlias c x].mapM fun (m : M Value) => m
  for v in made do
    if let .obj k _ (.opq a) := v then
      let a ← (a.ref Alias).get
      if !isCls k aliasT || !(← a.origin.is c) || a.args.size != 1 || !(← a.args[0]!.is x) || a.starred || a.params.isSome then wrong := wrong + 1
    else wrong := wrong + 1
  return wrong
/-- Each statement of a module: the objects that it counts are its aliases; the function that it leaves holds what the theorem says; every alias made so far is as it was.
`left`: the room, as in a `Desk`: how many objects may still be counted before the interpreter looks up. It is set here, before the module begins: left to what the process had counted
so far, it differs from a system to another, and the module passed or not by chance (Linux, macOS). What is said at the end is where it was used up, if it was: in which statement, by
which alias, and that it is the count of objects that made the interpreter look up; the rest has to be right all the same. -/
private def statements (s : String) (left : Nat := 1023) : M String := do
  let d ← mkU (Dict.empty.setStr "__name__" (.lit "m"))
  let (c, fr) ← codeOf s d
  let .mk ss _ _ := c.body
  let mut (made, wrong, count) : Array (Header × U) × Nat × Nat := (#[], 0, 0)
  for t in [listT, dictT, tupleT, setT, fsetT] do wrong := wrong + (← laws d t)
  let mut gone := "room to the end"
  -- `laws` made objects: the interpreter looks up, if it has to, before the module begins
  runPending
  if (← attending) || (← Gc.due.get) then wrong := wrong + 1
  -- it looks up each time that what remains is a multiple of 1024
  Gc.tick (left + 1025).toUSize
  let first ← Gc.made
  for st in ss do
    let .ok (h, k) := header st | return "a statement that the theorem does not speak of"
    let low ← attending
    let before ← Gc.made
    if !((← execB fr st) matches .next) then wrong := wrong + 1
    let after ← Gc.made
    if after - before != k.toUSize then wrong := wrong + 1
    if !low && (← attending) then
      -- the alias by which the room was used up is the one after the last that had room, and is one of this statement
      if !(← Gc.due.get) || !(count ≤ left && left < count + k) then wrong := wrong + 1
      gone := s!"no room from alias {left + 1}, in {h.name.s}"
    else if !low && left < count + k then wrong := wrong + 1
    count := count + k
    let .func r ← dictStr d h.name.h h.name.s | return "no function"
    if made.any (·.2.addr == r.addr) then wrong := wrong + 1
    made := made.push (h, r)
    for (h, r) in made do
      let x ← rdFunc r
      if x.name != h.code.info.name || x.globals.addr != d.addr || x.builtins.addr != fr.builtins.addr || !(← x.code.self.is h.code.self) then wrong := wrong + 1
      match h.note, x.ann with
      | none, .none => pure ()
      | some (.annDict es), .tuple vs =>
        if vs.size != 2 * es.size then wrong := wrong + 1
        for h : i in [0:es.size] do
          if !((vs[2 * i]!.text?) == some es[i].1) || !(← worth fr es[i].2 vs[2 * i + 1]!) then wrong := wrong + 1
      | _, _ => wrong := wrong + 1
  if (← Gc.made) - first != count.toUSize then wrong := wrong + 1
  Gc.tick 200000
  return s!"{made.size} functions, {count} aliases, wrong {wrong}, {gone}"
/-- info: "5 functions, 11 aliases, wrong 0, room to the end" -/
#guard_msgs in #eval withPython (statements usable)
-- Just the room that the theorem asks for, the number of the aliases; then less and less: what it supposes is lost, in the statement that the number says. The functions, the values and the identities stay right.
/-- info: "5 functions, 11 aliases, wrong 0, room to the end" -/
#guard_msgs in #eval withPython (statements usable 11)
/-- info: "5 functions, 11 aliases, wrong 0, no room from alias 11, in first" -/
#guard_msgs in #eval withPython (statements usable 10)
/-- info: "5 functions, 11 aliases, wrong 0, no room from alias 9, in pair" -/
#guard_msgs in #eval withPython (statements usable 8)
/-- info: "5 functions, 11 aliases, wrong 0, no room from alias 2, in rows" -/
#guard_msgs in #eval withPython (statements usable 1)
/-- info: "5 functions, 11 aliases, wrong 0, no room from alias 1, in total" -/
#guard_msgs in #eval withPython (statements usable 0)
-- After code that had something else than a plain dict among its names, as a class `X[T]` of `typing` does: `oddSeen` stays true for the whole run, the names of the next module are a plain dict all the same.
/-- info: "false, true: 5 functions, 11 aliases, wrong 0, room to the end" -/
#guard_msgs in #eval withPython do
  let before ← oddSeen.get
  let (c, fr) ← codeOf "import typing" (← mkU Dict.empty)
  discard <| bodyFrom fr c.body 0
  let after ← oddSeen.get
  return s!"{before}, {after}: {← statements usable}"

-- Room for 1023 objects at most: how many aliases can be made before the interpreter looks up, twice in a row. The second number is the most that a `Desk` may have for `left`, and one more.
/-- info: "true, 1024" -/
#guard_msgs in #eval withPython do
  let count : M Nat := do
    let mut n := 0
    while !(← attending) do
      if n > 5000 then return n
      discard <| getitem listT intT
      n := n + 1
    runPending
    return n
  runPending
  return s!"{decide ((← count) ≤ 1024)}, {← count}"

-- A `def` that takes a name read by a later annotation: `Finds` leaves it out, and rightly, for the annotation then fails.
/-- info: "TypeError: 'function' object is not subscriptable" -/
#guard_msgs in #eval withPython (statements "def list(): pass\ndef f(x: list[int]): pass\n")

/-- info: 'LeanPython.VM.Kernel.noted_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms noted_holds
/-- info: 'LeanPython.VM.Kernel.seek_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seek_look
/-- info: 'LeanPython.VM.Kernel.Model.notes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.notes
/-- info: 'LeanPython.VM.Kernel.free_alias_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_alias_refused
/-- info: 'LeanPython.VM.Kernel.one_alias_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_alias_refused
/-- info: 'LeanPython.VM.Kernel.taking_to_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taking_to_alias
end NotesTest
