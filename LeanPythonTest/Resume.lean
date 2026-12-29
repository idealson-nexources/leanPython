/- A program in Lean hands a call to the interpreter and goes on: what `docs/resume.md` says, run; then the axioms of its laws. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelResume
set_option autoImplicit false

namespace ResumeTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Resume LeanPython.Interpreter

private def program := "calls = 0
kept = ValueError('late')
seen = []
def count(a):
    global calls
    calls += 1
    seen.append((len(a), a))
def same(a, b): return a is b
def quiet(*a): return None
def gives(a):
    count(a)
    a.append(7)
    return 9
def raises(a):
    count(a)
    a.append(7)
    raise kept
class Gate:
    def __init__(self, cell): self.cell = cell
    def other(self, a):
        count(a)
        self.cell.append(8)
        return a
class Door:
    def __init__(self, cell, error): self.cell, self.error, self.calls, self.seen = cell, error, 0, None
    @property
    def value(self):
        self.calls += 1
        self.seen = len(self.cell)
        self.cell.append(7)
        if self.error: raise self.error
        return self.cell
class Asked(Door):
    def __getattr__(self, name): return ('asked', name, self.calls)
def drive(around):
    a = [1]
    print('before')
    print(around(gives, a, 5), a, calls)
    try:
        around(raises, a, 6)
    except ValueError as e:
        tb, names = e.__traceback__, []
        while tb:
            names.append(tb.tb_frame.f_code.co_name)
            tb = tb.tb_next
        return e is kept, a, calls, names
"
/-- Start the interpreter in this thread, run `program`, then `act`, which has the names of `program`. -/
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
private def isSame (d : U) (a b : Value) : M Bool := do return (← call (← get d "same") #[a, b]) matches .bool true
private def text (v : Value) : M String := reprV v
private def told : Answer → M String
  | .value v => return s!"value {← text v}"
  | .raised e => return s!"raised {← text e}"
  | .refused why => return s!"refused {repr why}"

-- the Lean program writes, the function sees that write in the same list and writes, the Lean program reads both; one call
/-- info: "value 4, [1, 5, 7, 9], calls 1, seen 2, the same list true, depth true" -/
#guard_msgs in #eval withPython fun d => do
  let l ← mkList #[.int 1]
  let .list a := l | return "no list"
  let f ← get d "gives"
  let before ← depth.get
  let r ← enter f #[l] (around f a (.int 5))
  let .list seen ← get d "seen" | return "no list"
  let some (.tuple #[n, .list b]) := ((← rdList seen)[0]? : Option Value) | return "not seen"
  return s!"{← told r}, {← text l}, calls {← text (← get d "calls")}, seen {← text n}, the same list {a.addr == b.addr}, depth {before == (← depth.get)}"
-- an exception: the same object, both writes are there, the last append is not made, one call; then the interpreter goes on
/-- info: "raised ValueError('late'), the same true, [1, 5, 7], calls 1, nothing waits true; then value 6, calls 2" -/
#guard_msgs in #eval withPython fun d => do
  let l ← mkList #[.int 1]
  let .list a := l | return "no list"
  let f ← get d "raises"
  let r ← enter f #[l] (around f a (.int 5))
  let same ← match r with | .raised e => isSame d e (← get d "kept") | _ => pure false
  let one := s!"{← told r}, the same {same}, {← text l}, calls {← text (← get d "calls")}, nothing waits {(← pendErr.get) matches .none}"
  let r ← enter f #[l] (around (← get d "gives") a (.int 5))
  return s!"{one}; then {← told r}, calls {← text (← get d "calls")}"

-- a method that reaches the list by its object, not by its arguments: whoever kept what the list held would not know
/-- info: "value [1, 8], the same list true, seen before 1, after 2; a copy: [1, 7] and the list [1]" -/
#guard_msgs in #eval withPython fun d => do
  let l ← mkList #[.int 1]
  let .list a := l | return "no list"
  let gate ← call (← get d "Gate") #[l]
  let held := (← rdList a).size
  let r ← hand (← getattr gate "other") #[l]
  let same := match r with | .value (.list b) => a.addr == b.addr | _ => false
  let one := s!"{← told r}, the same list {same}, seen before {held}, after {(← rdList a).size}"
  -- the wrong way: the contents, not the reference
  let l ← mkList #[.int 1]
  let .list a := l | return "no list"
  let copy ← mkList (← rdList a)
  discard <| hand (← get d "gives") #[copy]
  return s!"{one}; a copy: {← text copy} and the list {← text l}"

-- a property: `x.append(5); y = door.value; x.append(9)` in Lean. The getter runs once, sees the first write, and gives the list itself; a field is read, and nothing is run
/-- info: "value [1, 5, 7], the same list true, [1, 5, 7, 9], calls 1, seen 2; a field: value [1, 5, 7, 9], calls 1" -/
#guard_msgs in #eval withPython fun d => do
  let l ← mkList #[.int 1]
  let .list a := l | return "no list"
  let door ← call (← get d "Door") #[l, .none]
  listPush a (.int 5)
  let r ← handRead door "value"
  let one ← told r
  let same := match r with | .value (.list b) => a.addr == b.addr | _ => false
  listPush a (.int 9)
  let one := s!"{one}, the same list {same}, {← text l}, calls {← text (← getattr door "calls")}, seen {← text (← getattr door "seen")}"
  return s!"{one}; a field: {← told (← handRead door "cell")}, calls {← text (← getattr door "calls")}"
-- it raises: the same object, what the getter wrote is there, nothing waits; `back` puts the exception on its way again. An `AttributeError` goes to `__getattr__` if the class has one
/-- info: "raised ValueError('late'), the same true, [1, 7], calls 1, nothing waits true, again true; AttributeError: value ('asked', 'value', 1), without __getattr__ true, no such name true" -/
#guard_msgs in #eval withPython fun d => do
  let l ← mkList #[.int 1]
  let kept ← get d "kept"
  let door ← call (← get d "Door") #[l, kept]
  let r ← handRead door "value"
  let same ← match r with | .raised e => isSame d e kept | _ => pure false
  let quiet := (← pendErr.get) matches .none
  let again ← try discard <| r.back; pure false catch e => isSame d e kept
  let one := s!"{← told r}, the same {same}, {← text l}, calls {← text (← getattr door "calls")}, nothing waits {quiet}, again {again}"
  let missing ← mkExc (excT "AttributeError") #[mkText "own"]
  let r ← handRead (← call (← get d "Asked") #[l, missing]) "value"
  let r' ← handRead (← call (← get d "Door") #[l, missing]) "value"
  let bare ← match r' with | .raised e => isSame d e missing | _ => pure false
  let none_ ← match ← handRead door "nothing" with | .raised e => isExc e "AttributeError" | _ => pure false
  return s!"{one}; AttributeError: {← told r}, without __getattr__ {bare}, no such name {none_}"
-- what `Property` asks of the class, asked of the interpreter; refused while an exception waits, and the getter has not run
/-- info: "[true, true, true, true], refused LeanPython.VM.Resume.Refusal.pending, calls 0" -/
#guard_msgs in #eval withPython fun d => do
  let door ← call (← get d "Door") #[← mkList #[], .none]
  let .obj (.cls c) _ _ := door | return "no instance"
  let k ← clsKind c
  let n : Nm := "value"
  let .obj ac _ (.prop pr) ← mroStr c n.h n.s | return "no property"
  let facts := [k &&& 1 != 1, k &&& 8 == 0, exactly ac propT, (← (pr.ref PropData).get).get matches .func _]
  pendErr.set (← get d "kept")
  let r ← handRead door "value"
  discard takeErr
  return s!"{facts}, {← told r}, calls {← text (← getattr door "calls")}"

-- refused: from a thread that has not the turn, and while an exception waits. Nothing is run, neither the function nor the Lean program
/-- info: "refused LeanPython.VM.Resume.Refusal.turn, begun 0, refused LeanPython.VM.Resume.Refusal.pending, still there true, [1], calls 0" -/
#guard_msgs in #eval withPython fun d => do
  let l ← mkList #[.int 1]
  let .list a := l | return "no list"
  let f ← get d "gives"
  -- no object of Python goes to the other thread: a task of Lean would mark it as shared between threads
  let runs ← IO.mkRef 0
  let other := (← IO.asTask (prio := .dedicated) (enter .none #[] (do runs.modify (· + 1); return .none)).toBaseIO.toIO).get
  let one ← match other with | .ok (.ok r) => told r | _ => pure "error"
  let kept ← get d "kept"
  pendErr.set kept
  let r ← enter f #[l] (around f a (.int 5))
  let r' ← hand f #[l]
  let still ← isSame d (← takeErr) kept
  let two ← told r
  return s!"{one}, begun {← runs.get}, {two}, still there {still && r' matches .refused .pending}, {← text l}, calls {← text (← get d "calls")}"

-- a program that is traced: the Python function itself is called
/-- info: "value 9, [1, 7]; not traced: value 5, [1, 7, 5, 7, 9]" -/
#guard_msgs in #eval withPython fun d => do
  let l ← mkList #[.int 1]
  let .list a := l | return "no list"
  let f ← get d "gives"
  let sys ← importModule "sys"
  discard <| call (← getattr sys "settrace") #[← get d "quiet"]
  let r ← enter f #[l] (around f a (.int 5))
  discard <| call (← getattr sys "settrace") #[.none]
  let one := s!"{← told r}, {← text l}"
  let r ← enter f #[l] (around f a (.int 5))
  return s!"{one}; not traced: {← told r}, {← text l}"

-- the other way in: Python calls the Lean program, which calls Python. The output is in order; the Lean program has no frame in the traceback
/-- info: "(True, [1, 5, 7, 9, 6, 7], 2, ['drive', 'raises']), before\n4 [1, 5, 7, 9] 1\n" -/
#guard_msgs in #eval withPython fun d => do
  capture.set (some #[])
  let (_, v) ← fnS "t" "around" "(f, a, x)" fun args => do
    let #[f, .list a, x] := args | raise "TypeError" "around"
    around f a x
  let r ← call (← get d "drive") #[v]
  discard <| flushStd
  let out := ((← capture.get).getD #[]).foldl (· ++ ·) ""
  capture.set none
  return s!"{← text r}, {out}"

-- ------------------------------------------------------------
-- The laws
-- ------------------------------------------------------------

/-- `gives`, by its body (`mutate_returns`), called by the Lean program. -/
example {g a : U} {d : Nat} {Fit : Value → Prop} {C : Array Value → World → Prop} {l : Array Value} {x v z : Value} {p q q0 : Nat} {na : String} {n : Nm} {lines : Array Nat} {susp : Bool}
    (shares : Shares a Fit C) (taken : Waits) (written : Depths d) (name : n.h = appendH) (short : l.size + 1 < 0x20000) (fx : Fit x) (fv : Fit v) (fz : Fit z)
    (lent : ∀ w, C (l.push x) w → ∃ fr K R, Lent g a d Fit C (.mk #[.expr (.meth p q (.loc 0 na q0) n #[.const v]), .ret (.const z)] lines susp) (l.push x) ((l.push x).push v) fr K R w)
    (short' : l.size + 2 < 0x20000) : Does (C l) (around (.func g) a x) (.int (l.size + 3)) (C (((l.push x).push v).push z)) := by
  have h := around_returns shares taken (by omega) (by simpa using short') fx fz (mutate_returns name (by simpa using short) fv taken written lent)
  simpa [Int.add_assoc] using h
/-- info: 'LeanPython.VM.Kernel.hand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hand_eq
/-- info: 'LeanPython.VM.Kernel.handOver_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handOver_eq
/-- info: 'LeanPython.VM.Kernel.handOver_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handOver_refused
/-- info: 'LeanPython.VM.Kernel.handRead_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handRead_eq
/-- info: 'LeanPython.VM.Kernel.handRead_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handRead_refused
/-- info: 'LeanPython.VM.Kernel.attr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms attr_eq
/-- info: 'LeanPython.VM.Kernel.ends_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_property
/-- info: 'LeanPython.VM.Kernel.does_handRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_handRead
/-- info: 'LeanPython.VM.Kernel.ends_handRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_handRead
/-- info: 'LeanPython.VM.Kernel.hand_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hand_refused
/-- info: 'LeanPython.VM.Kernel.enter_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enter_refused
/-- info: 'LeanPython.VM.Kernel.does_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_hand
/-- info: 'LeanPython.VM.Kernel.ends_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_back
/-- info: 'LeanPython.VM.Kernel.ends_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_bind
/-- info: 'LeanPython.VM.Kernel.raises_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raises_bind
/-- info: 'LeanPython.VM.Kernel.ends_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_hand
/-- info: 'LeanPython.VM.Kernel.does_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_enter
/-- info: 'LeanPython.VM.Kernel.around_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms around_returns
/-- info: 'LeanPython.VM.Kernel.around_raises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms around_raises
/-- info: 'LeanPython.VM.Kernel.goes_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_hand
/-- info: 'LeanPython.VM.Kernel.goes_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_back
/-- info: 'LeanPython.VM.Kernel.goes_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_bind
/-- info: 'LeanPython.VM.Kernel.goes_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_property
/-- info: 'LeanPython.VM.Kernel.goes_handRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_handRead
end ResumeTest
