/- The alert of the count of objects (`Gc.tick`): what the interpreter does, tried on the real one; then the statement that `docs/alert.md` proposes, and the smallest proof that uses it. The bundle `Alerts` is a proposal: no law of the interpreter's bundles, and without a witness. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelMutate
set_option autoImplicit false
-- The collector goes through every block of the allocator. Here it runs inside Lean's compiler, whose other threads would make objects meanwhile: one run in ten crashed when the machine was busy.
set_option Elab.async false

namespace AlertTest
open LeanPython.VM LeanPython.Interpreter

private def program := "import gc, weakref
class Pair:
    def __init__(self, a, b):
        self.a = a
        self.b = b
def three(log):
    return [log, len(log), 7]
def mark(log):
    log.append('m')
    return 4
def lines(log):
    return [[mark(log)], log[-1], [len(log)]]
def nested(log):
    return [[1, [2]], [log], [[], []]]
def middle(log):
    x = [1]
    y = len(x) + mark(log)
    x[0] = y
    x.append([y])
    return x
def split(log):
    a, b = [1], [len(log)]
    b.append(a)
    return b
def built(log):
    p = Pair([1], len(log))
    p.a.append(p.b)
    return [p.a, p.b]
def turns(log):
    out = []
    for i in range(4):
        out.append([i])
    for x in out:
        x.append([len(log)])
        if len([x]) > 1:
            return []
    return out
def raising(log):
    try:
        log.append([1])
        raise ValueError([2])
    except ValueError as e:
        return [e.args, len(log)]
    finally:
        log.append({'k': [3]})
def dicts(log):
    d = {'a': [1]}
    d['b'] = [d['a']]
    d['a'].append(2)
    return [list(d), d]
def whiles(log):
    n = 0
    while len([n, n]) == 2 and n < 3:
        n += len([n])
        log.append([n])
    return n
def slices(log):
    x = [[1], [2], [3]]
    y = x[1:] + x[:1]
    x[0] = y[0]
    y.pop()
    return [x, y]
def comp(log):
    return [[i] for i in range(3) if [i] != [1]]
class Loud:
    def __init__(self, log):
        self.log = log
        self.me = self
    def __del__(self):
        self.log.append('del')
class Mute:
    pass
def loud(log):
    Loud(log)
def heard(log):
    m = Mute()
    m.me = m
    m.ref = 0
    keep.append(weakref.ref(m, lambda r: log.append('ref')))
def told(log):
    def f(phase, info):
        log.append(phase)
    gc.callbacks.append(f)
def untold():
    gc.callbacks.clear()
    keep.clear()
def plain(log):
    m = Mute()
    m.me = [m]
keep = []
"
private def withPython (act : U → M String) : BaseIO String := do
  hosted.set false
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
/-- The next alert comes at the `k + 1`th object from here on; `now`: it finds that it is time to collect. -/
private def alertAfter (k : Nat) (now : Bool) : BaseIO Unit := do
  runPending
  while !(← Gc.due.get) do Gc.tick 0
  Gc.due.set false
  attention.set false
  if now then Gc.tick (k + 1).toUSize else for _ in [0:1023 - k] do Gc.tick 0
private def silent : BaseIO Nat := do
  runPending
  let mut n := 0
  while !(← attending) do Gc.tick 0; n := n + 1
  runPending
  return n - 1
private def names := ["three", "lines", "nested", "middle", "split", "built", "turns", "raising", "dicts", "whiles", "slices", "comp"]

-- each of 12 functions, with the alert at its first object, at its second one… at its 30th, without a collection and with one: the value and the list are those of a run without alert
/-- info: "without a collection: 0 wrong of 360; with collections: 0 wrong of 360" -/
#guard_msgs in #eval withPython fun m => do
  let mut out := #[]
  for now in [false, true] do
    let mut (wrong, runs) := (0, 0)
    let c0 := (← gcStats.get).1
    for n in names do
      let f ← get m n
      let run : M String := do
        let log ← mkList #[.int 5]
        let r ← call f #[log]
        return s!"{← reprV r} {← reprV log}"
      alertAfter 1000 false
      let want ← run
      for k in [0:30] do
        alertAfter k now
        runs := runs + 1
        if (← run) != want then wrong := wrong + 1
    let n := (← gcStats.get).1 - c0
    out := out.push s!"{if !now then "without a collection" else if n ≥ 50 then "with collections" else s!"only {n} collections"}: {wrong} wrong of {runs}"
  return "; ".intercalate out.toList

-- the objects made without a word after an alert: 1023 without a collection; after one, what the new pace leaves of a stretch, which may be none (here a program chose the pace). "1023 always" is refuted
/-- info: "1023; after a collection 299 and 0" -/
#guard_msgs in #eval withPython fun _ => do
  let after (now : Bool) : BaseIO Nat := do
    alertAfter 0 now
    Gc.tick 0
    silent
  let a ← after false
  gcEvery.set (some (1024 * 1000 + 300))
  let b ← after true
  gcEvery.set (some (1024 * 1000 + 1))
  return s!"{a}; after a collection {b} and {← after true}"

-- what is dead in a cycle, and what the program told `gc`: `settles` is false of these worlds, and only if there is a collection
/-- info: "plain: [], [] | loud: [], ['del'] | heard: [], ['ref'] | told: [], ['start', 'stop']" -/
#guard_msgs in #eval withPython fun m => do
  let mut out := #[]
  for n in ["plain", "loud", "heard", "told"] do
    let mut logs := #[]
    for now in [false, true] do
      discard <| collect 2 false
      runPending
      let log ← mkList #[]
      Gc.tick 5000
      discard <| call (← get m n) #[log]
      runPending
      if (← reprV log) != "[]" then return s!"{n}: too early"
      alertAfter 0 now
      discard <| call (← get m "three") #[log]
      logs := logs.push (← reprV log)
      discard <| call (← get m "untold") #[]
      discard <| collect 2 false
      runPending
    out := out.push s!"{n}: {", ".intercalate logs.toList}"
  return " | ".intercalate out.toList
end AlertTest

namespace AlertShape
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.M

/-- `P s`: what is told, and nothing waits. `Q s`: the same is told, and the alert of the count waits, nothing else. -/
structure Alerts (P Q : Stock → World → Prop) : Prop where
  /-- Without `0 < s.left`: after any object one of the two holds. -/
  tick : ∀ s, Leads (P s) (Gc.tick 0) fun w => P (s.less 1) w ∨ Q (s.less 1) w
  waits : ∀ s w, Q s w → (attending w).val = true
  waits_keeps : ∀ s, Keeps (Q s) attending
  untraced : ∀ s w, Q s w → (tracing.get w).val = false
  untraced_keeps : ∀ s, Keeps (Q s) tracing.get
  /-- `attendOf`: `tracemalloc` is off, no signal came, no thread wants the turn, memory is there. -/
  looks : ∀ s v, Does (Q s) (attendOf v) () (Q s)
  /-- **The alert is dealt with, and what is told stays.** How many objects the next stretch has is not said: it may be none. -/
  settles : ∀ s w, Q s w → ∃ n, P { s with left := n } (after runPending w)

/-- What a run leaves: quiet or not. -/
def Either (P Q : Stock → World → Prop) (s : Stock) (w : World) : Prop := P s w ∨ Q s w

/-- **The value of a body is the same whether the alert came or not.** From where the expression of the `return` has run. -/
theorem returns_through {P Q : Stock → World → Prop} (al : Alerts P Q) {fr : Frame} {e : LeanPython.VM.E} {lines : Array Nat} {susp : Bool} {ss : Array S} (code : fr.code.body = .mk ss lines susp) (h : 0 < ss.size) (at_ : ss[0] = .ret e)
    {s s' : Stock} {v : Value} (still : ∀ s, Still fr (P s)) (run : Does (P s) (quick evalB fr e) v (Either P Q s')) :
    ∀ w, P s w → ∃ n t, view (bodyValue fr) w = .ok v t ∧ P { s' with left := n } t := by
  intro w pw
  have u1 := says_of tracing.get _ _ ((still s).untraced _ pw)
  have p1 := (still s).untraced_keeps _ pw
  have q1 := says_of attending _ _ ((still s).quiet _ p1)
  have p2 := (still s).pos_keeps lines[0]! _ ((still s).quiet_keeps _ p1)
  obtain ⟨t, r, pt | qt⟩ := run _ p2
  · have q2 := says_of attending _ _ ((still s').quiet _ pt)
    have p3 := (still s').quiet_keeps _ pt
    have q3 := says_of attending _ _ ((still s').quiet _ p3)
    have b := body_ret fr ss lines susp 0 h e at_ _ _ _ _ v q1 r q2
    exact ⟨s'.left, _, value_ok fr w _ _ _ v u1 (code ▸ b) q3, (still s').quiet_keeps _ p3⟩
  · have a1 := says_of attending _ _ (al.waits s' _ qt)
    obtain ⟨t2, l, q2⟩ := al.looks s' v _ (al.waits_keeps s' _ qt)
    have b : view (bodyFrom fr (.mk ss lines susp) 0) (after tracing.get w) = .ok v t2 := by
      rw [bodyFrom.eq_1]
      simp only [dite_eq_left h, view_bind, q1, End.next, Bool.false_eq_true, ↓reduceIte, view_lift (setPos _), at_, r, a1, l, view_pure]
    have a2 := says_of attending _ _ (al.waits s' _ q2)
    obtain ⟨n, p4⟩ := al.settles s' _ (al.waits_keeps s' _ q2)
    have u2 := says_of tracing.get _ _ ((still _).untraced _ p4)
    refine ⟨n, _, ?_, (still _).untraced_keeps _ p4⟩
    rw [bodyValue.eq_1]
    simp only [view_bind, u1, End.next, Bool.false_eq_true, ↓reduceIte, code, b, a2, bodyLast.eq_1, view_lift runPending, u2, view_pure]

/-- info: 'AlertShape.returns_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms returns_through
end AlertShape
