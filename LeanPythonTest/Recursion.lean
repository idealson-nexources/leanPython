import LeanPython.VM.Recur
import LeanPython.VM.Obj
-- Functions of the evaluator's monad that call themselves have equations (`VM/Recur.lean`, `docs/kernel.md`): what never ends is told from what raises
set_option autoImplicit false
namespace RecursionTest
open LeanPython.VM LeanPython.VM.M Lean.Order

/-- Never ends, and writes at each turn. -/
def tick (c : Cell Nat) : M Nat := do c.modify (· + 1); tick c
partial_fixpoint

theorem tick_never (c : Cell Nat) (w : World) : view (tick c) w = .never := by
  refine tick.fixpoint_induct c (fun x => ∀ w, view x w = .never) ?_ ?_ w
  · exact admissible_view (fun _ r => r = .never) fun _ => rfl
  · intro f h w; simp [view_bind, view_lift, End.next, h]

/-- `try` around it does not end either: the handler does not run. With one `none` for both ends this would be false, and `tryCatch` not monotone. -/
theorem no_handler (c : Cell Nat) (h : Value → M Nat) (w : World) : view (tryCatchThe Value (tick c) h) w = .never := by
  rw [view_tryCatch, tick_never]; rfl

/-- An exception is an end: the handler runs, from the world that the body has left, and gets what `takeErr` finds there. -/
theorem handler (e : Value) (h : Value → M Nat) (w : World) :
    view (tryCatchThe Value (throw e) h) w = (let t := (pendErr.set e w).state; view (h (takeErr t).val) (takeErr t).state) := by
  rw [view_tryCatch, view_throw]; simp only [End.next]
theorem never_is_no_error (c : Cell Nat) (w : World) : view (tick c) w ≠ .err w := by rw [tick_never]; nofun

/-- `n` turns of the loop, then an exception: what stands in the place of a run that is cut. -/
def turns (c : Cell Nat) : Nat → M Nat
  | 0 => raise "TimeoutError" "cut"
  | n + 1 => do c.modify (· + 1); turns c n

mutual
/-- Two functions that call each other, write, and raise. -/
def even (seen : Cell Nat) (n : Int) : M Bool := do
  seen.modify (· + 1)
  if n == 0 then return true else if n < 0 then raise "ValueError" "below zero" else odd seen (n - 1)
partial_fixpoint
def odd (seen : Cell Nat) (n : Int) : M Bool := do
  seen.modify (· + 1)
  if n == 0 then return false else try even seen (n - 1) catch _ => return false
partial_fixpoint
end

/-- Their equations are the kernel's: nothing of the program is assumed. -/
theorem even_eq (seen : Cell Nat) (n : Int) : even seen n = (do
    seen.modify (· + 1)
    if n == 0 then return true else if n < 0 then raise "ValueError" "below zero" else odd seen (n - 1)) := even.eq_1 ..

/-- A loop with an accumulator, as the evaluator has many. -/
def sum (c : Cell Nat) (n acc : Nat) : M Nat := do
  if n == 0 then return acc
  c.set n
  sum c (n - 1) (acc + n)
partial_fixpoint

/-- info: 'RecursionTest.no_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_handler
/-- info: 'RecursionTest.even_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms even_eq

def check (what : String) (x : M Bool) : IO Unit := do
  match ← x.toBaseIO with
  | .ok true => pure ()
  | _ => throw (IO.userError what)
#eval check "a loop" do let c ← mkCell 0; return (← sum c 100000 0) == 5000050000 && (← c.get) == 1
#eval check "a run that is cut keeps its writes" do
  let c ← mkCell 0
  let caught ← try discard <| turns c 1000; pure false catch _ => pure true
  return caught && (← c.get) == 1000
#eval check "mutual" do let c ← mkCell 0; return (← even c 10) && !(← even c 7) && (← c.get) == 11 + 8
#eval check "an exception ends a call: `try` sees it" do
  let c ← mkCell 0
  -- `even (-1)` raises in the innermost call only when it is reached directly
  let direct ← try even c (-1) catch _ => pure true
  return direct && !(← odd c (-1))
end RecursionTest
