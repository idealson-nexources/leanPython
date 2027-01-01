import LeanPython.VM.KernelClientRun
import LeanPython.VM.KernelClientSeen
set_option autoImplicit false
/-! **The premises of `append_and_count_run` are true together** in a small machine, for any two lists, or for one given twice. They are said here of any machine, and those of the theorem are the same words said of the interpreter's own primitives (`asked_real`, by definition). `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M

/-- `Act`. -/
inductive Any.Act (W : Type) where
  | ask (q : W → Prop)
  | go (x : W → W)
  | append (r : U) (v : Value)

section
variable {W : Type} (p : CallPrims W)
/-- `Along`. -/
def Any.Along : List (Any.Act W) → W → Prop
  | [], _ => True
  | .ask q :: l, w => q w ∧ Any.Along l w
  | .go x :: l, w => Any.Along l (x w)
  | .append r v :: l, w => ∀ t, p.push r v w t → Any.Along l t
/-- `found`. -/
noncomputable def Any.found (globals builtins : U) (n : Nm) (w : W) : Value × W :=
  match p.look globals n w with
  | ⟨.unbound, t⟩ => p.look builtins n t
  | ⟨v, t⟩ => (v, t)
/-- `calm`. -/
def Any.calm : List (Any.Act W) := [.ask fun w => (p.attending w).1 = false, .go fun w => (p.attending w).2]
/-- `steps`. -/
noncomputable def Any.steps (fr : Frame) (xs ys : U) (v : Value) (d : Nat) (lenN : Nm) (tag : String) (q : U) (g : Array Value → Kw → M Value) (p2 p5 : Nat) (l : Array Nat) : List (Any.Act W) :=
  [.ask fun w => (p.deep w).1 = d, .ask fun w => d < (p.limit w).1, .go (p.deepen (d + 1)), .go (p.enter fr), .ask fun w => (p.tracing w).1 = false]
  ++ Any.calm p ++ [.go (p.setPos l[0]!), .ask fun w => (p.get fr 0 w).1 = .list xs, .go (p.setPos p2)]
  ++ Any.calm p ++ [.ask fun w => (p.listOpen w).1 = false, .ask fun w => (p.get fr 2 w).1 = v, .append xs v, .go p.endNone, .ask fun w => (p.hailed w).1 = false, .go fun w => (p.hailed w).2]
  ++ Any.calm p ++ [.go (p.setPos l[1]!), .ask fun w => (Any.found p fr.globals fr.builtins lenN w).1 = .bi tag 0 q, .go fun w => (Any.found p fr.globals fr.builtins lenN w).2, .ask fun w => (p.rdFn q w).1.one = some (lenOne g),
    .ask fun w => (p.get fr 1 w).1 = .list ys, .go (p.setPos p5)]
  ++ Any.calm p ++ [.ask fun w => (p.stackLow w).1 = false, .go fun w => (p.stackLow w).2]
  ++ Any.calm p ++ Any.calm p ++ [.go (p.deepen d), .ask fun w => (p.frameObj fr w).1 = false, .go (p.setPos fr.callPos), .go (p.leave fr), .ask fun w => (p.dropped fr w).1 = .clean]
/-- `WorldMemory`. -/
def Any.Memory : Prop := ∀ (c : U) (a : Array Value) (w : W), p.due c w = false → a.size ≤ 0x20000 → ∃ v, p.wrote c a w v
/-- The program: `xs.append(x); return len(ys)`, with its positions and names. -/
structure Body where
  (app lenN : Nm) (p1 p2 p3 p4 p5 p6 p7 : Nat) (na nb nx : String) (l : Array Nat) (susp : Bool)
/-- Its code. -/
def Body.code (b : Body) : Block := .mk #[.expr (.meth b.p1 b.p2 (.loc 0 b.na b.p3) b.app #[.loc 2 b.nx b.p4]), .ret (.call b.p5 (.glob b.lenN b.p6) #[.loc 1 b.nb b.p7])] b.l b.susp
/-- **All that `append_and_count_run` supposes**, of any machine. -/
def Any.Asked (S : U → Prop) (H : Heap) (w : W) (f xs ys : U) (v : Value) (d : Nat) (tag : String) (q : U) (g : Array Value → Kw → M Value) (b : Body) : Prop :=
  let o := p.opened f #[.list xs, .list ys, v] w
  Any.Memory p ∧ (∀ r, S r → p.due r w = false ∧ p.content r w = H r) ∧ S xs ∧ S ys ∧ (H xs).size < 0x20000 ∧ (∀ r, S r → r ≠ depth.ref ∧ r ≠ curFrame.ref ∧ r ≠ curPos.ref) ∧ v ≠ .unbound ∧ b.app.h = appendH ∧
  (p.usual f #[.list xs, .list ys, v] w).1 = true ∧ o.1.code.body = b.code ∧ ¬ S o.1.locals.ref ∧ Any.Along p (Any.steps p o.1 xs ys v d b.lenN tag q g b.p2 b.p5 b.l) o.2
end

/-- What is asked along a list of steps of the interpreter, said in the general words, is what `Along` asks. -/
theorem along_real (l : List Act) (w : World) : Along l w ↔ Any.Along realPrims (l.map fun | .ask q => .ask q | .go x => .go x | .append r v => .append r v) w := by
  induction l generalizing w with
  | nil => exact Iff.rfl
  | cons a l ih =>
    cases a with
    | ask q => exact and_congr Iff.rfl (ih w)
    | go x => exact ih (x w)
    | append r v => exact forall_congr' fun t => imp_congr Iff.rfl (ih t)
/-- What a name gives is the same, said of the two. -/
theorem found_real (a b : U) (n : Nm) (w : World) : Any.found realPrims a b n w = found a b n w := by
  by_cases h : (dictStr a n.h n.s w).val = .unbound
  · rw [found_there h]; unfold Any.found
    have e : realPrims.look a n w = (.unbound, (dictStr a n.h n.s w).state) := Prod.ext h rfl
    rw [e]; rfl
  · rw [found_here h]; unfold Any.found
    have e : realPrims.look a n w = ((dictStr a n.h n.s w).val, after (dictStr a n.h n.s) w) := rfl
    rw [e]; generalize (dictStr a n.h n.s w).val = u at h; cases u <;> first | rfl | exact absurd rfl h
/-- **The steps are the same ones.** -/
theorem steps_real (fr : Frame) (xs ys : U) (v : Value) (d : Nat) (lenN : Nm) (tag : String) (q : U) (g : Array Value → Kw → M Value) (p2 p5 : Nat) (l : Array Nat) :
    (steps fr xs ys v d lenN tag q g p2 p5 l).map (fun | .ask q => .ask q | .go x => .go x | .append r v => .append r v) = Any.steps realPrims fr xs ys v d lenN tag q g p2 p5 l := by
  simp only [steps, calm, Any.steps, Any.calm, found_real, List.map_append, List.map_cons, List.map_nil]; rfl
/-- **The theorem itself, in these words: the interpreter is the machine `realPrims`.** -/
theorem run_real {S : U → Prop} {H : Heap} {w : World} {f xs ys : U} {v : Value} {d : Nat} {tag : String} {q : U} {g : Array Value → Kw → M Value} {b : Body} (h : Any.Asked realPrims S H w f xs ys v d tag q g b) :
    let now := H.at xs ((H xs).push v)
    ∃ t, view (callFunc f #[.list xs, .list ys, v] #[]) w = .ok (.int (now ys).size) t ∧ ListsAre S now t := by
  obtain ⟨m, a, sx, sy, short, own, bound, name, us, code, fresh, al⟩ := h
  exact append_and_count_run m a sx sy short own bound name us code fresh ((along_real _ _).2 (by rw [steps_real]; exact al))
/-- And nothing was added: these are the premises of `RunStatement`. -/
theorem asked_real {S : U → Prop} {H : Heap} {w : World} {f xs ys : U} {v : Value} {d : Nat} {tag : String} {q : U} {g : Array Value → Kw → M Value} {b : Body} :
    let args := #[.list xs, .list ys, v]; let fr := (made f args w).1
    Any.Asked realPrims S H w f xs ys v d tag q g b ↔
    WorldMemory ∧ ListsAre S H w ∧ S xs ∧ S ys ∧ (H xs).size < 0x20000 ∧ (∀ r, S r → r ≠ depth.ref ∧ r ≠ curFrame.ref ∧ r ≠ curPos.ref) ∧ v ≠ .unbound ∧ b.app.h = appendH ∧
      (usualCall f args #[] tracing.ref Mon.watching.ref w).val = true ∧ fr.code.body = b.code ∧ ¬ S fr.locals.ref ∧ Along (steps fr xs ys v d b.lenN tag q g b.p2 b.p5 b.l) (made f args w).2 := by
  intro args fr; rw [along_real, steps_real]; exact Iff.rfl

namespace Model
/-- The facts of a program that has this body: every function is it, and `len` is a name of each module. -/
noncomputable def facts (b : Body) (tag : String) (q : U) (g : Array Value → Kw → M Value) (limit : Nat) : Facts :=
  let fd : FuncData := Classical.ofNonempty
  { funcs := fun _ => some { fd with code := .mk fd.code.info (.pure b.code) .none }, names := fun _ _ => some (.bi tag 0 q), records := fun _ => some { (default : NFn) with one := some (lenOne g) }
    classes := fun _ => none, props := fun _ => none, limit, mild := fun _ => False, tame := fun _ => False }
/-- The world where it is called: two lists, nothing owed, and a signal on its way or not. -/
def atCall (H : Heap) (d : Nat) (coming : Bool) : Small := ⟨H, fun _ => false, fun _ => Vars.of #[], 2, d, false, coming, 0⟩

section
variable {names : Nat → U} (apart : ∀ i j, names i = names j → i = j) (none_ : ∀ i, names i ≠ depth.ref ∧ names i ≠ curFrame.ref ∧ names i ≠ curPos.ref)
  {H : Heap} (short : (H (names 0)).size < 0x20000) {v : Value} (bound : v ≠ .unbound) {d limit : Nat} (room : d < limit) {b : Body} (name : b.app.h = appendH) (f : U) (tag : String) (q : U) (g : Array Value → Kw → M Value)
include apart none_ short bound room name
/-- **All that `append_and_count_run` supposes is true at once**, with any two lists, or one given twice (`ys`), of which the first has fewer than 0x20000 items, any item, any depth under the limit. So the form of these premises has no contradiction in it. It is not shown of `World`. `names`: cells without end, and that there are is supposed.
The same in the machine where the write of the position empties the second list, which says something where `ys` is that one and has items: **none of these premises says that `ys` keeps its length**; the type of that write does. -/
theorem run_together (fault : Fault) (ok : fault = .none ∨ fault = .stray) {ys : U} (two : ys = names 0 ∨ ys = names 1) :
    Any.Asked (small fault names (facts b tag q g limit)) (fun r => r = names 0 ∨ r = names 1) H (atCall H d false) f (names 0) ys v d tag q g b := by
  have no1 : names 2 ≠ names 0 := fun e => by have := apart _ _ e; omega
  have no2 : names 2 ≠ names 1 := fun e => by have := apart _ _ e; omega
  have back : ∀ c : U, (c.ref (Array Value)).ref = c := fun _ => rfl
  have mem : Any.Memory (small fault names (facts b tag q g limit)) := (small_given (names := names) apart (facts b tag q g limit) true fault).memory
  refine ⟨mem, fun _ _ => ⟨rfl, rfl⟩, .inl rfl, two, short, fun r is => by rcases is with rfl | rfl <;> exact none_ _, bound, name, rfl, rfl, ?_, ?_⟩
  · rcases ok with rfl | rfl <;> simp [small, facts, atCall, frameCell, back, no1, no2]
  · rcases ok with rfl | rfl <;> simp [Any.Along, Any.steps, Any.calm, Any.found, small, facts, atCall, frameCell, back, Vars.of, room]
omit apart short none_ room bound name in
/-- **The premises are not always true**: where `append` itself raises the flag (`Spares` of the other theorem), and where a signal comes during it (`Undisturbed`). The looks at the flag after the `append` are what fails, from two causes; said here is only that the premises are not all true. -/
theorem run_refused (short : (H (names 0)).size < 0x20000) (fault : Fault) (coming : Bool) (bad : (fault = .loud ∧ coming = false) ∨ (fault = .none ∧ coming = true)) (S : U → Prop) :
    ¬ Any.Asked (small fault names (facts b tag q g limit)) S H (atCall H d coming) f (names 0) (names 1) v d tag q g b := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, al⟩
  rcases bad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Any.Along, Any.steps, Any.calm, Any.found, small, facts, atCall, frameCell, short] at al
end
end Model
/-- info: 'LeanPython.VM.Kernel.run_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_real
/-- info: 'LeanPython.VM.Kernel.asked_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms asked_real
/-- info: 'LeanPython.VM.Kernel.Model.run_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.run_together
/-- info: 'LeanPython.VM.Kernel.Model.run_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.run_refused
end LeanPython.VM.Kernel
