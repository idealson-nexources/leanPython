/- The laws that `KernelDict.lean` asks of C and of the memory do not contradict each other: the same laws, said of any machine (`Memory`), are those of `Dicts` for the interpreter
(`dicts_iff`), and there is a machine where they all hold together, with two names of one dict and another dict beside it (`joint_witness`). Nothing of the program imports this file.
`docs/kernel.md`. -/
import LeanPython.VM.KernelDict
set_option autoImplicit false
namespace LeanPython.VM.Kernel

/-- What `Dicts` speaks of: the operations on the tables, which C has a part in, and those on the memory. `W`: a state of the world, `R`: a name of a cell. `none`: it gives no value. -/
structure Memory (W R : Type) where
  find : Dict → UInt64 → Value → USize
  push : Dict → UInt64 → Value → Value → Dict
  set : Dict → Nat → Value → Dict
  erase : Dict → Nat → Dict
  read : R → W → Dict × W
  modify : R → (Dict → Dict) → W → W
  loop : R → UInt64 → Value → W → Option (Option Nat × W)
  room : R → W → Option W
  has : R → Nat → Value → W → Bool × W
  order : W → Bool × W
  letGo : Value → W → W
  make : Value → W → W
  wait : Value → W → W
  take : W → Value × W

/-- The fields of `Tables` and of `Dicts`, in their order, for any machine. -/
structure Laws {W R : Type} (m : Memory W R) (r : R) (T : Dict → Prop) (Fit Easy : Value → Prop) (D : Dict → W → Prop) : Prop where
  small : ∀ d, T d → d.vals.size < 0x40000000
  find : ∀ d k, T d → Keyed (pairs d) → plain k = true →
    m.find d (hashOf k) k = Dict.unsure ∨ m.find d (hashOf k) k = match place d k with | some i => i.toUSize | none => Dict.nowhere
  push : ∀ d k v, T d → Keyed (pairs d) → plain k = true → place d k = none → v ≠ .unbound → Fit k → Fit v → d.vals.size < 0x10000 → T (m.push d (hashOf k) k v)
  set : ∀ d k v i, T d → place d k = some i → v ≠ .unbound → Fit v → m.set d i v = { d with vals := d.vals.set! i v } ∧ T { d with vals := d.vals.set! i v }
  erase : ∀ d k i, T d → place d k = some i → T (m.erase d i)
  right : ∀ d w, D d w → T d
  reads : ∀ d w, D d w → (m.read r w).1 = d
  reads_keeps : ∀ d w, D d w → D d (m.read r w).2
  write : ∀ d f w, D d w → T (f d) → D (f d) (m.modify r f w)
  odd : ∀ d k, Keyed (pairs d) → plain k = true → m.find d (hashOf k) k = Dict.unsure → ∀ w, D d w → ∃ t, m.loop r (hashOf k) k w = some (place d k, t) ∧ D d t
  room : ∀ d, d.vals.size < 0x10000 → ∀ w, D d w → ∃ t, m.room r w = some t ∧ D d t
  has : ∀ d i v w, D d w → i < d.vals.size → (m.has r i v w).1 = true → d.vals[i]! = v
  has_keeps : ∀ d i v w, D d w → D d (m.has r i v w).2
  order_keeps : ∀ d w, D d w → D d (m.order w).2
  let_go : ∀ d v, Easy v → ∀ w, D d w → D d (m.letGo v w)
  easy : Easy .unbound
  make : ∀ d k w, D d w → D d (m.make k w)
  wait : ∀ d e w, D d w → D d (m.wait e w)

/-- The value that a computation ends with, and the world after it; `none` if it raises or never ends. -/
def got {α : Type} : End α → Option (α × World) | .ok a t => some (a, t) | _ => none
theorem got_iff {α : Type} (x : End α) (a : α) (t : World) : got x = some (a, t) ↔ x = .ok a t := by cases x <;> simp [got]

/-- The interpreter. -/
def interpreter : Memory World U where
  find := Dict.findFast
  push := Dict.push
  set := Dict.setAt
  erase := Dict.eraseAt
  read r w := ((rdDict r w).val, after (rdDict r) w)
  modify r f := after (modDict r f)
  loop r h k w := got (M.view (Dict.findIn r h k eqv) w)
  room r w := (got (M.view (dictRoom r) w)).map (·.2)
  has r i v w := ((hasAt r i v w).val, after (hasAt r i v) w)
  order w := ((orderly w).val, after orderly w)
  letGo v := after (letEnd v)
  make k := after (mkExc (excT "KeyError") #[k])
  wait e := after (pendErr.set e)
  take w := ((takeErr w).val, after takeErr w)

/-- **The laws of the theorems are these ones**, of this machine: neither more nor less. -/
theorem dicts_iff (r : U) (T : Dict → Prop) (Fit Easy : Value → Prop) (D : Dict → World → Prop) : Dicts r T Fit Easy D ↔ Laws interpreter r T Fit Easy D := by
  have loop (h : UInt64) (k : Value) (w t : World) (a : Option Nat) : interpreter.loop r h k w = some (a, t) ↔ M.view (Dict.findIn r h k eqv) w = .ok a t := by
    rw [← got_iff]; simp only [interpreter]
  have room (w t : World) : interpreter.room r w = some t ↔ M.view (dictRoom r) w = .ok () t := by
    rw [← got_iff]; simp only [interpreter]
    generalize got (M.view (dictRoom r) w) = x
    simp only [Option.map_eq_some_iff, Prod.exists, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  constructor
  · intro d
    exact { small := d.tables.small, find := d.tables.find, push := d.tables.push, set := d.tables.set, erase := d.tables.erase, right := d.right, reads := d.reads
            reads_keeps := d.reads_keeps, write := d.write, has := d.has, has_keeps := d.has_keeps, order_keeps := d.order_keeps, let_go := d.let_go, easy := d.easy
            make := d.make, wait := d.wait
            odd := fun e k p pk u w dw => (d.odd e k p pk u w dw).imp fun t h => ⟨(loop ..).2 h.1, h.2⟩
            room := fun e s w dw => (d.room e s w dw).imp fun t h => ⟨(room ..).2 h.1, h.2⟩ }
  · intro d
    exact { tables := ⟨d.small, d.find, d.push, d.set, d.erase⟩, right := d.right, reads := d.reads
            reads_keeps := d.reads_keeps, write := d.write, has := d.has, has_keeps := d.has_keeps, order_keeps := d.order_keeps, let_go := d.let_go, easy := d.easy
            make := d.make, wait := d.wait
            odd := fun e k p pk u w dw => (d.odd e k p pk u w dw).imp fun t h => ⟨(loop ..).1 h.1, h.2⟩
            room := fun e s w dw => (d.room e s w dw).imp fun t h => ⟨(room ..).1 h.1, h.2⟩ }

-- ------------------------------------------------------------
-- A machine where they hold
-- ------------------------------------------------------------

namespace Model

/-- Cells that hold dicts, names of cells, and the exception that waits. -/
structure State where
  cells : Nat → Dict
  names : Nat → Nat
  pending : Value

def State.put (w : State) (r : Nat) (d : Dict) : State := { w with cells := fun u => if u = r then d else w.cells u }

open Classical in
/-- `push` and `eraseAt` are those of the interpreter. The search stops at an integer that has the hash of the text it looks for (`unsure`), as in C, and the loop then finds the place. The
end of an instance runs a program that empties every dict: `Easy` is needed here too. -/
noncomputable def machine : Memory State Nat where
  find d h k := match k with
    | .int _ => match place d k with | some i => i.toUSize | none => Dict.nowhere
    | _ => if ∃ n, .int n ∈ keys (pairs d) ∧ hashOf (.int n) = h then Dict.unsure else match place d k with | some i => i.toUSize | none => Dict.nowhere
  push := Dict.push
  set d i v := { d with vals := d.vals.set! i v }
  erase := Dict.eraseAt
  read r w := (w.cells r, w)
  modify r f w := w.put r (f (w.cells r))
  loop r _ k w := some (place (w.cells r) k, w)
  room r w := if (w.cells r).vals.size < 0x20000 then some w else none
  has r i v w := (decide (i < (w.cells r).vals.size ∧ (w.cells r).vals[i]! = v), w)
  order w := (true, w)
  letGo v w := match v with | .obj .. => { w with cells := fun _ => Dict.empty } | _ => w
  make _ w := w
  wait e w := { w with pending := e }
  take w := (w.pending, { w with pending := .none })

/-- Its tables are as good as the columns; a limit on their size, as in any memory. -/
def Right (d : Dict) : Prop := Cols d ∧ d.vals.size ≤ 0x10000
def Easy : Value → Prop | .obj .. => False | _ => True
/-- The cell `r` holds `d`; the names are `names`, and every other cell holds what `others` says. -/
def Holds (r : Nat) (names : Nat → Nat) (others : Nat → Dict) (d : Dict) (w : State) : Prop := w.cells r = d ∧ Right d ∧ w.names = names ∧ ∀ u, u ≠ r → w.cells u = others u

theorem rebuild_size (d : Dict) : ((privately LeanPython.VM.Dict.rebuild) d).vals.size ≤ d.vals.size := by
  show (if d.live == d.vals.size && !d.begun then _ else _ : Dict).vals.size ≤ _
  split
  · exact Nat.le_refl _
  · show (if _ then d.vals else d.vals.filter _).size ≤ _
    split
    · exact Nat.le_refl _
    · exact Array.size_filter_le
theorem push_size (d : Dict) (h : UInt64) (k v : Value) : (d.push h k v).vals.size ≤ d.vals.size + 1 := by
  obtain ⟨e, tab, fw, from_, eq⟩ := push_eq d h k v
  rw [eq]
  rcases from_ with ⟨rfl, -⟩ | rfl
  · simp
  · have := rebuild_size d; simp; omega
theorem erase_size (d : Dict) (i : Nat) : (d.eraseAt i).vals.size ≤ d.vals.size := by
  obtain ⟨ks, -, eq⟩ := erase_eq d i
  rw [eq]
  simp only
  split
  · exact Nat.le_trans (rebuild_size _) (by simp)
  · simp

theorem laws (r : Nat) (names : Nat → Nat) (others : Nat → Dict) : Laws machine r Right (fun _ => True) Easy (Holds r names others) where
  small d t := by have := t.2; omega
  find d k _ _ pk := by
    unfold plain at pk
    simp only [machine]
    split
    · exact .inr rfl
    · split
      · exact .inl rfl
      · exact .inr rfl
  push d k v t _ _ _ is _ _ s := ⟨(push_pairs d t.1 _ k v is).2, Nat.le_trans (push_size d _ k v) s⟩
  set d k v i t at_ is _ := ⟨rfl, (set_pairs d t.1 k v i at_ is).2, by have := t.2; simpa using this⟩
  erase d k i t at_ := ⟨(erase_pairs d t.1 k i at_).2, Nat.le_trans (erase_size d i) t.2⟩
  right d w h := h.2.1
  reads d w h := h.1
  reads_keeps d w h := h
  write d f w h t := ⟨by simp [machine, State.put, h.1], t, h.2.2.1, fun u ne => by simpa [machine, State.put, ne] using h.2.2.2 u ne⟩
  odd d k _ _ _ w h := ⟨w, by simp [machine, h.1], h⟩
  room d s w h := ⟨w, by simp only [machine, h.1]; rw [ite_eq_left (by omega)], h⟩
  has d i v w h _ e := by simp only [machine, decide_eq_true_eq, h.1] at e; exact e.2
  has_keeps _ _ _ _ h := h
  order_keeps _ _ h := h
  let_go d v e w h := by
    simp only [machine]; split
    · exact e.elim
    · exact h
  easy := trivial
  make _ _ _ h := h
  wait _ _ _ h := h

/-- There is a dict for all pairs. -/
theorem dict_of (l : Pairs) (is : ∀ x ∈ l, x.2 ≠ .unbound) : ∃ d : Dict, Cols d ∧ pairs d = l ∧ d.vals.size ≤ l.length := by
  suffices h : ∀ (l m : Pairs) (d : Dict), Cols d → pairs d = m → d.vals.size ≤ m.length → (∀ x ∈ l, x.2 ≠ .unbound) → ∃ d : Dict, Cols d ∧ pairs d = m ++ l ∧ d.vals.size ≤ (m ++ l).length by
    simpa using h l [] Dict.empty cols_empty.1 cols_empty.2 (by simp [Dict.empty]) is
  intro l
  induction l with
  | nil => intro m d c e s _; exact ⟨d, c, by simpa using e, by simpa using s⟩
  | cons x l ih =>
    intro m d c e s is
    obtain ⟨a, b⟩ := push_pairs d c (hashOf x.1) x.1 x.2 (is x (by simp))
    have := push_size d (hashOf x.1) x.1 x.2
    obtain ⟨d', c', e', s'⟩ := ih (m ++ [x]) _ b (by rw [a, e]) (by simp; omega) fun y h => is y (by simp [h])
    exact ⟨d', c', by simpa using e', by simpa using s'⟩

/-- **All the laws hold together**, for two dicts at once with whatever pairs, in one state of the world where `x` and `y` are names of the first and `z` of the second: `Laws` for each, the
other one staying as it is; what `Kept` says of each; and `Waits`. -/
theorem joint_witness (l m : Pairs) (pl : Keyed l) (pm : Keyed m) (vl : ∀ x ∈ l, x.2 ≠ .unbound) (vm : ∀ x ∈ m, x.2 ≠ .unbound) (sl : l.length ≤ 0x10000) (sm : m.length ≤ 0x10000)
    (x y z : Nat) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ (w : State) (r u : Nat) (D E : Dict → State → Prop), w.names x = r ∧ w.names y = r ∧ w.names z = u ∧ r ≠ u ∧
      Laws machine r Right (fun _ => True) Easy D ∧ Laws machine u Right (fun _ => True) Easy E ∧
      (∃ d, D d w ∧ Cols d ∧ Keyed (pairs d) ∧ pairs d = l) ∧ (∃ d, E d w ∧ Cols d ∧ Keyed (pairs d) ∧ pairs d = m) ∧
      (∀ d t, D d t → pairs (t.cells u) = m ∧ t.names = w.names) ∧ (∀ d t, E d t → pairs (t.cells r) = l ∧ t.names = w.names) ∧ ∀ e w, (machine.take (machine.wait e w)).1 = e := by
  obtain ⟨d, cd, ed, sd⟩ := dict_of l vl
  obtain ⟨e, ce, ee, se⟩ := dict_of m vm
  let w : State := { cells := fun u => if u = 0 then d else e, names := fun n => if n = z then 1 else 0, pending := .none }
  refine ⟨w, 0, 1, Holds 0 w.names w.cells, Holds 1 w.names w.cells, by simp [w, xz], by simp [w, yz], by simp [w], by decide, laws .., laws .., ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · exact ⟨d, ⟨by simp [w], ⟨cd, by omega⟩, rfl, fun _ _ => rfl⟩, cd, ed ▸ pl, ed⟩
  · exact ⟨e, ⟨by simp [w], ⟨ce, by omega⟩, rfl, fun _ _ => rfl⟩, ce, ee ▸ pm, ee⟩
  · exact fun _ t h => ⟨by rw [h.2.2.2 1 (by decide)]; simpa [w] using ee, h.2.2.1⟩
  · exact fun _ t h => ⟨by rw [h.2.2.2 0 (by decide)]; simpa [w] using ed, h.2.2.1⟩
end Model
end LeanPython.VM.Kernel
