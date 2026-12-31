/- The laws that `KernelDict.lean` and `KernelAttr.lean` ask of C and of the memory do not contradict each other: the same laws, said of any machine (`Memory`), are those of `Dicts` and `Fields` for the
interpreter (`dicts_iff`, `fields_iff`), and there is a machine where they all hold together, with two names of one dict and another dict beside it (`joint_witness`). Nothing of the program imports this file.
`docs/kernel.md`. -/
import LeanPython.VM.KernelAttr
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
            odd := fun e k p pk u w dw => (d.odd e k p pk u w dw).imp fun t h => ⟨(loop ..).2 h.1, h.2⟩
            room := fun e s w dw => (d.room e s w dw).imp fun t h => ⟨(room ..).2 h.1, h.2⟩ }
  · intro d
    exact { tables := ⟨d.small, d.find, d.push, d.set, d.erase⟩, right := d.right, reads := d.reads
            reads_keeps := d.reads_keeps, write := d.write, has := d.has, has_keeps := d.has_keeps, order_keeps := d.order_keeps, let_go := d.let_go, easy := d.easy
            odd := fun e k p pk u w dw => (d.odd e k p pk u w dw).imp fun t h => ⟨(loop ..).1 h.1, h.2⟩
            room := fun e s w dw => (d.room e s w dw).imp fun t h => ⟨(room ..).1 h.1, h.2⟩ }

/-- What `Fields` speaks of besides, for one instance: the class (its kind, what it has by a name), the instance (`own`), its dict. -/
structure Instance (W : Type) where
  kind : W → UInt8 × W
  sought : Nm → W → Value × W
  own : Nm → W → Value × W
  find : Nm → W → Value × W
  next : Dict → Nm → W → Bool × W
  put : Nm → Value → W → USize × W
  /-- `eqHook`. -/
  asks : W → (Value → Value → M Bool) × W
  more : W → W
  held : Value → W → W

/-- The fields of `Fields`, in their order, for any machine. -/
structure Attrs {W R : Type} (m : Memory W R) (i : Instance W) (r : R) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy : Value → Prop) (D : Dict → W → Prop) : Prop where
  dict : Laws m r T Fit Easy D
  kind : ∃ k, (k &&& 1 == 1) = false ∧ (k &&& 2 == 0) = false ∧ (k &&& 4 != 0) = false ∧ ∀ e w, D e w → (i.kind w).1 = k
  kind_keeps : ∀ e w, D e w → D e (i.kind w).2
  bare : ∀ e (n : Nm) w, N n → D e w → (i.sought n w).1 = .unbound
  bare_keeps : ∀ e n w, D e w → D e (i.sought n w).2
  own : ∀ e (n : Nm) v w, N n → D e w → Keyed (pairs e) → look (pairs e) (key n) = some v → (i.own n w).1 = v ∨ (i.own n w).1 = .unbound
  own_keeps : ∀ e n w, D e w → D e (i.own n w).2
  here : ∀ e, T e → e.fwd = none
  find : ∀ e (n : Nm) v w, N n → D e w → Keyed (pairs e) → look (pairs e) (key n) = some v → (i.find n w).1 = v ∨ (i.find n w).1 = .dummy ∧ n.h = hashOf (key n)
  find_keeps : ∀ e n w, D e w → D e (i.find n w).2
  next : ∀ e (n : Nm) w, N n → D e w → Keyed (pairs e) → place e (key n) ≠ none → (i.next e n w).1 = false
  next_keeps : ∀ e n w, D e w → D e (i.next e n w).2
  put : ∀ e (n : Nm) j v w, N n → D e w → Keyed (pairs e) → place e (key n) = some j → Easy (e.vals[j]!) → v ≠ .unbound → Fit v →
    ((i.put n v w).1 = (0 : USize) - 3 ∧ D { e with vals := e.vals.set! j v } (i.put n v w).2) ∨ ((i.put n v w).1 = j.toUSize ∧ D e (i.put n v w).2) ∨
    ((i.put n v w).1 = Dict.unsure ∧ n.h = hashOf (key n) ∧ D e (i.put n v w).2)
  asks : ∀ e w, D e w → (i.asks w).1 = eqv
  asks_keeps : ∀ e w, D e w → D e (i.asks w).2
  more_keeps : ∀ e w, D e w → D e (i.more w)
  held_keeps : ∀ e v w, D e w → D e (i.held v w)

/-- The instance `.obj (.cls c) d p` in the interpreter. -/
def instanceOf (c d : U) (p : Value) : Instance World where
  kind w := ((clsKind c w).val, after (clsKind c) w)
  sought n w := ((mroStr c n.h n.s w).val, after (mroStr c n.h n.s) w)
  own n w := ((ownStr (.obj (.cls c) d p) n.h n.s w).val, after (ownStr (.obj (.cls c) d p) n.h n.s) w)
  find n w := ((dictStr d n.h n.s w).val, after (dictStr d n.h n.s) w)
  next e n w := ((e.nextIs n.h n.s w).val, after (e.nextIs n.h n.s) w)
  put n v w := (((privately LeanPython.VM.putAt) d n.h n.s v w).val, after ((privately LeanPython.VM.putAt) d n.h n.s v) w)
  asks w := ((eqHook.get w).val, after eqHook.get w)
  more := after (oneMore (.obj (.cls c) d p))
  held v := after (held v)
/-- `Machine.Reads`, for what is said of a class: its kind is read of its record (`clsKind_state`). The other reads of `Instance` look a name up, and note where they found it. -/
class KindReads {W : Type} (i : U → U → Value → Instance W) : Prop where
  kind : ∀ c d p w, ((i c d p).kind w).2 = w
instance kinds_of : KindReads instanceOf := ⟨fun c _ _ w => clsKind_state c w⟩

theorem fields_iff (c d : U) (p : Value) (N : Nm → Prop) (T : Dict → Prop) (Fit Easy : Value → Prop) (D : Dict → World → Prop) :
    Fields c d p N T Fit Easy D ↔ Attrs interpreter (instanceOf c d p) d N T Fit Easy D :=
  ⟨fun f => ⟨(dicts_iff ..).1 f.dict, f.kind, f.kind_keeps, f.bare, f.bare_keeps, f.own, f.own_keeps, f.here, f.find, f.find_keeps, f.next, f.next_keeps, f.put, f.asks, f.asks_keeps, f.more_keeps, f.held_keeps⟩,
    fun f => ⟨(dicts_iff ..).2 f.dict, f.kind, f.kind_keeps, f.bare, f.bare_keeps, f.own, f.own_keeps, f.here, f.find, f.find_keeps, f.next, f.next_keeps, f.put, f.asks, f.asks_keeps, f.more_keeps, f.held_keeps⟩⟩

-- ------------------------------------------------------------
-- A machine where they hold
-- ------------------------------------------------------------

namespace Model

/-- Cells that hold dicts, names of cells, the exception that waits, and whether something else has the values of the dicts: they are not written in place then. -/
structure State where
  cells : Nat → Dict
  names : Nat → Nat
  pending : Value
  shared : Bool

def State.put (w : State) (r : Nat) (d : Dict) : State := { w with cells := fun u => if u = r then d else w.cells u }

/-- An integer among the keys has the hash `h`: there C gives up the search of a text with that hash, whether it is there or not. -/
def Odd (d : Dict) (h : UInt64) : Prop := ∃ n, .int n ∈ keys (pairs d) ∧ hashOf (.int n) = h

open Classical in
/-- `push` and `eraseAt` are those of the interpreter. The search stops at an integer that has the hash of the text it looks for (`unsure`), as in C, and the loop then finds the place. The
end of an instance runs a program that empties every dict: `Easy` is needed here too. -/
noncomputable def machine : Memory State Nat where
  find d h k := match k with
    | .int _ => match place d k with | some i => i.toUSize | none => Dict.nowhere
    | _ => if Odd d h then Dict.unsure else match place d k with | some i => i.toUSize | none => Dict.nowhere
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
  wait e w := { w with pending := e }
  take w := (w.pending, { w with pending := .none })

/-- The dict has its pairs itself, not in another cell (`fwd`), and what its slots hold ends without running code: those of an instance, `__slots__`, stand in the cell of its attributes, and no pair shows them. -/
def Bare (d : Dict) : Prop := d.fwd = none ∧ ∀ v ∈ d.slots, light v = true
theorem bare_empty : Bare .empty := ⟨rfl, by simp [Dict.empty]⟩
/-- Its tables are as good as the columns; a limit on their size, as in any memory. -/
def Right (d : Dict) : Prop := Cols d ∧ d.vals.size ≤ 0x10000 ∧ Bare d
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

theorem rebuild_fwd (d : Dict) : ((privately LeanPython.VM.Dict.rebuild) d).fwd = d.fwd := by
  show (if d.live == d.vals.size && !d.begun then _ else _ : Dict).fwd = _
  split <;> rfl
theorem push_fwd (d : Dict) (h : UInt64) (k v : Value) (no : d.fwd = none) : (d.push h k v).fwd = none := by
  have either (b : Bool) : (if b = true then (privately LeanPython.VM.Dict.rebuild) d else d).fwd = none := by cases b <;> simp [rebuild_fwd, no]
  show (if (if _ then (privately LeanPython.VM.Dict.rebuild) d else d : Dict).fwd.isSome then _ else (if _ then (privately LeanPython.VM.Dict.rebuild) d else d : Dict).fwd) = none
  rw [either]; rfl
theorem erase_fwd (d : Dict) (i : Nat) (no : d.fwd = none) : (d.eraseAt i).fwd = none := by
  obtain ⟨ks, -, eq⟩ := erase_eq d i
  rw [eq]
  simp only
  split
  · rw [rebuild_fwd]; exact no
  · exact no
theorem rebuild_slots (d : Dict) : ((privately LeanPython.VM.Dict.rebuild) d).slots = d.slots := by
  show (if d.live == d.vals.size && !d.begun then _ else _ : Dict).slots = _
  split <;> rfl
theorem push_bare (d : Dict) (h : UInt64) (k v : Value) (b : Bare d) : Bare (d.push h k v) := by
  refine ⟨push_fwd d h k v b.1, ?_⟩
  have e : (d.push h k v).slots = d.slots := by
    have either (b : Bool) : (if b = true then (privately LeanPython.VM.Dict.rebuild) d else d).slots = d.slots := by cases b <;> simp [rebuild_slots]
    exact either _
  rw [e]; exact b.2
theorem erase_bare (d : Dict) (i : Nat) (b : Bare d) : Bare (d.eraseAt i) := by
  refine ⟨erase_fwd d i b.1, ?_⟩
  obtain ⟨ks, -, eq⟩ := erase_eq d i
  rw [eq]
  simp only
  split
  · rw [rebuild_slots]; exact b.2
  · exact b.2

theorem laws (r : Nat) (names : Nat → Nat) (others : Nat → Dict) : Laws machine r Right (fun _ => True) Easy (Holds r names others) where
  small d t := by have := t.2.1; omega
  find d k _ _ pk := by
    unfold plain at pk
    simp only [machine]
    split
    · exact .inr rfl
    · split
      · exact .inl rfl
      · exact .inr rfl
  push d k v t _ _ _ is _ _ s := ⟨(push_pairs d t.1 _ k v is).2, Nat.le_trans (push_size d _ k v) s, push_bare d _ k v t.2.2⟩
  set d k v i t at_ is _ := ⟨rfl, (set_pairs d t.1 k v i at_ is).2, by simpa using t.2.1, t.2.2⟩
  erase d k i t at_ := ⟨(erase_pairs d t.1 k i at_).2, Nat.le_trans (erase_size d i) t.2.1, erase_bare d i t.2.2⟩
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

/-- There is a dict for all pairs. -/
theorem dict_of (l : Pairs) (is : ∀ x ∈ l, x.2 ≠ .unbound) : ∃ d : Dict, Cols d ∧ pairs d = l ∧ d.vals.size ≤ l.length ∧ Bare d := by
  suffices h : ∀ (l m : Pairs) (d : Dict), Cols d → pairs d = m → d.vals.size ≤ m.length → Bare d → (∀ x ∈ l, x.2 ≠ .unbound) → ∃ d : Dict, Cols d ∧ pairs d = m ++ l ∧ d.vals.size ≤ (m ++ l).length ∧ Bare d by
    simpa using h l [] Dict.empty cols_empty.1 cols_empty.2 (by simp [Dict.empty]) bare_empty is
  intro l
  induction l with
  | nil => intro m d c e s no _; exact ⟨d, c, by simpa using e, by simpa using s, no⟩
  | cons x l ih =>
    intro m d c e s no is
    obtain ⟨a, b⟩ := push_pairs d c (hashOf x.1) x.1 x.2 (is x (by simp))
    have := push_size d (hashOf x.1) x.1 x.2
    obtain ⟨d', c', e', s', no'⟩ := ih (m ++ [x]) _ b (by rw [a, e]) (by simp; omega) (push_bare d _ _ _ no) fun y h => is y (by simp [h])
    exact ⟨d', c', by simpa using e', by simpa using s', no'⟩

open Classical in
/-- An instance whose attributes are in the cell `r`, of a class that has nothing by any name. The first look gives up, and a write only tells the place, when `shared`
says so. **Where an integer has the hash of the name, C gives up** (`Odd`), as in the interpreter. -/
noncomputable def instance_ (r : Nat) : Instance State where
  kind w := (2, w)
  sought _ w := (.unbound, w)
  own n w := (if w.shared ∨ Odd (w.cells r) n.h then .unbound else (look (pairs (w.cells r)) (key n)).getD .unbound, w)
  find n w := (if n.h = hashOf (key n) ∧ Odd (w.cells r) n.h then .dummy else (look (pairs (w.cells r)) (key n)).getD .unbound, w)
  next e n w := (decide (place e (key n) = none ∧ e.vals.size < e.ks.size ∧ e.ks[e.vals.size]! = key n), w)
  put n v w := if n.h = hashOf (key n) ∧ Odd (w.cells r) n.h then (Dict.unsure, w) else match place (w.cells r) (key n) with
    | some i => if w.shared then (i.toUSize, w) else ((0 : USize) - 3, w.put r { w.cells r with vals := (w.cells r).vals.set! i v })
    | none => (Dict.nowhere, w)
  asks w := (eqv, w)
  more w := w
  held _ w := w

/-- **The laws of attributes hold there too**, whatever the names, whether the dict is written in place or not. -/
theorem attrs (r : Nat) (names : Nat → Nat) (others : Nat → Dict) : Attrs machine (instance_ r) r (fun _ => True) Right (fun _ => True) Easy (Holds r names others) where
  dict := laws r names others
  kind := ⟨2, by decide, by decide, by decide, fun _ _ _ => rfl⟩
  kind_keeps _ _ h := h
  bare _ _ _ _ _ := rfl
  bare_keeps _ _ _ h := h
  own e n v w _ h _ l := by simp only [instance_, h.1, l]; split <;> simp
  own_keeps _ _ _ h := h
  here _ t := t.2.2.1
  find e n v w _ h _ l := by
    simp only [instance_, h.1, l]
    split
    · next q => exact .inr ⟨rfl, q.1⟩
    · exact .inl rfl
  find_keeps _ _ _ h := h
  next e n w _ _ _ p := by simp [instance_, p]
  next_keeps _ _ _ h := h
  asks _ _ _ := rfl
  asks_keeps _ _ h := h
  put e n j v w _ h _ at_ _ is _ := by
    obtain ⟨rfl, t, rest⟩ := h
    simp only [instance_, at_]
    split
    · next q => exact .inr <| .inr ⟨rfl, q.1, rfl, t, rest⟩
    by_cases s : w.shared = true
    · rw [ite_eq_left s]; exact .inr <| .inl ⟨rfl, rfl, t, rest⟩
    · rw [ite_eq_right s]
      exact .inl ⟨rfl, by simp [State.put], ⟨(set_pairs _ t.1 _ v j at_ is).2, by simpa using t.2.1, t.2.2⟩, rest.1, fun u ne => by simpa [State.put, ne] using rest.2 u ne⟩
  more_keeps _ _ h := h
  held_keeps _ _ _ h := h

/-- **All the laws hold together**, for two dicts at once with whatever pairs, in one state of the world where `x` and `y` are names of the first and `z` of the second: `Attrs`, with `Laws`, for
each, the other one staying as it is; what `Kept` says of each; and `Waits`. -/
theorem joint_witness (l m : Pairs) (pl : Keyed l) (pm : Keyed m) (vl : ∀ x ∈ l, x.2 ≠ .unbound) (vm : ∀ x ∈ m, x.2 ≠ .unbound) (sl : l.length ≤ 0x10000) (sm : m.length ≤ 0x10000)
    (x y z : Nat) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ (w : State) (r u : Nat) (D E : Dict → State → Prop), w.names x = r ∧ w.names y = r ∧ w.names z = u ∧ r ≠ u ∧
      Attrs machine (instance_ r) r (fun _ => True) Right (fun _ => True) Easy D ∧ Attrs machine (instance_ u) u (fun _ => True) Right (fun _ => True) Easy E ∧
      (∃ d, D d w ∧ Cols d ∧ Keyed (pairs d) ∧ pairs d = l) ∧ (∃ d, E d w ∧ Cols d ∧ Keyed (pairs d) ∧ pairs d = m) ∧
      (∀ d t, D d t → pairs (t.cells u) = m ∧ t.names = w.names) ∧ (∀ d t, E d t → pairs (t.cells r) = l ∧ t.names = w.names) ∧ ∀ e w, (machine.take (machine.wait e w)).1 = e := by
  obtain ⟨d, cd, ed, sd, nd⟩ := dict_of l vl
  obtain ⟨e, ce, ee, se, ne⟩ := dict_of m vm
  let w : State := { cells := fun u => if u = 0 then d else e, names := fun n => if n = z then 1 else 0, pending := .none, shared := true }
  refine ⟨w, 0, 1, Holds 0 w.names w.cells, Holds 1 w.names w.cells, by simp [w, xz], by simp [w, yz], by simp [w], by decide, attrs .., attrs .., ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · exact ⟨d, ⟨by simp [w], ⟨cd, by omega, nd⟩, rfl, fun _ _ => rfl⟩, cd, ed ▸ pl, ed⟩
  · exact ⟨e, ⟨by simp [w], ⟨ce, by omega, ne⟩, rfl, fun _ _ => rfl⟩, ce, ee ▸ pm, ee⟩
  · exact fun _ t h => ⟨by rw [h.2.2.2 1 (by decide)]; simpa [w] using ee, h.2.2.1⟩
  · exact fun _ t h => ⟨by rw [h.2.2.2 0 (by decide)]; simpa [w] using ed, h.2.2.1⟩
end Model
end LeanPython.VM.Kernel
