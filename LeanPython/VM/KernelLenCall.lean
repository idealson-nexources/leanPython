/- `len` of a list from what the C of `lenOne` gives (`KernelLen.lean`): a client no longer asks that the array read in the cell of a list is the list that is told (`Any.Core.holds`). `docs/native-length.md`.
Nothing of the program imports this file. -/
import LeanPython.VM.KernelLen
import LeanPython.VM.KernelGround
set_option autoImplicit false
namespace LeanPython.VM.Kernel
open M

/-- Where a call of `lenOne` begins: the memory, the function that it was given, the value. -/
structure Entry where
  mem : C.Mem
  fn : BitVec 64
  x : BitVec 64

/-- **What the C of `len` gives**, for the size `n`: it comes to an end, with a `Value.int` that stands for `n`. -/
def Entry.Gives (out : C.Calls) (Big : C.Mem → BitVec 64 → Nat → Prop) (e : Entry) (n : Nat) : Prop :=
  ∃ v m', C.calls C.functions out 8 C.lenList [.ptr e.fn 0, .ptr e.x 0] e.mem = some (v, m') ∧ C.IsInt Big m' v n
/-- **The memory holds a list of `n` items**: the shape of what the call finds, and what is asked then of the functions of other files. Nothing is said of the items. -/
def Entry.Lists (out : C.Calls) (Big : C.Mem → BitVec 64 → Nat → Prop) (e : Entry) (n : Nat) : Prop :=
  ∃ r a, C.Shape e.mem e.fn e.x r a (BitVec.ofNat 64 n) ∧ C.Outside out Big e.mem e.fn e.x r a (BitVec.ofNat 64 n)
theorem Entry.Lists.gives {out : C.Calls} {Big : C.Mem → BitVec 64 → Nat → Prop} {e : Entry} {n : Nat} (h : e.Lists out Big n) (short : n < 2 ^ 63) : e.Gives out Big n := by
  obtain ⟨r, a, s, o⟩ := h
  have is : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have := C.len_right o s 0 (by omega)
  rwa [is] at this

/-- **What stands for the reading of a list**, where its C is known. `at_ w r`: the call of `lenOne` with the list `r` in the world `w`; that it is the call in the memory of the program that runs is meant, and said nowhere: see `Model.native_iff`. -/
structure Any.Native {W : Type} (m : Machine W Frame U) (out : C.Calls) (Big : C.Mem → BitVec 64 → Nat → Prop) (at_ : W → U → Entry) (A : Life → W → Prop) : Prop where
  /-- **The compilers**: what the C gives, the program in Lean gives. -/
  emitted : ∀ r w n, (at_ w r).Gives out Big n → (m.rdList r w).1.size = n
  /-- **The memory**: that of a list that is told holds a list of as many items. -/
  shape : ∀ (L : Life) r w, L.isList r → A L w → (L.lists r).size < 2 ^ 63 → (at_ w r).Lists out Big (L.lists r).size
/-- **The laws without `holds`**: those of a machine that reads lists in some way (`read`), and that the reading of this one changes nothing that is told. **Nothing is said of what it reads.** -/
structure Any.Unread {W : Type} (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (b : Base W) (X : Facts) (T : Dict → Prop)
    (Easy : Value → Prop) (A : Life → W → Prop) : Prop where
  laws : ∃ read, Any.Ground { m with rdList := read } k i learn share b X T Easy A
  keeps : ∀ (L : Life) r, Stays (A L) (m.rdList r).next

section
variable {W : Type} {m : Machine W Frame U} {k : Shop W} {i : U → U → Value → Instance W} {learn : U → U → Step W Bool} {share : U → W → W} {b : Base W} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop}
  {A : Life → W → Prop} {out : C.Calls} {Big : C.Mem → BitVec 64 → Nat → Prop} {at_ : W → U → Entry}
/-- They are fewer. -/
theorem Any.Ground.unread (G : Any.Ground m k i learn share b X T Easy A) : Any.Unread m k i learn share b X T Easy A :=
  ⟨⟨m.rdList, by have e : { m with rdList := m.rdList } = m := by cases m; rfl
                 rw [e]; exact G⟩, G.holds_keeps⟩
/-- **As many items are read as are told**, from the C. -/
theorem Any.Native.size (N : Any.Native m out Big at_ A) (L : Life) (r : U) (w : W) (is : L.isList r) (h : A L w) (short : (L.lists r).size < 2 ^ 63) : (m.rdList r w).1.size = (L.lists r).size :=
  N.emitted r w _ ((N.shape L r w is h short).gives short)
/-- **What `holds` said, and more, gives `shape`**: if the memory is that of a list, of any number of items, and the C gives what Lean gives, then the number is the one that is told. So who believed `holds` of the program that runs, and that its memory is right, believed `shape`. `valid` has `C.Shape.open_` in it: that no C code of an extension holds the list, which `holds` did not ask. -/
theorem shape_of_holds (holds : ∀ (L : Life) r w, L.isList r → A L w → (m.rdList r w).1 = L.lists r) (emitted : ∀ r w n, (at_ w r).Gives out Big n → (m.rdList r w).1.size = n)
    (valid : ∀ (L : Life) r w, L.isList r → A L w → ∃ n, n < 2 ^ 63 ∧ (at_ w r).Lists out Big n) : Any.Native m out Big at_ A := ⟨emitted, fun L r w is h _ => by
  obtain ⟨n, short, l⟩ := valid L r w is h
  have := emitted r w n (l.gives short)
  rw [holds L r w is h] at this
  rwa [this]⟩
end

-- ------------------------------------------------------------
-- The interpreter
-- ------------------------------------------------------------

/-- What is asked of the compilers, said of `lenOne` and of the C function that Lean writes for it. -/
def Emitted (out : C.Calls) (Big : C.Mem → BitVec 64 → Nat → Prop) (at_ : World → U → Entry) : Prop :=
  ∀ fn r w n, (at_ w r).Gives out Big n → ∃ t, view (lenOne fn (.list r)) w = .ok (.int n) t
theorem emitted_iff {out : C.Calls} {Big : C.Mem → BitVec 64 → Nat → Prop} {at_ : World → U → Entry} : Emitted out Big at_ ↔ ∀ r w n, (at_ w r).Gives out Big n → (python.rdList r w).1.size = n := by
  refine ⟨fun h r w n g => ?_, fun h fn r w n g => ⟨_, by rw [len_list]; exact congrArg (fun k : Nat => End.ok (Value.int k) _) (h r w n g)⟩⟩
  obtain ⟨t, e⟩ := h (fun _ _ => pure .none) r w n g
  rw [len_list] at e
  injection e with e
  injection e with e
  exact Int.ofNat.inj e
abbrev Unread (X : Facts) (T : Dict → Prop) (Easy : Value → Prop) (A : Life → World → Prop) : Prop :=
  Any.Unread python shop instanceOf (fun c d => act (learn c d)) (fun d => after (Dict.shareIn d)) base X T Easy A
abbrev Native (out : C.Calls) (Big : C.Mem → BitVec 64 → Nat → Prop) (at_ : World → U → Entry) (A : Life → World → Prop) : Prop := Any.Native python out Big at_ A

section
variable {read : U → Step World (Array Value)} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} {s t : Stock} {F : Frame → Option Vars} {d : Nat} {fr : Frame}
/-- **`len(e)`**, where `e` gives a list whose size is known: nothing is asked of its items. After `does_len`. -/
theorem does_size {B C D : World → Prop} {p : Nat} {f x : E} {tag : String} {q r : U} {n : Nat} {fn : Array Value → Kw → M Value} (fun_ : Does B (quick evalB fr f) (.bi tag 0 q) C)
    (record : ∀ w, C w → (rdFn q w).val.one = some (lenOne fn)) (record_keeps : Keeps C (rdFn q)) (arg : Does C (quick evalB fr x) (.list r) D) (calls : Calls fr D)
    (size : ∀ w, D w → (rdList r w).val.size = n) (keeps : Keeps D (rdList r)) : Does B (quick evalB fr (.call p f #[x])) (.int n) D := by
  intro w aw
  obtain ⟨w1, one, b1⟩ := fun_ w aw
  obtain ⟨w3, two, c3⟩ := arg _ (record_keeps _ b1)
  have c4 := calls.pos_keeps p _ c3
  have c5 := calls.quiet_keeps _ c4
  have c6 := calls.room_keeps _ c5
  refine ⟨_, ?_, keeps _ c6⟩
  show view (evalB fr (.call p f #[x])) w = _
  rw [call_one_eq fr p f x w w1 _ w3 _ _ tag q (.list r) _ _ one (says_of (rdFn q) _ _ rfl) (record w1 b1) two (says_of attending _ _ (calls.quiet _ c4))
    (says_of stackLow _ _ (calls.room _ c5)), len_list, size _ c6]

variable (R : Any.Runtime (reading read) shop instanceOf (fun c d => act (learn c d)) (fun d => after (Dict.shareIn d)) X T Easy A)
include R
theorem read_calls (on : F fr ≠ none) (s : Stock) : Calls fr (Any.Told A s F d) :=
  let h := Any.held_calls R (s := s) (d0 := d) on
  calls_iff.2 ⟨⟨h.quiet, h.untraced, h.plain, h.quiet_keeps, h.untraced_keeps, h.plain_keeps, h.pos_keeps⟩, h.empty, h.empty_keeps, h.room, h.room_keeps⟩
theorem read_locals (s : Stock) : Locals fr (X.quiet s.isList s.isDict) fun σ => Any.Told A s (opened F fr σ) d :=
  let h := Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d)
  have c (σ) := (read_calls R (d := d) (Any.on_ F fr σ) s).toStill
  locals_iff.2 ⟨fun σ => ⟨fun w h => (c σ).quiet w h, fun w h => (c σ).untraced w h, fun w h => (c σ).plain w h, (c σ).quiet_keeps, (c σ).untraced_keeps, (c σ).plain_keeps, (c σ).pos_keeps⟩, h.place, h.read, h.read_keeps, h.put, h.int⟩
theorem read_grows (on : F fr ≠ none) {r : U} (is : s.isList r) : Grows fr r (X.quiet s.isList s.isDict) fun l => Any.Told A { s with lists := s.lists.at r l } F d :=
  let h := Any.held_grows R (d0 := d) on is
  have c (l) := (read_calls R (d := d) on { s with lists := s.lists.at r l }).toStill
  grows_iff.2 ⟨fun l => ⟨fun w h => (c l).quiet w h, fun w h => (c l).untraced w h, fun w h => (c l).plain w h, (c l).quiet_keeps, (c l).untraced_keeps, (c l).plain_keeps, (c l).pos_keeps⟩, h.closed, h.closed_keeps, h.calm, h.calm_keeps, h.let_go, by have p := h.push; dsimp only [reading] at p; exact p⟩
theorem read_named {n : Nm} {v : Value} (f : X.Finds fr.globals fr.builtins n v) : Named fr n v (Any.Told A s F d) :=
  let h := Any.held_named R (s := s) (F := F) (d0 := d) (fr := fr) rfl rfl f
  named_iff.2 ⟨h.1, h.2, h.3⟩
/-- A variable that holds something. -/
theorem read_loc (s : Stock) {σ : Vars} {j p : Nat} {n : String} {v : Value} (size : j < fr.code.info.slotNames.size) (is : σ j = v) (bound : v ≠ .unbound) :
    Does (Any.Told A s (opened F fr σ) d) (quick evalB fr (.loc j n p)) v (Any.Told A s (opened F fr σ) d) := by
  subst is; exact does_loc (read_locals R s) size bound

variable {out : C.Calls} {Big : C.Mem → BitVec 64 → Nat → Prop} {at_ : World → U → Entry} (N : Native out Big at_ A) (keeps : ∀ (L : Life) r, Keeps (A L) (rdList r))
include N keeps
/-- **`len(e)`, without `holds`.** -/
theorem read_len (on : F fr ≠ none) {r : U} (is : s.isList r) (short : (s.lists r).size < 2 ^ 63) {lenN : Nm} (len : X.Len fr.globals fr.builtins lenN) {e : E} (p q : Nat)
    (arg : Does (Any.Told A s F d) (quick evalB fr e) (.list r) (Any.Told A s F d)) :
    Does (Any.Told A s F d) (quick evalB fr (.call p (.glob lenN q) #[e])) (.int (s.lists r).size) (Any.Told A s F d) := by
  obtain ⟨tag, c, f, general, finds, rec, one⟩ := len
  exact does_size (does_glob rfl (read_named R finds)) (fun w ⟨_, a, _⟩ => by rw [show (rdFn c w).val = f from R.record _ c f w rec a]; exact one)
    (Any.held_keeps fun L => R.record_keeps L c) arg (read_calls R on s) (fun w ⟨_, a, _⟩ => N.size _ r w is a short) (Any.held_keeps fun L => keeps L r)
end

-- ------------------------------------------------------------
-- A call, and a client
-- ------------------------------------------------------------

section
variable {read : U → Step World (Array Value)} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} {s t : Stock} {F : Frame → Option Vars} {d : Nat}
theorem still_python {fr : Frame} {P : World → Prop} (h : Any.Still (reading read) fr P) : Any.Still python fr P := ⟨h.quiet, h.untraced, h.plain, h.quiet_keeps, h.untraced_keeps, h.plain_keeps, h.pos_keeps⟩
theorem leaves_python {fr : Frame} {P : World → Prop} (h : Any.Leaves (reading read) fr P) : Any.Leaves python fr P := ⟨h.look, h.pos, h.leave, h.drop, h.back, h.go, h.other, h.wait⟩
theorem enters_python {r : U} {args : Array Value} {d : Nat} {fr : Frame} {K K' Q : World → Prop} {w : World} (h : Any.Enters (reading read) r args d fr K K' Q w) : Any.Enters python r args d fr K K' Q w :=
  ⟨h.opened, still_python h.still, still_python h.still', h.ended, h.alone, leaves_python h.calm, h.look, h.traced, h.back, h.back', leaves_python h.kept⟩
/-- **A call whose body ends by a value**, from the laws of any machine that reads lists in some way. After `makes_call`. -/
theorem read_call (R : Any.Runtime (reading read) shop instanceOf (fun c d => act (learn c d)) (fun d => after (Dict.shareIn d)) X T Easy A) {f : U} {fd : FuncData} {args : Array Value} {v : Value} (fn : X.funcs f = some fd) (usual : Usual fd.code.info args.size)
    (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (room : d < X.limit)
    (body : ∀ fr, F fr = none → fr.code = fd.code → fr.globals = fd.globals → fr.builtins = fd.builtins → let K := fun s => Any.Told A s (opened F fr (Vars.of args)) (d + 1)
      Does (K s) (bodyFrom fr fr.code.body 0) v (K t)) :
    Does (Any.Told A s F d) (callFunc f args #[]) v (Any.Told A t F d) := by
  intro w hw
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := Any.held_enters R fn usual fits hw room
  have on : opened F fr (Vars.of args) fr ≠ none := Any.on_ F fr _
  have en (t : Stock) := enters_iff.2 (enters_python (enters t (Any.Told A t (opened F fr (Vars.of args)) (d + 1)) (fun u h => ⟨_, h⟩) (Any.held_calls R on).toStill))
  obtain ⟨w1, w2, us, op, deep, lim, start⟩ := (en s).opened
  obtain ⟨u, run, ut⟩ := body fr no fc fg fb _ ((en s).still.untraced_keeps _ start)
  obtain ⟨z, all, deep', back⟩ := call_in_at f args #[] fr d v _ _ (Any.Past A t F fr) (en t).still (en t).still' w w1 w2 us op deep lim start u run ut ⟨_, _, ut⟩ (en t).ended
    (fun w => (R.written d w).1) (en t).look (en t).back (en t).calm
  exact ⟨z, all, Any.held_again R no deep' back⟩

/-- **`def count(xs): return len(xs)`, from its call, without `holds`**: for a list that is told, of fewer than 2^63 items, it gives as many as are told. -/
theorem count_call (H : Unread X T Easy A) {out : C.Calls} {Big : C.Mem → BitVec 64 → Nat → Prop} {at_ : World → U → Entry} (N : Native out Big at_ A) {f r : U} {fd : FuncData} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 1) (size : 0 < fd.code.info.slotNames.size)
    (room : d < X.limit) (is : s.isList r) (short : (s.lists r).size < 2 ^ 63) {lenN : Nm} (len : X.Len fd.globals fd.builtins lenN) {p q p' : Nat} {nx : String} {lines : Array Nat} {susp : Bool}
    (code : fd.code.body = .mk #[.ret (.call p (.glob lenN q) #[.loc 0 nx p'])] lines susp) :
    Does (Any.Told A s F d) (callFunc f #[.list r] #[]) (.int (s.lists r).size) (Any.Told A s F d) := by
  obtain ⟨⟨read, G⟩, keeps⟩ := H
  have R := runtime_reading G
  refine read_call R fn usual (Any.one_fit (.list is)) room fun fr no fc fg fb => ?_
  have on := Any.on_ F fr (Vars.of #[.list r])
  have still := (read_calls R (d := d + 1) on s).toStill
  rw [fc, code]
  intro _ w hw
  obtain ⟨t, run, ht⟩ := read_len R N keeps on is short (fg ▸ fb ▸ len) p q (read_loc R s (j := 0) (n := nx) (p := p') (by rw [fc]; exact size) (v := .list r) rfl nofun) _ (still.pos_keeps lines[0]! _ (still.quiet_keeps _ hw))
  exact ⟨_, body_ret fr _ lines susp 0 (by simp) _ rfl w _ t _ _ (says_of attending _ _ (still.quiet _ hw)) run (says_of attending _ _ (still.quiet _ ht)), still.quiet_keeps _ ht⟩
end

-- ------------------------------------------------------------
-- A machine where all of it is true, and `holds` is not
-- ------------------------------------------------------------

namespace Model
open _root_.LeanPython.VM.Kernel.C (Mem V)
/-- The memory of a call with a list of `n` items: the function at 2, the value at 4, the cell at 6, the array at 8, with these counts. -/
def memory (cf cx cr ca : BitVec 32) (n : BitVec 64) : Mem := fun o k =>
  if o = 2 then (if k = 0 then some (.int (cf.signExtend 64)) else none)
  else if o = 4 then (if k = 0 then some (.int (cx.signExtend 64)) else if k = 7 then some (.int 12) else if k = 8 then some (.ptr 6 0) else none)
  else if o = 6 then (if k = 0 then some (.int (cr.signExtend 64)) else if k = 6 then some (.int 0) else if k = 8 then some (.ptr 8 0) else none)
  else if o = 8 then (if k = 0 then some (.int (ca.signExtend 64)) else if k = 8 then some (.int n) else none)
  else none
theorem memory_shape (cf cx cr ca : BitVec 32) (n : BitVec 64) : C.Shape (memory cf cx cr ca n) 2 4 6 8 n where
  closure := ⟨cf, rfl⟩
  value := ⟨cx, rfl⟩
  tag := rfl
  cell := rfl
  held := ⟨cr, rfl⟩
  open_ := ⟨0, rfl, by decide⟩
  array := rfl
  shared := ⟨ca, rfl⟩
  size := rfl
  even := by decide
  room := ⟨10, 12, by decide, ⟨by decide, by decide, rfl⟩, by decide, by decide, rfl⟩
  apart := by decide
open Classical in
/-- An allocator: it gives what is free, if something is. -/
noncomputable def allocator (m : Mem) : BitVec 64 := if h : ∃ i, C.Free m i then h.choose else 0
theorem allocator_free (m : Mem) (h : ∃ i, C.Free m i) : C.Free m (allocator m) := by unfold allocator; rw [dite_eq_left h]; exact h.choose_spec
noncomputable abbrev elsewhere : C.Calls := C.runtime allocator allocator
/-- A list of 2^63 items or more has no memory. -/
def entry (n : Nat) : Entry := ⟨if n < 2 ^ 63 then memory 0 2 1 1 (BitVec.ofNat 64 n) else fun _ _ => none, 2, 4⟩
theorem entry_lists {n : Nat} (short : n < 2 ^ 63) : (entry n).Lists elsewhere C.big n := by
  unfold entry; rw [ite_eq_left short]
  have h := memory_shape 0 2 1 1 (BitVec.ofNat 64 n)
  exact ⟨_, _, h, C.outside_runtime allocator_free allocator_free h (by intro p k; nofun)⟩
theorem stands_one {m : Mem} {i : BitVec 64} {n n' : Nat} (a : C.Stands C.big m i n) (b : C.Stands C.big m i n') : n = n' := by
  rcases a with ⟨o, a⟩ | ⟨o, x, a, rfl⟩ <;> rcases b with ⟨o', b⟩ | ⟨o', y, b, rfl⟩
  · omega
  · rw [o] at o'; exact absurd o' (by decide)
  · rw [o] at o'; exact absurd o' (by decide)
  · rw [a] at b; injection b with b; injection b with b; rw [b]
theorem gives_one {e : Entry} {n n' : Nat} (a : e.Gives elsewhere C.big n) (b : e.Gives elsewhere C.big n') : n = n' := by
  obtain ⟨v, m, run, p, i, rfl, _, at_, s⟩ := a
  obtain ⟨v', m', run', p', i', e, _, at', s'⟩ := b
  rw [run] at run'; injection run' with run'; injection run' with h1 h2
  subst h2; subst h1; injection e with h; subst h
  rw [at_] at at'; injection at' with at'; injection at' with h; subst h
  exact stands_one s s'
theorem entry_gives {n n' : Nat} (g : (entry n).Gives elsewhere C.big n') : n = n' := by
  by_cases short : n < 2 ^ 63
  · exact gives_one ((entry_lists short).gives short) g
  · obtain ⟨v, m', run, _⟩ := g
    unfold entry at run; rw [ite_eq_right short] at run
    cases (show C.calls C.functions elsewhere 8 C.lenList [.ptr 2 0, .ptr 4 0] (fun _ _ => none) = none from rfl).symm.trans run

/-- `emitted` with a memory that is made for it: **no hypothesis at all**, of any machine. -/
theorem emitted_made {W : Type} (m : Machine W Frame U) (r : U) (w : W) (n : Nat) (g : (entry (m.rdList r w).1.size).Gives elsewhere C.big n) : (m.rdList r w).1.size = n := entry_gives g
/-- **What `Native` says in the logic**: that as many items are read as are told, and no more. `out`, `Big` and `at_` are free: nothing ties `at_` to the memory of the program that runs, and the memory of a list with the size that is read (`entry`) will do.
So a theorem that asks `Native` is one that asks `holds` of the sizes alone; that `at_` is the real memory is said in words, not in Lean. -/
theorem native_iff {W : Type} {m : Machine W Frame U} {A : Life → W → Prop} :
    (∃ out Big at_, Any.Native m out Big at_ A) ↔ ∀ (L : Life) r w, L.isList r → A L w → (L.lists r).size < 2 ^ 63 → (m.rdList r w).1.size = (L.lists r).size :=
  ⟨fun ⟨_, _, _, N⟩ L r w is h short => N.size L r w is h short,
    fun h => ⟨elsewhere, C.big, fun w r => entry (m.rdList r w).1.size, fun r w n g => emitted_made m r w n g, fun L r w is a short => by rw [h L r w is a short]; exact entry_lists short⟩⟩

variable (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (X : Facts) (ve : U) (args : Array Value)
/-- The machine of `ground`, but it reads the items of a list from the last to the first. -/
noncomputable def backwards : Machine Store Frame U := { running X names ve args with rdList := fun r w => ((w.lists r).reverse, w) }
include apart
/-- **All that is asked is true at once** of this machine and of these worlds: the laws without `holds`, what the C gives, the shape of the memory. -/
theorem unread_ground : Any.Unread (backwards names X ve args) (makes X names) (member X) (fun _ _ w => (false, w)) (fun _ => id) (idle X names ve args) X Right (light · = true) (Tells X names) ∧
    Any.Native (backwards names X ve args) elsewhere C.big (fun w r => entry (w.lists r).size) (Tells X names) := by
  have G := ground names apart X ve args
  have lists (L : Life) (r : U) (w : Store) (is : L.isList r) (h : Tells X names L w) : w.lists r = L.lists r := G.holds L r w is h
  refine ⟨⟨⟨(running X names ve args).rdList, ?_⟩, fun _ _ _ h => h⟩, fun r w n g => ?_, fun L r w is h short => ?_⟩
  · have e : { backwards names X ve args with rdList := (running X names ve args).rdList } = running X names ve args := by unfold backwards; generalize running X names ve args = m; cases m; rfl
    rw [e]; exact G
  · show (w.lists r).reverse.size = n
    rw [Array.size_reverse]; exact entry_gives g
  · rw [lists L r w is h]; exact entry_lists short
/-- **And `holds` is false there**: it does not follow. The list `[1, 2]` is told, `[2, 1]` is read, and `len` is right. -/
theorem holds_not : ∃ (L : Life) (r : U) (w : Store), Tells X names L w ∧ L.isList r ∧ (L.lists r).size = 2 ∧ ((backwards names X ve args).rdList r w).1.size = (L.lists r).size ∧ ((backwards names X ve args).rdList r w).1 ≠ L.lists r := by
  let L : Life := { lists := fun _ => #[], cells := fun _ => .empty, isList := fun _ => False, isDict := fun _ => False, excs := fun _ => none, frames := fun _ => none, depth := 0, left := 1023 }
  let w : Store := { lists := fun _ => #[], cells := fun _ => .empty, held := fun _ => .none, vars := fun _ => Vars.of #[], made := 0, frames := 0, depth := 0, pending := .none, handled := .none, excs := fun _ => none, ticks := 0, alert := false }
  have start : Tells X names L w :=
    ⟨⟨⟨rfl, fun _ _ => rfl, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h), fun _ h => h.elim False.elim (·.elim False.elim fun h => absurd rfl h), fun _ h => h.elim, fun _ _ h => nomatch h⟩,
      ⟨rfl, rfl, rfl, .inl rfl⟩, fun _ => False, fun _ => False, fun _ => False, ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ _ h => h.elim⟩, ⟨fun _ h => h, fun _ h => h, fun _ h => absurd rfl h⟩, fun _ h => h.elim False.elim (·.elim False.elim False.elim),
      fun _ _ h => (nomatch h), fun _ h => h.elim, (fun _ h => nomatch h), nofun, nofun⟩
  have t := (ground names apart X ve args).list_ L #[.int 1, .int 2] w start (fun v m => by
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> exact .small rfl)
  have told : (L.list ((makes X names).cell #[.int 1, .int 2] w).1 #[.int 1, .int 2]).lists ((makes X names).cell #[.int 1, .int 2] w).1 = #[.int 1, .int 2] := Heap.at_same ..
  have read := (ground names apart X ve args).holds _ ((makes X names).cell #[.int 1, .int 2] w).1 _ (Or.inr rfl) t
  have back : ((backwards names X ve args).rdList ((makes X names).cell #[.int 1, .int 2] w).1 ((makes X names).cell #[.int 1, .int 2] w).2).1 = #[.int 2, .int 1] :=
    (congrArg Array.reverse (read.trans told)).trans (by simp)
  refine ⟨_, _, _, t, .inr rfl, congrArg Array.size told, ?_, ?_⟩
  · rw [back]; exact (congrArg Array.size told).symm
  · rw [back]; intro e; have := e.trans told; injection this with this; injection this with this; injection this with this; cases this
end Model
end LeanPython.VM.Kernel
