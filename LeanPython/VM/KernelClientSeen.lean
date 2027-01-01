import LeanPython.VM.KernelClientModel
set_option autoImplicit false
/-! Of the predicates on worlds that obey the laws of a call (`CallLaws`, `NewFrame`, `Follows`, `Undisturbed`), the largest one: it is told by what the steps of a call read (`Any.Always`, `Any.Smooth`). `Spares` is not among these: it is asked of more worlds the larger the predicate (`Model.spares_lost`). It asks much more than one call needs: `KernelClientRun.lean` asks of the steps of that call alone. `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M

section
variable {W : Type} (p : CallPrims W) (X : Facts)
/-- **What the primitives answer in one world**: all that `CallLaws` and `NewFrame` say of an answer, and nothing of the worlds after. -/
structure Any.Seen (L : Life) (w : W) : Prop where
  quiet : (p.attending w).1 = false
  untraced : (p.tracing w).1 = false
  plain : ∀ fr, L.frames fr ≠ none → (p.frameObj fr w).1 = false
  empty : ∀ f n, Running L → (p.args f n w).1 = #[]
  room : Running L → (p.stackLow w).1 = false
  usual : ∀ r fd args, X.funcs r = some fd → Usual fd.code.info args.size → (p.usual r args w).1 = true
  opens : ∀ r fd args, X.funcs r = some fd → Usual fd.code.info args.size → (∀ v ∈ args, X.quiet L.isList L.isDict v) → let o := (p.opened r args w).1
    L.frames o = none ∧ o.code = fd.code ∧ o.globals = fd.globals ∧ o.builtins = fd.builtins
  fresh : ∀ r fd args, X.funcs r = some fd → Usual fd.code.info args.size → (∀ v ∈ args, X.quiet L.isList L.isDict v) → ¬ L.isList (p.opened r args w).1.locals.ref
  deep : (p.deep w).1 = L.depth
  limit : (p.limit w).1 = X.limit
  clean : ∀ fr, L.frames fr ≠ none → (p.dropped fr w).1 = .clean
  var : ∀ fr σ i, L.frames fr = some σ → i < fr.code.info.slotNames.size → (p.get fr i w).1 = σ i
  glob : ∀ (fr : Frame) n v, X.names fr.globals n = some v → (p.look fr.globals n w).1 = v
  built : ∀ (fr : Frame) n v, X.names fr.builtins n = some v → (p.look fr.builtins n w).1 = v
  record : ∀ r f, X.records r = some f → (p.rdFn r w).1 = f
  unopened : ∀ r, Running L → L.isList r → (p.listOpen w).1 = false
  calm : ∀ r, Running L → L.isList r → (p.hailed w).1 = false

/-- **The steps of such a call**, each with what is told after it: those of `CallLaws`, and an `append` that wrote and left the flag. -/
inductive Any.Moves : Life → W → Life → W → Prop
  | attending (L w) : Moves L w L (p.attending w).2
  | pos (L w n) : Moves L w L (p.setPos n w)
  | args (L w f n) : Running L → Moves L w L (p.args f n w).2
  | stackLow (L w) : Running L → Moves L w L (p.stackLow w).2
  | opened (L w r fd args) : X.funcs r = some fd → Usual fd.code.info args.size → (∀ v ∈ args, X.quiet L.isList L.isDict v) → Moves L w (L.frame (p.opened r args w).1 (Vars.of args)) (p.opened r args w).2
  | deepen (L : Life) (w d) : Moves L w { L with depth := d } (p.deepen d w)
  | enter (L : Life) (w fr) : L.frames fr ≠ none → L.host = none → L.begun = none → L.now = none → Moves L w L (p.enter fr w)
  | leave (L : Life) (w fr) : L.frames fr ≠ none → L.now = none → Moves L w L (p.leave fr w)
  | dropped (L : Life) (w fr) : L.frames fr ≠ none → Moves L w L (p.dropped fr w).2
  | forget (L : Life) (w fr) : Moves L w { L with frames := closed L.frames fr } w
  | glob (L w) (fr : Frame) (n) : Moves L w L (p.look fr.globals n w).2
  | built (L w) (fr : Frame) (n) : Moves L w L (p.look fr.builtins n w).2
  | hailed (L : Life) (w r) : Running L → L.isList r → Moves L w L (p.hailed w).2
  | endNone (L : Life) (w r) : Running L → L.isList r → Moves L w L (p.endNone w)
  | push (L : Life) (w r v t) : L.isList r → X.quiet L.isList L.isDict v → (L.lists r).size < 0x20000 → Any.Shelved p (fun _ _ => True) L w → p.push r v w t → p.wrote r ((L.lists r).push v) w t → Any.FlagStays p w t →
      Moves L w (L.list r ((L.lists r).push v)) t
/-- Some of these steps, one after another. -/
inductive Any.Way : Life → W → Life → W → Prop
  | here (L w) : Way L w L w
  | step {L w M v N u} : Any.Moves p X L w M v → Way M v N u → Way L w N u
/-- **From `w`, whatever steps of a call are taken, in any order and number, the primitives answer as they should.** It speaks of no predicate, and of the machine alone.
**Much is asked**: the number of steps has no bound, so that a signal long after the call makes it false; a frame that was dropped has to read as before, for its handle is a name and not an address; `args` and `look` are asked of any value and any cell, where the C would read what is not there. -/
def Any.Always (L : Life) (w : W) : Prop := ∀ M v, Any.Way p X L w M v → Any.Seen p X M v

variable {p X}
/-- **No answer speaks of what a list holds**: what is told of the lists may be changed at will. -/
theorem Any.Seen.any_lists {L : Life} {w : W} (h : Any.Seen p X L w) (H : Heap) : Any.Seen p X { L with lists := H } w :=
  ⟨h.quiet, h.untraced, h.plain, h.empty, h.room, h.usual, h.opens, h.fresh, h.deep, h.limit, h.clean, h.var, h.glob, h.built, h.record, h.unopened, h.calm⟩
/-- And of a machine that gives the same answers, but where the lists are read, written, or owed otherwise, it says the same. -/
theorem Any.Seen.any_memory {L : Life} {w : W} (h : Any.Seen p X L w) (content : U → W → Array Value) (rdList : U → Step W (Array Value)) (due : U → W → Bool) (wrote : U → Array Value → W → W → Prop) (push : U → Value → W → W → Prop) :
    Any.Seen { p with content := content, rdList := rdList, due := due, wrote := wrote, push := push } X L w :=
  ⟨h.quiet, h.untraced, h.plain, h.empty, h.room, h.usual, h.opens, h.fresh, h.deep, h.limit, h.clean, h.var, h.glob, h.built, h.record, h.unopened, h.calm⟩
theorem Any.Always.seen {L : Life} {w : W} (h : Any.Always p X L w) : Any.Seen p X L w := h _ _ (.here L w)
theorem Any.Always.goes {L M : Life} {w v : W} (h : Any.Always p X L w) (g : Any.Moves p X L w M v) : Any.Always p X M v := fun _ _ y => h _ _ (.step g y)
/-- **`Always` obeys the laws.** Nothing is supposed. -/
theorem Any.always_laws : Any.CallLaws p X (Any.Always p X) where
  quiet _ _ h := h.seen.quiet
  quiet_keeps L w h := h.goes (.attending L w)
  untraced _ _ h := h.seen.untraced
  plain _ fr _ on h := h.seen.plain fr on
  pos L n w h := h.goes (.pos L w n)
  empty _ f n _ on h := h.seen.empty f n on
  empty_keeps L f n on w h := h.goes (.args L w f n on)
  room _ _ on h := h.seen.room on
  room_keeps L on w h := h.goes (.stackLow L w on)
  usual _ r fd args _ fn us h := h.seen.usual r fd args fn us
  opens L r fd args w fn us fits h := let ⟨a, b, c, d⟩ := h.seen.opens r fd args fn us fits; ⟨a, b, c, d, h.goes (.opened L w r fd args fn us fits)⟩
  deep _ _ h := h.seen.deep
  limit _ _ h := h.seen.limit
  deepen L d w h := h.goes (.deepen L w d)
  enter L fr on a b c w h := h.goes (.enter L w fr on a b c)
  leave L fr on a w h := h.goes (.leave L w fr on a)
  dropped L fr w on h := ⟨h.seen.clean fr on, h.goes (.dropped L w fr on)⟩
  forget L fr w h := h.goes (.forget L w fr)
  var _ fr σ i _ on size h := h.seen.var fr σ i on size
  glob _ fr n v _ f h := h.seen.glob fr n v f
  glob_keeps L fr n w h := h.goes (.glob L w fr n)
  built _ fr n v _ f h := h.seen.built fr n v f
  built_keeps L fr n w h := h.goes (.built L w fr n)
  record _ r f _ e h := h.seen.record r f e
  unopened _ r _ on is h := h.seen.unopened r on is
  calm _ r _ on is h := h.seen.calm r on is
  calm_keeps L r on is w h := h.goes (.hailed L w r on is)
  let_go L r on is w h := h.goes (.endNone L w r on is)
theorem Any.always_frame : Any.NewFrame p X (Any.Always p X) := fun _ r fd args _ fn us fits h => h.seen.fresh r fd args fn us fits
/-- It follows an `append`: that is one of the steps. -/
theorem Any.always_given (memory : ∀ c a w, p.due c w = false → a.size ≤ 0x20000 → ∃ v, p.wrote c a w v) : Any.Given p X (Any.Always p X) where
  laws := Any.always_laws
  memory := memory
  follows L r v w t is fits short h run wrote flag := h.2.1.goes (.push L w r v t is fits short ⟨h.1, trivial, h.2.2⟩ run wrote flag)
/-- What obeys the laws goes along with each of the steps. -/
theorem Any.keeps_goes {A : Life → W → Prop} (G : Any.Given p X A) {L M : Life} {w v : W} (h : A L w) (g : Any.Moves p X L w M v) : A M v := by
  have R := G.laws
  cases g with
  | attending => exact R.quiet_keeps _ _ h
  | pos n => exact R.pos _ n _ h
  | args f n on => exact R.empty_keeps _ f n on _ h
  | stackLow on => exact R.room_keeps _ on _ h
  | opened r fd args fn us fits => exact (R.opens _ r fd args _ fn us fits h).2.2.2.2
  | deepen d => exact R.deepen _ d _ h
  | enter fr on a b c => exact R.enter _ fr on a b c _ h
  | leave fr on a => exact R.leave _ fr on a _ h
  | dropped fr on => exact (R.dropped _ fr _ on h).2
  | forget fr => exact R.forget _ fr _ h
  | glob fr n => exact R.glob_keeps _ fr n _ h
  | built fr n => exact R.built_keeps _ fr n _ h
  | hailed r on is => exact R.calm_keeps _ r on is _ h
  | endNone r on is => exact R.let_go _ r on is _ h
  | push r v t is fits short s run wrote flag => exact G.follows _ r v _ _ is fits short ⟨s.1, h, s.2.2⟩ run wrote flag
theorem Any.keeps_way {A : Life → W → Prop} (G : Any.Given p X A) {L M : Life} {w v : W} (h : A L w) (y : Any.Way p X L w M v) : A M v := by
  induction y with
  | here => exact h
  | step g _ ih => exact ih (Any.keeps_goes G h g)
/-- **It is the largest**: whatever obeys the laws holds only where `Always` does. `Spares` is not among these laws. -/
theorem Any.always_most {A : Life → W → Prop} (G : Any.Given p X A) (fresh : Any.NewFrame p X A) {L : Life} {w : W} (h : A L w) : Any.Always p X L w := fun L w y => by
  have R := G.laws
  replace h := Any.keeps_way G h y
  exact {
    quiet := R.quiet L w h, untraced := R.untraced L w h, plain := fun fr on => R.plain L fr w on h, empty := fun f n on => R.empty L f n w on h, room := fun on => R.room L w on h
    usual := fun r fd args fn us => R.usual L r fd args w fn us h, opens := fun r fd args fn us fits => let ⟨a, b, c, d, _⟩ := R.opens L r fd args w fn us fits h; ⟨a, b, c, d⟩
    fresh := fun r fd args fn us fits => fresh L r fd args w fn us fits h, deep := R.deep L w h, limit := R.limit L w h, clean := fun fr on => (R.dropped L fr w on h).1
    var := fun fr σ i on size => R.var L fr σ i w on size h, glob := fun fr n v f => R.glob L fr n v w f h, built := fun fr n v f => R.built L fr n v w f h
    record := fun r f e => R.record L r f w e h, unopened := fun r on is => R.unopened L r w on is h, calm := fun r on is => R.calm L r w on is h }
/-- So it is the same to ask for some `A`, and to ask that the primitives answer as they should from there on. -/
theorem Any.always_iff (memory : ∀ c a w, p.due c w = false → a.size ≤ 0x20000 → ∃ v, p.wrote c a w v) {L : Life} {w : W} : (∃ A, Any.Given p X A ∧ Any.NewFrame p X A ∧ A L w) ↔ Any.Always p X L w :=
  ⟨fun ⟨_, g, f, h⟩ => Any.always_most g f h, fun h => ⟨_, Any.always_given memory, Any.always_frame, h⟩⟩

variable (p X) in
/-- **From `w`, whatever steps of a call are taken, nothing from outside comes during an `append`**: `Undisturbed`, of the worlds that these steps lead to and of no other. -/
def Any.Peace (Outside : W → W → Prop) (L : Life) (w : W) : Prop :=
  ∀ M v, Any.Way p X L w M v → ∀ r x t, M.isList r → X.quiet M.isList M.isDict x → (M.lists r).size < 0x20000 → Any.Shelved p (fun _ _ => True) M v → p.push r x v t → ¬ Outside v t
variable (p X) in
/-- The two together: what is asked of the world where the call begins, besides what `Shelved` says there (the lists, `Apart`, that nothing is owed) and the dicts that are told. -/
def Any.Smooth (Outside : W → W → Prop) (L : Life) (w : W) : Prop := Any.Always p X L w ∧ Any.Peace p X Outside L w
/-- **All that the client supposes of its predicate, but `Spares`, is a theorem of `Smooth`.** -/
theorem Any.smooth_given (memory : ∀ c a w, p.due c w = false → a.size ≤ 0x20000 → ∃ v, p.wrote c a w v) (Outside : W → W → Prop) :
    Any.Given p X (Any.Smooth p X Outside) ∧ Any.NewFrame p X (Any.Smooth p X Outside) ∧ Any.Undisturbed p X (Any.Smooth p X Outside) Outside := by
  have R := Any.always_laws (p := p) (X := X)
  have on {L M : Life} {w v : W} (h : Any.Smooth p X Outside L w) (g : Any.Moves p X L w M v) : Any.Smooth p X Outside M v := ⟨h.1.goes g, fun _ _ y => h.2 _ _ (.step g y)⟩
  exact ⟨{
    laws := {
      quiet := fun L w h => R.quiet L w h.1, quiet_keeps := fun L w h => on h (.attending L w), untraced := fun L w h => R.untraced L w h.1, plain := fun L fr w o h => R.plain L fr w o h.1, pos := fun L n w h => on h (.pos L w n)
      empty := fun L f n w o h => R.empty L f n w o h.1, empty_keeps := fun L f n o w h => on h (.args L w f n o), room := fun L w o h => R.room L w o h.1, room_keeps := fun L o w h => on h (.stackLow L w o)
      usual := fun L r fd args w fn us h => R.usual L r fd args w fn us h.1
      opens := fun L r fd args w fn us fits h => let ⟨a, b, c, d, _⟩ := R.opens L r fd args w fn us fits h.1; ⟨a, b, c, d, on h (.opened L w r fd args fn us fits)⟩
      deep := fun L w h => R.deep L w h.1, limit := fun L w h => R.limit L w h.1, deepen := fun L d w h => on h (.deepen L w d), enter := fun L fr o a b c w h => on h (.enter L w fr o a b c), leave := fun L fr o a w h => on h (.leave L w fr o a)
      dropped := fun L fr w o h => ⟨(R.dropped L fr w o h.1).1, on h (.dropped L w fr o)⟩, forget := fun L fr w h => on h (.forget L w fr), var := fun L fr σ i w o size h => R.var L fr σ i w o size h.1
      glob := fun L fr n v w f h => R.glob L fr n v w f h.1, glob_keeps := fun L fr n w h => on h (.glob L w fr n), built := fun L fr n v w f h => R.built L fr n v w f h.1, built_keeps := fun L fr n w h => on h (.built L w fr n)
      record := fun L r f w e h => R.record L r f w e h.1, unopened := fun L r w o is h => R.unopened L r w o is h.1, calm := fun L r w o is h => R.calm L r w o is h.1, calm_keeps := fun L r o is w h => on h (.hailed L w r o is), let_go := fun L r o is w h => on h (.endNone L w r o is) }
    memory := memory
    follows := fun L r v w t is fits short h run wrote flag => on h.2.1 (.push L w r v t is fits short ⟨h.1, trivial, h.2.2⟩ run wrote flag) },
    fun _ r fd args _ fn us fits h => h.1.seen.fresh r fd args fn us fits, fun L r v w t is fits short h run => h.2.1.2 L w (.here L w) r v t is fits short ⟨h.1, trivial, h.2.2⟩ run⟩
/-- And it is the largest, of those that obey `Given`, `NewFrame` and `Undisturbed`. -/
theorem Any.smooth_most {A : Life → W → Prop} {Outside : W → W → Prop} (G : Any.Given p X A) (fresh : Any.NewFrame p X A) (alone : Any.Undisturbed p X A Outside) {L : Life} {w : W} (h : A L w) : Any.Smooth p X Outside L w :=
  ⟨Any.always_most G fresh h, fun M v y r x t is fits short s run => alone M r x v t is fits short ⟨s.1, Any.keeps_way G h y, s.2.2⟩ run⟩
end

namespace Model
section
variable {names : Nat → U} (apart : ∀ i j, names i = names j → i = j) (X : Facts) (none_ : ∀ i, names i ≠ depth.ref ∧ names i ≠ curFrame.ref ∧ names i ≠ curPos.ref)
theorem told_lists {calm : Bool} {fault : Fault} {L : Life} {w : Small} (h : Small.told calm fault names L w) (H K : Heap) : Small.told calm fault names { L with lists := H } { w with lists := K } := h
include apart none_
/-- **What `append_and_count_always` supposes of the machine and of the start is true at once** in the machine of `KernelClientModel.lean`, with any two lists; if there are cells without end (`names`). Not the facts of the program: that a function with this body and a `len` are among `X` is not said. -/
theorem always_together (a b : Array Value) :
    let p := small .none names X; let A := Any.Smooth p X Small.came
    (∀ c a w, p.due c w = false → a.size ≤ 0x20000 → ∃ v, p.wrote c a w v) ∧ Any.Spares p X A Small.came ∧ Any.Promises p ∧
    ∃ (s : Stock) (w : Small), s.isList (names 0) ∧ s.isList (names 1) ∧ s.lists (names 0) = a ∧ s.lists (names 1) = b ∧ Any.Told (Any.Shelved p A) s (fun _ => none) 0 w :=
  let ⟨⟨g, f, _, u⟩, pr, s, w, h0, h1, ha, hb, c, h, d⟩ := given_together apart X none_ a b
  ⟨g.memory, fun L r v w t is fits short h run out => by
      obtain ⟨_, rfl⟩ := run
      have q : w.coming = false := Bool.eq_false_iff.2 fun c => out ⟨c, rfl⟩
      have o : w.owed r = false := (h.2.2.2 r is).1
      constructor <;> simp [small, q, o], pr, s, w, h0, h1, ha, hb, c, ⟨h.1, Any.smooth_most g f u h.2.1, h.2.2⟩, d⟩
/-- **There is a world of which `Smooth` holds whatever items are told (`H`) and whatever items are there (`K`)**, the same or not. Not of every world: what is told of the lists says which `append`s are steps (`lists_matter`). -/
theorem always_any_lists (H K : Heap) (a b : Array Value) :
    ∃ (L : Life) (w : Small), L.isList (names 0) ∧ L.isList (names 1) ∧ L.lists (names 0) = a ∧ L.lists (names 1) = b ∧ Any.Smooth (small .none names X) X Small.came { L with lists := H } { w with lists := K } :=
  let ⟨⟨g, f, _, u⟩, _, s, _, h0, h1, ha, hb, c, h, _⟩ := given_together apart X none_ a b
  ⟨s.life c (fun _ => none) 0, _, h0, h1, ha, hb, Any.smooth_most g f u (told_lists h.2.1 H K)⟩
/-- **A machine where `ys` loses its items by another way**, and all that the theorem supposes by name is true: the write of the position empties the second list. So these premises do not say that `ys` keeps its length; that the answers never speak of a list is `Seen.any_lists` and `Seen.any_memory`.
What is false there is what the types say (`Any.Promises`), and of them only that of the write of the position (`stray_others`). -/
theorem stray_allowed (a b : Array Value) (some_ : b ≠ #[]) :
    let p := small .stray names X; let A := Any.Smooth p X Small.came
    (∀ c a w, p.due c w = false → a.size ≤ 0x20000 → ∃ v, p.wrote c a w v) ∧ Any.Given p X A ∧ Any.NewFrame p X A ∧ Any.Spares p X A Small.came ∧ Any.Undisturbed p X A Small.came ∧ ¬ Any.Promises p ∧
    ∃ (s : Stock) (w : Small), s.isList (names 0) ∧ s.isList (names 1) ∧ s.lists (names 0) = a ∧ s.lists (names 1) = b ∧ Any.Told (Any.Shelved p A) s (fun _ => none) 0 w ∧ A (s.life (fun _ => Dict.empty) (fun _ => none) 0) (p.setPos 0 w) ∧ p.content (names 1) (p.setPos 0 w) = #[] := by
  have g := small_given apart X true .stray
  have f := small_frame apart X true (fault := .stray) nofun
  have u := small_alone (names := names) X .stray
  obtain ⟨g', f', u'⟩ := Any.smooth_given g.memory Small.came
  obtain ⟨s, w, h0, h1, ha, hb, _, _, c, h, d⟩ := small_start apart X true .stray false (fun _ => rfl) a b none_
  have gone : ((small .stray names X).setPos 0 w).lists (names 1) = #[] := by simp [small, Heap.at]
  refine ⟨g.memory, g', f', fun L r v w t is fits short h run out => ?_, u', fun pr => ?_, s, w, h0, h1, ha, hb, ⟨c, ⟨h.1, Any.smooth_most g f u h.2.1, h.2.2⟩, d⟩, ?_, gone⟩
  · obtain ⟨_, rfl⟩ := run
    have q : w.coming = false := Bool.eq_false_iff.2 fun c => out ⟨c, rfl⟩
    have o : w.owed r = false := (h.2.2.2 r is).1
    constructor <;> simp [small, q, o]
  · have := (pr.setPos 0 w (names 1) (h.2.2.2 _ h1).1).2 (none_ 1).2.2
    exact some_ (hb.symm.trans ((h.2.2.2 _ h1).2.symm.trans (this.symm.trans gone)))
  · exact Any.smooth_most g f u (g.laws.pos _ 0 w h.2.1)
omit apart none_ in
/-- In that machine the other fourteen promises hold. -/
theorem stray_others : let p := small .stray names X
    (∀ w, Any.Stay p (fun _ => False) w (p.attending w).2) ∧ (∀ f n w, Any.Stay p (fun _ => False) w (p.args f n w).2) ∧ (∀ w, Any.Stay p (fun _ => False) w (p.stackLow w).2) ∧
    (∀ r a w, Any.Stay p (· = (p.opened r a w).1.locals.ref) w (p.opened r a w).2) ∧ (∀ d w, Any.Stay p (· = depth.ref) w (p.deepen d w)) ∧
    (∀ fr w, Any.Stay p (· = curFrame.ref) w (p.enter fr w)) ∧ (∀ fr w, Any.Stay p (· = curFrame.ref) w (p.leave fr w)) ∧ (∀ fr w, Any.Stay p (· = fr.locals.ref) w (p.dropped fr w).2) ∧
    (∀ d n w, Any.Stay p (fun _ => False) w (p.look d n w).2) ∧ (∀ w, Any.Stay p (fun _ => False) w (p.hailed w).2) ∧ (∀ w, Any.Stay p (fun _ => False) w (p.endNone w)) ∧
    (∀ r w, p.due r w = false → p.rdList r w = (p.content r w, w)) ∧
    (∀ c a w v, p.wrote c a w v → p.content c v = a ∧ ∀ d, p.due d v = p.due d w ∧ (d ≠ c → p.content d v = p.content d w)) ∧
    (∀ r v w, p.due r w = false → (p.content r w).size < 0x20000 → ∃ t, p.push r v w t ∧ p.wrote r ((p.content r w).push v) w t) := by
  have same (P : U → Prop) (w : Small) : Any.Stay (small .stray names X) P w w := fun _ h => ⟨h, fun _ => rfl⟩
  refine ⟨same _, fun _ _ => same _, same _, fun r a w d h => ⟨h, fun _ => by simp [small]⟩, fun _ _ _ h => ⟨h, fun _ => rfl⟩, fun _ => same _, fun _ => same _, fun _ => same _, fun _ _ => same _, same _, same _, fun _ _ _ => rfl, ?_, ?_⟩
  · intro c a w v h
    rw [show v = _ from h.1]; exact ⟨Heap.at_same .., fun d => ⟨rfl, fun ne => Heap.at_other _ _ ne⟩⟩
  · intro r v w free short; exact ⟨_, ⟨short, rfl⟩, by constructor <;> simp [small, Heap.grow]⟩

/-- **`Spares` is not one of the laws that the largest predicate obeys for free**: here some `A` obeys all of them and `Spares` too, and `Smooth` does not. -/
theorem spares_lost  (a b : Array Value) :
    let p := small .none names X; let Out : Small → Small → Prop := fun _ _ => False
    (∃ A, Any.Given p X A ∧ Any.NewFrame p X A ∧ Any.Spares p X A Out ∧ Any.Undisturbed p X A Out ∧
      ∃ (s : Stock) (w : Small), s.isList (names 0) ∧ s.isList (names 1) ∧ s.lists (names 0) = a ∧ s.lists (names 1) = b ∧ Any.Told (Any.Shelved p A) s (fun _ => none) 0 w) ∧
    ¬ Any.Spares p X (Any.Smooth p X Out) Out := by
  intro p Out
  constructor
  · obtain ⟨⟨g, f, sp, u⟩, _, rest⟩ := given_together apart X none_ a b
    exact ⟨_, g, f, fun L r v w t is fits short h run _ => sp L r v w t is fits short h run (u L r v w t is fits short h run), fun _ _ _ _ _ _ _ _ _ _ => id, rest⟩
  · intro h
    obtain ⟨s, w, is, _, e, _, yes, _, c, t, _⟩ := small_start apart X false .none true nofun #[] #[] none_
    have e' : w.lists (names 0) = #[] := ((t.2.2.2 _ is).2).trans e
    have big : Any.Smooth p X Out (s.life c (fun _ => none) 0) w :=
      Any.smooth_most (small_given apart X false .none) (small_frame apart X false nofun) (fun _ _ _ _ _ _ _ _ _ _ => id) t.2.1
    have := (h (s.life c (fun _ => none) 0) (names 0) (.int 1) w _ is (.small rfl) (by show (s.lists (names 0)).size < _; rw [e]; simp) ⟨t.1, big, t.2.2⟩ ⟨by rw [e']; simp, rfl⟩ id).1
    simp [p, small, t.2.1.1, yes] at this

/-- What is told of the lists matters to `Smooth`, in this machine: with items that are not there, no `append` is a step. -/
theorem lists_matter  :
    let p := small .none names X
    ∃ (L : Life) (w : Small) (H : Heap), Any.Smooth p X Small.came L w ∧ ¬ Any.Smooth p X Small.came { L with lists := H } w := by
  intro p
  obtain ⟨s, w, is, _, e, _, yes, _, c, t, _⟩ := small_start apart X false .none true nofun #[] #[] none_
  have e' : w.lists (names 0) = #[] := ((t.2.2.2 _ is).2).trans e
  let L0 := s.life c (fun _ => none) 0
  let K : Heap := fun _ => #[.int 1]
  have tk : Small.told false .none names { L0 with lists := K } w := t.2.1
  have inv : ∀ L (w : Small) M v, Any.Way p X L w M v → (L.isList (names 0) ∧ (L.lists (names 0)).size = 1 ∧ w.lists (names 0) = #[]) → (M.isList (names 0) ∧ (M.lists (names 0)).size = 1 ∧ v.lists (names 0) = #[]) := by
    intro L w M v y
    induction y with
    | here => exact id
    | step g _ ih =>
      intro h; apply ih
      cases g
      case push =>
        rename_i sh _ _ _ _
        have := (sh.2.2.2 _ h.1).2
        have z : (#[] : Array Value) = _ := h.2.2.symm.trans this
        have := congrArg Array.size z; rw [h.2.1] at this; cases this
      all_goals first | exact h | (simpa [p, small, Life.frame] using h)
  refine ⟨{ L0 with lists := K }, w, L0.lists, ⟨Any.always_most (small_given apart X false .none) (small_frame apart X false nofun) tk, ?_⟩, ?_⟩
  · intro M v y r x q _ _ _ sh _
    obtain ⟨a, b, c⟩ := inv _ _ _ _ y ⟨is, rfl, e'⟩
    have z : (#[] : Array Value) = _ := c.symm.trans (sh.2.2.2 _ a).2
    have := congrArg Array.size z; rw [b] at this; cases this
  · intro h
    exact h.2 _ _ (.here _ _) (names 0) (.int 1) _ is (.small rfl) (by show (s.lists (names 0)).size < _; rw [e]; simp) ⟨t.1, trivial, t.2.2⟩ ⟨by rw [e']; simp, rfl⟩ ⟨yes, rfl⟩
end
end Model

-- ------------------------------------------------------------
-- The interpreter
-- ------------------------------------------------------------

/-- **The same call, and no predicate to choose.** Supposed: `WorldMemory`; `Spares`; and, of the world where it begins, that from there on the primitives answer as they should and nothing comes from outside during an `append` (`Any.Smooth`), with the lists told by the read.
`CallLaws`, `NewFrame`, `Follows` and `Undisturbed` are theorems of `Smooth`. **That does not prove them of the interpreter**: what they supposed of each step is now supposed once, of the world where the call begins. `Shelved` says there too that none of the told lists is a cell that the call writes (`Apart`) and that nothing is owed on them. What `Always` asks goes far beyond this call (see there): `append_and_count_run` is the statement to use. -/
theorem append_and_count_always {X : Facts} (M : WorldMemory) {Outside : World → World → Prop} (spares : Spares X Outside (Any.Smooth realPrims X Outside)) {s : Stock} {F : Frame → Option Vars} {d : Nat}
    {f xs ys : U} {fd : FuncData} {v : Value} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3) (size : fd.code.info.slotNames.size = 3) (room : d < X.limit) (isx : s.isList xs) (isy : s.isList ys)
    (fits : X.quiet s.isList s.isDict v) (bound : v ≠ .unbound) (short : (s.lists xs).size < 0x20000) {app lenN : Nm} (name : app.h = appendH) (len : X.Len fd.globals fd.builtins lenN) {p1 p2 p3 p4 p5 p6 p7 : Nat} {na nb nx : String} {l : Array Nat} {q : Bool}
    (code : fd.code.body = .mk #[.expr (.meth p1 p2 (.loc 0 na p3) app #[.loc 2 nx p4]), .ret (.call p5 (.glob lenN p6) #[.loc 1 nb p7])] l q) :
    let now := s.lists.at xs ((s.lists xs).push v)
    Does (Any.Told (Shelved (Any.Smooth realPrims X Outside)) s F d) (callFunc f #[.list xs, .list ys, v] #[]) (.int (now ys).size) (Any.Told (Shelved (Any.Smooth realPrims X Outside)) { s with lists := now } F d) :=
  let ⟨g, f, u⟩ := Any.smooth_given (p := realPrims) (X := X) M Outside
  let ⟨⟨laws, _, follows⟩, fresh, _, alone⟩ := given_real.1 ⟨g, f, spares, u⟩
  append_and_count_shelved laws fresh M follows spares alone fn usual size room isx isy fits bound short name len code

/-- **After a write in a list, every other cell reads as before, of whatever type it is**: from `Wrote`, so nothing of it has to be supposed in `Follows`. -/
theorem wrote_get {r : U} {a : Array Value} {w t : World} (h : Wrote r a w t) {α : Type} (c : Cell α) (ne : c.ref ≠ r) : (c.get t).val = (c.get w).val := have := c.h; h.2.2 α c.ref ne
/-- So it is after a step whose type says `Still`. -/
theorem still_get {w t : World} (h : VM.Still w t) {α : Type} (c : Cell α) : (c.get t).val = (c.get w).val := have := c.h; h.2 α c.ref
/-- **The part of what is told that is shown of the interpreter itself**: the five things that are read from cells by `Cell.get`. -/
structure Cells (X : Facts) (L : Life) (w : World) : Prop where
  untraced : (tracing.get w).val = false
  unopened : (listOpen.get w).val = false
  deep : (depth.get w).val = L.depth
  limit : (recLimit.get w).val = X.limit
  record : ∀ r f, X.records r = some f → (rdFn r w).val = f
/-- **The answers of which no type says that they stay after a write in a list.** They are read in C, from cells (the variables of a frame, a dict, a function) or from the stack; with the two that end or make a frame. With `Elsewhere`, this is all that `Follows` adds, in the world just after an `append`, to what is proved. -/
structure Unmoved (X : Facts) (L : Life) (w t : World) : Prop where
  frameObj : ∀ fr, L.frames fr ≠ none → (hasFrameObj fr t).val = (hasFrameObj fr w).val
  args : ∀ f n, (argArr f n t).val = (argArr f n w).val
  stack : (stackLow t).val = (stackLow w).val
  usual : ∀ r args, (usualCall r args #[] tracing.ref Mon.watching.ref t).val = (usualCall r args #[] tracing.ref Mon.watching.ref w).val
  opened : ∀ r args, let o := (openFrame r args curFrame.ref curPos.ref w).val; let o' := (openFrame r args curFrame.ref curPos.ref t).val
    o'.code = o.code ∧ o'.globals = o.globals ∧ o'.builtins = o.builtins ∧ (L.frames o = none → L.frames o' = none) ∧ (¬ L.isList o.locals.ref → ¬ L.isList o'.locals.ref)
  dropped : ∀ fr, L.frames fr ≠ none → (dropFrame fr t).val = (dropFrame fr w).val
  var : ∀ fr i, L.frames fr ≠ none → (slotGetPrim fr.locals.ref i t).val = (slotGetPrim fr.locals.ref i w).val
  look : ∀ (d : U) (n : Nm), (dictStr d n.h n.s t).val = (dictStr d n.h n.s w).val
/-- The cells that are read as such are no list `r`; of the handles alone. -/
def Elsewhere (X : Facts) (r : U) : Prop := tracing.ref ≠ r ∧ depth.ref ≠ r ∧ recLimit.ref ≠ r ∧ listOpen.ref ≠ r ∧ ∀ q f, X.records q = some f → q ≠ r
/-- **They stay after an `append`**, by `Wrote`. -/
theorem Cells.push {X : Facts} {L : Life} {r : U} {a : Array Value} {w t : World} (h : Cells X L w) (wrote : Wrote r a w t) (other : Elsewhere X r) : Cells X (L.list r a) t where
  untraced := (wrote_get wrote tracing other.1).trans h.untraced
  unopened := (wrote_get wrote listOpen other.2.2.2.1).trans h.unopened
  deep := (wrote_get wrote depth other.2.1).trans h.deep
  limit := (wrote_get wrote recLimit other.2.2.1).trans h.limit
  record q f e := (wrote_get wrote (q.ref NFn) (other.2.2.2.2 q f e)).trans (h.record q f e)
theorem Cells.still {X : Facts} {L : Life} {w t : World} (h : Cells X L w) (s : VM.Still w t) : Cells X L t :=
  ⟨(still_get s tracing).trans h.untraced, (still_get s listOpen).trans h.unopened, (still_get s depth).trans h.deep, (still_get s recLimit).trans h.limit, fun q f e => (still_get s (q.ref NFn)).trans (h.record q f e)⟩
/-- **And after six of the other steps**: two reads of the flag, the array of the arguments, the look at the stack, the search of a name (twice). Of the other seven (the position, the depth, a frame that is made, entered, left, dropped, the end of a value) no type says it: these speak of lists only. -/
theorem Cells.steps {X : Facts} {L : Life} {w : World} (h : Cells X L w) : Cells X L (after attending w) ∧ Cells X L (after hailed w) ∧ (∀ f n, Cells X L (after (argArr f n) w)) ∧ Cells X L (after stackLow w) ∧ ∀ (d : U) (n : Nm), Cells X L (after (dictStr d n.h n.s) w) :=
  ⟨h.still (attending_still w), h.still (hailed_still w), fun f n => h.still (argArr_still f n w), h.still (stackLow_still w), fun d n => h.still (dictStr_still d n.h n.s w)⟩
/-- **What is seen just after an `append`**: the cells by `Wrote`, the flag by `FlagStays`, the rest by `Unmoved`; the list that is written is none of the cells that are read (`Elsewhere`). Of that one world: that it is so after the steps that come later is not in it. -/
theorem seen_after {X : Facts} {L : Life} {r : U} {a : Array Value} {w t : World} (h : Any.Seen realPrims X L w) (wrote : Wrote r a w t) (flag : FlagStays w t) (rest : Unmoved X L w t) (other : Elsewhere X r) : Any.Seen realPrims X (L.list r a) t where
  quiet := flag.1.trans h.quiet
  untraced := (wrote_get wrote tracing other.1).trans h.untraced
  plain fr on := (rest.frameObj fr on).trans (h.plain fr on)
  empty f n on := (rest.args f n).trans (h.empty f n on)
  room on := rest.stack.trans (h.room on)
  usual r fd args fn us := (rest.usual r args).trans (h.usual r fd args fn us)
  opens r fd args fn us fits := let ⟨a, b, c, d⟩ := h.opens r fd args fn us fits; let ⟨x, y, z, u, _⟩ := rest.opened r args; ⟨u a, x.trans b, y.trans c, z.trans d⟩
  fresh r fd args fn us fits := (rest.opened r args).2.2.2.2 (h.fresh r fd args fn us fits)
  deep := (wrote_get wrote depth other.2.1).trans h.deep
  limit := (wrote_get wrote recLimit other.2.2.1).trans h.limit
  clean fr on := (rest.dropped fr on).trans (h.clean fr on)
  var fr σ i on size := (rest.var fr i (by rw [show L.frames fr = some σ from on]; nofun)).trans (h.var fr σ i on size)
  glob fr n v f := (rest.look _ n).trans (h.glob fr n v f)
  built fr n v f := (rest.look _ n).trans (h.built fr n v f)
  record q f e := (wrote_get wrote (q.ref NFn) (other.2.2.2.2 q f e)).trans (h.record q f e)
  unopened q on is := (wrote_get wrote listOpen other.2.2.2.1).trans (h.unopened q on is)
  calm q on is := flag.2.trans (h.calm q on is)
/-- info: 'LeanPython.VM.Kernel.append_and_count_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append_and_count_always
/-- info: 'LeanPython.VM.Kernel.seen_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seen_after
/-- info: 'LeanPython.VM.Kernel.Model.always_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.always_together
/-- info: 'LeanPython.VM.Kernel.Model.always_any_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.always_any_lists
/-- info: 'LeanPython.VM.Kernel.Model.stray_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.stray_allowed
end LeanPython.VM.Kernel
