import LeanPython.VM.KernelClientModel
set_option autoImplicit false
/-! Which predicate on worlds `append_and_count_shelved` may be used with: there is a largest one, and it is told by what the steps of a call read (`Any.Always`). No predicate is left to choose then. `docs/kernel.md`. -/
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
/-- **From `w`, whatever steps of a call are taken, in any order and number, the primitives answer as they should.** It speaks of no predicate, and of the machine alone. -/
def Any.Always (L : Life) (w : W) : Prop := ∀ M v, Any.Way p X L w M v → Any.Seen p X M v

variable {p X}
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
/-- **It is the largest**: whatever obeys the laws holds only where `Always` does. So where some `A` may be chosen, `Always` may. -/
theorem Any.always_most {A : Life → W → Prop} (G : Any.Given p X A) (fresh : Any.NewFrame p X A) {L : Life} {w : W} (h : A L w) : Any.Always p X L w := by
  have R := G.laws
  intro M v y
  induction y with
  | here L w => exact {
      quiet := R.quiet L w h, untraced := R.untraced L w h, plain := fun fr on => R.plain L fr w on h, empty := fun f n on => R.empty L f n w on h, room := fun on => R.room L w on h
      usual := fun r fd args fn us => R.usual L r fd args w fn us h, opens := fun r fd args fn us fits => let ⟨a, b, c, d, _⟩ := R.opens L r fd args w fn us fits h; ⟨a, b, c, d⟩
      fresh := fun r fd args fn us fits => fresh L r fd args w fn us fits h, deep := R.deep L w h, limit := R.limit L w h, clean := fun fr on => (R.dropped L fr w on h).1
      var := fun fr σ i on size => R.var L fr σ i w on size h, glob := fun fr n v f => R.glob L fr n v w f h, built := fun fr n v f => R.built L fr n v w f h
      record := fun r f e => R.record L r f w e h, unopened := fun r on is => R.unopened L r w on is h, calm := fun r on is => R.calm L r w on is h }
  | step g _ ih =>
    apply ih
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
/-- So it is the same to ask for some `A`, and to ask that the primitives answer as they should from there on. -/
theorem Any.always_iff (memory : ∀ c a w, p.due c w = false → a.size ≤ 0x20000 → ∃ v, p.wrote c a w v) {L : Life} {w : W} : (∃ A, Any.Given p X A ∧ Any.NewFrame p X A ∧ A L w) ↔ Any.Always p X L w :=
  ⟨fun ⟨_, g, f, h⟩ => Any.always_most g f h, fun h => ⟨_, Any.always_given memory, Any.always_frame, h⟩⟩
end

/-- **It is not empty for its form**: in the machine of `KernelClientModel.lean` it holds where the call begins. -/
theorem Model.always_somewhere {names : Nat → U} (apart : ∀ i j, names i = names j → i = j) (X : Facts) (none_ : ∀ i, names i ≠ depth.ref ∧ names i ≠ curFrame.ref ∧ names i ≠ curPos.ref) (a b : Array Value) :
    ∃ (s : Stock) (w : Small), s.lists (names 0) = a ∧ s.lists (names 1) = b ∧ Any.Told (Any.Always (small .none names X) X) s (fun _ => none) 0 w :=
  let ⟨⟨g, f, _⟩, _, s, w, _, _, ha, hb, c, h, d⟩ := given_together apart X none_ a b
  ⟨s, w, ha, hb, c, Any.always_most g f h.2.1, d⟩

-- ------------------------------------------------------------
-- The interpreter
-- ------------------------------------------------------------

/-- **The same call, and no predicate to choose.** Supposed: `WorldMemory`; `Spares` and `Undisturbed`; and, of the world where it begins, that from there on the primitives answer as they should (`Any.Always`), with the lists told by the read.
`CallLaws`, `NewFrame` and `Follows` are theorems of `Always`. **That does not prove them of the interpreter**: what they supposed of each step is now supposed once, of the world where the call begins. -/
theorem append_and_count_always {X : Facts} (M : WorldMemory) {Outside : World → World → Prop} (spares : Spares X Outside (Any.Always realPrims X)) (alone : Undisturbed X Outside (Any.Always realPrims X)) {s : Stock} {F : Frame → Option Vars} {d : Nat}
    {f xs ys : U} {fd : FuncData} {v : Value} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 3) (size : fd.code.info.slotNames.size = 3) (room : d < X.limit) (isx : s.isList xs) (isy : s.isList ys)
    (fits : X.quiet s.isList s.isDict v) (bound : v ≠ .unbound) (short : (s.lists xs).size < 0x20000) {app lenN : Nm} (name : app.h = appendH) (len : X.Len fd.globals fd.builtins lenN) {p1 p2 p3 p4 p5 p6 p7 : Nat} {na nb nx : String} {l : Array Nat} {q : Bool}
    (code : fd.code.body = .mk #[.expr (.meth p1 p2 (.loc 0 na p3) app #[.loc 2 nx p4]), .ret (.call p5 (.glob lenN p6) #[.loc 1 nb p7])] l q) :
    let now := s.lists.at xs ((s.lists xs).push v)
    Does (Any.Told (Shelved (Any.Always realPrims X)) s F d) (callFunc f #[.list xs, .list ys, v] #[]) (.int (now ys).size) (Any.Told (Shelved (Any.Always realPrims X)) { s with lists := now } F d) :=
  let ⟨⟨laws, _, follows⟩, fresh, _, _⟩ := given_real.1 ⟨Any.always_given M, Any.always_frame, spares, alone⟩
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
/-- **The answers of which no type says that they stay after a write in a list.** They are read in C, from cells (the variables of a frame, a dict, a function) or from the stack; with the two that end or make a frame. This is all that `Follows` adds, in the world just after an `append`, to what is proved. -/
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
/-- **What is seen just after an `append`**: the cells by `Wrote`, the flag by `FlagStays`, the rest by `Unmoved`. Of that one world: that it is so after the steps that come later is not in it. -/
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
end LeanPython.VM.Kernel
