/- What `checksum_call` supposes can be had together: one machine with the laws of `Ground`, those of a new iterator, the classes `enumerate` and `int`, a memory that answers as one likes under the cap, and a world where the call begins (`docs/text-loop.md`).
After `KernelTextCall.lean`; nothing of the program imports this file. -/
import LeanPython.VM.KernelTextCall
import LeanPython.VM.KernelTextLoopModel
set_option autoImplicit false

namespace LeanPython.VM.Kernel
open Resume M

-- ------------------------------------------------------------
-- A machine with something beside
-- ------------------------------------------------------------

section
variable {W : Type} (Z : Type)
def Shop.beside (k : Shop W) : Shop (W × Z) where
  tick w := (k.tick w.1, w.2)
  cell a := both (k.cell a)
  cellD d := both (k.cellD d)
  cellE a := both (k.cellE a)
  begin_ h n := both (k.begin_ h n)
  finish d h n w := (k.finish d h n w.1, w.2)
  more v w := (k.more v w.1, w.2)
  held v w := (k.held v w.1, w.2)
  next d h s := both (k.next d h s)
  find d v w := (k.find d v w.1).map fun x => (x.1, x.2, w.2)
  cls c := both (k.cls c)
  new_ c := both (k.new_ c)
  init_ c := both (k.init_ c)
  first f := both (k.first f)
  isObject := k.isObject
  isType := k.isType
  enter e := both (k.enter e)
  leave v w := (k.leave v w.1, w.2)
  letGo e w := (k.letGo e w.1, w.2)
  call f a w := (k.call f a w.1).map fun x => (x.1, x.2, w.2)
def Instance.beside (i : Instance W) : Instance (W × Z) where
  kind := both i.kind
  sought n := both (i.sought n)
  own n := both (i.own n)
  find n := both (i.find n)
  next e n := both (i.next e n)
  put n v := both (i.put n v)
  asks := both i.asks
  more w := (i.more w.1, w.2)
  held v w := (i.held v w.1, w.2)
def Base.beside (b : Base W) : Base (W × Z) where
  read c w := (b.read c w.1, w.2)
  watching := both b.watching
  back f w := (b.back f w.1, w.2)
  dropped f := both (b.dropped f)
  handling v w := (b.handling v w.1, w.2)
  outer := both b.outer
  seen t w := (b.seen t w.1, w.2)
  mark f p w := (b.mark f p w.1, w.2)
  data x := both (b.data x)
  trace f p t := both (b.trace f p t)
  new x := both (b.new x)
  exc x f w := (b.exc x f w.1, w.2)
  same x y w := (b.same x y w.1, w.2)
  holds e w := (b.holds e w.1, w.2)
  cut e o s t w := (b.cut e o s t w.1, w.2)
  sub x y := both (b.sub x y)
  keys x y w := (b.keys x y w.1, w.2)
  text x y w := (b.text x y w.1, w.2)
  shapes f w := (b.shapes f w.1, w.2)
  spot d n := both (b.spot d n)
  alone d := both (b.alone d)
end

section
variable {W Z : Type} {m : Machine W Frame U} {k : Shop W} {P : W → Prop} {R : Z → Prop}
theorem stays_beside {f : W → W} (h : Stays P f) : Stays (fun w : W × Z => P w.1 ∧ R w.2) fun w => (f w.1, w.2) := fun w h' => ⟨h w.1 h'.1, h'.2⟩
theorem calls_beside {fr : Frame} (h : Any.Calls m fr P) : Any.Calls (m.beside Z) fr fun w => P w.1 ∧ R w.2 :=
  ⟨⟨fun w a => h.quiet w.1 a.1, fun w a => h.untraced w.1 a.1, fun w a => h.plain w.1 a.1, stays_beside h.quiet_keeps, fun p => stays_beside (h.pos_keeps p)⟩,
    fun f n w a => h.empty f n w.1 a.1, fun f n => stays_beside (h.empty_keeps f n), fun w a => h.room w.1 a.1, stays_beside h.room_keeps⟩
theorem still_beside {fr : Frame} (h : Any.Still m fr P) : Any.Still (m.beside Z) fr fun w => P w.1 ∧ R w.2 :=
  ⟨fun w a => h.quiet w.1 a.1, fun w a => h.untraced w.1 a.1, fun w a => h.plain w.1 a.1, stays_beside h.quiet_keeps, fun p => stays_beside (h.pos_keeps p)⟩
theorem laws_beside {r : U} {T : Dict → Prop} {Fit Easy : Value → Prop} {D : Dict → W → Prop} (h : Laws m.mem r T Fit Easy D) : Laws (m.beside Z).mem r T Fit Easy fun e w => D e w.1 ∧ R w.2 where
  small := h.small
  find := h.find
  push := h.push
  set := h.set
  erase := h.erase
  right := fun d w a => h.right d w.1 a.1
  reads := fun d w a => h.reads d w.1 a.1
  reads_keeps := fun d w a => ⟨h.reads_keeps d w.1 a.1, a.2⟩
  write := fun d f w a t => ⟨h.write d f w.1 a.1 t, a.2⟩
  odd := fun d k a b c w e => by obtain ⟨t, x, y⟩ := h.odd d k a b c w.1 e.1; exact ⟨(t, w.2), by simp [Machine.beside, Memory.beside, x], y, e.2⟩
  room := fun d a w e => by obtain ⟨t, x, y⟩ := h.room d a w.1 e.1; exact ⟨(t, w.2), by simp [Machine.beside, Memory.beside, x], y, e.2⟩
  has := fun d i v w a => h.has d i v w.1 a.1
  has_keeps := fun d i v w a => ⟨h.has_keeps d i v w.1 a.1, a.2⟩
  order_keeps := fun d w a => ⟨h.order_keeps d w.1 a.1, a.2⟩
  let_go := fun d v e w a => ⟨h.let_go d v e w.1 a.1, a.2⟩
  easy := h.easy
theorem adds_beside {i : Instance W} {learn : Step W Bool} {share : W → W} {r : U} {N : Nm → Prop} {T : Dict → Prop} {Fit Easy : Value → Prop} {D : Dict → W → Prop} (h : Any.Adds m i learn share r N T Fit Easy D) :
    Any.Adds (m.beside Z) (i.beside Z) (both learn) (fun w => (share w.1, w.2)) r N T Fit Easy fun e w => D e w.1 ∧ R w.2 where
  dict := laws_beside h.dict
  kind := let ⟨k, a, b, c, d⟩ := h.kind; ⟨k, a, b, c, fun e w x => d e w.1 x.1⟩
  kind_keeps := fun e w a => ⟨h.kind_keeps e w.1 a.1, a.2⟩
  bare := fun e n w nn a => h.bare e n w.1 nn a.1
  bare_keeps := fun e n w a => ⟨h.bare_keeps e n w.1 a.1, a.2⟩
  own := fun e n v w nn a => h.own e n v w.1 nn a.1
  own_keeps := fun e n w a => ⟨h.own_keeps e n w.1 a.1, a.2⟩
  here := h.here
  find := fun e n v w nn a => h.find e n v w.1 nn a.1
  find_keeps := fun e n w a => ⟨h.find_keeps e n w.1 a.1, a.2⟩
  next := fun e n w nn a => h.next e n w.1 nn a.1
  next_keeps := fun e n w a => ⟨h.next_keeps e n w.1 a.1, a.2⟩
  put := fun e n j v w nn a x y z t u => (h.put e n j v w.1 nn a.1 x y z t u).imp (fun q => ⟨q.1, q.2, a.2⟩) (·.imp (fun q => ⟨q.1, q.2, a.2⟩) fun q => ⟨q.1, q.2.1, q.2.2, a.2⟩)
  asks := fun e w a => h.asks e w.1 a.1
  asks_keeps := fun e w a => ⟨h.asks_keeps e w.1 a.1, a.2⟩
  more_keeps := fun e w a => ⟨h.more_keeps e w.1 a.1, a.2⟩
  held_keeps := fun e v w a => ⟨h.held_keeps e v w.1 a.1, a.2⟩
  hash := h.hash
  name := h.name
  fill := fun e n v w nn a => h.fill e n v w.1 nn a.1
  none_ := fun e n v w nn a => h.none_ e n v w.1 nn a.1
  none_keeps := fun e n v nn p => stays_beside (h.none_keeps e n v nn p)
  learn_keeps := fun e => stays_beside (h.learn_keeps e)
  share_keeps := fun l w ⟨d, a, b⟩ => by obtain ⟨d', x, y⟩ := h.share_keeps l w.1 ⟨d, a.1, b⟩; exact ⟨d', ⟨x, a.2⟩, y⟩

variable {i : U → U → Value → Instance W} {learn : U → U → Step W Bool} {share : U → W → W} {b : Base W} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → W → Prop}
/-- **The laws of `Ground` stay those of a machine that has something beside**, which no primitive touches: with whatever is true of it, if something is. -/
theorem ground_beside (there : ∃ z, R z) (G : Any.Ground m k i learn share b X T Easy A) :
    Any.Ground (m.beside Z) (k.beside Z) (fun c d p => (i c d p).beside Z) (fun c d => both (learn c d)) (fun d w => (share d w.1, w.2)) (b.beside Z) X T Easy fun L w => A L w.1 ∧ R w.2 where
  body := G.body
  size := G.size
  calls := fun L fr o => calls_beside (G.calls L fr o)
  quiet_keeps := fun L => stays_beside (G.quiet_keeps L)
  usual := fun L r fd args w a b h => G.usual L r fd args w.1 a b h.1
  hosted := fun L r fd c args w a b l f h => by obtain ⟨x, y, z, t, u⟩ := G.hosted L r fd c args w.1 a b l f h.1; exact ⟨x, y, z, t, u, h.2⟩
  enter := fun L fr w o h => ⟨G.enter L fr w.1 o h.1, h.2⟩
  unhost := fun L w h => ⟨G.unhost L w.1 h.1, h.2⟩
  forget := fun L fr w h => ⟨G.forget L fr w.1 h.1, h.2⟩
  alone := fun L w h => G.alone L w.1 h.1
  deep := fun L w h => G.deep L w.1 h.1
  limit := fun L w h => G.limit L w.1 h.1
  deepen := fun L d w h => ⟨G.deepen L d w.1 h.1, h.2⟩
  depth := fun L d w h => ⟨G.depth L d w.1 h.1, h.2⟩
  written := fun d w => G.written d w.1
  locals := fun L fr o => let l := G.locals L fr o
    ⟨fun σ => still_beside (l.still σ), fun σ i w s h => l.read σ i w.1 s h.1, fun σ i v w s x y h => ⟨l.put σ i v w.1 s x y h.1, h.2⟩, fun σ i n w s x h => ⟨l.int σ i n w.1 s x h.1, h.2⟩⟩
  glob := fun L fr n v w a h => G.glob L fr n v w.1 a h.1
  glob_keeps := fun L fr n => stays_beside (G.glob_keeps L fr n)
  built := fun L fr n v w a h => G.built L fr n v w.1 a h.1
  built_keeps := fun L fr n => stays_beside (G.built_keeps L fr n)
  record := fun L r f w a h => G.record L r f w.1 a h.1
  grows := fun L fr r o is => let g := G.grows L fr r o is
    ⟨fun l => still_beside (g.still l), fun l w h => g.closed l w.1 h.1, fun l w h => g.calm l w.1 h.1, fun l => stays_beside (g.calm_keeps l), fun l => stays_beside (g.let_go l),
      fun l v w s f h => by obtain ⟨t, x, y⟩ := g.push l v w.1 s f h.1; exact ⟨(t, w.2), by simp [Machine.beside, x], y, h.2⟩⟩
  holds := fun L r w is h => G.holds L r w.1 is h.1
  holds_keeps := fun L r => stays_beside (G.holds_keeps L r)
  same_keeps := fun L r s => stays_beside (G.same_keeps L r s)
  tick := fun L w l h => ⟨G.tick L w.1 l h.1, h.2⟩
  less := fun L n w h => ⟨G.less L n w.1 h.1, h.2⟩
  list_new := fun L a w h => G.list_new L a w.1 h.1
  list_ := fun L a w h f => ⟨G.list_ L a w.1 h.1 f, h.2⟩
  dict_new := fun L d w h => G.dict_new L d w.1 h.1
  dict_ := fun L d w h f => ⟨G.dict_ L d w.1 h.1 f, h.2⟩
  exc_new := fun L a w h => G.exc_new L a w.1 h.1
  exc_ := fun L a w h f => ⟨G.exc_ L a w.1 h.1 f, h.2⟩
  aside := fun L d => stays_beside (G.aside L d)
  tables := fun l d => let t := G.tables l d; ⟨t.small, t.find, t.push, t.set, t.erase⟩
  bare := G.bare
  easy := G.easy
  classes := fun L c ci qD a b o r ob => let g := G.classes L c ci qD a b o r ob
    { cls := fun w h => g.cls w.1 h.1, new_ := fun w h => g.new_ w.1 h.1, new_keeps := stays_beside g.new_keeps, init_ := fun w h => g.init_ w.1 h.1, init_keeps := stays_beside g.init_keeps
      newD_ := fun w h => g.newD_ w.1 h.1, owner := g.owner, others := g.others }
  keeping := fun L c ci qD gD a b o r r' kp ob s => let g := G.keeping L c ci qD gD a b o r r' kp ob s
    { cls := fun w h => g.cls w.1 h.1, new_ := fun w h => g.new_ w.1 h.1, new_keeps := stays_beside g.new_keeps, init_ := fun w h => g.init_ w.1 h.1, init_keeps := stays_beside g.init_keeps
      newD_ := fun w h => g.newD_ w.1 h.1, initD_ := fun w h => g.initD_ w.1 h.1, first := fun w h => g.first w.1 h.1, first_keeps := stays_beside g.first_keeps, keeps := g.keeps, owner := g.owner, others := g.others }
  kind := fun L c d p ci w a h => G.kind L c d p ci w.1 a h.1
  sought := fun L c d p ci n v w a x h => G.sought L c d p ci n v w.1 a x h.1
  sought_keeps := fun L c d p n => stays_beside (G.sought_keeps L c d p n)
  own := fun L c d p ci n v w a x y z t u h => G.own L c d p ci n v w.1 a x y z t u h.1
  own_keeps := fun L c d p n => stays_beside (G.own_keeps L c d p n)
  prop := fun L pr pd w a h => G.prop L pr pd w.1 a h.1
  hands := fun L => let g := G.hands L; ⟨fun w h => g.clear w.1 h.1, stays_beside g.clear_keeps, fun w h => g.room w.1 h.1, stays_beside g.room_keeps, fun w h => g.hook w.1 h.1⟩
  taken := fun e w => G.taken e w.1
  through := fun L ve e a x => let g := G.through L ve e a x; ⟨fun w h => g.other w.1 h.1, stays_beside g.other_keeps, fun w h => ⟨g.wait w.1 h.1, h.2⟩⟩
  unsaid := fun L a d x args w s t u v h => ⟨G.unsaid L a d x args w.1 s t u v h.1, h.2⟩
  handled := fun L w h => G.handled L w.1 h.1
  saved := fun L w h => G.saved L w.1 h.1
  quiet := fun L w h => G.quiet L w.1 h.1
  untraced := fun L w h => G.untraced L w.1 h.1
  unwatched := fun L w h => G.unwatched L w.1 h.1
  pos := fun L p => stays_beside (G.pos L p)
  back := fun L fr o n => stays_beside (G.back L fr o n)
  handling := fun L v w s h => ⟨G.handling L v w.1 s h.1, h.2⟩
  outer := fun L w h => G.outer L w.1 h.1
  seen := fun L t => stays_beside (G.seen L t)
  waits := fun L e w h => ⟨G.waits L e w.1 h.1, h.2⟩
  shape := fun L i d t c => stays_beside (G.shape L i d t c)
  leave := fun L fr o n => stays_beside (G.leave L fr o n)
  dropped := fun L fr w o h => let g := G.dropped L fr w.1 o h.1; ⟨g.1, g.2, h.2⟩
  settled := fun L fr w o h => G.settled L fr w.1 o h.1
  mark := fun L fr p o => stays_beside (G.mark L fr p o)
  data := fun L x w o h => ⟨G.data L x w.1 o h.1, h.2⟩
  trace := fun L fr p t w o l e h => ⟨G.trace L fr p t w.1 o l e h.1, h.2⟩
  unsave := fun L p w h => ⟨G.unsave L p w.1 h.1, h.2⟩
  exc_traced := fun L x t c o a b => stays_beside (G.exc_traced L x t c o a b)
  exc_linked := fun L x c o a => stays_beside (G.exc_linked L x c o a)
  is_keeps := fun L x y => stays_beside (G.is_keeps L x y)
  holds_one := fun L e => stays_beside (G.holds_one L e)
  cut := fun L ve e a x => stays_beside (G.cut L ve e a x)
  sub := fun L ve w a h => G.sub L ve w.1 a h.1
  let_go := fun L ve e a x => stays_beside (G.let_go L ve e a x)
  exc_aside := fun L x => stays_beside (G.exc_aside L x)
  raise_new := fun L f a w h => G.raise_new L f a w.1 h.1
  raise_ := fun L f a w h x y => ⟨G.raise_ L f a w.1 h.1 x y, h.2⟩
  args_ := fun L x a w e h => G.args_ L x a w.1 e h.1
  ends := fun L v q => stays_beside (G.ends L v q)
  empty := G.empty
  dicts := fun L r is => laws_beside (G.dicts L r is)
  adds := fun n L c d p ci a b is => adds_beside (G.adds (fun L e h s w a => let ⟨z, r⟩ := there; (n L e h s (w, z) ⟨a, r⟩).1) L c d p ci a b is)
  puts := fun L c d p e n j v w a x h y z t q => (G.puts L c d p e n j v w.1 a x h.1 y z t q).imp (fun q => ⟨q.1, q.2, h.2⟩) (·.imp (fun q => ⟨q.1, q.2, h.2⟩) fun q => ⟨q.1, q.2, h.2⟩)
  lost := fun L c d p n w is a h => G.lost L c d p n w.1 is a h.1
  find_keeps := fun L c d p n is => stays_beside (G.find_keeps L c d p n is)
  spot := fun L d n w is a h => G.spot L d n w.1 is a h.1
  spot_keeps := fun L d n => stays_beside (G.spot_keeps L d n)
  alone_keeps := fun L d => stays_beside (G.alone_keeps L d)
  class_ := fun L c ci w a h => G.class_ L c ci w.1 a h.1
  begin_ := fun L h n w a => G.begin_ L h n w.1 a.1
  more_keeps := fun L v => stays_beside (G.more_keeps L v)
  held_keeps := fun L v => stays_beside (G.held_keeps L v)
  keys_keeps := fun L x y => stays_beside (G.keys_keeps L x y)
  text_keeps := fun L x y => stays_beside (G.text_keeps L x y)
  fill := fun L d s h v w a => G.fill L d s h v w.1 a.1
  odd := fun L d v a x y z w h => by obtain ⟨t, p, q⟩ := G.odd L d v a x y z w.1 h.1; exact ⟨(t, w.2), by simp [Shop.beside, p], q, h.2⟩
end

-- ------------------------------------------------------------
-- What is asked besides `Ground`, of any machine
-- ------------------------------------------------------------

/-- What runs on iterators, and the question to the memory. -/
structure Iters (W : Type) where
  /-- `iterStep`. -/
  step : U → W → Value × W
  /-- What the cell of an iterator holds. -/
  get : U → W → Iter × W
  set : U → Iter → W → W
  /-- The tuple given last. -/
  lend : Cell (Array Value) → W → (Array Value × Bool) × W
  put : Cell (Array Value) → Array Value → W → W
  /-- The cells that `enumerate(s)` makes: of `enumerate`, of the text, of the last tuple; and the world after it. -/
  made : String → W → (U × U × Cell (Array Value)) × W
  /-- `sizeOk.tryRoom`. -/
  room : Nat → Step W Bool
noncomputable def iters : Iters World where
  step c w := ((iterStep c w).val, after (iterStep c) w)
  get c w := (((c.ref Iter).get w).val, after (c.ref Iter).get w)
  set c x := after ((c.ref Iter).set x)
  lend l w := ((_root_.LeanPython.VM.lend l 2 w).val, after (_root_.LeanPython.VM.lend l 2) w)
  put l a := after (l.set a)
  made s w := ((cellE s w, cellI s w, cellL s w), world3 s w)
  room n := act (sizeOk.tryRoom n)

section
variable {W : Type} (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (b : Base W) (It : Iters W) (X : Facts) (T : Dict → Prop) (Easy : Value → Prop) (A : Life → W → Prop)
structure Any.Turns (c i' : U) (name : String) (last : Cell (Array Value)) (s : String) (I : Option Nat → Nat → W → Prop) : Prop where
  beside : ∀ q n, Any.Ground m k i learn share b X T Easy fun L w => A L w ∧ I q n w
  counted : ∀ L, Any.Counted m.attending m.stackLow (It.step c) (It.get c) (It.get i') (It.set c) (It.set i') (It.lend last) (It.put last) i' name last s fun q n w => A L w ∧ I q n w
def Any.NewTurns : Prop := ∀ (s : String) (L : Life) w, Ascii s.toList → 3 ≤ L.left → A L w →
  ∃ I, Any.Turns m k i learn share b It X T Easy A (It.made s w).1.1 (It.made s w).1.2.1 textIter (It.made s w).1.2.2 s I ∧ A (L.less 3) (It.made s w).2 ∧ I (some 0) 0 (It.made s w).2
/-- The fields of `IntSeen` that speak of a machine and of the record. -/
structure Any.IntSeen (c : U) (cd : ClassData) : Prop where
  meta_ : cd.mcls = .unbound
  native : cd.native = false
  cls : ∀ (L : Life) w, A L w → (k.cls c w).1 = cd
/-- Nothing told is changed by a question to the memory, and no size over the cap is granted. -/
structure Any.Questions : Prop where
  keeps : ∀ (L : Life) n, Stays (A L) (It.room n).next
  cap : ∀ n w, 0x1000000000 < n → (It.room n w).1 = false
end
theorem new_turns_iff {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} :
    NewTurns X T Easy A ↔ Any.NewTurns python shop instanceOf (fun c d => act (learn c d)) (fun d => after (Dict.shareIn d)) base iters X T Easy A := by
  have turns {c i : U} {name : String} {last : Cell (Array Value)} {s : String} {I : Option Nat → Nat → World → Prop} : Turns X T Easy A c i name last s I ↔
      Any.Turns python shop instanceOf (fun c d => act (learn c d)) (fun d => after (Dict.shareIn d)) base iters X T Easy A c i name last s I :=
    ⟨fun h => ⟨h.beside, fun L => (counted_iff ..).1 (h.counted L)⟩, fun h => ⟨h.beside, fun L => (counted_iff ..).2 (h.counted L)⟩⟩
  unfold NewTurns Any.NewTurns; simp only [turns]; exact Iff.rfl
theorem int_seen_iff {A : Life → World → Prop} {c : U} {cd : ClassData} :
    IntSeen A c cd ↔ (intT = .cls c ∧ isCls (.cls c) strT = false ∧ isCls (.cls c) typeT = false ∧ isCls (.cls c) boolT = false) ∧ Any.IntSeen shop A c cd :=
  ⟨fun h => ⟨⟨h.is, h.noStr, h.noType, h.noBool⟩, h.meta_, h.native, h.cls⟩, fun ⟨⟨a, b, c, d⟩, h⟩ => ⟨a, b, c, d, h.meta_, h.native, h.cls⟩⟩
theorem questions_iff {A : Life → World → Prop} : (∀ L n, Keeps (A L) (sizeOk.tryRoom n)) ↔ Any.Questions iters A := ⟨fun h => ⟨h, fun _ w big => above_cap big w⟩, fun h => h.keeps⟩

/-- `allowed`, of any machine: **the second question is put in the world that the first one leaves**. -/
def Any.granted {W : Type} (It : Iters W) (n : Nat) (w : W) : Bool := if n ≤ 0x200000 then true else (It.room n w).1
def Any.asked {W : Type} (It : Iters W) (n : Nat) (w : W) : W := if n ≤ 0x200000 then w else (It.room n w).2
def Any.allowed {W : Type} (It : Iters W) (n : Nat) (w : W) : Bool := Any.granted It (n - 1) w && Any.granted It (4 * (n - 1)) (Any.asked It (n - 1) w)
theorem allowed_iff (n : Nat) (w : World) : allowed n w = Any.allowed iters n w := rfl

-- ------------------------------------------------------------
-- A machine where they hold
-- ------------------------------------------------------------
namespace Model
/-- What is beside `Store`: what the two cells of an iterator hold, as `spot` writes it, and how many questions the memory was asked. -/
structure Besides where
  spots : U → Array Value
  /-- The text that the iterator goes through. -/
  text : String
  asked : Nat
open Classical in
/-- The iterators and the memory: **`plan j` is its answer to the question `j`, under the cap**. -/
noncomputable def turner (k : Shop Store) (c i : U) (last : Cell (Array Value)) (plan : Nat → Bool) : Iters (Store × Besides) where
  step _ w := match (w.2.spots i).toList with
    | [.int (.ofNat k)] => if h : k < w.2.text.toList.length then (.tuple #[.int k, mkText (String.singleton w.2.text.toList[k])], w.1, { w.2 with spots := Heap.at (Heap.at w.2.spots i (spot (some (k + 1)))) c (spot (some (k + 1))) }) else (.unbound, w)
    | _ => (.unbound, w)
  get u w := (if u = c then turnAt i textIter last (w.2.spots c) else textAt w.2.text (w.2.spots i), w)
  set u x w := (w.1, { w.2 with spots := Heap.at w.2.spots u (match x with | .enum _ (.ofNat n) _ => spot (some n) | .str _ p => spot (some p.byteIdx) | _ => spot none) })  -- one form: an iterator
  lend _ w := ((#[.none, .none], true), w)
  put _ _ := id
  made s w := ((c, i, last), k.tick (k.tick (k.tick w.1)), { w.2 with text := s, spots := Heap.at (Heap.at w.2.spots i (spot (some 0))) c (spot (some 0)) })
  room n w := (decide (n ≤ 0x1000000000) && plan w.2.asked, w.1, { w.2 with asked := w.2.asked + 1 })

/-- Where the two cells stand, for the text `s`. -/
def Stand (c i : U) (s : String) (q : Option Nat) (n : Nat) (z : Besides) : Prop := z.spots c = spot (some n) ∧ z.spots i = spot q ∧ z.text = s

section
variable {m : Machine Store Frame U} {k : Shop Store} {i0 : U → U → Value → Instance Store} {learn : U → U → Step Store Bool} {share : U → Store → Store} {b : Base Store} {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → Store → Prop}
/-- **The law of a new iterator holds**, where those of `Ground` do: one iterator at a time, whose cells `c` and `i` no law of `Ground` speaks of. -/
theorem new_turns (G : Any.Ground m k i0 learn share b X T Easy A) {c i : U} (ne : c ≠ i) (last : Cell (Array Value)) (plan : Nat → Bool) :
    Any.NewTurns (m.beside Besides) (k.beside Besides) (fun c d p => (i0 c d p).beside Besides) (fun c d => both (learn c d)) (fun d w => (share d w.1, w.2)) (b.beside Besides) (turner k c i last plan) X T Easy fun L w => A L w.1 := by
  intro s L w _ more a
  have pen_i {q : Option Nat} {n : Nat} (q' : Option Nat) {z : Besides} (h : Stand c i s q n z) : Stand c i s q' n { z with spots := Heap.at z.spots i (spot q') } :=
    ⟨by show Heap.at z.spots i _ c = _; rw [Heap.at_other _ _ ne]; exact h.1, Heap.at_same .., h.2.2⟩
  have pen_c {q : Option Nat} {n : Nat} (n' : Nat) {z : Besides} (h : Stand c i s q n z) : Stand c i s q n' { z with spots := Heap.at z.spots c (spot (some n')) } :=
    ⟨Heap.at_same .., by show Heap.at z.spots c _ i = _; rw [Heap.at_other _ _ ne.symm]; exact h.2.1, h.2.2⟩
  have there (q : Option Nat) (n : Nat) : ∃ z, Stand c i s q n z :=
    ⟨⟨Heap.at (Heap.at (fun _ => #[]) i (spot q)) c (spot (some n)), s, 0⟩, Heap.at_same .., (Heap.at_other _ _ ne.symm).trans (Heap.at_same ..), rfl⟩
  refine ⟨fun q n w => Stand c i s q n w.2, ⟨fun q n => ground_beside (R := Stand c i s q n) (there q n) G, fun L => ?_⟩, ?_, ?_⟩
  · exact {
      quiet := fun _ _ w h => G.quiet L w.1 h.1
      quiet_keeps := fun _ _ w h => ⟨G.quiet_keeps L w.1 h.1, h.2⟩
      room := fun _ _ w h => (G.hands L).room w.1 h.1
      room_keeps := fun _ _ w h => ⟨(G.hands L).room_keeps w.1 h.1, h.2⟩
      quick := fun j w h => by
        have e : (w.2.spots i).toList = [.int (.ofNat j)] := by rw [h.2.2.1]; rfl
        unfold turner; simp only; rw [e]; simp only [h.2.2.2]
        split
        · next lt => exact .inr ⟨lt, rfl, h.1, by have := pen_c (j + 1) (pen_i (some (j + 1)) h.2); simpa only [h.2.2.2] using this⟩
        · exact .inl ⟨rfl, h⟩
      outer := fun q n w h => by simp only [turner, ↓reduceIte, h.2.1]; rfl
      inner := fun j n w h => by simp only [turner, ne.symm, ↓reduceIte, h.2.2.1, h.2.2.2]; rfl
      moves := fun _ _ _ h => ⟨h.1, pen_i _ h.2⟩
      counts := fun j _ _ h => ⟨h.1, pen_c (j + 1) h.2⟩
      finish := fun _ h => ⟨h.1, pen_i _ h.2⟩
      lends := fun _ _ _ h => h
      puts := fun _ _ _ h => h }
  · have one := G.tick _ _ (show 0 < L.left by omega) a
    have two := G.tick _ _ (show 0 < (L.less 1).left by simp only [Life.less]; omega) one
    have three := G.tick _ _ (show 0 < ((L.less 1).less 1).left by simp only [Life.less]; omega) two
    exact (show ((L.less 1).less 1).less 1 = L.less 3 by simp only [Life.less, Nat.sub_sub]) ▸ three
  · exact ⟨Heap.at_same .., by show Heap.at (Heap.at _ i _) c _ i = _; rw [Heap.at_other _ _ ne.symm, Heap.at_same], rfl⟩
end

open Classical in
/-- **All that `checksum_call` supposes of a program and of its memory can be had together**: on one machine, for the same `A`, `Ground`, the law of a new iterator, the two classes, the questions to the memory; the function, whose code is that of the theorem; the names; and a
world where the call may begin, where 1023 objects can be made. **The memory answers what `plan` says**, each question by its number, and no over the cap: the two answers are given one by one and in their order, in this same world, so that a yes followed by a no is told from a no followed by a yes. From 524290 to 2097153 characters there is one question, the second. Asked of constants that the kernel does not see into: `object` is a class that is `object`, the class of `enumerate` is none of eight others. -/
theorem call_world (names : Nat → U) (apart : ∀ i j, names i = names j → i = j) (args : Array Value) (object owner : Value) (isObj : isCls object objectT = true) (notObj : isCls owner objectT = false)
    (others : ∀ t ∈ [typeT, boolT, intT, strT, floatT, listT, weakT, bytesT], isCls (.cls (names 7)) t = false) (cn : String) (last : Cell (Array Value)) (plan : Nat → Bool) (d : Nat) :
    ∃ (X : Facts) (ec ic me f new init : U) (ecd icd : ClassData) (newD initD : NFn) (k0 : Nat) (e n : Nm) (fd : FuncData),
      newD.fn = enumFn cn ∧ X.mild me ∧ X.funcs f = some fd ∧ Usual fd.code.info 1 ∧ 6 < fd.code.info.slotNames.size ∧
      (∃ p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4, fd.code.body = checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) ∧ X.Finds fd.globals fd.builtins e (.cls ec) ∧ X.Finds fd.globals fd.builtins n (.cls ic) ∧ d < X.limit ∧
      ∃ (W : Type) (m : Machine W Frame U) (k : Shop W) (i : U → U → Value → Instance W) (learn : U → U → Step W Bool) (share : U → W → W) (b : Base W) (It : Iters W) (T : Dict → Prop) (Easy : Value → Prop) (A : Life → W → Prop) (s : Stock) (w : W),
        Any.Ground m k i learn share b X T Easy A ∧
        Any.NewTurns m k i learn share b It X T Easy A ∧
        Any.IntSeen k A ic icd ∧ Any.PlainSeen k X A ec ecd new init newD initD k0 ∧ Any.Questions It A ∧ 3 ≤ s.left ∧ Any.Told A s (fun _ => none) d w ∧
        (∀ n, 2097153 < n → n ≤ 17179869185 → Any.granted It (n - 1) w = plan 0 ∧ Any.granted It (4 * (n - 1)) (Any.asked It (n - 1) w) = plan 1 ∧ Any.allowed It n w = (plan 0 && plan 1)) ∧
        ∀ n, 524289 < n → n ≤ 2097153 → Any.asked It (n - 1) w = w ∧ Any.granted It (4 * (n - 1)) w = plan 0 ∧ Any.allowed It n w = plan 0 := by
  have ne {i j : Nat} (h : i ≠ j) : names i ≠ names j := fun e => h (apart i j e)
  let nm := Nm.plain
  let bD : Block := checkCode (nm "enumerate") (nm "int") (fun _ => 0) (fun _ => "") #[] #[] #[] #[] #[] false false false false false
  let newD : NFn := { fn := enumFn cn, owner := owner }
  let initD : NFn := { fn := fun _ _ => pure .none, owner := object }
  let cd : ClassData := { recorded (names 1) none with name := "enumerate", builtin := true }
  let X : Facts := {
    funcs := fun u => if u = names 2 then some (func (names 0) (names 1) 1 7 bD) else none
    names := fun u n => some (if u = names 0 then .unbound else if n.s = "enumerate" then .cls (names 7) else if n.s = "int" then .cls (names 6) else .unbound)
    records := fun u => if u = names 8 then some newD else if u = names 9 then some initD else none
    classes := fun _ => none, props := fun _ => none, limit := d + 1, mild := (· = names 10), tame := fun _ => False }
  have is : PlainRecords (names 7) cd newD initD := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, notObj, isObj, others⟩
  have G := ground_selling names apart X (names 10) args (names 7) cd (names 8) (names 9) 2 rfl
  have G' := ground_beside (Z := Besides) (R := fun _ => True) ⟨⟨fun _ => #[], "", 0⟩, trivial⟩ G
  simp only [and_true] at G'
  refine ⟨X, names 7, names 6, names 10, names 2, names 8, names 9, cd, recorded (names 0) none, newD, initD, 2, nm "enumerate", nm "int", func (names 0) (names 1) 1 7 bD,
    rfl, rfl, by simp only [X, ↓reduceIte], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [func, Code.info], ⟨fun _ => 0, fun _ => "", #[], #[], #[], #[], #[], false, false, false, false, false, rfl⟩, .inr ⟨by simp [X, func], by simp [X, func, nm, Nm.plain, ne]⟩,
    .inr ⟨by simp [X, func], by simp [X, func, nm, Nm.plain, ne]⟩, Nat.lt_succ_self d, Store × Besides, _, _, _, _, _, _, turner (selling X names (names 7) cd (names 8) (names 9) 2) (names 11) (names 12) last plan, _, _, _,
    ⟨Vars.of #[], fun _ => #[], fun _ => [], fun _ => False, fun _ => False, fun _ => none, 1023, .none⟩,
    ({ lists := fun _ => #[], cells := fun _ => .empty, held := fun _ => .none, vars := fun _ => Vars.of #[], made := 13, frames := 0, depth := d, pending := .none, handled := .none, excs := fun _ => none, ticks := 0, alert := false }, ⟨fun _ => #[], "", 0⟩),
    G', new_turns G (ne (by decide)) last plan, ⟨rfl, rfl, fun _ _ _ => by simp [Shop.beside, both, selling, makes, ne, X]⟩,
    { is with newR := by simp [X], initR := by simp [X, ne], cls := fun _ _ _ => by simp [Shop.beside, both, selling], new_ := fun _ _ _ => by simp [Shop.beside, both, selling], init_ := fun _ _ _ => by simp [Shop.beside, both, selling] },
    ⟨fun _ _ _ h => h, fun n w big => by simp [turner, Nat.not_le.2 big]⟩, by show 3 ≤ 1023; decide,
    ⟨fun _ => .empty, ⟨⟨⟨rfl, fun _ _ => rfl, rfl, Nat.lt_succ_self 1023⟩, fun _ _ h => (nomatch h), fun u h => h.elim False.elim (·.elim False.elim fun h => absurd rfl h), fun _ h => h.elim, fun _ _ h => nomatch h⟩,
      ⟨rfl, rfl, rfl, .inl rfl⟩, fun _ => False, fun _ => False, fun _ => False, ⟨fun u h => h.elim, fun _ h => h.elim, fun _ _ h => h.elim⟩, ⟨fun _ h => h, fun _ h => h, fun _ h => absurd rfl h⟩, fun u h => h.elim False.elim (·.elim False.elim False.elim),
      fun _ _ h => (nomatch h), fun _ h => h.elim, (fun _ h => nomatch h), nofun, nofun⟩, fun _ h => h.elim⟩, fun n low high => ?_, fun n low high => ?_⟩
  · have a : ¬n - 1 ≤ 0x200000 := by omega
    have b : ¬4 * (n - 1) ≤ 0x200000 := by omega
    have c : n - 1 ≤ 0x1000000000 := by omega
    have e : 4 * (n - 1) ≤ 0x1000000000 := by omega
    simp [Any.allowed, Any.granted, Any.asked, turner, a, b, c, e]
  · have a : n - 1 ≤ 0x200000 := by omega
    have b : ¬4 * (n - 1) ≤ 0x200000 := by omega
    have e : 4 * (n - 1) ≤ 0x1000000000 := by omega
    simp [Any.allowed, Any.granted, Any.asked, turner, a, b, e]
/-- So the two questions may have any answers, and these may differ: granted up to the cap; always refused; granted, then refused; refused, then granted. -/
theorem any_answers (one two : Bool) : ∃ plan : Nat → Bool, plan 0 = one ∧ plan 1 = two := ⟨fun j => if j = 0 then one else two, rfl, rfl⟩
end Model
end LeanPython.VM.Kernel
